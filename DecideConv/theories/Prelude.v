From Ltac2 Require Export Ltac2 Printf.
From Equations.Prop Require Export DepElim Equations.
Require Export -(notations) ssreflect ssrbool.

From MetaMLTT Require Export Notations.

#[global] Generalizable All Variables.

#[global] Set Warnings "-ignoring-implicit-status".

#[global] Set Universe Polymorphism.
#[global] Set Polymorphic Inductive Cumulativity.
#[global] Set Equations With UIP.

Ltac2 eassumption0 () := ltac1:(eassumption).
Ltac2 Abbreviation eassumption := eassumption0 ().
Ltac2 Abbreviation tea := (try eassumption).

Ltac2 typeclasses_eauto0 () := ltac1:(typeclasses eauto).
Ltac2 Notation "typeclasses" "eauto" := typeclasses_eauto0 ().
Ltac2 Abbreviation tc := typeclasses_eauto0 ().

Definition exfalso_up P :
  False -> P.
Proof.
  intros [].
Qed.

Ltac2 exfalso0 () := apply exfalso_up.
Ltac2 Abbreviation exfalso := exfalso0 ().

#[universes(polymorphic), projections(primitive)]
Record Sig {A : Type} {B : A -> Type} : Type := mkSig
  { fst : A
  ; snd : B fst }.

Arguments Sig {_} _.
Arguments mkSig {_ _}.

Notation "'∀' a .. b , c" := (forall a , .. (forall b, c) .. ) (at level 200, a binder, b binder, right associativity).

Notation "∑ A .. B , C" := (Sig (fun A => .. (Sig (fun B => C)) ..))
  (at level 200, A binder, B binder, right associativity).

Notation "A × B" := (@Sig A (fun _ => B)) (at level 80, right associativity).

Notation "( x ; .. ; y ; z )" := (mkSig x .. (mkSig y z) ..).

Derive NoConfusion for option Sig.

Instance option_EqDec `{EqDec A} : EqDec (option A).
Proof.
  ltac1:(eqdec_proof).
Defined.


(* Hack Equations so that it always generalizes.  Otherwise,
   "dependent destruction using" will try to be smart and not generalize parameters
   of records even though they're "indices" for the elimination principle.
*)
From Equations Require Import CoreTactics.
Ltac do_depind_my tac H :=
  (try intros until H) ; intro_block H ; (try simpl in H ; simplify_equations_in H) ;
  generalize_sig_dest H ;
  block_goal ;
  tac H ;
  intros_until_block;
  simpl_dep_elim; unblock_goal.

Ltac2 depdestr i r := match r with
  | Some r => ltac1:(i r |- let tac H := (elim/r: H) in do_depind_my tac i)
      (Ltac1.of_ident i) (Ltac1.of_constr (Env.instantiate r))
  | None => ltac1:(i |- dependent destruction i) (Ltac1.of_ident i)
  end.
Ltac2 Notation "dependent" "destruction" i(ident) r(opt(seq("using",reference)))
  := depdestr i r.

Ltac2 depind i r := match r with
  | Some r => ltac1:(i r |- let tac H := (elim/r: H) in do_depind_my tac i)
      (Ltac1.of_ident i) (Ltac1.of_constr (Env.instantiate r))
  | None => ltac1:(i |- dependent induction i) (Ltac1.of_ident i)
  end.
Ltac2 Notation "dependent" "induction" i(ident) r(opt(seq("using",reference)))
  := depind i r.


(* Generalized relation tactics to better direct relation discovery *)
Require Import CRelationClasses.
Class relOf {A : Type} {B : Type} := mkRelOf {
  leftComp : A ;
  rightComp : A ;
  rel : crelation A
}.

Hint Mode relOf - ! : typeclass_instances.

Arguments relOf : clear implicits.
Arguments mkRelOf {_ _} _ _ _.

Instance : `{relOf A (R a b)} | 5 := fun A R a b => mkRelOf a b R.

Ltac2 fresh_expanded_evars ty :=
  let rec refine_evar () := lazy_match! (Std.eval_hnf (Control.goal ())) with
  | forall _, _ => intros ?; refine_evar ()
  | _ × _ => split > [|refine_evar ()]
  | _ => ()
  end in
  let e := '(_ :> $ty) in
  let evar := match Constr.Unsafe.kind e with
    | Constr.Unsafe.Evar e _ => e
    | _ => Control.throw Assertion_failure
    end in
  Control.new_goal evar > [|refine_evar (); Control.shelve()]; e.

Ltac2 find_instance ty : constr :=
  Control.with_holes
    (fun () => '(_ :> $ty)) (fun r => Std.resolve_tc r; r).

Ltac2 recognize_rel ty : constr * constr * constr * constr :=
  let r := find_instance '(relOf _ $ty) in
  let (ty, leftComp, rightComp, rel) := ('_, '_, '_, '_) in
  Unification.unify_with_current_ts r '(mkRelOf (A:=$ty) $leftComp $rightComp $rel);
  (ty, leftComp, rightComp, rel).

Import Ltac2.RedFlags.Notations.

Ltac2 do_rel_lemma f i :=
  Control.enter (fun () =>
    let g := match i with
      | None => Control.goal ()
      | Some i => Constr.type (Control.hyp i)
      end in
    let (ty, l, r, rel) := recognize_rel g in
    let t := Std.eval_cbn red_flags:(delta [fst snd] beta zeta iota) (f ty l r rel) in
    Std.apply true true [fun () => t, Std.NoBindings]
      (Option.map (fun i => i , None) i);
    Std.unfold (List.map (fun r => r , Std.AllOccurrences)
      [reference:(leftComp); reference:(rightComp); reference:(rel)])
      (match i with
      | None => {Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences}
      | Some i => {Std.on_hyps := Some [i, Std.AllOccurrences, Std.InHyp]; Std.on_concl := Std.NoOccurrences}
      end)).

Ltac2 sym0 i := do_rel_lemma
  (fun _ l r rel =>
     let sym := find_instance '(Symmetric $rel) in
     let (l, r) := if Option.is_some i then (l, r) else (r, l) in
    '($sym $l $r))
  i.

Ltac2 trans0 i := do_rel_lemma
  (fun ty l r rel =>
    let trans := find_instance '(Transitive $rel) in
    let fr := fresh_expanded_evars ty in
    let (x, y) := match i with
    | None => (l, fr)
    | Some _ => (fr, l)
    end in
    '($trans $x $y $r))
  i.

Ltac2 Notation "sym"
  i(opt(seq("in", ident)))
  := sym0 i.
Ltac2 Notation "trans"
  i(opt(seq("in", ident)))
  := trans0 i.


Lemma lrefl `{Symmetric A R} `{Transitive A R} x y : R x y -> R x x.
Proof.
  intros ?.
  trans.
  2: sym.
  all: eassumption.
Qed.

Lemma rrefl `{Symmetric A R} `{Transitive A R} x y : R x y -> R y y.
Proof.
  intros ?; trans > [sym|]; eassumption.
Qed.

Ltac2 refl0 dir i :=
  do_rel_lemma
  (fun ty l r rel =>
    let sym := find_instance '(Symmetric $rel) in
    let trans := find_instance '(Transitive $rel) in
    let y := fresh_expanded_evars ty in
    if dir then '(@rrefl _ $rel $sym $trans $y $r)
    else '(@lrefl _ $rel $sym $trans $l $y))
  i.

Ltac2 Notation "refl"
  dir(opt("right"))
  i(opt(seq("in", ident)))
  := refl0 (Option.is_some dir) i.


Ltac2 especialize0 (p : preterm) :=
  let f () :=
    let t := Constr.Pretype.pretype
      Constr.Pretype.Flags.open_constr_flags_with_tc
      Constr.Pretype.expected_without_type_constraint p in
    let (h, _) := Constr.decompose_app t in
    let h := match Constr.Unsafe.kind h with
      | Constr.Unsafe.Var i => i
      | _ => Control.zero (Tactic_failure (Some (Message.of_string "Head is not a variable")))
      end in
    eassert ($h := $t)
  in Control.enter (fun () => f ()).
Ltac2 Notation "especialize" p(preterm) := especialize0 p.

Ltac2 forward0 (i : ident) (n : int) :=
  let rec build_tm t n := if Int.le n 0 then t else build_tm '($t _) (Int.sub n 1) in
  unshelve (let tm := build_tm (Control.hyp i) n in especialize $tm);
  Control.shelve_unifiable ().

Ltac2 Notation "forward" i(ident) n(tactic(0)) := forward0 i n.

Ltac2 eapply_list l :=
  List.fold_right
    (fun t tac () => Control.plus (fun () => eapply $t) (fun _ => tac ())) l (fun () => fail) ().
