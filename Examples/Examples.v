(* ** Definitionally proof-irrelevant equality *)

Set Definitional UIP.

Inductive seq {A} (a : A) : A -> SProp :=
  srefl : seq a a.

Notation "x = y" := (seq x y) (at level 70) : type_scope.

Scheme Rewriting for seq.

Definition transp {A} {x} P h {y} p : P y :=
  seq_rect A x (fun y e => P y) h y p.


Definition ap {A C} (f : A -> C) {x y : A}
  (e : x = y) : f x = f y.
Proof.
  now destruct e.
Qed.

Definition ap2 {A B C} (f : A -> B -> C) {x y : A} {x' y' : B}
  (e : x = y) (e': x' = y') : f x x' = f y y'.
Proof.
  now destruct e, e'.
Qed.

(* We will need function extensionality below *)
Axiom funext: forall {A B} `(f : forall a : A, B a) g, (forall a, f a = g a) -> f = g.

(* Simple product of types with eta-laws (surjective pairing) *)
#[projections(primitive)]
Record prod {A B} := pair { fst : A ; snd : B }.
Arguments prod : clear implicits.
Arguments pair {_ _}.
Notation "x * y" := (prod x y) : type_scope.
Notation "( x , y )" := (pair x y).

(* Subset type with definitionally proof-irrelevant propositions *)
#[projections(primitive)]
Record Subset {A : Type} {P : A -> SProp} := mkSub { wit : A; pf : P wit }.
Arguments Subset : clear implicits.
Arguments mkSub {_ _}.


(** Example 2.1 **)

(* ** Definition of Monads and instance with continuation monad to SProp *)

Generalizable All Variables.

Class Monad (M : Type -> Type) := {
  ret : forall {A}, A -> M A ;
  bind : forall {A B}, M A -> (A -> M B) -> M B ;
  lunit : forall `(a : A) `(f : A -> M B), bind (ret a) f = f a ;
  runit : forall `(m : M A), bind m ret = m ;
  assoc : forall `(m : M A) `(f : A -> M B) `(g : B -> M C),
    bind m (fun x => bind (f x) g) = bind (bind m f) g
}.

Definition Wp (A : Type) := (A -> SProp) -> SProp.

#[refine]
Instance WpMonad : Monad Wp :=
  { ret A a := fun k => k a ; bind A B m f :=  fun k => m (fun a => f a k) }.
Proof. all: reflexivity. Defined.


(* ** State monad transformer (only the action on monads) *)

Definition StT S M := fun A => S -> M (A * S)%type.

#[refine]
Instance StTMonad {S} `{Monad M} : Monad (StT S M) :=
  { ret A x := fun s => ret (pair x s) ;
    bind A B m f := fun s => bind (m s) (fun r => f r.(fst) r.(snd)) }.
Proof.
  - intros. eapply funext. intros s. refine (lunit _ _).
  - intros. eapply funext. intros s. refine (runit _).
  - intros. eapply funext. intros s. refine (assoc _ _ _).
Defined.


(* ** Definition of Dijkstra Monads, i.e. monad-indexed monads *)

Class DijkstraMonad (M : Type -> Type) `{Monad M} (D : forall (A : Type), M A -> Type) := {
  dret : forall {A}(x : A), D A (ret x) ;
  dbind : forall {A B} `(m : D A wm) `(f : forall (a : A), D B (wf a)), D B (bind wm wf) ;
  dlunit : forall `(a : A) `(f : forall (a : A), D B (wf a)), transp (D B) (dbind (dret a) f) (lunit a wf) = f a ;
  drunit : forall `(m : D A wm), transp (D A) (dbind m dret) (runit wm) = m ;
  dassoc : forall `(m : D A wm) `(f : forall (a : A), D B (wf a)) `(g : forall (b : B), D C (wg b)),
    transp (D C) (dbind m (fun x => dbind (f x) g)) (assoc wm wf wg) = dbind (dbind m f) g
}.

(* ** Instance of the state Dijkstra monad *)
(* parametrized by the stateful specification monad StS S Wp *)

(* StS S Wp happens to satisfy the monadic laws definitionally
   but the proofs of these laws go through the construction of the
   state transformer that uses funext *)

Definition DSt S A (w : StT S Wp A) :=
  forall (post : prod A S -> SProp) (s0 : S), w s0 post -> Subset (prod A S) post.

#[refine]
Instance DStDijkstraMonad S : DijkstraMonad (StT S Wp) (DSt S) :=
  {
    dret A x := fun post s0 pre => mkSub (pair x s0) pre ;
    dbind A B wm m wf f := fun post s0 pre =>
      let r := m _ s0 pre in
      f (fst (wit r)) post (snd (wit r)) (pf r)
}.
Proof.
  - intros. cbn. (* transport on an equality proved using funext *)
    reflexivity. (* but the two sides happen to be convertible *)
  - reflexivity. (* similar *)
  - reflexivity. (* similar *)
Defined.

(* Without TranspIrr, the proof of DStDijkstraMonad would require
  some involved path algebra, if possible at all *)


(** Example 2.2 **)
(* example using TranspMotive *)

From Stdlib Require Import List.
Import ListNotations IfNotations.



Definition get_ty {A} (t : option A) : Type :=
  match t with Some _ => A | None => unit end.

Definition get {A} (t : option A) : get_ty t :=
  match t with Some a => a | None => tt end.


Module OnMotive.

  Parameter x : nat.

  Definition get_transp (t t': option nat) (e:t=t') : get_ty t'
    := transp get_ty (get t) e.

  Parameter P : (forall y (e : x = y), get_ty (Some x)) -> Prop.

  Goal P (fun y (e : x = y) => get_transp (Some x) (Some y) (ap Some e)) ->
       P (fun _ _ => x).
  Proof.
    intros. assumption.  (* works thanks to transp-motive*) Qed.

End OnMotive.



From Ltac2 Require Import Ltac2.
From Ltac2 Require Import Constr.
From Ltac2 Require Import Std.

(** Example 2.3 **)

Ltac2 red_all_constants_flags : red_flags :=
    {
    Std.rStrength := Norm;
    Std.rBeta := true;
    Std.rMatch := true;
    Std.rFix := true;
    Std.rCofix := true;
    Std.rZeta := true;
    Std.rDelta := true;
    Std.rConst := []
  }.

Ltac2 unfold_all_constants (t : constr) : constr :=
  Std.eval_cbv red_all_constants_flags t.

Import Ltac2.Bool.BoolNotations.
Import Ltac2.Constr.Unsafe.

Ltac2 is_sprop (c:constr) : bool :=
  Constr.equal (Constr.type (Constr.type c)) 'SProp.

Ltac2 is_nat (c:constr) : bool :=
  Constr.equal (Constr.type c) 'nat.

Ltac2 rec only_sprop_axiom (c:constr) : bool :=
  match kind_nocast c with
    | Rel _ => true
    | Var _ => true
    | Meta _ => true
    | Evar _ _ => true
    | Sort _ => true
    | Cast _ _ c2 => only_sprop_axiom c2
    | Prod _ t => only_sprop_axiom t
    | Lambda _ t => only_sprop_axiom t
    | LetIn _ t v => only_sprop_axiom t && only_sprop_axiom v
    | App f a => only_sprop_axiom f && Array.for_all only_sprop_axiom a
    | Constant id _ =>
      if is_sprop c then true else
        match Control.case (fun () => eval_unfold [ConstRef id,AllOccurrences] c) with
        | Val (body,_) => only_sprop_axiom body
        | Err _ => false
        end
    | Ind _ _ => true
    | Constructor _ _ => true
    | Case _ _ _ _ brs =>
        Array.for_all only_sprop_axiom brs
    | Proj _ _ c => only_sprop_axiom c
    | Fix _ _ _ mfix => Array.for_all only_sprop_axiom mfix
    | CoFix _ _ mfix => Array.for_all only_sprop_axiom mfix
    | Uint63 _ => true
    | Float _ => true
    | String _ => true
    | Array _ ca c c' => Array.for_all only_sprop_axiom ca && only_sprop_axiom c && only_sprop_axiom c'
  end.

Ltac2 rec erase_CaseInvert (c:constr) : constr :=
  match kind_nocast c with
  | Rel n1 => make (Rel n1)
  | Var id => make (Var id)
  | Meta id => make (Meta id)
  | Evar id args => make (Evar id args)
  | Sort s => make (Sort s)
  | Cast _ _ c2 => erase_CaseInvert c2
  | Prod n t => make (Prod n (erase_CaseInvert t))
  | Lambda n t => make (Lambda n (erase_CaseInvert t))
  | LetIn n t v => make (LetIn n (erase_CaseInvert t) (erase_CaseInvert v))
  | App f a => make (App (erase_CaseInvert f) (Array.map erase_CaseInvert a))
  | Constant id u => make (Constant id u)
  | Ind i u => make (Ind i u)
  | Constructor i u => make (Constructor i u)
  | Case i (p, npar) ci c brs =>
      match ci with
      | NoInvert =>
         make (Case i (erase_CaseInvert p, npar) ci (erase_CaseInvert c) (Array.map erase_CaseInvert brs))
      | CaseInvert _ => erase_CaseInvert (Array.get brs 0)
      end
    | Proj p r c => make (Proj p r (erase_CaseInvert c))
  | Fix a b c mfix => make (Fix a b c (Array.map erase_CaseInvert mfix))
  | CoFix a b mfix => make (CoFix a b (Array.map erase_CaseInvert mfix))
  | Uint63 n => make (Uint63 n)
  | Float f => make (Float f)
  | String s => make (String s)
  | Array i ca c c' => make (Array i (Array.map erase_CaseInvert ca) (erase_CaseInvert c) (erase_CaseInvert c')) end.

Ltac2 erase_compute (c:constr) :=
  if is_closed c then
    if is_nat c then
      if only_sprop_axiom c  then
      unfold_all_constants (erase_CaseInvert (unfold_all_constants c)) else
      Control.throw (Invalid_argument (Some (Message.of_string "The term contains non SProp axioms"))) else
    Control.throw (Invalid_argument (Some (Message.of_string "The term is not a natural number!"))) else
  Control.throw (Invalid_argument (Some (Message.of_string "The term is not closed"))).

Ltac2 assert_erase_compute (t:constr) : unit := let u := erase_compute t in exact ($t = $u).

Ltac assert_erase_compute t :=
  let tac := ltac2:(t |- assert_erase_compute (Option.get (Ltac1.to_constr t))) in tac t.

Require Import Ltac.
From Stdlib Require Import List Nat PeanoNat.
Import ListNotations.

Lemma add_0_r : forall n, n + 0 = n.
Proof.
  induction n; try reflexivity. cbn. eapply ap; assumption.
Qed.

Definition F (f:nat -> nat) : Type := nat * { X : (nat -> nat) -> Set & X f}.

Definition add0R x := x + 0.
Definition add0L x := 0 + x.

Definition stuck_0 : nat :=
  fst (transp F ((0, existT _ (fun _ => nat) 0))
        (funext add0R add0L add_0_r)).

Axiom stuck_0_eq : ltac:(assert_erase_compute stuck_0).

Check stuck_0_eq.
(* stuck_0_eq
     : stuck_0 = 0 *)

Goal stuck_0 <= 1.
Proof. rewrite stuck_0_eq. auto. Qed.

(* a bit more involved, testing the use of non-sProp axioms *)
(* and application outside natural numbers. *)

Parameter test_nat : nat.

Definition stuck_0_n (n:nat): nat :=
  fst (transp F ((0, existT _ (fun _ => nat) n)) (funext (fun x => x + 0) (fun x => 0 + x) add_0_r)).

Fail Axiom stuck_0_n_eq : ltac:(assert_erase_compute (stuck_0 test_nat)).

Fail Axiom stuck_0_n_eq : ltac:(assert_erase_compute (fun n => stuck_0 n)).

Axiom stuck_0_n_eq : ltac:(assert_erase_compute (stuck_0_n 12)).

Lemma stuck_0_leq : stuck_0_n 12 <= 1.
Proof.
Fail solve [auto].
rewrite stuck_0_n_eq; auto.
Defined.






(** Equivalences between cast, transp, and J with an instance of their conversion rule **)


(* Definition of J and restricted to SProp *)
(* Note that both definitions are propositions and can be taken as axioms from the signature *)

Definition JtoProp A a (P : forall b, a = b -> SProp) (h : P a (srefl a)) (b : A) (e : a = b) : P b e.
Proof. now induction e. Defined.

Definition transpToProp A a (P : A -> SProp) (h : P a) (b : A) (e : a = b) : P b.
Proof. now induction e. Defined.


(* Cast can be defined out of transp *)
Definition cast A B (e : A = B) (x : A) : B :=
  transp (fun X => X) x e.

Check (fun A a => srefl _ :> cast A A (srefl _) a = a).


(* J can be defined out of transp *)
Definition J' A a (P : forall b, a = b -> Type) (h : P a (srefl a)) (b : A) (e : a = b) : P b e :=
  transp (fun b0 : A => forall e0 : a = b0, P b0 e0) (fun _ : a = a => h) e e.

(* the above encoding preserves transpIrr but not transpMotive *)
Check (fun A (a : A) (e :  a = a) => srefl _ :> J' A a (fun b e => nat) 0 a e = 0).
Fail Check (fun A (a b : A) (e :  a = b) => srefl _ :> J' A a (fun b e => nat) 0 b e = 0).


(* J can also be defined out of transp + Sigmas + J restricted to SProp *)
Definition J A a (P : forall b, a = b -> Type) (h : P a (srefl a)) (b : A) (e : a = b) : P b e :=
  transp (x:=mkSub a (srefl a)) (fun p => P (wit p) (pf p)) h (JtoProp A a (fun b e => mkSub a (srefl a) = mkSub b e) (srefl _) b e).

(* this encoding preserves transpMotive, and hence also transpIrr *)
Check (fun A (a b : A) (e :  a = b) => srefl _ :> J A a (fun b e => nat) 0 b e = 0).

(*  transp can be defined out of J *)
Definition transpOfJ A a (P : forall b, Type) (h : P a) (b : A) (e : a = b) : P b :=
  J A a (fun b _ => P b) h b e.

Check (fun A (a b : A) (e :  a = b) => srefl _ :> transpOfJ A a (fun b => nat) 0 b e = 0).

(* transp can be defined out of cast + transp restricted to SProp *)
Definition transpOfCast A a (P : forall b, Type) (h : P a) (b : A) (e : a = b) : P b :=
  cast (P a) (P b) (transpToProp A a (fun b => P a = P b) (srefl _) b e) h.

Check (fun A (a b : A) (e :  a = b) => srefl _ :> transpOfCast A a (fun b => nat) 0 b e = 0).
