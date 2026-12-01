From MetaMLTT Require Import Prelude.
From Utils Require Export Generalities.
From Sulfur Require Export All.
From Corelib Require Import CMorphisms.

Variant sort : Set :=
| sType
| sSProp
| sRel : nat -> sort.

Derive NoConfusion EqDec for sort.

Sulfur Syntax
{{
  tm(tRel) : Type

  tU : {{sort}} -> tm

  tPi : {{sort}} -> tm -> (bind tm in tm) -> tm
  tLam : (bind tm in tm) -> tm
  tApp : {{sort}} -> tm -> (bind tm in tm) -> tm -> tm -> tm

  tEmpty : tm
  tEmptyElim : {{sort}} -> (bind tm in tm) -> tm -> tm

  tNat : tm
  tZero : tm
  tSucc : tm -> tm
  tNatElim : {{sort}} -> (bind tm in tm) -> tm -> (bind tm tm in tm) -> tm -> tm

  tConvert : {{sort}} -> tm -> tm -> tm -> tm

  tIdType : {{sort}} -> tm -> tm -> tm
  tIdTypeRefl : {{sort}} -> tm -> tm
  tCast : {{sort}} -> tm -> tm -> tm -> tm -> tm

  tId : {{sort}} -> tm -> tm -> tm -> tm
  tIdRefl : {{sort}} -> tm -> tm -> tm
  tTransp : {{sort}} -> tm -> tm -> {{sort}} -> (bind tm in tm) -> tm -> tm -> tm -> tm

  (* Additional normal forms
    These two constructors are not valid terms and are
    only used to represent normal forms
    [dummyNf P] reprensent the canonical proof of a strict proposition P
    [natElimNf s P Pz Ps hz hs n] is the normal form of an eliminator stuck on a neutral natural number
    with Pz and Ps the normal forms of P[0] and P[S (tRel 0)]
    [transpNf s A x sP P Px h y Px p] is the normal form of a neutral transport with
    Px and Py the normal forms of P[x] and P[y] *)
  dummyNf : tm -> tm
  natElimNf : {{sort}} -> (bind tm in tm) -> tm -> (bind tm tm in tm) -> tm -> (bind tm tm in tm) -> tm -> tm
  transpNf : {{sort}} -> tm -> tm -> {{sort}} -> (bind tm in tm) -> tm -> tm -> tm -> tm -> tm -> tm
}}.

(* FIXME (should be automatic) *)
Ltac2 Set sunfold_list as old := fun () => List.append (constants up_ren, up_subst) (old ()).
From Ltac2 Require Import Rewrite.
Ltac2 Set ssimpl_matches := fun () => Strategy.choice (Strategy.matches pat:(rename _ _)) (Strategy.matches pat:(substitute _ _)).


(** Solve equational goal between substitution using sulfur *)
Ltac2 solve_subst_eq0 () :=
  Control.enter (fun () =>
    lazy_match! goal with
    | [|- ?lhs =₁ ?rhs ] =>
      let (_lhs', eqlhs) := simpl_subst_zero lhs in
      let (_rhs', eqrhs) := simpl_subst_zero rhs in
      exact (transitivity $eqlhs (symmetry $eqrhs))
    end).
Ltac2 Abbreviation solve_subst_eq := solve_subst_eq0 ().


Derive NoConfusion EqDec for tm.

Module Import UntypedNotations.
  Notation "t ⟨ ρ ⟩" := (rename ρ t).
  Notation "t [ ρ ]" := (substitute ρ t).
  Notation "↑" := (rshift).
  Notation "n '.:r' ρ" := (rcons n ρ) (at level 60, right associativity).
  Notation "a .: ρ" := (scons a ρ) (at level 60, right associativity).
  Notation "a .:s ρ" := (scons a (rscomp ρ sid)) (at level 60, right associativity).
  Notation "a '..'" := (a .: sid) (at level 1).
  Notation "ρ '>>r' τ" := (rcomp τ ρ) (at level 60).
  Abbreviation eta_expand sD Dom Cod f := (tApp sD Dom⟨↑⟩ Cod⟨up_ren ↑⟩ f⟨↑⟩ (tRel 0)).
End UntypedNotations.

Ltac2 Notation "ssimpl" "in" "*" := List.iter (fun (i,_,_) => try (ssimpl in $i)) (Control.hyps ()).

Lemma rename_comp : forall t ρ τ, t ⟨ ρ >>r τ ⟩ = t ⟨ τ ⟩ ⟨ ρ ⟩.
Proof.
  now ssimpl.
Qed.

Lemma up_ren_subst_eq : `{t⟨up_ren ρ⟩ = t[tRel 0 .:s ↑ >>r ρ]}.
Proof. intros; ssimpl; reflexivity. Qed.

Module ProperDecl.
Import RelationClasses Morphisms.

Instance eq1_equiv {A B} : Equivalence (@eq1 A B).
Proof.
  constructor.
  - intros ?; apply eq1_refl.
  - intros ??; apply eq1_sym.
  - intros ???; apply eq1_trans.
Qed.

Instance rename_proper : Proper (eq1 ==> eq ==> eq) rename.
Proof. intros ??????; now eapply congr_rename. Qed.

Instance substitute_proper : Proper (eq1 ==> eq ==> eq) substitute.
Proof. intros ??????; now eapply congr_substitute. Qed.

Instance rcons_proper : Proper (eq ==> eq1 ==> eq1) rcons.
Proof. intros ??->???. now eapply congr_rcons. Qed.

Instance scons_proper : Proper (eq ==> eq1 ==> eq1) scons.
Proof. intros ?????. now eapply congr_scons. Qed.

Instance rscomp_proper : Proper (eq1 ==> eq1 ==> eq1) rscomp.
Proof. intros ??????; now eapply congr_rscomp. Qed.

Instance srcomp_proper : Proper (eq1 ==> eq1 ==> eq1) srcomp.
Proof. intros ??????; now eapply congr_srcomp. Qed.

Instance scomp_proper : Proper (eq1 ==> eq1 ==> eq1) scomp.
Proof. intros ??????; now eapply congr_scomp. Qed.

Instance rcomp_proper : Proper (eq1 ==> eq1 ==> eq1) rcomp.
Proof. intros ??????; now eapply congr_rcomp. Qed.

Instance up_ren_proper : Proper (eq1 ==> eq1) up_ren.
Proof. intros ????; now eapply congr_up_ren. Qed.

End ProperDecl.

Export(hints) ProperDecl.

Module CProperDecl.
Import CRelationClasses CMorphisms.

Instance eq1_equiv {A B} : Equivalence (@eq1 A B).
Proof.
  constructor.
  - intros ?; apply eq1_refl.
  - intros ??; apply eq1_sym.
  - intros ???; apply eq1_trans.
Qed.

Instance rename_proper : Proper (eq1 ==> eq ==> eq) rename.
Proof. intros ??????; now eapply congr_rename. Qed.

Instance substitute_proper : Proper (eq1 ==> eq ==> eq) substitute.
Proof. intros ??????; now eapply congr_substitute. Qed.

Instance rcons_proper : Proper (eq ==> eq1 ==> eq1) rcons.
Proof. intros ??->???. now eapply congr_rcons. Qed.

Instance scons_proper : Proper (eq ==> eq1 ==> eq1) scons.
Proof. intros ?????. now eapply congr_scons. Qed.

Instance rscomp_proper : Proper (eq1 ==> eq1 ==> eq1) rscomp.
Proof. intros ??????; now eapply congr_rscomp. Qed.

Instance srcomp_proper : Proper (eq1 ==> eq1 ==> eq1) srcomp.
Proof. intros ??????; now eapply congr_srcomp. Qed.

Instance scomp_proper : Proper (eq1 ==> eq1 ==> eq1) scomp.
Proof. intros ??????; now eapply congr_scomp. Qed.

Instance rcomp_proper : Proper (eq1 ==> eq1 ==> eq1) rcomp.
Proof. intros ??????; now eapply congr_rcomp. Qed.

Instance up_ren_proper : Proper (eq1 ==> eq1) up_ren.
Proof. intros ????; now eapply congr_up_ren. Qed.

End CProperDecl.
Export(hints) CProperDecl.

Lemma rscomp_comp : `{rscomp a (rscomp b c) = rscomp (rcomp a b) c}.
Proof. reflexivity. Qed.
