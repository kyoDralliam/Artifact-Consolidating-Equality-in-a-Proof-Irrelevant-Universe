From MetaMLTT Require Import Prelude Syntax.


Import UntypedNotations.

Inductive context :=
| nil : context
| snoc : context -> tm -> sort -> context.

Derive NoConfusion EqDec for context.

Fixpoint app Δ Γ := match Γ with
| nil => Δ
| snoc Γ A s => snoc (app Δ Γ) A s
end.

Fixpoint length Δ := match Δ with
| nil => 0
| snoc Γ _ _ => S (length Γ)
end.

Abbreviation ε := nil.
Notation "Γ ,, A # s" := (snoc Γ A s) (left associativity, at level 50, A at level 40).
Notation "Γ ,,, Δ" := (app Γ Δ) (left associativity, at level 50).

Lemma app_assoc Γ Δ Ξ : (Γ ,,, Δ) ,,, Ξ = Γ ,,, (Δ ,,, Ξ).
Proof.
  induction Ξ in Γ, Δ |- *.
  - reflexivity.
  - cbn. f_equal. apply IHΞ.
Qed.

Lemma length_app Γ Δ : length (Γ ,,, Δ) = length Γ + length Δ.
Proof.
  induction Δ in Γ |- *.
  - apply plus_n_O.
  - cbn. rewrite <- plus_n_Sm, IHΔ. reflexivity.
Qed.

Inductive in_ctx : forall (Γ : context) (n : nat) (ty : tm) (s : sort), Type :=
| here
  : `{in_ctx (Γ ,, A # s) 0 A⟨↑⟩ s}

| there
  `(in_ctx Γ n A s)
  : `{in_ctx (Γ ,, B # s') (S n) A⟨↑⟩ s}

.

Existing Class in_ctx.

Ltac2 solve_inctx () :=
  lazy_match! goal with
  | [|- in_ctx ?Γ ?n ?outTy ?outS] =>
      if Constr.is_evar outTy then () else
      refine '(eq_rect _ (fun T => in_ctx $Γ $n T $outS) _ $outTy _) > [Control.shelve ()| ..]
  end > [repeat econstructor; fail|..]; now try (rasimpl).

Hint Extern 2 (in_ctx _ _ _ _) => solve_inctx () : typeclass_instances.

Derive Signature for in_ctx.

Lemma in_ctx_det `(H1 : in_ctx Γ n A s) `(H2 : in_ctx Γ n B s') : B = A × s' = s.
Proof.
  induction H1 in B, H2 |- *; dependent destruction H2.
  - split; reflexivity.
  - specialize (IHin_ctx _ H2).
    destruct IHin_ctx as (-> & ->).
    split; reflexivity.
Qed.

Goal forall Γ A s B s', in_ctx (Γ ,, A # s ,, B # s') 1 A⟨↑ >>r ↑⟩ s.
Proof.
  intros *.
  solve_inctx ().
Qed.