From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Telescope Transport Symmetry Transitivity Reduction sSProp.

Import UntypedNotations.
Import Props.Introductions.

Lemma EmptyRed s
  `(decl (⊢ Γ))
  : Γ ⊩⟨ Large ⟩ tEmpty ≡ tEmpty # s.
Proof.
  eapply LR_Empty; econstructor > [reflexivity | constructor|].
  all: apply convTyRefl; eauto with typing.
Qed.


Lemma EmptyElimRed s
  `(wf : decl (⊢ Γ))
  `(allowed_elimination elimkind.Explosion s sP)
  `(RP : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ) `(Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tEmpty ≡ tEmpty # s ⫽ EmptyRed s wf),
      Δ ⊩⟨ Large ⟩ P[rscomp (up_ren ρ) n ..] ≡ P'[rscomp (up_ren ρ) n' ..] # sP)
  `(Rn : Γ ⊩⟨ Large ⟩ t ≡ t' ⦂ tEmpty ≡ tEmpty # s ⫽ EmptyRed s wf)
  : ∑ (R : Γ ⊩⟨ Large ⟩ P[t ..] ≡ P'[t' ..] # sP), Γ ⊩⟨ Large ⟩ tEmptyElim s P t ≡ tEmptyElim s P' t' ⦂ P [t ..] ≡ P' [t' ..] # sP ⫽ R.
Proof.
  (eassert _ as K > [|exists (K t t' Rn)]).
  intros ?? Rn'; eapply (RP _ wf rid _) in Rn'; rasimpl in Rn'. assumption.
  remember (EmptyRed s wf) as U eqn: HeqU. clear HeqU.

  assert (UU := LR_easy_invert U). destruct UU as (lred & rred & eq).
  subst U.

  assert (decl (⊢ Γ ,, tEmpty # s)) as extwf.
  { apply wfCtxCons. eauto with typing. }

  eassert _ as PDnTy.
  { eapply LRToDnTy.
    unshelve (eapply (RP _ extwf S _ (tRel 0) (tRel 0))).
    apply ReflectVar0; reflexivity. }
  destruct PDnTy as (? & PDnTy).
  rasimpl in PDnTy.
  apply NTy.Correct in PDnTy as Pconv.
  cbn in Pconv.

  apply convTySym in Pconv as Pconvsym.

  set (Rn' := Rn).
  induction Rn.
  - assert (LR_R (EmptyRed s wf) tne t') as mixedred.
    { lr_easy_invert '(EmptyRed s wf).
      econstructor; tea.
      econstructor > [reflexivity| constructor; eapply NeTm.Whne; tea|].
      refl. sym. boundary.
      }
    eapply LR_RredstableR. eapply LR_RredstableL.
    eapply (Reflect _ (a := tEmptyElim s P tne) (b := tEmptyElim s P' une)).
    + eapply EmptyElimNe; tea.
      eapply LRToDecl, transitivity > [|apply symmetry]; eapply K, irrelevance; eassumption.
    + eapply redsEmptyElimCong; tea. eapply WfRedTm.red; tea.
    + eapply convTmEmptyElimCong.
      * assumption.
      * boundary.
      * refl. eassumption.
    + eapply redsEmptyElimCong; tea. eapply WfRedTm.red; tea.
    + eapply convTmEmptyElimCong.
      * assumption.
      * boundary.
      * refl. eassumption.
  - unshelve (eapply (Reflect _ ( EmptyElimNeFromSProp _ _ _ _ _ _))); tea.
    tmcstr; eapply (@derivation_subst WfTy) > [| eapply wf_subst_single]; boundary.
Qed.
