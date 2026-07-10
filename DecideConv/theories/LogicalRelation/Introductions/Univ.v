From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Telescope Transport Symmetry Transitivity Reduction Weakening.

Import UntypedNotations.
Import Props.Introductions.

Lemma UnivRed s
  `(decl (⊢ Γ))
  : Γ ⊩⟨ Large ⟩ tU s ≡ tU s # sType.
Proof.
  eapply LR_U; now apply redUU.
Qed.

Lemma LRSmallToDeclUniv `(RAB : Γ ⊩⟨Small⟩ A ≡ B # s) : ⟦Γ ⊢ A ≡ B ⦂ tU s # sType⟧.
Proof.
  pose (LRToDecl RAB).
  assert (wf : ⟦⊢ Γ⟧) by boundary.
  assert (Γ ⊩⟨Large⟩ A ≡ B ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf).
  { lr_easy_invert '(UnivRed s wf). exact RAB. }
  eapply LR_RToDecl; eassumption.
Qed.

Lemma ElRed
  `(wf : decl (⊢ Γ))
  `(RAB : Γ ⊩⟨ Large ⟩ A ≡ B ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf)
  : Γ ⊩⟨ Large ⟩ A ≡ B # s.
Proof.
  lr_easy_invert '(UnivRed s wf).
  lrrdecode (Some @RAB).
  apply LR_tobig.
  assumption.
Qed.

Lemma SmallEmptyRed s
  `(wf : decl (⊢ Γ))
  : Γ ⊩⟨ Large ⟩ tEmpty ≡ tEmpty ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf.
Proof.
  lr_easy_invert '(UnivRed s wf).
  lrrdecode None.

  eapply LR_Empty.
  1-2: econstructor > [reflexivity | constructor|].
  1-2: apply convTmRefl; eauto with typing.
Qed.

Lemma SmallNatRed s
  `(wf : decl (⊢ Γ))
  : Γ ⊩⟨ Large ⟩ tNat ≡ tNat ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf.
Proof.
  lr_easy_invert '(UnivRed s wf).
  lrrdecode None.

  eapply LR_Nat.
  1-2: econstructor > [reflexivity | constructor|].
  1-2: apply convTmRefl; eauto with typing.
Qed.

Lemma SmallPiRed
  `(wf : decl (⊢ Γ))
  `(RDom : Γ ⊩⟨ Large ⟩ Dom ≡ Dom' ⦂ tU sD ≡ tU sD # sType ⫽ UnivRed sD wf)
  `(RCod : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ⟨ρ⟩ ≡ Dom' ⟨ρ⟩ # sD ⫽ (weakening (ElRed _ RDom) wf wfρ).(fst)),
      Δ ⊩⟨ Large ⟩ Cod⟨up_ren ρ⟩[a ..] ≡ Cod'⟨up_ren ρ⟩[a' ..] ⦂ _ ≡ _ # sType ⫽ UnivRed s wf)
   : Γ ⊩⟨ Large ⟩ tPi sD Dom Cod ≡ tPi sD Dom' Cod' ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf.
Proof.
  eassert _ as DomConv.
  { eapply LR_RToDecl. exact RDom. }

  apply convTmSym in DomConv as DomConvSym.

  eassert (decl (⊢ Γ ,, Dom # sD)) as extwf.
  { eauto using wfTyEl with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # sD)) as extwfsym.
  { eauto using wfTyEl with typing boundary. }

  assert (RCodNow := RCod (Γ ,, Dom # sD) extwf S _ (tRel 0) (tRel 0) ltac2:(apply ReflectVar0; reflexivity)).
  rasimpl in RCodNow.
  assert (CodConv := LR_RToDecl _ RCodNow).

  eapply (@Props.Substitution.chCtx ConvTm) in CodConv as CodConvSym
  > [|eapply Props.convctx_conv1; apply convTyEl; eassumption].
  apply convTmSym in CodConvSym.

  lr_easy_invert '(UnivRed s wf).
  lrrdecode None.

  destruct (decideSProp s) as [isSProp|notSProp].
  + eapply Reify in RCodNow; destruct RCodNow as (?&?&dnCod).
    subst; eapply LR_PiImpredicative.
    1,2: econstructor > [reflexivity | constructor|]; apply convTmPi; refl; eassumption.
    - unshelve (eapply LRToDnTy) >[|eapply ElRed; tea].
    - assert (dnU := Deep.Boundary (Deep.left _ _ dnCod)); cbn in dnU.
      apply Deep.Det in dnU; cbn in dnU.
      unshelve (especialize (dnU (tU sSProp) _); subst; tea).
      eapply Deep.nftyToNty; econstructor.
      eapply NTm.Correct in dnCod; boundary.
  + unshelve (eapply LR_Pi). 1-5: Control.shelve (). 1-4: ltac1:(cycle 1).
    - now apply fromNeg.
    - econstructor > [reflexivity | constructor|].
      apply convTmPi; refl; eassumption.
    - econstructor > [reflexivity | constructor|].
      apply convTmPi; refl; eassumption.
    - intros **.
      clear RCod.
      lr_easy_invert '(UnivRed sD wf).
      eapply weakening > [eassumption| |]; assumption.
    - intros * r.
      eapply irrelevance in r.
      apply (RCod _ wf0 ρ _) in r.

      lr_easy_invert '(UnivRed s wf0).
      lrrdecode (Some @r).
      rasimpl in r.
      assumption.
Qed.

Lemma ImpredicativePiRed
  `(wf : decl (⊢ Γ))
  `(RDom : Γ ⊩⟨ Large ⟩ Dom ≡ Dom' # sD )
  `(RCod : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ⟨ρ⟩ ≡ Dom' ⟨ρ⟩ # sD ⫽ (weakening RDom wf wfρ).(fst)),
      Δ ⊩⟨ Large ⟩ Cod⟨up_ren ρ⟩[a ..] ≡ Cod'⟨up_ren ρ⟩[a' ..] ⦂ _ ≡ _ # sType ⫽ UnivRed sSProp wf)
   : Γ ⊩⟨ Large ⟩ tPi sD Dom Cod ≡ tPi sD Dom' Cod' ⦂ tU sSProp ≡ tU sSProp # sType ⫽ UnivRed sSProp wf.
Proof.
  eassert _ as DomConv.
  { eapply LRToDecl. exact RDom. }

  apply convTySym in DomConv as DomConvSym.

  eassert (decl (⊢ Γ ,, Dom # sD)) as extwf.
  { eauto with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # sD)) as extwfsym.
  { eauto with typing boundary. }

  assert (RCodNow := RCod (Γ ,, Dom # sD) extwf S _ (tRel 0) (tRel 0) ltac2:(apply ReflectVar0; reflexivity)).
  rasimpl in RCodNow.
  assert (CodConv := LR_RToDecl _ RCodNow).

  eapply (@Props.Substitution.chCtx ConvTm) in CodConv as CodConvSym
  > [|eapply Props.convctx_conv1; eassumption].
  apply convTmSym in CodConvSym.

  lr_easy_invert '(UnivRed sSProp wf).
  lrrdecode None.

  eapply Reify in RCodNow; destruct RCodNow as (?&?&dnCod).
  eapply LR_PiImpredicative.
  1,2: econstructor > [reflexivity | constructor|]; apply convTmPiImpredicative; refl; eassumption.
  - unshelve (eapply LRToDnTy) >[|tea].
  - assert (dnU := Deep.Boundary (Deep.left _ _ dnCod)); cbn in dnU.
    apply Deep.Det in dnU; cbn in dnU.
    unshelve (especialize (dnU (tU sSProp) _); subst; tea).
    eapply Deep.nftyToNty; econstructor.
    eapply NTm.Correct in dnCod; boundary.
Qed.



Lemma SmallIdTypeRed
  `(wf : decl (⊢ Γ))
  `(Rlhs : Γ ⊩⟨ Large ⟩ A ≡ A' ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf)
  `(Rrhs : Γ ⊩⟨ Large ⟩ B ≡ B' ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf)
  : Γ ⊩⟨ Large ⟩ tIdType s A B ≡ tIdType s A' B' ⦂ tU sSProp ≡ tU sSProp # sType ⫽ UnivRed sSProp wf.
Proof.
  eassert _ as tAA'. { eapply (LR_RToDecl _ Rlhs). }
  eassert _ as tBB'. { eapply (LR_RToDecl _ Rrhs). }
  lr_easy_invert '(UnivRed sSProp wf).
  lrrdecode None.
  eapply LR_IdType.
  - econstructor > [reflexivity | constructor |].
    apply convTmIdType ; refl ; eassumption.
  - econstructor > [reflexivity | constructor |].
    apply convTmIdType ; refl ; apply convTmSym ; eassumption.
  - clear lred rred. lr_easy_invert '(UnivRed s wf).
    lrrdecode (Some @Rlhs). eassumption.
  - clear lred rred. lr_easy_invert '(UnivRed s wf).
    lrrdecode (Some @Rrhs). eassumption.
Qed.

Lemma SmallIdRed
  `(wf : decl (⊢ Γ))
  `(RtyA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(RtyB : Γ ⊩⟨ Large ⟩ A ≡ B ⦂ tU s ≡ tU s # sType ⫽ UnivRed s wf)
  `(Rlhs : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RtyA)
  `(Rrhs : Γ ⊩⟨ Large ⟩ y ≡ y' ⦂ A ≡ A' # s ⫽ RtyA)
  : Γ ⊩⟨ Large ⟩ tId s A x y ≡ tId s B x' y' ⦂ tU sSProp ≡ tU sSProp # sType ⫽ UnivRed sSProp wf.
Proof.
  eassert _ as tAB. { eapply (LR_RToDecl _ RtyB). }
  eassert _ as tABl. { eapply (LRToDecl (ElRed wf RtyB)). }
  eassert _ as tx. { eapply (LR_RToDecl _ Rlhs). }
  eassert _ as ty. { eapply (LR_RToDecl _ Rrhs). }

  eassert _ as RtyB'. { exact (ElRed wf RtyB). }
  assert (Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ B # s ⫽ RtyB') as Rlhs'.
  { eapply (transportR _ RtyB'). exact Rlhs. }
  assert (Γ ⊩⟨ Large ⟩ y ≡ y' ⦂ A ≡ B # s ⫽ RtyB') as Rrhs'.
  { eapply (transportR _ RtyB'). exact Rrhs. }
  lr_easy_invert '(UnivRed sSProp wf). lrrdecode None. clear lred rred.
  lr_easy_invert '(UnivRed s wf). lrrdecode (Some @RtyB).
  clear lred rred RtyA Rlhs Rrhs RtyA'.

  eapply LR_Id with (Rty := RtyB).
  - econstructor > [reflexivity | constructor |].
    apply convTmId ; refl ; eassumption.
  - econstructor > [reflexivity | constructor |]. apply convTmId ; refl.
    * apply convTmSym ; eassumption.
    * eapply convTmSym. unshelve (eapply convTmConv) > [|eassumption|eassumption].
    * eapply convTmSym. unshelve (eapply convTmConv) > [|eassumption|eassumption].
  - eapply irrelevance. eassumption.
  - eapply irrelevance. eassumption.
Qed.

