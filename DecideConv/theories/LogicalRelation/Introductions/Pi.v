From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Transport Symmetry Transitivity Reduction Weakening sSProp.

Import UntypedNotations.
Import Props.Introductions.

(* Lemma PiImpredicativeRed
  `(RDom : Γ ⊩⟨ Large ⟩ Dom ≡ Dom' # s)
  `(RCod : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ⟨ρ⟩ ≡ Dom' ⟨ρ⟩ # s ⫽ (weakening RDom wf wfρ).(fst)),
      Δ ⊩⟨ Large ⟩ Cod⟨up_ren ρ⟩[a ..] ≡ Cod'⟨up_ren ρ⟩[a' ..] # sP)
  : Γ ⊩⟨ Large ⟩ tPi s Dom Cod ≡ tPi s Dom' Cod' # sP.
Proof. *)

Lemma PiRed
  `(RDom : Γ ⊩⟨ Large ⟩ Dom ≡ Dom' # s)
  `(RCod : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ⟨ρ⟩ ≡ Dom' ⟨ρ⟩ # s ⫽ (weakening RDom wf wfρ).(fst)),
      Δ ⊩⟨ Large ⟩ Cod⟨up_ren ρ⟩[a ..] ≡ Cod'⟨up_ren ρ⟩[a' ..] # sP)
  : Γ ⊩⟨ Large ⟩ tPi s Dom Cod ≡ tPi s Dom' Cod' # sP.
Proof.
  eassert _ as DomConv.
  { eapply LRToDecl. exact RDom. }

  apply convTySym in DomConv as DomConvSym.

  assert (decl (⊢ Γ)) as wf.
  { boundary. }

  eassert (decl (⊢ Γ ,, Dom # s)) as extwf.
  { eauto with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # s)) as extwfsym.
  { eauto with typing boundary. }

  assert (RCodNow := RCod (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0) ltac2:(apply ReflectVar0; reflexivity)).
  rasimpl in RCodNow.
  assert (CodConv := LRToDecl RCodNow).

  eapply (@Props.Substitution.chCtx ConvTy) in CodConv as CodConvSym
  > [|eapply Props.convctx_conv1; eassumption].
  apply convTySym in CodConvSym.

  destruct (decideSProp sP) as [isSProp|notSProp].
  + subst; eapply LR_PiImpredicative.
    1-2: econstructor > [ reflexivity | constructor |].
    1-2: refl; eapply convTyPi; eassumption.
    1: unshelve (eapply LRToDnTy) > [|tea].
    unshelve (eapply LRToDnTy) > [|tea].
  + eapply LR_Pi.
    1: now apply fromNeg.
    1-2: econstructor > [ reflexivity | constructor |].
    1-2: refl; eapply convTyPi; eassumption.
    - intros.
      eapply (RCod _ wf0 ρ _) in raa'.
      rasimpl in raa'.
      assumption.
Qed.

Lemma AppRed
  `(RFun : Γ ⊩⟨ Large ⟩ f ≡ f' ⦂ tPi s Dom Cod ≡ tPi s Dom' Cod' # sP ⫽ PiRed RDom RCod)
  `(RArg : Γ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ≡ Dom' # s ⫽ RDom)
  : ∑ (R : Γ ⊩⟨ Large ⟩ Cod[a ..] ≡ Cod'[a' ..] # sP),
    Γ ⊩⟨ Large ⟩ tApp s Dom Cod f a ≡ tApp s Dom' Cod' f' a' ⦂ Cod[a ..] ≡ Cod'[a' ..] # sP ⫽ R.
Proof.
  eassert _ as DomDnTy.
  { eapply LRToDnTy. exact RDom. }
  destruct DomDnTy as (? & DomDnTy).
  apply NTy.Correct in DomDnTy as DomConv. cbn in DomConv.

  apply NTy.Sym, NTy.Correct in DomDnTy as DomConvSym. cbn in DomConvSym.

  assert (decl (⊢ Γ)) as wf.
  { eauto with boundary. }

  eassert (decl (⊢ Γ ,, Dom # s)) as extwf.
  { eauto with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # s)) as extwfsym.
  { eauto with typing boundary. }

  eassert _ as CodDnTy.
  { eapply LRToDnTy. eapply (RCod (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0)).
    apply ReflectVar0. reflexivity. }
  destruct CodDnTy as (? & CodDnTy).
  rasimpl in CodDnTy.
  apply NTy.Correct in CodDnTy as CodConv. cbn in CodConv.

  apply NTy.Sym, NTy.Correct in CodDnTy as CodConvSym. cbn in CodConvSym.
  eapply (@Props.Substitution.chCtx ConvTy) in CodConvSym
  > [|eapply Props.convctx_conv1; eassumption].

  eassert _ as FunDnTm.
  { eapply Reify, RFun. }
  destruct FunDnTm as (? & ? & FunDnTm).

  apply NTm.Correct in FunDnTm as FunConv. cbn in FunConv.
  assert (FunConvSym := FunDnTm).
  sym in FunConvSym.
  apply NTm.Correct in FunConvSym. cbn in FunConvSym.

  eassert _ as ArgDnTm.
  { eapply Reify, RArg. }
  destruct ArgDnTm as (? & ? & ArgDnTm).

  apply NTm.Correct in ArgDnTm as ArgConv. cbn in ArgConv.
  assert (ArgConvSym := ArgDnTm).
  sym in ArgConvSym.
  apply NTm.Correct in ArgConvSym. cbn in ArgConvSym.

  eassert _ as K > [|exists (K a a' RArg)].
  1:{ intros ?? r.
      eapply irrelevance_eq, (RCod _ wf rid _) in r.
      rasimpl in r. assumption.
      1-2: rasimpl; reflexivity. }

  destruct (decideSProp sP) as [isSProp|notSProp].
  - subst; lr_easy_invert '(PiRed RDom RCod).
    cbn -[LR_PiImpredicative] in inv; rewrite inv in *; clear inv.
    enough ((Dom'0 = Dom')×(Cod'0 = Cod')) as (-> & ->).
    2:{ assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
      injection e; intros; now split. }

    lrrdecode (Some @RFun); destruct RFun.
    apply IrrelRed; eauto.
    all: tmcstr > [ eauto with boundary ..].

  - unshelve (lr_easy_invert '(PiRed RDom RCod)); tea.
    enough ((Dom'0 = Dom')×(Cod'0 = Cod')) as (-> & ->).
    2:{ assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
      injection e; intros; now split. }

    lrrdecode (Some @RFun).
    destruct RFun.
    eapply LR_RredstableR. eapply LR_RredstableL.
    eapply irrelevance_eq > [..|unshelve (eapply (do_app _ wf rid _ a a'))].
    1-2: rasimpl; reflexivity.
    eapply irrelevance_eq > [..|eassumption].
    1-2: rasimpl; reflexivity.
    all: rasimpl.
    + eapply redsAppCong, WfRedTm.red; tea.
    + apply convTmAppCong.
      * refl. eassumption.
      * refl. eassumption.
      * boundary.
      * refl. eassumption.
    + eapply redsAppCong, WfRedTm.red; tea.
    + apply convTmAppCong.
      * refl. eassumption.
      * refl. eassumption.
      * boundary.
      * refl. eassumption.
Qed.

Lemma LambdaRed
  `(RDom : Γ ⊩⟨ Large ⟩ Dom ≡ Dom' # s)
  `(RCod : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ⟨ρ⟩ ≡ Dom' ⟨ρ⟩ # s ⫽ (weakening RDom wf wfρ).(fst)),
      Δ ⊩⟨ Large ⟩ Cod⟨up_ren ρ⟩[a ..] ≡ Cod'⟨up_ren ρ⟩[a' ..] # sP)
  `(RBody : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(r : Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ _ ≡ _ # s ⫽ (weakening RDom wf wfρ).(fst)),
     Δ ⊩⟨ Large ⟩ t⟨up_ren ρ⟩[a ..] ≡ t'⟨up_ren ρ⟩[a' ..] ⦂ _ ≡ _ # sP ⫽ RCod wf wfρ r)
  : Γ ⊩⟨ Large ⟩ tLam t ≡ tLam t' ⦂ _ ≡ _ # sP ⫽ PiRed RDom (@RCod).
Proof.
  eassert _ as DomConv.
  { eapply LRToDecl. exact RDom. }

  apply convTySym in DomConv as DomConvSym.

  assert (decl (⊢ Γ)) as wf.
  { boundary. }

  eassert (decl (⊢ Γ ,, Dom # s)) as extwf.
  { eauto with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # s)) as extwfsym.
  { eauto with typing boundary. }

  eassert _ as CodConv.
  { eapply LRToDecl. eapply (RCod (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0)).
    apply ReflectVar0. reflexivity.  }
  rasimpl in CodConv.

  eapply (@Props.Substitution.chCtx ConvTy) in CodConv as CodConvSym
  > [|eapply Props.convctx_conv1; eassumption].
  apply convTySym in CodConvSym.

  eassert _ as BodyDnTm.
  { eapply Reify. unshelve (eapply (RBody (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0))).
    apply ReflectVar0; reflexivity. }
  destruct BodyDnTm as (? & ? & BodyDnTm).
  rasimpl in BodyDnTm.

  apply NTm.Correct in BodyDnTm as BodyConv. cbn in BodyConv.
  assert (BodyConvSym := BodyDnTm).
  sym in BodyConvSym.
  apply NTm.Correct in BodyConvSym. cbn in BodyConvSym.
  eapply (@Props.Substitution.chCtx ConvTm) in BodyConvSym
  > [|eapply Props.convctx_conv1; eassumption].

  destruct (decideSProp sP) as [isSProp|notSProp].
  1:{
    subst; lr_easy_invert '(PiRed RDom RCod).
    cbn -[LR_PiImpredicative] in inv; rewrite inv in *; clear inv.
    enough ((Dom'0 = Dom')×(Cod'0 = Cod')) as (-> & ->).
    2:{ assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
      injection e; intros; now split. }
    constructor; tmcstr; boundary.
  }

  unshelve (lr_easy_invert '(PiRed RDom RCod)); tea.
  enough ((Dom'0 = Dom')×(Cod'0 = Cod')) as (-> & ->).
  2:{ assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
    injection e; intros; now split. }

  lrrdecode None.
  econstructor; tea.
  - econstructor > [reflexivity | constructor |].
    apply convTmLam; refl; eassumption.
  - econstructor > [reflexivity | constructor |].
    apply convTmLam; refl; eassumption.
  - intros ?????? r.
    eapply LR_RredstableR. eapply LR_RredstableL.
    eapply irrelevance_eq. 3: unshelve (eapply (RBody _ wf0 _ wfρ a a')).
    1-2: rasimpl; reflexivity.
    eapply irrelevance; eassumption.
    + econstructor > [|constructor]. constructor.
    + cbn.
      assert (Cod [a .: rscomp ρ sid] = Cod ⟨ up_ren ρ ⟩ [a..]) as ->.
      { rasimpl. reflexivity. }
      apply convTmBeta.
      * ren > [eauto with boundary| |typeclasses eauto]. eapply LR_RToDecl in r. eauto with boundary typing.
      * eauto using LR_RToDecl with boundary.
    + econstructor > [|constructor]. constructor.
    + cbn.
      assert (Cod' [a' .: rscomp ρ sid] = Cod' ⟨ up_ren ρ ⟩ [a' ..]) as ->.
      { rasimpl. reflexivity. }
      apply convTmBeta.
      * wk > [eauto with boundary| |typeclasses eauto].
        apply wfCtxCons. wk; eauto with boundary; tc.
      * apply symmetry in r. eauto using LR_RToDecl with boundary.
Qed.

Lemma EtaRed
  `(RFun : Γ ⊩⟨ Large ⟩ f ≡ f' ⦂ tPi s Dom Cod ≡ tPi s Dom' Cod' # sP ⫽ PiRed RDom RCod)
  : Γ ⊩⟨ Large ⟩ f ≡ tLam (tApp s Dom'⟨↑⟩ Cod'⟨up_ren ↑⟩ f'⟨↑⟩ (tRel 0)) ⦂ _ ≡ _ # sP ⫽ PiRed RDom RCod.
Proof.
  eassert _ as DomDnTy.
  { eapply LRToDnTy. exact RDom. }
  destruct DomDnTy as (? & DomDnTy).
  apply NTy.Correct in DomDnTy as DomConv. cbn in DomConv.

  apply NTy.Sym, NTy.Correct in DomDnTy as DomConvSym. cbn in DomConvSym.

  assert (decl (⊢ Γ)) as wf.
  { eauto with boundary. }

  eassert (decl (⊢ Γ ,, Dom # s)) as extwf.
  { eauto with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # s)) as extwfsym.
  { eauto with typing boundary. }

  eassert _ as CodDnTy.
  { eapply LRToDnTy. eapply (RCod (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0)).
    apply ReflectVar0. reflexivity. }
  destruct CodDnTy as (? & CodDnTy).
  rasimpl in CodDnTy.
  apply NTy.Correct in CodDnTy as CodConv. cbn in CodConv.

  apply NTy.Sym, NTy.Correct in CodDnTy as CodConvSym. cbn in CodConvSym.
  eapply (@Props.Substitution.chCtx ConvTy) in CodConvSym
  > [|eapply Props.convctx_conv1; eassumption].

  eassert _ as FunDnTm.
  { eapply Reify, RFun. }
  destruct FunDnTm as (? & ? & FunDnTm).


  apply NTm.Correct in FunDnTm as FunConv. cbn in FunConv.
  assert (FunConvSym := FunDnTm).
  sym in FunConvSym.
  apply NTm.Correct in FunConvSym. cbn in FunConvSym.

  destruct (decideSProp sP) as [isSProp | notSProp].
  1:{
    subst; lr_easy_invert '(PiRed RDom RCod).
    cbn -[LR_PiImpredicative] in inv; rewrite inv in *; clear inv.
    enough ((Dom'0 = Dom')×(Cod'0 = Cod')) as (-> & ->).
    2:{ assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
      injection e; intros; now split. }
    lrrdecode (Some @RFun).
    destruct RFun.
    apply IrrelRed; eauto.
    tmcstr.
    assert (Cod' = Cod'⟨up_ren ↑⟩[(tRel 0) ..]) as Heq.
    { rasimpl. reflexivity. }
    rewrite Heq at 2.
    tmcstr.
    change (tPi _ _ _) with (tPi s Dom' Cod')⟨↑⟩.
    1: ren > [eassumption ..| typeclasses eauto].
    1: tmcstr > [assumption|solve_inctx ()].
  }

  unshelve (lr_easy_invert '(PiRed RDom RCod)); tea.
  enough ((Dom'0 = Dom')×(Cod'0 = Cod')) as (-> & ->).
  2:{ assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
    injection e; intros; now split. }

  lrrdecode (Some @RFun).
  destruct RFun.

  lrrdecode None.

  econstructor > [tea..|].
  - econstructor > [reflexivity|constructor; constructor|].
    eapply convTmRefl. apply wfTmLam.
    assert (Cod' = Cod'⟨up_ren ↑⟩[(tRel 0) ..]) as H.
    { rasimpl. reflexivity. }
    rewrite H at 2. clear H.
    apply wfTmApp.
    + change (tPi ?s ?a⟨_⟩ ?b⟨_⟩) with (tPi $s $a $b)⟨↑⟩. ren.
      * eauto with boundary.
      * eauto with typing.
      * typeclasses eauto.
    + apply wfTmVar. eauto with typing. solve_inctx ().
  - intros.
    eapply LR_RredstableR. eapply do_app.
    + econstructor > [eapply Deep.Beta|].
      fold rename; rasimpl; eapply redsAppCong; wk; tea; eapply WfRedTm.red; tea.
    + assert (Cod' [a' .: rscomp ρ sid] = Cod'⟨up_ren ρ⟩[a' ..]) as ->.
      { rasimpl. reflexivity. }
      apply convTmAppCong.
      * refl. sym. wk > [eassumption| assumption |typeclasses eauto].
      * refl. wk > [eassumption| |typeclasses eauto].
        apply wfCtxCons. wk; eauto with boundary; tc.
      * trans > [sym|].
        cbn.
        assert (Dom'⟨↑⟩⟨up_ren ρ⟩ = Dom'⟨ρ⟩⟨↑⟩) as ->.
        { rasimpl. reflexivity. }
        assert (Cod'⟨up_ren ↑⟩⟨up_ren (up_ren ρ)⟩ = Cod'⟨up_ren ρ⟩⟨up_ren ↑⟩) as ->.
        { rasimpl. reflexivity. }
        assert (f'⟨↑⟩⟨up_ren ρ⟩ = f'⟨ρ⟩⟨↑⟩) as ->.
        { rasimpl. reflexivity. }
        sym; apply convTmEta > [|reflexivity].
        all: Control.enter (fun () => change (tPi _ _ _) with (tPi s Dom' Cod')⟨ρ⟩).
        all: wk > [|tea|tc].
        all: boundary.
      * apply symmetry in raa'. refl. eapply LR_RToDecl. eassumption.
Qed.

Lemma BetaRed
  `(RDom : Γ ⊩⟨ Large ⟩ Dom ≡ Dom' # s)
  `(RCod : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ⟨ρ⟩ ≡ Dom' ⟨ρ⟩ # s ⫽  (weakening RDom wf wfρ).(fst)),
      Δ ⊩⟨ Large ⟩ Cod⟨up_ren ρ⟩[a ..] ≡ Cod'⟨up_ren ρ⟩[a' ..] # sP)
  `(RBody : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(r : Δ ⊩⟨ Large ⟩ a ≡ a' ⦂ _ ≡ _ # s ⫽ (weakening RDom wf wfρ).(fst)),
     Δ ⊩⟨ Large ⟩ t⟨up_ren ρ⟩[a ..] ≡ t'⟨up_ren ρ⟩[a' ..] ⦂ _ ≡ _ # sP ⫽ RCod wf wfρ r)
  `(RArg : Γ ⊩⟨ Large ⟩ a ≡ a' ⦂ Dom ≡ Dom' # s ⫽ RDom)
  : ∑ (R : Γ ⊩⟨ Large ⟩ Cod[a ..] ≡ Cod'[a' ..] # sP),
    Γ ⊩⟨ Large ⟩ tApp s Dom Cod (tLam t) a ≡ t'[a' ..] ⦂ Cod[a ..] ≡ Cod'[a' ..] # sP ⫽ R.
Proof.
  eassert _ as DomConv.
  { eapply LRToDecl. exact RDom. }

  apply convTySym in DomConv as DomConvSym.

  assert (decl (⊢ Γ)) as wf.
  { boundary. }

  eassert (decl (⊢ Γ ,, Dom # s)) as extwf.
  { eauto with typing boundary. }

  eassert (decl (⊢ Γ ,, Dom' # s)) as extwfsym.
  { eauto with typing boundary. }

  eassert _ as CodConv.
  { eapply LRToDecl. eapply (RCod (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0)).
    apply ReflectVar0. reflexivity.  }
  rasimpl in CodConv.

  eapply (@Props.Substitution.chCtx ConvTy) in CodConv as CodConvSym
  > [|eapply Props.convctx_conv1; eassumption].
  apply convTySym in CodConvSym.

  eassert _ as BodyDnTm.
  { eapply Reify. unshelve (eapply (RBody (Γ ,, Dom # s) extwf S _ (tRel 0) (tRel 0))).
    apply ReflectVar0; reflexivity. }
  destruct BodyDnTm as (? & ? & BodyDnTm).
  rasimpl in BodyDnTm.

  apply NTm.Correct in BodyDnTm as BodyConv. cbn in BodyConv.
  assert (BodyConvSym := BodyDnTm).
  sym in BodyConvSym.
  apply NTm.Correct in BodyConvSym. cbn in BodyConvSym.
  eapply (@Props.Substitution.chCtx ConvTm) in BodyConvSym
  > [|eapply Props.convctx_conv1; eassumption].

  eassert _ as ArgDnTm.
  { eapply Reify, RArg. }
  destruct ArgDnTm as (? & ? & ArgDnTm).

  apply NTm.Correct in ArgDnTm as ArgConv. cbn in ArgConv.
  assert (ArgConvSym := ArgDnTm).
  sym in ArgConvSym.
  apply NTm.Correct in ArgConvSym. cbn in ArgConvSym.

  eassert _ as K > [|exists (K a a' RArg)].
  - intros ?? r.
    eapply irrelevance_eq, (RCod _ wf rid _) in r.
    rasimpl in r. assumption.
    1-2: rasimpl; reflexivity.
  - eassert _ as RCod'.
    2: eassert (LR_R (PiRed RDom RCod') (tLam t) (tLam t')) as H.
    { intros * r. eapply (RCod _ wf0). eapply transportL. eassumption. }
    { eapply LambdaRed. intros *. eapply irrelevance.
      unshelve (eapply (RBody _ wf0)). eapply transportL. eassumption. }
    eapply transportL in H as H'.
    assert (H'' := AppRed (RDom := RDom) (RCod := RCod) H' RArg).
    destruct H'' as (? & rtot).
    eapply LR_RantiredstableR.
    eapply irrelevance. eassumption.
    + econstructor > [|constructor]. constructor.
    + apply convTmBeta.
      * eauto with boundary.
      * eauto with boundary.
Qed.
