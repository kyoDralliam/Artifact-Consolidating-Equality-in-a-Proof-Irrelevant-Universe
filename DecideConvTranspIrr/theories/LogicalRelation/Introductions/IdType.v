From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Transport Symmetry Transitivity Reduction Weakening sSProp.
From MetaMLTT.LogicalRelation.Introductions Require Import Convert.

Import UntypedNotations.
Import Props.Introductions.

Lemma IdTypeRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(RB : Γ ⊩⟨ Large ⟩ B ≡ B' # s)
  : Γ ⊩⟨ Large ⟩ tIdType s A B ≡ tIdType s A' B' # sSProp.
Proof.
  eassert _ as tAA'. { eapply (LRToDecl RA). }
  eassert _ as tBB'. { eapply (LRToDecl RB). }
  unshelve (eapply (LR_IdType _ _ RA RB)).
  - econstructor > [reflexivity | constructor |].
    eapply convTyIdType ; refl ; eassumption.
  - econstructor > [reflexivity | constructor |].
    eapply convTyIdType ; refl ; eapply convTySym ; eassumption.
Qed.

Lemma IdTypeReflRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  : Γ ⊩⟨ Large ⟩ tIdTypeRefl s A ≡ tIdTypeRefl s A' ⦂ _ ≡ _ # sSProp ⫽ IdTypeRed RA RA.
Proof.
  lr_easy_invert '(IdTypeRed RA RA).
  assert (Γ ⊢⟨ Large ⟩ tIdType s A A ↝* tIdType s A A # sSProp) as lred2.
  { exact lred. }
  assert (Γ ⊢⟨ Large ⟩ tIdType s A' A' ↝* tIdType s lhsB rhsB # sSProp) as rred2.
  { exact rred. }
  enough ((A' = lhsB)×(A' = rhsB)) as (H1 & H2).
  2:{ assert (e := WfRedTyPrc.NoRed rred2 ltac2:(constructor)).
      injection e; intros; now split. }
  destruct H1. destruct H2.
  lrrdecode None. eapply (LR_IdType_R (lred := lred2) (rred := rred2) (Rlhs := RA) (Rrhs := RA)). split.
  - eapply wfTmIdTypeRefl. apply LRToDecl in RA. boundary.
  - eapply wfTmIdTypeRefl. apply LRToDecl in RA. boundary.
Qed.

Lemma IdRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(RB : Γ ⊩⟨ Large ⟩ A ≡ B # s)
  `(Rx : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RA)
  `(Ry : Γ ⊩⟨ Large ⟩ y ≡ y' ⦂ A ≡ A' # s ⫽ RA)
  : Γ ⊩⟨ Large ⟩ tId s A x y ≡ tId s B x' y' # sSProp.
Proof.
  apply (transportR RA RB) in Rx.
  apply (transportR RA RB) in Ry.
  eassert _ as tAB. { eapply (LRToDecl RB). }
  eassert _ as tx. { eapply (LR_RToDecl _ Rx). }
  eassert _ as ty. { eapply (LR_RToDecl _ Ry). }
  unshelve (eapply (LR_Id _ _ RB Rx Ry)).
  - econstructor > [reflexivity | constructor |].
    eapply convTyId ; refl ; eassumption.
  - econstructor > [reflexivity | constructor |]. eapply convTyId ; refl.
    * eapply convTySym ; eassumption.
    * eapply convTmSym. unshelve (eapply convTmConv) > [|eassumption|eassumption].
    * eapply convTmSym. unshelve (eapply convTmConv) > [|eassumption|eassumption].
Qed.

Lemma IdReflRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(Rx : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RA)
  : Γ ⊩⟨ Large ⟩ tIdRefl s A x ≡ tIdRefl s A' x' ⦂ _ ≡ _ # sSProp ⫽ IdRed RA RA Rx Rx.
Proof.
  lr_easy_invert '(IdRed RA RA Rx Rx).
  assert (Γ ⊢⟨ Large ⟩ tId s A x x ↝* tId s A x x # sSProp) as lred2.
  { exact lred. }
  assert (Γ ⊢⟨ Large ⟩ tId s A' x' x' ↝* tId s tyB lhsB rhsB # sSProp) as rred2.
  { exact rred. }
  enough ((A' = tyB)×(x' = lhsB)×(x' = rhsB)) as (H1 & H2 & H3).
  2:{ assert (e := WfRedTyPrc.NoRed rred2 ltac2:(constructor)).
      injection e; intros; now split. }
  destruct H1. destruct H2. destruct H3.
  lrrdecode None. eapply (LR_Id_R (lred := lred2) (rred := rred2) (Rty := RA) (Rlhs := Rx) (Rrhs := Rx)). split.
  - eapply wfTmIdRefl.
    + clear Rx. apply LRToDecl in RA. boundary.
    + apply LR_RToDecl in Rx. boundary.
  - eapply wfTmIdRefl.
    + clear Rx. apply LRToDecl in RA. boundary.
    + apply LR_RToDecl in Rx. apply LRToDecl in RA. eapply (convTmConv Rx) in RA. boundary.
Qed.

Lemma convTmCastConvert
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  `(⟦ Γ ⊢ p ⦂ tIdType s A B # sSProp ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ≡ tConvert s A B x ⦂ B # s ⟧.
Proof.
  trans > [eapply convTmCastDiag ; tea| sym; eapply convTmConvert ; tea].
Qed.

Lemma CastRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(RB : Γ ⊩⟨ Large ⟩ B ≡ B' # s)
  `(Rp : Γ ⊩⟨ Large ⟩ p ≡ p' ⦂ tIdType s A B ≡ tIdType s A' B' # sSProp ⫽ IdTypeRed RA RB)
  `(Rx : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RA)
  : Γ ⊩⟨ Large ⟩ tCast s A B p x ≡ tCast s A' B' p' x' ⦂ B ≡ B' # s ⫽ RB.
Proof.
  eassert _ as dxA. { exact (Reify RA Rx). } destruct dxA as (nfA, (nfx, dxA)).
  eassert (Γ ⊢ A ⇓[ nfA ] A' # s) as dA.
  { destruct dxA as (dxA, dxA'). split > [now apply Deep.Boundary in dxA|now apply Deep.Boundary in dxA']. }
  eassert _ as dB. { exact (LRToDnTy RB). } destruct dB as (nfB, dB).
  assert (Γ ⊢ tIdType s A B ⇓[ tIdType s nfA nfB ] tIdType s A' B' # sSProp) as dId.
  { pose (LRToDecl (IdTypeRed RA RB)). eapply (NTyPrc.IdType (l := Large)) > [ | | exact dA | exact dB ].
    - econstructor. apply Deep.RedNoStep.
      econstructor. apply convTyRefl. boundary.
    - econstructor. apply Deep.RedNoStep.
      econstructor. apply convTyRefl. boundary. }

  assert ({ nfA = nfB } + { nfA <> nfB }) as dicho. { eapply tm_eqdec. }
  destruct dicho as [ eq | neq ].

  (* Option 1 : A and B are convertible and cast reduces to convert *)
  - destruct eq. destruct dA as (dA, dA'). destruct dB as (dB, dB').
    assert (decl (Γ ⊢ A ≡ B # s)) as eAB. { eapply (Deep.toConv dA _ dB). }
    assert (decl (Γ ⊢ A' ≡ B' # s)) as eAB'. { eapply (Deep.toConv dA' _ dB'). }
    assert (Rconv := convertRed RA RB eAB Rx).
    unshelve (eapply (LR_Rredstable RB _ _ _ _ Rconv)).
    + eapply Deep.RedStep > [| apply Deep.RedNoStep].
      econstructor > [ exact dA | exact dB | reflexivity ].
    + eapply Deep.RedStep > [| apply Deep.RedNoStep].
      econstructor > [ exact dA' | exact dB' | reflexivity ].
    + eapply convTmCastConvert ; tea.
      * pose (LR_RToDecl (IdTypeRed RA RB) Rp). boundary.
      * pose (LR_RToDecl RA Rx). boundary.
    + eapply convTmCastConvert ; tea.
      * unshelve (eapply (wfTmConv _ (LRToDecl (IdTypeRed RA RB)))).
        pose (LR_RToDecl (IdTypeRed RA RB) Rp). boundary.
      * unshelve (eapply (wfTmConv _ (LRToDecl RA))).
        pose (LR_RToDecl RA Rx). boundary.

  (* Option 2 : A and B are not convertible and cast is neutral *)
  - destruct dA as (dA, dA'). destruct dB as (dB, dB'). destruct dxA as (dxA, dxA').
    eapply (Reflect RB (neu := tCast s nfA nfB (dummyNf (tIdType s nfA nfB)) nfx)). split.
    + econstructor ; eauto.
      * apply Deep.IrrelTm. now destruct dId.
        pose (LR_RToDecl (IdTypeRed RA RB) Rp). boundary.
      * apply convTyRefl. pose (LRToDecl RB). boundary.
    + econstructor ; eauto.
      * apply Deep.IrrelTm. now destruct dId.
        unshelve (eapply (wfTmConv _ (LRToDecl (IdTypeRed RA RB)))).
        pose (LR_RToDecl (IdTypeRed RA RB) Rp). boundary.
      * apply (LRToDecl RB).
Qed.

Lemma CastReflRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(RAB : Γ ⊩⟨ Large ⟩ A ≡ B # s)
  `(Hp : decl (Γ ⊢ p ⦂ tIdType s A B # sSProp))
  `(Rx : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RA)
  : Γ ⊩⟨ Large ⟩ tCast s A B p x ≡ x' ⦂ A ≡ A' # s ⫽ RA.
Proof.
  eassert _ as dxA. { exact (Reify RA Rx). } destruct dxA as (nfA, (nfx, dxA)).
  eassert (Γ ⊢ A ⇓[ nfA ] A' # s) as dA.
  { destruct dxA as (dxA, dxA'). split > [now apply Deep.Boundary in dxA|now apply Deep.Boundary in dxA']. }
  eassert (Γ ⊢ A ⇓[ nfA ] B # s) as dB.
  { pose (LRToDnTy RAB) as d. destruct d as (nfB , (dA2 , dB)). destruct dA as (dA, _). split; tea.
    replace nfA with nfB; tea. now eapply (Deep.Det dA2 _ dA). }

  destruct dA as (dA, dA'). destruct dB as (_, dB).
  assert (Hconv := convertIdRed RAB RA Rx).
  unshelve (eapply (LR_Rredstable RA _ _ _ _ Hconv)).
  + eapply Deep.RedStep > [| apply Deep.RedNoStep].
    eapply Deep.CastRule > [ exact dA | exact dB | reflexivity ].
  + apply Deep.RedNoStep.
  + unshelve (eapply (convTmConv _ (convTySym (LRToDecl RAB)))).
    eapply convTmCastConvert ; tea.
    * exact (LRToDecl RAB).
    * pose (LR_RToDecl RA Rx). boundary.
  + eapply convTmRefl. unshelve (eapply (wfTmConv _ (LRToDecl RA))).
    pose (LR_RToDecl RA Rx). boundary.
Qed.

Lemma convTmTranspConvert
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ⊢ h ⦂ P[x..] # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  `(⟦ Γ ⊢ x ≡ y ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tTransp s A x sP P h y p ≡ tConvert sP P[x..] P[y..] h ⦂ P[y..] # sP ⟧.
Proof.
  trans > [eapply convTmTranspDiag ; tea| sym; eapply convTmConvert ; tea]; eauto.
  eauto using exy_to_ePxy.
Qed.

Lemma irrelevance_up_to_eq
  `(Γ ⊩⟨ l ⟩ x ≡ y ⦂ A ≡ B # s ⫽ r)
  `(A = A')
  `(B = B')
  : `(Γ ⊩⟨ l ⟩ x ≡ y ⦂ A' ≡ B' # s ⫽ r').
Proof.
  intros.
  subst.
  eapply irrelevance; tea.
Qed.

Lemma TranspRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(Rx : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RA)
  `(RP : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
      `(Δ ⊩⟨ Large ⟩ y ≡ y' ⦂ A⟨ρ⟩ ≡ A'⟨ρ⟩ # s ⫽ fst (weakening RA wf wfρ)),
      Δ ⊩⟨ Large ⟩ P[y .:s ρ] ≡ P'[y' .:s ρ] # sP)
  `(RPx : Γ ⊩⟨ Large ⟩ P[x..] ≡ P'[x'..] # sP)
  `(Rh : Γ ⊩⟨ Large ⟩ h ≡ h' ⦂ P[x..] ≡ P'[x'..] # sP ⫽ RPx)
  `(Ry : Γ ⊩⟨ Large ⟩ y ≡ y' ⦂ A ≡ A' # s ⫽ RA)
  `(RPy : Γ ⊩⟨ Large ⟩ P[y..] ≡ P'[y'..] # sP)
  `(Rp : Γ ⊩⟨ Large ⟩ p ≡ p' ⦂ tId s A x y ≡ tId s A' x' y' # sSProp ⫽ IdRed RA RA Rx Ry)
  : Γ ⊩⟨ Large ⟩ tTransp s A x sP P h y p ≡ tTransp s A' x' sP P' h' y' p' ⦂ P[y..] ≡ P'[y'..] # sP ⫽ RPy.
Proof.
  assert (dnx := Reify _ Rx); destruct dnx as (NfA, (nfx, dnx)).
  assert (dny := Reify _ Ry); destruct dny as (?, (nfy, dny)).
  assert (dnA := NTm.Boundary dnx).
  assert (eq := Deep.Det (Deep.left _ _ dnA) _ (Deep.left _ _ (NTm.Boundary dny))); sym in eq; subst.

  assert (dnPx := LRToDnTy RPx); destruct dnPx as [NfPx dnPx].
  assert (dnPy := LRToDnTy RPy); destruct dnPy as [NfPy dnPy].
  assert (Γ ⊢ tId s A x y ⇓[ tId s NfA nfx nfy ] tId s A' x' y' # sSProp) as dnId.
  { pose (LRToDecl (IdRed RA RA Rx Ry)).
    eapply (NTyPrc.Id (l := Large)) > [ | | exact dnA | exact dnx | exact dny ].
    - econstructor. apply Deep.RedNoStep.
      econstructor. apply convTyRefl. boundary.
    - econstructor. apply Deep.RedNoStep.
      econstructor. apply convTyRefl. boundary. }

  assert (wf : ⟦⊢ Γ⟧) by (eapply NTy.Correct in dnA; boundary).
  assert (wfext : ⟦⊢ Γ ,, A # s⟧) by eauto with typing boundary.
  assert (dnP := LRToDnTy (RP _ wfext ↑ _ _ _ (ReflectVar0 _ eq_refl))).
  destruct dnP as [NfP dnP]; rasimpl in dnP.

  assert (dnh := Reify _ Rh); destruct dnh as (? & nfh & dnh &?).
  assert (eq := Deep.Det (Deep.Boundary dnh) _ (Deep.left _ _ dnPx)); subst.

  assert (cctx : Props.convctx (Γ ,, A' # s) (Γ ,, A # s)).
  1: eapply Props.convctx_conv1; boundary.

  assert ⟦Γ ⊢ P [y ..] ≡ P' [y' ..] # sP⟧ by boundary.

  destruct (eq_dec nfx nfy) as [ eq | neq ].

  (* Option 1 : x and y are convertible and cast reduces to convert *)
  - destruct eq.
    assert ⟦Γ ⊢ x ≡ y ⦂ A # s⟧ as exy.
    { eapply (Deep.toConv (Deep.left _ _ dnx) _ _ (Deep.left _ _ dny)). }
    assert ⟦Γ ⊢ x' ≡ y' ⦂ A' # s⟧ as exy'.
    { eapply (Deep.toConv (Deep.right _ _ dnx) _ _ (Deep.right _ _ dny)). }
    assert ⟦Γ ⊢ P[x..] ≡ P[y..] # sP⟧ as ePxy.
    { eapply exy_to_ePxy; tea; eauto with typing boundary. }
    assert ⟦ Γ,, A' # s ⊢ P' # sP ⟧.
    { dispatch⟦@chCtx⟧.
      eauto with typing boundary.
      eapply Props.convctx_conv1.
      eauto with typing boundary.
    }
    assert ⟦Γ ⊢ P'[x'..] ≡ P'[y'..] # sP⟧ as ePxy'.
    { eapply exy_to_ePxy; tea; eauto with typing boundary. }

  (* destruct dA as (dA, dA'). destruct dB as (dB, dB'). *)
    assert (Hconv := convertRed RPx RPy ePxy Rh).
    unshelve (eapply (LR_Rredstable RPy _ _ _ _ Hconv)).
    + eapply Deep.RedStep > [| apply Deep.RedNoStep].
      econstructor.
      exact (Deep.left _ _ dnx).
      exact (Deep.left _ _ dny).
      reflexivity.
      reflexivity.
      reflexivity.
    + eapply Deep.RedStep > [| apply Deep.RedNoStep].
      econstructor.
      exact (Deep.right _ _ dnx).
      exact (Deep.right _ _ dny).
      reflexivity.
      reflexivity.
      reflexivity.
    + eapply convTmTranspConvert ; eauto with boundary.
      eapply Reify in Rp; destruct Rp as (?&?&?); boundary.
    + eapply convTmTranspConvert ; eauto with boundary.
      * destruct (Reify (IdRed RA RA Rx Ry) Rp) as [Nfp [nfp [ntmp ntmp']]].
        exact (Deep.ntmCorrect ntmp').

  (* Option 2 : A and B are not convertible and cast is neutral *)
  - destruct dnA, dnx, dnP as [? dnP'], dny, dnPx, dnPy.
    eapply (Reflect RPy (neu := transpNf s NfA nfx sP NfP NfPx nfh nfy NfPy (dummyNf (tId s NfA nfx nfy)))). split.
    + econstructor ; eauto.
      * apply Deep.IrrelTm. now destruct dnId.
        pose (LR_RToDecl _ Rp). boundary.
      * apply convTyRefl. pose (LRToDecl RPy). boundary.
    + econstructor ; eauto.
      * assert (hP' := Deep.ChCtx dnP' cctx); tea.
      * apply Deep.IrrelTm. now destruct dnId.
        pose (LR_RToDecl _ Rp).
        eapply wfTmConv ; boundary.
Qed.

Lemma TranspReflRed
  `(RA : Γ ⊩⟨ Large ⟩ A ≡ A' # s)
  `(Rx : Γ ⊩⟨ Large ⟩ x ≡ x' ⦂ A ≡ A' # s ⫽ RA)
  `(RP : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
      `(Δ ⊩⟨ Large ⟩ y ≡ y' ⦂ A⟨ρ⟩ ≡ A'⟨ρ⟩ # s ⫽ fst (weakening RA wf wfρ)),
      Δ ⊩⟨ Large ⟩ P[y .:s ρ] ≡ P'[y' .:s ρ] # sP)
  `(RPx : Γ ⊩⟨ Large ⟩ P[x..] ≡ P'[x'..] # sP)
  `(Rh : Γ ⊩⟨ Large ⟩ h ≡ h' ⦂ P[x..] ≡ P'[x'..] # sP ⫽ RPx)
  `(Ry : Γ ⊩⟨ Large ⟩ y ≡ y' ⦂ A ≡ A' # s ⫽ RA)
  `(RPy : Γ ⊩⟨ Large ⟩ P[y..] ≡ P'[y'..] # sP)
  `(RAA : Γ ⊩⟨ Large ⟩ A ≡ A # s)
  `(Rxy : Γ ⊩⟨ Large ⟩ x ≡ y ⦂ A ≡ A # s ⫽ RAA)
  `(Rp : Γ ⊩⟨ Large ⟩ p ≡ p' ⦂ tId s A x y ≡ tId s A' x' y' # sSProp ⫽ IdRed RA RA Rx Ry)
  : Γ ⊩⟨ Large ⟩ tTransp s A x sP P h y p ≡ h' ⦂ P[y..] ≡ P'[y'..] # sP ⫽ RPy.
Proof.
  assert (dnx := Reify _ Rx); destruct dnx as (NfA, (nfx, dnx)).
  assert (dny := Reify _ Ry); destruct dny as (?, (nfy, dny)).
  assert (dnA := NTm.Boundary dnx).
  assert (eq := Deep.Det (Deep.left _ _ dnA) _ (Deep.left _ _ (NTm.Boundary dny))); sym in eq; subst.

  assert (dnPx := LRToDnTy RPx); destruct dnPx as [NfPx dnPx].
  assert (dnPy := LRToDnTy RPy); destruct dnPy as [NfPy dnPy].
  assert (Γ ⊢ tId s A x y ⇓[ tId s NfA nfx nfy ] tId s A' x' y' # sSProp) as dnId.
  { pose (LRToDecl (IdRed RA RA Rx Ry)).
    eapply (NTyPrc.Id (l := Large)) > [ | | exact dnA | exact dnx | exact dny ].
    - econstructor. apply Deep.RedNoStep.
      econstructor. apply convTyRefl. boundary.
    - econstructor. apply Deep.RedNoStep.
      econstructor. apply convTyRefl. boundary. }

  assert (wf : ⟦⊢ Γ⟧) by (eapply NTy.Correct in dnA; boundary).
  assert (wfext : ⟦⊢ Γ ,, A # s⟧) by eauto with typing boundary.
  assert (wfid : Γ ⊢wk rid ⦂ Γ) by exact rid_wf.
  assert (dnP := LRToDnTy (RP _ wfext ↑ _ _ _ (ReflectVar0 _ eq_refl))).
  destruct dnP as [NfP dnP]; rasimpl in dnP.

  assert(Rxy' : Γ ⊩⟨ Large ⟩ x ≡ y' ⦂ A ≡ A' # s ⫽ RA).
  { eapply transportR.
    eapply LR_R_transitive.
    exact Rxy.
    eapply transportR.
    exact Ry.
  }
  
  assert(RPxy' : Γ ⊩⟨ Large ⟩ P[x..] ≡ P'[y'..] # sP).
  { specialize (RP _ wf _ wfid x y').
    assert(Γ ⊩⟨ Large ⟩ x ≡ y' ⦂ A ⟨ rid ⟩ ≡ A' ⟨ rid ⟩ # s ⫽ fst (weakening RA wf wfid)) as RAid.
    eapply irrelevance_up_to_eq.
    exact Rxy'.
    rasimpl; reflexivity.
    rasimpl; reflexivity.
    specialize (RP RAid).
    exact RP.
  } 

  assert (dnh := Reify _ Rh); destruct dnh as (? & nfh & dnh &?).
  assert (eq := Deep.Det (Deep.Boundary dnh) _ (Deep.left _ _ dnPx)); subst.

  assert (cctx : Props.convctx (Γ ,, A' # s) (Γ ,, A # s)).
  1: eapply Props.convctx_conv1; boundary.

  assert ⟦Γ ⊢ P [y ..] ≡ P' [y' ..] # sP⟧ by boundary.

  assert(A ⟨ rid ⟩ = A) as pA. rasimpl. reflexivity.
  
  assert (dnxy := Reify RAA Rxy); destruct dnxy as [Nfxy [nfxy [nfx' nfy']]].
  assert (RPxy : Γ ⊩⟨ Large ⟩ P[x..] ≡ P[y..] # sP).
  {
    eapply transitivity.
    exact RPxy'.
    eapply symmetry.
    exact RPy.
  }
  assert (dnPxy := LRToDnTy RPxy); destruct dnPxy as [NfPxy dnPxy].
  assert (Rh' : Γ ⊩⟨ Large ⟩ h ≡ h' ⦂ P[x..] ≡ P[y..] # sP ⫽ RPxy) by (eapply transportR; tea).

  eapply LR_Rredstable > [|reflexivity|..].
  4: unshelve (eapply transportR, transportL, (convertIdRed RPxy _ Rh')).
  5: eapply LR_reflL; tea.
  + eapply Deep.RedStep > [| apply Deep.RedNoStep].
    econstructor.
    exact nfx'.
    exact nfy'.
    reflexivity.
    reflexivity.
    reflexivity.
    + eapply convTmTranspConvert ; eauto with boundary.
      eapply Reify in Rp; destruct Rp as (?&?&?); boundary.
      eapply (Deep.toConv nfx' _ _ nfy').
    + tmcstr; eapply wfTmConv > [boundary|].
      trans > [sym; boundary| trans ; boundary].
Qed.
