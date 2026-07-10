From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Telescope Transport Symmetry Transitivity Reduction sSProp.

Import UntypedNotations.
Import Props.Introductions.

Lemma NatRed s
  `(decl (⊢ Γ))
  : Γ ⊩⟨ Large ⟩ tNat ≡ tNat # s.
Proof.
  eapply LR_Nat; econstructor > [reflexivity | constructor|].
  all: apply convTyRefl; eauto with typing.
Qed.

Lemma ZeroRed s
  `(wf : decl (⊢ Γ))
  : Γ ⊩⟨ Large ⟩ tZero ≡ tZero ⦂ tNat ≡ tNat # s ⫽ NatRed s wf.
Proof.
  lr_easy_invert '(NatRed s wf).
  destruct (decideSProp s).
  + eapply AtNatIrrel; tea; now tmcstr.
  + constructor; tea.
    1-2: econstructor > [reflexivity | constructor|].
    all: apply convTmRefl; eauto with typing boundary.
Qed.

Lemma SuccRed
  `(wf : decl (⊢ Γ))
  `(Γ ⊩⟨ Large ⟩ t ≡ t' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf)
  : Γ ⊩⟨ Large ⟩ tSucc t ≡ tSucc t' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf.
Proof.
  lr_easy_invert '(NatRed s wf).
  destruct (decideSProp s).
  + eapply AtNatIrrel; tea;  eauto using LR_RToDecl with typing boundary.
  + eapply AtNatSucc; tea.
    1-2: econstructor > [reflexivity | constructor|].
    1-2: apply convTmRefl; eauto using LR_RToDecl with typing boundary.
Qed.


Lemma NatElimRed {s}
  `(wf : decl (⊢ Γ))
  `(allowed_elimination elimkind.General s sP)
  `(RP : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
      `(Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf),
      Δ ⊩⟨ Large ⟩ P[rscomp (up_ren ρ) n ..] ≡ P'[rscomp (up_ren ρ) n' ..] # sP)
  `(Rz : Γ ⊩⟨ Large ⟩ hz ≡ hz' ⦂ P[rscomp (up_ren rid) tZero ..] ≡ P'[rscomp (up_ren rid) tZero ..] # sP ⫽ RP wf0 _ (ZeroRed s wf0))
  `(Rs : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(r  : Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf)
    `(r' : Δ ⊩⟨ Large ⟩ t ≡ t' ⦂ _ ≡ _ # sP ⫽ RP wf wfρ r),
    Δ ⊩⟨ Large ⟩ hs [t  .: (n  .: rscomp ρ sid)] ≡ hs'[t' .: (n' .: rscomp ρ sid)] ⦂ _ ≡ _ # sP ⫽ RP wf wfρ (SuccRed wf r))
  `(Rn : Γ ⊩⟨ Large ⟩ t ≡ t' ⦂ _ ≡ _ # s ⫽ NatRed s wf)
  : ∑ (R : Γ ⊩⟨ Large ⟩ P[t ..] ≡ P'[t' ..] # sP ),
      Γ ⊩⟨ Large ⟩ tNatElim s P hz hs t ≡ tNatElim s P' hz' hs' t' ⦂ _ ≡ _ # sP ⫽ R.
Proof.
  (eassert _ as K > [|exists (K t t' Rn)]).
  intros ?? Rn'; eapply (RP _ wf rid _) in Rn'; rasimpl in Rn'; assumption.
  remember (NatRed s wf) as U eqn: HeqU. clear HeqU.

  assert (UU := LR_easy_invert U). destruct UU as (lred & rred & eq).
  subst U.

  assert (decl (⊢ Γ ,, tNat # s)) as extwf.
  { eauto with typing. }

  eassert _ as PDnTy.
  { eapply LRToDnTy.
    unshelve (eapply (RP _ extwf S _ (tRel 0) (tRel 0))).
    apply ReflectVar0; reflexivity. }
  destruct PDnTy as (? & PDnTy).
  rasimpl in PDnTy.
  apply NTy.Correct in PDnTy as Pconv.
  cbn in Pconv.

  apply convTySym in Pconv as Pconvsym.

  assert (decl (⊢ Γ ,, tNat # s ,, P # sP)) as extextwf.
  { eauto with typing boundary. }

  assert (decl (⊢ Γ ,, tNat # s ,, P' # sP)) as extextwfsym.
 { eauto with typing boundary. }

  eassert _ as hzDnTm.
  { eapply Reify. eapply Rz. }
  destruct hzDnTm as (? & ? & hzDnTm).
  rasimpl in hzDnTm.
  apply NTm.Correct in hzDnTm as hzconv.
  cbn in hzconv.

  assert (hzconvsym := hzDnTm).
  sym in hzconvsym.
  eapply NTm.Correct in hzconvsym. cbn in hzconvsym.

  eassert _ as hsDnTm.
  { eapply Reify.
    unshelve (eapply (Rs (Γ ,, tNat # s ,, P # sP) _ (S >>r S) _
      (tRel 1) (tRel 1) _ (tRel 0) (tRel 0))).
    - eassumption.
    - apply ReflectVar1. reflexivity.
    - apply ReflectVar0. now rasimpl.  }
  destruct hsDnTm as (? & ? & hsDnTm).
  rasimpl in hsDnTm. cbn in hsDnTm.
  apply NTm.Correct in hsDnTm as hsconv. cbn in hsconv.

  assert (hsconvsym := hsDnTm).
  sym in hsconvsym.
  apply NTm.Correct in hsconvsym. cbn in hsconvsym.
  eapply (@Props.Substitution.chCtx ConvTm) in hsconvsym > [|constructor > [|eassumption]; apply Props.convctx_refl; assumption].

  assert (hPz := RP _ wf rid _ _ _ (ZeroRed _ wf)). rasimpl in hPz.
  assert (hPs := RP _ extwf ↑ _ _ _ (SuccRed extwf (ReflectVar0 _ eq_refl))). rasimpl in hPs.


  set (Rn' := Rn).
  induction Rn.
  - assert (LR_R (NatRed s wf) tZero u) as mixedred.
    { lr_easy_invert '(NatRed s wf).
      econstructor; tea.
      econstructor > [reflexivity | constructor|].
      eapply convTmRefl. eauto with typing.  }
    eapply LR_RredstableR. eapply LR_RredstableL.
    unshelve (eapply transportL,transportR; eapply Rz).
    1: Control.shelve ().
    eassert _ as r. { eapply (RP _ wf rid _ _ _ mixedred). }
    rasimpl in r. rasimpl. eassumption.
    + eapply redsStepEnd > [eapply redsNatElimCong, WfRedTm.red; tea|constructor].
    + trans > [eapply convTmNatElimCong|].
      * assumption.
      * boundary.
      * refl. eassumption.
      * refl. eassumption.
      * refl. eassumption.
      * eapply (convTmConv (A := P [tZero ..])) > [eapply convTmNatElimZero|].
        1-4: eauto with boundary.
        eapply (RP _ wf rid _) in mixedred.
        rasimpl in mixedred. eapply LRToDecl. eapply transitivity > [|apply symmetry]. eassumption. eapply K. eassumption.
    + eapply redsStepEnd > [eapply redsNatElimCong, WfRedTm.red; tea|constructor].
    + trans > [eapply convTmNatElimCong|].
      * assumption.
      * boundary.
      * refl. eassumption.
      * refl. eassumption.
      * refl. rasimpl. eassumption.
      * eapply (convTmConv (A := P' [tZero ..])) > [eapply convTmNatElimZero|].
        1-4: eauto with boundary.
        eapply (RP _ wf rid _) in mixedred.
        rasimpl in mixedred. eapply LRToDecl. eapply transitivity > [|eassumption].
        eapply symmetry, K, irrelevance. apply (ZeroRed s wf).
  - assert (LR_R (NatRed s wf) (tSucc t') u) as mixedred.
    { lr_easy_invert '(NatRed s wf).
      eapply AtNatSucc; tea.
      econstructor > [reflexivity| constructor|].
      refl. sym. boundary.
      }
    eapply LR_RredstableR. eapply LR_RredstableL.
    unshelve (eapply transportL,transportR; eapply (Rs _ wf rid _ t' u' _ (tNatElim s P hz hs t') (tNatElim s P' hz' hs' u'))).
    1: Control.shelve ().
    + eassert _ as r. { eapply (RP _ wf rid _ _ _ mixedred). }
      rasimpl in r. rasimpl. eassumption.
    + lr_easy_invert '(NatRed s wf).
      eassumption.
    + eapply irrelevance_eq > [..|eassumption]; rasimpl; reflexivity.
    + eapply redsStepEnd > [eapply redsNatElimCong, WfRedTm.red; tea|constructor].
    + rasimpl.
      change _ with (LR_R (LR_Nat Large lred rred) t' u') in Rn.
      trans > [eapply convTmNatElimCong|].
      * assumption.
      * boundary.
      * refl. eassumption.
      * refl. eassumption.
      * refl. eassumption.
      * eapply (convTmConv (A := P [(tSucc t') ..])) > [eapply convTmNatElimSucc|].
        2:{ assert (Rn'' := Rn). apply LR_RToDecl in Rn''. boundary. }
        1-4: eauto with boundary.
        eapply (RP _ wf rid _) in mixedred.
        rasimpl in mixedred. eapply LRToDecl. eapply transitivity > [|apply symmetry]. eassumption. eapply K. eassumption.
    + eapply redsStepEnd > [eapply redsNatElimCong, WfRedTm.red; tea|constructor].
    + rasimpl.
      change _ with (LR_R (LR_Nat Large lred rred) t' u') in Rn.
      eapply convTmTrans > [eapply convTmNatElimCong|].
      * assumption.
      * boundary.
      * refl. eassumption.
      * refl. eassumption.
      * refl. eassumption.
      * eapply (convTmConv (A := P' [(tSucc u') ..])) > [eapply convTmNatElimSucc|].
        2:{ eapply (@Props.boundaries ConvTm).
          assert (hu := Reify _ Rn); destruct hu as (? & ? & hu ).
          eapply convTmSym, NTm.Correct, hu. }
        1-4: eauto with boundary.
        eapply (RP _ wf rid _) in mixedred.
        rasimpl in mixedred. eapply LRToDecl. eapply transitivity > [|eassumption].
        eapply symmetry, K, irrelevance, (SuccRed wf), irrelevance. eassumption.
  - assert (LR_R (NatRed s wf) tne u) as mixedred.
    { lr_easy_invert '(NatRed s wf).
      eapply AtNatNe; tea.
      econstructor > [reflexivity| constructor; eapply NeTm.Whne; tea|].
      refl. sym. boundary.  }
    eapply LR_RredstableR. eapply LR_RredstableL.
    eapply (Reflect _ (a := tNatElim s P hz hs tne) (b := tNatElim s P' hz' hs' une)).
    + eapply NatElimNe; tea.
      eapply LRToDecl, transitivity > [|apply symmetry]; eapply K, irrelevance; eassumption.
    + eapply redsNatElimCong, WfRedTm.red; tea.
    + eapply convTmNatElimCong.
      * assumption.
      * boundary.
      * refl. eassumption.
      * refl. eassumption.
      * refl. eassumption.
    + eapply redsNatElimCong, WfRedTm.red; tea.
    + eapply convTmNatElimCong.
      * assumption.
      * boundary.
      * refl. eassumption.
      * refl. eassumption.
      * refl. eassumption.
  - subst s.
    destruct sP; ltac1:(noconf allowed_elimination0).
    apply IrrelRed > [reflexivity|..].
    all: tmcstr > [reflexivity| eauto with boundary ..].
Qed.

Lemma NatElimZeroRed
  `(wf : decl (⊢ Γ)) {s}
  `(ae : allowed_elimination elimkind.General s sP)
  `(RP : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
      `(Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf),
      Δ ⊩⟨ Large ⟩ P[rscomp (up_ren ρ) n ..] ≡ P'[rscomp (up_ren ρ) n' ..] # sP)
  `(Rz : Γ ⊩⟨ Large ⟩ hz ≡ hz' ⦂ P[rscomp (up_ren rid) tZero ..] ≡ P'[rscomp (up_ren rid) tZero ..]
      # sP ⫽ RP wf0 _ (ZeroRed s wf0))
  `(Rs : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(r  : Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf)
    `(r' : Δ ⊩⟨ Large ⟩ t ≡ t' ⦂ _ ≡ _ # sP ⫽ RP wf wfρ r),
    Δ ⊩⟨ Large ⟩ hs [t  .: (n  .: rscomp ρ sid)] ≡ hs'[t' .: (n' .: rscomp ρ sid)] ⦂ _ ≡ _ # sP ⫽ RP wf wfρ (SuccRed wf r))
  : ∑ (R : Γ ⊩⟨ Large ⟩ P[tZero ..] ≡ P'[tZero ..] # sP),
      Γ ⊩⟨ Large ⟩ tNatElim s P hz hs tZero ≡ hz' ⦂ _ ≡ _ # sP ⫽ R.
Proof.
  assert (decl (⊢ Γ ,, tNat # s)) as extwf.
  { eauto with typing. }

  eassert _ as PDnTy.
  { eapply LRToDnTy.
    unshelve (eapply (RP (Γ ,, tNat # s) extwf S _ (tRel 0) (tRel 0))).
    apply ReflectVar0; reflexivity.  }
  destruct PDnTy as (? & PDnTy).
  rasimpl in PDnTy.
  apply NTy.Correct in PDnTy as Pconv. cbn in Pconv.

  assert (Pconvsym := Pconv).
  sym in Pconv.

  assert (decl (⊢ Γ ,, tNat # s ,, P # sP)) as extextwf.
  { eauto with typing boundary. }

  assert (decl (⊢ Γ ,, tNat # s ,, P' # sP)) as extextwfsym.
  { eauto with typing boundary. }

  eassert _ as hzDnTm.
  { eapply Reify. eapply Rz. }
  destruct hzDnTm as (? & ? & hzDnTm).
  rasimpl in hzDnTm.
  apply NTm.Correct in hzDnTm as hzconv. cbn in hzconv.

  assert (hzconvsym := hzDnTm).
  sym in hzconvsym.
  eapply NTm.Correct in hzconvsym. cbn in hzconvsym.

  eassert _ as hsDnTm.
  { eapply Reify.
    unshelve (eapply (Rs (Γ ,, tNat # s ,, P # sP) _ (S >>r S) _
      (tRel 1) (tRel 1) _ (tRel 0) (tRel 0))).
    - assumption.
    - eapply ReflectVar1; reflexivity.
    - apply ReflectVar0. now rasimpl.  }
  destruct hsDnTm as (? &? & hsDnTm).
  rasimpl in hsDnTm. cbn in hsDnTm.
  apply NTm.Correct in hsDnTm as hsconv. cbn in hsconv.

  assert (hsconvsym := hsDnTm).
  sym in hsconvsym.
  apply NTm.Correct in hsconvsym. cbn in hsconvsym.
  eapply (@Props.Substitution.chCtx ConvTm) in hsconvsym > [|constructor > [|eassumption]; apply Props.convctx_refl; assumption].

  assert (Rn := ZeroRed s wf).
  (eassert _ as K > [|exists K]).
  - apply (RP _ wf rid _) in Rn. rasimpl in Rn. assumption.
  - eapply LR_RantiredstableR.
    + eapply irrelevance. eapply (NatElimRed wf ae RP Rz Rs Rn).
    + econstructor > [|constructor]. constructor.
    + eauto using convTmNatElimZero with boundary.
Qed.

Lemma NatElimSuccRed
  `(wf : decl (⊢ Γ)) {s}
  `(ae : allowed_elimination elimkind.General s sP)
  `(RP : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
      `(Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf),
      Δ ⊩⟨ Large ⟩ P[rscomp (up_ren ρ) n ..] ≡ P'[rscomp (up_ren ρ) n' ..] # sP)
  `(Rz : Γ ⊩⟨ Large ⟩ hz ≡ hz' ⦂ P[rscomp (up_ren rid) tZero ..] ≡ P'[rscomp (up_ren rid) tZero ..] # sP ⫽ RP wf0 _ (ZeroRed s wf0))
  `(Rs : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
    `(r  : Δ ⊩⟨ Large ⟩ n ≡ n' ⦂ tNat ≡ tNat # s ⫽ NatRed s wf)
    `(r' : Δ ⊩⟨ Large ⟩ t ≡ t' ⦂ _ ≡ _ # sP ⫽ RP wf wfρ r),
    Δ ⊩⟨ Large ⟩ hs [t  .: (n  .: rscomp ρ sid)] ≡ hs'[t' .: (n' .: rscomp ρ sid)] ⦂ _ ≡ _ # sP ⫽ RP wf wfρ (SuccRed wf r))
  `(Rn : Γ ⊩⟨ Large ⟩ n ≡ n' ⦂ _ ≡ _ # s ⫽ NatRed s wf)
  : ∑ (R : Γ ⊩⟨ Large ⟩ P[(tSucc n) ..] ≡ P'[(tSucc n') ..] # sP),
      Γ ⊩⟨ Large ⟩ tNatElim s P hz hs (tSucc n) ≡ hs'[tNatElim s P' hz' hs' n' .: n' ..] ⦂ _ ≡ _ # sP ⫽ R.
Proof.
  assert (decl (⊢ Γ ,, tNat # s)) as extwf.
  { eauto with typing. }

  eassert _ as PDnTy.
  { eapply LRToDnTy.
    unshelve (eapply (RP (Γ ,, tNat # s) extwf S _ (tRel 0) (tRel 0))).
    apply ReflectVar0; reflexivity.  }
  destruct PDnTy as (? & PDnTy).
  rasimpl in PDnTy.
  apply NTy.Correct in PDnTy as Pconv. cbn in Pconv.

  assert (Pconvsym := Pconv).
  sym in Pconv.

  assert (decl (⊢ Γ ,, tNat # s ,, P # sP)) as extextwf.
  { eauto with typing boundary. }

  assert (decl (⊢ Γ ,, tNat # s ,, P' # sP)) as extextwfsym.
  { eauto with typing boundary. }

  eassert _ as hzDnTm.
  { eapply Reify. eapply Rz. }
  destruct hzDnTm as (? & ? & hzDnTm).
  rasimpl in hzDnTm.
  apply NTm.Correct in hzDnTm as hzconv. cbn in hzconv.

  assert (hzconvsym := hzDnTm).
  sym in hzconvsym.
  eapply NTm.Correct in hzconvsym. cbn in hzconvsym.

  eassert _ as hsDnTm.
  { eapply Reify.
    unshelve (eapply (Rs (Γ ,, tNat # s ,, P # sP) _ (S >>r S) _
      (tRel 1) (tRel 1) _ (tRel 0) (tRel 0))).
    - assumption.
    - eapply ReflectVar1; reflexivity.
    - apply ReflectVar0. now rasimpl.  }
  destruct hsDnTm as (? &? & hsDnTm).
  rasimpl in hsDnTm. cbn in hsDnTm.
  apply NTm.Correct in hsDnTm as hsconv. cbn in hsconv.

  assert (hsconvsym := hsDnTm).
  sym in hsconvsym.
  apply NTm.Correct in hsconvsym. cbn in hsconvsym.
  eapply (@Props.Substitution.chCtx ConvTm) in hsconvsym > [|constructor > [|eassumption]; apply Props.convctx_refl; assumption].

  assert (Rn' := SuccRed wf Rn).
  (eassert _ as K > [|exists K]).
  - apply (RP _ wf rid _) in Rn'. rasimpl in Rn'.
    assumption.
  - eapply LR_RantiredstableR.
    + eapply irrelevance. eapply (NatElimRed wf ae RP Rz Rs Rn').
    + econstructor > [|constructor]. constructor.
    + apply convTmNatElimSucc. all: eauto with boundary.
      eapply (@Props.boundaries ConvTm), convTmSym. eapply LR_RToDecl.
      eassumption.
Qed.
