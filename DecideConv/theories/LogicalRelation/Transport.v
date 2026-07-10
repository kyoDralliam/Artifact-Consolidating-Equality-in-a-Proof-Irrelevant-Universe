From MetaMLTT Require Import Prelude Syntax Context Renaming Weakening Paranoiac UnaryNormalization LogicalRelation UpToAnnot ReifyReflect Symmetry.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Import UntypedNotations.
Import Props.Introductions.

Theorem transportR `(r1 : Γ ⊩⟨ l ⟩ A ≡ B # s) : forall `(r2 : Γ ⊩⟨ l' ⟩ A ≡ B' # s),
  forall a b, Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r1 ⇔ Γ ⊩⟨ l' ⟩ a ≡ b ⦂ A ≡ B' # s ⫽ r2.
Proof.
  enough (forall l' s' B' (r2 : Γ ⊩⟨ l' ⟩ A ≡ B' # s'), s' = s ->
  forall a b, Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r1 ⇔ Γ ⊩⟨ l' ⟩ a ≡ b ⦂ A ≡ B' # s' ⫽ r2) by (intros;eauto).
  induction r1 using LR_rect; intros *; induction r2 using LR_rect; intros ?; subst;
  (try (apply (WfRedTyPrc.det lred) in lred0 as oops;
      dependent destruction oops));
  (try (apply (WfRedTyPrc.det rred) in rred0 as oops;
      dependent destruction oops));
  try (destruct areNeS as [isNel isNer]; first [dependent destruction isNel; fail| dependent destruction isNer ; fail]).
  - split; intros H%LR_Empty_R;
    apply LR_Empty_R;
    assumption.
  - split; intros H%LR_Nat_R;
    apply LR_Nat_R;
    assumption.
  - assert ⟦Γ ⊢ tPi sD Dom Cod ≡ tPi sD Dom' Cod' # sSProp⟧ by (tmcstr; boundary).
    assert ⟦Γ ⊢ tPi sD Dom Cod ≡ tPi sD Dom'0 Cod'0 # sSProp⟧ by (tmcstr; boundary).
    split; intros []%LR_PiImpredicative_R; apply LR_PiImpredicative_R; constructor; tea.
    all: eapply wfTmConv; tea; trans > [sym|]; tea.
  - destruct (notSProp eq_refl).
  - destruct (notSProp eq_refl).
  - clear X1 X2.
    assert (decl (⊢ Γ)) as ctxwf.
    { apply WfRedTyPrc.correct in lred. eauto with boundary. }
    eassert _ as DomConv.
    { eapply (DomRed Γ ctxwf rid _). }
    rasimpl in DomConv.
    assert (decl (⊢ Γ ,, Dom # sD)) as extwf.
    { eauto using LRToDecl with boundary typing. }
    assert (LR_R (DomRed _ extwf rshift _) (tRel 0) (tRel 0)) as varrel.
    { apply ReflectVar0; reflexivity. }
    eassert _ as CodConv.
    { eapply (CodRed _ _ _ _ _ _ varrel). }
    rasimpl in CodConv.
    assert (decl (Γ ⊢ tPi sD Dom Cod ≡ tPi sD Dom' Cod' # s)) as piwf.
    { apply convTyPi; eapply LRToDecl; eassumption. }
    eassert _ as DomConv'.
    { eapply (DomRed0 Γ ctxwf rid _). }
    rasimpl in DomConv'.
    assert (LR_R (DomRed0 _ extwf S _) (tRel 0) (tRel 0)) as varrel'.
    { apply ReflectVar0; reflexivity. }
    eassert _ as CodConv'.
    { eapply (CodRed0 _ _ _ _ _ _ varrel'). }
    rasimpl in CodConv'.
    assert (decl (Γ ⊢ tPi sD Dom Cod ≡ tPi sD Dom'0 Cod'0 # s)) as piwf'.
    { apply convTyPi; eapply LRToDecl; eassumption. }
    sym in piwf.
    apply (convTyTrans piwf) in piwf'.
    apply convTySym in piwf' as piwf'sym.
    split.
    all: intros []%LR_Pi_R; apply LR_Pi_R.
    all: (econstructor ; tea) > [ eapply WfRedTm.conv; tea|].
    + intros.
      eapply X in raa' as raa'' > [|reflexivity].
      eapply LR_RUpToAnnot
      > [|unshelve (eapply X0> [reflexivity| apply (do_app _ wf)]); eassumption].
      eassert _ as DomRed'. { unshelve (eapply (DomRed _ _ ρ _)). assumption. }
      assert (decl (⊢ Δ ,, Dom'⟨ρ⟩ # sD)).
      { apply wfCtxCons. eauto using LRToDecl with boundary. }
      assert (LR_R (DomRed (Δ ,, Dom'⟨ρ⟩ # sD) ltac2:(eassumption) (S >>r ρ) _) (tRel 0) (tRel 0)) as varrel''.
      { apply symmetry; apply ReflectVar0; now rasimpl. }
      assert (LR_R (DomRed0 (Δ ,, Dom'⟨ρ⟩ # sD) ltac2:(eassumption) (S >>r ρ) _) (tRel 0) (tRel 0)) as varrel'''.
      { eapply Reflect. split; econstructor > [solve_inctx()|].
        all: eapply LRToDecl; rasimpl; eapply (DomRed _ H _ _). }
      apply CodRed, LRToDnTy in varrel'' as (? & CodRed').
      apply CodRed0, LRToDnTy in varrel''' as (? & CodRed'').
      eapply Reify in raa'; destruct raa' as (?&?&?).
      eapply Reify in raa''; destruct raa'' as (?&?&?).
      econstructor> [constructor |..].
      * rasimpl in CodRed'. rasimpl in CodRed''.
        eapply NTy.HetTrans; tea; sym; tea.
      * eapply NTm.HetTrans > [sym|]; tea.
    + intros.
      eapply X in raa' as raa''.
      2: reflexivity.
      eapply LR_RUpToAnnot.
      2: { eapply X0 with (B' := Cod'0[_]) > [reflexivity|]. unshelve (eapply (do_app _ wf ρ _ a0 a')). eassumption. }
      eassert _ as DomRed'. { unshelve (eapply (DomRed _ _ ρ _)). assumption. }
      assert (decl (⊢ Δ ,, Dom'0⟨ρ⟩ # sD)).
      { apply wfCtxCons. eauto using LRToDecl with boundary. }
      assert (LR_R (DomRed (Δ ,, Dom'0⟨ρ⟩ # sD) ltac2:(eassumption) (S >>r ρ) _) (tRel 0) (tRel 0)) as varrel''.
      { eapply Reflect. split; econstructor > [solve_inctx ()|].
        all: eapply LRToDecl; rasimpl; eapply (DomRed0 _ H _ _). }
      assert (LR_R (DomRed0 (Δ ,, Dom'0⟨ρ⟩ # sD) ltac2:(eassumption) (S >>r ρ) _) (tRel 0) (tRel 0)) as varrel'''.
      { apply symmetry; apply ReflectVar0; now rasimpl. }
      apply CodRed, LRToDnTy in varrel'' as (?&CodRed').
      apply CodRed0, LRToDnTy in varrel''' as (?&CodRed'').
      eapply Reify in raa'; destruct raa' as (?&?&?).
      eapply Reify in raa''; destruct raa'' as (?&?&?).
      econstructor > [constructor |..].
      * rasimpl in CodRed'. rasimpl in CodRed''.
        eapply NTy.HetTrans; tea; sym; tea.
      * eapply NTm.HetTrans > [sym|]; tea.
  - split; intros H%LR_Ne_R;
    apply LR_Ne_R;
    assumption.
  - split; intros ?; assumption.
  - clear IHr1_1 IHr1_2 IHr2_1 IHr2_2.
    split; intros []%LR_IdType_R ; apply LR_IdType_R ;
    apply LRToDecl in r1_1 ; apply LRToDecl in r1_2 ;
    apply LRToDecl in r2_1 ; apply LRToDecl in r2_2.
    + split > [assumption|].
      eapply (wfTmConv typer). eapply convTyIdType.
      * eapply convTyTrans > [|eassumption]. now eapply convTySym.
      * eapply convTyTrans > [|eassumption]. now eapply convTySym.
    + split > [assumption|].
      eapply (wfTmConv typer). eapply convTyIdType.
      * eapply convTyTrans > [|eassumption]. now eapply convTySym.
      * eapply convTyTrans > [|eassumption]. now eapply convTySym.
  - clear IHr1 IHr2.
    split; intros []%LR_Id_R ; apply LR_Id_R ;
    apply LR_RToDecl in Rlhs ; apply LR_RToDecl in Rrhs ; apply LR_RToDecl in Rlhs0 ; apply LR_RToDecl in Rrhs0 ;
    apply LRToDecl in r2 ; apply LRToDecl in r1.
    + split > [assumption|].
      eapply (wfTmConv typer). eapply convTyId.
      * eapply convTyTrans > [|eassumption]. now eapply convTySym.
      * eapply convTmConv in Rlhs0 > [| exact r1].
        eapply convTmTrans > [|eassumption]. eapply convTmSym.
        eapply convTmConv ; eassumption.
      * eapply convTmConv in Rrhs0 > [| exact r1].
        eapply convTmTrans > [|eassumption]. eapply convTmSym.
        eapply convTmConv ; eassumption.
    + split > [assumption|].
      eapply (wfTmConv typer). eapply convTyId.
      * eapply convTyTrans > [|eassumption]. now eapply convTySym.
      * eapply convTmConv in Rlhs > [| exact r2].
        eapply convTmTrans > [|eassumption]. eapply convTmSym.
        eapply convTmConv ; eassumption.
      * eapply convTmConv in Rrhs > [| exact r2].
        eapply convTmTrans > [|eassumption]. eapply convTmSym.
        eapply convTmConv ; eassumption.
Qed.

Theorem transportL `(r1 : Γ ⊩⟨ l ⟩ A ≡ B # s) : forall `(r2 : Γ ⊩⟨ l' ⟩ A' ≡ B # s),
  forall a b, Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r1 ⇔ Γ ⊩⟨ l' ⟩ a ≡ b ⦂ A' ≡ B # s ⫽ r2.
Proof.
  intros ???.
  split; intros ?%symmetry; apply symmetry; eapply transportR; eassumption.
Qed.

Corollary TelRed_transportR `(R : TelRed T1 T2)
  : forall `(R2 : TelRed T1 T3) `(wf : decl (⊢ Γ)) t u, TelRed_R R wf t u ->  TelRed_R R2 wf t u.
Proof.
  induction R using TelRed_rect; dependent destruction R2 using TelRed_rect.
  - split; constructor.
  - intros * [Head Init].
    + unshelve econstructor.
      * apply IHR. assumption.
      * eapply transportR. eassumption.
Qed.

Corollary TelRed_transportL `(R : TelRed T1 T2)
  : forall `(R2 : TelRed T3 T2) `(wf : decl (⊢ Γ)) t u, TelRed_R R wf t u ->  TelRed_R R2 wf t u.
Proof.
  intros * ?%TelRed_symmetry.
  apply TelRed_symmetry.
  eapply TelRed_transportR. eassumption.
Qed.
