From MetaMLTT Require Import Prelude Syntax Renaming Paranoiac UnaryNormalization LogicalRelation Context Irrelevance Symmetry UpToAnnot Transport.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Import Props.Introductions.

Theorem transitivity `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s) :
  forall `(rBC : Γ ⊩⟨ l ⟩ B ≡ C # s),
  ∑ (rAC : Γ ⊩⟨ l ⟩ A ≡ C # s),
  forall a b c,
    Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ rAB ->
    Γ ⊩⟨ l ⟩ b ≡ c ⦂ B ≡ C # s ⫽ rBC ->
    Γ ⊩⟨ l ⟩ a ≡ c ⦂ A ≡ C # s ⫽ rAC.
Proof.
  enough (forall s' C (rBC : Γ ⊩⟨ l ⟩ B ≡ C # s'), s'= s ->
  ∑ (rAC : Γ ⊩⟨ l ⟩ A ≡ C # s),
  forall a b c,
    Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ rAB ->
    Γ ⊩⟨ l ⟩ b ≡ c ⦂ B ≡ C # s' ⫽ rBC ->
    Γ ⊩⟨ l ⟩ a ≡ c ⦂ A ≡ C # s ⫽ rAC) by (intros; eauto).
  induction rAB using LR_rect; intros C s' rBC; induction rBC using LR_rect;  intros ?; subst.
  all: eapply (WfRedTyPrc.det rred) in lred0 as eq.
  all: dependent destruction eq.
  all: try (destruct areNeS as [isNel isNer]; first [dependent destruction isNel; fail| dependent destruction isNer ; fail]).
  - unshelve eexists.
    + eapply LR_Empty; eassumption.
    + intros * H1%LR_Empty_R H2%LR_Empty_R.
      induction H1 in u, H2 |- *; destruct H2.
      all: apply LR_Empty_R.
      all: try (try (apply WfRedTm.correct in redl);
             try (apply WfRedTm.correct in redr0);
             try (apply WfRedTm.correct in redr);
             constructor; eauto with boundary; fail).
      all: eapply (WfRedTm.det redr) in redl0 as eq.
      all: dependent destruction eq.
      all: try (destruct areNe; dependent destruction conv; fail).
      * econstructor > [eassumption ..|].
        eapply NeTm.HetTrans; tea.
  - unshelve eexists.
    + eapply LR_Nat; eassumption.
    + intros * H1%LR_Nat_R H2%LR_Nat_R.
      induction H1 in c, H2 |- *; destruct H2.
      all: apply LR_Nat_R.
      all: try (try (apply WfRedTm.correct in redl);
             try (apply WfRedTm.correct in redr0);
             try (apply WfRedTm.correct in redr);
             constructor; eauto with boundary; fail).
      all: eapply (WfRedTm.det redr) in redl0 as eq.
      all: dependent destruction eq.
      all: try (destruct areNe as [isNel isNer]; first [dependent destruction isNel; fail| dependent destruction isNer ; fail]).
      * econstructor; eassumption.
      * apply IHRelAtNat in H2 as H2%LR_Nat_R.
        econstructor; eassumption.
      * econstructor > [eassumption ..|].
        eapply NeTm.HetTrans; eassumption.
  - unshelve eexists.
    + eapply LR_PiImpredicative; tea.
      1: eapply NTy.HetTrans; tea.
      eapply NTyPrc.HetTrans; tea.
      eapply NTyPrc.ChCtx; tea.
      econstructor > [eapply Props.convctx_refl; eapply WfRedTyPrc.correct in lred|]; boundary.
    + intros * []%LR_PiImpredicative_R []%LR_PiImpredicative_R; apply LR_PiImpredicative_R; constructor; tea.
  - destruct (notSProp eq_refl).
  - destruct (notSProp eq_refl).
  - clear X1 X2.
    unshelve eexists.
    + unshelve (eapply LR_Pi > [eassumption ..|]).
      * intros ????.
        eapply X > [assumption| typeclasses eauto | |reflexivity].
        apply DomRed0; assumption.
      * intros ?????? raa'.
        eapply (X0 _ wf ρ _) > [|unshelve (eapply CodRed0) > [assumption|]|reflexivity]
        > [|eapply transportL; eassumption].
        eapply transportR.
        eapply transportR in raa'.
        unshelve (eapply X > [|apply symmetry; eapply irrelevance]; eassumption)
        > [assumption| |reflexivity].
        apply symmetry. apply DomRed; assumption.
    + intros ??? []%LR_Pi_R []%LR_Pi_R.
      all: apply LR_Pi_R.
      all: try (try (apply WfRedTm.correct in redl);
             try (apply WfRedTm.correct in redr0);
             try (apply WfRedTm.correct in redr);
             constructor; eauto with boundary; fail).
      eapply (WfRedTm.det redr) in redl0 as eq.
      dependent destruction eq.
      econstructor > [eassumption ..|].
      intros ?????? raa'.
      eapply X0 > [|apply do_app0; assumption].
      eapply do_app.
  - unshelve eexists.
    + eapply LR_Ne > [eassumption ..|].
      eapply NeTm.HetTrans; eassumption.
    + intros ??? []%LR_Ne_R []%LR_Ne_R.
      all: apply LR_Ne_R.
      2-4: apply NeTm.Correct, convTyEl, convTySym in areNeS;
           apply NeTm.Correct, convTyEl, convTySym in areNeS0;
           try (apply NeTm.Correct in areNe);
           try (apply NeTm.Correct in areNe0).
      all: try (try (apply WfRedTm.correct in redl);
             try (apply WfRedTm.correct in redr0);
             try (apply WfRedTm.correct in redr);
             constructor; eauto using wfTmConv with boundary; fail).
      eapply (WfRedTm.det redr) in redl0 as eq.
      dependent destruction eq.
      assert (decl (Γ ⊢ Ane0 ≡ Ane # s)).
      { apply convTySym. apply convTyEl. boundary. }
      econstructor > [| | eapply WfRedTm.conv; tea|]; tea.
      eapply NeTm.HetTrans > [eassumption|].
      eapply NeTm.Conv; eassumption.
  - unshelve eexists.
    + eapply LR_U; eassumption.
    + intros ??? rab rbc.
      eapply IHLower; eauto.
  - unshelve eexists.
    + eapply (LR_IdType lred rred0).
      * eapply IHrAB1; eauto.
      * eapply IHrAB2; eauto.
    + intros ??? []%LR_IdType_R []%LR_IdType_R. apply LR_IdType_R. now split.
  - unshelve eexists.
    + unshelve (eapply (LR_Id lred rred0)).
      all: eapply IHrAB ; eauto.
    + intros ??? []%LR_Id_R []%LR_Id_R. apply LR_Id_R. now split.
Qed.

Corollary LR_reflL `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) : Γ ⊩⟨ l ⟩ A ≡ A # s.
Proof.
  apply symmetry in r as r'.
  eapply transitivity; eassumption.
Qed.

Corollary LR_reflR `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) : Γ ⊩⟨ l ⟩ B ≡ B # s.
Proof.
  apply symmetry in r. eapply LR_reflL; eassumption.
Qed.

Corollary LR_R_reflL `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) `(rab : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r) :
  Γ ⊩⟨ l ⟩ a ≡ a ⦂ A ≡ B # s ⫽ r.
Proof.
  eapply transportR.
  eapply transitivity > [|apply symmetry in rab]; eassumption.
Qed.

Corollary LR_R_reflR `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) `(rab : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r) :
  Γ ⊩⟨ l ⟩ b ≡ b ⦂ A ≡ B # s ⫽ r.
Proof.
  eapply transportL.
  eapply transitivity > [apply symmetry in rab|]; eassumption.
Qed.

Corollary LR_R_symmetry `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) `(rab : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r) :
  Γ ⊩⟨ l ⟩ b ≡ a ⦂ A ≡ B # s ⫽ r.
Proof.
  apply symmetry.
  unshelve (eapply transportL; eapply transportR; eassumption)
  > [|eapply LR_reflL; eassumption].
Qed.

Corollary LR_R_transitive `(r : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(rab : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r)
  `(rbc : Γ ⊩⟨ l ⟩ b ≡ c ⦂ A ≡ B # s ⫽ r) :
  Γ ⊩⟨ l ⟩ a ≡ c ⦂ A ≡ B # s ⫽ r.
Proof.
  eapply irrelevance.
  eapply transitivity > [|eassumption].
  eapply transportR; eassumption.
  Unshelve.
  eapply LR_reflL; eassumption.
Qed.

Import UntypedNotations.

Corollary TelRed_transitivity `(R1 : TelRed T1 T2) `(R2 : TelRed T2 T3)
  : ∑ (RT : TelRed T1 T3),
  forall `(wf : decl (⊢ Δ)) t u v,
  TelRed_R R1 wf t u -> TelRed_R R2 wf u v -> TelRed_R RT wf t v.
Proof.
  induction R1 in T3, R2 |- * using TelRed_rect; dependent destruction R2 using TelRed_rect.
  - unshelve eexists.
    + apply TelRed_ε.
    + constructor.
  - clear IHR2.
    unshelve eexists.
    + unshelve (eapply TelRed_snoc).
      * eapply IHR1; eassumption.
      * intros.
        eapply transitivity > [eapply (HeadRel _ wf) |eapply HeadRel0] > [|eapply TelRed_transportL; eassumption].
        eapply TelRed_transportR.
        eapply TelRed_transportR in rσσ'.
        eapply IHR1 > [|apply TelRed_symmetry]; eassumption.
    + intros * [Init Head] [Init' Head'].
      unshelve econstructor.
      eapply IHR1; eassumption.
      eapply irrelevance.
      eapply transitivity; eassumption.
Qed.

Corollary TelRed_reflL `(R : TelRed Γ Δ) : TelRed Γ Γ.
Proof.
  eapply TelRed_transitivity > [|eapply TelRed_symmetry]; eassumption.
Qed.

Corollary TelRed_R_reflL `(R : TelRed Γ Δ)
  `(wf : decl (⊢ Ξ))
  `(rσσ' : TelRed_R R wf σ σ')
  : TelRed_R R wf σ σ.
Proof.
  eapply TelRed_irrelevance. eapply TelRed_transitivity.
  - eassumption.
  - unshelve (apply TelRed_symmetry; eapply TelRed_transportL; eassumption).
    eapply TelRed_transitivity > [apply TelRed_symmetry|]; eassumption.
Qed.

Corollary TelRed_R_symmetry `(R : TelRed Γ Δ) `(wf : decl (⊢ Ξ))
  `(rσσ' : TelRed_R R wf σ σ')
  : TelRed_R R wf σ' σ.
Proof.
  eapply TelRed_symmetry.
  unshelve (eapply TelRed_transportL, TelRed_transportR; eassumption).
  eapply TelRed_reflL; eassumption.
Qed.
