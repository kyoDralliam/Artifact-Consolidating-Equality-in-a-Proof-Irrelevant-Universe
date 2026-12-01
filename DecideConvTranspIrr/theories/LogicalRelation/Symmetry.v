From MetaMLTT Require Import Prelude Syntax Renaming Paranoiac LogicalRelation Context Irrelevance UnaryNormalization.

Import Props.Introductions.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Theorem symmetry `(rab : Γ ⊩⟨ l ⟩ A ≡ B # s) :
  ∑ (rba : Γ ⊩⟨ l ⟩ B ≡ A # s), forall t u,
    Γ ⊩⟨ l ⟩ t ≡ u ⦂ B ≡ A # s ⫽ rba ⇔ Γ ⊩⟨ l ⟩ u ≡ t ⦂ A ≡ B # s ⫽ rab.
Proof.
  induction rab using LR_rect.
  - unshelve eexists.
    + eapply LR_Empty; eassumption.
    + split; intros H%LR_Empty_R; apply LR_Empty_R;
      dependent induction H; econstructor; try (apply NeTm.Sym) ; eassumption.
  - unshelve eexists.
    + eapply LR_Nat; eassumption.
    + split; intros H%LR_Nat_R; apply LR_Nat_R;
      dependent induction H.
       all: Control.enter (fun () => econstructor;  try (apply NeTm.Sym); eassumption).
  - unshelve eexists.
    + eapply LR_PiImpredicative; tea; sym; tea.
      eapply NTyPrc.ChCtx; tea.
      sym; econstructor > [eapply Props.convctx_refl; eapply WfRedTyPrc.correct in lred; boundary|boundary].
    + intros; split; intros []%LR_PiImpredicative_R; apply LR_PiImpredicative_R; constructor; tea.
  - unshelve eexists.
    + eapply LR_Pi > [eassumption ..|].
      intros * ?.
      apply (X _ wf) in raa'.
      apply X0 in raa'.
      assumption.
    + split; intros []%LR_Pi_R; apply LR_Pi_R;
      econstructor > [eassumption ..|try assumption];
      intros;
      apply X in raa' as raa'';
      eassert _ as raa''' > [unshelve (apply do_app with (ρ := ρ)) > [..|eassumption]|];
      apply X0 in raa''';
      eapply irrelevance in raa''';
      eassumption.
  - unshelve eexists.
    + eapply LR_Ne; try (apply NeTm.Sym); eassumption.
    + apply NeTm.Correct in areNeS as conv.
      apply convTyEl in conv.
      apply convTySym in conv as conv'.
      split; intros H%LR_Ne_R; apply LR_Ne_R;
      (dependent induction H > [|constructor > [assumption|eapply wfTmConv; eassumption ..] ]).
      all: (econstructor; tea) > [eapply WfRedTm.conv; eassumption ..
          |sym; eapply NeTm.Conv; eassumption].
  - unshelve eexists.
    + eapply LR_U; eassumption.
    + split; intros H; eapply IHLower; exact H.
  - unshelve eexists.
    + destruct IHrab1, IHrab2; eapply LR_IdType; tea.
    + split; intros []%LR_IdType_R; apply LR_IdType_R; constructor; tea.
  - unshelve eexists.
    + destruct IHrab as [? hsym]; eapply LR_Id; tea; eapply hsym; tea.
    + split; intros []%LR_Id_R; apply LR_Id_R; constructor; tea.
Qed.

Corollary TelRed_symmetry `(RT : TelRed T1 T2)
  : ∑ (RTsym : TelRed T2 T1),
  forall `(wf : decl (⊢ Δ)) t u, TelRed_R RT wf t u ⇔ TelRed_R RTsym wf u t.
Proof.
  induction RT using TelRed_rect.
  - unshelve eexists.
    + apply TelRed_ε.
    + split; constructor.
  - unshelve eexists.
    + unshelve (eapply TelRed_snoc) > [apply IHRT|].
      intros.
      apply symmetry.
      eapply HeadRel.
      apply IHRT.
      eassumption.
    + intros.
      split; intros [].
      * unshelve econstructor.
        -- apply IHRT. assumption.
        -- eapply symmetry, irrelevance in HeadRel0. exact HeadRel0.
      * unshelve econstructor.
        -- apply IHRT. assumption.
        -- eapply symmetry, irrelevance in HeadRel0. exact HeadRel0.
Qed.
