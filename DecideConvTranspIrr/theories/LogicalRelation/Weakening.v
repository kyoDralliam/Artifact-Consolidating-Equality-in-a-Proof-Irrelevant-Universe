From MetaMLTT Require Import Prelude Syntax Context Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Irrelevance.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).
Import UntypedNotations.

Theorem weakening `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) : forall `(wfctx : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ),
  ∑ (r' : Δ ⊩⟨ l ⟩ A⟨ρ⟩ ≡ B⟨ρ⟩ # s),
  forall t u, (Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r -> Δ ⊩⟨ l ⟩ t⟨ρ⟩ ≡ u⟨ρ⟩ ⦂ A⟨ρ⟩ ≡ B⟨ρ⟩ # s ⫽ r').
Proof.
  induction r using LR_rect; intros * wfctx ρ.
  - unshelve eexists.
    + eapply LR_Empty; ltac1:(change tEmpty with tEmpty⟨ρ⟩); wk; eassumption.
    + intros ?? H%LR_Empty_R.
      apply LR_Empty_R.
      induction H.
      2:{ constructor > [assumption|..]; ltac1:(change tEmpty with tEmpty⟨ρ⟩).
          all: wk; tea; tc. }
      all: econstructor; wk in redl; wk in redr; try (wk in areNe); tea.
  - unshelve eexists.
    + eapply LR_Nat; ltac1:(change tNat with tNat⟨ρ⟩); wk; eassumption.
    + intros ?? H%LR_Nat_R.
      apply LR_Nat_R.
      induction H.
      4:{ constructor > [assumption|..]; ltac1:(change tNat with tNat⟨ρ⟩).
          all: wk; tea; tc. }
      all: econstructor; wk in redl; wk in redr; try (wk in areNe); eassumption.
  - unshelve eexists.
    + wk with (ρ := ρ) in lred > [| eassumption ..].
      wk with (ρ := ρ) in rred > [| eassumption ..].
      wk with (ρ := ρ) in dnDomDom'; tea.
      assert ⟦⊢ Δ ,, Dom⟨ρ⟩ # sD⟧.
      { eapply Props.wfCtxCons'; eapply NTy.Correct in dnDomDom'; boundary.  }
      wk with (ρ := up_ren ρ) in dnCodCod'; tea; try tc.
      cbn in lred, rred.
      eapply LR_PiImpredicative; tea.
    + intros ?? [ht hu]%LR_PiImpredicative_R.
      wk with (ρ:=ρ) in ht; tea; wk with (ρ:=ρ) in hu; tea; try tc.
      apply LR_PiImpredicative_R; constructor; tea.
  - unshelve eexists.
    + wk with (ρ := ρ) in lred > [| eassumption ..].
      wk with (ρ := ρ) in rred > [| eassumption ..].
      cbn in lred, rred.
      unshelve (eapply LR_Pi > [eassumption .. |]).
      * intros ?? τ ?.
        rasimpl.
        eapply DomRed > [|typeclasses eauto]; assumption.
      * intros ?? τ ??? K.
        rasimpl. eapply (CodRed _ wf).
        eapply irrelevance_eq > [..|eassumption].
        all: now rasimpl.
    + intros ?? []%LR_Pi_R.
      all: apply LR_Pi_R.
      wk with (ρ := ρ) in redl > [| eassumption ..].
      wk with (ρ := ρ) in redr > [| eassumption ..].
      econstructor.
      * eassumption.
      * eassumption.
      * eassumption.
      * intros ?? τ ??? r.
        eapply irrelevance_eq > [.. | rasimpl; unshelve (apply (do_app _ wf))].
        3: eapply irrelevance_eq > [.. | eassumption].
        all: now rasimpl.
  - unshelve eexists.
    + eapply LR_Ne > [wk; eassumption ..|].
      change (tU ?s) with (tU $s)⟨ρ⟩.
      wk; eassumption.
    + intros ?? H%LR_Ne_R.
      apply LR_Ne_R.
      induction H.
      2:{ constructor > [assumption|..].
          all: wk; tea; tc. }
      all: econstructor; wk in redl; wk in redr; try (wk in areNe); eassumption.
  - unshelve eexists.
    + eapply LR_U; Control.enter (fun () => change (tU ?s) with (tU $s)⟨ρ⟩); wk; eassumption.
    + intros ?? H.
      eapply IHLower; eassumption.
  - unshelve eexists.
    + wk with (ρ := ρ) in lred > [| eassumption ..].
      wk with (ρ := ρ) in rred > [| eassumption ..].
      cbn in lred, rred. eapply (LR_IdType lred rred).
      eapply IHr1 > [|typeclasses eauto]; assumption.
      eapply IHr2 > [|typeclasses eauto]; assumption.
    + intros ?? []%LR_IdType_R. apply LR_IdType_R. split.
      * unshelve (wk with (ρ := ρ) in typel) > [| eassumption .. | apply wfρ].
      * unshelve (wk with (ρ := ρ) in typer) > [| eassumption .. | apply wfρ].
  - unshelve eexists.
    + wk with (ρ := ρ) in lred > [| eassumption ..].
      wk with (ρ := ρ) in rred > [| eassumption ..].
      cbn in lred, rred. unshelve (eapply (LR_Id lred rred)).
      * eapply IHr > [|typeclasses eauto]; assumption.
      * eapply IHr ; eassumption.
      * eapply IHr ; eassumption.
    + intros ?? []%LR_Id_R. apply LR_Id_R. split.
      * unshelve (wk with (ρ := ρ) in typel) > [| eassumption .. | apply wfρ].
      * unshelve (wk with (ρ := ρ) in typer) > [| eassumption .. | apply wfρ].
Qed.
