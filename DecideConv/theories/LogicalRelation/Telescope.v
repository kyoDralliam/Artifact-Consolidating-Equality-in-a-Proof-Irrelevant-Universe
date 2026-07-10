From MetaMLTT Require Import Prelude Syntax Context Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Irrelevance ReifyReflect LogicalRelation.Weakening.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Corollary RenRed `(R : TelRed Γ Γ) `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢ren ρ ⦂ Γ)
  : TelRed_R R wf (rscomp ρ sid) (rscomp ρ sid).
Proof.
  induction R in Δ, wf, ρ, wfρ |- * using TelRed_rect; subst.
  - constructor.
  - dependent destruction wfρ. clear X.
    unshelve econstructor.
    + eapply TelRed_R_congr > [apply IHR with (ρ := rcomp rshift ρ) (wfρ := _)|..].
      all: reflexivity.
    + eapply Reflect.
      split; econstructor; tea.
      all: cbn; rasimpl; specialize (IHR _ wf _ wfρ).
      all: specialize (HeadRel _ _ _ _ IHR); rasimpl in HeadRel.
      all: eapply LRToDecl; eassumption.
Qed.

Corollary WkRed `(R : TelRed Γ Γ) `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
  : TelRed_R R wf (rscomp ρ sid) (rscomp ρ sid).
Proof. eapply RenRed; tc. Qed.

Corollary IdRed' `(R : TelRed Γ Γ) `(wf : decl (⊢ Γ)) : TelRed_R R wf sid sid.
Proof.
  eapply TelRed_R_congr.
  apply RenRed with (ρ := rid) (wfρ := _).
  all: reflexivity.
Qed.

Corollary TelRedToDecl
  `(RΓ : TelRed Γ Γ)
  : decl (⊢ Γ).
Proof.
  remember Γ as Δ in RΓ at 2. revert HeqΔ.
  induction RΓ using TelRed_rect; intros e; ltac1:(noconf e).
  - constructor.
  - specialize (IHRΓ eq_refl).
    constructor > [assumption|].
    specialize (HeadRel _ IHRΓ _ _ (IdRed' _ IHRΓ)).
    apply LRToDecl in HeadRel.
    rasimpl in HeadRel.
    eapply (@Props.boundaries ConvTy).
    eassumption.
Qed.

Corollary IdRed `(RΓ : TelRed Γ Γ) : TelRed_R RΓ (TelRedToDecl RΓ) sid sid.
Proof. apply IdRed'. Qed.

Lemma RenTelRed `(R : TelRed Γ Γ')
  :
  forall `(wf : decl (⊢ Ξ)) `(wfρ : Ξ ⊢wk ρ ⦂ Δ) `(wf' : decl (⊢ Δ)) `(TelRed_R R wf' s1 s2),
  TelRed_R R wf (srcomp s1 ρ) (srcomp s2 ρ).
Proof.
  induction R using TelRed_rect; intros.
  - constructor.
  - destruct TelRed_R0.
    unshelve econstructor.
    + eapply IHR; eassumption.
    + assert (r := (weakening _ wf wfρ).(snd) _ _ HeadRel0).
      eapply irrelevance_eq in r. eassumption.
      all: rasimpl; reflexivity.
Qed.
