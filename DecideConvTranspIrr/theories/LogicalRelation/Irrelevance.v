From MetaMLTT Require Import Prelude Syntax Context Renaming Paranoiac UnaryNormalization LogicalRelation.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Theorem irrelevance `(r1 : Γ ⊩⟨ l ⟩ A ≡ B # s) : forall `(r2 : Γ ⊩⟨ l' ⟩ A ≡ B # s),
  forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r1 ⇔ Γ ⊩⟨ l' ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r2.
Proof.
  enough (h : forall {l' s'} (r2 : Γ ⊩⟨ l' ⟩ A ≡ B # s'), s = s' ->
  forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r1 ⇔ Γ ⊩⟨ l' ⟩ t ≡ u ⦂ A ≡ B # s' ⫽ r2)
  by (intros; eauto).
  induction r1 using LR_rect; intros * ; induction r2 using LR_rect; intros ?; subst;
  (try (apply (WfRedTyPrc.det lred) in lred0 as oops;
      dependent destruction oops));
  (try (apply (WfRedTyPrc.det rred) in rred0 as oops;
      dependent destruction oops));
  try (destruct areNeS as [ne1 ne2]; dependent destruction ne1; dependent destruction ne2; fail).
  - split; intros H%LR_Empty_R;
    apply LR_Empty_R;
    assumption.
  - split; intros H%LR_Nat_R;
    apply LR_Nat_R;
    assumption.
  - split; intros h%LR_PiImpredicative_R; now apply LR_PiImpredicative_R.
  - destruct (notSProp eq_refl).
  - destruct (notSProp eq_refl).
  - clear X1 X2.
    split; intros []%LR_Pi_R; apply LR_Pi_R; econstructor > [eassumption ..|try assumption];
    intros.
    + unshelve (eapply X in raa' as raa'') > [eassumption ..| | reflexivity].
      assert (raa''' :=  do_app _ _ _ _ _ _ raa'').
      eapply X0 in raa''' > [eassumption| reflexivity].
    + unshelve (eapply X0 with (r2 := CodRed0 _ _ _ _ _ _ _) > [reflexivity|apply do_app])> [assumption|].
      eapply X; eauto.
  - split; intros H%LR_Ne_R;
    apply LR_Ne_R;
    assumption.
  - split; intros ?; assumption.
  - split; intros []%LR_IdType_R; apply LR_IdType_R; now constructor.
  - split; intros []%LR_Id_R; apply LR_Id_R; now constructor.
Qed.


Corollary irrelevance_eq `(r1 : Γ ⊩⟨ l ⟩ A ≡ B # s)
  : forall `(eq : A = A') `(eq2 : B = B') `(r2 : Γ ⊩⟨ l' ⟩ A' ≡ B' # s),
  forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r1 ⇔ Γ ⊩⟨ l' ⟩ t ≡ u ⦂ A' ≡ B' # s ⫽ r2.
Proof.
  intros * -> * ->.
  apply irrelevance.
Qed.

Import EqNotations.

Corollary LR_R_eqty `(r1 : Γ ⊩⟨ l ⟩ A ≡ B # s)
  : forall `(eq : A = A') `(eq2 : B = B') t u,
  Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r1 ⇔
  Γ ⊩⟨ l ⟩ t ≡ u ⦂ A' ≡ B' # s ⫽ (rew [fun A => Γ ⊩⟨ l ⟩ A ≡ B' # s] eq in rew eq2 in r1).
Proof.
  intros ? -> ? ->. split; intros ?; assumption.
Qed.

Corollary TelRed_irrelevance {T1 T2} (R1 R2 : TelRed T1 T2)
  : forall `(wf : decl (⊢ Γ)) t u, TelRed_R R1 wf t u ⇔ TelRed_R R2 wf t u.
Proof.
  induction R1 in R2 |- * using TelRed_rect; dependent induction R2 using TelRed_rect.
  - split; constructor.
  - split; intros [Init Head].
    + unshelve econstructor.
      * apply IHR1. assumption.
      * eapply irrelevance. eassumption.
    + unshelve econstructor.
      * apply IHR1 in Init as ?. assumption.
      * eapply irrelevance. eassumption.
Qed.


Lemma TelRed_R_congr `(R : TelRed T1 T2)
  : forall `(wf : decl (⊢ Γ))
  `(rtu : TelRed_R R wf t u) `(eqt : t =₁ t') `(equ : u =₁ u'),
  TelRed_R R wf t' u'.
Proof.
  induction R using TelRed_rect; subst; intros.
  - constructor.
  - destruct rtu as [Init Head].
    unshelve econstructor.
    + eapply IHR. eassumption. rewrite eqt. reflexivity. rewrite equ. reflexivity.
    + eapply irrelevance_eq; ltac1:(cycle -1). rewrite <- eqt, <- equ. exact Head.
      rewrite eqt. reflexivity. rewrite equ. reflexivity.
Qed.

Instance Proper_TelRed_R `(R : TelRed T1 T2) `(wf : decl (⊢ Γ))
  : CMorphisms.Proper
    (CMorphisms.respectful eq1
     (CMorphisms.respectful eq1 CRelationClasses.iffT))
     (TelRed_R R wf).
Proof.
  split > [|symmetry in H, H0]; intros ?; eapply TelRed_R_congr; eassumption.
Qed.

Lemma LR_tobig
  `(RAB : Γ ⊩⟨ Small ⟩ A ≡ B # s)
  : Γ ⊩⟨ Large ⟩ A ≡ B # s.
Proof.
  (* FIXME: Would love to dependent destruction this.  *)
  remember Small eqn: e in RAB. revert e.
  induction RAB using LR_rect; intros e; ltac1:(noconf e).
  all: apply WfRedTyPrc.tobig in lred; apply WfRedTyPrc.tobig in rred.
  - eapply LR_Empty; eassumption.
  - eapply LR_Nat; eassumption.
  - eapply NTm.ToBig in dnCodCod'.
    eapply LR_PiImpredicative; tea.
  - unshelve (eapply LR_Pi > [eassumption ..|]).
    + intros. apply X > [assumption ..|reflexivity].
    + intros. eapply (X0 _ wf) > [eapply irrelevance; eassumption|reflexivity].
  - eapply LR_Ne; eassumption.
  - eapply LR_IdType; eauto.
  - unshelve (eapply LR_Id; eauto; eapply irrelevance_eq; tea; reflexivity); eauto.
Qed.

Lemma LR_anylevel
  `(RAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  : Γ ⊩⟨ Large ⟩ A ≡ B # s.
Proof.
  destruct l > [apply LR_tobig|]; assumption.
Qed.
