From MetaMLTT Require Import Prelude Syntax Context Paranoiac Renaming Weakening UnaryNormalization.


Import UntypedNotations.
Import Props.Introductions.

Reserved Notation "Γ ⊩⟨ l ⟩ A ≡ B # s" (at level 80, A, B at level 40).
Reserved Notation "Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ R" (at level 80, t, A, B at level 40).

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Notation "R ⇔ S" := ((R -> S) × (S -> R)) (at level 95).

Inductive RelAtEmpty Γ s t u :=
| AtEmptyNe
  `(relsort : s = sSProp -> False)
  `(redl : Γ ⊢ t ↝* tne ⦂ tEmpty # s)
  `(redr : Γ ⊢ u ↝* une ⦂ tEmpty # s)
  `(areNe : Γ ⊢ tne ~ne[ neu ] une ⦂ tEmpty # s)

| AtEmptyIrrel
  `(irrelsort : s = sSProp)
  `(typel : decl (Γ ⊢ t ⦂ tEmpty # s))
  `(typer : decl (Γ ⊢ u ⦂ tEmpty # s)).

Inductive RelAtNat Γ s t u :=
| AtNatZero
  `(relsort : s = sSProp -> False)
  `(redl : Γ ⊢ t ↝* tZero ⦂ tNat # s)
  `(redr : Γ ⊢ u ↝* tZero ⦂ tNat # s)

| AtNatSucc
  `(relsort : s = sSProp -> False)
  `(redl : Γ ⊢ t ↝* tSucc t' ⦂ tNat # s)
  `(redr : Γ ⊢ u ↝* tSucc u' ⦂ tNat # s)
  `(rec : RelAtNat Γ s t' u')

| AtNatNe
  `(relsort : s = sSProp -> False)
  `(redl : Γ ⊢ t ↝* tne ⦂ tNat # s)
  `(redr : Γ ⊢ u ↝* une ⦂ tNat # s)
  `(areNe : Γ ⊢ tne ~ne[ neu ] une ⦂ tNat # s)

| AtNatIrrel
  `(irrelsort : s = sSProp)
  `(typel : decl (Γ ⊢ t ⦂ tNat # s))
  `(typer : decl (Γ ⊢ u ⦂ tNat # s)).

Inductive RelAtPi (Γ : context) sD s
  Dom Cod Dom' Cod'
  RDomDom'
  (RCodCod' : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ) `(raa' : RDomDom' Δ wf ρ wfρ a a'), tm -> tm -> Type)
  t u
  :=
| AtPiApp
  `(relsort : s = sSProp -> False)
  `(redl : Γ ⊢ t ↝* f ⦂ tPi sD Dom Cod # s)
  `(redr : Γ ⊢ u ↝* g ⦂ tPi sD Dom' Cod' # s)
  `(do_app : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ) `(raa' : RDomDom' Δ wf ρ wfρ a a'),
    RCodCod' wf wfρ raa'
    (tApp sD Dom⟨ρ⟩ Cod⟨up_ren ρ⟩ f⟨ρ⟩ a)
    (tApp sD Dom'⟨ρ⟩ Cod'⟨up_ren ρ⟩ g⟨ρ⟩ a')).

Inductive RelAtPiImpredicative (Γ : context) sD
  Dom Cod Dom' Cod' t u :=
| AtPiIrrel
  `(typel : decl (Γ ⊢ t ⦂ tPi sD Dom Cod # sSProp))
  `(typer : decl (Γ ⊢ u ⦂ tPi sD Dom' Cod' # sSProp)).

Inductive RelAtIdType Γ s A B A' B' t u :=
| AtIdTypeIrrel
  `(typel : decl (Γ ⊢ t ⦂ tIdType s A B # sSProp))
  `(typer : decl (Γ ⊢ u ⦂ tIdType s A' B' # sSProp)).

Inductive RelAtId Γ s A x y A' x' y' t u :=
| AtIdIrrel
  `(typel : decl (Γ ⊢ t ⦂ tId s A x y # sSProp))
  `(typer : decl (Γ ⊢ u ⦂ tId s A' x' y' # sSProp)).

Inductive RelAtNe (Γ : context) s A t u :=
| AtNeNe
  `(relsort : s = sSProp -> False)
  `(redl : Γ ⊢ t ↝* tne ⦂ A # s)
  `(redr : Γ ⊢ u ↝* une ⦂ A # s)
  `(areNe : Γ ⊢ tne ~ne[ neu ] une ⦂ A # s)

| AtNeIrrel
  `(irrelsort : s = sSProp)
  `(typel : decl (Γ ⊢ t ⦂ A # s))
  `(typer : decl (Γ ⊢ u ⦂ A # s)).

Section Rel.
Set Printing Universes.

Universe u v.
Constraint u < v.

Context
  (l : level)
  (rel : l = Large -> context -> sort -> tm -> tm -> Type@{u}).

Inductive Rel_tot@{} Γ s A B : (tm -> tm -> Type@{u}) -> Type@{v} :=
| Rel_tot_Empty
  (lred : Γ ⊢⟨ l ⟩ A ↝* tEmpty # s)
  (rred : Γ ⊢⟨ l ⟩ B ↝* tEmpty # s)
  : Rel_tot Γ s A B (RelAtEmpty Γ s)

| Rel_tot_Nat
  (lred : Γ ⊢⟨ l ⟩ A ↝* tNat # s)
  (rred : Γ ⊢⟨ l ⟩ B ↝* tNat # s)
  : Rel_tot Γ s A B (RelAtNat Γ s)

| Rel_tot_PiImpredicative
  `(s = sSProp)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tPi sD Dom Cod # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tPi sD Dom' Cod' # s)
  `(dnDomDom' : Γ ⊢ Dom ⇓[NfDom] Dom' # sD)
  `(dnCodCod' : Γ ,, Dom # sD  ⊢⟨l⟩ Cod ⇓[NfCod] Cod' # s)
  : Rel_tot Γ s A B (RelAtPiImpredicative Γ sD Dom Cod Dom' Cod')

| Rel_tot_Pi
  `(notSProp : s = sSProp -> sBot) (* Landing in SProp for definitional proof-irrelevance *)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tPi sD Dom Cod # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tPi sD Dom' Cod' # s)
  `{RDomDom' : forall `(wf : decl (⊢ Δ)) `(Δ ⊢wk ρ ⦂ Γ), tm -> tm -> Type@{u} }
  `(DomRed : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ), Rel_tot Δ sD Dom⟨ρ⟩ Dom'⟨ρ⟩ (RDomDom' wf wfρ))
  `{RCodCod' : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ) `(raa' : RDomDom' wf wfρ a a'),
    tm -> tm -> Type@{u} }
  `(CodRed : forall `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ) `(raa' : RDomDom' wf wfρ a a'), Rel_tot Δ s Cod[a .: rscomp ρ sid] Cod'[a' .: rscomp ρ sid] (RCodCod' wf wfρ raa'))
  : Rel_tot Γ s A B (RelAtPi Γ sD s Dom Cod Dom' Cod' (@RDomDom') (@RCodCod'))

| Rel_tot_Ne
  `(lred : Γ ⊢⟨ l ⟩ A ↝* Ane # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* Bne # s)
  `(areNeS : Γ ⊢ Ane ~ne[ neu ] Bne ⦂ tU s # sType)
  : Rel_tot Γ s A B (RelAtNe Γ s Ane)

| Rel_tot_U
  (isLarge : l = Large)
  (isType : s = sType)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tU s' # sType)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tU s' # sType)
  : Rel_tot Γ s A B (rel isLarge Γ s')

| Rel_tot_IdType
  (isSProp : s = sSProp)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tIdType s' lhsA rhsA # sSProp)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tIdType s' lhsB rhsB # sSProp)
  `(lhsRel : tm -> tm -> Type@{u})
  `(rhsRel : tm -> tm -> Type@{u})
  `(Rlhs : Rel_tot Γ s' lhsA lhsB lhsRel)
  `(Rrhs : Rel_tot Γ s' rhsA rhsB rhsRel)
  : Rel_tot Γ s A B (RelAtIdType Γ s' lhsA rhsA lhsB rhsB)

| Rel_tot_Id
  (isSProp : s = sSProp)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tId s' tyA lhsA rhsA # sSProp)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tId s' tyB lhsB rhsB # sSProp)
  `(tyRel : tm -> tm -> Type@{u})
  `(Rty : Rel_tot Γ s' tyA tyB tyRel)
  `(Rlhs : tyRel lhsA lhsB)
  `(Rrhs : tyRel rhsA rhsB)
  : Rel_tot Γ s A B (RelAtId Γ s' tyA lhsA rhsA tyB lhsB rhsB)

  .

Definition Rel@{} Γ s A B := Sig@{v v} (Rel_tot Γ s A B).
Definition Rel_R@{} `(R : Rel Γ s A B) := fst R.

Unset Printing Universes.
End Rel.

Arguments Rel_R {_ _ _ _ _}.

Monomorphic Universe SetPlusOne SetPlusTwo.

Definition RelSmall := Rel@{Set SetPlusOne} Small ltac:(intros [=]).
Definition RelLarge := Rel@{SetPlusOne SetPlusTwo} Large (fun _ => RelSmall).

Definition LR@{} : level -> context -> sort -> tm -> tm -> Type@{SetPlusTwo} :=
  fun l => match l with
  | Small => RelSmall
  | Large => RelLarge
  end.

Notation "Γ ⊩⟨ l ⟩ A ≡ B # s" := (LR l Γ s A B).

Definition LR_R@{} : ∀ `(Γ ⊩⟨ l ⟩ A ≡ B # s), tm -> tm -> Type@{SetPlusOne} :=
  fun l => match l with
  | Small => fun _ _ _ => Rel_R
  | Large => fun _ _ _ => Rel_R
  end.

Notation "Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ R" := (@LR_R l Γ s A B R t u).

Definition LR_Empty@{} l
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tEmpty # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tEmpty # s)
  : Γ ⊩⟨ l ⟩ A ≡ B # s.
Proof.
  destruct l;
  eexists; econstructor; eassumption.
Defined.

Definition LR_Empty_R@{} :
  `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ (@LR_Empty l Γ A s lred B rred) ⇔ RelAtEmpty Γ s t u }.
Proof.
  intros *.
  destruct l; now split.
Qed.

Definition LR_Nat@{} l
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tNat # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tNat # s)
  : Γ ⊩⟨ l ⟩ A ≡ B # s.
Proof.
  destruct l;
  eexists; econstructor; eassumption.
Defined.

Definition LR_Nat_R@{} :
 `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ (@LR_Nat l Γ A s lred B rred) ⇔ RelAtNat Γ s t u }.
Proof.
  intros *.
  destruct l; now split.
Qed.

Definition LR_PiImpredicative@{} (l : level)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tPi sD Dom Cod # sSProp)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tPi sD Dom' Cod' # sSProp)
  `(dnDomDom' : Γ ⊢ Dom ⇓[NfDom] Dom' # sD)
  `(dnCodCod' : Γ ,, Dom # sD  ⊢⟨l⟩ Cod ⇓[NfCod] Cod' # sSProp)
   : Γ ⊩⟨ l ⟩ A ≡ B # sSProp.
Proof.
  destruct l; eexists;
  eapply Rel_tot_PiImpredicative; eauto.
Defined.

Definition LR_PiImpredicative_R@{} :
 `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # sSProp ⫽ (@LR_PiImpredicative l Γ A sD Dom Cod lred B Dom' Cod' rred  NfDom dnDomDom' NfCod dnCodCod') ⇔
    RelAtPiImpredicative Γ sD Dom Cod Dom' Cod' t u }.
Proof.
  intros *.
  destruct l; now split.
Qed.

Definition LR_Pi@{} (l : level)
  `(notSProp : s = sSProp -> sBot)
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tPi sD Dom Cod # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tPi sD Dom' Cod' # s)
   (DomRed : ∀ `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ),
             Δ ⊩⟨ l ⟩ Dom ⟨ ρ ⟩ ≡ Dom' ⟨ ρ ⟩ # sD)
   (CodRed : ∀ `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
      `(raa' : Δ ⊩⟨ l ⟩ a ≡ a' ⦂ Dom ⟨ ρ ⟩ ≡ Dom' ⟨ ρ ⟩ # sD ⫽ DomRed wf wfρ),
      Δ ⊩⟨ l ⟩ Cod [a .: rscomp ρ sid]
             ≡ Cod' [a' .: rscomp ρ sid] # s)
   : Γ ⊩⟨ l ⟩ A ≡ B # s.
Proof.
  destruct l; eexists;
  eapply Rel_tot_Pi
    > [eassumption .. | |]
    > [
    intros *;
    unshelve (eapply DomRed); eassumption
    | intros *;
    unshelve (eapply CodRed); eassumption].
Defined.

Definition LR_Pi_R@{} :
 `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ (@LR_Pi l s notSProp Γ A sD Dom Cod lred B Dom' Cod' rred DomRed CodRed) ⇔
    RelAtPi Γ sD s Dom Cod Dom' Cod' (fun Γ wf ρ wfρ => LR_R (DomRed Γ wf ρ wfρ))
       (fun Γ wf ρ wfρ a a' raa' => LR_R (CodRed Γ wf ρ wfρ a a' raa')) t u }.
Proof.
  intros *.
  destruct l; now split.
Qed.

Definition LR_Ne@{} l
  `(lred : Γ ⊢⟨ l ⟩ A ↝* Ane # s)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* Bne # s)
  `(areNeS : Γ ⊢ Ane ~ne[ neu ] Bne ⦂ tU s # sType)
  : Γ ⊩⟨ l ⟩ A ≡ B # s.
Proof.
  destruct l;
  eexists; econstructor; eassumption.
Defined.

Definition LR_Ne_R@{} :
  `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ (@LR_Ne l Γ A Ane s lred B Bne rred neu areNeS) ⇔ RelAtNe Γ s Ane t u}.
Proof.
  intros *.
  destruct l; now split.
Qed.

Definition LR_U@{}
  `(lred : Γ ⊢⟨ Large ⟩ A ↝* tU s # sType)
  `(rred : Γ ⊢⟨ Large ⟩ B ↝* tU s # sType)
   : Γ ⊩⟨ Large ⟩ A ≡ B # sType.
Proof.
  eexists.
  unshelve (eapply Rel_tot_U).
  1,3: reflexivity.
  2-3: eassumption.
Defined.

Definition LR_U_R@{} :
  `{∀ A B, Γ ⊩⟨ Small ⟩ A ≡ B # s -> Γ ⊩⟨ Small ⟩ A ≡ B # s}.
Proof.
  intros * ?. assumption.
Qed.

Definition LR_IdType@{} {l}
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tIdType s lhsA rhsA # sSProp)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tIdType s lhsB rhsB # sSProp)
  `(Rlhs : Γ ⊩⟨ l ⟩ lhsA ≡ lhsB # s)
  `(Rrhs : Γ ⊩⟨ l ⟩ rhsA ≡ rhsB # s)
  : Γ ⊩⟨ l ⟩ A ≡ B # sSProp.
Proof.
  destruct l; eexists; eapply Rel_tot_IdType; eauto.
  1,3: eapply Rlhs.
  1,2: eapply Rrhs.
Defined.

Definition LR_IdType_R@{} :
  `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # sSProp ⫽ (@LR_IdType l Γ A s lhsA rhsA lred B lhsB rhsB rred Rlhs Rrhs) ⇔ RelAtIdType Γ s lhsA rhsA lhsB rhsB t u}.
Proof.
  destruct l; split; intros ?; assumption.
Qed.

Definition LR_Id {l}
  `(lred : Γ ⊢⟨ l ⟩ A ↝* tId s tyA lhsA rhsA # sSProp)
  `(rred : Γ ⊢⟨ l ⟩ B ↝* tId s tyB lhsB rhsB # sSProp)
  `(Rty : Γ ⊩⟨ l ⟩ tyA ≡ tyB # s)
  `(Rlhs : Γ ⊩⟨ l ⟩ lhsA ≡ lhsB ⦂ tyA ≡ tyB # s ⫽ Rty)
  `(Rrhs : Γ ⊩⟨ l ⟩ rhsA ≡ rhsB ⦂ tyA ≡ tyB # s ⫽ Rty)
  : Γ ⊩⟨ l ⟩ A ≡ B # sSProp.
Proof.
  destruct l; eexists; eapply Rel_tot_Id; eauto.
  1,4: eapply Rty.
  + eapply Rlhs.
  + eapply Rrhs.
Defined.

Definition LR_Id_R@{} :
  `{ forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # sSProp ⫽ (@LR_Id l  Γ A s tyA lhsA rhsA lred B tyB lhsB rhsB rred Rty Rlhs Rrhs) ⇔ RelAtId Γ s tyA lhsA rhsA tyB lhsB rhsB t u}.
Proof.
  destruct l; split; intros ?; assumption.
Qed.


Theorem LR_rect@{m}
   (P : ∀ `(Γ ⊩⟨ l ⟩ A ≡ B # s), Type@{m})
  (HEmpty : `{P (@LR_Empty l Γ A s lred B rred)})
  (HNat : `{P (@LR_Nat l Γ A s lred B rred)})
  (HPiImpr : `{P (@LR_PiImpredicative l Γ A sD Dom Cod lred B Dom' Cod' rred  NfDom dnDomDom' NfCod dnCodCod')})
  (HPi : `{forall DomRed CodRed,
    `{P (DomRed Γ wf ρ wfρ)}
    -> `{P (CodRed Γ wf ρ wfρ a a' raa')}
    -> P (@LR_Pi l s notSProp Γ A sD Dom Cod lred B Dom' Cod' rred DomRed CodRed)})
  (HNe : `{P (@LR_Ne l Γ A Ane s lred B Bne rred neu areNeS)})
  (HU : `{ ∀ (IHLower : `{@P Small Γ s A B r}), P (@LR_U Γ A s lred B rred)})
  (HIdType : `{forall Rlhs Rrhs,
    P Rlhs -> P Rrhs -> P (@LR_IdType l Γ A s lhsA rhsA lred B lhsB rhsB rred Rlhs Rrhs)})
  (HId : `{forall Rty Rlhs Rrhs,
    P Rty -> P (@LR_Id l Γ A s tyA lhsA rhsA lred B tyB lhsB rhsB rred Rty Rlhs Rrhs)})
  : `{@P l Γ s A B r}.
Proof.
  assert (forall Γ s A B r, P Small Γ s A B r) as zero.
  { intros *.
    destruct r as (RAB & r).
    induction r.
    apply (HEmpty Small).
    apply (HNat Small).
    subst; apply (HPiImpr Small).
    apply (HPi Small _ notSProp _ _ _ _ _ lred _ _ _ rred _ _ X X0).
    apply (HNe Small).
    discriminate isLarge.
    subst; eapply (HIdType Small _ _ _ _ _ lred _ _ _ rred _ _ IHr1 IHr2).
    subst; eapply (HId Small _ _ _ _ _ _ lred _ _ _ _ rred _ _ _ IHr).
  }
  intros *.
  destruct l.
  apply zero.
  destruct r as (RAB & r).
  induction r.
  apply (HEmpty Large).
  apply (HNat Large).
  subst; apply (HPiImpr Large).
  apply (HPi Large _ notSProp _ _ _ _ _ lred _ _ _ rred _ _ X X0).
  apply (HNe Large).
  dependent destruction isLarge.
  dependent destruction isType.
  eapply HU.
  apply zero.
  subst; eapply (HIdType Large _ _ _ _ _ lred _ _ _ rred _ _ IHr1 IHr2).
  subst; eapply (HId Large _ _ _ _ _ _ lred _ _ _ _ rred _ _ _ IHr).
Qed.


(* Some Ltac2 tools. *)
Ltac2 lrconstructor () := eapply_list ['@LR_Empty; '@LR_Nat; '@LR_PiImpredicative; '@LR_Pi; '@LR_Ne; '@LR_U; '@LR_IdType; '@LR_Id].

Ltac2 lrrdecode a :=
  let datac := match a with
    | Some h => fun t => eapply $t in $h
    | None => fun t => eapply $t
  end
  in
  List.fold_right
    (fun t tac () => Control.plus (fun () => datac t) (fun _ => tac ()))
    ['@LR_Empty_R; '@LR_Nat_R; '@LR_PiImpredicative_R; '@LR_Pi_R; '@LR_Ne_R; '@LR_U_R; '@LR_IdType_R; '@LR_Id_R] (fun () => fail) ().


Lemma LR_easy_invert `(R : Γ ⊩⟨ l ⟩ A ≡ B # s) : match A return Type@{SetPlusTwo} with
| tPi sD Dom Cod => match decideSProp s with
  | inl isSProp => ∑ lred Dom' Cod' rred NfDom dnDomDom' NfCod dnCodCod',
    eq_rect s (fun s => _ ⊩⟨ _ ⟩ _ ≡ _ # s) R _ isSProp =
    @LR_PiImpredicative l Γ A sD Dom Cod lred B Dom' Cod' rred  NfDom dnDomDom' NfCod dnCodCod'
  | inr notSProp => ∑ lred Dom' Cod' rred DomRed CodRed,
  R = @LR_Pi l s (fromNeg notSProp) Γ A sD Dom Cod lred B Dom' Cod' rred DomRed CodRed
  end
| tNat => ∑ lred rred, R = LR_Nat l lred rred
| tEmpty => ∑ lred rred, R = LR_Empty l lred rred
| tU sU => ∑ lred rred (e : l = Large) (e2 : s = sType),
    eq_rect s (fun s => _ ⊩⟨ _ ⟩ _ ≡ _ # s)
      (eq_rect l (fun l => _ ⊩⟨ l ⟩ _ ≡ _ # _) R _ e) _ e2 = LR_U (s := sU) lred rred
| tIdType s' lhsA rhsA => ∑ (isSProp : s = sSProp) lred lhsB rhsB rred Rlhs Rrhs,
    eq_rect s (fun s => _ ⊩⟨ _ ⟩ _ ≡ _ # s) R _ isSProp =
    @LR_IdType l Γ A s' lhsA rhsA lred B lhsB rhsB rred Rlhs Rrhs
| tId s' tyA lhsA rhsA => ∑ (isSProp : s = sSProp) lred tyB lhsB rhsB rred Rty Rlhs Rrhs,
    eq_rect s (fun s => _ ⊩⟨ _ ⟩ _ ≡ _ # s) R _ isSProp =
    @LR_Id l Γ A s' tyA lhsA rhsA lred B tyB lhsB rhsB rred Rty Rlhs Rrhs
| _ => unit
end.
Proof.
  induction R using LR_rect; destruct A; try (exact tt); clear X X0.
  all: try (eapply WfRedTyPrc.NoRed in lred as h > [ltac1:(noconf h)|constructor]).
  all: try (destruct areNeS as [h]; dependent destruction h).
  3: rewrite decideSProp_isSProp.
  4: rewrite (decideSProp_notSProp (toNeg notSProp)).
  all: repeat (Control.plus (fun () => exists eq_refl) (fun _ => econstructor)).
Qed.

Ltac2 given_name_of_sigma constr :=
  lazy_match! constr with
  Sig ?b => match Constr.Unsafe.kind b with
    | Constr.Unsafe.Lambda b _ => match Constr.Binder.name b with
      | Some i => i | None => @fst end
    | _ => @fst
    end end.

From Equations Require Import CoreTactics.
Ltac2 lr_easy_invert c :=
  ltac1:(block_goal);
  let fid := Fresh.fresh (Fresh.Free.of_goal ()) @inv
  in
  assert ($fid := LR_easy_invert $c);
  hnf in $fid;
  try (rewrite decideSProp_isSProp in $fid);
  try (erewrite decideSProp_notSProp in $fid);
  let rec loop () := try (let cfid := Control.hyp fid in
    let prident := Fresh.fresh (Fresh.Free.of_goal ())
      (given_name_of_sigma (Constr.type cfid)) in
    destruct $cfid as ($prident & $fid);
    match! (Constr.type (Control.hyp prident)) with
      | _ = _ => ltac1:(i |- noconf i) (Ltac1.of_ident prident);
        ltac1:(i |- simplify_equations_in i) (Ltac1.of_ident fid)
      | _ => ()
    end;
    loop ())
  in loop ();
  let cfid := Control.hyp fid in try (rewrite -> $cfid in *; clear $fid)
  ; ltac1:(unblock_goal).



Definition RelAtε@{} `(decl (⊢ Δ)) (t t' : nat -> tm) := unit.

Module RelAtSnoc.
Record RelAtSnoc@{}
  (RInit : forall `(wf : decl (⊢ Δ)), subst -> subst -> Type@{SetPlusOne})
  (RHead : forall `(wf : decl (⊢ Δ)) `(rσσ' : RInit wf σ σ'), tm -> tm -> Type@{SetPlusOne})
  `(wf : decl (⊢ Δ)) (t t' : nat -> tm) : Type@{SetPlusOne} := {
  InitRel : RInit wf (rscomp S t) (rscomp S t') ;
  HeadRel : RHead wf InitRel (t 0) (t' 0)
}.
End RelAtSnoc.
Export RelAtSnoc(RelAtSnoc(..)).

(* If we were blindly applying first-orderization, we'd have a definition that
works for telescopes in any context. However, we're only going to use it in the empty context, so we can simplify quite a bit. *)

Inductive TelRed_tot@{} : context -> context -> (forall `(decl (⊢ Δ)), (nat -> tm) -> (nat -> tm) -> Type@{SetPlusOne}) -> Type@{SetPlusTwo} :=
| TelRed_tot_ε
  : TelRed_tot ε ε (@RelAtε)
| TelRed_tot_snoc
  `(RTT' : forall `(wf : decl (⊢ Δ)), subst -> subst -> Type@{SetPlusOne})
  `(InitRel : TelRed_tot T1 T2 (@RTT'))
  `(HeadRel : forall `(wf : decl (⊢ Δ)) `(rσσ' : RTT' wf σ σ'), Δ ⊩⟨ Large ⟩ A[σ] ≡ A'[σ'] # s)
  : TelRed_tot (T1 ,, A # s) (T2 ,, A' # s) (@RelAtSnoc (@RTT') (fun Δ wf σ σ' rσσ' => LR_R (@HeadRel Δ wf σ σ' rσσ'))).

Definition TelRed@{} T T' :=
  @Sig@{SetPlusTwo SetPlusTwo}
  (forall `(decl (⊢ Γ)), subst -> subst -> Type@{SetPlusOne})
  (TelRed_tot T T').

Definition TelRed_R@{} `(TR : TelRed T T') `(wf : decl (⊢ Γ)) := fst TR _ wf.

Definition TelRed_ε : TelRed ε ε.
Proof.
  eexists.
  apply TelRed_tot_ε.
Defined.

Definition TelRed_snoc
  `(InitRel : TelRed T1 T2)
  `(HeadRel : forall `(wf : decl (⊢ Δ)) `(rσσ' : TelRed_R InitRel wf σ σ'), Δ ⊩⟨ Large ⟩ A[σ] ≡ A'[σ'] # s)
  : TelRed (T1 ,, A # s) (T2 ,, A' # s).
Proof.
  eexists.
  unshelve (apply TelRed_tot_snoc) > [eapply TelRed_R; Control.shelve ()|..]; ltac1:(cycle 1).
  - intros. eapply InitRel.
  - intros. eapply HeadRel. eassumption.
Defined.

Theorem TelRed_rect@{m}
   (P : ∀ `(@TelRed T1 T2), Type@{m})
   (Hε : `{P (@TelRed_ε)})
   (Hsnoc : `{forall InitRel HeadRel,
     `{P InitRel} -> P (@TelRed_snoc T1 T2 InitRel A A' s HeadRel)})
  : `{@P A B r}.
Proof.
  intros ?? r.
  destruct r as (? & r).
  induction r.
  - apply Hε.
  - eapply (Hsnoc _ _ _ _ _ _ _ IHr).
Qed.

Instance Signature_TelRed
  : forall T1 T2, Signature (TelRed T1 T2)
    (sigma (fun _ : context => context)) (fun p => TelRed p.(pr1) p.(pr2)).
Proof. intros. eexists (sigmaI _ _ _). eassumption. Defined.

