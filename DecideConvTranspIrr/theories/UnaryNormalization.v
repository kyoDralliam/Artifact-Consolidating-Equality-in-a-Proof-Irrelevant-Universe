From MetaMLTT Require Import Prelude Syntax Context Paranoiac Renaming Weakening.
From MetaMLTT Require Import ElpiUtils.
From Corelib Require Import CRelationClasses.

Abbreviation decl := Paranoiac.derivation (j in scope decl_j_scope).
Import Props.
Import Props.Introductions.
Import UntypedNotations.

Variant level :=
  | Small
  | Large.

Derive NoConfusion EqDec for level.

Lemma decideSProp s : (s = sSProp) + (s = sSProp -> False).
Proof.
  destruct (eq_dec s sSProp) > [left; assumption|right; assumption].
Defined.

Lemma decideSProp_isSProp : decideSProp sSProp = inl eq_refl.
Proof. unfold decideSProp. rewrite eq_dec_refl. reflexivity. Qed.

Inductive sBot : SProp := .
Definition fromNeg `(h : A -> False) : A -> sBot.
Proof. intros ; now destruct h. Qed.

Definition toNeg `(h : A -> sBot) : A -> False.
Proof. intros; now destruct h. Qed.

Definition notSProp_canon `(s <> sSProp) : s <> sSProp.
Proof.
  destruct (decideSProp s) as [|notSProp]> [|exact notSProp].
  assert sBot as [].
  assert False as []; eauto.
Defined.

Check fun {s} (h1 h2 : s <> sSProp) => eq_refl :> notSProp_canon h1 = notSProp_canon h2.

Lemma decideSProp_notSProp `(notSProp : s <> sSProp) : decideSProp s = inr (notSProp_canon notSProp).
Proof.
  unfold notSProp_canon.
  destruct (decideSProp s) > [exfalso; eauto| reflexivity].
Qed.


Inductive NKind :=
(* One-step untyped reduction (for both types and terms) *)
| redos (Γ : context) (A A' : tm)
(* Multi-step untyped reduction (transitive closure of one-step reduction) *)
| redms (Γ : context) (A A' : tm)
(* Multi-step well-typed reductions *)
| rty (Γ : context) (A A' : tm) (s : sort)
| rtm (Γ : context) (t t' : tm) (A : tm) (s : sort)
(* Normalizing types and terms *)
| nty (Γ : context) (A Nf : tm) (s : sort)
| ntm (Γ : context) (t nf A Nf : tm) (s : sort)
| nfty (Γ : context) (A Nf : tm) (s : sort)
| nftm (Γ : context) (t nf A Nf : tm) (s : sort)
| ne (Γ : context) (t n A : tm) (s : sort)
(* whnf *)
| whnf (Γ : context) (t : tm)
| whne (Γ : context) (t : tm)
.

Derive NoConfusion for NKind.

Import UntypedNotations.

Definition posTyb (t : tm) := match t with
  | tPi _ _ _ => false
  | _ => true
  end.

Definition ConvertPiReducesTo
  (sDom : sort) (s : sort) (Dom1 Cod1 Dom2 Cod2 : tm) (x : tm) : tm
  :=
  let a2 := tRel 0 in
  let a1 := tConvert sDom Dom2⟨↑⟩ Dom1⟨↑⟩ a2 in
  let b1 := tApp sDom Dom1⟨↑⟩ Cod1⟨up_ren ↑⟩ x⟨↑⟩ a1 in
  let b2 := tConvert s Cod1⟨up_ren ↑⟩[a1..] Cod2⟨up_ren ↑⟩[a2..] b1 in
  tLam b2.

Module Deep.
Reserved Notation "Γ ⊢ t ↝ u" (u at level 50).
Reserved Notation "Γ ⊢ t ↝* u" (u at level 40).

#[universes(polymorphic=no)]
Inductive deep : NKind -> Set :=
| AppCong
  `(Γ ⊢ f ↝ g)
  : `{Γ ⊢ tApp sDom Dom Cod f a ↝ tApp sDom Dom Cod g a}

| Beta
  : `{Γ ⊢ tApp sDom Dom Cod (tLam t) a ↝ t[a ..]}

| NatElimCong
  `(Γ ⊢ n ↝ n')
  : `{Γ ⊢ tNatElim sNat P hz hs n ↝ tNatElim sNat P hz hs n'}

| NatElimZero
  : `{Γ ⊢ tNatElim sNat P hz hs tZero ↝ hz}

| NatElimSucc
  : `{Γ ⊢ tNatElim sNat P hz hs (tSucc n) ↝ hs[tNatElim sNat P hz hs n .: n ..]}

| EmptyElimCong
  `(sEmpty <> sSProp)
  `(Γ ⊢ n ↝ n')
  : `{Γ ⊢ tEmptyElim sEmpty P n ↝ tEmptyElim sEmpty P n'}

| CastRule
    `(nty Γ A nfA s ⇓)
    `(nty Γ B nfB s ⇓)
    `(nfA = nfB)
    : `{Γ ⊢ tCast s A B p x ↝ tConvert s A B x}

| Transp
    `(ntm Γ x nfy A Nfx s ⇓)
    `(ntm Γ y nfy A Nfy s ⇓)
    `(nfx = nfy)
    `(Px = P[x..])
    `(Py = P[y..])
    : `{Γ ⊢ tTransp s A x sP P h y p ↝ tConvert sP Px Py h}

| ConvertCong1
    `(nty Γ A nfA s ⇓)
    `(nty Γ B nfB s ⇓)
    `(nfA = nfB)
    `(Γ ⊢ A ↝ A'')
    `(Γ ⊢ A ↝* A' # s)
  : `{Γ ⊢ tConvert s A B x ↝ tConvert s A' B x}

| ConvertCong2
    `(nty Γ A nfA s ⇓)
    `(nty Γ B nfB s ⇓)
    `(nfA = nfB)
    `(whnf Γ A ⇓)
    `(Γ ⊢ B ↝ B'')
    `(Γ ⊢ B ↝* B' # s)
  : `{Γ ⊢ tConvert s A B x ↝ tConvert s A B' x}

| ConvertRedPi
    `(nty Γ (tPi sDom Dom1 Cod1) Nf s ⇓)
    `(nty Γ (tPi sDom Dom2 Cod2) Nf s ⇓)
  : `{Γ ⊢ tConvert s (tPi sDom Dom1 Cod1) (tPi sDom Dom2 Cod2) x ↝
        ConvertPiReducesTo sDom s Dom1 Cod1 Dom2 Cod2 x
      }

| ConvertRedEmpty
  : `{Γ ⊢ tConvert s tEmpty tEmpty x ↝ x}

| ConvertRedNat
  : `{Γ ⊢ tConvert s tNat tNat x ↝ x}

| ConvertRedU
  : `{Γ ⊢ tConvert sType (tU s) (tU s) x ↝ x}

| ConvertRedIdType
  `(nty Γ (tIdType s X1 Y1) Nf sSProp ⇓)
  `(nty Γ (tIdType s X2 Y2) Nf sSProp ⇓)
  : `{Γ ⊢ tConvert sSProp (tIdType s X1 Y1) (tIdType s X2 Y2) x ↝ x}

| ConvertRedId
  `(nty Γ (tId s X1 lhs1 rhs1) Nf sSProp ⇓)
  `(nty Γ (tId s X2 lhs2 rhs2) Nf sSProp ⇓)
  : `{Γ ⊢ tConvert sSProp (tId s X1 lhs1 rhs1) (tId s X2 lhs2 rhs2) x ↝ x}

| ConvertRedNe
    `(ne Γ A Ne (tU s) sType ⇓)
    `(ne Γ B Ne (tU s) sType ⇓)
    `(whne Γ A ⇓)
    `(whne Γ B ⇓)
  : `{Γ ⊢ tConvert s A B x ↝ x}

(* Would work but issues with deriving the strong induction principle automatically *)
(* | RedTy
  `(TransitiveClosure.transclos (fun A A' => Γ ⊢ A ↝ A') A A')
  `(decl (Γ ⊢ A ≡ A' # s))
  : Γ ⊢ A ↝* A' # s *)

| RedNoStep
  : `(Γ ⊢ t ↝* t)

| RedStep
  `(Γ ⊢ t ↝ u)
  `(Γ ⊢ u ↝* v)
  : Γ ⊢ t ↝* v

| RedTy
  `(Γ ⊢ A ↝* A')
  `(whnf Γ A' ⇓)
  `(decl (Γ ⊢ A ≡ A' # s))
  : Γ ⊢ A ↝* A' # s

| RedTm
  `(Γ ⊢ t ↝* u)
  `(whnf Γ u ⇓)
  `(decl (Γ ⊢ t ≡ u ⦂ A # s))
  : Γ ⊢ t ↝* u ⦂ A # s

| NormType
  `(Γ ⊢ A ↝* A' # s)
  `((nfty Γ A' Nf s) ⇓)
  : (nty Γ A Nf s) ⇓

| NormTm
  `(Γ ⊢ A ↝* A' # s)
  `(Γ ⊢ t ↝* t' ⦂ A' # s)
  `((nftm Γ t' nf A' Nf s)⇓)
  `(s = sSProp -> False)
  : (ntm Γ t nf A Nf s)⇓

| IrrelTm
  `(nty Γ A Nf sSProp ⇓)
  `(decl (Γ ⊢ t ⦂ A # sSProp))
  : ntm Γ t (dummyNf Nf) A Nf sSProp ⇓

| PiTyNf
  `(nty Γ Dom NfDom sD ⇓)
  `(nty (Γ ,, Dom # sD) Cod NfCod s ⇓)
  : nfty Γ (tPi sD Dom Cod) (tPi sD NfDom NfCod) s ⇓

| NatTyNf
  `(decl (⊢ Γ))
  : `{nfty Γ tNat tNat s ⇓}

| EmptyTyNf
  `(decl (⊢ Γ))
  : `{nfty Γ tEmpty tEmpty s ⇓}

| UTyNf
  `(decl (⊢ Γ))
  : `{nfty Γ (tU s) (tU s) sType ⇓}

| IdTypeNf
    `(nty Γ A NfA s ⇓)
    `(nty Γ B NfB s ⇓)
  : `{nfty Γ (tIdType s A B) (tIdType s NfA NfB) sSProp ⇓}

| IdNf
    `(ntm Γ x nfx A NfA s ⇓)
    `(ntm Γ y nfy A NfA s ⇓)
  : `{nfty Γ (tId s A x y) (tId s NfA nfx nfy) sSProp ⇓}

| NeTyNf
  `(ne Γ A Ne (tU s) sType ⇓)
  : nfty Γ A Ne s ⇓

| PiTmNf
  `(s <> sSProp -> ntm Γ Dom NfDom (tU sD) (tU sD) sType ⇓)
  `(s = sSProp -> nty Γ Dom NfDom sD ⇓)
  `(ntm (Γ ,, Dom # sD) Cod NfCod (tU s) (tU s) sType ⇓)
  : `(nftm Γ (tPi sD Dom Cod) (tPi sD NfDom NfCod) (tU s) (tU s) sType ⇓)

| NatTmNf
  `(decl (⊢ Γ))
  : `{nftm Γ tNat tNat (tU s) (tU s) sType ⇓}

| EmptyTmNf
  `(decl (⊢ Γ))
  : `{nftm Γ tEmpty tEmpty (tU s) (tU s) sType ⇓}

| IdTypeTmNf
    `(ntm Γ A NfA (tU s) (tU s) sType ⇓)
    `(ntm Γ B NfB (tU s) (tU s) sType ⇓)
  : `{nftm Γ (tIdType s A B) (tIdType s NfA NfB) (tU sSProp) (tU sSProp) sType ⇓}

| IdTmNf
    `(ntm Γ A NfA (tU s) (tU s) sType ⇓)
    `(ntm Γ x nfx A NfA s ⇓)
    `(ntm Γ y nfy A NfA s ⇓)
  : `{nftm Γ (tId s A x y) (tId s NfA nfx nfy) (tU sSProp) (tU sSProp) sType ⇓}

| FunTmNf
  `(nty Γ Dom NfDom sD ⇓)
  `(nty (Γ ,, Dom # sD) Cod NfCod s ⇓)
  `(decl (Γ ⊢ f ⦂ tPi sD Dom Cod # s))
  `(ntm (Γ ,, Dom # sD) (eta_expand sD Dom Cod f) nf Cod NfCod s ⇓)
  : nftm Γ f (tLam nf) (tPi sD Dom Cod) (tPi sD NfDom NfCod) s ⇓

| ZeroTmNf
  `(decl (⊢ Γ))
  : `{nftm Γ tZero tZero tNat tNat s ⇓}

| SuccTmNf
  `(ntm Γ t nf tNat tNat s ⇓)
  : `{nftm Γ (tSucc t) (tSucc nf) tNat tNat s ⇓}

| NeTmNf
  `(nfty Γ A Nf s ⇓)
  `(ne Γ n nen A s ⇓)
  `(posTyb A)
  : nftm Γ n nen A Nf s ⇓

| VarNe {n}
  `(in_ctx Γ n A s)
  `(decl (Γ ⊢ R ≡ A # s))
  : ne Γ (tRel n) (tRel n) R s ⇓

| AppNe {Cod}
  `(nty Γ Dom NfDom sD ⇓)
  `(nty (Γ ,, Dom # sD) Cod NfCod s ⇓)
  `(ne Γ f nef (tPi sD Dom Cod) s ⇓)
  `(ntm Γ a nfa Dom NfDom sD ⇓)
  `(decl (Γ ⊢ R ≡ Cod[a ..] # s))
  : ne Γ (tApp sD Dom Cod f a) (tApp sD NfDom NfCod nef nfa) R s ⇓

| NatElimNe
  `(allowed_elimination elimkind.General s sP)
  `(ne Γ n nen tNat s ⇓)
  `(nty (Γ ,, tNat # s) P NfP sP ⇓)
  (* `(nty Γ P[tZero..] NfPz sP ⇓)
  `(nty (Γ ,, tNat # s) P[tSucc (tRel 0) .:s ↑] NfPs sP ⇓) *)
  `(ntm Γ hz nfhz P[tZero ..] NfPz sP ⇓)
  `(ntm (Γ ,, tNat # s ,, P # sP) hs nfhs
     P[ tSucc (tRel 1) .:s ↑ >>r ↑] NfPs sP ⇓)
  `(decl (Γ ⊢ R ≡ P[n ..] # sP))
  : ne Γ (tNatElim s P hz hs n) (natElimNf s NfP NfPz NfPs nfhz nfhs nen) R sP ⇓

| EmptyElimNe
  `(allowed_elimination elimkind.Explosion s sP)
  `(s = sSProp -> ⟦Γ ⊢ n ⦂ tEmpty # s⟧ × nen = dummyNf tEmpty)
  `(s <> sSProp -> ne Γ n nen tEmpty s ⇓)
  `(nty (Γ ,, tEmpty # s) P NfP sP ⇓)
  `(decl (Γ ⊢ R ≡ P[n ..] # sP))
  : ne Γ (tEmptyElim s P n) (tEmptyElim s NfP nen) R sP ⇓

| CastNe
    `(nty Γ A NfA s ⇓)
    `(nty Γ B NfB s ⇓)
    `(ntm Γ p nfp (tIdType s A B) (tIdType s NfA NfB) sSProp ⇓)
    `(ntm Γ x nfx A NfA s ⇓)
    `(NfA <> NfB)
    `(decl (Γ ⊢ R ≡ B # s))
  : `{ne Γ (tCast s A B p x) (tCast s NfA NfB nfp nfx) R s ⇓}

| TranspNe
  `(nty Γ A NfA s ⇓)
  `(ntm Γ x nfx A NfA s ⇓)
  `(nty (Γ ,, A # s) P NfP sP ⇓)
  `(ntm Γ h nfh P[x..] NfPx sP ⇓)
  `(ntm Γ y nfy A NfA s ⇓)
  `(ntm Γ p nfp (tId s A x y) (tId s NfA nfx nfy) sSProp ⇓)
  `(nty Γ P[x..] NfPx sP ⇓)
  `(nty Γ P[y..] NfPy sP ⇓)
  `(nfx <> nfy)
  `(decl (Γ ⊢ R ≡ P[y..] # sP))
  : `{ne Γ (tTransp s A x sP P h y p)  (transpNf s NfA nfx sP NfP NfPx nfh nfy NfPy nfp) R sP ⇓}


| ConvertNe
    `(nty Γ A NfA s ⇓)
    `(nty Γ B NfB s ⇓)
    `(⟦Γ ⊢ A ≡ B # s⟧)
    `(ntm Γ x nfx A NfA s ⇓)
    `(NfA <> NfB)
    `(decl (Γ ⊢ R ≡ B # s))
  : `{ne Γ (tConvert s A B x) (tConvert s NfA NfB nfx) R s ⇓}

| WhPi : `{whnf Γ (tPi sA A B) ⇓}
| WhNat : `{whnf Γ tNat ⇓}
| WhEmpty : `{whnf Γ tEmpty ⇓}
| WhU : `{whnf Γ (tU s) ⇓}
| WhIdType : `{whnf Γ (tIdType s A B) ⇓}
| WhId : `{whnf Γ (tId s A x y) ⇓}
| WhLam t : `{whnf Γ (tLam t) ⇓}
| WhZero : `{whnf Γ tZero ⇓}
| WhSucc t : `{whnf Γ (tSucc t) ⇓}
| WhNe `(whne Γ n ⇓) : `{whnf Γ n ⇓}
| WhRel n : `{whne Γ (tRel n) ⇓}
| WhApp s Dom Cod `(whne Γ n ⇓) a : `{whne Γ (tApp s Dom Cod n a) ⇓}
| WhNatElim s P hz hs `(whne Γ n ⇓) : `{whne Γ (tNatElim s P hz hs n) ⇓}
| WhEmptyElim s P `(s <> sSProp -> whne Γ n ⇓) : `{whne Γ (tEmptyElim s P n) ⇓}
| WhCast
    `(nty Γ A nfA s ⇓)
    `(nty Γ B nfB s ⇓)
  : nfA <> nfB -> `{whne Γ (tCast s A B p x) ⇓}
| WhTransp
    `(ntm Γ x nfx A Nfx s ⇓)
    `(ntm Γ y nfy A Nfy s ⇓)
  : nfx <> nfy -> `{whne Γ (tTransp s A x sP P h y p) ⇓}
| WhConvert
    `(nty Γ A nfA s ⇓)
    `(nty Γ B nfB s ⇓)
  : nfA <> nfB -> `{whne Γ (tConvert s A B x) ⇓}

where "t ⇓" := (deep t)
and   "Γ ⊢ t ↝ u" := (deep (redos Γ t u))
and   "Γ ⊢ t ↝* u" := (deep (redms Γ t u))
and   "Γ ⊢ A ↝* B # s" := (deep (rty Γ A B s))
and   "Γ ⊢ t ↝* u ⦂ A # s" := (deep (rtm Γ t u A s)).

Derive Signature for deep.

Record deepBin (j j' : NKind) := { left : j ⇓ ; right : j' ⇓ }.

Elpi deepind deep.
Derive Signature for deepP.
Arguments deepP _ {_} _.

Lemma deep_deepind (P : forall [j], j⇓ -> Type)
  : (forall `(H : j⇓), deepP P H -> P H)
  -> forall `(H : j⇓), P H.
Proof.
  intros IH.
  enough (∀ `(H : j⇓), deepP P H) by eauto.
  induction H; econstructor; eauto.
Defined.

Definition ctx_of_deep j :=
  match j with
  | redos Γ _ _ | redms Γ _ _ | rty Γ _ _ _ | rtm Γ _ _ _ _
  | nty Γ _ _ _ | ntm Γ _ _ _ _ _ | nfty Γ _ _ _
  | nftm Γ _ _ _ _ _ | ne Γ _ _ _ _
  | whnf Γ _ | whne Γ _ => Γ
  end.

Lemma Correct `(H : j⇓) : match j with
| nty Γ A _ s => decl (Γ ⊢ A # s)
| ntm Γ t _ A _ s => decl (Γ ⊢ t ⦂ A # s)
| nfty Γ A _ s => decl (Γ ⊢ A # s)
| nftm Γ t _ A _ s => decl (Γ ⊢ t ⦂ A # s)
| ne Γ t _ A s => decl (Γ ⊢ t ⦂ A # s)
| rty Γ A B s => decl (Γ ⊢ A ≡ B # s)
| rtm Γ t u A s => decl (Γ ⊢ t ≡ u ⦂ A # s)
| _ => unit
end.
Proof.
  induction H using deep_deepind.
  destruct X; try (first [exact tt | assumption]).
  all:
    let tac i := forward $i 1 > [eauto using wfCtxCons, wfTyEl with boundary; fail|]
    in
    let f () :=
      let hyps := Control.hyps () in
      let iter (k : ident * constr option * constr) := match k with
        | (i, None, t) => match! t with | _ -> _ => tac i | _ => () end
        | _ => ()
        end
      in List.iter iter hyps
    in Control.enter f.
  all: try assumption.
  all: try (tmcstr; eauto with typing boundary; fail).
  all: try (eapply wfTmConv > [tmcstr; tea; boundary|now sym]; fail).
  - boundary.
  - eapply wfTmConv > [boundary|now sym].
  - destruct (decideSProp s).
    + rewrite e; tmcstr; eauto; subst; eauto.
    + tmcstr; eauto with typing boundary.
  - destruct (decideSProp s) as [e|e] > [destruct (H e)|specialize (H0P e)].
    all: tmcstr > [|sym; tea]; tmcstr; tea.
Qed.

Lemma rtyCorrect `(Γ ⊢ A ↝* B # s) : ⟦Γ ⊢ A ≡ B # s⟧.
Proof. now apply (@Correct ltac2:(apply rty)). Qed.

Lemma rtmCorrect `(Γ ⊢ t ↝* u ⦂ A # s) : ⟦Γ ⊢ t ≡ u ⦂ A # s⟧.
Proof. now apply (@Correct ltac2:(apply rtm)). Qed.

Lemma nftyCorrect `(nfty Γ A Nf s ⇓) : ⟦Γ ⊢ A # s⟧.
Proof. eapply (@Correct ltac2:(apply nfty)); eassumption. Qed.

Lemma ntyCorrect `(nty Γ A Nf s ⇓) : ⟦Γ ⊢ A # s⟧.
Proof. eapply (@Correct ltac2:(apply nty)); eassumption. Qed.

Lemma nftmCorrect `(nftm Γ t nf A Nf s ⇓) : ⟦Γ ⊢ t ⦂ A # s⟧.
Proof. eapply (@Correct ltac2:(apply nftm)); eassumption. Qed.

Lemma ntmCorrect `(ntm Γ t nf A Nf s ⇓) : ⟦Γ ⊢ t ⦂ A # s⟧.
Proof. eapply (@Correct ltac2:(apply ntm)); eassumption. Qed.

Lemma neCorrect `(ne Γ t n A s ⇓) : ⟦Γ ⊢ t ⦂ A # s⟧.
Proof. eapply (@Correct ltac2:(apply ne)); eassumption. Qed.

Hint Resolve rtyCorrect rtmCorrect nftyCorrect ntyCorrect nftmCorrect ntmCorrect neCorrect : boundary.

Lemma Boundary `(h : j⇓) : match j with
| nftm Γ t nf A Nf s => nfty Γ A Nf s ⇓
| ntm Γ t nf A Nf s => nty Γ A Nf s ⇓
| _ => unit
end.
Proof.
  induction h; try (exact tt); tea.
  all: try (econstructor; eauto; fail).
  - econstructor.
    (* boundary should just work but does not. Why ? *)
    apply Correct, Boundaries.WfTy_WfCtx, ctx_ext_inversion in IHh; now destruct IHh.
  - econstructor; apply Correct in h1; cbn in h1; boundary.
  - econstructor; apply Correct in h1; cbn in h1; boundary.
  - econstructor.
    apply Correct in IHh. cbn in IHh. boundary.
Qed.

Lemma CorrectBnd `(H : j⇓) : match j with
| ntm Γ t _ A _ s
| nftm Γ t _ A _ s => decl (Γ ⊢ A # s)
| _ => unit
end.
Proof.
  destruct j; try (exact tt).
  all: apply Boundary in H; cbn in H; now apply Correct in H.
Qed.

Lemma wkConvertPiReducesTo :
  `{(ConvertPiReducesTo sDom s Dom1 Cod1 Dom2 Cod2 x) ⟨ ρ ⟩ =
    ConvertPiReducesTo sDom s Dom1⟨ρ⟩ Cod1⟨up_ren ρ⟩ Dom2⟨ρ⟩ Cod2⟨up_ren ρ⟩ x⟨ρ⟩ }.
Proof. intros; unfold ConvertPiReducesTo; now rasimpl. Qed.

Lemma Wk `(H : j⇓) `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ ctx_of_deep j) : match j with
| redos Γ A A' => Δ ⊢ A⟨ρ⟩ ↝ A'⟨ρ⟩
| redms Γ A A' => Δ ⊢ A⟨ρ⟩ ↝* A'⟨ρ⟩
| rty Γ A B s => Δ ⊢ A⟨ρ⟩ ↝* B⟨ρ⟩ # s
| rtm Γ t u A s => Δ ⊢ t⟨ρ⟩ ↝* u⟨ρ⟩ ⦂ A⟨ρ⟩ # s
| nty Γ A Nf s => nty Δ A⟨ρ⟩ Nf⟨ρ⟩ s ⇓
| ntm Γ t nf A Nf s => ntm Δ t⟨ρ⟩ nf⟨ρ⟩ A⟨ρ⟩ Nf⟨ρ⟩ s ⇓
| nfty Γ A Nf s => nfty Δ A⟨ρ⟩ Nf⟨ρ⟩ s ⇓
| nftm Γ t nf A Nf s => nftm Δ t⟨ρ⟩ nf⟨ρ⟩ A⟨ρ⟩ Nf⟨ρ⟩ s ⇓
| ne Γ t n A s => ne Δ t⟨ρ⟩ n⟨ρ⟩ A⟨ρ⟩ s ⇓
| whnf Γ t => whnf Δ t⟨ρ⟩ ⇓
| whne Γ t => whne Δ t⟨ρ⟩ ⇓
end.
Proof.
  induction H in Δ, wf, ρ, wfρ |- *.
  all: try (econstructor; try (wk; tea; tc); subst; eauto; fail).
  - lazy_match! goal with [|- _ ⊢ _ ↝ ?t] => eenough ($t = _) as -> end.
    apply Beta. fold rename. rasimpl. reflexivity.
  - lazy_match! goal with [|- _ ⊢ _ ↝ ?t] => eenough ($t = _) as -> end.
    apply NatElimSucc. fold rename. rasimpl. reflexivity.
  - cbn; econstructor; eauto; subst; eauto; now rasimpl.
  - cbn -[ConvertPiReducesTo].
    rewrite wkConvertPiReducesTo.
    econstructor; eauto.
  - cbn. especialize (IHdeep1 Δ wf ρ wfρ). apply Correct in IHdeep1 as IHcorrect.
    cbn in IHcorrect. econstructor. assumption.
    apply IHdeep2 > [|typeclasses eauto]. eauto using wfTyEl, WfCtxCons with boundary.
  - cbn.
    destruct (decideSProp s) as [e | e].
    + especialize (H2 e Δ wf ρ wfρ). apply Correct in H2 as IHcorrect.
      cbn in IHcorrect. econstructor > [intros; exfalso; eauto|intros;eauto|].
      apply IHdeep > [|typeclasses eauto]. eauto using wfTyEl, WfCtxCons with boundary.
    + especialize (H0 e Δ wf ρ wfρ). apply Correct in H0 as IHcorrect.
      cbn in IHcorrect. econstructor > [intros;eauto|intros; exfalso; eauto|].
      apply IHdeep > [|typeclasses eauto]. eauto using wfTyEl, WfCtxCons with boundary.
  - specialize (IHdeep1 Δ wf ρ wfρ). apply Correct in IHdeep1 as correct. cbn in correct.
    assert (decl (⊢ Δ ,, Dom⟨ρ⟩ # sD)) as wfext. { eauto using wfCtxCons with boundary. }
    specialize (IHdeep2 _ wfext (up_ren ρ) _).
    unshelve (especialize (IHdeep3 (Δ ,, Dom⟨ρ⟩ # sD) wfext (up_ren ρ) _)). rasimpl in IHdeep3.
    cbn.
    econstructor > [eassumption .. | | now rasimpl].
    all: wk with (A := tPi _ _ _); tea; tc.
  - econstructor > [..| destruct A; exact posTyb0]; eauto.
  - econstructor. eapply in_ctx_wk; eassumption. wk; tea; tc.
  - specialize (IHdeep1 _ wf ρ _).  apply Correct in IHdeep1 as cor. cbn in cor.
    assert (decl (⊢ Δ ,, Dom⟨ρ⟩ # sD)) as wfext. { eauto using wfCtxCons with boundary. }
    specialize (IHdeep2 _ wfext (up_ren ρ) _).
    cbn. econstructor; eauto.
    eapply (eq_rect _ (fun x => decl (_ ⊢ _ ≡ x # _))) > [wk; tea; tc|].
    now rasimpl.
  - specialize (IHdeep1 _ wf ρ _).
    assert (decl (⊢ Δ ,, tNat # s)) as wfext. { eauto with typing boundary. }
    specialize (IHdeep2 _ wfext (up_ren ρ) _).
    specialize (IHdeep3 _ wf ρ _).
    assert (decl (⊢ Δ ,, tNat # s ,, P⟨up_ren ρ⟩ # sP)) as wfextext.
    { apply Correct in IHdeep2. cbn in IHdeep2. eauto with typing boundary. }
    specialize (IHdeep4 _ wfextext (up_ren (up_ren ρ)) _).
    rasimpl in IHdeep3.
    rasimpl in IHdeep4.
    cbn. constructor > [try rasimpl; tea ..|].
    eapply (eq_rect _ (fun x => decl (_ ⊢ _ ≡ x # _))) > [wk; tea; tc|].
    now rasimpl.
  - assert ⟦⊢ Δ ,, tEmpty # s⟧ by eauto with typing boundary.
   cbn; econstructor; intros; eauto with typing boundary.
    + forward H 1; tea; destruct H; subst; split; eauto.
      change tEmpty with tEmpty⟨ρ⟩; wk; tea; tc.
    + applyFromCtx; eauto with typeclass_instances.
    + rasimpl. wk with (ρ:=ρ) in decl0 > [rasimpl in decl0; tea| | tc]; tea.
  - eapply CastNe; fold rename; eauto using wk_tm_inj.
    ren; boundary.
  - assert ⟦⊢ Δ ,, A⟨ρ⟩ # s⟧ as wfext by eauto using wfCtxCons with boundary.
    cbn; econstructor.
    1-8: eauto with typing typeclass_instances.
    + specialize (IHdeep4 _ wf ρ _); rasimpl in IHdeep4; rasimpl; tea.
    + specialize (IHdeep7 _ wf ρ _); rasimpl in IHdeep7; rasimpl; tea.
    + specialize (IHdeep8 _ wf ρ _); rasimpl in IHdeep8; rasimpl; tea.
    + eauto using wk_tm_inj.
    + wk with (ρ:=ρ) in decl0 > [..| tc]; tea ; rasimpl in decl0; now rasimpl.
  - eapply ConvertNe; fold rename.
    exact (IHdeep1 Δ wf ρ wfρ).
    exact (IHdeep2 Δ wf ρ wfρ).
    ren; boundary.
    exact (IHdeep3 Δ wf ρ wfρ).
    eauto using wk_tm_inj.
    ren; boundary.
  - eapply WhCast; fold rename.
    exact (IHdeep1 Δ wf ρ wfρ).
    exact (IHdeep2 Δ wf ρ wfρ).
    eauto using wk_tm_inj.
  - cbn; econstructor.
    + specialize (IHdeep1 _ wf ρ _); tea.
    + specialize (IHdeep2 _ wf ρ _); tea.
    + eauto using wk_tm_inj.
  - econstructor; fold rename; eauto.
    intros eq; eapply wk_tm_inj in eq; eauto.
Qed.

Lemma in_ctx_chCtx `(H : in_ctx Γ n A s) `(cctx : convctx Δ Γ)
  : ∑ B, in_ctx Δ n B s × decl (Δ ⊢ B ≡ A # s).
Proof.
  induction H in Δ, cctx |- *; dependent destruction cctx.
  - eexists; split > [econstructor|].
    ren > [eassumption| |typeclasses eauto]. eauto with typing boundary.
  - forward IHin_ctx 2 > [eassumption|].
    destruct IHin_ctx as (? & ? & ?).
    eexists; split > [econstructor; eassumption|].
    ren > [eassumption| |typeclasses eauto]. eauto with typing boundary.
Qed.

Lemma ChCtx `(H : j⇓) `(cctx : convctx Δ (ctx_of_deep j)) : match j with
| redos Γ A A' => Δ ⊢ A ↝ A'
| redms Γ A A' => Δ ⊢ A ↝* A'
| rty Γ A B s => Δ ⊢ A ↝* B # s
| rtm Γ t u A s => Δ ⊢ t ↝* u ⦂ A # s
| nty Γ A Nf s => nty Δ A Nf s ⇓
| ntm Γ t nf A Nf s => ntm Δ t nf A Nf s ⇓
| nfty Γ A Nf s => nfty Δ A Nf s ⇓
| nftm Γ t nf A Nf s => nftm Δ t nf A Nf s ⇓
| ne Γ t n A s => ne Δ t n A s ⇓
| whnf Γ t => whnf Δ t ⇓
| whne Γ t => whne Δ t ⇓
end.
Proof.
  induction H in Δ, cctx |- *.
  all: try (econstructor; eauto using Props.convctx_boundary; fail).
  1: econstructor; eauto; eapply (@Props.Substitution.chCtx ConvTy); eassumption.
  1: econstructor; eauto; eapply (@Props.Substitution.chCtx ConvTm); eassumption.
  3: destruct (decideSProp s) as [e|e] > [clear H H0|clear H1 H2].
  9: destruct (decideSProp s) as [e|e] > [clear H1 H2|clear H H0].
  all:
  let f (hyp,_,t) := Control.focus (Control.numgoals ()) (Control.numgoals ()) (fun () =>
    lazy_match! t with
    | forall _, _ -> _ => forward $hyp 2
      > [try eassumption|]
    | _ => ()
  end)
  in Control.enter (fun () => List.iter f (Control.hyps ())).
  all:
  let f () := lazy_match! goal with
  | [|- convctx _ _] => eapply convctx_wk1 > [try eassumption|try (eapply Props.Boundaries.ConvTy_WfTy_l; eapply (@Correct (nty _ _ _ _ _)); eassumption;fail)]
  | [|- _] => ()
  end
  in Control.enter f.
  all: try boundary; try (now constructor).
  - constructor; tea.
    eapply (@Props.Substitution.chCtx WfTm); eassumption.
  - econstructor; eauto; intros; exfalso; eauto.
  - eapply wfTyEl; boundary.
  - econstructor; eauto; intros; exfalso; eauto.
  - econstructor; tea.
    eapply (@Props.Substitution.chCtx WfTm); eassumption.
  - destruct (in_ctx_chCtx H cctx) as (? & ? & ?).
    econstructor; tea.
    trans > [|sym; tea].
    eapply (@Props.Substitution.chCtx ConvTy); tea.
  - econstructor; tea.
    eapply (@Props.Substitution.chCtx ConvTy); tea.
  - eapply convctx_wk1; tea. eauto with typing boundary.
  - econstructor; tea.
    eapply (@Props.Substitution.chCtx ConvTy); tea.
  - eauto with typing boundary.
  - econstructor; tea.
    + intros; specialize (H e); destruct H; split; tea.
      eapply (@Props.Substitution.chCtx WfTm); tea.
    + intros; subst; exfalso; eauto.
    + eapply (@Props.Substitution.chCtx ConvTy); tea.
  - eauto with typing boundary.
  - econstructor; tea.
    + intros; subst; exfalso;eauto.
    + intros; forward H1 1; tea.
    + eapply (@Props.Substitution.chCtx ConvTy); tea.
  - econstructor; tea.
    eapply (@Props.Substitution.chCtx ConvTy); tea.
  - econstructor; tea.
    eapply (@Props.Substitution.chCtx ConvTy); tea.
  - econstructor; tea.
    eapply (@Props.Substitution.chCtx ConvTy); tea.
    eapply (@Props.Substitution.chCtx ConvTy); tea.
Qed.

Lemma ConvNe `(H : ne Γ n nen A s ⇓) `(d : decl (Γ ⊢ A ≡ B # s))
  : ne Γ n nen B s ⇓.
Proof.
  revert d.
  dependent induction H; intros d.
  all: econstructor > [eassumption ..|];
    trans > [sym|]; eassumption.
Qed.

Lemma Whnf `(h : j⇓) : match j with
| nfty Γ A Nf s => whnf Γ A ⇓
| ne Γ t n A s => whne Γ t ⇓
| _ => unit
end.
Proof.
  induction h; try (exact tt);  try (constructor ; fail).
  all: Control.enter (fun ()=> try lazy_match! goal with | [h : _ × _ |- _] => let t := Control.hyp h in destruct $t ; tea end).
  all: repeat (econstructor; tea).
Qed.

Lemma reflRty `(⟦Γ ⊢ A # s⟧) `(whnf Γ A ⇓) : Γ ⊢ A ↝* A # s.
Proof.
  econstructor; tea.
  1: constructor.
  now apply convTyRefl.
Qed.

Lemma nftyToNty `(h : nfty Γ A Nf s ⇓) : nty Γ A Nf s ⇓.
Proof.
  econstructor; tea; apply reflRty; tea.
  1: boundary.
  now apply Whnf in h.
Qed.

Lemma neConv `(h : ne Γ t n A s ⇓) `(⟦Γ ⊢ A ≡ B # s⟧) : ne Γ t n B s ⇓.
Proof.
  dependent destruction h.
  all: econstructor; tea; trans; tea; now sym.
Qed.

Lemma convertRedNe
  `(ne Γ A Ne (tU s) sType ⇓)
  `(ne Γ B Ne (tU s) sType ⇓)
  : `{Γ ⊢ tConvert s A B x ↝ x}.
Proof. intros; econstructor; tea; eapply (@Whnf ltac2:(apply ne)); tea. Qed.

Inductive WHKind := WHNf | WHNe.
Derive NoConfusion for WHKind.

Inductive wh {Γ : context} {t : tm} : WHKind -> Set :=
| whNf `(whnf Γ t ⇓) : wh WHNf
| whNe `(whne Γ t ⇓) : wh WHNe.
Arguments wh : clear implicits.
Derive Signature for wh.

Lemma convertRedConv `(⟦⊢ Γ⟧) `(h : Γ ⊢ tConvert s A B x ↝ t) :
  ∑ nf, nty Γ A nf s ⇓ × (nty Γ B nf s ⇓).
Proof.
  dependent destruction h; subst; eexists; split; tea.
  all: try (eapply nftyToNty; econstructor; tea; fail).
Qed.

Lemma emptyNtyInv `(nty Γ tEmpty Nf s ⇓) : Nf = tEmpty.
Proof.
  dependent destruction H.
  repeat (dependent destruction H).
  dependent destruction H0 > [reflexivity| dependent destruction H0].
Qed.

Lemma natNtyInv `(nty Γ tNat Nf s ⇓) : Nf = tNat.
Proof.
  dependent destruction H.
  repeat (dependent destruction H).
  dependent destruction H0 > [reflexivity| dependent destruction H0].
Qed.

Lemma uNtyInv `(nty Γ (tU s') Nf s ⇓) : Nf = tU s'.
Proof.
  dependent destruction H.
  repeat (dependent destruction H).
  dependent destruction H0 > [reflexivity| dependent destruction H0].
Qed.

Lemma neNftyInv `(h : nfty Γ A Nf s ⇓) `(wh : whne Γ A ⇓) : ne Γ A Nf (tU s) sType ⇓.
Proof.
  dependent destruction h; tea; dependent destruction wh.
Qed.


Lemma Det `(h : j⇓) : match j return Set with
  | redos Γ t u =>
    (forall j, wh Γ t j -> False) ×
    (forall `(Γ ⊢ t ↝ u'), u' = u)
  | redms Γ t u =>
    (* (forall j, wh j Γ t -> t = u) ×  *)
    forall `(Γ ⊢ t ↝* v) `(whnf Γ v ⇓), Γ ⊢ u ↝* v
  | rty Γ A B s => forall `(Γ ⊢ A ↝* B' # s'), B' = B (*/\ s = s'*)
  | rtm Γ t u A s => forall `(Γ ⊢ t ↝* u' ⦂ A' # s'), u' = u
  | nty Γ A Nf s => forall `(nty Γ A Nf' s ⇓), Nf = Nf'
  | ntm Γ t nf A Nf s => forall `(ntm Γ t nf' A Nf' s ⇓), nf = nf' /\ Nf = Nf'
  | nfty Γ A Nf s => forall `(nfty Γ A Nf' s ⇓), Nf = Nf'
  | nftm Γ t nf A Nf s => forall `(nftm Γ t nf' A Nf' s ⇓), nf = nf' /\ Nf = Nf'
  | ne Γ t n A s => forall `(ne Γ t n' A s ⇓), n = n'
  | whnf Γ t => (forall `(Γ ⊢ t ↝ u), False) × forall `(Γ ⊢ t ↝* u), t = u
  | whne Γ t => (forall `(Γ ⊢ t ↝ u), False) × forall `(Γ ⊢ t ↝* u), t = u
  end.
Proof.
  induction h.
  all: Control.enter (fun () => try lazy_match! goal with [ |- _ × _] => split > [Control.shelve ()|] end).
  all: intros * h'; try (exact I); dependent destruction h'.
  Unshelve.
  all: Control.enter (fun () => repeat lazy_match! goal with [ h : _ × _ |- _] => let h' := Control.hyp h in let wh := Fresh.in_goal @whNoRed in destruct $h' as [$wh $h] end).
  all: try (first [reflexivity |
    (* intros; exfalso; eapply whNoRed; tea; econstructor; fail| *)
    f_equal; eauto; fail|
    split; f_equal; eauto; fail|
    dependent destruction h; fail|
    dependent destruction h'; fail|
    exfalso; eauto; fail|
    exfalso; eapply whNoRed; econstructor; tea; constructor; fail|
    eauto; fail]).
  all: try lazy_match! goal with
  | [h : _ ⊢ tPi _ _ _ ↝ _ |- _] => dependent destruction $h
  | [h : _ ⊢ tEmpty ↝ _ |- _] => dependent destruction $h
  | [h : _ ⊢ tNat ↝ _ |- _] => dependent destruction $h
  | [h : _ ⊢ tU _ ↝ _ |- _] => dependent destruction $h
  | [h : _ ⊢ tIdType _ _ _ ↝ _ |- _] => dependent destruction $h
  | [h : _ ⊢ tId _ _ _ _ ↝ _ |- _] => dependent destruction $h
  end.
  all: try (intros ? x; dependent destruction x; fail).
  all: try (first [
      dependent destruction h'; fail |
      dependent destruction h'1; fail |
      dependent destruction h'2; fail |
      dependent destruction h2; fail]).
  - subst. econstructor.
  - intros; constructor.
  - intros ; econstructor; tea.
  - intros wh; exfalso; eauto using whNf.
  - forward IHh1 2> [eassumption|subst]; eauto.
  - forward IHh1 3; tea.
    symmetry; eauto.
  - forward IHh1 3; tea.
    symmetry; eauto.
  - forward IHh1 3; tea; subst; eauto.
  - forward IHh1 3; tea.
    forward IHh2 4; tea.
    subst; eauto.
  - forward IHh1 3; tea; destruct IHh1.
    forward IHh2 3; tea; destruct IHh2; subst; eauto.
  - destruct (decideSProp s).
    1: forward H4 1; tea; forward H2 3; tea.
    2: forward H3 1; tea ; forward H0 4; tea; destruct H0.
    all: Control.enter (fun () => forward IHh 3; tea; destruct IHh; subst; eauto).
  - forward IHh1 3; tea; destruct IHh1.
    forward IHh2 3; tea; destruct IHh2; subst; eauto.
  - forward IHh1 3; tea; destruct IHh1.
    forward IHh2 3; tea; destruct IHh2.
    forward IHh3 3; tea; destruct IHh3; subst; eauto.
  - forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 3; tea; destruct IHh3; subst; eauto.
  - forward IHh 3; tea; destruct IHh; subst; eauto.
  - forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 2; tea.
    forward IHh4 3; tea; destruct IHh4; subst; eauto.
  - forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 3; tea; destruct IHh3.
    forward IHh4 3; tea; destruct IHh4; subst; eauto.
  - forward IHh 2; tea.
    destruct (decideSProp s) as [e|e].
    + forward H 1; eauto; destruct H; forward H2 1; eauto; destruct H2; now subst.
    + forward H3 1; eauto; forward H1 3; eauto; now subst.
  - forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 3; tea; destruct IHh3.
    forward IHh4 3; tea; destruct IHh4; subst; eauto.
  - forward IHh2 3; tea; destruct IHh2; subst.
    forward IHh3 2; tea; subst.
    forward IHh4 3; tea; destruct IHh4; subst.
    forward IHh5 3; tea; destruct IHh5; subst.
    forward IHh6 3; tea; destruct IHh6; subst.
    forward IHh8 2; tea; subst.
    reflexivity.
  - forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 3; tea; destruct IHh3.
    subst; eauto.
  - dependent destruction h'1.
    + exfalso; eauto.
    + dependent destruction h.
  - dependent destruction h'1; try (dependent destruction h; fail).
    exfalso; eauto.
  - dependent destruction h'1.
    forward H0 1; tea; destruct H0; exfalso; eauto.
  - dependent destruction h'1.
    forward IHh1 2; tea.
    forward IHh2 2; tea.
    subst; exfalso; eauto.
  - dependent destruction h'1.
    subst; forward IHh1 2; tea; forward IHh2 2; tea; subst.
    destruct (IHh1 h'1_1); destruct (IHh2 h'1_2); subst.
    exfalso; eauto.
  - eapply convertRedConv in h'1 as (? & ? & ?).
    2: eapply Correct in h1; cbn in h1; boundary.
    forward IHh1 2; tea.
    forward IHh2 2; tea.
    subst; exfalso; eauto.
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: dependent destruction H; eauto using whNf, whNe.
  - intros ? wh; dependent destruction wh; repeat (dependent destruction H).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: dependent destruction H; eauto using whNf, whNe.
  - intros ? wh; dependent destruction wh; repeat (dependent destruction H).
  - intros ? wh; dependent destruction wh; repeat (dependent destruction H).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H0.
    all: Control.enter (fun () => dependent destruction H0; forward H0 1; tea); eauto using whNf, whNe.
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; subst; forward IHh1 3; tea; forward IHh2 3; tea; destruct IHh1; destruct IHh2; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: dependent destruction H; eapply emptyNtyInv in H; eapply emptyNtyInv in H0; subst; eauto.
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: dependent destruction H; eapply natNtyInv in H; eapply natNtyInv in H0; subst; eauto.
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: dependent destruction H; eapply uNtyInv in H; eapply uNtyInv in H0; subst; eauto.
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: Control.enter (fun () => dependent destruction H; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? wh; dependent destruction wh.
    1: dependent destruction H.
    all: dependent destruction H.
    all: Control.enter (fun () => repeat lazy_match! goal with | [ h : nty _ _ _ _ ⇓ |- _] => dependent destruction $h end).
    all: Control.enter (fun () => repeat lazy_match! goal with | [ h : _ ⊢ _ ↝* _ # _ |- _] => dependent destruction $h end).
    all: Control.enter (fun () => forward IHh3 2; tea; forward IHh4 2; tea; subst).
    all: Control.enter (fun () => repeat lazy_match! goal with | [ h : nfty _ _ _ _ ⇓ |- _] => eapply neNftyInv in $h ; tea end).
    all: Control.enter (fun () => forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto).
  - intros ? red; dependent destruction red; eauto; dependent destruction h.
  - intros ? red; dependent destruction red; eauto; dependent destruction h.
  - intros ? red; dependent destruction red; eauto; dependent destruction h.
  - intros ? red; dependent destruction red; forward H0 1; tea; destruct H0; eauto.
  - intros ? red; dependent destruction red; forward IHh1 2; tea; forward IHh2 2; tea; subst; eauto.
  - intros ? red; dependent destruction red; subst; forward IHh1 3; tea; forward IHh2 3; tea; destruct IHh1; destruct IHh2; subst; eauto.
  - intros ? red; eapply convertRedConv in red.
    2: eapply Correct in h1; cbn in h1; boundary.
    destruct red as (? & ? & ?).
    forward IHh1 2; tea; forward IHh2 2 ; tea; subst; eauto.
Qed.

Lemma ntyToNfty `(red : Γ ⊢ A ↝* A' # s) `(h : nty Γ A Nf s ⇓) : nfty Γ A' Nf s ⇓.
Proof.
  dependent destruction h.
  destruct (Det red _ _ h1).
  assumption.
Qed.


Lemma whNoRed `(h : Γ ⊢ t ↝ u) : forall `(wht : wh Γ t j), False.
Proof.
  eapply Det in h; cbn in h; now destruct h.
Qed.

Lemma whNoReds `(h : Γ ⊢ t ↝* u) : forall `(wht : wh Γ t j), t = u.
Proof.
  intros ? wh; dependent destruction wh; apply Det in H; cbn in H; destruct H; eauto.
Qed.

Ltac2 from_solved_evar (ty : constr) (f : unit -> unit) : constr :=
  let e := '(_ :> $ty) in
  let v := match Constr.Unsafe.kind e with
  | Constr.Unsafe.Evar v _ => v
  | _ => Control.throw (Tactic_failure (Some (Message.of_string "Anomaly: not an evar")))
  end in
  Control.new_goal v;
  let ng := (Control.numgoals ()) in
  Control.focus ng ng (fun () => f (); Control.shelve ()); e.

Lemma whNoRty `(h : Γ ⊢ A ↝* B # s) : forall `(wh Γ A j), A = B.
Proof.
  dependent destruction h; intros; eapply whNoReds; eassumption.
Qed.

Lemma whNoRtm `(h : Γ ⊢ t ↝* u ⦂ A # s) : forall `(wh Γ t j), t = u.
Proof.
  dependent destruction h; intros; eapply whNoReds; eassumption.
Qed.

Lemma rtmConv `(h : Γ ⊢ t ↝* u ⦂ A # s) `(⟦Γ ⊢ A ≡ B # s⟧) : Γ ⊢ t ↝* u ⦂ B # s.
Proof.
  dependent destruction h.
  constructor; tea.
  eapply convTmConv; tea.
Qed.

Lemma ToBig `(H : j ⇓) : match j with
  | rtm Γ t u (tU s) _ => Γ ⊢ t ↝* u # s
  | ntm Γ t nf (tU s) _ _ => nty Γ t nf s ⇓
  | nftm Γ t nf (tU s) _ _ => nfty Γ t nf s ⇓
  | _ => unit
  end.
Proof.
  induction H; try (exact tt).
  5-8: econstructor; eauto.
  4:{
    destruct (decideSProp s).
    + forward H2 1; tea; econstructor; eauto.
    + forward H0 1; tea; econstructor; eauto.
  }
  all: destruct A; try (exact tt).
  - constructor; tea.
    enough (s = sType).
    1: subst; now apply convTyEl.
    eapply univ_inversion; boundary.
  - eapply whNoRty with (j := Deep.WHNf) in H > [|do 2 constructor]; subst.
    assert (s = sType) as -> by (eapply univ_inversion; boundary).
    econstructor > [eassumption ..|eauto].
  - assert (sSProp = sType) as [=].
    eapply univ_inversion. boundary.
  - assert (s = sType) as -> by (eapply univ_inversion; boundary).
    econstructor; eassumption.
Qed.

Lemma toConv `(h: j ⇓) : match j with
| nfty Γ A Nf s => forall `(nfty Γ A' Nf s ⇓), decl (Γ ⊢ A ≡ A' # s)
| nty Γ A Nf s => forall `(nty Γ A' Nf s ⇓), decl (Γ ⊢ A ≡ A' # s)
| nftm Γ t nf A Nf s => forall `(nftm Γ t' nf A' Nf s ⇓), decl (Γ ⊢ t ≡ t' ⦂ A # s) × ⟦Γ ⊢ A ≡ A' # s⟧
| ntm Γ t nf A Nf s => forall `(ntm Γ t' nf A' Nf s ⇓), decl (Γ ⊢ t ≡ t' ⦂ A # s) × ⟦Γ ⊢ A ≡ A' # s⟧
| ne Γ t nen A s => forall `(ne Γ t' nen A' s ⇓), decl (Γ ⊢ t ≡ t' ⦂ A # s)
| _ => unit
end.
Proof.
  induction h; try (exact tt).
  - intros * h'. dependent destruction h'.
    trans > [boundary|trans > [|sym;boundary]].
    eauto.
  - intros * h'. dependent destruction h'.
    2:{ exfalso; eauto. }
    all: Control.enter (fun () => forward IHh3 3; tea; destruct IHh3).
    eapply Correct in h1.
    eapply Correct in h2.
    eapply Correct in h'1.
    eapply Correct in h'2.
    cbn in *.
    split > [| trans; tea; trans; tea; now sym].
    eapply convTmConv > [|sym; tea].
    trans; tea; trans; tea.
    sym; eapply convTmConv; tea; now sym.
  - intros * h'. dependent destruction h'.
    1: exfalso; eauto.
    forward IHh 2; tea.
    split; tea.
    econstructor; tea; try boundary.
    eapply wfTmConv; tea; now sym.
  - intros * h'. dependent destruction h'.
    2: dependent destruction h'.
    forward IHh1 2; tea.
    assert (convctx (Γ,, Dom # sD) (Γ ,, Dom0 # sD)) as cctx.
    1: econstructor; tea; eapply convctx_refl; boundary.
    assert (hCod0 := ChCtx h'2 cctx).
    specialize (IHh2 _ hCod0).
    econstructor; tea; try boundary.
    all: tmcstr; boundary.
  - intros * h'. dependent destruction h'.
    2: dependent destruction h'.
    tmcstr; eauto with typing.
  - intros * h'. dependent destruction h'.
    2: dependent destruction h'.
    tmcstr; eauto with typing.
  - intros * h'. dependent destruction h'.
    2: dependent destruction h'.
    tmcstr; eauto with typing.
  - intros * h'. dependent destruction h'.
    2:{ dependent destruction h'. }
    forward IHh1 2; tea.
    forward IHh2 2; tea.
    now tmcstr.
  - intros * h'; dependent destruction h'.
    2:{ dependent destruction h'. }
    forward IHh1 3; tea; destruct IHh1.
    forward IHh2 3; tea; destruct IHh2.
    tmcstr; tea.
  - intros * h'. dependent destruction h'.
    1-6: dependent destruction h.
    eapply convTyEl; eauto.
  - intros * h'. dependent destruction h'.
    2:{ dependent destruction h'2. }
    destruct (decideSProp s) as [e|e].
    1: forward H4 1; tea; forward H2 3; tea.
    2: forward H3 1; tea; forward H0 4; tea.
    2: destruct H0 as [hDomU ?] ; assert (hDom := convTyEl hDomU).
    all: assert (convctx (Γ,, Dom # sD) (Γ ,, Dom0 # sD)) as cctx
      by (econstructor; tea; eapply convctx_refl; boundary).
    all: assert (hCod0 := ChCtx h' cctx) ; destruct (IHh _ _ hCod0).
    all: split > [| tmcstr; eauto with typing boundary].
    all: subst; tmcstr; eauto with typing boundary.
  - intros * h'. dependent destruction h'.
    2:{ dependent destruction h'2. }
    split; tmcstr; eauto with typing boundary.
  - intros * h'. dependent destruction h'.
    2:{ dependent destruction h'2. }
    split; tmcstr; eauto with typing boundary.
  - intros * h'; dependent destruction h'.
    2: dependent destruction h'2.
    forward IHh1 3; tea; destruct IHh1.
    forward IHh2 3; tea; destruct IHh2.
    split; tmcstr; tea; tmcstr; boundary.
  - intros * h'; dependent destruction h'.
    2: dependent destruction h'2.
    forward IHh1 3; tea; destruct IHh1.
    forward IHh2 3; tea; destruct IHh2.
    forward IHh3 3; tea; destruct IHh3.
    split; tmcstr; tea; tmcstr; boundary.
  - intros * h'. dependent destruction h'.
    2:{ dependent destruction h'2. }
    forward IHh1 2; tea.
    assert (convctx (Γ,, Dom # sD) (Γ ,, Dom0 # sD)) as cctx.
    1: econstructor; tea; eapply convctx_refl; boundary.
    assert (hCod0 := ChCtx h'2 cctx) ;cbn in hCod0.
    specialize (IHh2 _ hCod0).
    assert (ht' := ChCtx h'3 cctx) ;cbn in ht'.
    destruct (IHh3 _ _ ht').
    split.
    + eapply convTmEtaAlt; tea.
    + tmcstr; tea.
  - intros * h'. dependent destruction h'.
    2:{ dependent destruction h'2. }
    split; tmcstr; eauto with typing.
  - intros * h'; dependent destruction h'.
    2:{ dependent destruction h'2. }
    forward IHh 3; tea; destruct IHh.
    split; tmcstr; eauto with boundary.
  - intros * h'; dependent destruction h'.
    1-8: dependent destruction h2.
    forward IHh1 2; tea.
    forward IHh2 3; tea.
    now split.
  - intros * h'; dependent destruction h'.
    tmcstr. eapply wfTmConv > [|sym; tea].
    tmcstr; eauto with boundary.
  - intros * h'; dependent destruction h'.
    forward IHh1 2; tea.
    assert (convctx (Γ,, Dom # sD) (Γ ,, Dom0 # sD)) as cctx.
    1: econstructor; tea; eapply convctx_refl; boundary.
    assert (hCod0 := ChCtx h'2 cctx) ;cbn in hCod0.
    specialize (IHh2 _ hCod0).
    forward IHh3 3; tea.
    forward IHh4 3; tea; destruct IHh4.
    eapply convTmConv > [|sym; tea].
    tmcstr; tea.
  - intros * h'; dependent destruction h'.
    forward IHh1 3; tea.
    assert (convctx (Γ,, tNat # s) (Γ ,, tNat # s)) as cctx.
    1: eapply convctx_refl; eapply wfCtxCons; boundary.
    assert (hP0 := ChCtx h'2 cctx) ;cbn in hP0.
    specialize (IHh2 _ hP0).
    forward IHh3 3; tea; destruct IHh3.
    assert (convctx (Γ,, tNat # s,, P # sP) (Γ ,, tNat # s ,, P0 # sP)) as cctx'.
    1: econstructor; tea.
    assert (hP0s := ChCtx h'4 cctx') ;cbn in hP0s.
    destruct (IHh4 _ _ hP0s).
    eapply convTmConv > [| sym; tea].
    tmcstr ; tea.
  - intros * h'; dependent destruction h'.
    assert (convctx (Γ,, tEmpty # s) (Γ ,, tEmpty # s)) as cctx.
    1: eapply convctx_refl; eauto with typing boundary.
    assert (hP0 := ChCtx h' cctx) ;cbn in hP0.
    specialize (IHh _ hP0).
    eapply convTmConv > [| sym; tea].
    tmcstr; tea.
    destruct (decideSProp s) as [e|e].
    + rewrite e in H, H2 |- *.
      tmcstr.
      1: forward H 1; eauto ; now destruct H.
      forward H2 1; eauto ; now destruct H2.
    + forward H3 1; eauto.
  - intros * h'; dependent destruction h'.
    forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 3; tea; destruct IHh3.
    forward IHh4 3; tea; destruct IHh4.
    eapply convTmConv > [|sym;tea].
    tmcstr; tea.
  - intros * h'; dependent destruction h'.
    forward IHh1 2; tea.
    forward IHh2 3; tea; destruct IHh2.
    assert (convctx (Γ,, A # s) (Γ ,, A0 # s)) as cctx by (eapply convctx_conv1; sym; tea).
    assert (hP0 := ChCtx h'3 cctx); cbn in hP0.
    forward IHh3 2; tea.
    forward IHh4 3; tea; destruct IHh4.
    forward IHh5 3; tea; destruct IHh5.
    forward IHh6 3; tea; destruct IHh6.
    forward IHh7 2; tea.
    forward IHh8 2; tea.
    eapply convTmConv > [|sym; tea].
    eapply convTmTranspCong; eauto.
  - intros * h'; dependent destruction h'.
    forward IHh1 2; tea.
    forward IHh2 2; tea.
    forward IHh3 3; tea; destruct IHh3.
    eapply convTmConv > [|sym;tea].
    tmcstr; tea.
Qed.

End Deep.

Export Deep(deep,deep_deepind).
Export(notations,hints) Deep.


Ltac2 Set wk0constrs as tac := fun () =>
  let l := List.map (fun c () => let c := c () in '(@Deep.Wk $c))
    [(fun () => '(redos _ _ _)); (fun () => '(redms _ _ _));
     (fun () => '(rty _ _ _ _)); (fun () => '(rtm _ _ _ _ _));
     (fun () => '(nty _ _ _ _)); (fun () => '(ntm _ _ _ _ _ _));
     (fun () => '(nfty _ _ _ _)); (fun () => '(nftm _ _ _ _ _ _));
     (fun () => '(ne _ _ _ _ _))] in
  List.append l (tac ()).

Instance: `{relOf tm (redos Γ t u ⇓)} :=
  fun Γ t u => mkRelOf t u (fun t u => Γ ⊢ t ↝ u).
Instance: `{relOf tm (redms Γ t u ⇓)} :=
  fun Γ t u => mkRelOf t u (fun t u => Γ ⊢ t ↝* u).
Instance: `{Reflexive (fun t u => Γ ⊢ t ↝* u) }.
Proof.
  intros ??; constructor.
Qed.
Instance: `{Transitive (fun t u => Γ ⊢ t ↝* u) }.
Proof.
  intros Γ x y z xy; revert z; dependent induction xy; eauto.
  intros; econstructor; eauto.
Qed.

(* Modules for backward compatibility
  Re-exporting the lemmas on well-typed reductions from Deep
  The field [red] is removed in favor of lemma Whnf
*)
Module WfRedTy.

Abbreviation WfRedTy Γ A B s := (Γ ⊢ A ↝* B # s).

Lemma red `(H : Γ ⊢ A ↝* B # s) : Γ ⊢ A ↝* B.
Proof. dependent destruction H; eassumption. Qed.


Lemma Whnf `(H : Γ ⊢ A ↝* B # s) : whnf Γ B ⇓.
Proof.
  now dependent destruction H.
Qed.

Lemma NoRed `(H : Γ ⊢ A ↝* B # s) `(whnf Γ A ⇓) : A = B.
Proof.
  eapply red, Deep.whNoReds in H; tea; econstructor; eassumption.
Qed.

Definition correct `(Γ ⊢ A ↝* B # s) : decl (Γ ⊢ A ≡ B # s).
Proof. dependent destruction H; eassumption. Qed.
Hint Resolve correct: boundary.

Lemma det `(R1 : Γ ⊢ A ↝* B # s) `(R2 : Γ ⊢ A ↝* B' # s') : B' = B.
Proof.
  eapply (@Deep.Det (rty _ _ _ _)); eassumption.
Qed.

Lemma wk `(decl (⊢ Δ)) `(Δ ⊢wk ρ ⦂ Γ) `(R : Γ ⊢ A ↝* B # s) : Δ ⊢ A⟨ρ⟩ ↝* B⟨ρ⟩ # s.
Proof. wk; tea. Qed.

Lemma chctx `(cctx : convctx Δ Γ) `(R : Γ ⊢ A ↝* B # s) : Δ ⊢ A ↝* B # s.
Proof.
  eapply (@Deep.ChCtx (rty _ _ _ _)); tea.
Qed.

Lemma refl `(⟦Γ ⊢ A # s⟧) `(whnf Γ A ⇓) : Γ ⊢ A ↝* A # s.
Proof. now apply Deep.reflRty. Qed.

End WfRedTy.
Export(hints, notations) WfRedTy.

Module WfRedTm.

Abbreviation WfRedTm Γ t u A s := (Γ ⊢ t ↝* u ⦂ A # s).

Lemma red `(H : Γ ⊢ t ↝* u ⦂ A # s) : Γ ⊢ t ↝* u.
Proof. dependent destruction H; eassumption. Qed.

Lemma Whnf `(H : Γ ⊢ t ↝* u ⦂ A # s) : whnf Γ u ⇓.
Proof.
  now dependent destruction H.
Qed.

Lemma NoRed `(H : Γ ⊢ t ↝* u ⦂ A # s) `(whnf Γ t ⇓) : t = u.
Proof.
  eapply red, Deep.whNoReds in H; tea; econstructor; eassumption.
Qed.

Definition correct `(Γ ⊢ t ↝* u ⦂ A # s) : decl (Γ ⊢ t ≡ u ⦂ A # s).
Proof. dependent destruction H; eassumption. Qed.
Hint Resolve correct: boundary.

Lemma det `(R1 : Γ ⊢ t ↝* u ⦂ A # s) `(R2 : Γ ⊢ t ↝* u' ⦂ B # s') : u' = u.
Proof.
  eapply (@Deep.Det (rtm _ _ _ _ _)); eassumption.
Qed.

Lemma conv `(R : Γ ⊢ t ↝* u ⦂ A # s) `(decl (Γ ⊢ A ≡ B # s)) :  Γ ⊢ t ↝* u ⦂ B # s.
Proof.
  dependent destruction R; econstructor; tea.
  eapply convTmConv; tea.
Qed.

Lemma wk `(decl (⊢ Δ)) `(Δ ⊢wk ρ ⦂ Γ) `(R : Γ ⊢ t ↝* u ⦂ A # s) : Δ ⊢ t⟨ρ⟩ ↝* u⟨ρ⟩ ⦂ A⟨ρ⟩ # s.
Proof. wk; tea. Qed.

Lemma chctx `(cctx : convctx Δ Γ) `(R : Γ ⊢ t ↝* u ⦂ A # s) : Δ ⊢ t ↝* u ⦂ A # s.
Proof.
  eapply (@Deep.ChCtx (rtm _ _ _ _ _)); tea.
Qed.

Lemma refl `(⟦Γ ⊢ t ⦂ A # s⟧) `(whnf Γ t ⇓) : Γ ⊢ t ↝* t ⦂ A # s.
Proof.
  econstructor; tea.
  1: constructor.
  tmcstr; tea.
Qed.
End WfRedTm.
Export(hints, notations) WfRedTm.

Module WfRedTyPrc.
Definition WfRedTyPrc Γ A B (l : level) s := if l then Γ ⊢ A ↝* B ⦂ tU s # sType else Γ ⊢ A ↝* B # s.

Notation "Γ ⊢⟨ l ⟩ A ↝* B # s" := (WfRedTyPrc Γ A B l s).

Lemma Whnf `(H : Γ ⊢⟨ l ⟩ A ↝* B # s) : whnf Γ B ⇓.
Proof.
  destruct l > [eapply WfRedTm.Whnf| eapply WfRedTy.Whnf]; eassumption.
Qed.

Lemma NoRed `(H : Γ ⊢⟨ l ⟩ A ↝* B # s) `(whnf Γ A ⇓) : A = B.
Proof.
  destruct l > [eapply WfRedTm.NoRed|eapply WfRedTy.NoRed]; tea.
Qed.

Lemma red `(H : Γ ⊢⟨ l ⟩ A ↝* B # s) : Γ ⊢ A ↝* B.
Proof. destruct l > [eapply WfRedTm.red| eapply WfRedTy.red]; eassumption. Qed.

Lemma correct `(H : Γ ⊢⟨ l ⟩ A ↝* B # s) : decl (Γ ⊢ A ≡ B # s).
Proof.
  now (destruct l > [apply convTyEl, WfRedTm.correct|apply WfRedTy.correct]).
Qed.
Hint Resolve correct: boundary.

Lemma wk `(decl (⊢ Δ)) `(Δ ⊢wk ρ ⦂ Γ) `(R : Γ ⊢⟨ l ⟩ A ↝* B # s) : Δ ⊢⟨ l ⟩ A⟨ρ⟩ ↝* B⟨ρ⟩ # s.
Proof.
  destruct l; cbn in *.
  1: change (tU s) with (tU s)⟨ρ⟩.
  all: wk ; tea.
Qed.

Lemma chctx `(cctx : convctx Δ Γ) `(R : Γ ⊢⟨ l ⟩ A ↝* B # s) : Δ ⊢⟨ l ⟩ A ↝* B # s.
Proof.
  destruct l.
  - eapply WfRedTm.chctx; eassumption.
  - eapply WfRedTy.chctx; eassumption.
Qed.

Lemma tobig `(R : Γ ⊢⟨ l ⟩ A ↝* B # s) : Γ ⊢⟨ Large ⟩ A ↝* B # s.
Proof.
  destruct l > [|assumption].
  eapply Deep.ToBig in R. assumption.
Qed.

Lemma det `(R1 : Γ ⊢⟨ l ⟩ A ↝* B # s) `(R2 : Γ ⊢⟨ l' ⟩ A ↝* B' # s') : B' = B.
Proof.
  apply tobig in R1; apply tobig in R2.
  apply Deep.Det in R1; cbn in R1; eauto.
Qed.

Lemma ntyToNfty `(r : Γ ⊢⟨ l ⟩ A ↝* A' # s) `(h : nty Γ A Nf s ⇓) : nfty Γ A' Nf s ⇓.
Proof.
  eapply Deep.ntyToNfty.
  apply (tobig r).
  assumption.
Qed.

End WfRedTyPrc.
Export(hints, notations) WfRedTyPrc.

Ltac2 Set wk0constrs as tac := fun () => List.append (tac ())
  (List.map (fun t () => t) ['@WfRedTyPrc.wk]).


Notation "Γ ⊢ t ~ne[ n ] u ⦂ A # s" := (Deep.deepBin (ne Γ t n A s) (ne Γ u n A s)).
Notation "Γ ⊢ A ⇓[ Nf ] B # s" := (Deep.deepBin (nty Γ A Nf s) (nty Γ B Nf s)).
Notation "Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[ Nf ] B # s" := (Deep.deepBin (ntm Γ t nf A Nf s) (ntm Γ u nf B Nf s)).

Module NeTm.

Lemma Whne `(Hne : Γ ⊢ t ~ne[ n ] u ⦂ A # s) : whne Γ t ⇓.
Proof. now apply Deep.left, Deep.Whnf in Hne. Qed.

Lemma NoRed `(Hne : Γ ⊢ t ~ne[ n ] u ⦂ A # s) `(Γ ⊢ t ↝ t') : False.
Proof. eapply Deep.whNoRed with (j := Deep.WHNe); tea; eapply Deep.whNe, Whne; tea. Qed.

Instance: `{relOf tm (Γ ⊢ t ~ne[ n ] u ⦂ A # s)} :=
  fun Γ t n A s u => mkRelOf t u (fun t u => (Γ ⊢ t ~ne[ n ] u ⦂ A # s)).

Lemma Correct `(Hne : Γ ⊢ t ~ne[ n ] u ⦂ A # s) : decl (Γ ⊢ t ≡ u ⦂ A # s).
Proof.
  destruct Hne as [h1 h2].
  exact (Deep.toConv h1 _ _ h2).
Qed.
Hint Resolve Correct : boundary.

Instance Sym : `{Symmetric (fun t u => Γ ⊢ t ~ne[ n ] u ⦂ A # s)}.
Proof.
  intros * ?? []; now split.
Defined.

Instance Trans : `{Transitive (fun t u => Γ ⊢ t ~ne[ n ] u ⦂ A # s)}.
Proof.
  intros * ??? [] []; now split.
Defined.

Lemma Conv `(Hne : Γ ⊢ t ~ne[ n ] u ⦂ A # s) `(⟦Γ ⊢ A ≡ B # s⟧) :
  Γ ⊢ t ~ne[ n ] u ⦂ B # s.
Proof.
  destruct Hne; split; eapply Deep.ConvNe; tea.
Qed.

Lemma HetTrans `(h : Γ ⊢ t ~ne[ neu ] u ⦂ A # s) `(h' : Γ ⊢ u ~ne[ neu' ] v ⦂ A # s) : Γ ⊢ t ~ne[ neu ] v ⦂ A # s.
Proof.
  destruct h as [hA hB], h' as [hB' hC].
  split; tea.
  assert (e := Deep.Det hB _ hB'); subst; tea.
Qed.

Lemma Wk `(h : Γ ⊢ t ~ne[neu] u ⦂ A # s) `(⟦⊢ Δ⟧) `(Δ ⊢wk ρ ⦂ Γ) : Δ ⊢ t⟨ρ⟩ ~ne[neu⟨ρ⟩] u⟨ρ⟩ ⦂ A⟨ρ⟩ # s.
Proof. destruct h; split; wk; tea. Qed.

End NeTm.

Export (notations,hints) NeTm.

Module NTy.

Instance: `{relOf tm (Γ ⊢ A ⇓[ Nf ] B # s)} :=
  fun Γ A Nf s B => mkRelOf A B (fun A B => Γ ⊢ A ⇓[ Nf ] B # s).

Instance Sym : `{Symmetric (fun A B => Γ ⊢ A ⇓[ Nf ] B # s)}.
Proof.
  intros * ?? []; now split.
Qed.

Instance Trans : `{Transitive (fun A B => Γ ⊢ A ⇓[ Nf ] B # s)}.
Proof.
  intros * ??? [] []; now split.
Qed.

Lemma Wk `(h : Γ ⊢ A ⇓[ Nf ] B # s) `(⟦⊢ Δ⟧) `(Δ ⊢wk ρ ⦂ Γ) : Δ ⊢ A⟨ρ⟩ ⇓[ Nf⟨ρ⟩ ] B⟨ρ⟩ # s.
Proof. destruct h; split; wk; tea. Qed.

Lemma Correct `(h : Γ ⊢ A ⇓[ Nf ] B # s) : ⟦ Γ ⊢ A ≡ B # s ⟧.
Proof. destruct h as [hA hB]. eapply Deep.toConv in hA. cbn in hA; eauto. Qed.
Hint Resolve Correct : boundary.

Lemma Whnf `(h : nfty Γ A Nf s ⇓) : whnf Γ A ⇓.
Proof. now apply Deep.Whnf in h. Qed.

Lemma NoRed `(Hne : nfty Γ A Nf s ⇓) `(Γ ⊢ A ↝ B) : False.
Proof. eapply Deep.whNoRed with (j := Deep.WHNf) > [| eapply Deep.whNf, Whnf]; tea. Qed.

Lemma ChCtx `(h : Γ ⊢ A ⇓[ Nf ] B # s) `(convctx Δ Γ) : Δ ⊢ A ⇓[ Nf ] B # s.
Proof.
  destruct h as [hA hB]; split > [eapply (Deep.ChCtx hA)| eapply (Deep.ChCtx hB)]; tea.
Qed.

Lemma HetTrans `(h : Γ ⊢ A ⇓[ Nf ] B # s) `(h' : Γ ⊢ B ⇓[ Nf' ] C # s) : Γ ⊢ A ⇓[ Nf ] C # s.
Proof.
  destruct h as [hA hB], h' as [hB' hC].
  split; tea.
  assert (e := Deep.Det hB _ hB'); subst; tea.
Qed.

End NTy.

Export (hints, notations) NTy.

Module NTm.

Instance: `{relOf (tm × tm) (Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[ Nf ] B # s)} :=
  fun Γ t nf A Nf s u B => mkRelOf (t;A) (u;B) (fun '(t;A) '(u;B) => (Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[ Nf ] B # s)).

Instance Sym : `{Symmetric (fun '(t;A) '(u;B) => Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[ Nf ] B # s)}.
Proof.
  intros * ?? []; now split.
Qed.

Instance Trans : `{Transitive (fun '(t;A) '(u;B) => Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[ Nf ] B # s)}.
Proof.
  intros * ??? [] []; now split.
Qed.

Lemma Wk `(h : Γ ⊢ t ⇓[nf] u ⦂ A ⇓[ Nf ] B # s) `(⟦⊢ Δ⟧) `(Δ ⊢wk ρ ⦂ Γ) : Δ ⊢ t⟨ρ⟩ ⇓[ nf⟨ρ⟩ ] u⟨ρ⟩ ⦂ A⟨ρ⟩ ⇓[ Nf⟨ρ⟩ ] B⟨ρ⟩ # s.
Proof. destruct h; split; wk; tea. Qed.

Lemma Correct `(h : Γ ⊢ t ⇓[nf] u ⦂ A ⇓[ Nf ] B # s) : ⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧.
Proof.
  destruct h as [hA hB]. eapply Deep.toConv in hA.
  cbn in hA; forward hA 3; tea; now destruct hA.
Qed.
Hint Resolve Correct : boundary.

Lemma Boundary `(h : Γ ⊢ t ⇓[nf] u ⦂ A ⇓[ Nf ] B # s) : Γ ⊢ A ⇓[ Nf ] B # s.
Proof.
  destruct h as [hA hB]; split > [eapply (Deep.Boundary hA)| eapply (Deep.Boundary hB)]; tea.
Qed.
Hint Resolve Boundary: boundary.

Lemma ChCtx `(h : Γ ⊢ t ⇓[nf] u ⦂ A ⇓[ Nf ] B # s) `(convctx Δ Γ) : Δ ⊢ t ⇓[nf] u ⦂ A ⇓[ Nf ] B # s.
Proof.
  destruct h as [hA hB]; split > [eapply (Deep.ChCtx hA)| eapply (Deep.ChCtx hB)]; tea.
Qed.

Lemma ToBig `(H : Γ ⊢ t ⇓[ nf ] u ⦂ tU s' ⇓[ Nf ] tU s' # s)
  : Γ ⊢ t ⇓[ nf ] u # s'.
Proof.
  destruct H as [?%Deep.ToBig ?%Deep.ToBig]; now split.
Qed.

Lemma HetTrans `(h : Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[Nf] B # s) `(h' : Γ ⊢ u ⇓[ nf' ] v ⦂ B ⇓[Nf'] C # s) : Γ ⊢ t ⇓[ nf ] v ⦂ A ⇓[Nf] C # s.
Proof.
  destruct h as [hA hB], h' as [hB' hC].
  split; tea.
  assert (e := Deep.Det hB _ _ hB'); destruct e; subst; tea.
Qed.

End NTm.
Export (hints, notations) NTm.

Lemma redUU `(⟦⊢ Γ⟧) s : Γ ⊢ tU s ↝* tU s # sType.
Proof.
  econstructor > [reflexivity|constructor|].
  apply convTyRefl. tmcstr. assumption.
Qed.

Abbreviation ntyPrc l Γ A Nf s := (if (l : level) then ntm Γ A Nf (tU s) (tU s) sType else nty Γ A Nf s).
Module NTyPrcUnary.
Notation "Γ ⊢⟨ l ⟩ A ⇓ Nf # s" := (ntyPrc l Γ A Nf s ⇓) (at level 80, A, Nf at level 40).

Definition Correct `(h : Γ ⊢⟨ l ⟩ A ⇓ Nf # s) : ⟦Γ ⊢ A # s ⟧.
Proof.
  destruct l > [apply wfTyEl|]; apply Deep.Correct in h; tea.
Qed.
Hint Resolve Correct : boundary.

Definition Wk `(h : Γ ⊢⟨ l ⟩ A ⇓ Nf # s) :
  forall `(wf : ⟦⊢ Δ⟧) `(Δ ⊢wk ρ ⦂ Γ), Δ ⊢⟨ l ⟩ A⟨ρ⟩ ⇓ Nf⟨ρ⟩ # s.
Proof.
  intros; destruct l > [change (tU s) with (tU s)⟨ρ⟩|]; wk; tea.
Qed.

Definition ChCtx `(h : Γ ⊢⟨ l ⟩ A ⇓ Nf # s) `(convctx Δ Γ) :
  Δ ⊢⟨ l ⟩ A ⇓ Nf # s.
Proof.
  destruct l; eapply Deep.ChCtx in h; tea.
Qed.

Definition toConv `(h : Γ ⊢⟨ l ⟩ A ⇓ Nf # s) `(h' : Γ ⊢⟨ l ⟩ B ⇓ Nf # s) :
  ⟦Γ ⊢ A ≡ B # s⟧.
Proof.
  destruct l; eapply Deep.toConv in h; eauto.
  apply h in h' as []; now apply convTyEl.
Qed.

Lemma ToBig `(h : Γ ⊢⟨ l ⟩ A ⇓ Nf # s) : nty Γ A Nf s ⇓.
Proof.
  destruct l > [eapply Deep.ToBig in h|]; tea.
Qed.

Definition PiImpredicative `(Γ ⊢⟨l⟩ A ↝* tPi sD Dom Cod # sSProp) `(nty Γ Dom DomNf sD ⇓) `(Γ,, Dom # sD ⊢⟨ l ⟩ Cod ⇓ CodNf # sSProp)
  : Γ ⊢⟨ l ⟩ A ⇓ tPi sD DomNf CodNf # sSProp.
Proof.
  destruct l; econstructor; tea.
  + eapply redUU; apply WfRedTm.correct in H ; boundary.
  + constructor; eauto; intros; exfalso; eauto.
  + intros [=].
  + now constructor.
Qed.

Definition Pi `(Γ ⊢⟨l⟩ A ↝* tPi sD Dom Cod # s) `(Γ ⊢⟨ l ⟩ Dom ⇓ DomNf # sD) `(Γ,, Dom # sD ⊢⟨ l ⟩ Cod ⇓ CodNf # s)
  : Γ ⊢⟨ l ⟩ A ⇓ tPi sD DomNf CodNf # s.
Proof.
  destruct l; econstructor; tea.
  + eapply redUU; apply WfRedTm.correct in H ; boundary.
  + constructor; eauto.
    intros; eapply Deep.ToBig in H0; cbn in H0; tea.
  + intros [=].
  + now constructor.
Qed.

Definition Empty `(h : Γ ⊢⟨l⟩ A ↝* tEmpty # s) : `{Γ ⊢⟨ l ⟩ A ⇓ tEmpty # s}.
Proof.
  assert (wf := WfRedTyPrc.correct h) ; destruct l; econstructor; tea.
  + apply redUU; boundary.
  + constructor ; boundary.
  + intros [=].
  + constructor; boundary.
Qed.

Definition Nat `(h : Γ ⊢⟨l⟩ A ↝* tNat # s) : `{Γ ⊢⟨ l ⟩ A ⇓ tNat # s}.
Proof.
  assert (wf := WfRedTyPrc.correct h) ; destruct l; econstructor; tea.
  + apply redUU; boundary.
  + constructor ; boundary.
  + intros [=].
  + constructor; boundary.
Qed.

Definition Ne `(h : Γ ⊢⟨l⟩ A ↝* A' # s) `(ne Γ A' neu (tU s) sType ⇓) : `{Γ ⊢⟨ l ⟩ A ⇓ neu # s}.
Proof.
  assert (wf := WfRedTyPrc.correct h) ; destruct l; econstructor; tea.
  + apply redUU; boundary.
  + constructor; tea; constructor ; boundary.
  + intros [=].
  + constructor; boundary.
Qed.

Definition IdType `(h : Γ ⊢⟨l⟩ A ↝* tIdType s X Y # sSProp)
  `(hX : Γ ⊢⟨l⟩ X ⇓ NfX # s)
  `(hY : Γ ⊢⟨l⟩ Y ⇓ NfY # s)
  : Γ ⊢⟨l⟩ A ⇓ tIdType s NfX NfY # sSProp.
Proof.
  assert (wf := WfRedTyPrc.correct h) ; destruct l; econstructor; tea.
  + apply redUU; boundary.
  + constructor; tea; constructor ; boundary.
  + intros [=].
  + constructor; boundary.
Qed.

Definition Id `(h : Γ ⊢⟨l⟩ A ↝* tId s ty x y # sSProp)
  `(hty : Γ ⊢⟨l⟩ ty ⇓ Nfty # s)
  `(hx : ntm Γ x nfx ty Nfty s ⇓)
  `(hy : ntm Γ y nfy ty Nfty s ⇓)
  : Γ ⊢⟨l⟩ A ⇓ tId s Nfty nfx nfy # sSProp.
Proof.
  assert (wf := WfRedTyPrc.correct h) ; destruct l; econstructor; tea.
  + apply redUU; boundary.
  + constructor; tea; constructor ; boundary.
  + intros [=].
  + constructor; boundary.
Qed.

End NTyPrcUnary.
Export (hints, notations) NTyPrcUnary.

Ltac2 Set wk0constrs as tac := fun () => List.append (tac ())
  (List.map (fun t () => t) ['@NeTm.Wk ; '@NTyPrcUnary.Wk ; '@WfRedTyPrc.wk; '@NTy.Wk ; '@NTm.Wk]).

Module NTyPrc.
Notation "Γ ⊢⟨ l ⟩ A ⇓[ Nf ] B # s" :=
  (Deep.deepBin (ntyPrc l Γ A Nf s) (ntyPrc l Γ B Nf s))
  (at level 80, A, Nf, B at level 40).

Instance: `{relOf tm (Γ ⊢⟨l⟩ A ⇓[ Nf ] B # s)} :=
  fun l Γ A Nf s B  => mkRelOf A B (fun A B => (Γ ⊢⟨l⟩ A ⇓[ Nf ] B # s)).

Instance Sym : `{Symmetric (fun A B => Γ ⊢⟨l⟩ A ⇓[ Nf ] B # s)}.
Proof.
  intros * ?? []; now split.
Qed.

Instance Trans : `{Transitive (fun A B => Γ ⊢⟨l⟩ A ⇓[ Nf ] B # s)}.
Proof.
  intros * ??? [] []; now split.
Qed.

Definition Correct `(h : Γ ⊢⟨ l ⟩ A ⇓[Nf] B # s) : ⟦Γ ⊢ A ≡ B # s ⟧.
Proof.
  destruct h as [hA hB]; eapply NTyPrcUnary.toConv; tea.
Qed.
Hint Resolve Correct : boundary.

Definition Wk `(h : Γ ⊢⟨ l ⟩ A ⇓[Nf] B # s) :
  forall `(wf : ⟦⊢ Δ⟧) `(Δ ⊢wk ρ ⦂ Γ), Δ ⊢⟨ l ⟩ A⟨ρ⟩ ⇓[Nf⟨ρ⟩] B⟨ρ⟩ # s.
Proof.
  intros; destruct l > [change (tU s) with (tU s)⟨ρ⟩|]; wk; tea.
Qed.

Definition ChCtx `(h : Γ ⊢⟨ l ⟩ A ⇓[Nf] B # s) `(convctx Δ Γ) :
  Δ ⊢⟨ l ⟩ A ⇓[Nf] B # s.
Proof.
  destruct h as [h1 h2]; split; eapply NTyPrcUnary.ChCtx; tea.
Qed.

Lemma ToBig `(h : Γ ⊢⟨ l ⟩ A ⇓[Nf] B # s) : Γ ⊢ A ⇓[Nf] B # s.
Proof.
  destruct h; split; eapply NTyPrcUnary.ToBig; tea.
Qed.

Lemma HetTrans `(h : Γ ⊢⟨l⟩ A ⇓[ Nf ] B # s) `(h' : Γ ⊢⟨l⟩ B ⇓[ Nf' ] C # s) : Γ ⊢⟨l⟩ A ⇓[ Nf ] C # s.
Proof.
  destruct l > [eapply NTm.HetTrans|eapply NTy.HetTrans]; tea.
Qed.

Definition PiImpredicative
  `(Γ ⊢⟨l⟩ A ↝* tPi sD Dom Cod # sSProp) `(Γ ⊢⟨l⟩ B ↝* tPi sD Dom' Cod' # sSProp)
  `(hDom: Γ ⊢ Dom ⇓[DomNf] Dom' # sD) `(hCod : Γ,, Dom # sD ⊢⟨ l ⟩ Cod ⇓[CodNf] Cod' # sSProp)
  : Γ ⊢⟨ l ⟩ A ⇓[tPi sD DomNf CodNf] B # sSProp.
Proof.
  assert (convDom := NTy.Correct hDom); destruct hDom, hCod.
  split; eapply NTyPrcUnary.PiImpredicative; tea.
  eapply NTyPrcUnary.ChCtx; tea; sym; econstructor; tea.
  eapply convctx_refl. boundary.
Qed.

Definition Pi
  `(Γ ⊢⟨l⟩ A ↝* tPi sD Dom Cod # s) `(Γ ⊢⟨l⟩ B ↝* tPi sD Dom' Cod' # s)
  `(hDom: Γ ⊢⟨ l ⟩ Dom ⇓[DomNf] Dom' # sD) `(hCod : Γ,, Dom # sD ⊢⟨ l ⟩ Cod ⇓[CodNf] Cod' # s)
  : Γ ⊢⟨ l ⟩ A ⇓[tPi sD DomNf CodNf] B # s.
Proof.
  assert (convDom := Correct hDom); destruct hDom, hCod.
  split; eapply NTyPrcUnary.Pi; tea.
  eapply NTyPrcUnary.ChCtx; tea; sym; econstructor; tea.
  eapply convctx_refl. boundary.
Qed.

Definition Empty `(Γ ⊢⟨l⟩ A ↝* tEmpty # s) `(Γ ⊢⟨l⟩ B ↝* tEmpty # s) : `{Γ ⊢⟨ l ⟩ A ⇓[tEmpty] B # s}.
Proof.
  split; now apply NTyPrcUnary.Empty.
Qed.

Definition Nat `(Γ ⊢⟨l⟩ A ↝* tNat # s) `(Γ ⊢⟨l⟩ B ↝* tNat # s) :
 `{Γ ⊢⟨ l ⟩ A ⇓[tNat] B # s}.
Proof.
  split; now apply NTyPrcUnary.Nat.
Qed.

Definition Ne `(Γ ⊢⟨l⟩ A ↝* A' # s) `(Γ ⊢⟨l⟩ B ↝* B' # s)
  `(h : Γ ⊢ A' ~ne[ neu ] B' ⦂ (tU s) # sType) :
  `{Γ ⊢⟨ l ⟩ A ⇓[neu] B # s}.
Proof.
  destruct h; split;  eapply NTyPrcUnary.Ne; tea.
Qed.

Definition IdType
  `(hA : Γ ⊢⟨l⟩ A ↝* tIdType s lhsA rhsA # sSProp)
  `(hB : Γ ⊢⟨l⟩ B ↝* tIdType s lhsB rhsB # sSProp)
  `(hlhs : Γ ⊢⟨l⟩ lhsA ⇓[Nflhs] lhsB # s)
  `(hrhs : Γ ⊢⟨l⟩ rhsA ⇓[Nfrhs] rhsB # s)
  : Γ ⊢⟨l⟩ A ⇓[tIdType s Nflhs Nfrhs] B # sSProp.
Proof.
  destruct hlhs, hrhs; split; eapply NTyPrcUnary.IdType; tea.
Qed.

Definition Id
  `(hA : Γ ⊢⟨l⟩ A ↝* tId s tyA lhsA rhsA # sSProp)
  `(hB : Γ ⊢⟨l⟩ B ↝* tId s tyB lhsB rhsB # sSProp)
  `(hty : Γ ⊢⟨l⟩ tyA ⇓[Nfty] tyB # s)
  `(hlhs : Γ ⊢ lhsA ⇓[nflhs] lhsB ⦂ tyA ⇓[Nfty] tyB # s)
  `(hrhs : Γ ⊢ rhsA ⇓[nfrhs] rhsB ⦂ tyA ⇓[Nfty] tyB # s)
  : Γ ⊢⟨l⟩ A ⇓[tId s Nfty nflhs nfrhs] B # sSProp.
Proof.
  destruct hty, hlhs, hrhs; split; eapply NTyPrcUnary.Id; tea.
Qed.

End NTyPrc.
Export (hints, notations) NTyPrc.

Ltac2 Set wk0constrs as tac := fun () => List.append (tac ())
  (List.map (fun t () => t) ['@NTyPrc.Wk ]).

Lemma AppNe
  `(dnCod : Γ ,, Dom # sD ⊢ Cod ⇓[NfCod] Cod' # s)
  `(dnf : Γ ⊢ f ~ne[nef] f' ⦂ tPi sD Dom Cod # s)
  `(dna : Γ ⊢ a ⇓[nfa] a' ⦂ Dom ⇓[NfDom] Dom' # sD)
  `(decl (Γ ⊢ R ≡ Cod[a ..] # s))
  : Γ ⊢ tApp sD Dom Cod f a ~ne[tApp sD NfDom NfCod nef nfa] tApp sD Dom' Cod' f' a' ⦂ R # s.
Proof.
  assert (dnDom : Γ ⊢ Dom ⇓[NfDom] Dom' # sD) by boundary.
  assert ⟦Γ ⊢ Dom ≡ Dom' # sD⟧ by boundary.
  assert ⟦Γ,, Dom # sD ⊢ Cod ≡ Cod' # s⟧ by boundary.
  assert ⟦Γ ⊢ a ≡ a' ⦂ Dom # sD⟧ by boundary.
  destruct dnDom, dnCod as [? dnCod'], dnf, dna.
  split; econstructor; tea.
  + eapply Deep.ChCtx in dnCod'; tea.
    econstructor > [eapply convctx_refl; boundary|sym;tea].
  + eapply Deep.ConvNe; tea.
    tmcstr; tea.
  + trans; tea.
    eapply tyconv_conv_subst_single; tea.
Qed.

Lemma NatElimNe
  `(allowed_elimination elimkind.General s sP)
  `(Γ ⊢ n ~ne[nen] n' ⦂ tNat # s)
  `(Γ ,, tNat # s ⊢ P ⇓[NfP] P' # sP)
  `(Γ ⊢ hz ⇓[nfhz] hz' ⦂ P[tZero ..] ⇓[NfPz] P'[tZero ..] # sP)
  `(Γ ,, tNat # s ,, P # sP ⊢ hs ⇓[nfhs] hs' ⦂ P[ tSucc (tRel 1) .:s ↑ >>r ↑] ⇓[NfPs] P'[ tSucc (tRel 1) .:s ↑ >>r ↑] # sP)
  `(decl (Γ ⊢ R ≡ P[n ..] # sP))
  : Γ ⊢ tNatElim s P hz hs n ~ne[natElimNf s NfP NfPz NfPs nfhz nfhs nen] tNatElim s P' hz' hs' n' ⦂ R # sP.
Proof.
  assert (hnn' := NeTm.Correct H).
  assert (hPP' := NTy.Correct H0).
  destruct H, H0, H1, H2 as [? dnhs'].
  split; econstructor; tea.
  * eapply Deep.ChCtx in dnhs'; tea.
    econstructor > [eapply convctx_refl; eauto with typing boundary|now sym].
  * trans; tea; eapply tyconv_conv_subst_single; tea.
Qed.


Lemma EmptyElimNe
  `(allowed_elimination elimkind.Explosion s sP)
  `(notSProp : s <> sSProp)
  `(Γ ⊢ n ~ne[nen] n' ⦂ tEmpty # s)
  `(Γ ,, tEmpty # s ⊢ P ⇓[NfP] P' # sP)
  `(decl (Γ ⊢ R ≡ P[n ..] # sP))
  : Γ ⊢ tEmptyElim s P n ~ne[tEmptyElim s NfP nen] tEmptyElim s P' n' ⦂ R # sP.
Proof.
  assert (hnn' := NeTm.Correct H).
  assert (hPP' := NTy.Correct H0).
  destruct H, H0.
  split; econstructor; intros; eauto; subst.
  1,2: exfalso; eauto.
  trans; tea; eapply tyconv_conv_subst_single; tea.
Qed.

Lemma EmptyElimNeFromSProp
  `(allowed_elimination elimkind.Explosion s sP)
  `(isSProp : s = sSProp)
  `(⟦Γ ⊢ n ⦂ tEmpty # s⟧)
  `(⟦Γ ⊢ n' ⦂ tEmpty # s⟧)
  `(Γ ,, tEmpty # s ⊢ P ⇓[NfP] P' # sP)
  `(decl (Γ ⊢ R ≡ P[n ..] # sP))
  : Γ ⊢ tEmptyElim s P n ~ne[tEmptyElim s NfP (dummyNf tEmpty)] tEmptyElim s P' n' ⦂ R # sP.
Proof.
  assert (hPP' := NTy.Correct H1).
  destruct H1.
  subst; split; econstructor; tea; intros.
  + split; eauto.
  + exfalso; eauto.
  + split; eauto.
  + exfalso; eauto.
  + trans; tea; eapply tyconv_conv_subst_single; tea.
    tmcstr; tea.
Qed.



Lemma WfRedTyPrcPreComp
  `(wfred : Γ ⊢⟨ l ⟩ A ↝* B # s)
  `(red : Γ ⊢ A' ↝* A)
  `(conv : if l then decl (Γ ⊢ A' ≡ A ⦂ tU s # sType) else decl (Γ ⊢ A' ≡ A # s))
  : Γ ⊢⟨ l ⟩ A' ↝* B # s.
Proof.
  destruct l; dependent destruction wfred.
  all: unshelve econstructor; tea; trans; tea.
Qed.

Lemma WfRedTmPreComp
  `(wfred : Γ ⊢ t ↝* u ⦂ A # s)
  `(red : Γ ⊢ t' ↝* t)
  `(conv : decl (Γ ⊢ t' ≡ t ⦂ A # s))
  : Γ ⊢ t' ↝* u ⦂ A # s.
Proof.
  dependent destruction wfred.
  unshelve econstructor; tea; trans; tea.
Qed.

Lemma WfRedTyPreComp
  `(wfred : Γ ⊢ A ↝* B # s)
  `(red : Γ ⊢ A' ↝* A)
  `(conv : ⟦Γ ⊢ A' ≡ A # s⟧)
  : Γ ⊢ A' ↝* B # s.
Proof.
  dependent destruction wfred.
  unshelve econstructor; tea; trans; tea.
Qed.

Lemma redms_antistep
  `(wh1 : whnf Γ t1 ⇓)
  `(red1 : Γ ⊢ t ↝* t1)
  `(red2 : Γ ⊢ t ↝* t2)
  : Γ ⊢ t2 ↝* t1.
Proof.
  revert wh1 t2 red2; dependent induction red1; intros; eauto.
  - eapply Deep.whNoReds with (j := Deep.WHNf) in red2; tea; subst; constructor; tea.
  - dependent destruction red2.
    + econstructor; tea.
    + assert (red := snd (Deep.Det red1_1) _ red2_1); subst; eauto.
Qed.

Lemma WfRedTyPrcAntiComp
  `(wfred : Γ ⊢⟨ l ⟩ A ↝* B # s)
  `(red : Γ ⊢ A ↝* A')
  `(conv : if l then decl (Γ ⊢ A ≡ A' ⦂ tU s # sType) else decl (Γ ⊢ A ≡ A' # s))
  : Γ ⊢⟨ l ⟩ A' ↝* B # s.
Proof.
  destruct l; dependent destruction wfred; unshelve econstructor; tea.
  1,3: eapply redms_antistep; tea.
  all: trans > [sym|]; eassumption.
Qed.

Lemma WfRedTyAntiComp
  `(wfred : Γ ⊢ A ↝* B # s)
  `(red : Γ ⊢ A ↝* A')
  `(conv : ⟦Γ ⊢ A ≡ A' # s⟧)
  : Γ ⊢ A' ↝* B # s.
Proof.
  dependent destruction wfred; unshelve econstructor; tea.
  + eapply redms_antistep; tea.
  + trans > [sym|]; eassumption.
Qed.

Lemma WfRedTmAntiComp
  `(wfred : Γ ⊢ t ↝* u ⦂ A # s)
  `(red : Γ ⊢ t ↝* t')
  `(conv : decl (Γ ⊢ t ≡ t' ⦂ A # s))
  : Γ ⊢ t' ↝* u ⦂ A # s.
Proof.
  dependent destruction wfred; unshelve econstructor; tea.
  + eapply redms_antistep; tea.
  + trans > [sym|]; eassumption.
Qed.


Lemma redsStepEnd `(Γ ⊢ t ↝* t') : forall `(Γ ⊢ t' ↝ t''), Γ ⊢ t ↝* t''.
Proof.
  dependent induction H; eauto using Deep.RedNoStep, Deep.RedStep.
Qed.

Lemma redsAppCong `(Γ ⊢ f ↝* f') :
  `{Γ ⊢ tApp sD Dom Cod f a ↝* tApp sD Dom Cod f' a}.
Proof.
  dependent induction H > [reflexivity|].
  intros; econstructor; eauto.
  now apply Deep.AppCong.
Qed.

Lemma redsNatElimCong `(Γ ⊢ t ↝* t') :
  `{Γ ⊢ tNatElim sP P hz hs t ↝* tNatElim sP P hz hs t'}.
Proof.
  dependent induction H > [reflexivity|].
  intros; econstructor; eauto.
  now apply Deep.NatElimCong.
Qed.

Lemma redsEmptyElimCong `(Γ ⊢ t ↝* t') `(sEmpty <> sSProp):
  `{Γ ⊢ tEmptyElim sEmpty P t ↝* tEmptyElim sEmpty P t'}.
Proof.
  dependent induction H > [reflexivity|].
  intros; econstructor; eauto.
  now apply Deep.EmptyElimCong.
Qed.

Lemma DnTyStable0
  `(red : Γ ⊢ A ↝* A' # s)
  `(N :  nty Γ A' Nf s ⇓)
  : nty Γ A Nf s ⇓.
Proof.
  dependent destruction N.
  dependent destruction red.
  econstructor; tea; eapply WfRedTyPreComp; tea.
Qed.

Lemma DnTyAntiStable0
  `(red : Γ ⊢ A ↝* A' # s)
  `(N :  nty Γ A Nf s ⇓)
  : nty Γ A' Nf s ⇓.
Proof.
  dependent destruction N.
  dependent destruction red.
  econstructor > [..| tea].
  eapply WfRedTyAntiComp; tea.
Qed.

Lemma redsConvertCong2
  `(nty Γ A nfA s ⇓)
  `(nty Γ B nfB s ⇓)
  `(nfA = nfB)
  `(whnf Γ A ⇓)
  `(HB : Γ ⊢ B ↝* B' # s):
  `{Γ ⊢ tConvert s A B x ↝* tConvert s A B' x}.
Proof.
  dependent destruction HB; dependent destruction HB1 > [reflexivity|].
  intros; econstructor > [|reflexivity].
  econstructor; tea.
  econstructor; tea.
  econstructor; tea.
Qed.

Lemma redsConvertCong'
  `(dnA : nty Γ A nfA s ⇓)
  `(nty Γ B nfB s ⇓)
  `(nfA = nfB)
  `(HA : Γ ⊢ A ↝* A' # s)
  `(HB : Γ ⊢ B ↝* B' # s):
  `{Γ ⊢ tConvert s A B x ↝* tConvert s A' B' x}.
Proof.
  assert (dnA' := DnTyAntiStable0 HA dnA).
  dependent destruction HA.
  dependent destruction HA1.
  1: eapply redsConvertCong2; eauto.
  intros; econstructor.
  2: eapply redsConvertCong2 > [..|tea]; tea.
  econstructor; tea.
  econstructor; tea.
  econstructor; tea.
Qed.

