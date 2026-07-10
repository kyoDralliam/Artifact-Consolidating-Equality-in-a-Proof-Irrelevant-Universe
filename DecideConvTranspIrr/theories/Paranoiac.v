From MetaMLTT Require Import Prelude Syntax Context Renaming.
From Corelib Require Import CMorphisms.


Import UntypedNotations.

Variant judgement : Type :=
| WfCtx {Γ : context}
| WfTy {Γ : context} {A : tm} {s : sort}
| ConvTy {Γ : context} {A B : tm} {s : sort}
| WfTm {Γ : context} {t : tm} {A : tm} {s : sort}
| ConvTm {Γ : context} {t u : tm} {A : tm} {s : sort}
.

Declare Scope decl_j_scope.
Delimit Scope decl_j_scope with decl_j.

#[global]
Bind Scope decl_j_scope with judgement.
Notation "⊢ Γ" := (@WfCtx Γ) : decl_j_scope.
Notation "Γ ⊢ A # s" := (@WfTy Γ A s) : decl_j_scope.
Notation "Γ ⊢ A ≡ B # s" := (@ConvTy Γ A B s) : decl_j_scope.
Notation "Γ ⊢ t ⦂ A # s" := (@WfTm Γ t A s) : decl_j_scope.
Notation "Γ ⊢ t ≡ u ⦂ A # s" := (@ConvTm Γ t u A s) : decl_j_scope.

#[local]
Open Scope decl_j_scope.

Definition ctx_of_judgement j :=
  match j with
  | ⊢ Γ => Γ
  | Γ ⊢ _ # _ => Γ
  | Γ ⊢ _ ≡ _ # _ => Γ
  | Γ ⊢ _ ⦂ _ # _ => Γ
  | Γ ⊢ _ ≡ _ ⦂ _ # _ => Γ
  end.

Module elimkind.
Variant elimkind :=
| Explosion
| General.
End elimkind.
Export elimkind(elimkind).

Derive NoConfusion EqDec for elimkind.

Definition allowed_elimination (e : elimkind) (from into : sort) :=
  (eq_dec from into || eq_dec from sType || (eq_dec e elimkind.Explosion && eq_dec from sSProp))%bool.

#[universes(polymorphic=no)]
Inductive derivation : judgement -> Type :=
| WfCtxNil
  : ⟦ ⊢ ε ⟧

| WfCtxCons
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  : ⟦ ⊢ Γ ,, A # s ⟧


| WfTmVar
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(in_ctx Γ n A s)
  : ⟦ Γ ⊢ tRel n ⦂ A # s⟧


| WfTyPi
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  : ⟦ Γ ⊢ tPi sA A B # sB ⟧

| ConvTyPi
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  `(⟦ Γ ⊢ A' # sA ⟧)
  `(⟦ Γ ,, A' # sA ⊢ B' # sB ⟧)
  `(⟦ Γ ⊢ tPi sA A B # sB ⟧)
  `(⟦ Γ ⊢ tPi sA A' B' # sB ⟧)
  `(⟦ Γ ⊢ A ≡ A' # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ≡ B' # sB ⟧)
  : ⟦ Γ ⊢ tPi sA A B ≡ tPi sA A' B' # sB ⟧

| WfTmPiImpredicative
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ⊢ tU sSProp # sType ⟧)
  `(⟦ Γ ,, A # sA ⊢ tU sSProp # sType ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ⦂ tU sSProp # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ⦂ tU sSProp # sType ⟧

| ConvTmPiImpredicative
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # sA⟧)
  `(⟦ Γ ⊢ tU sSProp # sType ⟧)
  `(⟦ Γ ,, A # sA ⊢ tU sSProp # sType ⟧)
  `(⟦ Γ ⊢ A' # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ⦂ tU sSProp # sType ⟧)
  `(⟦ Γ ,, A' # sA ⊢ B' ⦂ tU sSProp # sType ⟧)
  `(⟦ Γ ⊢ tPi sA A B ⦂ tU sSProp # sType⟧)
  `(⟦ Γ ⊢ tPi sA A' B' ⦂ tU sSProp # sType ⟧)
  `(⟦ Γ ⊢ A ≡ A' # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ≡ B' ⦂ tU sSProp # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ≡ tPi sA A' B' ⦂ tU sSProp # sType ⟧


| WfTyU {s}
  `(⟦ ⊢ Γ ⟧)
  : ⟦ Γ ⊢ tU s # sType ⟧

| WfTmPi
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ tU sA # sType ⟧)
  `(⟦ Γ ⊢ tU sB # sType ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ⊢ A ⦂ tU sA # sType ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ⦂ tU sB # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ⦂ tU sB # sType ⟧

| ConvTmPi
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ tU sA # sType⟧)
  `(⟦ Γ ⊢ tU sB # sType ⟧)
  `(⟦ Γ ⊢ A # sA⟧)
  `(⟦ Γ ⊢ A ⦂ tU sA # sType ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ⦂ tU sB # sType ⟧)
  `(⟦ Γ ⊢ A' # sA ⟧)
  `(⟦ Γ ⊢ A' ⦂ tU sA # sType ⟧)
  `(⟦ Γ ,, A' # sA ⊢ B' ⦂ tU sB # sType ⟧)
  `(⟦ Γ ⊢ tPi sA A B ⦂ tU sB # sType⟧)
  `(⟦ Γ ⊢ tPi sA A' B' ⦂ tU sB # sType ⟧)
  `(⟦ Γ ⊢ A ≡ A' ⦂ tU sA # sType ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ≡ B' ⦂ tU sB # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ≡ tPi sA A' B' ⦂ tU sB # sType ⟧

| WfTmNat
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tU s # sType ⟧)
  : ⟦ Γ ⊢ tNat ⦂ tU s # sType ⟧

| WfTmEmpty
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tU s # sType ⟧)
  : ⟦ Γ ⊢ tEmpty ⦂ tU s # sType ⟧

| WfTyEl
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tU s # sType ⟧)
  `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
  : ⟦ Γ ⊢ A # s ⟧

| ConvTyEl
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tU s # sType ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ B # s ⟧)
  `(⟦ Γ ⊢ A ≡ B ⦂ tU s # sType ⟧)
  : ⟦ Γ ⊢ A ≡ B # s ⟧


| WfTmLam
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ t ⦂ B # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  `(⟦ Γ ⊢ tPi sA A B # sB ⟧)
  : ⟦ Γ ⊢ tLam t ⦂ tPi sA A B # sB ⟧

| ConvTmLam
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ⊢ tLam t ⦂ tPi sA A B # sB ⟧)
  `(⟦ Γ ⊢ tLam u ⦂ tPi sA A B # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ t ≡ u ⦂ B # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  `(⟦ Γ ⊢ tPi sA A B # sB ⟧)
  : ⟦ Γ ⊢ tLam t ≡ tLam u ⦂ tPi sA A B # sB ⟧

| WfTmApp
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ Ba # sB ⟧)
  `(⟦ Γ ⊢ f ⦂ tPi sA A B # sB ⟧)
  `(⟦ Γ ⊢ a ⦂ A # sA ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  `(Ba = B[a..])
  : ⟦ Γ ⊢ tApp sA A B f a ⦂ Ba # sB ⟧

| ConvTmBeta
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ⊢ Ba # sB ⟧)
  `(⟦ Γ ⊢ tApp sA A B (tLam t) a ⦂ Ba # sB ⟧)
  `(⟦ Γ ⊢ ta ⦂ Ba # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ t ⦂ B # sB ⟧)
  `(⟦ Γ ⊢ a ⦂ A # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  `(Ba = B[a..])
  `(ta = t[a..])
  : ⟦ Γ ⊢ tApp sA A B (tLam t) a ≡ ta ⦂ Ba # sB ⟧

| ConvTmEta
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ⊢ tPi sA A B # sB ⟧)
  `(⟦ Γ ⊢ f ⦂ tPi sA A B # sB ⟧)
  `(fs = f⟨↑⟩)
  `(As = A⟨↑⟩)
  `(Bs = B⟨up_ren ↑⟩)
  `(⟦ Γ ⊢ tLam (tApp sA As Bs fs (tRel 0)) ⦂ tPi sA A B # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB⟧)
  : ⟦ Γ ⊢ tLam (tApp sA As Bs fs (tRel 0)) ≡ f ⦂ tPi sA A B # sB ⟧

| ConvTmAppCong
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ Ba # sB ⟧)
  `(⟦ Γ ⊢ tApp sA A B f a ⦂ Ba # sB ⟧)
  `(⟦ Γ ⊢ tApp sA A' B' f' a' ⦂ Ba # sB ⟧)
  `(⟦ Γ ⊢ f ≡ f' ⦂ tPi sA A B # sB ⟧)
  `(⟦ Γ ⊢ a ≡ a' ⦂ A # sA ⟧)
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ⊢ A' # sA ⟧)
  `(⟦ Γ ⊢ A ≡ A' # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ B' # sB ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ≡ B' # sB ⟧)
  `(Ba = B[a..])
  : ⟦ Γ ⊢ tApp sA A B f a ≡ tApp sA A' B' f' a' ⦂ Ba # sB ⟧


| WfTmZero
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  : ⟦ Γ ⊢ tZero ⦂ tNat # s ⟧

| WfTmSucc
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  `(⟦ Γ ⊢ t ⦂ tNat # s⟧)
  : ⟦ Γ ⊢ tSucc t ⦂ tNat # s ⟧

| ConvTmSucc
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  `(⟦ Γ ⊢ tSucc t ⦂ tNat # s ⟧)
  `(⟦ Γ ⊢ tSucc u ⦂ tNat # s ⟧)
  `(⟦ Γ ⊢ t ≡ u ⦂ tNat # s ⟧)
  : ⟦ Γ ⊢ tSucc t ≡ tSucc u ⦂ tNat # s ⟧

| WfTmNatElim
  `(allowed_elimination elimkind.General s sP)
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  `(⟦ Γ ⊢ Pt # sP ⟧)
  `(⟦ Γ ⊢ t ⦂ tNat # s ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ Psucc # sP ⟧)
  `(Pt = P[t..])
  `(⟦ Γ ⊢ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ Psucc # sP ⟧)
  `(Pzero = P[tZero..])
  `(Psucc = P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ])
  : ⟦ Γ ⊢ tNatElim s P hz hs t ⦂ Pt # sP ⟧

| ConvTmNatElimZero
  `(allowed_elimination elimkind.General s sP)
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  `(⟦ Γ ⊢ Pzero # sP ⟧)
  `(⟦ Γ ⊢ tNatElim s P hz hs tZero ⦂ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ Psucc # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ Psucc # sP ⟧)
  `(Pzero = P[tZero..])
  `(Psucc = P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ])
  : ⟦ Γ ⊢ tNatElim s P hz hs tZero ≡ hz ⦂ Pzero # sP ⟧

| ConvTmNatElimSucc
  `(allowed_elimination elimkind.General s sP)
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  `(⟦ Γ ⊢ Psucct # sP ⟧)
  `(⟦ Γ ⊢ tNatElim s P hz hs (tSucc t) ⦂ Psucct # sP ⟧)
  `(⟦ Γ ⊢ hsrec ⦂ Psucct # sP ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ Psucc # sP ⟧)
  `(⟦ Γ ⊢ t ⦂ tNat # s ⟧)
  `(⟦ Γ ⊢ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ Psucc # sP ⟧)
  `(Pzero = P[tZero..])
  `(Psucc = P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ])
  `(Psucct = P[(tSucc t)..])
  `(hsrec = hs[tNatElim s P hz hs t .: t ..])
  : ⟦ Γ ⊢ tNatElim s P hz hs (tSucc t) ≡ hsrec ⦂ Psucct # sP ⟧


| ConvTmNatElimCong
  `(allowed_elimination elimkind.General s sP)
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tNat # s ⟧)
  `(⟦ Γ ⊢ Pt # sP ⟧)
  `(⟦ Γ ⊢ tNatElim s P hz hs t ⦂ Pt # sP ⟧)
  `(⟦ Γ ⊢ tNatElim s P' hz' hs' t' ⦂ Pt # sP ⟧)
  `(⟦ Γ ⊢ t ⦂ tNat # s ⟧)
  `(⟦ Γ ⊢ t' ⦂ tNat # s ⟧)
  `(⟦ Γ ⊢ t ≡ t' ⦂ tNat # s ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P' # sP ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P ≡ P' # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ Pzero # sP ⟧)
  `(⟦ Γ ⊢ hz' ⦂ Pzero # sP ⟧)
  `(⟦ Γ ⊢ hz ≡ hz' ⦂ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ Psucc # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs' ⦂ Psucc # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ≡ hs' ⦂ Psucc # sP ⟧)
  `(⟦ Γ ⊢ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ Psucc # sP ⟧)
  `(Pt = P[t..])
  `(Pzero = P[tZero..])
  `(Psucc = P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ])
  : ⟦ Γ ⊢ tNatElim s P hz hs t ≡ tNatElim s P' hz' hs' t' ⦂ Pt # sP ⟧


| WfTmExfalso
  `(allowed_elimination elimkind.Explosion s sP)
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tEmpty # s ⟧)
  `(⟦ Γ ⊢ Pt # sP ⟧)
  `(⟦ Γ ⊢ t ⦂ tEmpty # s ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P # sP ⟧)
  `(Pt = P[t..])
  : ⟦ Γ ⊢ tEmptyElim s P t ⦂ Pt # sP ⟧

| ConvTmExfalso
  `(allowed_elimination elimkind.Explosion s sP)
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ tEmpty # s ⟧)
  `(⟦ Γ ⊢ Pt # sP ⟧)
  `(⟦ Γ ⊢ tEmptyElim s P t ⦂ Pt # sP ⟧)
  `(⟦ Γ ⊢ tEmptyElim s P' t' ⦂ Pt # sP ⟧)
  `(⟦ Γ ⊢ t ⦂ tEmpty # s ⟧)
  `(⟦ Γ ⊢ t' ⦂ tEmpty # s ⟧)
  `(⟦ Γ ⊢ t ≡ t' ⦂ tEmpty # s ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P # sP ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P' # sP ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P ≡ P' # sP ⟧)
  `(Pt = P[t..])
  : ⟦ Γ ⊢ tEmptyElim s P t ≡ tEmptyElim s P' t' ⦂ Pt # sP ⟧

| ConvTmIrrel
  `(⟦ ⊢ Γ ⟧)
  `(⟦ Γ ⊢ A # sSProp ⟧)
  `(⟦ Γ ⊢ t ⦂ A # sSProp ⟧)
  `(⟦ Γ ⊢ u ⦂ A # sSProp ⟧)
  : ⟦ Γ ⊢ t ≡ u ⦂ A # sSProp ⟧

| WfTyIdType
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
  : ⟦ Γ ⊢ tIdType s A B # sSProp ⟧

| ConvTyIdType
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ A' # s ⟧)
    `(⟦ Γ ⊢ A ≡ A' # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
    `(⟦ Γ ⊢ B' # s ⟧)
    `(⟦ Γ ⊢ B ≡ B' # s ⟧)
    `(⟦ Γ ⊢ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ tIdType s A' B' # sSProp ⟧)
  : ⟦ Γ ⊢ tIdType s A B ≡ tIdType s A' B' # sSProp ⟧

| WfTmIdType
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ tU s # sType ⟧)
    `(⟦ Γ ⊢ tU sSProp # sType ⟧)
    `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ B ⦂ tU s # sType ⟧)
  : ⟦ Γ ⊢ tIdType s A B ⦂ tU sSProp # sType ⟧

| ConvTmIdType
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ tU s # sType ⟧)
    `(⟦ Γ ⊢ tU sSProp # sType ⟧)
    `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ A' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ A ≡ A' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ B ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ B'⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ B ≡ B' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ tIdType s A B ⦂ tU sSProp # sType ⟧)
    `(⟦ Γ ⊢ tIdType s A' B' ⦂ tU sSProp # sType ⟧)
  : ⟦ Γ ⊢ tIdType s A B ≡ tIdType s A' B' ⦂ tU sSProp # sType ⟧

| WfTmIdTypeRefl
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ tIdType s A A # sSProp ⟧)
  : ⟦ Γ ⊢ tIdTypeRefl s A ⦂ tIdType s A A # sSProp ⟧

| WfTmCast
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
    `(⟦ Γ ⊢ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ p ⦂ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ⦂ B # s ⟧

| ConvTmCast
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
    `(⟦ Γ ⊢ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ p ⦂ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ A' # s ⟧)
    `(⟦ Γ ⊢ B' # s ⟧)
    `(⟦ Γ ⊢ tIdType s A' B' # sSProp ⟧)
    `(⟦ Γ ⊢ p' ⦂ tIdType s A' B' # sSProp ⟧)
    `(⟦ Γ ⊢ x' ⦂ A' # s ⟧)
    `(⟦ Γ ⊢ A ≡ A' # s ⟧)
    `(⟦ Γ ⊢ B ≡ B' # s ⟧)
    `(⟦ Γ ⊢ p ≡ p' ⦂ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ tCast s A B p x ⦂ B # s ⟧)
    `(⟦ Γ ⊢ tCast s A' B' p' x' ⦂ B # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ≡ tCast s A' B' p' x' ⦂ B # s ⟧

| ConvTmCastDiag
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
    `(⟦ Γ ⊢ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ p ⦂ tIdType s A B # sSProp ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ A ≡ B # s ⟧)
    `(⟦ Γ ⊢ x ⦂ B # s ⟧)
    `(⟦ Γ ⊢ tCast s A B p x ⦂ B # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ≡ x ⦂ B # s ⟧

| WfTmConvert
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
    `(⟦ Γ ⊢ A ≡ B # s ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tConvert s A B x ⦂ B # s ⟧

 | ConvTmConvert
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ B # s ⟧)
    `(⟦ Γ ⊢ A ≡ B # s ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ x ⦂ B # s ⟧)
    `(⟦ Γ ⊢ tConvert s A B x ⦂ B # s ⟧)
  : ⟦ Γ ⊢ tConvert s A B x ≡ x ⦂ B # s ⟧

| WfTyId
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tId s A x y # sSProp ⟧

| ConvTyId
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ A' # s ⟧)
    `(⟦ Γ ⊢ A ≡ A' # s ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ x' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ≡ y' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ tId s A x y # sSProp ⟧)
    `(⟦ Γ ⊢ tId s A' x' y' # sSProp ⟧)
  : ⟦ Γ ⊢ tId s A x y ≡ tId s A' x' y' # sSProp ⟧

| WfTmId
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ tU s # sType ⟧)
    `(⟦ Γ ⊢ tU sSProp # sType ⟧)
    `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tId s A x y ⦂ tU sSProp # sType ⟧

| ConvTmId
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ tU s # sType ⟧)
    `(⟦ Γ ⊢ tU sSProp # sType ⟧)
    `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ A' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ A ≡ A' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ x' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ≡ y' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ tId s A x y ⦂ tU sSProp # sType ⟧)
    `(⟦ Γ ⊢ tId s A' x' y' ⦂ tU sSProp # sType ⟧)
  : ⟦ Γ ⊢ tId s A x y ≡ tId s A' x' y' ⦂ tU sSProp # sType ⟧

| WfTmIdRefl
    `(⟦ ⊢ Γ ⟧)
    `(⟦ Γ ⊢ A # s ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ tId s A x x # sSProp ⟧)
  : ⟦ Γ ⊢ tIdRefl s A x ⦂ tId s A x x # sSProp ⟧

| WfTmTransp
  `(⟦⊢ Γ⟧)
  `(⟦Γ ⊢ Py # sP⟧)
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ⊢ h ⦂ Px # sP⟧)
  `(⟦Γ ⊢ Px # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ tId s A x y # sSProp⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  `(Px = P[x..])
  `(Py = P[y..])
  : ⟦Γ ⊢ tTransp s A x sP P h y p ⦂ Py # sP ⟧

| ConvTmTransp
  `(⟦⊢ Γ⟧)
  `(⟦Γ ⊢ Py # sP⟧)
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ A' # s⟧)
  `(⟦Γ ⊢ A ≡ A' # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ⊢ x' ⦂ A' # s⟧)
  `(⟦Γ ⊢ x ≡ x' ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ,, A' # s ⊢ P' # sP⟧)
  `(⟦Γ ,, A # s ⊢ P ≡ P' # sP⟧)
  `(⟦Γ ⊢ h ⦂ Px # sP⟧)
  `(⟦Γ ⊢ h' ⦂ Px # sP⟧)
  `(⟦Γ ⊢ h ≡ h' ⦂ Px # sP⟧)
  `(⟦Γ ⊢ Px # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ y' ⦂ A' # s⟧)
  `(⟦Γ ⊢ y ≡ y' ⦂ A # s⟧)
  `(⟦Γ ⊢ tId s A x y # sSProp⟧)
  `(⟦Γ ⊢ tId s A' x' y' # sSProp⟧)
  `(⟦Γ ⊢ tId s A x y ≡ tId s A' x' y' # sSProp⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  `(⟦Γ ⊢ p' ⦂ tId s A' x' y' # sSProp⟧)
  `(⟦Γ ⊢ p ≡ p' ⦂ tId s A x y # sSProp⟧)
  `(⟦Γ ⊢ tTransp s A x sP P h y p ⦂ Py # sP ⟧)
  `(⟦Γ ⊢ tTransp s A' x' sP P' h' y' p' ⦂ Py # sP ⟧)
  `(Px = P[x..])
  `(Py = P[y..])
  : ⟦Γ ⊢ tTransp s A x sP P h y p ≡ tTransp s A' x' sP P' h' y' p' ⦂ Py # sP ⟧

| ConvTmTranspDiag
  `(⟦⊢ Γ⟧)
  `(⟦Γ ⊢ Py # sP⟧)
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ⊢ h ⦂ Px # sP⟧)
  `(⟦Γ ⊢ Px # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ tId s A x y # sSProp⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  (* `(⟦Γ ⊢ x ≡ y ⦂ A # s⟧) *)
  `(⟦Γ ⊢ x ≡ y ⦂ A # s⟧)
  `(⟦Γ ⊢ tTransp s A x sP P h y p ⦂ Py # sP ⟧)
  `(⟦Γ ⊢ h ⦂ Py # sP⟧)
  `(Px = P[x..])
  `(Py = P[y..])
  : ⟦Γ ⊢ tTransp s A x sP P h y p ≡ h ⦂ Py # sP ⟧

| ConvTyRefl
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  : ⟦ Γ ⊢ A ≡ A # s ⟧

| ConvTySym
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ B # s ⟧)
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  : ⟦ Γ ⊢ B ≡ A # s ⟧

| ConvTyTrans
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ C # s ⟧)
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  `(⟦ Γ ⊢ B ≡ C # s ⟧)
  : ⟦ Γ ⊢ A ≡ C # s ⟧

| WfTmConv
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ B # s ⟧)
  `(⟦ Γ ⊢ t ⦂ A # s ⟧)
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  : ⟦ Γ ⊢ t ⦂ B # s ⟧

| ConvTmConv
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ B # s ⟧)
  `(⟦ Γ ⊢ t ⦂ B # s ⟧)
  `(⟦ Γ ⊢ u ⦂ B # s ⟧)
  `(⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧)
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  : ⟦ Γ ⊢ t ≡ u ⦂ B # s ⟧

| ConvTmRefl
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ t ⦂ A # s ⟧)
  : ⟦ Γ ⊢ t ≡ t ⦂ A # s ⟧

| ConvTmSym
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ t ⦂ A # s ⟧)
  `(⟦ Γ ⊢ u ⦂ A # s ⟧)
  `(⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧)
  : ⟦ Γ ⊢ u ≡ t ⦂ A # s ⟧

| ConvTmTrans
  `(⟦ ⊢ Γ⟧)
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ t ⦂ A # s ⟧)
  `(⟦ Γ ⊢ v ⦂ A # s ⟧)
  `(⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧)
  `(⟦ Γ ⊢ u ≡ v ⦂ A # s ⟧)
  `(⟦ Γ ⊢ u ⦂ A # s ⟧)
  : ⟦ Γ ⊢ t ≡ v ⦂ A # s ⟧

where "⟦ j ⟧" := (derivation j).

Derive NoConfusion for judgement.
Derive Signature for derivation.

From Equations.Prop Require Import DepElim Equations.


Lemma meta_conv `(h : ⟦ j ⟧) :
  match j with
  | Γ ⊢ t ⦂ A # s => forall A', A = A' -> ⟦ Γ ⊢ t ⦂ A' # s ⟧
  | Γ ⊢ t ≡ u ⦂ A # s => forall A', A = A' -> ⟦ Γ ⊢ t ≡ u ⦂ A' # s ⟧
  | j => ⟦ j ⟧
  end.
Proof.
  destruct j; try assumption; now intros ? ->.
Defined.

Lemma meta_conv_rhs `(h : ⟦ j ⟧) :
  match j with
  | Γ ⊢ t ⦂ A # s => forall A', A = A' -> ⟦ Γ ⊢ t ⦂ A' # s ⟧
  | Γ ⊢ t ≡ u ⦂ A # s => forall A' u', A = A' -> u = u' -> ⟦ Γ ⊢ t ≡ u' ⦂ A' # s ⟧
  | Γ ⊢ A ≡ B # s => forall B', B = B' -> ⟦ Γ ⊢ A ≡ B # s ⟧
  | j => ⟦ j ⟧
  end.
Proof.
  destruct j; try assumption; intros; now subst.
Defined.

Ltac2 judgement_shape (t : constr) : constr :=
  match! t with
  | (⊢ _)%decl_j => open_constr:((⊢ _)%decl_j)
  | (_ ⊢ _ # _)%decl_j => open_constr:((_ ⊢ _ # _)%decl_j)
  | (_ ⊢ _ ⦂ _ # _)%decl_j => open_constr:((_ ⊢ _ ⦂ _ # _)%decl_j)
  | (_ ⊢ _ ≡ _  # _)%decl_j => open_constr:((_ ⊢ _ ≡ _ # _)%decl_j)
  | (_ ⊢ _ ≡ _ ⦂ _ # _)%decl_j => open_constr:((_ ⊢ _ ≡ _ ⦂ _ # _)%decl_j)
  end.

Ltac2 dispatch_judg0 (t : unit -> constr) :=
  Control.enter (fun () =>
    lazy_match! goal with
    | [ |- ⟦ ?j ⟧ ] =>
      let j' := judgement_shape j in
      let t := t () in
      eapply ($t $j')
    end).

(* For some reason I don't manage to get dispatch to work properly under multiple goals.. *)
(* Ltac2 Notation "dispatch⟦" c(constr) "⟧" := Control.enter (fun () => dispatch_judg0 c). *)
Ltac2 Notation "dispatch⟦" c(thunk(constr)) "⟧" : 0 := dispatch_judg0 c.


(* Taken from Logrel-coq *)
Create HintDb boundary.
#[global] Hint Constants Opaque : boundary.
#[global] Hint Variables Transparent : boundary.
Ltac2 boundary0 () := solve[eauto 3 with boundary typeclass_instances].
Ltac2 Abbreviation boundary := boundary0 ().

Create HintDb typing.
#[global] Hint Constants Opaque : typing.
#[global] Hint Variables Transparent : typing.


Module Props.

Ltac2 destruct_hyps () :=
  repeat (lazy_match! goal with
  | [h : unit |- _] => Std.clear [h]
  | [ h : _ × _ × _ × _ |- _ ] => let t := Control.hyp h in destruct $t as (?&?&?&?)
  | [ h : _ × _ × _ |- _ ] => let t := Control.hyp h in destruct $t as (?&?&?)
  | [ h : _ × _ |- _ ] => let t := Control.hyp h in destruct $t end).


Lemma boundaries j (H : ⟦ j ⟧) :
  match j with
  | ⊢ _ => unit
  | Γ ⊢ A # s => ⟦ ⊢ Γ ⟧
  | Γ ⊢ A ≡ B # s => ⟦ ⊢ Γ ⟧ × ⟦ Γ ⊢ A # s ⟧ × ⟦ Γ ⊢ B # s ⟧
  | Γ ⊢ _ ⦂ A # s => ⟦ ⊢ Γ ⟧ × ⟦ Γ ⊢ A # s ⟧
  | Γ ⊢ t ≡ u ⦂ A # s => ⟦ ⊢ Γ ⟧ × ⟦ Γ ⊢ A # s ⟧ × ⟦ Γ ⊢ t ⦂ A # s ⟧ × ⟦ Γ ⊢ u ⦂ A # s ⟧
  end%decl_j.
Proof.
  destruct H; (repeat split); try assumption.
Qed.

Module Boundaries.
  Lemma WfTy_WfCtx `(h : ⟦Γ ⊢ A # s ⟧) : ⟦ ⊢ Γ ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.
  Lemma ConvTy_WfCtx `(h : ⟦Γ ⊢ A ≡ B # s ⟧) : ⟦ ⊢ Γ ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.
  Lemma WfTm_WfCtx `(h : ⟦Γ ⊢ t ⦂ A # s ⟧) : ⟦ ⊢ Γ ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.
  Lemma ConvTm_WfCtx `(h : ⟦Γ ⊢ t ≡ u ⦂ A # s⟧) : ⟦ ⊢ Γ ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.

  Lemma ConvTy_WfTy_l `(h : ⟦Γ ⊢ A ≡ B # s ⟧) : ⟦ Γ ⊢ A # s ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.
  Lemma ConvTy_WfTy_r `(h : ⟦Γ ⊢ A ≡ B # s ⟧) : ⟦ Γ ⊢ B # s ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.

  Lemma WfTm_WfTy `(h : ⟦Γ ⊢ t ⦂ A # s ⟧) : ⟦ Γ ⊢ A # s ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.

  Lemma ConvTm_WfTy `(h : ⟦Γ ⊢ t ≡ u ⦂ A # s ⟧) : ⟦ Γ ⊢ A # s ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.
  Lemma ConvTm_WfTm_l `(h : ⟦Γ ⊢ t ≡ u ⦂ A # s ⟧) : ⟦ Γ ⊢ t ⦂ A # s ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.
  Lemma ConvTm_WfTm_r `(h : ⟦Γ ⊢ t ≡ u ⦂ A # s ⟧) : ⟦ Γ ⊢ u ⦂ A # s ⟧.
  Proof. pose (bnd := boundaries _ h); cbn in bnd; now (destruct_hyps ()). Qed.

  Ltac2 one_of constrs := Notations.first0
    (List.map (fun e () => eapply $e; eauto; fail)
     constrs).

  Hint Extern 2 ⟦ ⊢ _ ⟧ => one_of
    ['@WfTy_WfCtx; '@ConvTy_WfCtx; '@WfTm_WfCtx; '@ConvTm_WfCtx]
    : boundary.

(*  We would love to be able to also do this, but `eauto using ... with boundary`
    will not use the ... after the boundary :( *)
(*   Hint Extern 6 ⟦ _ ⊢ _ # _ ⟧ => one_of
    ['@ConvTy_WfTy_l; '@ConvTy_WfTy_r; '@WfTm_WfTy; '@ConvTm_WfTy]
    : boundary.

  Hint Extern 6 ⟦ _ ⊢ _ ≡ _ # _ ⟧ => one_of
    ['@ConvTm_WfTm_l; '@ConvTm_WfTm_r]
    : boundary. *)

  Hint Resolve ConvTy_WfTy_l ConvTy_WfTy_r WfTm_WfTy ConvTm_WfTy ConvTm_WfTm_l ConvTm_WfTm_r | 6 : boundary.
End Boundaries.

Export(hints) Boundaries.

Definition wfCtxCons' `(h : ⟦Γ ⊢ A # s⟧) : ⟦⊢ Γ,, A # s⟧.
Proof. econstructor ; boundary. Qed.
Definition wfTyNat {s} `(h : ⟦⊢ Γ⟧) : ⟦Γ ⊢ tNat # s⟧.
Proof. eauto using WfTyU, WfTmNat, WfTyEl. Qed.
Definition wfTyEmpty {s} `(h : ⟦⊢ Γ⟧) : ⟦Γ ⊢ tEmpty # s⟧.
Proof. eauto using WfTyU, WfTmEmpty, WfTyEl. Qed.
Hint Resolve wfCtxCons' WfCtxNil wfTyEmpty wfTyNat WfTyU : typing.


Instance: `{relOf tm ⟦Γ ⊢ A ≡ B # s⟧} :=
  fun Γ A B s => mkRelOf A B (fun A B => ⟦Γ ⊢ A ≡ B # s⟧).
Instance: `{relOf tm ⟦Γ ⊢ t ≡ u ⦂ A # s⟧} :=
  fun Γ t u A s => mkRelOf t u (fun t u => ⟦Γ ⊢ t ≡ u ⦂ A # s⟧).
Instance: `{Symmetric (fun A B => ⟦Γ ⊢ A ≡ B # s⟧)}.
Proof. intros ??? **. apply ConvTySym; boundary. Qed.
Instance: `{Transitive (fun A B => ⟦Γ ⊢ A ≡ B # s⟧)}.
Proof. intros ??? **. eapply ConvTyTrans; boundary. Qed.
Instance: `{Symmetric (fun t u => ⟦Γ ⊢ t ≡ u ⦂ A # s⟧)}.
Proof. intros ???? **. apply ConvTmSym; boundary. Qed.
Instance: `{Transitive (fun t u => ⟦Γ ⊢ t ≡ u ⦂ A # s⟧)}.
Proof. intros ????? **. eapply ConvTmTrans; boundary. Qed.



(* ** Context conversion *)

Inductive convctx : context -> context -> Type :=
| Nil_convctx : convctx ε ε
| Cons_convctx
  `(convctx Γ Δ)
  `(⟦ Γ ⊢ A ≡ B # s⟧)
  : convctx (Γ ,, A # s) (Δ ,, B # s).

Derive Signature for convctx.

Lemma convctx_refl `(⟦ ⊢ Γ ⟧) : convctx Γ Γ.
Proof.
  dependent induction H.
  - constructor.
  - constructor > [assumption|].
    apply ConvTyRefl; assumption.
Qed.

Lemma convctx_conv1 `(⟦Γ ⊢ A ≡ B # s⟧) : convctx (Γ ,, B # s) (Γ ,, A # s).
Proof.
  constructor ; eauto using convctx_refl, ConvTySym with boundary.
Qed.

Lemma convctx_boundary `(H : convctx Γ Δ) : ⟦⊢Γ⟧.
Proof.
  induction H ; constructor; boundary.
Qed.

Lemma ctx_ext_inversion `(h : ⟦⊢ Γ ,, A # s⟧) : ⟦⊢ Γ⟧ × ⟦Γ ⊢ A # s⟧.
Proof. inversion h; now split. Qed.

Ltac2 applyFromCtx0 () :=
  Control.enter (fun () => Notations.first0 (List.map (fun (e, _, _) () => let e := Control.hyp e in eapply $e) (Control.hyps ()))).
Ltac2 Abbreviation applyFromCtx := applyFromCtx0 ().

Module Renaming.

Lemma ren_decl `(H : ⟦ j ⟧) :
  forall `(⟦ ⊢ Δ ⟧) `(hρ : Δ ⊢ren ρ ⦂ ctx_of_judgement j),
  match j with
  | ⊢ Γ => ⟦ ⊢ Δ ⟧
  | Γ ⊢ A # s => ⟦ Δ ⊢ A⟨ρ⟩ # s ⟧
  | Γ ⊢ A ≡ B # s => ⟦ Δ ⊢ A⟨ρ⟩ ≡ B⟨ρ⟩ # s ⟧
  | Γ ⊢ t ⦂ A # s => ⟦ Δ ⊢ t⟨ρ⟩ ⦂ A⟨ρ⟩ # s ⟧
  | Γ ⊢ t ≡ u ⦂ A # s => ⟦ Δ ⊢ t⟨ρ⟩ ≡ u⟨ρ⟩ ⦂ A⟨ρ⟩ # s ⟧
  end.
Proof.
  induction H; intros; eauto.
  1: econstructor; eauto using wf_ren.in_ctx_ren.
  all: try (cbn -[up_ren]; solve [econstructor;
  Control.enter (fun () => match! goal with
    | [|- _ = _] => subst; now rasimpl
    | [|- _] =>
      eauto with typing typeclass_instances;
      eauto 20 with typing typeclass_instances
    end)]).
  1:{
    (* simple apply doesn't want to compute (tPi Dom Cod)⟨?ρ⟩
      and fails to unify *)
    cbn. econstructor.
    all: try (subst; now rasimpl).
    all: try (eauto 20 with typing typeclass_instances; fail).
    now applyFromCtx.
  }
Qed.

End Renaming.

Lemma wfTy_in_ctx `(hΓ : ⟦⊢ Γ⟧) `(x : in_ctx Γ n A s ) : ⟦ Γ ⊢ A # s ⟧.
Proof.
  induction x as [A Γ|Γ n A]; inversion hΓ; subst.
  all: dispatch⟦@Renaming.ren_decl⟧; eauto using wf_ren.rshift_wf.
Qed.

Lemma wfTmRel `(hΓ : ⟦⊢ Γ⟧) `(x : in_ctx Γ n A s) : ⟦ Γ ⊢ tRel n ⦂ A # s ⟧.
Proof. econstructor; eauto using wfTy_in_ctx. Qed.

Hint Resolve wfTmRel : typing.

Module Substitution.
Import Renaming.

Reserved Notation "⟦ Γ ⊢s σ ⦂ Δ ⟧".

Inductive wf_subst Γ : subst -> context -> Type :=
| subst_nil {σ} `(⟦⊢Γ⟧)
  : `{⟦ Γ ⊢s σ ⦂ ε⟧}
| subst_cons {σ}
  `(⟦ Γ ⊢s scomp sshift  σ ⦂ Δ ⟧)
  `(⟦ Γ ⊢ σ 0 ⦂ A[ scomp sshift σ ] # s⟧)
  : ⟦ Γ ⊢s σ ⦂ Δ ,, A # s ⟧
where "⟦ Γ ⊢s σ ⦂ Δ ⟧" := (wf_subst Γ σ Δ).

Lemma wf_subst_pointwise_eq `(h : ⟦ Γ ⊢s σ ⦂ Δ ⟧) :
  forall σ', σ =₁ σ' -> wf_subst Γ σ' Δ.
Proof.
  induction h; intros; constructor; eauto.
  - apply IHh; now rewrite H.
  - now rewrite <-2!H.
Qed.

Instance wf_subst_proper : Proper (eq ==> eq1 ==> eq ==> arrow) wf_subst.
Proof.
  intros ?? -> ??? ??-> ?; eapply wf_subst_pointwise_eq ; try eassumption.
Qed.

Lemma wf_subst_boundary_ctx `(h : ⟦ Γ ⊢s σ ⦂ Δ ⟧) : ⟦⊢Γ⟧.
Proof.
  induction h; eauto.
Qed.

Hint Resolve wf_subst_boundary_ctx : boundary.

Lemma wf_subst_in_ctx `(h : ⟦ Γ ⊢s σ ⦂ Δ ⟧) `(x : in_ctx Δ n A s) :
  ⟦ Γ ⊢ σ n ⦂ A[σ] # s ⟧.
Proof.
  induction x as [A Δ|Δ] in Γ, σ, h |- *.
  - inversion h; subst; now rasimpl.
  - rasimpl. change (σ (S _)) with ((scomp sshift σ) n).
    apply IHx.
    inversion h; now subst.
Qed.

Lemma wf_subst_cons `(⟦ Γ ⊢s σ ⦂ Δ ⟧) `(⟦ Γ ⊢ t ⦂ A[σ] # s ⟧) :
  (⟦ Γ ⊢s t .: σ ⦂ Δ ,, A # s ⟧).
Proof.
  constructor.
  + eapply wf_subst_pointwise_eq > [eassumption| ].
    solve_subst_eq.
  + rasimpl; now cbn.
Qed.


Section Renaming.

  Abbreviation to_subst ρ := (rscomp ρ tRel).

  Lemma to_subst_snoc ρ `(x : in_ctx Γ n A⟨ρ⟩) :
    tRel n .: to_subst ρ =₁ to_subst (n .:r ρ).
  Proof. intros [|] ; reflexivity. Qed.

  Lemma substitute_to_subst ρ {t} :
    t[to_subst ρ] = t⟨ρ⟩.
  Proof. now rasimpl. Qed.

  Lemma wf_subst_ren `(⟦ ⊢ Γ ⟧) `(hρ : Γ ⊢ren ρ ⦂ Δ) : ⟦ Γ ⊢s to_subst ρ ⦂ Δ ⟧.
  Proof.
    induction hρ; constructor; eauto.
    rasimpl; econstructor; eauto using wfTy_in_ctx.
  Qed.

  Lemma wf_subst_rscomp `(hρ : Γ' ⊢ren ρ ⦂ Δ) `(⟦ Γ ⊢s σ ⦂ Γ' ⟧) :
    ⟦ Γ ⊢s rscomp ρ σ ⦂ Δ ⟧.
  Proof.
    induction hρ; constructor; eauto with boundary.
    unfold rscomp at 1.
    dispatch⟦@meta_conv⟧ > [ eapply wf_subst_in_ctx; eassumption| now rasimpl].
  Qed.

  Lemma wf_subst_srcomp `(⟦ ⊢ Γ ⟧) `(hρ : Γ ⊢ren ρ ⦂ Γ') `(h : ⟦ Γ' ⊢s σ ⦂ Δ ⟧) :
    ⟦ Γ ⊢s srcomp σ ρ ⦂ Δ ⟧.
  Proof.
    induction h; constructor; eauto.
    unfold srcomp at 1.
    dispatch⟦@meta_conv⟧ > [dispatch⟦@ren_decl⟧ ; eassumption| now rasimpl].
  Qed.

  Lemma in_ctx_convctx `(hΓ : ⟦⊢ Γ⟧) `(h : convctx Γ Δ) `(x : in_ctx Δ n A s) : ∑ B : tm, in_ctx Γ n B s × ⟦Γ ⊢ B ≡ A # s⟧.
  Proof.
    induction x as [A Δ |A Δ] in Γ, hΓ, h |- * ; inversion h ; subst.
    - eexists. split > [constructor|].
      inversion hΓ; dispatch⟦@ren_decl⟧; cbn; eauto using wf_ren.rshift_wf.
    - edestruct IHx as (B'&?&hconv) > [| eassumption |].
      1: inversion hΓ; now subst.
      exists B'⟨↑⟩; split > [ now constructor|].
      inversion hΓ; dispatch⟦@ren_decl⟧; cbn; eauto using wf_ren.rshift_wf.
  Qed.

  Lemma convctx_wf_subst_ren `(hΓ : ⟦⊢ Γ⟧) `(h : convctx Γ Δ) `(hρ : Δ ⊢ren ρ ⦂  Δ') :
    ⟦ Γ ⊢s to_subst ρ ⦂ Δ' ⟧.
  Proof.
    induction hρ ; constructor; eauto.
    destruct (in_ctx_convctx hΓ h ltac:(eassumption)) as (B& hinctx & hconv).
    eapply WfTmConv; try rasimpl; eauto with boundary.
    eapply wfTmRel; eassumption.
  Qed.

End Renaming.

Lemma convctx_wf_subst_id `(hΓ : ⟦⊢ Γ⟧) `(hΔ : ⟦⊢ Δ⟧) `(h : convctx Γ Δ) :
  ⟦ Γ ⊢s sid ⦂ Δ ⟧.
Proof.
  eapply convctx_wf_subst_ren; eauto using wf_ren.rid_wf.
Qed.

Lemma wf_subst_id `(⟦ ⊢ Γ ⟧) : ⟦ Γ ⊢s sid ⦂ Γ ⟧.
Proof.
  eapply wf_subst_ren; eauto using wf_ren.rid_wf.
Qed.

Lemma wf_subst_sshift `(⟦ Γ ⊢ A # s ⟧) : ⟦ Γ,, A # s ⊢s sshift ⦂ Γ ⟧.
Proof. eapply wf_subst_ren; eauto with typing typeclass_instances. Qed.

Lemma wf_subst_zero `(⟦ Γ ⊢ a ⦂ A # s ⟧) : ⟦ Γ ⊢s a .. ⦂ Γ ,, A # s ⟧.
Proof.
  apply wf_subst_cons > [apply wf_subst_id|now rasimpl]; boundary.
Qed.

(* The "real" wf_subst_up should not take ⟦Γ ⊢ A[σ]⟧ as an hypothesis
  but this will need to wait after the stability of judgements by substitution *)
Lemma wf_subst_up_subst0 `(h : ⟦ Γ ⊢s σ ⦂ Δ ⟧) `(H : ⟦ ⊢ Γ,, A[σ] # s ⟧) :
  ⟦ Γ,, A[σ] # s ⊢s up_subst σ ⦂ Δ,, A # s ⟧.
Proof.
  inversion H; subst.
  eapply wf_subst_cons.
  - eapply wf_subst_srcomp ; eauto using wf_ren.rshift_wf.
  - dispatch⟦@meta_conv⟧ > [eapply wfTmRel > [eassumption|econstructor]| now rasimpl].
Qed.

(* A variant of wf_subst_up_subst0 for constant types
  validating A = A[σ] for any σ ; employed with tNat, tEmpty *)
Lemma wf_subst_up_subst_cst_ty `(h : ⟦ Γ ⊢s σ ⦂ Δ ⟧) `(⟦ ⊢ Γ,, A[σ] # s⟧) :
  A = A[σ] ->
  ⟦ Γ,, A # s ⊢s up_subst σ ⦂ Δ,, A # s ⟧.
Proof.
  intros eqA; rewrite eqA at 1.
  now eapply wf_subst_up_subst0.
Qed.


Module UpSubstNorm.
  (* rasimpl normalizes iterated up_subst'
    to something else, so we record the normal form
    of iterated up_subst' so that we can rewrite
    and use lemmas on up_subst'.  *)
Definition up_subst_norm_n_helper (σ : subst) n :=
  { s : subst & nat_rect _ σ (fun _ σ => up_subst σ) n =₁ s}.

Definition eq2_aux σ : up_subst_norm_n_helper σ 2.
Proof. eexists; cbn. solve_subst_eq. Defined.
Definition eq2 σ := Eval cbn in projT2 (eq2_aux σ).
End UpSubstNorm.


Definition subst_judgement j (Γ : context) (σ : subst) : judgement
  :=
  match j with
  | ⊢ Δ => ⊢ Γ
  | Δ ⊢ A # s => Γ ⊢ A[σ] # s
  | Δ ⊢ A ≡ B # s => Γ ⊢ A[σ] ≡ B[σ] # s
  | Δ ⊢ t ⦂ A # s => Γ ⊢ t[σ] ⦂ A[σ] # s
  | Δ ⊢ t ≡ u ⦂ A # s => Γ ⊢ t[σ] ≡ u[σ] ⦂ A[σ] # s
  end %decl_j.


Lemma derivation_subst `(⟦ j ⟧) :
  forall `(⟦ Γ ⊢s σ ⦂ ctx_of_judgement j ⟧),
  ⟦ subst_judgement j Γ σ ⟧.
Proof.
  induction H; intros; lazy [ctx_of_judgement subst_judgement] in *; eauto.
  1,2: boundary.
  1: cbn; eauto using wf_subst_in_ctx.
  all: cbn -[up_ren]; try (solve [econstructor; eauto using wf_subst_up_subst0 with typing ]).
  (* App cases *)
  1-2,4: econstructor; eauto using wf_subst_up_subst0 with typing ; subst ; now rasimpl.
  1: apply ConvTmEta > [.. | apply IHderivation5 |]; eauto using wf_subst_up_subst0 with typing; subst; now rasimpl.
  (* tNatElim cases *)
  1-4: Control.enter (fun () => lazy_match! goal with
    | [ _ : ⟦ ?Γ ⊢s ?σ ⦂ ?Γ' ⟧ |- _] =>
      assert ⟦⊢ $Γ,, tNat # s ,, P[up_subst $σ] # sP ⟧ by
        eauto 11 using wf_subst_up_subst_cst_ty with typing ;
      assert ⟦$Γ,, tNat # s ,, P[up_subst $σ] # sP ⊢s up_subst (up_subst $σ) ⦂ $Γ',, tNat # s,, P # sP ⟧ by
        eauto 13 using wf_subst_up_subst_cst_ty, wf_subst_up_subst0 with typing
    end;
    econstructor; eauto 9 using wf_subst_up_subst_cst_ty with typing; subst; now rasimpl).
  (* tEmptyElim cases*)
  1,2: econstructor; eauto 9 using wf_subst_up_subst_cst_ty, wf_subst_up_subst0 with typing; subst; now rasimpl.
  (* tTransp cases *)
  1,2: econstructor; eauto 9 using wf_subst_up_subst0 with typing; subst; now rasimpl.
  (econstructor; eauto 9 using wf_subst_up_subst0 with typing) > [|(subst; now rasimpl)..].
  rewrite H12; rasimpl; eauto.
Qed.

Lemma wf_subst_up_subst `(h : ⟦ Γ ⊢s σ ⦂ Δ ⟧) `(⟦Δ ⊢ A # s⟧) :
  ⟦ Γ,, A[σ] # s ⊢s up_subst σ ⦂ Δ,, A # s ⟧.
Proof.
  eapply wf_subst_up_subst0; tea; eapply wfCtxCons'.
  dispatch⟦@derivation_subst⟧; tea.
Qed.

Lemma wf_subst_scomp `(hτ : ⟦ Γ ⊢s τ ⦂ Δ ⟧)  `(hσ : ⟦ Δ ⊢s σ ⦂ Ξ ⟧) :
  (⟦ Γ ⊢s scomp σ τ ⦂ Ξ ⟧).
Proof.
  induction hσ in Γ, hΓ, τ, hτ |- *; constructor; eauto with boundary.
  - eapply wf_subst_pointwise_eq.
    1: eapply IHhσ; eassumption.
    solve_subst_eq.
  - unfold scomp at 1.
    dispatch⟦@meta_conv⟧ > [dispatch⟦@derivation_subst⟧ ; eassumption| now rasimpl].
Qed.

Lemma chCtx `(h : ⟦j⟧) :
  match j with
  | Γ ⊢ A # s => forall `(conv : convctx Δ Γ), ⟦Δ ⊢ A # s⟧
  | Γ ⊢ t ⦂ A # s => forall `(conv : convctx Δ Γ), ⟦Δ ⊢ t ⦂ A # s⟧
  | Γ ⊢ A ≡ B # s => forall `(conv : convctx Δ Γ), ⟦Δ ⊢ A ≡ B # s⟧
  | Γ ⊢ t ≡ u ⦂ A # s => forall `(conv : convctx Δ Γ), ⟦Δ ⊢ t ≡ u ⦂ A # s⟧
  | _ => unit
  end%decl_j.
Proof.
  destruct j > [constructor | ..].
  all : intros ? hconv; assert(hΓ : ⟦ ⊢ Γ ⟧) by boundary ;
    pose (d := derivation_subst h (convctx_wf_subst_id (convctx_boundary hconv) hΓ hconv));
    cbn in d;
    now rasimpl in d.
Qed.

Instance: Symmetric convctx.
Proof.
  intros ?? h; induction h.
  - constructor.
  - constructor > [assumption|].
    dispatch⟦@chCtx⟧ > [| eassumption].
    apply ConvTySym; eauto with boundary.
Qed.

Instance: Transitive convctx.
Proof.
  intros ?? z h1; induction h1 in z |- *; intros h2; inversion h2; subst.
  - constructor.
  - constructor.
    1: eauto.
    eapply ConvTyTrans; eauto with boundary.
    all: dispatch⟦@chCtx⟧; boundary.
Qed.

Lemma convctx_wk1 `(convctx Γ Δ) `(⟦Δ ⊢ A # s⟧) : convctx (Γ ,, A # s) (Δ ,, A # s).
Proof.
  constructor > [assumption|].
  eapply ConvTyRefl.
  1: eapply convctx_boundary; eassumption.
  eapply (@chCtx WfTy); eassumption.
Qed.

Lemma conv1_decl `(h : ⟦j⟧) :
  match j with
  | Γ ,, X # sX  ⊢ A # s => forall`(h : ⟦Γ ⊢ X ≡ Y # sX⟧), ⟦Γ,, Y # sX ⊢ A # s⟧
  | Γ ,, X # sX ⊢ t ⦂ A # s => forall `(h : ⟦Γ ⊢ X ≡ Y # sX⟧), ⟦Γ,,Y # sX ⊢ t ⦂ A # s⟧
  | Γ ,, X # sX ⊢ A ≡ B # s => forall `(h : ⟦Γ ⊢ X ≡ Y # sX⟧), ⟦Γ,, Y # sX ⊢ A ≡ B # s⟧
  | Γ ,, X # sX ⊢ t ≡ u ⦂ A # s => forall `(h : ⟦Γ ⊢ X ≡ Y # sX⟧), ⟦Γ,, Y # sX ⊢ t ≡ u ⦂ A # s⟧
  | _ => unit
  end%decl_j.
Proof.
  destruct j > [constructor|..]; destruct Γ > [constructor|].
  all: intros ? ?; dispatch⟦@chCtx⟧; eauto using convctx_conv1 with typing boundary.
Qed.

Lemma wf_subst_single `(⟦Γ ⊢ a ⦂ A # s⟧) : ⟦ Γ ⊢s a.. ⦂ Γ,, A # s ⟧.
Proof.
  eapply wf_subst_cons.
  - eapply wf_subst_id ; boundary.
  - now rasimpl.
Qed.

(* Inversion lemmas on typing *)

Lemma pi_inversion `(H : ⟦ Γ ⊢ tPi sA A B # sB ⟧) : ⟦ Γ ⊢ A # sA ⟧ × ⟦ Γ ,, A # sA ⊢ B # sB ⟧.
Proof.
  dependent destruction H.
  - split; assumption.
  - set (T := tU sB) in H1.
    assert (⟦ Γ ⊢ T ≡ tU sB # sType ⟧).
    { apply ConvTyRefl; assumption. }
    ltac1:(clearbody T).
    dependent induction H1.
    + split > [assumption|].
      eapply WfTyEl > [| constructor|] > [boundary ..|].
      eapply WfTmConv > [|constructor | |] > [boundary ..| eassumption |].
      eapply ren_decl with (ρ := ↑) in H2 > [eassumption|..].
      1: boundary.
      1: typeclasses eauto.
    + split > [assumption|].
      eapply WfTyEl > [| constructor|] > [boundary ..|].
      eapply WfTmConv > [|constructor | |] > [boundary ..| eassumption |].
      eapply ren_decl with (ρ := ↑) in H2 > [eassumption|..].
      1: boundary.
      1: typeclasses eauto.
    + apply IHderivation3 > [assumption| assumption |].
      eapply ConvTyTrans.
      2: boundary.
      all: eassumption.
Qed.

Lemma app_inversion `(H : ⟦ Γ ⊢ tApp sA A B f a ⦂ C # sC ⟧) : ⟦Γ ⊢ A # sA⟧ × ⟦Γ,,A # sA ⊢ B # sC⟧ × ⟦Γ ⊢ f ⦂ tPi sA A B # sC⟧ × ⟦Γ ⊢ a ⦂ A # sA⟧ × ⟦Γ ⊢ B[a..] ≡ C # sC⟧.
Proof.
  dependent induction H.
  - repeat split ; try assumption.
    subst; eapply ConvTyRefl; assumption.
  - destruct IHderivation3 as (?&?&?&?&?).
    repeat split; try assumption.
    eapply ConvTyTrans; try eassumption.
    boundary.
Qed.

Lemma noUnivTm `(H : ⟦Γ ⊢ tU s ⦂ A # s'⟧) : False.
Proof. now dependent induction H. Qed.

Lemma univ_inversion `(H : ⟦Γ ⊢ tU s # s'⟧) : s' = sType.
Proof.
  dependent induction H; eauto.
  exfalso; eapply noUnivTm; eassumption.
Qed.


Module BasicIntroductions.

Import Renaming.

Lemma ctxExtWfCtx `(⟦Γ ,, A # s ⊢ B # s'⟧) : ⟦⊢ Γ⟧.
Proof.
  assert (h : ⟦ ⊢ Γ ,, A # s⟧) by boundary.
  now inversion h.
Qed.

Lemma ctxExtWfTy `(⟦Γ ,, A # s ⊢ B # s'⟧) : ⟦Γ ⊢ A # s⟧.
Proof.
  assert (h : ⟦ ⊢ Γ ,, A # s⟧) by boundary.
  now inversion h.
Qed.

  (* With boundaries, renaming and substitution in hand
    we provide simpler introduction rules *)
Lemma wfCtxCons `(⟦ Γ ⊢ A # s ⟧) : ⟦ ⊢ Γ ,, A # s ⟧.
Proof. now eapply wfCtxCons'. Qed.

Lemma wfTmVar `(⟦ ⊢ Γ ⟧) `(in_ctx Γ n A s) : ⟦ Γ ⊢ tRel n ⦂ A # s ⟧.
Proof. now eapply wfTmRel. Qed.

Lemma wfTyEl `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧) : ⟦ Γ ⊢ A # s ⟧.
Proof. econstructor; eauto with boundary. Qed.

Lemma convTyEl `(⟦ Γ ⊢ A ≡ B ⦂ tU s # sType ⟧) : ⟦ Γ ⊢ A ≡ B # s ⟧.
Proof. econstructor; eauto using wfTyEl with boundary. Qed.

Lemma wfTmConv `(⟦ Γ ⊢ t ⦂ A # s ⟧) `(⟦ Γ ⊢ A ≡ B # s ⟧) : ⟦ Γ ⊢ t ⦂ B # s ⟧.
Proof. econstructor; eauto with boundary. Qed.


Lemma convTyRefl `(⟦ Γ ⊢ A # s ⟧) : ⟦ Γ ⊢ A ≡ A # s ⟧.
Proof. eapply ConvTyRefl; boundary. Qed.

Lemma convTySym `(⟦ Γ ⊢ A ≡ B # s ⟧) : ⟦ Γ ⊢ B ≡ A # s ⟧.
Proof. now sym. Qed.

Lemma convTyTrans `(⟦ Γ ⊢ A ≡ B # s ⟧) `(⟦ Γ ⊢ B ≡ C # s ⟧) : ⟦ Γ ⊢ A ≡ C # s ⟧.
Proof. trans; eassumption. Qed.


Lemma convTmConv `(⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧) `(⟦ Γ ⊢ A ≡ B # s ⟧) : ⟦ Γ ⊢ t ≡ u ⦂ B # s ⟧.
Proof. econstructor; eauto using wfTmConv with boundary. Qed.

Lemma convTmRefl `(⟦ Γ ⊢ t ⦂ A # s ⟧) : ⟦ Γ ⊢ t ≡ t ⦂ A # s ⟧.
Proof. apply ConvTmRefl ; boundary. Qed.

Lemma convTmSym `(⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧) : ⟦ Γ ⊢ u ≡ t ⦂ A # s ⟧.
Proof. now sym. Qed.

Lemma convTmTrans `(⟦ Γ ⊢ t ≡ u ⦂ A # s ⟧) `(⟦ Γ ⊢ u ≡ v ⦂ A # s ⟧) : ⟦ Γ ⊢ t ≡ v ⦂ A # s ⟧.
Proof. trans; eassumption. Qed.


Lemma wfTyPi `(⟦ Γ ⊢ A # sA ⟧) `(⟦ Γ ,, A # sA ⊢ B # sB ⟧) : ⟦ Γ ⊢ tPi sA A B # sB ⟧.
Proof. econstructor; boundary. Qed.

Lemma convTyPi `(⟦ Γ ⊢ A ≡ A' # sA ⟧) `(⟦ Γ ,, A # sA ⊢ B ≡ B' # sB ⟧)
  : ⟦ Γ ⊢ tPi sA A B ≡ tPi sA A' B' # sB ⟧.
Proof.
  econstructor; try boundary.
  2,3: eapply wfTyPi; eauto with boundary typing.
  all: eapply (conv1_decl (j:=@WfTy (_,,_#_) _ _)); boundary.
Qed.

Lemma wfTyU {s} `(⟦ ⊢ Γ ⟧) : ⟦ Γ ⊢ tU s # sType ⟧.
Proof. now econstructor. Qed.

Lemma wfTmPiImpredicative
  `(⟦ Γ ⊢ A # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ⦂ tU sSProp # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ⦂ tU sSProp # sType ⟧.
Proof.
  econstructor; try boundary.
  eapply wfTyU; boundary.
Qed.

Lemma convTmPiImpredicative
  `(⟦ Γ ⊢ A ≡ A' # sA ⟧)
  `(⟦ Γ ,, A # sA ⊢ B ≡ B' ⦂ tU sSProp # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ≡ tPi sA A' B' ⦂ tU sSProp # sType ⟧.
Proof.
  econstructor; eauto using wfTyU, wfTmPiImpredicative with boundary.
  2: eapply wfTmPiImpredicative > [boundary|].
  all: dispatch⟦@chCtx⟧ > [boundary| sym; econstructor > [eapply convctx_refl; boundary|tea]].
Qed.


Lemma wfTmPi `(⟦ Γ ⊢ A ⦂ tU sA # sType ⟧) `(⟦ Γ ,, A # sA ⊢ B ⦂ tU sB # sType ⟧) : ⟦ Γ ⊢ tPi sA A B ⦂ tU sB # sType ⟧.
Proof. econstructor; eauto using wfTyEl, wfTyU with boundary. Qed.

Lemma convTmPi `(⟦ Γ ⊢ A ≡ A' ⦂ tU sA # sType ⟧) `(⟦ Γ ,, A # sA ⊢ B ≡ B' ⦂ tU sB # sType ⟧)
  : ⟦ Γ ⊢ tPi sA A B ≡ tPi sA A' B' ⦂ tU sB # sType ⟧.
Proof.
  econstructor; eauto using wfTyEl with typing boundary.
  2,3: eapply wfTmPi; eauto with boundary.
  all: eapply (conv1_decl (j:=@WfTm (_,,_#_) _ _ _)) ; eauto using convTyEl with boundary.
Qed.

Lemma wfTmNat {s} `(⟦ ⊢ Γ⟧) : ⟦ Γ ⊢ tNat ⦂ tU s # sType ⟧.
Proof. econstructor; eauto with typing. Qed.

Lemma wfTmEmpty {s} `(⟦ ⊢ Γ⟧) : ⟦ Γ ⊢ tEmpty ⦂ tU s # sType ⟧.
Proof. econstructor; eauto with typing. Qed.

Lemma wfTmLam `(⟦ Γ ,, A # sA ⊢ t ⦂ B # sB ⟧) : ⟦ Γ ⊢ tLam t ⦂ tPi sA A B # sB ⟧.
Proof.
  assert (h : ⟦⊢ Γ,, A # sA⟧) by boundary.
  inversion h; subst.
  econstructor; eauto using wfTyPi with boundary typing.
Qed.

Lemma convTmLam `(⟦ Γ ,, A # sA ⊢ t ≡ u ⦂ B # sB ⟧)
  : ⟦ Γ ⊢ tLam t ≡ tLam u ⦂ tPi sA A B # sB ⟧.
Proof.
  assert ⟦ ⊢ Γ ,, A # sA ⟧ by boundary.
  dependent destruction H0.
  econstructor; eauto using wfTmLam with boundary.
Qed.


Lemma wfTmApp `(⟦ Γ ⊢ f ⦂ tPi sA A B # sB ⟧) `(⟦ Γ ⊢ a ⦂ A # sA ⟧) : ⟦ Γ ⊢ tApp sA A B f a ⦂ B[a ..] # sB ⟧.
Proof.
  assert (h : ⟦Γ ⊢ tPi sA A B # sB ⟧) by boundary.
  destruct (pi_inversion h).
  econstructor; eauto with boundary.
  dispatch⟦ @derivation_subst ⟧; eauto using wf_subst_single with boundary.
Qed.


Lemma convTmBeta `(⟦ Γ ,, A # sA ⊢ t ⦂ B # sB ⟧) `(⟦ Γ ⊢ a ⦂ A # sA ⟧)
  : ⟦ Γ ⊢ tApp sA A B (tLam t) a ≡ t[a ..] ⦂ B[a ..] # sB ⟧.
Proof.
  assert ⟦Γ ⊢ B[a..] # sB ⟧.
  1: dispatch⟦ @derivation_subst ⟧; eauto using wf_subst_single with boundary.
  econstructor; eauto with boundary.
  2: dispatch⟦ @derivation_subst ⟧; eauto using wf_subst_single with boundary.
  econstructor; eauto with boundary.
  econstructor; eauto using wfTyPi with boundary.
Qed.


Lemma convTmEta `(⟦ Γ ⊢ f ⦂ tPi sA A B # sB ⟧) `(g = f⟨↑⟩) : ⟦ Γ ⊢ tLam (tApp sA A⟨↑⟩ B⟨up_ren ↑⟩ g (tRel 0)) ≡ f ⦂ tPi sA A B # sB ⟧.
Proof.
  assert (h : ⟦Γ ⊢ tPi sA A B # sB ⟧) by boundary.
  destruct (pi_inversion h).
  econstructor; eauto with boundary.
  eapply wfTmLam.
  dispatch⟦@meta_conv⟧ > [eapply wfTmApp|].
  + subst. dispatch⟦@meta_conv⟧ > [dispatch⟦@ren_decl⟧; eauto using wf_ren.rshift_wf with typing| reflexivity].
  + fold rename. eapply wfTmVar> [eauto with typing| constructor].
  + fold rename. now rasimpl.
Qed.

Lemma wfTmZero {s} `(⟦ ⊢ Γ⟧) : ⟦ Γ ⊢ tZero ⦂ tNat # s ⟧.
Proof. econstructor; eauto with typing. Qed.

Lemma wfTmSucc `(⟦ Γ ⊢ t ⦂ tNat # s ⟧) : ⟦ Γ ⊢ tSucc t ⦂ tNat # s ⟧.
Proof. econstructor; eauto with boundary. Qed.

Lemma convTmSucc `(⟦ Γ ⊢ t ≡ u ⦂ tNat # s ⟧) : ⟦ Γ ⊢ tSucc t ≡ tSucc u ⦂ tNat # s ⟧.
Proof. econstructor; eauto using wfTmSucc with boundary typing. Qed.

Lemma wfTmNatElim
  `(allowed_elimination elimkind.General s sP)
  `(⟦ Γ ⊢ t ⦂ tNat # s ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ P[tZero ..] # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ] # sP ⟧)
  : ⟦ Γ ⊢ tNatElim s P hz hs t ⦂ P[t ..] # sP ⟧.
Proof.
  econstructor; eauto with typing boundary.
  dispatch⟦@derivation_subst⟧; eauto using wf_subst_single with boundary typing.
Qed.

Lemma convTmNatElimZero
  `(allowed_elimination elimkind.General s sP)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ P[tZero ..] # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ] # sP ⟧)
  : ⟦ Γ ⊢ tNatElim s P hz hs tZero ≡ hz ⦂ P[tZero ..] # sP ⟧.
Proof.
  econstructor; eauto using wfTmNatElim, wfTmZero with boundary typing.
Qed.

Lemma convTmNatElimSucc
  `(allowed_elimination elimkind.General s sP)
  `(⟦ Γ ⊢ t ⦂ tNat # s ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P # sP ⟧)
  `(⟦ Γ ⊢ hz ⦂ P[tZero ..] # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ] # sP⟧)
  : ⟦ Γ ⊢ tNatElim s P hz hs (tSucc t) ≡ hs[tNatElim s P hz hs t .: t ..] ⦂ P[(tSucc t) ..] # sP ⟧.
Proof.
  econstructor; eauto using wfTmNatElim, wfTmSucc with boundary typing.
  dispatch⟦@meta_conv⟧.
  dispatch⟦@derivation_subst⟧; eauto with boundary.
  2: now rasimpl.
  eapply wf_subst_cons >
    [eauto using wf_subst_single with boundary
    | eauto using wfTmNatElim].
Qed.

Lemma wfTmEmptyelim
  `(allowed_elimination elimkind.Explosion s sP)
  `(⟦ Γ ⊢ t ⦂ tEmpty # s ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P # sP ⟧)
  : ⟦ Γ ⊢ tEmptyElim s P t ⦂ P[t ..] # sP ⟧.
Proof.
  econstructor; eauto with boundary.
  dispatch⟦@derivation_subst⟧; eauto using wf_subst_single with boundary typing.
Qed.

Lemma convTmAppCongNoBnd
   `(⟦ Γ ⊢ f ≡ f' ⦂ tPi sA A B # sB ⟧)
   `(⟦ Γ ⊢ a ≡ a' ⦂ A # sA ⟧)
   `(⟦ Γ ⊢ tApp sA A' B' f' a' ⦂ Ba # sB ⟧)
   `(⟦Γ ⊢ A ≡ A' # sA ⟧)
   `(⟦Γ ,, A # sA ⊢ B ≡ B' # sB ⟧)
   `(Ba = B[a..])
  : ⟦ Γ ⊢ tApp sA A B f a ≡ tApp sA A' B' f' a' ⦂ Ba # sB ⟧.
Proof.
  assert (h : ⟦Γ ⊢ tPi sA A B # sB⟧) by boundary.
  destruct (pi_inversion h).

  econstructor; eauto with boundary.
  subst; eapply wfTmApp; eauto with boundary.
Qed.

Lemma convTmNatElimCongNoBnd
  `(allowed_elimination elimkind.General s sP)
  `(⟦ Γ ⊢ t ≡ t' ⦂ tNat # s ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P ≡ P' # sP ⟧)
  `(⟦ Γ ⊢ hz ≡ hz' ⦂ Pzero # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ≡ hs' ⦂ Psucc # sP ⟧)
  `(⟦ Γ ⊢ tNatElim s P' hz' hs' t' ⦂ Pt # sP ⟧)
  `(Pt = P[t ..])
  `(Pzero = P[tZero ..])
  `(Psucc = P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ])
  : ⟦ Γ ⊢ tNatElim s P hz hs t ≡ tNatElim s P' hz' hs' t' ⦂ Pt # sP ⟧.
Proof.
  econstructor; eauto with boundary.
  subst; eapply wfTmNatElim; eauto with boundary.
Qed.

Lemma convTmEmptyElimCongNoBnd
  `(allowed_elimination elimkind.Explosion s sP)
  `(⟦ Γ ⊢ t ≡ t' ⦂ tEmpty # s ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P ≡ P' # sP ⟧)
  `(⟦ Γ ⊢ tEmptyElim s P' t' ⦂ Pt # sP ⟧)
  `(Pt = P[t ..])
  : ⟦ Γ ⊢ tEmptyElim s P t ≡ tEmptyElim s P' t' ⦂ Pt # sP ⟧.
Proof.
  econstructor; eauto with typing boundary.
  subst; eapply wfTmEmptyelim; boundary.
Qed.

Lemma wfTyIdType
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ B # s ⟧)
  : ⟦ Γ ⊢ tIdType s A B # sSProp ⟧.
Proof.
  eapply WfTyIdType; eauto with typing boundary.
Qed.

Lemma convTyIdType
  `(⟦ Γ ⊢ A ≡ A' # s ⟧)
  `(⟦ Γ ⊢ B ≡ B' # s ⟧)
  : ⟦ Γ ⊢ tIdType s A B ≡ tIdType s A' B' # sSProp ⟧.
Proof.
  eapply ConvTyIdType; eauto with typing boundary.
  eapply wfTyIdType; eauto with typing boundary.
  eapply wfTyIdType; eauto with typing boundary.
Qed.

Lemma wfTmIdTypeRefl
  `(⟦ Γ ⊢ A # s ⟧)
  : ⟦ Γ ⊢ tIdTypeRefl s A ⦂ tIdType s A A # sSProp ⟧.
Proof.
  eapply WfTmIdTypeRefl; eauto with typing boundary.
  eapply wfTyIdType; eauto with typing boundary.
Qed.

Lemma convTmIdTypeRefl
  `(⟦ Γ ⊢ A ≡ A' # s ⟧)
  : ⟦ Γ ⊢ tIdTypeRefl s A ≡ tIdTypeRefl s A' ⦂ tIdType s A A # sSProp ⟧.
Proof.
  eapply ConvTmIrrel; eauto with typing boundary.
  eapply wfTyIdType; eauto with typing boundary.
  eapply wfTmIdTypeRefl; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply wfTmIdTypeRefl; eauto with typing boundary.
  sym; eapply convTyIdType; eauto with typing boundary.
Qed.

Lemma wfTmIdType
    `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ B ⦂ tU s # sType ⟧)
  : ⟦ Γ ⊢ tIdType s A B ⦂ tU sSProp # sType ⟧.
Proof.
  constructor; tea; try boundary.
  eapply wfTyU; boundary.
Qed.

Lemma convTmIdType
    `(⟦ Γ ⊢ A ≡ A' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ B ≡ B' ⦂ tU s # sType ⟧)
  : ⟦ Γ ⊢ tIdType s A B ≡ tIdType s A' B' ⦂ tU sSProp # sType ⟧.
Proof.
  constructor ; eauto using wfTmIdType with boundary.
Qed.

Lemma wfTmCast
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ B # s ⟧)
  `(⟦ Γ ⊢ p ⦂ tIdType s A B # sSProp ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ⦂ B # s ⟧.
Proof.
  eapply WfTmCast; eauto with typing boundary.
Qed.

Lemma convTmCast
  `(⟦ Γ ⊢ A ≡ A' # s ⟧)
  `(⟦ Γ ⊢ B ≡ B' # s ⟧)
  `(⟦ Γ ⊢ p ≡ p' ⦂ tIdType s A B # sSProp ⟧)
  `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ≡ tCast s A' B' p' x' ⦂ B # s ⟧.
Proof.
  eapply ConvTmCast; eauto with typing boundary.
  eapply wfTyIdType; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply convTyIdType; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply wfTmCast; eauto with typing boundary.
  eapply wfTmConv.
  eapply wfTmCast; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply convTyIdType; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  sym; eauto with typing boundary.
Qed.

Lemma convTmCastDiag
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  `(⟦ Γ ⊢ p ⦂ tIdType s A B # sSProp ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tCast s A B p x ≡ x ⦂ B # s ⟧.
Proof.
  eapply ConvTmCastDiag; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply wfTmCast; eauto with typing boundary.
Qed.

Lemma wfTmConvert
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tConvert s A B x ⦂ B # s ⟧.
Proof.
  eapply WfTmConvert; eauto with typing boundary.
Qed.

Lemma convTmConvert
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tConvert s A B x ≡ x ⦂ B # s ⟧.
Proof.
  eapply ConvTmConvert; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply wfTmConvert; eauto with typing boundary.
Qed.

Lemma convTmConvertCong
  `(⟦ Γ ⊢ A ≡ B # s ⟧)
  `(⟦ Γ ⊢ A ≡ A' # s ⟧)
  `(⟦ Γ ⊢ B ≡ B' # s ⟧)
  `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tConvert s A B x ≡ tConvert s A' B' x' ⦂ B # s ⟧.
Proof.
  trans.
  eapply convTmConvert; eauto with typing boundary.
  sym.
  trans.
  eapply convTmConv.
  eapply convTmConvert; eauto with typing boundary.
  trans. sym. exact H0. trans. exact H. exact H1.
  eapply wfTmConv; eauto with typing boundary.
  sym; eassumption.
  sym.
  eapply convTmConv; eauto with typing boundary.
Qed.

Lemma wfTyId
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  `(⟦ Γ ⊢ y ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tId s A x y # sSProp ⟧.
Proof.
  eapply WfTyId; eauto with typing boundary.
Qed.

Lemma convTyId
  `(⟦ Γ ⊢ A ≡ A' # s ⟧)
  `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
  `(⟦ Γ ⊢ y ≡ y' ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tId s A x y ≡ tId s A' x' y' # sSProp ⟧.
Proof.
  eapply ConvTyId; eauto with typing boundary.
  eapply wfTyId; eauto with typing boundary.
  eapply wfTyId; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
Qed.

Lemma wfTmId
    `(⟦ Γ ⊢ A ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ x ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tId s A x y ⦂ tU sSProp # sType ⟧.
Proof.
  constructor; eauto using wfTyU with boundary.
Qed.

Lemma convTmId
    `(⟦ Γ ⊢ A ≡ A' ⦂ tU s # sType ⟧)
    `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
    `(⟦ Γ ⊢ y ≡ y' ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tId s A x y ≡ tId s A' x' y' ⦂ tU sSProp # sType ⟧.
Proof.
  constructor ; eauto using wfTyU, wfTmId with boundary.
  eapply wfTmId > [boundary|(eapply wfTmConv> [boundary|eapply convTyEl; tea])..].
Qed.

Lemma wfTmIdRefl
  `(⟦ Γ ⊢ A # s ⟧)
  `(⟦ Γ ⊢ x ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tIdRefl s A x ⦂ tId s A x x # sSProp ⟧.
Proof.
  eapply WfTmIdRefl; eauto with typing boundary.
  eapply wfTyId; eauto with typing boundary.
Qed.

Lemma convTmIdRefl
  `(⟦ Γ ⊢ A ≡ A' # s ⟧)
  `(⟦ Γ ⊢ x ≡ x' ⦂ A # s ⟧)
  : ⟦ Γ ⊢ tIdRefl s A x ≡ tIdRefl s A' x' ⦂ tId s A x x # sSProp ⟧.
Proof.
  eapply ConvTmIrrel; eauto with typing boundary.
  eapply wfTyId; eauto with typing boundary.
  eapply wfTmIdRefl; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  eapply wfTmIdRefl; eauto with typing boundary.
  eapply wfTmConv; eauto with typing boundary.
  sym; eapply convTyId; eauto with typing boundary.
Qed.

Lemma wfTmTransp
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ⊢ h ⦂ P[x..] # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  `(Py = P[y..])
  : ⟦Γ ⊢ tTransp s A x sP P h y p ⦂ Py # sP ⟧.
Proof.
  econstructor; eauto with typing boundary.
  subst; dispatch⟦@derivation_subst⟧; tea.
  eapply wf_subst_zero; tea.
Qed.

Lemma convTmTranspNoBnd
  `(⟦Γ ⊢ A ≡ A' # s⟧)
  `(⟦Γ ⊢ x ≡ x' ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P ≡ P' # sP⟧)
  `(⟦Γ ⊢ h ≡ h' ⦂ P[x..] # sP⟧)
  `(⟦Γ ⊢ y ≡ y' ⦂ A # s⟧)
  `(⟦Γ ⊢ p ≡ p' ⦂ tId s A x y # sSProp⟧)
  `(Py = P[y..])
  `(⟦Γ ⊢ P[x..] ≡ P'[x'..] # sP⟧)
  `(⟦Γ ⊢ P[y..] ≡ P'[y'..] # sP⟧)
  : ⟦Γ ⊢ tTransp s A x sP P h y p ≡ tTransp s A' x' sP P' h' y' p' ⦂ Py # sP ⟧.
Proof.
  assert ⟦Γ ⊢ tId s A x y ≡ tId s A' x' y' # sSProp ⟧ by now apply convTyId.
  assert ⟦ Γ ⊢ x' ⦂ A' # s ⟧ by (eapply wfTmConv; boundary).
  assert ⟦ Γ,, A' # s ⊢ P' # sP ⟧ by (dispatch⟦@chCtx⟧ > [boundary|]; now apply convctx_conv1).
  assert ⟦ Γ ⊢ h' ⦂ P' [x' ..] # sP ⟧ by (eapply wfTmConv; boundary).
  assert ⟦ Γ ⊢ y' ⦂ A' # s ⟧ by (eapply wfTmConv; boundary).
  assert ⟦ Γ ⊢ p' ⦂ tId s A' x' y' # sSProp ⟧ by (eapply wfTmConv; boundary).
  econstructor; eauto using wfTyId, convTyId, wfTmTransp with typing boundary.
  + subst; dispatch⟦@derivation_subst⟧ > [boundary| eapply wf_subst_zero; boundary].
  + eapply wfTmTransp; eauto with typing boundary.
  + eapply wfTmConv. 2: sym; subst; tea.
    eapply wfTmTransp; eauto with typing boundary.
Qed.

Lemma convTmTranspDiag
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ⊢ h ⦂ P[x..] # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  `(Py = P[y..])
  `(⟦Γ ⊢ x ≡ y ⦂ A # s⟧)
  `(⟦Γ ⊢ P[x..] ≡ P[y..] # sP⟧)
  : ⟦Γ ⊢ tTransp s A x sP P h y p ≡ h ⦂ Py # sP ⟧.
Proof.
  econstructor; eauto using wfTmTransp with typing boundary.
  subst; eapply wfTmConv; tea. 
Qed.

Lemma convTmIrrel
  `(⟦ Γ ⊢ t ⦂ A # sSProp ⟧)
  `(⟦ Γ ⊢ u ⦂ A # sSProp ⟧)
  : ⟦ Γ ⊢ t ≡ u ⦂ A # sSProp ⟧.
Proof.
  eapply ConvTmIrrel; eauto with boundary.
Qed.


Ltac2 mutable tmcstr_list () :=
  ['@wfCtxCons
  ;'@wfTmVar
  ;'@convTyRefl
  ;'@convTmRefl
  ;'@wfTyIdType
  ;'@convTyIdType
  ;'@wfTmIdType
  ;'@convTmIdType
  ;'@wfTmIdTypeRefl
  ;'@convTmIdTypeRefl
  ;'@wfTmCast
  ;'@convTmCast
  ;'@convTmCastDiag
  ;'@wfTmConvert
  ;'@convTmConvertCong
  ;'@convTmConvert
  ;'@wfTyId
  ;'@convTyId
  ;'@wfTmId
  ;'@convTmId
  ;'@wfTmIdRefl
  ;'@convTmIdRefl
  ;'@wfTmTransp
  ;'@wfTyPi
  ;'@convTyPi
  ;'@wfTyU
  ;'@wfTmPiImpredicative
  ;'@convTmPiImpredicative
  ;'@wfTmPi
  ;'@convTmPi
  ;'@wfTmNat
  ;'@wfTmEmpty
  ;'@wfTmLam
  ;'@convTmLam
  ;'@wfTmApp
  ;'@convTmBeta
  ;'@convTmEta
  ;'@wfTmZero
  ;'@wfTmSucc
  ;'@convTmSucc
  ;'@wfTmNatElim
  ;'@convTmNatElimZero
  ;'@convTmNatElimSucc
  ;'@wfTmEmptyelim
  ;'@convTmIrrel
  ;'@wfTyEl
  ;'@convTyEl
  ;'@convTySym
  ;'@convTyTrans
  ;'@convTmSym
  ;'@convTmTrans
  ;'@wfTmConv
  ;'@convTmConv ].

Ltac2 tmcstr0 () := Control.enter (fun () => eapply_list (tmcstr_list ())).

Ltac2 Abbreviation tmcstr := tmcstr0 ().

Hint Resolve wfTmNat wfTmEmpty wfTmZero wfTmSucc : typing.

End BasicIntroductions.



Reserved Notation "⟦ Γ ⊢s σ ≡ σ' ⦂ Δ ⟧".


Inductive conv_subst Γ : subst -> subst -> context -> Type :=
| conv_subst_nil `(⟦⊢Γ⟧)
  : `{⟦ Γ ⊢s σ ≡ σ' ⦂ ε ⟧}
| conv_subst_cons
  `(⟦ Γ ⊢s scomp sshift σ ≡ scomp sshift σ' ⦂ Δ ⟧)
  `(⟦ Γ ⊢ σ 0 ≡ σ' 0 ⦂ A[ scomp sshift σ ] # s ⟧)
  : ⟦ Γ ⊢s σ ≡ σ' ⦂ Δ ,, A # s ⟧
where "⟦ Γ ⊢s σ ≡ σ' ⦂ Δ ⟧" := (conv_subst Γ σ σ' Δ).
Derive Signature for conv_subst.

Lemma conv_subst_pointwise `(h : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) :
  forall `(τ =₁ σ) `(τ' =₁ σ'), ⟦Γ ⊢s τ ≡ τ' ⦂ Δ⟧.
Proof.
  induction h; constructor; eauto.
  - eapply IHh; now rewrite ?H, ?H1.
  - now rewrite 2!H,H1.
Qed.

Lemma conv_subst_boundary_ctx `(h : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) : ⟦⊢ Γ ⟧.
Proof. induction h; eauto. Qed.

Hint Resolve conv_subst_boundary_ctx : boundary.

Lemma in_ctx_conv_subst `(x : in_ctx Δ n A) :
  forall `(h : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧), ⟦Γ ⊢ σ n ≡ σ' n ⦂ A[σ] # s ⟧.
Proof.
  induction x; intros.
  - dependent destruction h; dispatch⟦@meta_conv⟧ > [eassumption| now rasimpl].
  - dependent destruction h.
    dispatch⟦@meta_conv⟧ > [ eapply (IHx _ _ _ h) | now rasimpl ].
Qed.

Lemma conv_subst_scons
  `(⟦ Δ ⊢ a ≡ a' ⦂ A[σ] # s ⟧)
  `(⟦ Δ ⊢s σ ≡ σ' ⦂ Γ ⟧)
  : ⟦ Δ ⊢s a .: σ ≡ a' .: σ' ⦂ Γ ,, A # s ⟧.
Proof.
  econstructor; assumption.
Qed.

Lemma conv_subst_srcomp `(h : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) `(⟦⊢ Γ'⟧) `(Γ' ⊢ren ρ ⦂ Γ) :
  ⟦Γ' ⊢s srcomp σ ρ ≡ srcomp σ' ρ ⦂ Δ⟧.
Proof.
  induction h; constructor; eauto with typing.
  unfold srcomp at 1.
  dispatch⟦@meta_conv⟧.
  1: dispatch⟦@ren_decl⟧; eauto using wf_ren.rshift_wf with typing.
  now rasimpl.
Qed.

Lemma conv_subst_wk `(h : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) `(hA : ⟦Γ ⊢ A # s⟧) :
  ⟦Γ,,A # s ⊢s srcomp σ rshift ≡ srcomp σ' rshift ⦂ Δ⟧.
Proof.
  eapply conv_subst_srcomp; eauto with typing typeclass_instances.
Qed.

Lemma conv_subst_boundary_l `(⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) : `(⟦Γ ⊢s σ ⦂ Δ⟧).
Proof.
  induction H; constructor; eauto with boundary.
Qed.

Hint Resolve conv_subst_boundary_l : boundary.

Import BasicIntroductions.

Lemma conv_subst_refl `(⟦Γ ⊢s σ ⦂ Δ⟧) : ⟦Γ ⊢s σ ≡ σ ⦂ Δ⟧.
Proof.
  induction H; constructor; eauto using convTmRefl.
Qed.

Lemma conv_subst_lrefl `(⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) : `(⟦Γ ⊢s σ ≡ σ ⦂ Δ⟧).
Proof.
  eapply conv_subst_refl, conv_subst_boundary_l; eassumption.
Qed.

(* The right boundary requires stability of wfTy by conv_subst *)
(* Luckily I don't seem to need it right now *)
(* Lemma conv_subst_boundary `(⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) : `(⟦Γ ⊢s σ ⦂ Δ⟧) × `(⟦Γ ⊢s σ' ⦂ Δ⟧).
Proof.
  induction H; split; constructor; destruct_hyps (); eauto with boundary.
Admitted. *)

Lemma conv_subst_up_subst `(⟦⊢ Γ⟧) `(hσσ' : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) `(hA : ⟦Δ ⊢ A # s⟧) :
  ⟦Γ,, A[σ] # s ⊢s up_subst σ ≡ up_subst σ' ⦂ Δ,, A # s⟧.
Proof.
  pose (conv_subst_boundary_l hσσ').
  assert ⟦Γ ⊢ A[σ] # s ⟧ by (dispatch⟦ @derivation_subst ⟧; eassumption).
  constructor; try rasimpl.
  - eapply conv_subst_pointwise.
    1: eapply conv_subst_wk; eassumption.
    all: now (try rasimpl).
  - eapply convTmRefl.
    dispatch⟦@meta_conv⟧ > [eapply wfTmRel|].
    2: econstructor.
    2: now rasimpl.
    eauto with typing.
Qed.

Lemma conv_subst_up_subst_cst_ty `(⟦⊢ Γ⟧) `(hσσ' : ⟦Γ ⊢s σ ≡ σ' ⦂ Δ⟧) `(hA : ⟦Δ ⊢ A # s⟧) :
  A[σ] = A -> ⟦Γ,, A # s ⊢s up_subst σ ≡ up_subst σ' ⦂ Δ,, A # s⟧.
Proof.
  intros eqA; rewrite <-eqA at 1; now apply conv_subst_up_subst.
Qed.

Definition conv_subst_judgement j (Γ : context) (σ σ' : subst) : Type
  :=
  match j with
  | ⊢ Δ => unit (* ⊢ Γ *)
  | Δ ⊢ A # s => ⟦ Γ ⊢ A[σ] ≡ A[σ'] # s ⟧
  | Δ ⊢ A ≡ B # s => unit (* Γ ⊢ A[σ] ≡ B[σ] *)
  | Δ ⊢ t ⦂ A # s => ⟦Γ ⊢ t[σ] ≡ t[σ'] ⦂ A[σ] # s ⟧
  | Δ ⊢ t ≡ u ⦂ A # s => unit (* Γ ⊢ t[σ] ≡ u[σ] ⦂ A[σ] *)
  end %decl_j.

Local Ltac2 replace_with (lhs: constr) (rhs: constr) :=
  ltac1:(lhs rhs |- replace lhs with rhs) (Ltac1.of_constr lhs) (Ltac1.of_constr rhs).
Ltac2 Notation "replace" lhs(open_constr) "with" rhs(open_constr) := replace_with lhs rhs.

(* Ad hoc automation for derivation_conv_subst below *)
Local Ltac2 replace_motive () :=
  lazy_match! goal with
  | [|- ⟦ ?g ⊢ _ ≡ _ # _ ⟧] =>
    let hg := Fresh.in_goal @g in set ($hg:=$g) ;
    lazy_match! goal with
    | [ _ : ⟦ _ ⊢s ?_σ ≡ ?σ' ⦂ _ ⟧ |- context c [?_σ]] =>
      lazy_match! Pattern.instantiate c σ' with
      | ⟦ _ ⊢ ?p ≡ ?p' # _ ⟧ =>
        replace_with p' p ; subst $hg
      end
    end
  end.


Lemma derivation_conv_subst `(⟦ j ⟧) :
  forall `(⟦ Γ ⊢s σ ≡ σ' ⦂ ctx_of_judgement j ⟧),
  conv_subst_judgement j Γ σ σ'.
Proof.
  induction H; intros; lazy [ctx_of_judgement conv_subst_judgement] in *.
  all: cbn -[up_subst]; try (now constructor).
  1: eapply in_ctx_conv_subst; eassumption.
  4: tmcstr;  eauto 9 using wfTyEl, conv_subst_up_subst with typing boundary.
  all: try (solve [ tmcstr; eauto with typing boundary ]).
  1-3: tmcstr; eauto 7 using conv_subst_up_subst with typing boundary.
  - eapply convTmAppCongNoBnd; eauto.
    3: fold (substitute); subst; now rasimpl.
    2: eauto using conv_subst_up_subst with typing boundary.
    eapply wfTmConv > [| eapply convTySym].
    1: eapply wfTmApp; eapply wfTmConv; eauto with boundary.
    (* Should be an inductive hypothesis associated to a
      premise Γ ⊢ tPi A B *)
    1: eapply convTyPi; fold substitute; eauto 7 using conv_subst_up_subst with typing boundary.
    replace_motive () > [eauto | subst; now rasimpl].
  - eapply convTmNatElimCongNoBnd; eauto 9 using conv_subst_up_subst_cst_ty, conv_subst_up_subst with typing boundary.
    2-4: subst; now rasimpl.
    eapply wfTmConv > [eapply wfTmNatElim| eapply convTySym].
    1-3: eauto using conv_subst_up_subst_cst_ty with boundary.
    + eapply wfTmConv > [eauto with boundary|].
      replace_motive () > [eauto | subst; now rasimpl].
    + eapply (conv1_decl (j:=@WfTm (_,,_ # _) _ _ _)).
      2: eauto using conv_subst_up_subst_cst_ty with typing boundary.
      eapply wfTmConv >
        [eauto 9 using conv_subst_up_subst_cst_ty, conv_subst_up_subst with typing boundary|].
      replace_motive () > [
        eauto 9 using conv_subst_up_subst_cst_ty, conv_subst_up_subst with typing boundary
        | subst; now rasimpl].
    + replace_motive () > [eauto | subst; now rasimpl].
  - eapply convTmEmptyElimCongNoBnd; eauto 9 using conv_subst_up_subst_cst_ty, conv_subst_up_subst with typing boundary.
    2: subst ; now rasimpl.
    eapply wfTmConv > [eapply wfTmEmptyelim| eapply convTySym].
    1-3: eauto using conv_subst_up_subst_cst_ty with boundary.
    replace_motive () > [eauto | subst; now rasimpl].
  - trans > [|sym].
    + apply convTmConvert; eauto with boundary.
      apply (derivation_subst H2); eauto with boundary.
    + trans.
      eapply convTmConv; eauto with boundary.
      eapply convTmConvert; eauto with boundary.
      * trans > [sym; eauto with boundary| trans > [|eauto with boundary]].
        apply (derivation_subst H2); eauto with boundary.
      * eapply wfTmConv; eauto with boundary.
      * sym; eauto with boundary.
      * sym; eauto with boundary.
        eapply convTmConv; eauto with boundary.
        apply (derivation_subst H2); eauto with boundary.
  - eapply convTmTranspNoBnd; eauto using conv_subst_up_subst with typing boundary.
    all: subst; rasimpl; eauto.
    2,3: applyFromCtx; eapply conv_subst_scons; tea; eauto.
    dispatch⟦@meta_conv⟧ > [now applyFromCtx| now rasimpl].
  - eapply convTmConv > [eauto|].
    dispatch⟦@derivation_subst⟧; eauto with boundary.
Qed.

Lemma tyconv_conv_subst `(⟦Γ ⊢ A ≡ A' # s⟧) `(⟦Δ ⊢s σ ≡ σ' ⦂ Γ⟧) :
  ⟦Δ ⊢ A[σ] ≡ A'[σ'] # s⟧.
Proof.
  eapply convTyTrans.
  - dispatch⟦@derivation_subst⟧ > [eassumption| boundary].
  - eapply (derivation_conv_subst (j:=WfTy)); eauto.
    boundary.
Qed.

Lemma tmconv_conv_subst `(⟦Γ ⊢ t ≡ t' ⦂ A # s⟧) `(⟦Δ ⊢s σ ≡ σ' ⦂ Γ⟧) :
  ⟦Δ ⊢ t[σ] ≡ t'[σ'] ⦂ A[σ] # s⟧.
Proof.
  eapply convTmTrans.
  - dispatch⟦@derivation_subst⟧ > [eassumption| boundary].
  - eapply (derivation_conv_subst (j:=WfTm)); eauto.
    boundary.
Qed.

Lemma conv_subst_zero `(⟦Γ ⊢ a ≡ a' ⦂ A # s⟧) : ⟦ Γ ⊢s a .. ≡ a' .. ⦂ Γ,, A#s⟧.
Proof.
  econstructor > [| cbn ; now rasimpl].
  eapply conv_subst_refl, wf_subst_id; boundary.
Qed.

Lemma tyconv_conv_subst_single `(⟦Γ ,, A # s ⊢ B ≡ B' # s'⟧) `(⟦Γ ⊢ a ≡ a' ⦂ A # s⟧) :
  ⟦Γ ⊢ B[a..] ≡ B'[a'..] # s'⟧.
Proof.
  eapply tyconv_conv_subst; tea.
  now apply conv_subst_zero.
Qed.

End Substitution.

Module Introductions.

Export Renaming.
Export Substitution.
Export BasicIntroductions.


Lemma convTmAppCong `(⟦Γ ⊢ A ≡ A' # sA⟧) `(⟦Γ ,, A # sA ⊢ B ≡ B' # sB⟧)`(⟦ Γ ⊢ f ≡ f' ⦂ tPi sA A B # sB ⟧) `(⟦ Γ ⊢ a ≡ a' ⦂ A # sA ⟧)
  : ⟦ Γ ⊢ tApp sA A B f a ≡ tApp sA A' B' f' a' ⦂ B[a ..] # sB ⟧.
Proof.
  assert (h : ⟦Γ ⊢ tPi sA A B # sB ⟧) by boundary.
  destruct (pi_inversion h).

  eapply convTmAppCongNoBnd; eauto.
  eapply wfTmConv > [| eapply convTySym].
  1: tmcstr; eauto with boundary.
  3: eapply tyconv_conv_subst; eauto using conv_subst_zero.
  + eapply wfTmConv > [boundary| now tmcstr].
  + eapply wfTmConv  ; eauto with boundary.
Qed.

Lemma convTmNatElimCong
  `(allowed_elimination elimkind.General s sP)
  `(⟦ Γ ⊢ t ≡ t' ⦂ tNat # s ⟧)
  `(⟦ Γ ,, tNat # s ⊢ P ≡ P' # sP ⟧)
  `(⟦ Γ ⊢ hz ≡ hz' ⦂ P[tZero ..] # sP ⟧)
  `(⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ≡ hs' ⦂ P[ tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid ] # sP ⟧)
  : ⟦ Γ ⊢ tNatElim s P hz hs t ≡ tNatElim s P' hz' hs' t' ⦂ P[t ..] # sP ⟧.
Proof.
  eapply convTmNatElimCongNoBnd; eauto with boundary.
  eapply wfTmConv > [| eapply convTySym].
  - tmcstr; eauto with boundary; eapply wfTmConv.
    + eauto with boundary.
    + dispatch⟦@derivation_subst⟧; eauto using wf_subst_single, wfTmZero with boundary.
    + eapply (conv1_decl (j:=WfTm (Γ:=_,,_ # _))); eauto with boundary.
    + eapply (conv1_decl (j:=ConvTy (Γ:=_,,_ # _))); eauto with boundary.
      dispatch⟦@derivation_subst⟧; eauto.
      eapply wf_subst_cons.
      * eapply wf_subst_ren > [eauto with boundary typing|..].
        typeclasses eauto.
      * cbn; eapply wfTmSucc, wfTmVar.
        1: eauto with typing boundary.
        typeclasses eauto.
  - eapply convTyTrans.
    + dispatch⟦@derivation_subst⟧ > [eassumption|].
      eapply wf_subst_single; boundary.
    + eapply (derivation_conv_subst (j:=WfTy)) > [boundary|].
      eauto using conv_subst_zero.
Qed.

Lemma convTmEmptyElimCong
  `(allowed_elimination elimkind.Explosion s sP)
  `(⟦ Γ ⊢ t ≡ t' ⦂ tEmpty # s ⟧)
  `(⟦ Γ ,, tEmpty # s ⊢ P ≡ P' # sP ⟧)
  : ⟦ Γ ⊢ tEmptyElim s P t ≡ tEmptyElim s P' t' ⦂ P[t ..] # sP ⟧.
Proof.
  eapply convTmEmptyElimCongNoBnd; eauto.
  eapply wfTmConv > [| eapply convTySym].
  - eapply wfTmEmptyelim; eauto with boundary.
  - eapply convTyTrans.
    + dispatch⟦@derivation_subst⟧ > [eassumption|].
      eapply wf_subst_single; boundary.
    + eapply (derivation_conv_subst (j:=WfTy)) > [boundary|].
      eauto using conv_subst_zero.
Qed.

Lemma convTmTranspCong
  `(⟦Γ ⊢ A ≡ A' # s⟧)
  `(⟦Γ ⊢ x ≡ x' ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P ≡ P' # sP⟧)
  `(⟦Γ ⊢ h ≡ h' ⦂ P[x..] # sP⟧)
  `(⟦Γ ⊢ y ≡ y' ⦂ A # s⟧)
  `(⟦Γ ⊢ p ≡ p' ⦂ tId s A x y # sSProp⟧)
  `(Py = P[y..])
  : ⟦Γ ⊢ tTransp s A x sP P h y p ≡ tTransp s A' x' sP P' h' y' p' ⦂ Py # sP ⟧.
Proof.
  eapply convTmTranspNoBnd; tea; eapply tyconv_conv_subst; tea.
  all: eapply conv_subst_zero; tea.
Qed.

Lemma exy_to_ePxy
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦ Γ ⊢ x ≡ y ⦂ A # s ⟧)
  : `(⟦ Γ ⊢ P[x..] ≡ P[y..] # sP ⟧).
Proof.
  eapply tyconv_conv_subst; eauto with typing boundary.
  eapply convTyRefl; eauto with typing boundary.
  eapply conv_subst_scons.
  rasimpl. tea.
  eapply conv_subst_refl.
  eapply wf_subst_id.
  eauto with typing boundary.
Qed.

Lemma convTmTranspDiag
  `(⟦Γ ⊢ A # s⟧)
  `(⟦Γ ⊢ x ⦂ A # s⟧)
  `(⟦Γ ,, A # s ⊢ P # sP⟧)
  `(⟦Γ ⊢ h ⦂ P[x..] # sP⟧)
  `(⟦Γ ⊢ y ⦂ A # s⟧)
  `(⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧)
  (* `(⟦Γ ⊢ x ≡ y ⦂ A # s⟧) *)
  `(⟦Γ ⊢ x ≡ y ⦂ A # s⟧)
  `(Py = P[y..])
  : ⟦Γ ⊢ tTransp s A x sP P h y p ≡ h ⦂ Py # sP ⟧.
Proof.
  eapply convTmTranspDiag ; tea.
  eapply exy_to_ePxy; tea.
Qed.


Lemma convTmEtaAlt
  `(⟦Γ ⊢ Dom ≡ Dom' # sD⟧)
  `(⟦Γ ,, Dom # sD ⊢ Cod ≡ Cod' # s⟧)
  `(⟦Γ ⊢ f ⦂ tPi sD Dom Cod # s⟧)
  `(⟦Γ ⊢ f' ⦂ tPi sD Dom' Cod' # s⟧)
  `(⟦Γ ,, Dom # sD ⊢ eta_expand sD Dom Cod f ≡ eta_expand sD Dom' Cod' f' ⦂ Cod # s⟧)
  : ⟦Γ ⊢ f ≡ f' ⦂ tPi sD Dom Cod # s ⟧.
Proof.
  assert ⟦Γ ⊢ tPi sD Dom' Cod' ≡ tPi sD Dom Cod # s⟧ as convPi by (sym; now tmcstr).
  trans > [sym|trans].
  3: eapply convTmConv; tea.
  1,3: eapply convTmEta; tea; reflexivity.
  now tmcstr.
Qed.

Ltac2 Set tmcstr_list as l := fun () =>
  List.append [ '@convTmAppCong
  ; '@convTmNatElimCong
  ; '@convTmEmptyElimCong
  ; '@convTmTranspCong
  ; '@convTmTranspDiag ] (l ()).

End Introductions.

End Props.

Export(hints) Props.

Ltac2 Set ren0constrs as tac := fun () =>
  List.append
    (List.map (fun t () => t)
      [ '(fun Γ A s => @Props.Renaming.ren_decl (Γ ⊢ A # s))
      ; '(fun Γ A B s => @Props.Renaming.ren_decl (Γ ⊢ A ≡ B # s))
      ; '(fun Γ a A s => @Props.Renaming.ren_decl (Γ ⊢ a ⦂ A # s))
      ; '(fun Γ a b A s => @Props.Renaming.ren_decl (Γ ⊢ a ≡ b ⦂ A # s))])
    (tac ()).
