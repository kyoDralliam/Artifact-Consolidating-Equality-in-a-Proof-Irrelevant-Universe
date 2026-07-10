Reserved Notation "t ⟨ ρ ⟩".
Reserved Notation "t [ ρ ]".

Reserved Notation "⊢ Γ" (at level 80).
Reserved Notation "Γ ⊢ A # s" (at level 80, A at level 40).
Reserved Notation "Γ ⊢ A ≡ B # s" (B at level 40).
Reserved Notation "Γ ⊢ t ⦂ A # s" (A at level 40).
Reserved Notation "Γ ⊢ t ≡ u ⦂ A # s" (A at level 40).

Reserved Notation "Γ ⊢ A ↝* B # s" (B at level 40).
Reserved Notation "Γ ⊢ t ↝* u ⦂ A # s" (A at level 40).
Reserved Notation "Γ ⊢⟨ l ⟩ A ↝* B # s" (at level 80, A, B at level 40).

Reserved Notation "Γ ⊢ A ~annot B # s" (B at level 40).

Reserved Notation "Γ ⊢ n ~ne n' ⦂ A" (at level 80, A at level 40).
Reserved Notation "Γ ⊢ n ~ne[ neu ] n' ⦂ A" (at level 80, A at level 40).

Reserved Notation "A ⇓" (at level 95).

Reserved Notation "t ⇓ A" (at level 95, A at level 40).

Reserved Notation "Γ ⊢ A ⇓ B # s" (at level 80, A, B at level 40).
Reserved Notation "Γ ⊢ A ⇓[ Nf ] B # s" (at level 80, A, B at level 40).

Reserved Notation "Γ ⊢ t ⇓[ nf ] u ⦂ A ≡ B # s"  (at level 80, t, A, B at level 40).
Reserved Notation "Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[ Nf ] B # s"  (at level 80, t, A, B at level 40).

Reserved Notation "⟦ j ⟧".
