import Mathlib

open scoped BigOperators

noncomputable def normalizedGap {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  let w : Fin n → ℝ := fun i => G.degree i
  exact if G.Connected then
    sInf {z | ∃ f : Fin n → ℝ,
      (∑ i, w i * f i) = 0 ∧ 0 < (∑ i, w i * (f i)^2) ∧
      z = ((∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2) /
        (∑ i, w i * (f i)^2)}
    else 0

noncomputable def normalizedPair {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  normalizedGap G + normalizedGap Gᶜ

def balancedTwoCliqueCone (s : ℕ) : SimpleGraph (Fin (2 * s + 2)) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val ≤ s ↔ j.val ≤ s))
  symm := ⟨by
    intro i j h
    rcases h with ⟨hne, hi | hj | h⟩
    · exact ⟨hne.symm, Or.inr (Or.inl hi)⟩
    · exact ⟨hne.symm, Or.inl hj⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h.symm)⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

def wishpool_target_prop : Prop :=
  ∀ s : ℕ, 1 ≤ s → (balancedTwoCliqueCone s).Connected ∧
    ∀ G : SimpleGraph (Fin (2 * s + 2)), G.Connected →
      normalizedPair (balancedTwoCliqueCone s) ≤ normalizedPair G ∧
      (normalizedPair G = normalizedPair (balancedTwoCliqueCone s) ↔
        Nonempty (G ≃g balancedTwoCliqueCone s))
