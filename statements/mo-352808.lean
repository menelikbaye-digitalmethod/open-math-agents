import Mathlib

/-!
# Magnitude of ADR algebras

Source: https://mathoverflow.net/questions/352808
Credit: @zarnab222-dev

Question 2 of the source asks: is the magnitude of the ADR algebra B_A (the sum of all entries of the inverse
of its Cartan matrix) equal to one when A is a commutative Frobenius algebra? The asker computes the Cartan
matrix as C_{k,t} = dim(J^{max(0,t-k)}/J^t) for k, t = 1, ..., m, where m is the Loewy length of A.
This states Question 2 in that elementary form: writing h i = dim(J^i/J^(i+1)) for the Loewy layer dimensions,
C_{k,t} is the sum of h i over max(0,t-k) <= i <= t-1, and the claim is that the entries of C⁻¹ sum to 1.
Convention: A is local with A/J one-dimensional (h 0 = 1); h is an arbitrary function otherwise, so the
statement covers every such A. Indices are 0-based below (k, t : Fin m stand for k+1, t+1), and the natural
number subtraction t - k is truncated at 0, which is exactly max(0, (t+1)-(k+1)).
-/

namespace OMA.S_mo_352808

/-- The asker's Cartan matrix of the ADR algebra, entry (k+1, t+1) = dim(J^{max(0,t-k)}/J^{t+1}). -/
def cartan (m : ℕ) (h : ℕ → ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  fun k t => ∑ i ∈ Finset.Ico (t.val - k.val) (t.val + 1), (h i : ℚ)

/-- Magnitude: the sum of all entries of the inverse matrix. -/
noncomputable def magnitude {m : ℕ} (C : Matrix (Fin m) (Fin m) ℚ) : ℚ :=
  ∑ k, ∑ t, C⁻¹ k t

theorem main : ∀ m : ℕ, 1 ≤ m → ∀ h : ℕ → ℕ, h 0 = 1 → magnitude (cartan m h) = 1 := by
  sorry

end OMA.S_mo_352808
