import OMAReductions.R_oeis_a389860_R1

/-!
# Reduction oeis-a389860.R1.H1.R1: multiples of four by residue modulo 8

The parent treats totient values `k` divisible by 4 whose preimages are
all divisible by 4, and asks that there are at least three of them. That
family splits into `k ≡ 0 (mod 8)` (H1) and `k ≡ 4 (mod 8)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a389860_R1_H1_R1

/-- The case `k ≡ 0 (mod 8)`. -/
def H1 : Prop := ∀ k : ℕ, 8 ∣ k → ∀ s : Finset ℕ,
  (∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) → s.Nonempty →
  (∀ t ∈ s, 4 ∣ t) → 3 ≤ s.card

/-- The case `k ≡ 4 (mod 8)`. -/
def H2 : Prop := ∀ k : ℕ, k % 8 = 4 → ∀ s : Finset ℕ,
  (∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) → s.Nonempty →
  (∀ t ∈ s, 4 ∣ t) → 3 ≤ s.card

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H1 := by
  intro h0 h4 k hk s hs hne hdiv
  have : k % 8 = 0 ∨ k % 8 = 4 := by
    have : k % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hk
    omega
  rcases this with h | h
  · exact h0 k (Nat.dvd_iff_mod_eq_zero.mpr h) s hs hne hdiv
  · exact h4 k h s hs hne hdiv

end OMA.R_oeis_a389860_R1_H1_R1
