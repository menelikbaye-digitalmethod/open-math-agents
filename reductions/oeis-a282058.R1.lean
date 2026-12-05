import OMAStatements.S_oeis_a282058

/-!
# Reduction of A282058 (the known terms are terms)

Every known term is at most `1029`, so a representation `k(k+1)/2` has `k < 46`, and a
representation `k(k+1)/2 + (2i+1)^2 + (2j+1)^2` has `k < 46` and `i, j < 16`. Two finite checks
show that no known term is triangular or a triangular number plus two odd squares. So the
direction `n ∈ known → …` holds. What is left is that there are no other terms, split by
parity.
-/

namespace OMA.R_oeis_a282058_R1

open OMA.S_oeis_a282058

/-- Odd non-terms of the known list are triangular or a triangular number plus two odd squares. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ IsTri n → ¬ IsTriPlusTwoOddSq n → n ∈ known

/-- Even non-terms of the known list are triangular or a triangular number plus two odd
squares. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Even n → ¬ IsTri n → ¬ IsTriPlusTwoOddSq n → n ∈ known

theorem known_le : ∀ n ∈ known, n ≤ 1029 := by decide +kernel

theorem chk_tri : ∀ k < 46, k * (k + 1) / 2 ∉ known := by decide +kernel

theorem chk_sq : ∀ k < 46, ∀ i < 16, ∀ j < 16,
    k * (k + 1) / 2 + (2 * i + 1) ^ 2 + (2 * j + 1) ^ 2 ∉ known := by decide +kernel

theorem k_lt (k n : ℕ) (hn : n ≤ 1029) (h : k * (k + 1) / 2 ≤ n) : k < 46 := by
  by_contra hk; push Not at hk
  have : 46 * 47 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
  omega

theorem i_lt (i n : ℕ) (hn : n ≤ 1029) (h : (2 * i + 1) ^ 2 ≤ n) : i < 16 := by
  by_contra hi; push Not at hi
  have : 33 ^ 2 ≤ (2 * i + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282058.main := by
  intro h1 h2 n hn
  constructor
  · rintro ⟨ht, hs⟩
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n hn he ht hs
    · exact h1 n hn ho ht hs
  · intro hk
    have hle := known_le n hk
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      exact chk_tri k (k_lt k _ hle le_rfl) hk
    · rintro ⟨k, i, j, rfl⟩
      exact chk_sq k (k_lt k _ hle (by omega)) i (i_lt i _ hle (by omega))
        j (i_lt j _ hle (by omega)) hk

end OMA.R_oeis_a282058_R1
