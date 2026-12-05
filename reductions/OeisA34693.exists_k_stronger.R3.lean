import FormalConjectures.OEIS.«34693»

/-! A Chebyshev-function reduction for the least prime congruent to 1 modulo n. -/

namespace OMA.R_OeisA34693_exists_k_stronger_R3

open Finset ArithmeticFunction

private theorem bound_iff_nat_pow {n k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) < 1 + (Real.nthRoot 4 n) ^ 3 ↔ (k - 1) ^ 4 < n ^ 3 := by
  have hroot : (Real.nthRoot 4 (n : ℝ)) ^ 4 = (n : ℝ) :=
    Real.pow_nthRoot _ (Or.inl ⟨by decide, Nat.cast_nonneg n⟩)
  have hroot_nonneg : 0 ≤ Real.nthRoot 4 (n : ℝ) := by
    rw [Real.nthRoot_of_nonneg (Nat.cast_nonneg n)]
    positivity
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hpow : ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 = (n : ℝ) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hroot]
  calc
    _ ↔ ((k - 1 : ℕ) : ℝ) < (Real.nthRoot 4 n) ^ 3 := by
      rw [hsub, sub_lt_iff_lt_add, add_comm]
    _ ↔ (((k - 1 : ℕ) : ℝ) ^ 4) < ((Real.nthRoot 4 n) ^ 3) ^ 4 :=
      (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (pow_nonneg hroot_nonneg 3) (by decide)).symm
    _ ↔ _ := by rw [hpow]; norm_cast

/-- The finite range reported checked in OEIS A034693, in integer form. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 ^ 9 →
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

/-- A lower bound for the Chebyshev sum in the class 1 up to the exact cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 9 < n →
    let X := n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1
    (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
      ∑ p ∈ (range (X + 1)).filter (fun p => p % n = 1), vonMangoldt p

/-- The contribution from nonprime powers is below the Chebyshev lower bound.
The squares can be counted by roots of unity modulo n, and the higher powers
have prime base at most the cube root of the cutoff. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 9 < n →
    let X := n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1
    (∑ p ∈ ((range (X + 1)).filter (fun p => p % n = 1)).filter (fun p => ¬ p.Prime),
      vonMangoldt p) < (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OeisA34693.exists_k_stronger := by
  intro hFinite hChebyshev hPowers n hn
  have hInteger : ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
    by_cases hsmall : n ≤ 10 ^ 9
    · exact hFinite n hn hsmall
    have hlarge := Nat.lt_of_not_ge hsmall
    let X := n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1
    let S := (range (X + 1)).filter (fun p => p % n = 1)
    have hTotal : (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ∑ p ∈ S, vonMangoldt p :=
      hChebyshev n hlarge
    have hNonprime : (∑ p ∈ S.filter (fun p => ¬ p.Prime), vonMangoldt p) <
        (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := hPowers n hlarge
    have hExists : ∃ p ∈ S, p.Prime := by
      by_contra! hNone
      rw [Finset.filter_eq_self.mpr hNone] at hNonprime
      exact (not_lt_of_ge hTotal) hNonprime
    obtain ⟨p, hp, hPrime⟩ := hExists
    obtain ⟨hpRange, hpMod⟩ := Finset.mem_filter.mp hp
    have hpBound : p ≤ X := by
      have := Finset.mem_range.mp hpRange
      omega
    let k := p / n
    have hDecomp : n * k + 1 = p := by
      have h := Nat.mod_add_div p n
      rw [hpMod, add_comm] at h
      exact h
    have hkBound : k ≤ Nat.nthRoot 4 (n ^ 3 - 1) + 1 := by
      by_contra! h
      have hMul := Nat.mul_lt_mul_of_pos_left h hn
      dsimp [X] at hpBound
      omega
    have hle : k - 1 ≤ Nat.nthRoot 4 (n ^ 3 - 1) := by omega
    have hPow := (Nat.le_nthRoot_iff (by decide : (4 : ℕ) ≠ 0)).mp hle
    have hPos : 0 < n ^ 3 := pow_pos hn 3
    exact ⟨k, by omega, hDecomp ▸ hPrime⟩
  obtain ⟨k, hk, hp⟩ := hInteger
  have hkpos : 1 ≤ k := by
    by_contra! hz
    have : k = 0 := by omega
    simp [this] at hp
  exact ⟨k, (bound_iff_nat_pow hkpos).mpr hk, hp⟩

end OMA.R_OeisA34693_exists_k_stronger_R3
