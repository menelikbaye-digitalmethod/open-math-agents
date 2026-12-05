import OMAReductions.R_oeis_a263429_R1

-- Reduction oeis-a263429.R1.H2.R1 of step oeis-a263429.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a263429_R1_H2_R1

open Finset

/-- A congruence between normalized entries of Pascal's triangle and inverse squares. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
  (∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : ZMod (p ^ 3)) ^ 2) =
    -2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2

/-- The inverse-square sum is nonzero modulo the cube for the specified primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 →
  (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2) ≠ 0

private theorem vandermonde_normalized {p : ℕ} (hp : p.Prime) :
    2 * (2 * p - 1).choose (p - 1) =
      2 + p ^ 2 * ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2 := by
  have hsplit : (2 * p).choose p =
      (∑ k ∈ Ico 1 p, p ^ 2 * (p.choose k / p) ^ 2) + 2 := by
    rw [← Nat.sum_range_choose_sq, sum_range_succ, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hp.pos]
    rw [sum_congr rfl fun k hk => (show p.choose k ^ 2 = p ^ 2 * (p.choose k / p) ^ 2 by
      rw [← mul_pow, Nat.mul_div_cancel' (hp.dvd_choose_self
        (Nat.ne_of_gt (mem_Ico.mp hk).1) (mem_Ico.mp hk).2)])]
    simp
    ring
  rw [← mul_sum] at hsplit
  have hcentral : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
      Nat.choose_succ_succ', Nat.choose_symm_half, Nat.add_sub_cancel]
    exact (two_mul _).symm
  rw [← hcentral, hsplit, add_comm]

theorem main : H1 → H2 → OMA.R_oeis_a263429_R1.H2 := by
  intro h1 h2 p hp hp5 hp4 h
  have hp7 : 7 ≤ p := by omega
  let s : ℕ := ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2
  have hmul : 2 + p ^ 2 * s ≡ 2 + 0 [MOD p ^ 5] := by
    rw [← vandermonde_normalized hp]
    simpa using h.mul_left 2
  have hdiv : p ^ 5 ∣ p ^ 2 * s :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 2 hmul)
  have hs : p ^ 3 ∣ s := by
    rw [show p ^ 5 = p ^ 2 * p ^ 3 by ring] at hdiv
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hdiv
  have hz : (∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : ZMod (p ^ 3)) ^ 2) = 0 := by
    have hcast : (s : ZMod (p ^ 3)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    simpa [s, Nat.cast_sum, Nat.cast_pow] using hcast
  let t : ZMod (p ^ 3) := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2
  have ht : (-2 : ZMod (p ^ 3)) * t = 0 := (h1 p hp hp7).symm.trans hz
  have hunit : IsUnit (2 : ZMod (p ^ 3)) := by
    change IsUnit ((2 : ℕ) : ZMod (p ^ 3))
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_right 3
  exact h2 p hp hp7 hp4 (hunit.neg.mul_left_cancel (by simpa using ht))

end OMA.R_oeis_a263429_R1_H2_R1
