import OMAStatements.S_oeis_a185046
import Mathlib

-- Reduction oeis-a185046.R2 of A185046: Smallest prime p such that 2n+1 = p^3 - 2q for some odd prime q, or 0 if no such prime exists.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.


namespace OMA.R_oeis_a185046_R2

open Polynomial

/-- The values at `t=0` and `t=-1` are `1` and `-1` for the linear factor,
and consecutive integers for the cubic factor. -/
private theorem paired_polynomials_admissible (m : ℤ) : ∀ ell : ℕ, ell.Prime →
    ∃ t : ℤ, (¬ (ell : ℤ) ∣ 2 * t + 1) ∧
      (¬ (ell : ℤ) ∣ 4 * t ^ 3 + 6 * t ^ 2 + 3 * t + (1 - m) / 2) := by
  intro ell hp
  let c : ℤ := (1 - m) / 2
  have hone : ¬ (ell : ℤ) ∣ (1 : ℤ) := by
    intro hd
    have hn : ell ∣ 1 := by exact_mod_cast hd
    exact hp.ne_one (Nat.dvd_one.mp hn)
  by_cases hc : (ell : ℤ) ∣ c
  · refine ⟨-1, ?_, ?_⟩
    · norm_num only [show (2 : ℤ) * (-1) + 1 = -1 by decide, dvd_neg]
      exact hone
    · change ¬ (ell : ℤ) ∣ 4 * (-1 : ℤ) ^ 3 + 6 * (-1 : ℤ) ^ 2 + 3 * (-1) + c
      rw [show (4 : ℤ) * (-1) ^ 3 + 6 * (-1) ^ 2 + 3 * (-1) + c = c - 1 by ring]
      intro h
      apply hone
      have hd := dvd_sub hc h
      rwa [show c - (c - 1) = 1 by ring] at hd
  · refine ⟨0, by simpa using hone, ?_⟩
    simpa only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
      using hc

/-- For odd `m`, the displayed cubic is exactly half the difference of
`(2*t+1)^3` and `m`. -/
private theorem paired_polynomial_identity {m : ℤ} (hm : m % 2 = 1) (t : ℤ) :
    m + 2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t + (1 - m) / 2) = (2 * t + 1) ^ 3 := by
  have hconstant : m + 2 * ((1 - m) / 2) = 1 := by omega
  linear_combination hconstant

/-- Finite range verified computationally by sieving the entire relevant
interval of q for each successive prime p. -/
def H1 : Prop := ∀ m : ℕ, m ≤ 5000001 → Odd m → (¬ ∃ c : ℕ, m = c ^ 3) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3

/-- Schinzel's prime-values assertion for a fixed linear polynomial and an
irreducible cubic with positive leading coefficient. -/
def H2 : Prop := ∀ f : Polynomial ℤ, f.natDegree = 3 → 0 < f.leadingCoeff →
  Irreducible (f.map (Int.castRingHom ℚ)) →
  (∀ ell : ℕ, ell.Prime → ∃ t : ℤ, (¬ (ell : ℤ) ∣ 2 * t + 1) ∧
    (¬ (ell : ℤ) ∣ f.eval t)) →
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (2 * t + 1).Prime ∧ (f.eval (t : ℤ)).toNat.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185046.main := by
  intro h1 h2 m hm hcube
  by_cases hsmall : m ≤ 5000001
  · exact h1 m hsmall hm hcube
  let c : ℤ := (1 - (m : ℤ)) / 2
  let f : Polynomial ℤ := C 4 * X ^ 3 + C 6 * X ^ 2 + C 3 * X + C c
  have hm2 : (m : ℤ) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hc : 2 * c = 1 - (m : ℤ) := by dsimp [c]; omega
  have hdeg : f.natDegree = 3 := natDegree_cubic (by decide : (4 : ℤ) ≠ 0)
  have hcoeff : 0 < f.leadingCoeff := by
    rw [show f.leadingCoeff = 4 from leadingCoeff_cubic (by decide : (4 : ℤ) ≠ 0)]
    decide
  have hdegQ : (f.map (Int.castRingHom ℚ)).natDegree = 3 :=
    (natDegree_map_eq_of_injective Int.cast_injective f).trans hdeg
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdegQ]; decide)
    intro z hz
    have hz' : 4 * z ^ 3 + 6 * z ^ 2 + 3 * z + (c : ℚ) = 0 := by
      simpa [f, IsRoot] using hz
    have hcQ : 2 * (c : ℚ) = 1 - (m : ℚ) := by exact_mod_cast hc
    have hroot : (2 * z + 1) ^ 3 = (m : ℚ) := by linear_combination 2 * hz' - hcQ
    apply hcube
    refine ⟨(2 * z + 1).num.natAbs, ?_⟩
    have hnum : (2 * z + 1).num ^ 3 = (m : ℤ) := by
      simpa only [Rat.num_pow, Rat.num_natCast] using congrArg Rat.num hroot
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using (congrArg Int.natAbs hnum).symm
  have hlocal : ∀ ell : ℕ, ell.Prime → ∃ t : ℤ, (¬ (ell : ℤ) ∣ 2 * t + 1) ∧
      (¬ (ell : ℤ) ∣ f.eval t) := by
    simpa [f, c] using paired_polynomials_admissible (m : ℤ)
  obtain ⟨t, ht, hp, hq⟩ := h2 f hdeg hcoeff hirr hlocal m
  have hrepr : (m : ℤ) + 2 * f.eval (t : ℤ) = (2 * (t : ℤ) + 1) ^ 3 := by
    simpa [f, c] using paired_polynomial_identity hm2 (t : ℤ)
  have hbound : m < (2 * t + 1) ^ 3 := (by omega : m < 2 * t + 1).trans_le
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have hboundZ : (m : ℤ) < (2 * (t : ℤ) + 1) ^ 3 := by exact_mod_cast hbound
  have hnonneg : 0 ≤ f.eval (t : ℤ) := by omega
  refine ⟨2 * t + 1, (f.eval (t : ℤ)).toNat, hp, hq, ?_⟩
  have hfinal : (m : ℤ) + 2 * ((f.eval (t : ℤ)).toNat : ℤ) =
      (2 * (t : ℤ) + 1) ^ 3 := by rwa [Int.toNat_of_nonneg hnonneg]
  exact_mod_cast hfinal

end OMA.R_oeis_a185046_R2
