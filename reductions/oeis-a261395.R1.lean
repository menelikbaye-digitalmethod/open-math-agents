import OMAStatements.S_oeis_a261395
import Mathlib

/-!
Use a fixed integer ratio to produce the geometric progression. The three
ordinary prime-value forms have no local obstruction. The two analytic
inputs are a prime-tuple existence bound for these linear forms and a
separate weighted bound for primality of all three prime-counting ranks.
-/

namespace OMA.R_oeis_a261395_R1

open Filter Finset OMA.S_oeis_a261395

private theorem admissible (d : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, ∀ j : Fin 3, ¬ (p : ℤ) ∣ ((6 * d.natAbs + 1 : ℕ) : ℤ) ^ (j : ℕ) * t - d := by
  by_cases hd : (p : ℤ) ∣ d
  · refine ⟨1, fun j hj => ?_⟩
    have hdiv : (p : ℤ) ∣ ((6 * d.natAbs + 1 : ℕ) : ℤ) ^ (j : ℕ) := by
      simpa [sub_add_cancel] using dvd_add hj hd
    have hratio := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdiv
    have habs : (p : ℤ) ∣ (d.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact (dvd_abs _ _).mpr hd
    have hmul : (p : ℤ) ∣ 6 * (d.natAbs : ℤ) := dvd_mul_of_dvd_right habs 6
    have hone : (p : ℤ) ∣ 1 := by
      have he : ((6 * d.natAbs + 1 : ℕ) : ℤ) - 6 * (d.natAbs : ℤ) = 1 := by
        push_cast
        ring
      exact he ▸ dvd_sub hratio hmul
    exact hp.not_dvd_one (by exact_mod_cast hone)
  · exact ⟨0, fun j hj => hd (by simpa using hj)⟩

private theorem shifted_of_primeCounting (d : ℤ) {m : ℕ} (hm : m.Prime) :
    shiftedPrime d (Nat.primeCounting m) = (m : ℤ) + d := by
  unfold shiftedPrime Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ_eq_succ_count hm, Nat.add_sub_cancel, Nat.nth_count hm]

/-- A dyadic prime-tuple bound for the three locally admissible linear forms. -/
def H1 : Prop := by
  classical
  exact ∀ (d : ℤ) (b : ℕ), d ≠ 0 → 1 < b →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ,
      ∀ j : Fin 3, ¬ (p : ℤ) ∣ (b : ℤ) ^ (j : ℕ) * t - d) →
    ∀ᶠ X : ℕ in atTop, 0 < ((Ico X (2 * X)).filter (fun t : ℕ =>
      ∀ j : Fin 3, ((b : ℤ) ^ (j : ℕ) * (t : ℤ) - d).toNat.Prime)).card

/-- A lower bound for the product of prime-rank weights on the ordinary prime tuples. -/
def H2 : Prop := by
  classical
  exact ∀ d : ℤ, d ≠ 0 →
    let b := 6 * d.natAbs + 1
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      let f (t : ℕ) (j : Fin 3) := ((b : ℤ) ^ (j : ℕ) * (t : ℤ) - d).toNat
      let A := (Ico X (2 * X)).filter (fun t => ∀ j : Fin 3, (f t j).Prime)
      c * (A.card : ℝ) ≤ ∑ t ∈ A, ∏ j : Fin 3,
        if (Nat.primeCounting (f t j)).Prime then Real.log (Nat.primeCounting (f t j)) else 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261395.main := by
  classical
  intro hTuples hRanks d hd hFinite
  let b := 6 * d.natAbs + 1
  have hAbs : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hb : 1 < b := by dsimp [b]; omega
  have hLoc := hTuples d b hd hb (admissible d)
  obtain ⟨c, hc, hWt⟩ := hRanks d hd
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hLoc.and hWt)
  obtain ⟨B, hB⟩ := (hFinite.image (fun t : ℕ × ℕ × ℕ => shiftedPrime d t.1)).bddAbove
  let X := max M (max (B + 1).toNat 1)
  obtain ⟨hPos, hWeighted⟩ := hM X (le_max_left _ _)
  let f (t : ℕ) (j : Fin 3) := ((b : ℤ) ^ (j : ℕ) * (t : ℤ) - d).toNat
  let A := (Ico X (2 * X)).filter (fun t => ∀ j : Fin 3, (f t j).Prime)
  change 0 < A.card at hPos
  change c * (A.card : ℝ) ≤ ∑ t ∈ A, ∏ j : Fin 3,
    if (Nat.primeCounting (f t j)).Prime then Real.log (Nat.primeCounting (f t j)) else 0
    at hWeighted
  have hSome : ∃ t ∈ A, ∀ j : Fin 3, (Nat.primeCounting (f t j)).Prime := by
    by_contra! hNo
    have hZ : (∑ t ∈ A, ∏ j : Fin 3,
        if (Nat.primeCounting (f t j)).Prime then Real.log (Nat.primeCounting (f t j)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      obtain ⟨j, hj⟩ := hNo t ht
      exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)
    rw [hZ] at hWeighted
    exact (not_le_of_gt (mul_pos hc (by exact_mod_cast hPos))) hWeighted
  obtain ⟨t, ht, hPrimeRank⟩ := hSome
  obtain ⟨htI, hPrimeVal⟩ := mem_filter.mp ht
  have htX : X ≤ t := (mem_Ico.mp htI).1
  have ht1 : 1 ≤ t := by dsimp [X] at htX; omega
  let i (j : Fin 3) := Nat.primeCounting (f t j)
  have hVal (j : Fin 3) : shiftedPrime d (i j) = (b : ℤ) ^ (j : ℕ) * (t : ℤ) := by
    rw [shifted_of_primeCounting d (hPrimeVal j)]
    have hnonneg : 0 ≤ (b : ℤ) ^ (j : ℕ) * (t : ℤ) - d := by
      by_contra! hn
      have hz : f t j = 0 := by dsimp [f]; omega
      exact (hPrimeVal j).ne_zero hz
    dsimp [f]
    rw [Int.toNat_of_nonneg hnonneg, sub_add_cancel]
  have hbZ : 1 < (b : ℤ) := by exact_mod_cast hb
  have htZ : 0 < (t : ℤ) := by omega
  have h01 : shiftedPrime d (i 0) < shiftedPrime d (i 1) := by
    rw [hVal 0, hVal 1]
    norm_num
    nlinarith
  have h12 : shiftedPrime d (i 1) < shiftedPrime d (i 2) := by
    rw [hVal 1, hVal 2]
    norm_num
    have hbt : 0 < (b : ℤ) * (t : ℤ) := mul_pos (by omega) htZ
    nlinarith
  have hSolution : isSolution d (i 1, i 0, i 2) := by
    refine ⟨hPrimeRank 1, hPrimeRank 0, hPrimeRank 2, ?_, ?_, ?_, ?_⟩
    · exact fun h => h01.ne (congrArg (shiftedPrime d) h.symm)
    · exact fun h => h12.ne (congrArg (shiftedPrime d) h)
    · exact fun h => (h01.trans h12).ne (congrArg (shiftedPrime d) h)
    · rw [hVal 1, hVal 0, hVal 2]
      norm_num <;> ring
  have hLe : shiftedPrime d (i 1) ≤ B := hB ⟨(i 1, i 0, i 2), hSolution, rfl⟩
  have hLarge : B < (t : ℤ) := by dsimp [X] at htX; omega
  have hFirst : shiftedPrime d (i 0) = (t : ℤ) := by simpa using hVal 0
  exact (not_lt_of_ge hLe) ((hLarge.trans_eq hFirst.symm).trans h01)

end OMA.R_oeis_a261395_R1
