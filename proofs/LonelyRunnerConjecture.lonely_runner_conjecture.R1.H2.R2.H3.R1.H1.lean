import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H1`

Proves the two components of the rational-time `UnitAddCircle` elimination and prime-multiplicity
cap step for 8-runner Lonely Runner:
1. For `t = (a : ℝ) / q` (`0 < q`), writing `a * w i = q * k + r` with `k = (a * w i) / q` and
   `r = (a * w i) % q`, the integer bounds `q ≤ 8 * r ≤ 7 * q` place `t * w i` inside
   `[k + 1 / 8, k + 7 / 8]`, yielding `dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 8` via
   `UnitAddCircle.norm_eq`.
2. Any subset of size `6` (resp. `5`, `4`) of `Fin 7` all divisible by `2` (resp. `3` or `5`, `7`)
   would yield an erased-6-tuple with even gcd (resp. a 5-tuple with gcd divisible by `3` or `5`,
   or a 4-tuple with gcd divisible by `7`), capping the four prime-divisible multiplicities at
   `5, 4, 4, 3`.
-/

namespace OMA.LonelyRunnerRationalSieveH1

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

private lemma rational_time_bridge (w : Fin 7 → ℕ) (a q : ℕ) (hq : 0 < q)
    (h : ∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ∧ 8 * ((a * w i) % q) ≤ 7 * q) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
  obtain ⟨hlo, hhi⟩ := h i
  let m : ℕ := a * w i
  let k : ℕ := m / q
  let r : ℕ := m % q
  have hdm : q * k + r = m := Nat.div_add_mod m q
  have hdm_r : (q : ℝ) * (k : ℝ) + (r : ℝ) = (a : ℝ) * (w i : ℝ) := by
    have h1 : ((q * k + r : ℕ) : ℝ) = ((a * w i : ℕ) : ℝ) := by exact_mod_cast hdm
    simpa only [Nat.cast_add, Nat.cast_mul] using h1
  have hlo_r : (q : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hlo
  have hhi_r : 8 * (r : ℝ) ≤ 7 * (q : ℝ) := by exact_mod_cast hhi
  have hx : (a : ℝ) / (q : ℝ) * (w i : ℝ) = (k : ℝ) + (r : ℝ) / (q : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    field_simp [hqne]
    linear_combination -hdm_r
  have hr1 : (1 : ℝ) / 8 ≤ (r : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hqpos]
    linarith
  have hr2 : (r : ℝ) / (q : ℝ) ≤ 1 - (1 : ℝ) / 8 := by
    have : (r : ℝ) / (q : ℝ) ≤ 7 / 8 := by
      rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 8)]
      linarith
    linarith
  have hgoal : dist ((((a : ℝ) / (q : ℝ) * (w i : ℝ)) : ℝ) : UnitAddCircle) 0 ≥ (1 : ℝ) / 8 := by
    apply unitAddCircle_dist_ge_of_Icc _ ((1 : ℝ) / 8) (k : ℤ)
    · push_cast
      linarith
    · push_cast
      linarith
  have h8 : (1 : ℝ) / ((7 + 1 : ℕ) : ℝ) = (1 : ℝ) / 8 := by norm_num
  rwa [h8]

private lemma card_filter_dvd_le_of_subset_no_dvd (w : Fin 7 → ℕ) {p s : ℕ}
    (hno : ∀ S : Finset (Fin 7), S.card = s → ¬ p ∣ S.gcd w) :
    (Finset.univ.filter fun i : Fin 7 => p ∣ w i).card ≤ s - 1 := by
  by_contra hgt
  have hle : s ≤ (Finset.univ.filter fun i : Fin 7 => p ∣ w i).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  apply hno S hScard
  refine Finset.dvd_gcd fun i hi => ?_
  exact (Finset.mem_filter.mp (hSsub hi)).2

private lemma prime_multiplicity_caps (w : Fin 7 → ℕ)
    (herase : ∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1)
    (h5 : ∀ S : Finset (Fin 7), S.card = 5 → ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ p ∣ S.gcd w)
    (h4 : ∀ S : Finset (Fin 7), S.card = 4 → ∀ p : ℕ, Nat.Prime p → 7 ≤ p → ¬ p ∣ S.gcd w) :
    (Finset.univ.filter fun i : Fin 7 => 2 ∣ w i).card ≤ 5 ∧
    (Finset.univ.filter fun i : Fin 7 => 3 ∣ w i).card ≤ 4 ∧
    (Finset.univ.filter fun i : Fin 7 => 5 ∣ w i).card ≤ 4 ∧
    (Finset.univ.filter fun i : Fin 7 => 7 ∣ w i).card ≤ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hno6 : ∀ S : Finset (Fin 7), S.card = 6 → ¬ 2 ∣ S.gcd w := by
      intro S hScard hdvd
      have hne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : (Finset.univ : Finset (Fin 7)).card ≤ S.card := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_not : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
      have hSsub : S ⊆ Finset.univ.erase i₀ := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => hi₀_not (h ▸ hx), Finset.mem_univ x⟩
      have hcard_er : (Finset.univ.erase i₀).card = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have hSeq : S = Finset.univ.erase i₀ :=
        Finset.eq_of_subset_of_card_le hSsub (by omega)
      rw [hSeq, herase i₀] at hdvd
      exact Nat.prime_two.not_dvd_one hdvd
    exact card_filter_dvd_le_of_subset_no_dvd w hno6
  · exact card_filter_dvd_le_of_subset_no_dvd w
      (fun S hS => h5 S hS 3 Nat.prime_three (by decide))
  · exact card_filter_dvd_le_of_subset_no_dvd w
      (fun S hS => h5 S hS 5 (by decide) (by decide))
  · exact card_filter_dvd_le_of_subset_no_dvd w
      (fun S hS => h4 S hS 7 (by decide) (by decide))

end OMA.LonelyRunnerRationalSieveH1

open OMA.LonelyRunnerRationalSieveH1 in
theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1.H1 :=
  ⟨rational_time_bridge, prime_multiplicity_caps⟩
