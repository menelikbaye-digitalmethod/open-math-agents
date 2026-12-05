import OMAStatements.S_mo_499148
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_499148
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_499148.main := by
  classical
  intro n E hE
  let I := Fin (n + 1) × Fin (n + 1)
  let m := (n + 1) * (n + 1)
  let p₀ : I := (0, 0)
  have hc : (Finset.univ : Finset I).card = m := by simp [I, m]
  have hm : 0 < m := by dsimp [m]; positivity
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have herase : ((Finset.univ : Finset I).erase p₀).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hc]
  have hbound (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : (nearZero A).card ≤ m := by
    rw [← hc]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hfull (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : (nearZero A).card = m) :
      squareSum A < (m : ℝ) := by
    have hset : nearZero A = (Finset.univ : Finset I) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hA, hc])
    have hsmall (p : I) : A p.1 p.2 ^ 2 < 1 := by
      have hp : p ∈ nearZero A := hset.symm ▸ Finset.mem_univ p
      exact (sq_lt_one_iff_abs_lt_one _).mpr (Finset.mem_filter.mp hp).2.2
    have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset I))
      (g := fun _ => (1 : ℝ)) (fun p _ => (hsmall p).le) ⟨p₀, Finset.mem_univ _, hsmall p₀⟩
    simpa [squareSum, hc] using hs
  change (∀ A, squareSum A = E → (nearZero A).card ≤ maxCount (n+1) E) ∧ _
  by_cases hzero : E = 0
  · subst E
    simp only [maxCount]
    refine ⟨?_, ⟨0, fun _ _ => le_rfl, by simp [squareSum], by simp [nearZero]⟩⟩
    intro A hA
    change (∑ p : I, A p.1 p.2 ^ 2) = 0 at hA
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset I)) (f := fun p => A p.1 p.2 ^ 2)
      (fun p _ => sq_nonneg (A p.1 p.2))).mp hA
    have hempty : nearZero A = ∅ := by
      ext p
      have he : A p.1 p.2 = 0 := by simpa [pow_two] using hz p (Finset.mem_univ _)
      simp [nearZero, he]
    simp [hempty]
  · by_cases hsmall : E < (m : ℝ)
    · have hdiv : 0 < E / (m : ℝ) := div_pos (lt_of_le_of_ne hE (Ne.symm hzero)) hmR
      let r := Real.sqrt (E / (m : ℝ))
      have hr : 0 < r := Real.sqrt_pos.mpr hdiv
      have hr2 : r ^ 2 = E / (m : ℝ) := Real.sq_sqrt hdiv.le
      have hr1 : r < 1 := (sq_lt_one_iff₀ hr.le).mp (by rw [hr2]; exact (div_lt_one hmR).mpr hsmall)
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun _ _ => r
      have hA : squareSum A = E := by
        change (∑ _ : I, r ^ 2) = E
        simp [hc, hr2, mul_div_cancel₀, hmR.ne']
      have hcard : (nearZero A).card = m := by
        have hset : nearZero A = (Finset.univ : Finset I) := by
          ext p
          simp [nearZero, A, hr.ne', abs_of_pos hr, hr1]
        rw [hset, hc]
      have hcap : maxCount (n + 1) E = m := by
        change (if E = 0 then 0 else if E < (m : ℝ) then m else m - 1) = m
        rw [if_neg hzero, if_pos hsmall]
      rw [hcap]
      exact ⟨fun B _ => hbound B, ⟨A, fun _ _ => hr.le, hA, hcard⟩⟩
    · have hlarge := le_of_not_gt hsmall
      have hz : 1 ≤ E - ((m - 1 : ℕ) : ℝ) / 4 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega)]
        push_cast
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      let r := Real.sqrt (E - ((m - 1 : ℕ) : ℝ) / 4)
      have hr : 1 ≤ r := Real.le_sqrt_of_sq_le (by simpa using hz)
      have hr2 : r ^ 2 = E - ((m - 1 : ℕ) : ℝ) / 4 :=
        Real.sq_sqrt (le_trans zero_le_one hz)
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
        if (i, j) = p₀ then r else 1 / 2
      have hA : squareSum A = E := by
        change (∑ p : I, (if p = p₀ then r else 1 / 2) ^ 2) = E
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p₀)]
        have he : (∑ p ∈ (Finset.univ : Finset I).erase p₀,
            (if p = p₀ then r else 1 / 2) ^ 2) = ((m - 1 : ℕ) : ℝ) / 4 := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℝ) ^ 2) (fun p hp =>
            by rw [if_neg (Finset.mem_erase.mp hp).1])]
          simp [herase]; ring
        rw [he, if_pos rfl, hr2]
        ring
      have hcard : (nearZero A).card = m - 1 := by
        have hset : nearZero A = (Finset.univ : Finset I).erase p₀ := by
          ext p
          change (p ∈ nearZero A) ↔ p ∈ (Finset.univ : Finset I).erase p₀
          by_cases hp : p = p₀
          · subst p
            simp [nearZero, A, abs_of_nonneg (le_trans zero_le_one hr), not_lt.mpr hr]
          · norm_num [nearZero, A, hp]
        rw [hset, herase]
      have hup (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : squareSum B = E) :
          (nearZero B).card ≤ m - 1 := by
        have hne : (nearZero B).card ≠ m := fun h => hsmall (hB ▸ hfull B h)
        have hb := hbound B
        omega
      have hnonneg : ∀ i j, 0 ≤ A i j := by
        intro i j
        dsimp [A]
        split <;> linarith
      have hcap : maxCount (n + 1) E = m - 1 := by
        change (if E = 0 then 0 else if E < (m : ℝ) then m else m - 1) = m - 1
        rw [if_neg hzero, if_neg hsmall]
      rw [hcap]
      exact ⟨hup, ⟨A, hnonneg, hA, hcard⟩⟩
