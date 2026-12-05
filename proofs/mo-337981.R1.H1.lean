import OMAReductions.R_mo_337981_R1
import Mathlib

open OMA.S_mo_337981

theorem OMA.solution : OMA.R_mo_337981_R1.H1 := by
  intro n hn
  show 0 < ((n.divisors.card : ℕ) : ℤ) ∧
    0 < ((n.divisors.card : ℕ) : ℤ) * (∑ d ∈ n.divisors, (d : ℤ) ^ 2) -
      (∑ d ∈ n.divisors, (d : ℤ)) ^ 2 ∧
    divisorVariance n =
      ((((n.divisors.card : ℕ) : ℤ) * (∑ d ∈ n.divisors, (d : ℤ) ^ 2) -
        (∑ d ∈ n.divisors, (d : ℤ)) ^ 2 : ℤ) : ℚ) / ((((n.divisors.card : ℕ) : ℤ) : ℚ)) ^ 2
  generalize hcnt : ((n.divisors.card : ℕ) : ℤ) = cnt
  generalize hspr : cnt * (∑ d ∈ n.divisors, (d : ℤ) ^ 2) - (∑ d ∈ n.divisors, (d : ℤ)) ^ 2 = spr
  let D := n.divisors
  let C : ℚ := D.card
  let A : ℚ := ∑ d ∈ D, (d : ℚ)
  let B : ℚ := ∑ d ∈ D, (d : ℚ) ^ 2
  have hn0 : n ≠ 0 := by omega
  have hmem1 : 1 ∈ D := Nat.one_mem_divisors.mpr hn0
  have hmemn : n ∈ D := Nat.mem_divisors_self n hn0
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem1⟩
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hcount : (cnt : ℚ) = C := by
    rw [← hcnt]
    simp [C, D]
  have hspread : (spr : ℚ) = C * B - A ^ 2 := by
    rw [← hspr, ← hcnt]
    simp [C, A, B, D]
  have hsum : (∑ d ∈ D, ((d : ℚ) - A / C) ^ 2) / C =
      (C * B - A ^ 2) / C ^ 2 := by
    simp_rw [sub_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    simp_rw [div_eq_mul_inv]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [A, B, C] at *
    field_simp [hCne]
    ring
  have hformula : divisorVariance n = (spr : ℚ) / (cnt : ℚ) ^ 2 := by
    rw [hcount, hspread]
    change (∑ d ∈ D, ((d : ℚ) - A / C) ^ 2) / C = _
    exact hsum
  have hdiff : ∃ d ∈ D, (d : ℚ) - A / C ≠ 0 := by
    by_contra h
    push_neg at h
    have h1 := h 1 hmem1
    have h2 := h n hmemn
    have heq : (n : ℚ) = 1 := by
      have h1' : (1 : ℚ) = A / C := sub_eq_zero.mp (by exact_mod_cast h1)
      have h2' : (n : ℚ) = A / C := sub_eq_zero.mp h2
      exact h2'.trans h1'.symm
    have : n = 1 := by exact_mod_cast heq
    omega
  have hsumpos : 0 < ∑ d ∈ D, ((d : ℚ) - A / C) ^ 2 := by
    apply Finset.sum_pos' (fun d _ => sq_nonneg _)
    obtain ⟨d, hd, hne⟩ := hdiff
    exact ⟨d, hd, sq_pos_of_ne_zero hne⟩
  have hvarpos : 0 < divisorVariance n := by
    change 0 < (∑ d ∈ D, ((d : ℚ) - A / C) ^ 2) / C
    exact div_pos hsumpos hCpos
  have hspreadpos : 0 < spr := by
    rw [hformula] at hvarpos
    have hsqpos : 0 < (cnt : ℚ) ^ 2 := by rw [hcount]; positivity
    have hq : (0 : ℚ) < spr := (div_pos_iff_of_pos_right hsqpos).mp hvarpos
    exact_mod_cast hq
  have hcountpos : 0 < cnt := by
    rw [← hcount] at hCpos
    exact_mod_cast hCpos
  exact ⟨hcountpos, hspreadpos, hformula⟩
