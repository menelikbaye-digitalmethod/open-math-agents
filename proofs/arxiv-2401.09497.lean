import OMAStatements.S_arxiv_2401_09497
import Mathlib

-- Starting Sequence 2 of arXiv:2401.09497. If neither index is k the divisibility shifts by one;
-- if i = k then m divides 1; if j = k then m divides (i + 1) - (i - k) = p, so |m| is 1 or p,
-- and |m| = p is impossible because 1 ≤ i + 1 < p.

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_09497.main := by
  intro p hp
  have h2 := hp.two_le
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [Finset.coe_Icc, Set.mem_Icc, OMA.S_arxiv_2401_09497.oneInversion] at hi ⊢
    split_ifs <;> omega
  · intro i hi j hj h
    simp only [Finset.coe_Icc, Set.mem_Icc, OMA.S_arxiv_2401_09497.oneInversion] at hi hj h
    split_ifs at h <;> omega
  · intro y hy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hy
    by_cases h1 : y = 1
    · refine ⟨p - 1, ?_, ?_⟩
      · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · simp [OMA.S_arxiv_2401_09497.oneInversion, h1]
    · refine ⟨y - 1, ?_, ?_⟩
      · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · simp only [OMA.S_arxiv_2401_09497.oneInversion]
        rw [if_neg (by omega)]; omega
  · intro i hi j hj m h1 h2'
    simp only [Finset.mem_Icc] at hi hj
    simp only [OMA.S_arxiv_2401_09497.oneInversion] at h1 ⊢
    by_cases hik : i = p - 1
    · rw [if_pos hik] at h1
      exact Dvd.dvd.trans h1 (one_dvd _)
    · rw [if_neg hik] at h1
      push_cast at h1
      by_cases hjk : j = p - 1
      · rw [if_pos hjk]
        have hmp : m ∣ (p : ℤ) := by
          have : (p : ℤ) = ((i : ℤ) + 1) - ((i : ℤ) - (j : ℤ)) := by
            subst hjk; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
          rw [this]; exact dvd_sub h1 h2'
        have hn : m.natAbs ∣ p := by
          have := Int.natAbs_dvd_natAbs.mpr hmp
          simpa using this
        rcases (Nat.dvd_prime hp).mp hn with h | h
        · have : IsUnit m := Int.isUnit_iff_natAbs_eq.mpr h
          exact this.dvd
        · exfalso
          have h3 : m.natAbs ∣ (i + 1) := by
            have := Int.natAbs_dvd_natAbs.mpr h1
            have e : ((i : ℤ) + 1).natAbs = i + 1 := by omega
            rwa [e] at this
          rw [h] at h3
          have := Nat.le_of_dvd (by omega) h3
          omega
      · rw [if_neg hjk]
        push_cast
        have : ((j : ℤ) + 1) = ((i : ℤ) + 1) - ((i : ℤ) - (j : ℤ)) := by ring
        rw [this]; exact dvd_sub h1 h2'
