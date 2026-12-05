import OMAStatements.S_arxiv_2509_22390
import Mathlib

-- The congruence in the proof of Theorem 3.12 of arXiv:2509.22390. In each of the cases
-- N = 2k, N = 4j + 1, N = 4j + 3 the claimed value s = M - 1 satisfies m * s = ±1 mod 2N by an
-- explicit identity, and 0 < 2s < 2N. If r * m = ±1 too, then 2N divides r - s or r + s, and
-- 0 < r < s is impossible.

namespace OMA.Proof_arxiv_2509_22390

theorem key (n m s : ℤ) (hs : 0 < s) (h2 : 2 * s < n)
    (hms : n ∣ m * s - 1 ∨ n ∣ m * s + 1) :
    IsLeast {r : ℤ | 0 < r ∧ (r * m ≡ 1 [ZMOD n] ∨ r * m ≡ -1 [ZMOD n])} s := by
  constructor
  · refine ⟨hs, ?_⟩
    rcases hms with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      exact Int.modEq_iff_dvd.mpr ⟨-c, by linear_combination -hc⟩
    · right
      exact Int.modEq_iff_dvd.mpr ⟨-c, by linear_combination -hc⟩
  · rintro r ⟨hr, hrm⟩
    by_contra hlt
    have hlt' : r < s := not_le.mp hlt
    have hd : n ∣ r * m - 1 ∨ n ∣ r * m + 1 := by
      rcases hrm with h | h
      · left
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
        exact ⟨-c, by linear_combination -hc⟩
      · right
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
        exact ⟨-c, by linear_combination -hc⟩
    have hz : ∀ x : ℤ, n ∣ x → |x| < n → x = 0 := fun x hx hl => Int.eq_zero_of_abs_lt_dvd hx hl
    rcases hd with ⟨c1, h1⟩ | ⟨c1, h1⟩ <;> rcases hms with ⟨c3, h3⟩ | ⟨c3, h3⟩
    · have := hz (r - s) ⟨s * c1 - r * c3, by linear_combination s * h1 - r * h3⟩
        (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · have := hz (r + s) ⟨r * c3 - s * c1, by linear_combination r * h3 - s * h1⟩
        (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · have := hz (r + s) ⟨s * c1 - r * c3, by linear_combination s * h1 - r * h3⟩
        (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · have := hz (r - s) ⟨r * c3 - s * c1, by linear_combination r * h3 - s * h1⟩
        (by rw [abs_lt]; constructor <;> linarith)
      linarith

end OMA.Proof_arxiv_2509_22390

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390.main := by
  intro N hN
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨k, rfl⟩ := he
    have hk : 1 ≤ k := by omega
    have hm : OMA.S_arxiv_2509_22390.m (k + k) = 2 * (k : ℤ) + 1 := by
      unfold OMA.S_arxiv_2509_22390.m
      rw [if_pos ⟨k, rfl⟩]
      push_cast
      ring
    have hdiv : (k + k) / 2 = k := by omega
    rw [hm, hdiv]
    apply OMA.Proof_arxiv_2509_22390.key
    · have : (1 : ℤ) ≤ k := by exact_mod_cast hk
      linarith
    · push_cast
      linarith
    · right
      exact ⟨k, by push_cast; ring⟩
  · have hne : ¬ Even N := Nat.not_even_iff_odd.mpr ho
    obtain ⟨k, rfl⟩ := ho
    rcases Nat.even_or_odd k with hke | hko
    · obtain ⟨j, rfl⟩ := hke
      have hj : 1 ≤ j := by omega
      have hm : OMA.S_arxiv_2509_22390.m (2 * (j + j) + 1) = 6 * (j : ℤ) + 1 := by
        unfold OMA.S_arxiv_2509_22390.m
        rw [if_neg hne]
        have h1 : (2 * (j + j) + 1 + 1) / 2 = 2 * j + 1 := by omega
        rw [h1, pow_succ, pow_mul]
        push_cast
        norm_num
        omega
      have hdiv : (2 * (j + j) + 1) / 2 = 2 * j := by omega
      rw [hm, hdiv]
      have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
      apply OMA.Proof_arxiv_2509_22390.key
      · push_cast
        linarith
      · push_cast
        linarith
      · left
        exact ⟨3 * (j : ℤ) - 1, by push_cast; ring⟩
    · obtain ⟨j, rfl⟩ := hko
      have hm : OMA.S_arxiv_2509_22390.m (2 * (2 * j + 1) + 1) = 6 * (j : ℤ) + 5 := by
        unfold OMA.S_arxiv_2509_22390.m
        rw [if_neg hne]
        have h1 : (2 * (2 * j + 1) + 1 + 1) / 2 = 2 * (j + 1) := by omega
        rw [h1, pow_mul]
        push_cast
        norm_num
        omega
      have hdiv : (2 * (2 * j + 1) + 1) / 2 = 2 * j + 1 := by omega
      rw [hm, hdiv]
      have hj' : (0 : ℤ) ≤ j := by exact_mod_cast Nat.zero_le j
      apply OMA.Proof_arxiv_2509_22390.key
      · push_cast
        linarith
      · push_cast
        linarith
      · right
        exact ⟨3 * (j : ℤ) + 1, by push_cast; ring⟩
