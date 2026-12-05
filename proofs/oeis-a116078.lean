import OMAStatements.S_oeis_a116078
import Mathlib

namespace OMA.S_oeis_a116078

open Complex in
lemma two_cos (θ : ℝ) : ((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp (θ * I) + Complex.exp (-(θ * I)) := by
  push_cast
  rw [Complex.cos]
  ring_nf

open Complex in
lemma geom (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * I * ((j : ℂ) * m / N)) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set w : ℂ := Complex.exp (2 * Real.pi * I * ((m : ℂ) / N)) with hw
  have h1 : ∀ j : ℕ, Complex.exp (2 * Real.pi * I * ((j : ℂ) * m / N)) = w ^ j := by
    intro j
    rw [hw, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [h1]
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have : w = 1 := by
      rw [hw]
      have : (2 * Real.pi * I * (((N * t : ℤ) : ℂ) / N)) = (t : ℂ) * (2 * Real.pi * I) := by
        push_cast
        field_simp
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [this]
  · have hw1 : w ≠ 1 := by
      intro h
      rw [hw, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      apply hd
      refine ⟨k, ?_⟩
      have h2 : (m : ℂ) = (N : ℂ) * k := by
        field_simp at hk
        linear_combination hk
      exact_mod_cast h2
    have hwN : w ^ N = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (N : ℂ) * (2 * Real.pi * I * ((m : ℂ) / N)) = (m : ℂ) * (2 * Real.pi * I) := by
        field_simp
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hw1, hwN]
    simp

open Complex in
lemma main_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3), (2 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 3))) ^ (2 * n)
      = ((n : ℝ) + 3) * (Nat.choose (2 * n) n : ℝ) := by
  have hN : 0 < n + 3 := by omega
  have key : ∑ j ∈ Finset.range (n + 3), ((2 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 3)) : ℝ) : ℂ) ^ (2 * n)
      = (((n : ℝ) + 3 : ℝ) : ℂ) * (Nat.choose (2 * n) n : ℂ) := by
    have h1 : ∀ j ∈ Finset.range (n + 3), ((2 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 3)) : ℝ) : ℂ) ^ (2 * n)
        = ∑ r ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) r : ℂ) *
            Complex.exp (2 * Real.pi * I * ((j : ℂ) * ((r : ℤ) - n : ℤ) / (n + 3 : ℕ))) := by
      intro j _
      rw [two_cos, add_pow]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ 2 * n := by simp at hr; omega
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [mul_comm]
      congr 1
      · congr 1
        push_cast [Nat.cast_sub hr']
        field_simp
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ r ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (n + 3), (Nat.choose (2 * n) r : ℂ) *
            Complex.exp (2 * Real.pi * I * ((j : ℂ) * ((r : ℤ) - n : ℤ) / (n + 3 : ℕ)))
        = if r = n then (n + 3 : ℂ) * (Nat.choose (2 * n) n : ℂ) else 0 := by
      intro r hr
      rw [← Finset.mul_sum, geom (n + 3) hN]
      by_cases hrn : r = n
      · subst hrn
        simp
        ring
      · rw [if_neg hrn, if_neg]
        · simp
        · intro hd
          have hr' : r ≤ 2 * n := by simp at hr; omega
          have h0 : ((r : ℤ) - n) = 0 := by
            apply Int.eq_zero_of_abs_lt_dvd (m := ((n + 3 : ℕ) : ℤ))
            · exact_mod_cast hd
            · rw [abs_lt]; constructor <;> push_cast <;> omega
          omega
    rw [Finset.sum_congr rfl h2]
    rw [Finset.sum_eq_single n (fun b hb hbn => by simp [hbn]) (fun h => (h (by simp; omega)).elim)]
    simp
  have h3 : ((∑ j ∈ Finset.range (n + 3), (2 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 3))) ^ (2 * n) : ℝ) : ℂ)
      = ((((n : ℝ) + 3) * (Nat.choose (2 * n) n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    rw [key]
    push_cast
    ring
  exact_mod_cast h3

noncomputable def ff (n j : ℕ) : ℝ := Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 3)) ^ (2 * n)

lemma ff_symm (n i : ℕ) (hi : i ≤ n + 3) : ff n (n + 3 - i) = ff n i := by
  unfold ff
  have : (((n + 3 - i : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 3)) = Real.pi - (i : ℝ) * Real.pi / ((n : ℝ) + 3) := by
    rw [Nat.cast_sub hi]
    push_cast
    field_simp
  rw [this, Real.cos_pi_sub]
  exact Even.neg_pow ⟨n, by ring⟩ _

lemma fold (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 3), ff n j = 1 + 2 * ∑ j ∈ Finset.Icc 1 (n + 2 - (n + 3) / 2), ff n j := by
  rw [show n + 3 = (n + 2) + 1 by ring, Finset.sum_range_succ']
  have f0 : ff n 0 = 1 := by simp [ff]
  rw [f0]
  set L := n + 2 with hL
  set g : ℕ → ℝ := fun j => ff n (j + 1) with hg
  have gsym : ∀ j, j < L → g (L - 1 - j) = g j := by
    intro j hj
    simp only [hg]
    rw [show L - 1 - j + 1 = n + 3 - (j + 1) by omega]
    exact ff_symm n (j + 1) (by omega)
  have hh : L / 2 ≤ L := Nat.div_le_self _ _
  have split : ∑ j ∈ Finset.range L, g j = ∑ j ∈ Finset.range (L / 2), g j + ∑ j ∈ Finset.range (L - L / 2), g j := by
    rw [← Finset.sum_range_add_sum_Ico _ hh, Finset.sum_Ico_eq_sum_range]
    congr 1
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    simp at hj
    rw [show L / 2 + (L - L / 2 - 1 - j) = L - 1 - j by omega]
    exact gsym j (by omega)
  have hIcc : ∑ j ∈ Finset.Icc 1 (n + 2 - (n + 3) / 2), ff n j = ∑ j ∈ Finset.range (L / 2), g j := by
    rw [show n + 2 - (n + 3) / 2 = L / 2 by omega, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by congr 1)
    intro j _
    simp only [hg]
    rw [add_comm]
  rw [hIcc, split]
  rcases Nat.even_or_odd L with he | ho
  · have : L - L / 2 = L / 2 := by obtain ⟨t, ht⟩ := he; omega
    rw [this]; ring
  · have : L - L / 2 = L / 2 + 1 := by obtain ⟨t, ht⟩ := ho; omega
    rw [this, Finset.sum_range_succ]
    have hz : g (L / 2) = 0 := by
      simp only [hg, ff]
      have : (((L / 2 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 3)) = Real.pi / 2 := by
        obtain ⟨t, ht⟩ := ho
        have h1 : (n : ℝ) + 3 = ((L + 1 : ℕ) : ℝ) := by rw [hL]; push_cast; ring
        rw [h1]
        have h2 : L / 2 + 1 = (L + 1) / 2 := by omega
        have h3 : ((L + 1 : ℕ) : ℝ) = 2 * ((L / 2 + 1 : ℕ) : ℝ) := by
          rw [h2]; have : L + 1 = 2 * ((L + 1) / 2) := by omega
          exact_mod_cast this
        rw [h3]
        have hp : ((L / 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [this, Real.cos_pi_div_two]
      exact zero_pow (by omega)
    rw [hz]; ring

lemma cos_formula (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * n) * ∑ j ∈ Finset.Icc 1 (n + 2 - (n + 3) / 2), ff n j
      = (((n : ℝ) + 3) * (Nat.choose (2 * n) n : ℝ) - 2 ^ (2 * n)) / 2 := by
  have h1 := main_sum n
  have h2 : ∑ j ∈ Finset.range (n + 3), (2 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 3))) ^ (2 * n)
      = (2 : ℝ) ^ (2 * n) * ∑ j ∈ Finset.range (n + 3), ff n j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]; rfl
  rw [h2, fold n hn] at h1
  linarith

end OMA.S_oeis_a116078

theorem OMA.solution : type_of% @OMA.S_oeis_a116078.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [OMA.S_oeis_a116078.a]
  · have h := OMA.S_oeis_a116078.cos_formula n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hc : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) = 2 * (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ, Nat.add_sub_cancel]
      have := Nat.choose_symm_half k
      push_cast
      rw [show (k + 1) = k + 1 from rfl]
      have h2 : ((2 * k + 1).choose k : ℝ) = ((2 * k + 1).choose (k + 1) : ℝ) := by exact_mod_cast this.symm
      rw [h2]; ring
    unfold OMA.S_oeis_a116078.a
    rw [if_neg (by omega)]
    unfold OMA.S_oeis_a116078.ff at h
    rw [hc] at h
    have hp : (2 : ℝ) ^ (2 * (k + 1)) = 2 * 2 ^ (2 * (k + 1) - 1) := by
      rw [← pow_succ']; congr 1
    rw [hp] at h ⊢
    linarith
