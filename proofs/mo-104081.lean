import OMAStatements.S_mo_104081
import Mathlib

/-!
# The uniform bound fails when `a - b` is of order `1 / j`

Take `b = 1/2` and `a = 1/2 + 2 / (j + 4)`, so that `1 / (a - b) = (j + 4) / 2 < j` for `j ≥ 5`.
For every `s ≤ j / 3` the term `mass j a s / cdf (j+1) b s` is at least `2 / (3 e^4)`:

* `mass j a s ≥ C(j, s) (1 - a)^j = C(j, s) 2^(-j) (j / (j + 4))^j ≥ C(j, s) 2^(-j) e^(-4)`,
  because `a ≥ 1 - a` and `(1 + 4/j)^j ≤ e^4`;
* `cdf (j+1) (1/2) s = 2^(-j-1) ∑ i ≤ s, C(j+1, i) ≤ 2^(-j-1) * 2 C(j+1, s)
  ≤ 2^(-j-1) * 3 C(j, s)` for `3 s ≤ j` (`sum_le_two`, `choose_bound`).

So `ratioSum j a b ≥ (j / 3) * 2 / (3 e^4)`, which is unbounded, while the claimed bound is at
most `1 + C`.
-/

namespace OMA.B104081

open OMA.S_mo_104081 Finset

theorem sum_le_two (N : ℕ) : ∀ s : ℕ, 3 * s ≤ N + 1 →
    ∑ i ∈ range (s + 1), N.choose i ≤ 2 * N.choose s := by
  intro s
  induction s with
  | zero =>
    intro _
    simp
  | succ s ih =>
    intro hs
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 : 2 * N.choose s ≤ N.choose (s + 1) := by
      have e := Nat.choose_succ_right_eq N s
      have h3 : 2 * (s + 1) ≤ N - s := by omega
      have h4 : 2 * N.choose s * (s + 1) ≤ N.choose (s + 1) * (s + 1) := by
        rw [e]
        calc 2 * N.choose s * (s + 1) = N.choose s * (2 * (s + 1)) := by ring
          _ ≤ N.choose s * (N - s) := Nat.mul_le_mul_left _ h3
      exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos s)
    omega

theorem choose_bound (j s : ℕ) (hs : 3 * s ≤ j + 1) :
    2 * (j + 1).choose s ≤ 3 * j.choose s := by
  have e := Nat.choose_mul_succ_eq j s
  have h3 : 2 * (j + 1) ≤ 3 * (j + 1 - s) := by omega
  have h4 : 2 * (j + 1).choose s * (j + 1) ≤ 3 * j.choose s * (j + 1) := by
    calc 2 * (j + 1).choose s * (j + 1) = (j + 1).choose s * (2 * (j + 1)) := by ring
      _ ≤ (j + 1).choose s * (3 * (j + 1 - s)) := Nat.mul_le_mul_left _ h3
      _ = 3 * ((j + 1).choose s * (j + 1 - s)) := by ring
      _ = 3 * (j.choose s * (j + 1)) := by rw [e]
      _ = 3 * j.choose s * (j + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos j)

theorem cdf_half (j s : ℕ) (hs : s ≤ j + 1) :
    cdf (j + 1) (1 / 2) s =
      (1 / 2 : ℝ) ^ (j + 1) * ((∑ i ∈ range (s + 1), (j + 1).choose i : ℕ) : ℝ) := by
  unfold cdf mass
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ j + 1 := by
    have := Finset.mem_range.mp hi
    omega
  have e : (1 / 2 : ℝ) ^ i * (1 - 1 / 2) ^ (j + 1 - i) = (1 / 2) ^ (j + 1) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add]
    congr 1
    omega
  rw [mul_assoc, e]
  ring

theorem pow_ratio (j : ℕ) (hj : 1 ≤ j) :
    1 / Real.exp 4 ≤ ((j : ℝ) / ((j : ℝ) + 4)) ^ j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hjne : (j : ℝ) ≠ 0 := hj0.ne'
  have hj4 : (j : ℝ) + 4 ≠ 0 := by positivity
  have h1 : (4 / (j : ℝ)) + 1 ≤ Real.exp (4 / (j : ℝ)) := Real.add_one_le_exp _
  have h2 : ((4 / (j : ℝ)) + 1) ^ j ≤ Real.exp 4 := by
    calc ((4 / (j : ℝ)) + 1) ^ j ≤ (Real.exp (4 / (j : ℝ))) ^ j :=
          pow_le_pow_left₀ (by positivity) h1 j
      _ = Real.exp ((j : ℝ) * (4 / (j : ℝ))) := (Real.exp_nat_mul _ j).symm
      _ = Real.exp 4 := by
          congr 1
          field_simp
  have h3 : ((j : ℝ) / ((j : ℝ) + 4)) ^ j = 1 / ((4 / (j : ℝ)) + 1) ^ j := by
    rw [one_div, ← inv_pow]
    congr 1
    field_simp
    ring
  rw [h3]
  exact one_div_le_one_div_of_le (by positivity) h2

theorem mass_nonneg (j s : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ mass j p s := by
  unfold mass
  have h2 : 0 ≤ 1 - p := by linarith
  positivity

theorem cdf_nonneg (j s : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ cdf j p s := by
  unfold cdf
  exact Finset.sum_nonneg fun i _ => mass_nonneg j i p h0 h1

theorem term_lb (j s : ℕ) (a : ℝ) (ha : a = 1 / 2 + 2 / ((j : ℝ) + 4)) (hj : 1 ≤ j)
    (hs : 3 * s ≤ j) :
    2 / (3 * Real.exp 4) ≤ mass j a s / cdf (j + 1) (1 / 2) s := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj4 : (0 : ℝ) < (j : ℝ) + 4 := by positivity
  have hj4' : (j : ℝ) + 4 ≠ 0 := hj4.ne'
  have hE : 0 < Real.exp 4 := Real.exp_pos 4
  have hq : 1 - a = (1 / 2) * ((j : ℝ) / ((j : ℝ) + 4)) := by
    rw [ha]
    field_simp
    ring
  have hq0 : 0 ≤ 1 - a := by
    rw [hq]
    positivity
  have hqa : 1 - a ≤ a := by
    have hx : 0 < 2 / ((j : ℝ) + 4) := by positivity
    rw [ha]
    linarith
  have hsj : s ≤ j := by omega
  have hC : (0 : ℝ) < (j.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsj
  have hm : (j.choose s : ℝ) * ((1 / 2) ^ j * (1 / Real.exp 4)) ≤ mass j a s := by
    unfold mass
    have h1 : (1 - a) ^ s ≤ a ^ s := pow_le_pow_left₀ hq0 hqa s
    have h2 : (1 - a) ^ j = (1 - a) ^ s * (1 - a) ^ (j - s) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : (1 - a) ^ j = (1 / 2) ^ j * ((j : ℝ) / ((j : ℝ) + 4)) ^ j := by
      rw [hq, mul_pow]
    have h4 := pow_ratio j hj
    have h5 : (0 : ℝ) ≤ (1 - a) ^ (j - s) := pow_nonneg hq0 _
    calc (j.choose s : ℝ) * ((1 / 2) ^ j * (1 / Real.exp 4))
        ≤ (j.choose s : ℝ) * ((1 / 2) ^ j * ((j : ℝ) / ((j : ℝ) + 4)) ^ j) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (j.choose s : ℝ) * ((1 - a) ^ s * (1 - a) ^ (j - s)) := by rw [← h3, h2]
      _ ≤ (j.choose s : ℝ) * (a ^ s * (1 - a) ^ (j - s)) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact mul_le_mul_of_nonneg_right h1 h5
      _ = (j.choose s : ℝ) * a ^ s * (1 - a) ^ (j - s) := by ring
  have hc1 := cdf_half j s (by omega)
  have hN1 := sum_le_two (j + 1) s (by omega)
  have hN2 := choose_bound j s (by omega)
  have hN : (∑ i ∈ range (s + 1), (j + 1).choose i) ≤ 3 * j.choose s := by omega
  have hNpos : 0 < ∑ i ∈ range (s + 1), (j + 1).choose i :=
    Nat.lt_of_lt_of_le (Nat.choose_pos (Nat.zero_le (j + 1)))
      (Finset.single_le_sum (f := fun i => (j + 1).choose i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos s)))
  have hc : cdf (j + 1) (1 / 2) s ≤ (3 / 2) * (1 / 2) ^ j * (j.choose s : ℝ) := by
    rw [hc1]
    have hcast : ((∑ i ∈ range (s + 1), (j + 1).choose i : ℕ) : ℝ) ≤ 3 * (j.choose s : ℝ) := by
      exact_mod_cast hN
    calc (1 / 2 : ℝ) ^ (j + 1) * ((∑ i ∈ range (s + 1), (j + 1).choose i : ℕ) : ℝ)
        ≤ (1 / 2) ^ (j + 1) * (3 * (j.choose s : ℝ)) :=
          mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = (3 / 2) * (1 / 2) ^ j * (j.choose s : ℝ) := by
          rw [pow_succ]
          ring
  have hcpos : 0 < cdf (j + 1) (1 / 2) s := by
    rw [hc1]
    apply mul_pos (by positivity)
    exact_mod_cast hNpos
  rw [le_div_iff₀ hcpos]
  calc 2 / (3 * Real.exp 4) * cdf (j + 1) (1 / 2) s
      ≤ 2 / (3 * Real.exp 4) * ((3 / 2) * (1 / 2) ^ j * (j.choose s : ℝ)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (j.choose s : ℝ) * ((1 / 2) ^ j * (1 / Real.exp 4)) := by
        field_simp
    _ ≤ mass j a s := hm

end OMA.B104081

open OMA.S_mo_104081 OMA.B104081 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104081.main) := by
  rintro ⟨C, hC, j0, h⟩
  have hE : 0 < Real.exp 4 := Real.exp_pos 4
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + C) * (9 * Real.exp 4 / 2))
  obtain ⟨j, hj0, hj5, hjn⟩ : ∃ j : ℕ, j0 ≤ j ∧ 5 ≤ j ∧ (n : ℝ) ≤ j := by
    refine ⟨n + j0 + 5, by omega, by omega, ?_⟩
    push_cast
    have : (0 : ℝ) ≤ (j0 : ℝ) := Nat.cast_nonneg j0
    linarith
  have h5r : (5 : ℝ) ≤ j := by exact_mod_cast hj5
  have hj4 : (0 : ℝ) < (j : ℝ) + 4 := by positivity
  have hx : 0 < 2 / ((j : ℝ) + 4) := by positivity
  have hx2 : 2 / ((j : ℝ) + 4) < 1 / 2 := by
    rw [div_lt_iff₀ hj4]
    linarith
  have hab : (1 / 2 + 2 / ((j : ℝ) + 4)) - 1 / 2 = 2 / ((j : ℝ) + 4) := by ring
  have key := h j (1 / 2 + 2 / ((j : ℝ) + 4)) (1 / 2) hj0 (by norm_num) (by linarith)
    (by linarith) (by rw [hab, one_div_div]; linarith)
  have hexp : Real.exp (-((1 / 2 + 2 / ((j : ℝ) + 4)) - 1 / 2) ^ 2 * j) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnn : 0 ≤ ((1 / 2 + 2 / ((j : ℝ) + 4)) - 1 / 2) ^ 2 * j := by positivity
    rw [neg_mul]
    linarith
  have hup : ratioSum j (1 / 2 + 2 / ((j : ℝ) + 4)) (1 / 2) ≤ 1 + C := by
    have hmul := mul_le_mul_of_nonneg_left hexp hC.le
    linarith
  have ha0 : (0 : ℝ) ≤ 1 / 2 + 2 / ((j : ℝ) + 4) := by linarith
  have ha1 : 1 / 2 + 2 / ((j : ℝ) + 4) ≤ 1 := by linarith
  have hlow : ((j / 3 + 1 : ℕ) : ℝ) * (2 / (3 * Real.exp 4)) ≤
      ratioSum j (1 / 2 + 2 / ((j : ℝ) + 4)) (1 / 2) := by
    unfold ratioSum
    calc ((j / 3 + 1 : ℕ) : ℝ) * (2 / (3 * Real.exp 4))
        = ∑ s ∈ range (j / 3 + 1), (2 / (3 * Real.exp 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ range (j / 3 + 1),
            mass j (1 / 2 + 2 / ((j : ℝ) + 4)) s / cdf (j + 1) (1 / 2) s :=
          Finset.sum_le_sum fun s hs =>
            term_lb j s _ rfl (by omega) (by have := Finset.mem_range.mp hs; omega)
      _ ≤ ∑ s ∈ range (j + 1),
            mass j (1 / 2 + 2 / ((j : ℝ) + 4)) s / cdf (j + 1) (1 / 2) s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            fun s _ _ => div_nonneg (mass_nonneg j s _ ha0 ha1)
              (cdf_nonneg (j + 1) s _ (by norm_num) (by norm_num))
  have hcount : (j : ℝ) ≤ 3 * ((j / 3 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j ≤ 3 * (j / 3 + 1))
  have hfin : 1 + C < ((j / 3 + 1 : ℕ) : ℝ) * (2 / (3 * Real.exp 4)) := by
    have h1 : (1 + C) * (9 * Real.exp 4 / 2) < j := lt_of_lt_of_le hn hjn
    have e : ((j / 3 + 1 : ℕ) : ℝ) * (2 / (3 * Real.exp 4)) =
        (((j / 3 + 1 : ℕ) : ℝ) * 2) / (3 * Real.exp 4) := by ring
    rw [e, lt_div_iff₀ (by positivity)]
    nlinarith
  linarith
