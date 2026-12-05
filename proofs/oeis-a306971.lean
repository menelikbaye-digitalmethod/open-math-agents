import OMAStatements.S_oeis_a306971
import Mathlib

namespace OMA.P_oeis_a306971

open Filter
open OMA.S_oeis_a306971

private theorem lower_root : (3 / 2 : ℝ) < Real.sqrt 3 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem upper_root : Real.sqrt 3 < (9 / 5 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem grow_bounds (n : ℕ) :
    (grow n : ℝ) ≤ Real.sqrt 3 * (n : ℝ) ∧
      Real.sqrt 3 * (n : ℝ) < (grow n : ℝ) + 1 := by
  obtain ⟨h₁, h₂⟩ := (Nat.eq_sqrt'.mp (rfl : grow n = Nat.sqrt (3 * n ^ 2)))
  have h₁' : (grow n : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast h₁
  have h₂' : (3 : ℝ) * (n : ℝ) ^ 2 < ((grow n : ℝ) + 1) ^ 2 := by exact_mod_cast h₂
  have hr : Real.sqrt (3 * (n : ℝ) ^ 2) = Real.sqrt 3 * (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  rw [← hr]
  exact ⟨(Real.le_sqrt (by positivity) (by positivity)).2 h₁',
    (Real.sqrt_lt (by positivity) (by positivity)).2 h₂'⟩

private theorem grow_lt_mul {n : ℕ} (hn : 0 < n) :
    (grow n : ℝ) < Real.sqrt 3 * (n : ℝ) := by
  have hirr : Irrational (Real.sqrt 3) := by
    exact_mod_cast (show Nat.Prime 3 by decide).irrational_sqrt
  have hmul : Irrational (Real.sqrt 3 * (n : ℝ)) := by
    simpa using hirr.mul_ratCast (q := (n : ℚ)) (by exact_mod_cast hn.ne')
  exact lt_of_le_of_ne (grow_bounds n).1 (hmul.ne_nat (grow n)).symm

private theorem grow_strictMono : StrictMono grow := by
  intro a b hab
  have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b from hab)
  have h := mul_le_mul_of_nonneg_left hab' (Real.sqrt_nonneg 3)
  rw [mul_add, mul_one] at h
  have ha := (grow_bounds a).1
  have hb := (grow_bounds b).2
  exact_mod_cast (show (grow a : ℝ) < (grow b : ℝ) by linarith only [h, lower_root, ha, hb])

private theorem lt_grow {n : ℕ} (hn : 1 < n) : n < grow n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n from hn)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := mul_lt_mul_of_pos_right lower_root hnpos
  have hfloor := (grow_bounds n).2
  exact_mod_cast (show (n : ℝ) < (grow n : ℝ) by linarith only [hn', h, hfloor])

private theorem grow_div_bound (n : ℕ) : grow n / 3 ≤ 3 * n / 5 := by
  have h := mul_le_mul_of_nonneg_right upper_root.le (by positivity : 0 ≤ (n : ℝ))
  have hn' : (5 : ℝ) * (grow n : ℝ) ≤ 9 * (n : ℝ) := by
    linarith only [h, (grow_bounds n).1]
  have hn'' : 5 * grow n ≤ 9 * n := by exact_mod_cast hn'
  omega

/-- The two growth steps land strictly between the consecutive multiples
of three at 3n - 3 and 3n. -/
private theorem grow_twice_not_dvd {n : ℕ} (hn : 0 < n) :
    ¬ 3 ∣ grow (grow n) := by
  have hss := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hspos : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hupper := mul_lt_mul_of_pos_left (grow_lt_mul hn) hspos
  have hlower := mul_lt_mul_of_pos_left (grow_bounds n).2 hspos
  rw [mul_add, mul_one] at hlower
  have hprod : Real.sqrt 3 * (Real.sqrt 3 * (n : ℝ)) = 3 * (n : ℝ) := by
    rw [← mul_assoc, ← pow_two, hss]
  have hu : (grow (grow n) : ℝ) < 3 * (n : ℝ) := by
    rw [hprod] at hupper
    exact (grow_bounds (grow n)).1.trans_lt hupper
  have hl : 3 * (n : ℝ) < (grow (grow n) : ℝ) + 3 := by
    rw [hprod] at hlower
    linarith only [hlower, (grow_bounds (grow n)).2, upper_root]
  have hu' : grow (grow n) < 3 * n := by exact_mod_cast hu
  have hl' : 3 * n < grow (grow n) + 3 := by exact_mod_cast hl
  omega

private theorem diverges_of_pair {n : ℕ} (hn : 1 < n)
    (h₁ : ¬ 3 ∣ n) (h₂ : ¬ 3 ∣ step n) :
    Tendsto (fun t : ℕ => (step^[t]) n) atTop atTop := by
  have hAll : ∀ t : ℕ, n + t ≤ (step^[t]) n ∧
      ¬ 3 ∣ (step^[t]) n ∧ ¬ 3 ∣ step ((step^[t]) n) := by
    intro t
    induction t with
    | zero => simpa using And.intro h₁ h₂
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hsize, hy, hsy⟩ := ih
      have hypos : 1 < (step^[t]) n := by omega
      have hlt : (step^[t]) n < step ((step^[t]) n) := by
        simpa [step, hy] using lt_grow hypos
      have hg : ¬ 3 ∣ grow ((step^[t]) n) := by simpa [step, hy] using hsy
      have hss : ¬ 3 ∣ step (step ((step^[t]) n)) := by
        simpa [step, hy, hg] using grow_twice_not_dvd (Nat.zero_lt_of_lt hypos)
      exact ⟨by omega, hsy, hss⟩
  rw [tendsto_atTop_atTop]
  intro B
  exact ⟨B, fun t ht => by have := (hAll t).1; omega⟩

private theorem tail_nondivergent {x : ℕ}
    (h : ¬ Tendsto (fun t : ℕ => (step^[t]) x) atTop atTop) (k : ℕ) :
    ¬ Tendsto (fun t : ℕ => (step^[t]) ((step^[k]) x)) atTop atTop := by
  intro htail
  apply h
  apply (tendsto_add_atTop_iff_nat k).mp
  simpa only [Function.iterate_add_apply] using htail

private theorem mem_nondivergent {N x : ℕ} :
    x ∈ nondivergent N ↔
      1 ≤ x ∧ x ≤ N ∧ ¬ Tendsto (fun t : ℕ => (step^[t]) x) atTop atTop := by
  classical
  simp [nondivergent, and_assoc]

/-- After excluding the start at 1, divide immediately or grow once and
then divide. Each branch is injective on these starting values. -/
private theorem count_bound (N : ℕ) :
    (nondivergent N).card ≤
      1 + (nondivergent (N / 3)).card + (nondivergent (3 * N / 5)).card := by
  classical
  let A := (nondivergent N).filter fun x => 3 ∣ x
  let B := (nondivergent N).filter fun x => ¬ 3 ∣ x ∧ 3 ∣ grow x
  have hcover : nondivergent N ⊆ insert 1 (A ∪ B) := by
    intro x hx
    obtain ⟨hpos, _, hnd⟩ := mem_nondivergent.mp hx
    by_cases hx1 : x = 1
    · simp [hx1]
    by_cases hx3 : 3 ∣ x
    · simp [A, hx, hx3]
    have hg3 : 3 ∣ grow x := by
      by_contra hh
      exact hnd (diverges_of_pair (by omega) hx3 (by simpa [step, hx3] using hh))
    simp [B, hx, hx3, hg3]
  have hA : A.card ≤ (nondivergent (N / 3)).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => x / 3)
    · intro x hx
      obtain ⟨hx, hx3⟩ := Finset.mem_filter.mp (show x ∈ A from hx)
      obtain ⟨hpos, hle, hnd⟩ := mem_nondivergent.mp hx
      change x / 3 ∈ nondivergent (N / 3)
      apply mem_nondivergent.mpr
      refine ⟨by omega, by omega, ?_⟩
      simpa [step, hx3] using tail_nondivergent hnd 1
    · intro x hx y hy heq
      have hx3 := (Finset.mem_filter.mp (show x ∈ A from hx)).2
      have hy3 := (Finset.mem_filter.mp (show y ∈ A from hy)).2
      dsimp at heq
      omega
  have hB : B.card ≤ (nondivergent (3 * N / 5)).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => grow x / 3)
    · intro x hx
      obtain ⟨hx, hx3, hg3⟩ := Finset.mem_filter.mp (show x ∈ B from hx)
      obtain ⟨hpos, hle, hnd⟩ := mem_nondivergent.mp hx
      have hn : 1 < x := by
        by_contra! h
        have : x = 1 := by omega
        subst x
        have hg : grow 1 = 1 := by
          unfold grow
          symm
          apply Nat.eq_sqrt'.2
          norm_num
        rw [hg] at hg3
        omega
      have hlt := lt_grow hn
      have hbound := grow_div_bound x
      have hit : (step^[2]) x = grow x / 3 := by
        simp [Function.iterate_succ_apply', step, hx3, hg3]
      change grow x / 3 ∈ nondivergent (3 * N / 5)
      apply mem_nondivergent.mpr
      refine ⟨by omega, by omega, ?_⟩
      simpa only [hit] using tail_nondivergent hnd 2
    · intro x hx y hy heq
      have hx3 := (Finset.mem_filter.mp (show x ∈ B from hx)).2.2
      have hy3 := (Finset.mem_filter.mp (show y ∈ B from hy)).2.2
      dsimp at heq
      exact grow_strictMono.injective (by omega)
  have hc := Finset.card_le_card hcover
  have hi := Finset.card_insert_le 1 (A ∪ B)
  have hu := Finset.card_union_le A B
  omega

private theorem count_bound_depth (d N : ℕ) :
    ((nondivergent N).card : ℝ) ≤ 2 ^ d - 1 + (14 / 15 : ℝ) ^ d * (N : ℝ) := by
  induction d generalizing N with
  | zero =>
    have h : (nondivergent N).card ≤ N := by
      classical
      unfold nondivergent
      simpa using Finset.card_filter_le (Finset.Icc 1 N) _
    simpa using (show ((nondivergent N).card : ℝ) ≤ (N : ℝ) by exact_mod_cast h)
  | succ d ih =>
    have hc : ((nondivergent N).card : ℝ) ≤
        1 + ((nondivergent (N / 3)).card : ℝ) +
          ((nondivergent (3 * N / 5)).card : ℝ) := by exact_mod_cast count_bound N
    have h₁ : ((N / 3 : ℕ) : ℝ) * 3 ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N 3
    have h₂ : ((3 * N / 5 : ℕ) : ℝ) * 5 ≤ 3 * (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (3 * N) 5
    have hp : 0 ≤ (14 / 15 : ℝ) ^ d := by positivity
    rw [pow_succ, pow_succ]
    nlinarith only [hc, ih (N / 3), ih (3 * N / 5),
      mul_le_mul_of_nonneg_right h₁ hp, mul_le_mul_of_nonneg_right h₂ hp]

end OMA.P_oeis_a306971

open Filter OMA.P_oeis_a306971 OMA.S_oeis_a306971 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306971.main := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hpow : Tendsto (fun d : ℕ => (14 / 15 : ℝ) ^ d) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  have hsmall := hd d le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ d / (ε / 2))
  refine ⟨max K 1, fun N hN => ?_⟩
  have hKle : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left K 1).trans hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (le_max_right K 1).trans hN
  have hlarge := (div_lt_iff₀ (by positivity : 0 < ε / 2)).1 (hK.trans_le hKle)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hNpos).2
  have hsmall' := mul_lt_mul_of_pos_right hsmall hNpos
  linarith only [count_bound_depth d N, hlarge, hsmall']
