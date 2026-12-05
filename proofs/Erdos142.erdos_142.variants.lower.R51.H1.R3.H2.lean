import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3
import Mathlib

namespace OMACoverN51
open Finset

private lemma avg (N : ℕ) (hN : 0 < N) (A U : Finset ℕ) (hU : U ⊆ Icc 1 N) (hA : A ⊆ Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter fun x => ∃ a ∈ A, x + t = a + N).card * (2 * N) := by
  by_contra h; push Not at h
  have hsum : ∑ t ∈ range (2 * N), (U.filter fun x => ∃ a ∈ A, x + t = a + N).card = U.card * A.card := by
    simp_rw [card_filter]; rw [sum_comm]
    have hx : ∀ x ∈ U, ∑ t ∈ range (2 * N), (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := fun x hxU => by
      have hxb := mem_Icc.mp (hU hxU); rw [← card_filter]
      exact card_bij (fun t _ => x + t - N)
        (fun t ht => by obtain ⟨a, ha, e⟩ := (mem_filter.mp ht).2; rwa [show x + t - N = a by omega])
        (fun t ht t' ht' e => by obtain ⟨_, _, _⟩ := (mem_filter.mp ht).2; obtain ⟨_, _, _⟩ := (mem_filter.mp ht').2; omega)
        (fun a ha => by have := mem_Icc.mp (hA ha); exact ⟨a + N - x, mem_filter.mpr ⟨mem_range.mpr (by omega), a, ha, by omega⟩, by omega⟩)
    rw [sum_congr rfl hx]; simp
  have hlt := sum_lt_sum_of_nonempty (s := range (2 * N)) (nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
  rw [← sum_mul, hsum, sum_const, card_range, smul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

private lemma greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Icc 1 N).filter fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N).card : ℝ) ≤
        N * (1 - (A.card : ℝ) / (2 * N)) ^ n := fun n => by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    set U := (Icc 1 N).filter fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N
    obtain ⟨t0, ht0⟩ := avg N hN A U (filter_subset _ _) hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Icc 1 N).filter (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N) =
        U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x; simp only [mem_filter, U, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]; tauto
    rw [hset]
    have hNR : (0 : ℝ) < N := by positivity
    have h1 : (U.card : ℝ) * A.card ≤ ((U.filter fun x => ∃ a ∈ A, x + t0 = a + N).card : ℝ) * (2 * N) := by exact_mod_cast ht0
    have h2 : ((U.filter fun x => ∃ a ∈ A, x + t0 = a + N).card : ℝ) +
        ((U.filter fun x => ¬ ∃ a ∈ A, x + t0 = a + N).card : ℝ) = U.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := U) (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hle : (A.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hA).trans (by simp)
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have h3 : ((U.filter fun x => ¬ ∃ a ∈ A, x + t0 = a + N).card : ℝ) ≤ U.card * (1 - (A.card : ℝ) / (2 * N)) := by
      have : (U.card : ℝ) * A.card / (2 * N) ≤ _ := (div_le_iff₀ (by positivity)).mpr h1
      linarith [show (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * N)) = U.card - U.card * A.card / (2 * N) by ring]
    calc _ ≤ U.card * (1 - (A.card : ℝ) / (2 * N)) := h3
      _ ≤ (N * (1 - (A.card : ℝ) / (2 * N)) ^ n) * (1 - (A.card : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_right ht hr0
      _ = _ := by ring

end OMACoverN51

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3 A hA hne
  classical
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by positivity
  have hAb : ∀ y ∈ A, 1 ≤ y ∧ y ≤ N := fun y hy => mem_Icc.mp (hA hy)
  set A' := A.image fun y => N + 1 - y
  have hA'sub : A' ⊆ Icc 1 N := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; have := hAb y hy; rw [mem_Icc]; omega
  have hA'card : A'.card = A.card := card_image_of_injOn fun y hy y' hy' h => by
    have := hAb y hy; have := hAb y' hy'; omega
  have hcpos : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hcle : (A.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hA).trans (by simp)
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNR]
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  set n := ⌊2 * (N : ℝ) * Real.log N / A.card⌋₊ + 1
  have hn_gt : 2 * (N : ℝ) * Real.log N / A.card < n := by push_cast [n]; exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ 2 * N * Real.log N / A.card + 1 := by
    push_cast [n]; linarith [Nat.floor_le (show 0 ≤ 2 * (N : ℝ) * Real.log N / A.card by positivity)]
  obtain ⟨t, ht⟩ := OMACoverN51.greedy N hNpos A' hA'sub n
  rw [hA'card] at ht
  refine ⟨n, ?_, t, ?_⟩
  · have h2 := mul_le_mul_of_nonneg_right hn_le hcpos.le
    rw [add_mul, div_mul_cancel₀ _ hcpos.ne', one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hNR.le]
  · have hρ : Real.log (N : ℝ) < n * ((A.card : ℝ) / (2 * N)) := by
      have := (div_lt_iff₀ hcpos).mp hn_gt
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hpow : (1 - (A.card : ℝ) / (2 * N)) ^ n < Real.exp (-Real.log N) :=
      calc _ ≤ Real.exp (-((A.card : ℝ) / (2 * N))) ^ n :=
            pow_le_pow_left₀ hr0 (by linarith [Real.add_one_le_exp (-((A.card : ℝ) / (2 * N)))]) _
        _ = Real.exp (n * -((A.card : ℝ) / (2 * N))) := (Real.exp_nat_mul _ _).symm
        _ < _ := Real.exp_lt_exp.mpr (by linarith)
    have hsmall : (((Icc 1 N).filter fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N).card : ℝ) < 1 :=
      calc _ ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := ht
        _ < N * Real.exp (-Real.log N) := mul_lt_mul_of_pos_left hpow hNR
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hNR, mul_inv_cancel₀ hNR.ne']
    have hzero : ((Icc 1 N).filter fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N) = ∅ :=
      card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hsmall))
    intro x hx; have := mem_Icc.mp hx
    by_contra hno
    have hmem : N + 1 - x ∈ (Icc 1 N).filter fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N := by
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), fun i ⟨a, ha, e⟩ => hno ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha; have := hAb y hy; exact ⟨i, y, hy, by omega⟩
    rw [hzero] at hmem; exact notMem_empty _ hmem
