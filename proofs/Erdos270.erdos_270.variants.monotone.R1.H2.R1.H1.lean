import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1
import Mathlib

/-!
# A telescoping bound and a triangular growth criterion for Erdős 270
-/

open scoped BigOperators
open Filter

namespace E270

noncomputable def term (f : ℕ → ℕ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ) / ((j + f j).factorial : ℝ)

private theorem term_nonneg (f : ℕ → ℕ) (j : ℕ) : 0 ≤ term f j := by
  unfold term
  positivity

private theorem factorial_ratio_step (k j : ℕ) (hk : 0 < k) :
    (j.factorial : ℝ) / ((j + (k + 1)).factorial : ℝ) =
      (j.factorial : ℝ) / ((k : ℝ) * ((j + k).factorial : ℝ)) -
        ((j + 1).factorial : ℝ) / ((k : ℝ) * ((j + 1 + k).factorial : ℝ)) := by
  rw [show j + (k + 1) = j + k + 1 by omega,
    show j + 1 + k = j + k + 1 by omega, Nat.factorial_succ (j + k),
    Nat.factorial_succ j]
  push_cast
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hfR : ((j + k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero _)
  have hsR : (j : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem sum_range_le_tail_bound (f : ℕ → ℕ) (hm : Monotone f) (n : ℕ)
    (hK : 2 ≤ f (n + 1)) (m : ℕ) :
    ∑ i ∈ Finset.range m, term f (n + 1 + i) ≤
      ((n + 1).factorial : ℝ) /
        (((f (n + 1) - 1 : ℕ) : ℝ) * ((n + f (n + 1)).factorial : ℝ)) := by
  let k := f (n + 1) - 1
  let a (i : ℕ) : ℝ :=
    ((n + 1 + i).factorial : ℝ) / ((k : ℝ) * ((n + 1 + i + k).factorial : ℝ))
  have hk : 0 < k := by dsimp [k]; omega
  have ha (i : ℕ) : 0 ≤ a i := by
    dsimp only [a]
    positivity
  have hle (i : ℕ) : term f (n + 1 + i) ≤ a i - a (i + 1) := by
    have hfi : f (n + 1) ≤ f (n + 1 + i) := hm (by omega)
    have hki : k + 1 ≤ f (n + 1 + i) := by dsimp [k]; omega
    have hd : ((n + 1 + i + (k + 1)).factorial : ℝ) ≤
        ((n + 1 + i + f (n + 1 + i)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.add_le_add_left hki (n + 1 + i))
    calc
      term f (n + 1 + i) ≤
          ((n + 1 + i).factorial : ℝ) / ((n + 1 + i + (k + 1)).factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = a i - a (i + 1) := by
        simpa only [a, ← Nat.add_assoc] using factorial_ratio_step k (n + 1 + i) hk
  have hsum : ∑ i ∈ Finset.range m, (a i - a (i + 1)) = a 0 - a m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  calc
    ∑ i ∈ Finset.range m, term f (n + 1 + i) ≤
        ∑ i ∈ Finset.range m, (a i - a (i + 1)) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = a 0 - a m := hsum
    _ ≤ a 0 := sub_le_self _ (ha m)
    _ = _ := by
      dsimp only [a, k]
      rw [Nat.add_zero, show n + 1 + (f (n + 1) - 1) = n + f (n + 1) by omega]

theorem tail_bound (f : ℕ → ℕ) (hm : Monotone f) (n : ℕ) (hK : 2 ≤ f (n + 1)) :
    (∑' i : ℕ, term f (n + 1 + i)) ≤
      ((n + 1).factorial : ℝ) /
        (((f (n + 1) - 1 : ℕ) : ℝ) * ((n + f (n + 1)).factorial : ℝ)) :=
  Real.tsum_le_of_sum_range_le (fun i ↦ term_nonneg f (n + 1 + i))
    (sum_range_le_tail_bound f hm n hK)

theorem summable_terms (f : ℕ → ℕ) (hm : Monotone f) (hf : Tendsto f atTop atTop) :
    Summable (fun i => term f (i + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hf 2)
  have hN' : 2 ≤ f (N + 1) := hN (N + 1) (Nat.le_succ N)
  have hTail : Summable (fun i ↦ term f (N + 1 + i)) :=
    summable_of_sum_range_le (fun i ↦ term_nonneg f (N + 1 + i))
      (sum_range_le_tail_bound f hm N hN')
  apply (summable_nat_add_iff (f := fun i ↦ term f (i + 1)) N).1
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hTail

end E270

theorem E270.telescoping_bound : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1.H1 := by
  intro f hm hf
  refine ⟨E270.summable_terms f hm hf, ?_⟩
  intro n hn
  simpa only [E270.term, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    E270.tail_bound f hm n hn

namespace E270

/-- Every monotone divergent length sequence that reaches the triangular numbers
infinitely often gives an irrational series. -/
theorem irrational_of_triangular_growth (f : ℕ → ℕ) (hm : Monotone f)
    (hf : Tendsto f atTop atTop) (h : ∃ᶠ n in atTop, n*(n-1) ≤ 2*f n) :
    Irrational (Erdos270.series f) :=
  OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1.irrational_of_triangular
    E270.telescoping_bound f hm hf h

/-- In particular the series with length n² has irrational sum. -/
theorem irrational_square_length : Irrational (Erdos270.series (fun n => n^2)) := by
  apply irrational_of_triangular_growth
  · exact fun _ _ h => Nat.pow_le_pow_left h 2
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  · apply Filter.Eventually.frequently
    filter_upwards with n
    have h := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    nlinarith

end E270

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1.H1 :=
  E270.telescoping_bound
