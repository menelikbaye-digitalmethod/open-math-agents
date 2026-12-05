import OMAReductions.R_Erdos663_erdos_663_R1

namespace Erdos663Bridge

open Filter Asymptotics

theorem bridge : OMA.R_Erdos663_erdos_663_R1.H1 := by
  intro h k hk
  classical
  choose N hN using fun m : ℕ => h k hk (m + 1) (by omega)
  let M : ℕ → ℕ := fun m => (∑ j ∈ Finset.range (m + 1), N j) + m
  have hMmono : Monotone M := by
    intro a b hab
    have : (∑ j ∈ Finset.range (a + 1), N j) ≤ ∑ j ∈ Finset.range (b + 1), N j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    simp only [M]
    omega
  have hNM : ∀ m, N m ≤ M m := by
    intro m
    have : N m ≤ ∑ j ∈ Finset.range (m + 1), N j :=
      Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    simp only [M]
    omega
  have hmM : ∀ m, m ≤ M m := fun m => by simp only [M]; omega
  let mm : ℕ → ℕ := fun n => Nat.findGreatest (fun m => M m ≤ n) n
  let error : ℕ → ℝ := fun n => 1 / ((mm n : ℝ) + 1)
  refine ⟨error, ?_, ?_⟩
  · rw [isLittleO_one_iff]
    have hmm : Tendsto (fun n => (mm n : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨M ⌈b⌉₊, fun n hn => ?_⟩
      have h1 : ⌈b⌉₊ ≤ mm n :=
        Nat.le_findGreatest ((hmM _).trans hn) hn
      exact (Nat.le_ceil b).trans (by exact_mod_cast h1)
    have h2 : Tendsto (fun n => (mm n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 hmm
    have h3 := h2.inv_tendsto_atTop
    simp only [error, one_div]
    exact h3
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn
    have hspec : M (mm n) ≤ n :=
      Nat.findGreatest_spec (P := fun m => M m ≤ n) (Nat.zero_le n) hn
    obtain ⟨q, hq, hqd, hqlt⟩ := hN (mm n) n ((hNM _).trans hspec)
    have hqP : ¬ q ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := by
      rw [Prime.dvd_finset_prod_iff hq.prime]
      rintro ⟨i, hi, hdi⟩
      exact hqd i hi hdi
    have hex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := ⟨q, hq, hqP⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_, ?_⟩
    · intro p hp hpd
      exact Nat.find_min' hex ⟨hp, hpd⟩
    · have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨hq, hqP⟩
      have hcast : ((mm n + 1 : ℕ) : ℝ) = (mm n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hqlt
      calc (Nat.find hex : ℝ) ≤ q := by exact_mod_cast hle
        _ < (1 + error n) * Real.log n := hqlt

end Erdos663Bridge

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1.H1 := Erdos663Bridge.bridge
