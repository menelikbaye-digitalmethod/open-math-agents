import OMAStatements.S_mo_504014
import Mathlib

open Filter Finset OMA.S_mo_504014
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504014.main) := fun H => by
  let a (n : ℕ) := if n = 0 then 2 else 6
  have hG : tailGcd a 0 = 2 := IsGreatest.csSup_eq
    ⟨fun n _ => by cases n <;> norm_num [a], fun d hd => Nat.le_of_dvd (by decide : 0 < a 0) (hd 0 (by decide))⟩
  have ev := eventually_ne_atTop 0
  have ⟨N, hN⟩ := eventually_atTop.1 (H a (fun n => by cases n <;> norm_num [a])
    ((((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)).const_div_atTop 6).congr'
      (ev.mono fun n hn => by simp [a, hn]))
    ⟨1, by norm_num, tendsto_const_nhds.congr' (ev.mono fun n hn => by norm_num [a, hn])⟩ (Or.inr (by rw [hG]; decide)))
  have ⟨_, e, he⟩ := (show (∑ i ∈ range (2 * N + 2), a i) % (2 * tailGcd a 0) = 0 by
    rw [hG, sum_range_succ']; simp [a]; omega) ▸ (hN (2 * N + 2) (by omega)).1
  rw [sum_range_succ'] at he
  have : (6 : ℤ) ∣ ∑ i ∈ range (2 * N + 1), if e (i + 1) then (a (i + 1) : ℤ) else -(a (i + 1) : ℤ) :=
    dvd_sum fun i _ => by cases h : e (i + 1) <;> norm_num [a, h]
  rw [show (a 0 : ℤ) = 2 by decide] at he
  cases h : e 0 <;> simp [h] at he <;> omega
