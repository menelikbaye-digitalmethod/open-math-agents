import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! A lower bound for the repeated prime dividing the Fermat number. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic (twoIndicesRequireThree)

namespace FermatCarrier1052

/-- For a candidate below 2424833, its multiplier times the scale is at most 2424831. -/
def excludesSmallFactors (k : ℕ) : Bool :=
  let scale := 2 ^ (k + 2)
  (List.range (2424831 / scale + 1)).all fun j =>
    let w := j * scale + 1
    w % 3 != 2 || Nat.fermatNumber k % w != 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem checkIndices {k : ℕ} (low : 7 ≤ k) (high : k ≤ 19)
    (skip11 : k ≠ 11) (skip12 : k ≠ 12) : excludesSmallFactors k = true := by
  interval_cases k <;> first | contradiction | decide +kernel

theorem factorLowerBound {w k : ℕ} (prime : w.Prime) (res : w % 3 = 2)
    (dvdF : w ∣ Nat.fermatNumber k) (low : 7 ≤ k)
    (skip11 : k ≠ 11) (skip12 : k ≠ 12) : 2424833 ≤ w := by
  by_contra! small
  obtain ⟨j, form⟩ := Nat.fermat_primeFactors_one_lt k w (by omega) prime dvdF
  have step : 2 ^ (k + 2) ≤ w - 1 := by
    apply Nat.le_of_dvd (by have := prime.one_lt; omega)
    exact ⟨j, by rw [form, Nat.add_sub_cancel, Nat.mul_comm]⟩
  have high : k ≤ 19 := by
    by_contra! big
    have bound : (2 : ℕ) ^ 22 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at bound
    omega
  have idx : j ∈ List.range (2424831 / 2 ^ (k + 2) + 1) := by
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have row := checkIndices low high skip11 skip12
  unfold excludesSmallFactors at row
  have miss := List.all_eq_true.mp row j idx
  simp [← form, res, Nat.mod_eq_zero_of_dvd dvdF] at miss

end FermatCarrier1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hn n2 n5 S spec large y z k m w pair yz smallY low odd eq mem res dvdF
  have simple (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (small : p < 25000) : ¬p ^ 2 ∣ n := by
    intro sq
    exact (Nat.not_le_of_gt small) (large p ((spec p).2 ⟨hp, p2, sq⟩))
  have card : S.card = 2 := by simp [pair, yz.ne]
  have skip : ¬(k = 11 ∨ k = 12) := by
    intro idx
    have three := twoIndicesRequireThree hn n2 n5
      (simple 3 (by decide) (by decide) (by decide))
      (simple 5 (by decide) (by decide) (by decide)) spec odd eq idx
    omega
  obtain ⟨skip11, skip12⟩ := not_or.mp skip
  have bound := FermatCarrier1052.factorLowerBound ((spec w).1 mem).1 res dvdF low skip11 skip12
  have wz : w = z := by
    rw [pair, Finset.mem_insert, Finset.mem_singleton] at mem
    omega
  exact ⟨wz, wz ▸ bound, skip11, skip12⟩
