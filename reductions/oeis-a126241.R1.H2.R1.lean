import OMAReductions.R_oeis_a126241_R1

namespace OMA.R_oeis_a126241_R1_H2_R1

open OMA.S_oeis_a126241

def H1 : Prop := ∀ start depth : ℕ, 2 ≤ start → 26 < depth → IsCoefTime start depth →
    start ≤ oddSteps start depth → T^[depth] start < start

def H2 : Prop := ∀ start depth : ℕ, 2 ≤ start → 26 < depth → IsCoefTime start depth →
    let odds := oddSteps start depth
    odds < start → 3 * 2 ^ depth < 4 * 3 ^ odds →
    start ≤ odds * 3 ^ odds / (3 * (2 ^ depth - 3 ^ odds)) → T^[depth] start < start

theorem count_succ (start depth : ℕ) :
    oddSteps start (depth + 1) = oddSteps start depth +
      (if T^[depth] start % 2 = 1 then 1 else 0) := by
  by_cases parity : T^[depth] start % 2 = 1 <;>
    simp [oddSteps, Finset.range_add_one, Finset.filter_insert, parity]

theorem odd_count_at_crossing {start depth : ℕ} (first : IsCoefTime start depth) :
    oddSteps start depth = Nat.log 3 (2 ^ depth - 1) := by
  cases depth with
  | zero => simp [IsCoefTime, oddSteps] at first
  | succ depth =>
    have increasing : oddSteps start depth ≤ oddSteps start (depth + 1) := by
      rw [count_succ]; omega
    have previous := (first.2 depth (by omega)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) increasing)
    have crosses := first.1
    have nonzero : 2 ^ (depth + 1) - 1 ≠ 0 := by
      have positive : 0 < 3 ^ oddSteps start (depth + 1) := by positivity
      omega
    apply Nat.le_antisymm
    · exact (Nat.le_log_iff_pow_le (by decide) nonzero).mpr (by omega)
    · apply Nat.le_of_lt_succ
      apply (Nat.log_lt_iff_lt_pow (by decide) nonzero).mpr
      rw [pow_succ 2, pow_succ 3]; omega

theorem affine_bound (start depth : ℕ)
    (prior_coeffs : ∀ earlier < depth, 2 ^ earlier ≤ 3 ^ oddSteps start earlier) :
    3 * (2 ^ depth * T^[depth] start) ≤
      (3 * start + oddSteps start depth) * 3 ^ oddSteps start depth := by
  induction depth with
  | zero => simp [oddSteps]
  | succ depth induction =>
    have previous := induction (fun earlier less => prior_coeffs earlier (by omega))
    have coefficient := prior_coeffs depth (by omega)
    have step : 2 ^ (depth + 1) * T^[depth + 1] start =
        2 ^ depth * (2 * T (T^[depth] start)) := by
      rw [pow_succ, Function.iterate_succ_apply']; ring
    by_cases even : T^[depth] start % 2 = 0
    · have parity : T^[depth] start % 2 ≠ 1 := by omega
      have twice : 2 * T (T^[depth] start) = T^[depth] start := by
        simp only [T, if_pos even]; omega
      simpa only [step, twice, count_succ, if_neg parity, Nat.add_zero] using previous
    · have parity : T^[depth] start % 2 = 1 := by omega
      have twice : 2 * T (T^[depth] start) = 3 * T^[depth] start + 1 := by
        simp only [T, if_neg even]; omega
      rw [step, twice, count_succ, if_pos parity, pow_succ]
      calc
        3 * (2 ^ depth * (3 * T^[depth] start + 1)) =
            3 * (3 * (2 ^ depth * T^[depth] start)) + 3 * 2 ^ depth := by ring
        _ ≤ 3 * ((3 * start + oddSteps start depth) * 3 ^ oddSteps start depth) +
            3 * 3 ^ oddSteps start depth := by omega
        _ = _ := by ring

theorem counterexample_bound {start depth : ℕ} (first : IsCoefTime start depth)
    (no_drop : start ≤ T^[depth] start) :
    start * (3 * (2 ^ depth - 3 ^ oddSteps start depth)) ≤
      oddSteps start depth * 3 ^ oddSteps start depth := by
  let odds := oddSteps start depth
  have bound := affine_bound start depth first.2
  have lower : 3 * (2 ^ depth * start) ≤ 3 * (2 ^ depth * T^[depth] start) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ no_drop)
  have cancel : start * (3 * (2 ^ depth - 3 ^ odds)) + 3 * start * 3 ^ odds =
      3 * (2 ^ depth * start) := by
    calc
      _ = 3 * start * ((2 ^ depth - 3 ^ odds) + 3 ^ odds) := by ring
      _ = _ := by rw [Nat.sub_add_cancel first.1.le]; ring
  have upper : (3 * start + odds) * 3 ^ odds =
      odds * 3 ^ odds + 3 * start * 3 ^ odds := by ring
  change start * (3 * (2 ^ depth - 3 ^ odds)) ≤ odds * 3 ^ odds
  exact (Nat.add_le_add_iff_right (n := 3 * start * 3 ^ odds)).mp (by
    rw [cancel, ← upper]; exact lower.trans bound)

theorem depth_bound {start depth : ℕ} (first : IsCoefTime start depth)
    (no_drop : start ≤ T^[depth] start) :
    let odds := Nat.log 3 (2 ^ depth - 1)
    start ≤ odds * 3 ^ odds / (3 * (2 ^ depth - 3 ^ odds)) := by
  rw [← odd_count_at_crossing first]
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 3)
    (Nat.sub_pos_of_lt first.1))).mpr (counterexample_bound first no_drop)

private theorem small_powers : ∀ depth : Fin 27,
    let odds := Nat.log 3 (2 ^ depth.val - 1)
    odds * 3 ^ odds / (3 * (2 ^ depth.val - 3 ^ odds)) ≤ 31 := by decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem small_orbits : ∀ start : Fin 32, ∀ depth : Fin 27, 2 ≤ start.val →
    T^[depth.val] start.val < start.val ∨ 2 ^ depth.val ≤ 3 ^ oddSteps start.val depth.val ∨
    ∃ earlier : Fin depth.val, 3 ^ oddSteps start.val earlier.val < 2 ^ earlier.val := by decide

theorem first_drop_through_26 {start depth : ℕ} (positive : 2 ≤ start) (short : depth ≤ 26)
    (first : IsCoefTime start depth) : T^[depth] start < start := by
  by_contra! no_drop
  let time : Fin 27 := ⟨depth, by omega⟩
  have small := (depth_bound first no_drop).trans (small_powers time)
  rcases small_orbits ⟨start, by omega⟩ time positive with done | later | ⟨earlier, early⟩
  · exact (Nat.not_lt.mpr no_drop) done
  · exact (Nat.not_le.mpr first.1) later
  · exact (Nat.not_lt.mpr (first.2 earlier.val earlier.isLt)) early

theorem main : H1 → H2 → OMA.R_oeis_a126241_R1.H2 := by
  intro small_start close_powers
  have drops (start depth : ℕ) (positive : 2 ≤ start) (first : IsCoefTime start depth) :
      T^[depth] start < start := by
    by_cases short : depth ≤ 26
    · exact first_drop_through_26 positive short first
    by_cases small : start ≤ oddSteps start depth
    · exact small_start start depth positive (by omega) first small
    by_contra! no_drop
    let odds := oddSteps start depth
    have gap := Nat.sub_pos_of_lt first.1
    have bound := counterexample_bound first no_drop
    have cut : 3 * (2 ^ depth - 3 ^ odds) < 3 ^ odds := by
      by_contra! wide
      have large := Nat.mul_le_mul_left start wide
      have strict : odds * 3 ^ odds < start * 3 ^ odds :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge small) (by positivity)
      exact (Nat.not_lt_of_ge (large.trans bound)) strict
    have restore := Nat.sub_add_cancel first.1.le
    change 3 * (2 ^ depth - 3 ^ oddSteps start depth) < 3 ^ oddSteps start depth at cut
    have close : 3 * 2 ^ depth < 4 * 3 ^ oddSteps start depth := by omega
    have size := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 3) gap)).mpr bound
    exact (Nat.not_lt.mpr no_drop) (close_powers start depth positive (by omega) first
      (Nat.lt_of_not_ge small) close size)
  intro start positive depth
  refine ⟨?_, drops start depth positive⟩
  intro first earlier less
  by_contra! early
  classical
  have exists_time : ∃ time : ℕ, 3 ^ oddSteps start time < 2 ^ time := ⟨earlier, early⟩
  let time := Nat.find exists_time
  have coefficient : IsCoefTime start time := ⟨Nat.find_spec exists_time, fun index below =>
    Nat.le_of_not_gt (Nat.find_min exists_time below)⟩
  have after_zero : 1 ≤ time := by
    by_contra! zero
    have same : time = 0 := by omega
    have impossible := coefficient.1
    simp [same, oddSteps] at impossible
  have before : time < depth := (Nat.find_min' exists_time early).trans_lt less
  exact (Nat.not_lt.mpr (first.2.2 time after_zero before)) (drops start time positive coefficient)

theorem hypotheses_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a126241_R1.H2 := by
  constructor
  · rintro ⟨small, close⟩; exact main small close
  · intro all_cases
    constructor
    · intro start depth positive long first small; exact (all_cases start positive depth).2 first
    · intro start depth positive long first odds larger near bound; exact (all_cases start positive depth).2 first

end OMA.R_oeis_a126241_R1_H2_R1
