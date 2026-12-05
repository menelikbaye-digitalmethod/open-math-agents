import OMAStatements.S_oeis_a131011

/-!
# Comparing the two orders of decimal base change

Write d for the leading decimal exponent of m. In a base b ≥ 10 the
digit polynomial lies between b^d and 10b^d. From m = 100 onward d ≥ 2,
so multiplying the argument by 10 absorbs the upper constant at each step.
Meanwhile the reverse order starts this range above 10^48. Both estimates
then use the same product of exponents, independent of their order.
-/

namespace DungeonComparison
open OMA.S_oeis_a131011

private theorem digits_bound (m b : ℕ) (hm : 0 < m) (hb : 10 ≤ b) :
    b^(Nat.log 10 m) ≤ readBase m b ∧ readBase m b < 10*b^(Nat.log 10 m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < 10
    · unfold readBase
      rw [Nat.digits_of_lt 10 m (by omega) hs, Nat.log_of_lt hs]
      simpa [Nat.ofDigits] using (And.intro (show 1 ≤ m by omega) hs)
    · have hq : 0 < m/10 := by omega
      obtain ⟨hl,hu⟩ := ih (m/10) (by omega) hq
      have eqn : readBase m b = m%10 + b*readBase (m/10) b := by
        unfold readBase
        rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega : m ≠ 0), Nat.ofDigits_cons]
      rw [eqn, Nat.log_of_one_lt_of_le (by decide : 1<10) (by omega : 10 ≤ m), pow_succ']
      have hl' := Nat.mul_le_mul_left b hl
      have hu' := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hu)
      rw [Nat.mul_succ] at hu'
      constructor
      · omega
      · rw [← Nat.mul_assoc, Nat.mul_comm 10 b, Nat.mul_assoc]
        omega

private theorem base_le (m b : ℕ) (hm : 10 ≤ m) (hb : 10 ≤ b) : b ≤ readBase m b := by
  have hd : 1 ≤ Nat.log 10 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  exact (show b ≤ b^(Nat.log 10 m) by
    simpa using Nat.pow_le_pow_right (by omega : 0<b) hd).trans (digits_bound m b (by omega) hb).1

private theorem initial_upper (r : ℕ) (hr : r ≤ 90) (b : ℕ) (hb : 10 ≤ b) :
    ascending r b ≤ 10^r*b := by
  induction r generalizing b with
  | zero => simp [ascending]
  | succ r ih =>
    have hi : 10 ≤ 10+r := by omega
    have hd : Nat.log 10 (10+r) = 1 := by
      rw [Nat.log_of_one_lt_of_le (by decide : 1<10) hi, Nat.log_of_lt (by omega)]
    have hu := (digits_bound (10+r) b (by omega) hb).2
    rw [hd, pow_one] at hu
    calc
      ascending (r+1) b = ascending r (readBase (10+r) b) := rfl
      _ ≤ 10^r*readBase (10+r) b := ih (by omega) _ (hb.trans (base_le _ _ hi hb))
      _ ≤ 10^r*(10*b) := Nat.mul_le_mul_left _ hu.le
      _ = 10^(r+1)*b := by rw [pow_succ, Nat.mul_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem reverse_start : 10^48 ≤ descending 90 10 := by decide +kernel

private theorem product_bounds (r : ℕ) (hr : 90 ≤ r) :
    ∃ D : ℕ, 1 ≤ D ∧ (90 < r → 2 ≤ D) ∧
      (∀ b : ℕ, 10 ≤ b → ascending r b ≤ 10^90*(10*b)^D) ∧
      (10^48)^D ≤ descending r 10 := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨1, by decide, by omega, ?_, by simpa using reverse_start⟩
    intro b hb
    simpa using (initial_upper 90 (by decide) b hb).trans
      (Nat.mul_le_mul_left (10^90) (show b ≤ 10*b by omega))
  | succ r hr ih =>
    obtain ⟨D,hD,_,ha,hg⟩ := ih
    let d := Nat.log 10 (10+r)
    have hd : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by change 100 ≤ 10+r; omega)
    have hD' : 2 ≤ d*D := le_trans hd (by simpa using Nat.mul_le_mul_left d hD)
    have start : 10 ≤ descending r 10 := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)^48) hD
      rw [pow_one] at h
      exact le_trans (by decide : 10 ≤ (10:ℕ)^48) (h.trans hg)
    refine ⟨d*D, by omega, fun _ => hD', ?_, ?_⟩
    · intro b hb
      let v := readBase (10+r) b
      have hv : b ≤ v := base_le _ _ (by omega) hb
      have hu : v < 10*b^d := (digits_bound _ _ (by omega) hb).2
      have hh : 10*v ≤ (10*b)^d := calc
        10*v ≤ 100*b^d := by omega
        _ ≤ 10^d*b^d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<10) hd)
        _ = (10*b)^d := (Nat.mul_pow ..).symm
      exact (ha v (hb.trans hv)).trans (by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh D))
    · change (10^48)^(d*D) ≤ readBase (10+r) (descending r 10)
      rw [Nat.mul_comm d D, pow_mul]
      exact (Nat.pow_le_pow_left hg d).trans (digits_bound _ _ (by omega) start).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem small : ∀ r : Fin 91, ascending r.val 10 ≤ descending r.val 10 := by decide +kernel

theorem compare_orders (r : ℕ) : ascending r 10 ≤ descending r 10 := by
  by_cases hr : r ≤ 90
  · exact small ⟨r,by omega⟩
  obtain ⟨D,_,hD,ha,hg⟩ := product_bounds r (by omega)
  have hd := hD (by omega)
  have h : 10^90*(10*10)^D ≤ ((10:ℕ)^48)^D := by
    change 10^90*(10^2)^D ≤ ((10:ℕ)^48)^D
    rw [← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (ha 10 (by decide)).trans (h.trans hg)

end DungeonComparison

theorem OMA.solution : type_of% @OMA.S_oeis_a131011.main := by
  intro k
  exact DungeonComparison.compare_orders (k+1)
