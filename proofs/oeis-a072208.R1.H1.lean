import OMAReductions.R_oeis_a072208_R1

namespace OMA.R_oeis_a072208_R1

private def splitBase : ℕ → ℕ
  | 0 => 10
  | h + 1 =>
    let base := splitBase h
    base * base

private theorem splitBase_eq (h : ℕ) : splitBase h = 10 ^ (2 ^ h) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [splitBase, ih, pow_succ (2 : ℕ), Nat.mul_two, pow_add]

private def countEights : ℕ → ℕ → ℕ
  | 0, n => if n == 8 then 1 else 0
  | h + 1, n =>
    if n == 0 then 0 else
      let base := splitBase h
      countEights h (n % base) + countEights h (n / base)

private theorem countEights_eq (h n : ℕ) (hn : n < 10 ^ (2 ^ h)) :
    countEights h n = (Nat.digits 10 n).count 8 := by
  induction h generalizing n with
  | zero =>
    have hn' : n < 10 := by simpa using hn
    interval_cases n <;> decide
  | succ h ih =>
    by_cases hz : n = 0
    · simp [hz, countEights]
    have hpow : 10 ^ (2 ^ (h + 1)) = 10 ^ (2 ^ h) * 10 ^ (2 ^ h) := by
      rw [pow_succ, Nat.mul_two, pow_add]
    have hm : n % 10 ^ (2 ^ h) < 10 ^ (2 ^ h) := Nat.mod_lt _ (by positivity)
    have hd : n / 10 ^ (2 ^ h) < 10 ^ (2 ^ h) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).2 (hpow ▸ hn)
    simpa only [countEights, beq_iff_eq, hz, if_false, splitBase_eq, ih _ hm, ih _ hd] using
      (count_eights_split n (2 ^ h)).symm

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => !(countEights 10 (Nat.factorial (start + len)) == 54) && checkRange start len

private theorem checkRange_sound (start len k : ℕ) (hk : start ≤ k)
    (hlt : k < start + len) (hcheck : checkRange start len = true) :
    countEights 10 (Nat.factorial k) ≠ 54 := by
  induction len with
  | zero => omega
  | succ len ih =>
    have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases heq : k = start + len
    · simpa [heq] using hhead
    · exact ih (by omega) htail

set_option maxRecDepth 4096 in
private theorem factorialBound : Nat.factorial 399 < splitBase 10 :=
  Nat.le_of_ble_eq_true (by rfl)

set_option maxRecDepth 4096 in
private theorem checked0 : checkRange 0 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked20 : checkRange 20 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked40 : checkRange 40 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked60 : checkRange 60 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked80 : checkRange 80 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked100 : checkRange 100 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked120 : checkRange 120 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked140 : checkRange 140 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked160 : checkRange 160 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked180 : checkRange 180 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked200 : checkRange 200 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked220 : checkRange 220 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked240 : checkRange 240 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked260 : checkRange 260 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked280 : checkRange 280 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked300 : checkRange 300 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked320 : checkRange 320 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked340 : checkRange 340 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked360 : checkRange 360 20 = true := by rfl

set_option maxRecDepth 4096 in
private theorem checked380 : checkRange 380 20 = true := by rfl

private theorem allBlocksChecked (b : ℕ) (hb : b < 20) :
    checkRange (b * 20) 20 = true := by
  interval_cases b
  · exact checked0
  · exact checked20
  · exact checked40
  · exact checked60
  · exact checked80
  · exact checked100
  · exact checked120
  · exact checked140
  · exact checked160
  · exact checked180
  · exact checked200
  · exact checked220
  · exact checked240
  · exact checked260
  · exact checked280
  · exact checked300
  · exact checked320
  · exact checked340
  · exact checked360
  · exact checked380

end OMA.R_oeis_a072208_R1

open OMA.R_oeis_a072208_R1

-- Step H1 of reduction oeis-a072208.R1 (reductions/oeis-a072208.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a072208_R1.H1 := by
  intro k hk
  have hbound : Nat.factorial k < 10 ^ (2 ^ 10 : ℕ) := by
    rw [← splitBase_eq]
    exact (Nat.factorial_le (by omega : k ≤ 399)).trans_lt factorialBound
  rw [← countEights_eq 10 _ hbound]
  exact checkRange_sound (k / 20 * 20) 20 k (by omega) (by omega)
    (allBlocksChecked (k / 20) (by omega))
