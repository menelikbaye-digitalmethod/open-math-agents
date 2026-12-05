import OMAStatements.S_oeis_a124689
import Mathlib.Tactic

/-!
# Reduction of OEIS A124689 (the digits of `n` occur in the decimal expansion of `e ^ n`)

`OMA.S_oeis_a124689.main` states the conjecture of the entry: for every `n >= 1` the decimal digits of
`n` occur as a block in the decimal expansion of `e ^ n`. `DigitsAppear` allows any `k : ℤ`, so the block
may sit in the fractional part or in the integer part.

The five cases `n = 1, ..., 5` are proved here from Mathlib's 20-digit bound `Real.exp_one_near_20` on `e`
(`e ^ n` is bounded by raising the rational interval for `e` to the `n`-th power), and the open remainder is
split by the parity of the exponent:

* `H1`: the claim for every odd `n >= 6`.
* `H2`: the claim for every even `n >= 6`.

Both hypotheses are open. The statement is a normality-type assertion about `e ^ n`: it needs each specific
digit block to occur in each specific transcendental number `e ^ n`, and no such digit-block occurrence
theorem is known for any `e ^ n`.
-/

namespace OMA.R_oeis_a124689_R1

open OMA.S_oeis_a124689

/-- The claim for odd exponents `n >= 6`. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → Odd n → DigitsAppear n (Real.exp n)

/-- The claim for even exponents `n >= 6`. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → Even n → DigitsAppear n (Real.exp n)

/-- A rational interval for `e ^ m`, from the 20-digit bound on `e`. -/
lemma exp_bounds (m : ℕ) :
    ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20) ^ m ≤ Real.exp (m : ℝ) ∧
    Real.exp (m : ℝ) ≤ ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20) ^ m := by
  have h20 := Real.exp_one_near_20
  have ha : (363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20 ≤ Real.exp 1 := by
    have := (abs_sub_le_iff.1 h20).2; linarith
  have hb : Real.exp 1 ≤ (363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20 := by
    have := (abs_sub_le_iff.1 h20).1; linarith
  have ha0 : (0:ℝ) ≤ (363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20 := by norm_num
  have he : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  rw [he]
  exact ⟨pow_le_pow_left₀ ha0 ha m, pow_le_pow_left₀ (by positivity) hb m⟩

/-- Case `n = 1`: position `2` (relative to the decimal point), digit block `271 % 10 = 1`. -/
lemma d1 : DigitsAppear 1 (Real.exp ((1:ℕ):ℝ)) := by
  have hlen : (Nat.digits 10 1).length = 1 := by decide
  refine ⟨2, ?_⟩
  rw [hlen]
  have hz : (10 : ℝ) ^ (2 : ℤ) = 100 := by norm_num
  rw [hz]
  obtain ⟨hL0, hU0⟩ := exp_bounds 1
  have hL : (2.71 : ℝ) ≤ Real.exp ((1:ℕ):ℝ) := le_trans (by norm_num) hL0
  have hU : Real.exp ((1:ℕ):ℝ) < (2.72 : ℝ) := lt_of_le_of_lt hU0 (by norm_num)
  have hf : Int.floor (Real.exp ((1:ℕ):ℝ) * 100) = 271 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith
  rw [hf]
  norm_num

/-- Case `n = 2`: position `16` (relative to the decimal point), digit block `73890560989306502 % 10 = 2`. -/
lemma d2 : DigitsAppear 2 (Real.exp ((2:ℕ):ℝ)) := by
  have hlen : (Nat.digits 10 2).length = 1 := by decide
  refine ⟨16, ?_⟩
  rw [hlen]
  have hz : (10 : ℝ) ^ (16 : ℤ) = 10000000000000000 := by norm_num
  rw [hz]
  obtain ⟨hL0, hU0⟩ := exp_bounds 2
  have hL : (7.3890560989306502 : ℝ) ≤ Real.exp ((2:ℕ):ℝ) := le_trans (by norm_num) hL0
  have hU : Real.exp ((2:ℕ):ℝ) < (7.3890560989306503 : ℝ) := lt_of_le_of_lt hU0 (by norm_num)
  have hf : Int.floor (Real.exp ((2:ℕ):ℝ) * 10000000000000000) = 73890560989306502 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith
  rw [hf]
  norm_num

/-- Case `n = 3`: position `5` (relative to the decimal point), digit block `2008553 % 10 = 3`. -/
lemma d3 : DigitsAppear 3 (Real.exp ((3:ℕ):ℝ)) := by
  have hlen : (Nat.digits 10 3).length = 1 := by decide
  refine ⟨5, ?_⟩
  rw [hlen]
  have hz : (10 : ℝ) ^ (5 : ℤ) = 100000 := by norm_num
  rw [hz]
  obtain ⟨hL0, hU0⟩ := exp_bounds 3
  have hL : (20.08553 : ℝ) ≤ Real.exp ((3:ℕ):ℝ) := le_trans (by norm_num) hL0
  have hU : Real.exp ((3:ℕ):ℝ) < (20.08554 : ℝ) := lt_of_le_of_lt hU0 (by norm_num)
  have hf : Int.floor (Real.exp ((3:ℕ):ℝ) * 100000) = 2008553 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith
  rw [hf]
  norm_num

/-- Case `n = 4`: position `0` (relative to the decimal point), digit block `54 % 10 = 4`. -/
lemma d4 : DigitsAppear 4 (Real.exp ((4:ℕ):ℝ)) := by
  have hlen : (Nat.digits 10 4).length = 1 := by decide
  refine ⟨0, ?_⟩
  rw [hlen]
  have hz : (10 : ℝ) ^ (0 : ℤ) = 1 := by norm_num
  rw [hz]
  obtain ⟨hL0, hU0⟩ := exp_bounds 4
  have hL : (54 : ℝ) ≤ Real.exp ((4:ℕ):ℝ) := le_trans (by norm_num) hL0
  have hU : Real.exp ((4:ℕ):ℝ) < (55 : ℝ) := lt_of_le_of_lt hU0 (by norm_num)
  have hf : Int.floor (Real.exp ((4:ℕ):ℝ) * 1) = 54 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith
  rw [hf]
  norm_num

/-- Case `n = 5`: position `5` (relative to the decimal point), digit block `14841315 % 10 = 5`. -/
lemma d5 : DigitsAppear 5 (Real.exp ((5:ℕ):ℝ)) := by
  have hlen : (Nat.digits 10 5).length = 1 := by decide
  refine ⟨5, ?_⟩
  rw [hlen]
  have hz : (10 : ℝ) ^ (5 : ℤ) = 100000 := by norm_num
  rw [hz]
  obtain ⟨hL0, hU0⟩ := exp_bounds 5
  have hL : (148.41315 : ℝ) ≤ Real.exp ((5:ℕ):ℝ) := le_trans (by norm_num) hL0
  have hU : Real.exp ((5:ℕ):ℝ) < (148.41316 : ℝ) := lt_of_le_of_lt hU0 (by norm_num)
  have hf : Int.floor (Real.exp ((5:ℕ):ℝ) * 100000) = 14841315 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith
  rw [hf]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124689.main := by
  intro h1 h2 n hn
  by_cases h6 : n < 6
  · interval_cases n
    · exact d1
    · exact d2
    · exact d3
    · exact d4
    · exact d5
  · have h6' : 6 ≤ n := by omega
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n h6' he
    · exact h1 n h6' ho

end OMA.R_oeis_a124689_R1
