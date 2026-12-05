import OMAStatements.S_oeis_a332843
import Mathlib.Data.Nat.Log

-- Shorter proof by @vpatel233 of the existing theorem for Angelini and Duff's A332843.
namespace OMA.RadixBlocks

/-- Read a nonempty block of digits of `n`, skipping places from the right. -/
def Block (base n x : Nat) : Prop :=
  ∃ skip width : Nat, 0 < width ∧ base ^ (width - 1) ≤ n / base ^ skip ∧
    x = n / base ^ skip % base ^ width

/-- In every base at least three, three positive blocks summing to their number must repeat.
The bound is sharp: in binary, the distinct blocks 1, 10 and 11 sum to 110. -/
theorem repeated {base n a b c : Nat} (hbase : 3 ≤ base) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (sa : Block base n a) (sb : Block base n b) (sc : Block base n c)
    (hsum : a + b + c = n) : a = b ∨ a = c ∨ b = c := by
  let k := Nat.log base n
  let p := base ^ k
  let q := n / base
  have pos : 0 < base := by omega
  have hp : 0 < p := Nat.pow_pos pos
  have hp_le : p ≤ n := Nat.pow_log_le_self base (by omega)
  have prefix_lt : q < p := (Nat.div_lt_iff_lt_mul pos).2 (by
    simpa only [Nat.pow_succ] using Nat.lt_pow_succ_log_self (b := base) (by omega) n)
  -- A block of maximal proper length must be either the prefix or the suffix.
  have classify {x : Nat} (block : Block base n x) (proper : x < n) :
      3 * x < p ∨ x = q ∨ x = n % p := by
    obtain ⟨skip, width, _, _, h⟩ := block
    by_cases hw : width < k
    · have pow_le : base ^ (width + 1) ≤ p := Nat.pow_le_pow_right pos hw
      rw [Nat.pow_succ'] at pow_le
      have := Nat.mul_le_mul_right (base ^ width) hbase
      have := Nat.mod_lt (n / base ^ skip) (Nat.pow_pos pos (n := width))
      omega
    have wide : p ≤ base ^ width := Nat.pow_le_pow_right pos (by omega : k ≤ width)
    cases skip with
    | zero =>
      simp at h
      have cap : base ^ width ≤ n :=
        Nat.le_of_not_lt (fun t => proper.ne (h.trans (Nat.mod_eq_of_lt t)))
      have := Nat.le_log_of_pow_le (by omega : 1 < base) cap
      obtain rfl : width = k := by omega
      exact .inr (.inr h)
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at h
      have lt_pow := (Nat.div_le_self q (base ^ i)).trans_lt (prefix_lt.trans_le wide)
      rw [Nat.mod_eq_of_lt lt_pow] at h
      cases i with
      | zero =>
        simp at h
        exact Or.inr (Or.inl h)
      | succ j =>
        have shift := hbase.trans (Nat.le_self_pow (Nat.succ_ne_zero j) base)
        have bound : q / base ^ (j + 1) ≤ q / 3 := Nat.div_le_div_left shift (by decide)
        omega
  -- A prefix, a suffix, and any shorter block together fall short of n.
  have prefix_bound : q ≤ n / 3 := Nat.div_le_div_left hbase (by decide)
  have := Nat.mod_lt n hp
  have := Nat.le_mul_of_pos_right p (Nat.div_pos hp_le hp)
  have := Nat.mod_add_div n p
  have := classify sa (by omega)
  have := classify sb (by omega)
  have := classify sc (by omega)
  omega

end OMA.RadixBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a332843.main := by
  intro n a b c
  exact OMA.RadixBlocks.repeated (base := 10) (by decide)
