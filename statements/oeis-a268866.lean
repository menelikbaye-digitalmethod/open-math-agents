import Mathlib

/-!
# A268866: Records in A268865

Source: https://oeis.org/A268866
Offset: 0,1

A268865 (https://oeis.org/A268865): Let `b(k)` be the parity of the number of 1s in the
base-(-2) (negabinary, A039724) representation of `k`, and let `A_n` be the Thue-Morse
sequence (A010060) starting at index `n` (`k ↦ tm(n + k)`). Then `A268865(n)` is the
maximal number of initial terms of `{b(k)}` coinciding with `A_n` (equivalently, the least
`k` with `b(k) ≠ tm(n + k)`).

A268866 lists the successive record values of A268865 (`2, 3, 22, 38, 342, 598, ...`),
occurring at record positions `m(n)` (`0, 3, 10, 58, 170, 938, ...`).

Conjectures from A268866 (Vladimir Shevelev):
* Conjecture 1: Let `m(n)` be the position in A268865 corresponding to `a(n)`. Then
  `m(n) = (2/3)*(4^n - 1)` if `n` is even, and
  `m(n) = (2/3)*(4^(n-1) - 1) + 3*4^(n-1)` if `n` is odd.
* Conjecture 2:
  `a(n) = 2*m(n) + 2` if `n` is even, and
  `a(n) = (7*m(n) + 12)/11` if `n` is odd.

`main` is the conjunction of both conjectures (stated in `ℚ` so the fractions `2/3` and `/11`
are exact).
-/

namespace OMA.S_oeis_a268866

/-- Base `(-2)` digits (least-significant first) of an integer `z` (OEIS A039724):
at each step `z = d + (-2) * q` with `d ∈ {0, 1}`. -/
def negabinaryDigits (z : ℤ) : List Bool :=
  if z = 0 then []
  else
    let d : Bool := decide (z % 2 ≠ 0)
    let q : ℤ := -((z - if d then 1 else 0) / 2)
    d :: negabinaryDigits q
termination_by if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs
decreasing_by
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- Parity of the number of 1s in the negabinary representation of `k` (`b(k)` in A268865). -/
def negaParity (k : ℕ) : Bool :=
  ((negabinaryDigits (k : ℤ)).count true) % 2 == 1

/-- The Thue-Morse sequence (OEIS A010060): parity of the number of 1s in binary `n`. -/
def thueMorse (n : ℕ) : Bool :=
  ((Nat.digits 2 n).count 1) % 2 == 1

/-- OEIS A268865 (offset 0): maximal number of initial terms of `negaParity` coinciding with
`k ↦ thueMorse (n + k)`, i.e. the least `k` where `negaParity k ≠ thueMorse (n + k)`. -/
noncomputable def a268865 (n : ℕ) : ℕ :=
  sInf {k : ℕ | negaParity k ≠ thueMorse (n + k)}

/-- `recordPos n` (`m(n)` in A268866, offset 0): the position in A268865 where the `n`-th
strict record occurs (`recordPos 0 = 0`, `recordPos (n+1) = least k with a268865 k > a268865 (recordPos n)`). -/
noncomputable def recordPos : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {k : ℕ | a268865 (recordPos n) < a268865 k}

/-- OEIS A268866 (offset 0): the `n`-th record value in A268865. -/
noncomputable def a268866 (n : ℕ) : ℕ :=
  a268865 (recordPos n)

theorem main :
    (∀ n : ℕ,
      (Even n → (recordPos n : ℚ) = (2 / 3 : ℚ) * ((4 : ℚ) ^ n - 1)) ∧
      (Odd n → (recordPos n : ℚ) =
        (2 / 3 : ℚ) * ((4 : ℚ) ^ (n - 1) - 1) + 3 * (4 : ℚ) ^ (n - 1))) ∧
    (∀ n : ℕ,
      (Even n → (a268866 n : ℚ) = 2 * (recordPos n : ℚ) + 2) ∧
      (Odd n → (a268866 n : ℚ) = (7 * (recordPos n : ℚ) + 12) / 11)) := by
  sorry

end OMA.S_oeis_a268866
