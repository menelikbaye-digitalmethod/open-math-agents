import Mathlib

/-!
# OEIS A179777: Position of ones in A179776

Source: https://oeis.org/A179777
Author: Antti Karttunen (2010)

A122245 is the sequence of totally balanced binary strings (A014486) obtained by iterating the
map `a079946 ∘ tbA082358` starting from `a122245 1 = 44` (`101100₂`). Here `tbA082358` is the
composition `tbA057163 ∘ tbA082356` of two Catalan bijections acting directly on the binary
encodings in A014486, and `a079946` surrounds a binary string with a leading `1` and a trailing
`0`, increasing the binary width by `2` at each step so that `a122245 n` has width `2 * (n + 2)`
for every `n ≥ 1`.

Concatenating the binary expansions of `a122245 n` (MSB first) produces the triangle A179762.
Its fourth central column A179775 is `A179775(n) = A179762((n + 2)^2 - 5)`, which extracts bit
`n + 1` (0-indexed from the LSB) of `a122245 n`. Taking the quadrisection
`A179776(n) = A179775(4 * n - 2)` yields the binary sequence A179776, and A179777 lists the
1-based positions of ones in A179776 in increasing order (`1, 2, 6, 10, ..., 160, 164, 165, ...`).

The entry conjectures that from `a(56) = 164` onward, all integers `≥ 164` are present in A179777,
equivalently that `A179776(k) = 1` for every `k ≥ 164`.
-/

namespace OMA.S_oeis_a179777

/-- A079946: surround the binary expansion of `n` with a leading `1` and trailing `0`. -/
def a079946 (n : ℕ) : ℕ :=
  2 * (2 ^ (Nat.digits 2 n).length + n)

/-- Stack machine implementing the reflection bijection `A057163` on A014486 codes. -/
def tbA057163Aux : ℕ → List (ℕ × ℕ) → ℕ
  | 0, (t, _) :: _ => t / 2
  | 0, [] => 0
  | a + 1, stack =>
    let n := a + 1
    if n % 2 = 0 then
      tbA057163Aux (n / 2) ((0, 1) :: stack)
    else
      match stack with
      | (lt, ls) :: (rt, rs) :: rest =>
        tbA057163Aux (n / 2) ((2 ^ (ls + rs) + rt * 2 ^ ls + lt, 1 + ls + rs) :: rest)
      | _ => 0
termination_by a _ => a

/-- Reflection bijection `A057163` acting on A014486 codes. -/
def tbA057163 (a : ℕ) : ℕ :=
  tbA057163Aux a [(0, 1)]

/-- Stack machine implementing the quaternary zigzag-tree bijection `A082356` on A014486 codes. -/
def tbA082356Aux (a : ℕ) (stack : List (ℕ × ℕ)) : ℕ :=
  if a ≤ 2 then
    match stack with
    | (t, _) :: _ => t / 2
    | [] => 0
  else
    match a % 4, stack with
    | 0, rest =>
      tbA082356Aux (a / 4) ((4, 3) :: rest)
    | 1, (rt, rs) :: rest =>
      tbA082356Aux (a / 4) ((2 ^ (1 + rs) + rt, 2 + rs) :: rest)
    | 2, (lt, ls) :: rest =>
      tbA082356Aux (a / 4) ((2 ^ (ls + 1) + lt * 2, ls + 2) :: rest)
    | 3, (lt, ls) :: (rt, rs) :: rest =>
      tbA082356Aux (a / 4) ((2 ^ (ls + rs) + lt * 2 ^ rs + rt, 1 + ls + rs) :: rest)
    | _, _ => 0
termination_by a

/-- Quaternary zigzag-tree bijection `A082356` acting on A014486 codes. -/
def tbA082356 (a : ℕ) : ℕ :=
  if a = 0 then 0 else tbA082356Aux (a / 2) [(4, 3)]

/-- Composite bijection `A082358 = A057163 ∘ A082356` acting on A014486 codes. -/
def tbA082358 (a : ℕ) : ℕ :=
  tbA057163 (tbA082356 a)

/-- A122245 (1-indexed, with `a122245 0 = 0`): iterates of `a079946 ∘ tbA082358` from `44`. -/
def a122245 : ℕ → ℕ
  | 0 => 0
  | 1 => 44
  | n + 2 => a079946 (tbA082358 (a122245 (n + 1)))

/-- A179775 (1-indexed): fourth central column of the binary triangle A179762 of A122245. -/
def a179775 (n : ℕ) : ℕ :=
  (a122245 n / 2 ^ (n + 1)) % 2

/-- A179776 (1-indexed): quadrisection `A179775(4 * n - 2)`. -/
def a179776 (n : ℕ) : ℕ :=
  a179775 (4 * n - 2)

/-- Conjecture (OEIS A179777): from `a(56) = 164` onward, every integer `k ≥ 164` occurs in
A179777, i.e., `A179776(k) = 1` for all `k ≥ 164`. -/
theorem main : ∀ k : ℕ, 164 ≤ k → a179776 k = 1 := by
  sorry

end OMA.S_oeis_a179777
