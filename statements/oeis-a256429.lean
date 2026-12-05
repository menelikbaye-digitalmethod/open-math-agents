import Mathlib

/-!
# A256429: a(n) is the total number of pentagrams in a variant of pentagram fractal after n iterations.

Source: https://oeis.org/A256429
Credit: @ivillar

Status: open conjecture (Colin Barker, Mar 29 2015)

The sequence is due to Kival Ngaokrajang (Mar 28 2015); offset 0, data 1, 6, 11, 16, 41, 106,
211, 416, 941, 2106, 4411, ...

Conjectures from Colin Barker, Mar 29 2015, in the formula section of A256429:
a(n) = 3*a(n-1)-4*a(n-2)+7*a(n-3)-5*a(n-4) for n>3.
G.f.: -(3*x^2-3*x-1) / ((x-1)*(5*x^3-2*x^2+2*x-1)).

The entry's program (Small Basic, by the author of the sequence), which computed the terms:
a[1]=1, a[2]=0, a[3]=0, a[4]=4; print 1, 6, 11, 16, 41; b=0, s=41, rs=5;
for n=5 to 50: b=b+a[n-4]; a[n]=4*(2*b+3*(a[n-3]/4)); rs=rs+a[n]; s=s+5*rs; print s.

Formalization notes:
* `a` follows that program. A state `St` holds the program's variables b, the last four array
  values a[n-4], a[n-3], a[n-2], a[n-1] (fields w1, w2, w3, w4), rs and s; `step` is one pass of
  the loop body; `st k` is the state after k passes, starting from the state before the loop
  (b = 0, a[1..4] = 1, 0, 0, 4, rs = 5, s = 41). The k-th printed value after the initial five is
  the field s of `st k`, so a(n) = 1, 6, 11, 16 for n = 0..3 and a(n) = s of `st (n - 4)` for
  n ≥ 4. Values are rational numbers (the program uses the division a[n-3]/4). This reproduces
  all 33 terms of the data (n = 0..32).
* The statement is the conjunction of Barker's two conjectures: the recurrence for every n > 3,
  and the g.f. Sum_{n>=0} a(n) x^n, stated as an identity of formal power series over `ℚ` with
  the denominator cleared (the denominator has constant coefficient 1).
-/

namespace OMA.S_oeis_a256429

open PowerSeries

/-- The variables of the program: b, a[n-4], a[n-3], a[n-2], a[n-1], rs, s. -/
structure St where
  b : ℚ
  w1 : ℚ
  w2 : ℚ
  w3 : ℚ
  w4 : ℚ
  rs : ℚ
  s : ℚ

/-- One pass of the loop body. -/
def step (x : St) : St :=
  let b := x.b + x.w1
  let an := 4 * (2 * b + 3 * (x.w2 / 4))
  let rs := x.rs + an
  ⟨b, x.w2, x.w3, x.w4, an, rs, x.s + 5 * rs⟩

/-- The state before the loop. -/
def init : St := ⟨0, 1, 0, 0, 4, 5, 41⟩

/-- The state after k passes of the loop. -/
def st : ℕ → St
  | 0 => init
  | k + 1 => step (st k)

/-- A256429(n), following the entry's program. -/
def a (n : ℕ) : ℚ :=
  if n = 0 then 1 else if n = 1 then 6 else if n = 2 then 11 else if n = 3 then 16
  else (st (n - 4)).s

/-- Barker's conjectures: the recurrence for n > 3 and the g.f. -/
theorem main :
    (∀ n : ℕ, 3 < n → a n = 3 * a (n - 1) - 4 * a (n - 2) + 7 * a (n - 3) - 5 * a (n - 4)) ∧
    mk a * ((X - 1) * (5 * X ^ 3 - 2 * X ^ 2 + 2 * X - 1)) = -(3 * X ^ 2 - 3 * X - 1) := by
  sorry

end OMA.S_oeis_a256429
