import Mathlib

/-!
# A351510: asymptotics of an iterated reciprocal square root

Source: https://oeis.org/A351510
-- Credit: @julianibarz

Statement:
Conjecture: a(n) ~ 4^n/n. - Vaclav Kotesovec, Mar 05 2022

Conventions:
- The OEIS offset is 0,2; the sequence is indexed from n = 0.
- All coefficient calculations are in the rationals, without integer division.
- Lists store coefficients in increasing degree, truncated before degree d.
- reciprocalSqrt expands (1 + h)^(-1/2) with constant term 1, using the
  binomial coefficients (-1)^j * binomial(2*j,j) / 4^j; h has constant term 0.
- stage d m represents P(m+1,x) modulo x^d. Thus stage d 0 represents
  1/sqrt(1-4*x), and the next stage is 1/sqrt(1-4*x+4*x*P).
- The defining ordinary generating function is the coefficientwise limit
  of (1-P(m,x))/(-2*x)^m as m tends to infinity through positive integers.
- As in the source PARI program, a(n) is the coefficient of x^n in
  (1-P(n+1,x))/(-2*x)^(n+1), hence minus the coefficient of x^(2*n+1)
  in P(n+1,x), divided by (-2)^(n+1). These coefficients stabilize to the
  coefficientwise limit specified in the title.
- The asymptotic symbol means that the real ratio tends to 1 as n tends
  to infinity. The value of this ratio at n = 0 does not affect its limit.
-/

namespace OMA.S_oeis_a351510

def unitCoeffs (d : ℕ) : List ℚ :=
  (List.range d).map fun k => if k = 0 then 1 else 0

def mulCoeffs (d : ℕ) (f g : List ℚ) : List ℚ :=
  (List.range d).map fun k =>
    ∑ i ∈ Finset.range (k + 1), f.getD i 0 * g.getD (k - i) 0

def reciprocalSqrt (d : ℕ) (h : List ℚ) : List ℚ :=
  ((List.range d).foldl (fun (s : List ℚ × List ℚ) j =>
    ((List.range d).map (fun k => s.1.getD k 0 +
      ((-1 : ℚ) ^ j * (Nat.choose (2 * j) j : ℚ) / 4 ^ j) * s.2.getD k 0),
      mulCoeffs d s.2 h)) (List.replicate d 0, unitCoeffs d)).1

def stage (d : ℕ) : ℕ → List ℚ
  | 0 => reciprocalSqrt d ((List.range d).map fun k => if k = 1 then -4 else 0)
  | m + 1 =>
    let p := stage d m
    reciprocalSqrt d ((List.range d).map fun k =>
      if k = 0 then 0 else 4 * (p.getD (k - 1) 0 - if k = 1 then 1 else 0))

def a (n : ℕ) : ℚ :=
  -(stage (2 * n + 2) n).getD (2 * n + 1) 0 / (-2 : ℚ) ^ (n + 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((4 : ℝ) ^ n / (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a351510
