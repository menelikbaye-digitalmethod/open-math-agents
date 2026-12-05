import Mathlib

/-!
# Erdős Problem 187

Source: https://www.erdosproblems.com/187 ([Er73], [ErGr79], [Er80, p. 93], [ErGr80, p. 17])
Credit: @Ezio99

## The problem

Find the best function $f(d)$ such that, in any 2-colouring of the integers, at least one colour
class contains an arithmetic progression with common difference $d$ of length $f(d)$ for
infinitely many $d$.

Originally asked by Cohen. The source page records: colouring according to whether
$\{\sqrt{2}n\} < 1/2$ shows $f(d) \ll d$; Petruska and Szemerédi proved $f(d) \ll d^{1/2}$;
Beck [Be80] improved this with the probabilistic method, constructing a colouring that shows
$f(d) \leq (1+o(1))\log_2 d$; and van der Waerden's theorem implies that $f(d) \to \infty$ is
possible. The abstract of [Be80] reads: determine or estimate a function $F(d)$ so that if we
split the integers into two classes at least one class contains, for infinitely many values of
$d$, an arithmetic progression of difference $d$ and length $F(d)$; we prove
$F(d) \leq (1+\epsilon)\log_2 d$.

[Be80] Beck, J., A remark concerning arithmetic progressions. J. Combin. Theory Ser. A 29 (1980),
376-379.

## Formalization notes

* A 2-colouring of the integers is a map `c : ℤ → Bool`. An arithmetic progression with common
  difference `d` and length `L` is `a, a + d, …, a + (L - 1) d` for some `a : ℤ`; it lies in one
  colour class when `c` is constant on it. Differences are positive integers (a progression with
  difference `-d` is one with difference `d` read backwards). A length-`0` progression is
  allowed, so `f d = 0` is a trivial requirement.
* `Works f` says that `f : ℕ → ℕ` has the required property: for every colouring, the set of
  `d > 0` for which some colour class contains such a progression of length `f d` is infinite.
  The colour class may depend on `d`; by pigeonhole this is equivalent to one fixed class serving
  infinitely many `d`, which is the source's wording.
* There is no pointwise best `f`: changing a working `f` at finitely many `d`, or on a sparse set
  of `d`, keeps it working. The question is about the growth of working functions, and it is
  open-ended. As for other open-ended problems, `main` states the recorded bounds:
  - (Beck) every working `f` satisfies, for each `ε > 0`, `f d ≤ (1 + ε) log₂ d` for infinitely
    many `d`; that is, no working function exceeds `(1 + ε) log₂ d` for all large `d`. This is the
    form of [Be80]'s bound that holds for every working function;
  - (van der Waerden) some working `f` tends to infinity.
  The exact order of the best possible growth (for instance whether some working `f` satisfies
  `f d ≥ c log d` for all large `d`) is not stated.
-/

namespace OMA.S_erdos_187

open Filter

/-- Some colour class of `c` contains an arithmetic progression with common difference `d` and
length `L`: there are `a` and a colour `b` with `c (a + i * d) = b` for all `i < L`. -/
def HasMonoAP (c : ℤ → Bool) (d L : ℕ) : Prop :=
  ∃ a : ℤ, ∃ b : Bool, ∀ i : ℕ, i < L → c (a + (i : ℤ) * (d : ℤ)) = b

/-- `f` works: in every 2-colouring of the integers, for infinitely many `d > 0` some colour
class contains an arithmetic progression with common difference `d` and length `f d`. -/
def Works (f : ℕ → ℕ) : Prop :=
  ∀ c : ℤ → Bool, {d : ℕ | 0 < d ∧ HasMonoAP c d (f d)}.Infinite

/-- Erdős Problem 187, recorded bounds: every working `f` satisfies
`f d ≤ (1 + ε) log₂ d` for infinitely many `d` (Beck), and some working `f` tends to infinity
(van der Waerden). -/
theorem main :
    (∀ f : ℕ → ℕ, Works f → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ d : ℕ in atTop, (f d : ℝ) ≤ (1 + ε) * Real.logb 2 d) ∧
    (∃ f : ℕ → ℕ, Works f ∧ Tendsto f atTop atTop) := by
  sorry

end OMA.S_erdos_187
