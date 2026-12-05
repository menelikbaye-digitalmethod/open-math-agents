import Mathlib

/-!
# Rational functions on `ℚ` and smooth extensions to `ℝ` and every `ℚ_p`

Source: https://mathoverflow.net/questions/245544

Credit: James E Hanson

A rational function `ℚ → ℚ` extends to smooth functions on `ℝ` and on every `ℚ_p`, and its
derivatives are given by the same rational functions in each completion. The question asks whether
conditions of this kind characterize rational functions. The strongest condition listed asks that
`f` extend smoothly to every `K ∈ {ℝ, ℚ_2, ℚ_3, …}`, that all iterated derivatives (in any mix of
the completions) map `ℚ` into `ℚ`, and that iterated derivatives of the same order agree on `ℚ`
whichever completions are used.

`SmoothExtension K D` says that one `C^∞` function `g : K → K` satisfies
`g⁽ⁿ⁾(q) = D n q` for every `n` and every `q ∈ ℚ`. Since `ℚ` is dense in `K`, `g` is determined by
`D 0`, and the derivative of the continuous extension of `D n` is `g⁽ⁿ⁺¹⁾`, so asking for one
`D : ℕ → ℚ → ℚ` that works for `ℝ` and for every `ℚ_p` gives the question's strongest condition.
The extensions here are required on all of `K`, which is stronger than smoothness on a cofinite
subset of `K`.

`main` states that every `f : ℚ → ℚ` with this property agrees with a rational function `P / Q`
outside a finite subset of `ℚ`.
-/

namespace OMA.S_mo_245544

open scoped ContDiff

/-- Some `C^∞` function `g : K → K` has `n`-th derivative equal to `D n q` at every rational `q`. -/
def SmoothExtension (K : Type) [NontriviallyNormedField K] [CharZero K] (D : ℕ → ℚ → ℚ) :
    Prop :=
  ∃ g : K → K, ContDiff K ∞ g ∧ ∀ (n : ℕ) (q : ℚ), iteratedDeriv n g (q : K) = (D n q : K)

/-- `f` extends smoothly to `ℝ` and to every `ℚ_p`, with all derivatives mapping `ℚ` into `ℚ` and
derivatives of each order agreeing on `ℚ` across all these completions. -/
def AdelicSmooth (f : ℚ → ℚ) : Prop :=
  ∃ D : ℕ → ℚ → ℚ, D 0 = f ∧ SmoothExtension ℝ D ∧
    ∀ p : ℕ, ∀ hp : p.Prime, haveI : Fact p.Prime := ⟨hp⟩; SmoothExtension ℚ_[p] D

/-- Every adelically smooth `f : ℚ → ℚ` equals a rational function `P / Q` outside a finite set. -/
theorem main : ∀ f : ℚ → ℚ, AdelicSmooth f →
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ {x : ℚ | f x * Q.eval x ≠ P.eval x}.Finite := by
  sorry

end OMA.S_mo_245544
