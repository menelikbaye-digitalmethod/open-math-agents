import Mathlib

/-!
# Descending chain of translation invariant linear spaces of polynomials

Source: https://mathoverflow.net/questions/70427
Credit: @faddat

The question, in full:

  Does there exist a (strictly) descending chain of translation invariant linear spaces of
  polynomials in `n` variables? The answer is no if `n = 1`.

Interpretation choices.

* Polynomials have real coefficients: the ambient space is `MvPolynomial (Fin n) ℝ`, and a
  linear space of polynomials is an `ℝ`-submodule of it.
* The translate of a polynomial `f` by a vector `a : Fin n → ℝ` is the polynomial
  `x ↦ f (x + a)`, obtained by substituting `X i + C (a i)` for the variable `X i`; this is
  `translate a f` below.  A linear space `W` is translation invariant when `translate a f ∈ W`
  for every `a` and every `f ∈ W`.
* A strictly descending chain is an infinite sequence `V 0 ⊋ V 1 ⊋ V 2 ⊋ ...`, that is, a
  strictly antitone map `V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)`.  (A finite strictly
  descending chain trivially exists, so the question is about infinite chains.)

The statement below is the assertion asked about: such a chain exists for some `n`.  The answer
is no, for every `n`.
-/

namespace OMA.S_mo_70427

/-- The translate `x ↦ f (x + a)` of a real polynomial `f` in `n` variables. -/
noncomputable def translate {n : ℕ} (a : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)) f

/-- There is an infinite strictly descending chain of translation invariant linear spaces of real
polynomials in `n` variables, for some `n`. -/
theorem main : ∃ (n : ℕ) (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)),
    (∀ k, ∀ a : Fin n → ℝ, ∀ f ∈ V k, translate a f ∈ V k) ∧ StrictAnti V := by
  sorry

end OMA.S_mo_70427
