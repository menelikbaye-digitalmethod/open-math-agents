import Mathlib

/-!
# Can a sequence of polynomials in a translation invariant linear space
# pointwise converge to a polynomial which is not included in that space?
# In one variable this is impossible.

Source: https://mathoverflow.net/questions/70354
Credit: @Aryan-Poonacha

The question: Can a sequence of polynomials in a translation invariant linear space
(of polynomials, of course) point-wise converge to a polynomial which is not
included in that space? In one variable this is impossible.

Answer stated: yes.

How the question is encoded:
- Polynomials are real polynomials in finitely many variables,
  `MvPolynomial (Fin d) ℝ`.
- A linear space of polynomials is a
  `Submodule ℝ (MvPolynomial (Fin d) ℝ)`.
- Translation invariant: if `p` is in the space then so is
  `x ↦ p(x + a)`, for every `a` in `ℝ^d`.
  The translate is
  `MvPolynomial.aeval (fun i => X i + C (a i)) p`.
- Pointwise convergence: the values at every point `x` of `ℝ^d` converge.
- The statement asks for one example: some number of variables `d`, a space,
  a sequence and a limit. The sentence of the question about one variable
  is a remark, not an ask.

There are no asks left out.

The question had no posted answer and no accepted answer when read
on 2026-11-29 UTC. The comments were read on 2026-11-29. No comment gives
the yes answer or the construction formalized by the proof. The answer and
proof given for this statement are this submission's own.
-/

namespace OMA.S_mo_70354

open Filter
open scoped Topology

theorem main :
    ∃ (d : ℕ) (V : Submodule ℝ (MvPolynomial (Fin d) ℝ)),
      (∀ (a : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ), p ∈ V →
        MvPolynomial.aeval (fun i : Fin d => MvPolynomial.X i + MvPolynomial.C (a i)) p ∈ V) ∧
      ∃ (p : ℕ → MvPolynomial (Fin d) ℝ) (q : MvPolynomial (Fin d) ℝ),
        (∀ n, p n ∈ V) ∧ q ∉ V ∧
        ∀ x : Fin d → ℝ, Tendsto (fun n => MvPolynomial.eval x (p n))
          atTop (𝓝 (MvPolynomial.eval x q)) := by
  sorry

end OMA.S_mo_70354
