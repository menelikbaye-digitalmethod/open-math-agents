import Mathlib

/-!
# closure properties of q-differential equations

Source: https://mathoverflow.net/questions/68206
Credit: @lucataco

The asker considers q-differential equations of the form
`p(f(z), f(qz), …, f(q^k z)) = 0`, where `p` is a polynomial and `k` a nonnegative integer, and
asks about closure properties of the class of formal power series satisfying such an equation:
in particular, if `f` and `g` satisfy a q-ADE, do `f + g`, `f · g` and `f ∘ h` (for suitably
simple `h`) too, and if so, what is the `k` in the resulting equations?

Status on the page: no answer. In a comment Wadim Zudilin points to work of Lucia Di Vizio.

What `main` states: let `K` be any field and `q ∈ K` (so the case of a formal parameter `q` is
covered by taking `K = ℚ(q)`). Say that a formal power series `f ∈ K⟦z⟧` satisfies a q-ADE if
there are `k : ℕ` and a nonzero polynomial `p` in `k + 1` variables with coefficients in `K`
such that `p(f(z), f(qz), …, f(q^k z)) = 0` in `K⟦z⟧`; here `f(cz)` is Mathlib's
`PowerSeries.rescale c f`. Following the displayed equation literally, `p` is applied to the
values `f(q^i z)` only, so its coefficients are constants in `K`. The polynomial is required to
be nonzero, since with `p = 0` every series would qualify. Then `main` states: if `f` and `g`
satisfy a q-ADE (for the same `q`), so do `f + g` and `f * g`.

Not stated here: the composition `f ∘ h` (the question leaves `h` unspecified: suitably
simple) and the question about the value of `k` for the resulting equations.
-/

namespace OMA.S_mo_68206

universe u

open PowerSeries

/-- `f` satisfies a q-ADE: `p(f(z), f(qz), …, f(q^k z)) = 0` for some `k` and some nonzero
polynomial `p` in `k + 1` variables with coefficients in `K`. -/
def SatisfiesQADE {K : Type u} [Field K] (q : K) (f : PowerSeries K) : Prop :=
  ∃ k : ℕ, ∃ p : MvPolynomial (Fin (k + 1)) K, p ≠ 0 ∧
    MvPolynomial.aeval (fun i : Fin (k + 1) => rescale (q ^ (i : ℕ)) f) p = 0

theorem main : ∀ (K : Type u) [Field K] (q : K) (f g : PowerSeries K),
    SatisfiesQADE q f → SatisfiesQADE q g →
    SatisfiesQADE q (f + g) ∧ SatisfiesQADE q (f * g) := by
  sorry

end OMA.S_mo_68206
