import Mathlib

/-!
# Can the trace be computed in any Schauder basis?

Source: https://mathoverflow.net/questions/476235 (WillG, 2 August 2024).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Let $H$ be a separable Hilbert space and $T \in L(H)$ a trace-class operator. It is well known
> that the trace of $T$, given by $\operatorname{tr}(T) = \sum_n \langle Te_n, e_n\rangle$ for
> some orthonormal Hilbert basis $\{e_n\}_{n\in \mathbb N}$, is independent of the chosen
> orthonormal basis and even independent of the order of summation.
>
> In finite dimensions, however, we can represent $T$ as a matrix using any basis, not
> necessarily orthonormal, and summing the diagonal yields the trace. Thus, one might expect a
> similar result to hold for arbitrary trace-class operators.
>
> Suppose $\{f_n\}_{n \in \mathbb N}$ is an ordered Schauder basis for $H$, and let $\pi_n$
> denote the linear functional on $H$ that selects out the coefficient of $f_n$, e.g.,
> $\pi_1(\alpha_1f_1 + \alpha_2 f_2 + \cdots) = \alpha_1$. If $T$ is trace class, do we have
> $\operatorname{tr}(T) = \sum_n \pi_n(Tf_n)$? If so, is the sum always independent of order?
> If the suggested formula fails in general, what if we restrict to unconditional or symmetric
> Schauder bases?

Model and reading choices (for the reviewer):

* `H` is a complex Hilbert space (`InnerProductSpace ℂ H`, `CompleteSpace H`) carrying a Hilbert
  basis `e : HilbertBasis ℕ ℂ H`; so `H` is separable and the bases are indexed by `ℕ`, as in
  the question.
* Schauder bases are Mathlib's own `SchauderBasis ℂ H` (expansion converging along the initial
  sums over `Finset.range N`, i.e. an ordered basis) and `UnconditionalSchauderBasis ℕ ℂ H`
  (expansion converging unconditionally). The coordinate functional `π_n` is `b.coord n`.
  Mathlib bundles the coordinate functionals as continuous; in a Banach space this is automatic,
  so nothing is lost.
* Mathlib has no trace-class operators. `IsTraceClass T` is the nuclear representation
  `T v = ∑ₖ ⟪y k, v⟫ • x k` with `∑ₖ ‖x k‖ ‖y k‖ < ∞`; on a separable Hilbert space this is
  equivalent to trace class (singular value decomposition, and conversely every nuclear operator
  is trace class).
* `hilbertTrace e T = ∑' n, ⟪e n, T (e n)⟫` is the asker's `Σ ⟨T e_n, e_n⟩`, written in
  Mathlib's convention (inner product conjugate-linear in the first slot).
* `main` states: (a) for every Schauder basis the ordered sums
  `∑_{n < N} π_n (T f_n)` converge to the trace; (b) for every unconditional basis the series
  `∑ π_n (T f_n)` is unconditionally summable (`HasSum`) with sum the trace, i.e. the sum is
  independent of the order. Symmetric bases are unconditional, so (b) covers them.
* Not formalized: the side question whether the sum is order-independent for every
  (conditional) Schauder basis. Its answer is no in general, but showing this needs a
  conditional basis of a Hilbert space (e.g. Babenko's basis of `L²`), which is not available.
-/

namespace OMA.S_mo_476235

open scoped InnerProductSpace
open Filter Topology

/-- `T` is trace class, in nuclear form: `T v = ∑ₖ ⟪y k, v⟫ • x k` with
`∑ₖ ‖x k‖ * ‖y k‖` summable. -/
def IsTraceClass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ x y : ℕ → H, Summable (fun k => ‖x k‖ * ‖y k‖) ∧
    ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)

/-- The trace of `T` computed in the orthonormal basis `e`: `∑ₙ ⟪e n, T (e n)⟫`. -/
noncomputable def hilbertTrace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) : ℂ :=
  ∑' n, ⟪e n, T (e n)⟫_ℂ

/-- For a trace-class `T` on a separable Hilbert space: (a) for every Schauder basis `b`, the
ordered sums `∑_{n < N} b.coord n (T (b n))` converge to the trace; (b) for every unconditional
basis `b`, the series `∑ₙ b.coord n (T (b n))` has sum the trace unconditionally (in any order). -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H), IsTraceClass T →
      (∀ b : SchauderBasis ℂ H,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b.coord n (T (b n))) atTop
          (𝓝 (hilbertTrace e T))) ∧
      (∀ b : UnconditionalSchauderBasis ℕ ℂ H,
        HasSum (fun n : ℕ => b.coord n (T (b n))) (hilbertTrace e T)) := by
  sorry

end OMA.S_mo_476235
