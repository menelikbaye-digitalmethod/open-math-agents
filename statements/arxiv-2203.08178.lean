import Mathlib

/-!
# Can every closed embedding of the affine line in affine 3-space be rectified?

Source: https://arxiv.org/abs/2203.08178 (Drew Lewis, A unified approach to embeddings of a line in
3-space, 2022)
Credit: @K0-3A

The abstract states:

  While the general question of whether every closed embedding of an affine line in affine
  3-space can be rectified remains open, there have been several partial results proved by several
  different means.

and the introduction says that, for lines, "the only remaining open case is embeddings
`𝔸¹ → 𝔸³`" (lines in `𝔸²` are covered by the Abhyankar–Moh–Suzuki theorem, and the paper cites
Srinivas for embeddings `𝔸ᵐ → 𝔸ⁿ` with `n ≥ 2m + 2`).

The source poses a question and does not conjecture an answer, and the expected answer is not
agreed in the literature. The paper's introduction recalls that Abhyankar conjectured that the
family of embeddings `(tⁿ, tⁿ⁺¹, tⁿ⁺² + t)` is not rectifiable, that Craighero showed these embeddings
are rectifiable for `n = 3` and `n = 4`, and that it remains open for `n ≥ 5`. As in the merged statements
that formalize open yes/no questions (e.g. `arxiv-2411.07234`, `burdzy-twin-peaks-grid`), `main` is
the affirmative form of the question; its negation, which an `OMA.disproof` would establish, is the
negative answer (some closed embedding of the line in 3-space is not rectifiable).

Conventions (from the paper).
* "Let k be an algebraically closed field of characteristic zero throughout." `main` quantifies over
  every such field `k` (in `Type`).
* An embedding `𝔸¹ → 𝔸³` "corresponds to a surjection of polynomial rings `k[x,y,z] → k[t]`": here a
  surjective `k`-algebra homomorphism `φ : k[X₀, X₁, X₂] → k[t]` (`MvPolynomial (Fin 3) k` to
  `Polynomial k`); the embedding is `t ↦ (φ X₀, φ X₁, φ X₂)`.
* "An embedding `φ` is called rectifiable if there exists `θ ∈ GA₃(k)` such that `θφ = (t, 0, 0)`."
  `GA₃(k)` is the group of polynomial automorphisms of `𝔸³`; on coordinate rings `θφ` is the
  composite `φ ∘ θ*` with `θ*` a `k`-algebra automorphism of `k[X₀, X₁, X₂]`, and `θφ = (t, 0, 0)`
  says that this composite sends `X₀, X₁, X₂` to `t, 0, 0`.
-/

namespace OMA.S_arxiv_2203_08178

open MvPolynomial

/-- The embedding of the line given by the surjection `φ : k[X₀, X₁, X₂] → k[t]` is rectifiable:
after a polynomial automorphism of `𝔸³` it becomes the coordinate axis `t ↦ (t, 0, 0)`. -/
def Rectifiable {k : Type} [Field k] (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k) : Prop :=
  ∃ θ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
    φ (θ (X 0)) = Polynomial.X ∧ φ (θ (X 1)) = 0 ∧ φ (θ (X 2)) = 0

/-- Open question (Lewis, arXiv:2203.08178): over an algebraically closed field of characteristic
zero, every closed embedding of the affine line in affine 3-space can be rectified. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k),
      Function.Surjective φ → Rectifiable φ := by
  sorry

end OMA.S_arxiv_2203_08178
