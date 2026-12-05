import Mathlib

/-!
# Asymmetric SICs over finite fields — Theorem 2

Source: J. W. Iverson and D. G. Mixon, https://arxiv.org/abs/2506.20778

Setting (Section 1 of the paper): `K` is a field over which `t^2 + 1` does not split, and `L` is
the field obtained from `K` by adjoining a root `i` of `t^2 + 1`. The conjugate of `a + b i`
(`a, b ∈ K`) is `a - b i`; here it is the `K`-algebra automorphism `conj` of `L` with
`conj i = -i` (on `L = K(i)` this is exactly the map `a + b i ↦ a - b i`). For `x, y ∈ L^d` the
sesquilinear form is `(x, y) = x^* y = ∑_k conj (x_k) y_k`.

Definition 1: for `a, b, c ∈ K` with `a^2 ≠ b` and a set `X` of cardinality `d^2`, a tuple
`{x_i}_{i ∈ X}` of vectors in `L^d` is an `(a, b, c)`-SIC if
(a) `(x_i, x_i) = a` for all `i`, (b) `(x_i, x_j)(x_j, x_i) = b` for all `i ≠ j`,
(c) `∑_i x_i x_i^* = c I`, and (d) `span {x_i} = L^d`.

Theorem 2: fix a dimension `d ≡ 8 mod char K` (that is, `d = 8` in `K`) and a modular Hadamard
matrix `H ∈ K^{d×d}` (`H_{ij}^2 = 1` for all `i, j` and `H^T H = d I`), with columns `h_j`.
Then the vectors `x_{ij} = h_j ∘ (1 + z e_i)`, `i, j ∈ [d]`, with `z = -2(1 + i)`, form a
`(12, 16, 96)`-SIC. Coordinatewise, `(x_{ij})_k = H_{kj} (1 + z δ_{ki})`.

Lean conventions: `[d]` is `Fin d`; the index set `X` is `Fin d × Fin d`, the pair `(i, j)`
standing for `x_{ij}`; elements of `K` are viewed in `L` through `algebraMap K L`.
-/

namespace OMA.S_arxiv_2506_20778

universe u

/-- The sesquilinear form `(x, y) = x^* y` on `L^d`. -/
def form {K L : Type*} [Field K] [Field L] [Algebra K L] (conj : L ≃ₐ[K] L) {d : ℕ}
    (x y : Fin d → L) : L :=
  ∑ k, conj (x k) * y k

/-- Definition 1: `{x_i}_{i ∈ X}` is an `(a, b, c)`-SIC in `L^d`. -/
def IsSIC {K L : Type*} [Field K] [Field L] [Algebra K L] (conj : L ≃ₐ[K] L) {d : ℕ}
    {X : Type*} [Fintype X] [DecidableEq X] (a b c : K) (x : X → Fin d → L) : Prop :=
  a ^ 2 ≠ b ∧ Fintype.card X = d ^ 2 ∧
  (∀ i, form conj (x i) (x i) = algebraMap K L a) ∧
  (∀ i j, i ≠ j → form conj (x i) (x j) * form conj (x j) (x i) = algebraMap K L b) ∧
  (∑ i, Matrix.of (fun k l => x i k * conj (x i l)) =
    algebraMap K L c • (1 : Matrix (Fin d) (Fin d) L)) ∧
  Submodule.span L (Set.range x) = ⊤

/-- Theorem 2 of arXiv:2506.20778. -/
theorem main :
    ∀ (K L : Type u) [Field K] [Field L] [Algebra K L],
    (∀ t : K, t ^ 2 + 1 ≠ 0) → ∀ ι : L, ι ^ 2 + 1 = 0 →
    IntermediateField.adjoin K ({ι} : Set L) = ⊤ →
    ∀ conj : L ≃ₐ[K] L, conj ι = -ι →
    ∀ d : ℕ, (d : K) = 8 →
    ∀ H : Matrix (Fin d) (Fin d) K, (∀ i j, H i j ^ 2 = 1) →
    H.transpose * H = (d : K) • 1 →
    IsSIC conj (12 : K) 16 96 (fun p : Fin d × Fin d => fun k =>
      algebraMap K L (H k p.2) * (1 + if k = p.1 then -2 * (1 + ι) else 0)) := by
  sorry

end OMA.S_arxiv_2506_20778
