import Mathlib

/-!
# Matricial norming from equality of bimodule map norms

Source: https://mathoverflow.net/questions/15775 (Jonas Meyer, 2010-02-19; CC BY-SA).
Credit: @Toolbloxindex

Let a unital C*-subalgebra $\mathcal{C}$ of $\mathcal{B}$ have the property that for
every unital C*-algebra $\mathcal{A}$ containing $\mathcal{C}$ and every
$\mathcal{C}$-bimodule map $\phi : \mathcal{A} \to \mathcal{B}$, the operator norm
and the cb norm of $\phi$ coincide. “Does it follow that $\mathcal{C}$ is matricially norming for $\mathcal{B}$?”

Conventions: Algebras are complex, unital Mathlib `CStarAlgebra`s in a common
arbitrary universe. The subalgebra of $\mathcal{B}$ is a closed `StarSubalgebra`,
with the inherited unit and norm. Its inclusion into $\mathcal{A}$ is an
injective unital complex star algebra homomorphism. Bimodule maps are complex
linear and intertwine left and right multiplication through these inclusions.
Matrix sizes are natural numbers, with `Fin n` relabelling the source's indices
and the size-zero matrix contributing zero. Square matrices carry Mathlib's
`CStarMatrix` norm, using the canonical spectral orders. Amplification acts
entrywise. Operator norms are suprema on closed unit balls in the extended
nonnegative reals, and the cb norm is their supremum over matrix sizes.
Unbounded maps have both norms infinite, so quantifying over all linear maps
also covers the usual bounded-map formulation. The row and column
constraints use the ambient C*-norm, and their contraction supremum is taken
in the extended nonnegative reals.

Not stated here: The converse, the scalar-subalgebra examples and remarks, the
cited results, and the withdrawn answer's argument for the converse.
-/

namespace OMA.S_mo_15775

open scoped BigOperators ENNReal

universe u

/-- The supremum of the output norms over the closed unit ball, allowing infinity. -/
noncomputable def operatorNorm {E F : Type*} [Norm E] [Norm F] (f : E → F) : ℝ≥0∞ :=
  ⨆ x : {x : E // ‖x‖ ≤ 1}, ENNReal.ofReal ‖f x.1‖

/-- The supremum of the operator norms of the entrywise matrix amplifications. -/
noncomputable def cbNorm {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →ₗ[ℂ] B) : ℝ≥0∞ :=
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  ⨆ n : ℕ, operatorNorm (fun M : CStarMatrix (Fin n) (Fin n) A => M.map φ)

/-- Each matrix norm is the supremum obtained by compressing with contractive
rows and columns whose entries lie in the subalgebra. -/
def MatriciallyNorming {B : Type*} [CStarAlgebra B] (C : StarSubalgebra ℂ B) : Prop :=
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  ∀ (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) B),
    ENNReal.ofReal ‖M‖ =
      ⨆ (x : {x : Fin n → C // ‖∑ i, (x i : B) * star (x i : B)‖ ≤ 1})
        (y : {y : Fin n → C // ‖∑ j, star (y j : B) * (y j : B)‖ ≤ 1}),
        ENNReal.ofReal ‖∑ i, ∑ j, (x.1 i : B) * M i j * (y.1 j : B)‖

theorem main :
    ∀ (B : Type u) [CStarAlgebra B] (C : StarSubalgebra ℂ B),
      (IsClosed (C : Set B) →
        ((∀ (A : Type u) [CStarAlgebra A] (ι : C →⋆ₐ[ℂ] A),
          (Function.Injective ι →
            ∀ (φ : A →ₗ[ℂ] B),
              ((∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) →
                operatorNorm φ = cbNorm φ))) →
          MatriciallyNorming C)) := by
  sorry

end OMA.S_mo_15775
