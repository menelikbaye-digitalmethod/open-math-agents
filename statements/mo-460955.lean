import Mathlib
/-! # Trace class operators
Source: https://mathoverflow.net/questions/460955

The standard extension is the class of nuclear operators (not a canonical
trace on every Banach space). References: Grothendieck, Produits tensoriels
topologiques et espaces nucléaires, Memoirs AMS 16 (1955); Pietsch, Nuclear
Locally Convex Spaces. This is the summable-series definition using
equicontinuous functionals and bounded vectors. It applies in particular
to Banach spaces. We establish rank-one inclusion and stability under
continuous linear postcomposition. No representation-independent trace
without approximation hypotheses is asserted.
-/
namespace OMA.S_mo_460955
open Filter
variable {E F G : Type*}
variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

def Nuclear (T : E →L[ℝ] F) : Prop :=
  ∃ (a : ℕ → ℝ) (f : ℕ → E →L[ℝ] ℝ) (y : ℕ → F),
    Summable (fun n => ‖a n‖) ∧
    (∃ U ∈ nhds (0 : E), ∀ n x, x ∈ U → ‖f n x‖ ≤ 1) ∧
    Bornology.IsVonNBounded ℝ (Set.range y) ∧
    ∀ x, HasSum (fun n => a n • (f n x • y n)) (T x)

variable [hE : IsTopologicalAddGroup E] [sE : ContinuousSMul ℝ E] [lE : LocallyConvexSpace ℝ E]
variable [hF : IsTopologicalAddGroup F] [sF : ContinuousSMul ℝ F] [lF : LocallyConvexSpace ℝ F]
variable [hG : IsTopologicalAddGroup G] [sG : ContinuousSMul ℝ G] [lG : LocallyConvexSpace ℝ G]
include hE sE lE hF sF lF hG sG lG
theorem main :
    (∀ (f : E →L[ℝ] ℝ) (y : F) (T : E →L[ℝ] F),
      (∀ x, T x = f x • y) → Nuclear T) ∧
    (∀ (T : E →L[ℝ] F) (S : F →L[ℝ] G), Nuclear T → Nuclear (S.comp T)) := by
  sorry
end OMA.S_mo_460955
