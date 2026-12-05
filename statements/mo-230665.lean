import Mathlib
/-! # What is the topology of Teichmüller space of a given hyperkähler manifold?
https://mathoverflow.net/questions/230665

The natural topology is the orbit-space topology: take X to be the space of
complex structures of hyperkähler type (with its smooth topology), and G the
diffeomorphisms isotopic to the identity, acting by change of marking.
We state its open-set rule for general continuous changes of marking.
For the requested simple example illustrating smooth but non-Hausdorff, glue
two real lines by the identity away from zero. This is an illustration, not an
identification of a particular Teichmüller space. -/
namespace OMA.S_mo_230665
inductive Line where
| regular (x : ℝ) (hx : x ≠ 0)
| origin (b : Bool)

noncomputable def sheet (b : Bool) (x : ℝ) : Line := if h : x = 0 then .origin b else .regular x h

def coord : Line → ℝ
| .regular x _ => x
| .origin _ => 0

instance : TopologicalSpace Line where
  IsOpen U := ∀ b, IsOpen (sheet b ⁻¹' U)
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter := fun _ _ h k b => (h b).inter (k b)
  isOpen_sUnion := by
    intro S h b
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun U hU => h U hU b

/-- Quotient open sets and open projection; a simple model with covering
inverse charts and smooth changes of chart but without Hausdorff separation. -/
theorem main : (∀ (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X],
    let q := Quotient.mk (MulAction.orbitRel G X)
    (∀ U, IsOpen U ↔ IsOpen (q ⁻¹' U)) ∧ IsOpenMap q) ∧
    (∀ b, Topology.IsOpenEmbedding (sheet b)) ∧
    (∀ p, ∃ b, p ∈ Set.range (sheet b)) ∧
    (∀ a b : Bool, ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ∀ x y, sheet a x = sheet b y → f x = y) ∧
    ¬ T2Space Line := by sorry
end OMA.S_mo_230665
