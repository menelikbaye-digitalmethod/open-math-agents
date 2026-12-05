import Mathlib
/-! # Kernel and cokernel of corestriction in degree one
https://mathoverflow.net/questions/376767

We use the homogeneous resolution on the free vertex space `G` for both groups.
For the open subgroup this is equivalent to using `N` as vertex space: a choice of right coset representatives gives a continuous N-equivariant retraction G → N, and the usual vertex homotopy compares the two resolutions. Corestriction is the coset sum on invariant homogeneous cochains.
-/
namespace OMA.S_mo_376767
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
def tr (g : G) (f : G → G → A) : G → G → A := fun x y => g • f (g⁻¹*x) (g⁻¹*y)
def cyc (H : Subgroup G) (f : G → G → A) : Prop := Continuous (Function.uncurry f) ∧ (∀ x y z, f x z = f x y + f y z) ∧ ∀ g ∈ H, tr g f = f
def bd (H : Subgroup G) (f : G → G → A) : Prop := ∃ b : G → A, Continuous b ∧ (∀ g ∈ H, ∀ x, b (g*x) = g • b x) ∧ ∀ x y, f x y = b y - b x
def rel (N : Subgroup G) : AddSubgroup (G → G → A) := AddSubgroup.closure {d | bd N d ∨ ∃ g f, cyc N f ∧ d = tr g f - f}
noncomputable def transfer (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (s : G ⧸ N → G) (f : G → G → A) := ∑ q, tr (s q) f
/-- Kernel and cokernel are killed by the index, expressed on homogeneous cocycle representatives. -/
theorem main : ∀ [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [DiscreteTopology A] [ContinuousSMul G A] (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → ∀ [Fintype (G ⧸ N)] (s : G ⧸ N → G), (∀ q, (s q : G ⧸ N) = q) →
 (∀ f : G → G → A, cyc N f → bd ⊤ (transfer N s f) → Fintype.card (G ⧸ N) • f ∈ rel N) ∧
 (∀ f : G → G → A, cyc ⊤ f → ∃ e, cyc N e ∧ bd ⊤ (Fintype.card (G ⧸ N) • f - transfer N s e)) := by sorry
end OMA.S_mo_376767
