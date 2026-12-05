import Mathlib
/-! # Iwasawa decomposition on unitary group of anisotropic kernel
https://mathoverflow.net/questions/354901

We describe F-rational parabolics by stabilizers of totally isotropic flags, including the empty flag for the improper parabolic. The PK assertion is conditional on a maximal compact K in the chosen group topology; anisotropy over F is not a compactness assertion at each place. -/
namespace OMA.S_mo_354901
open scoped Pointwise
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
def unitary (h : V → V → E) : Subgroup (V ≃ₗ[E] V) where
  carrier := {g | ∀ x y, h (g x) (g y) = h x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by intro a b ha hb x y; exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by intro a ha x y; simpa using (ha (a.symm x) (a.symm y)).symm
/-- Unitary transformations preserving each step, in both directions. -/
def stabilizer (h : V → V → E) (L : Set (Submodule E V)) : Subgroup (unitary h) where
  carrier := {g | ∀ W ∈ L, ∀ x, g.val x ∈ W ↔ x ∈ W}
  one_mem' := by intro W hW x; rfl
  mul_mem' := by intro a b ha hb W hW x; exact (ha W hW (b.val x)).trans (hb W hW x)
  inv_mem' := by intro a ha W hW x; simpa using (ha W hW (a.val.symm x)).symm
/-- Isotropic flag model of the rational parabolic subgroups. -/
def parabolics (h : V → V → E) : Set (Subgroup (unitary h)) :=
  {P | ∃ L : Set (Submodule E V), IsChain (· ≤ ·) L ∧ (∀ W ∈ L, ∀ x ∈ W, ∀ y ∈ W, h x y = 0) ∧ P = stabilizer h L}

theorem main : ∀ (F E V : Type*) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (_hdeg : Module.finrank F E = 2) (s : E ≃ₐ[F] E) (_hs : s ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (h : V → V → E) (_add : ∀ x y z, h (x+y) z = h x z + h y z)
    (_smul : ∀ (a : E) x y, h (a • x) y = a * h x y)
    (_herm : ∀ x y, h y x = s (h x y)) (anis : ∀ x, h x x = 0 → x = 0),
    parabolics h = {⊤} ∧
    ∀ [TopologicalSpace (unitary h)] [IsTopologicalGroup (unitary h)]
      (K : Subgroup (unitary h)), IsCompact (K : Set (unitary h)) →
      (∀ H : Subgroup (unitary h), IsCompact (H : Set (unitary h)) → K ≤ H → H = K) →
      ∀ P ∈ parabolics h, (P : Set (unitary h)) * (K : Set (unitary h)) = Set.univ := by sorry
end OMA.S_mo_354901
