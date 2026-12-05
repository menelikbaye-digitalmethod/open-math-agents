import Mathlib

/-!
# Trivial action in the Hochschild–Serre spectral sequence

Source: https://mathoverflow.net/questions/321915 (David Levit-Gurevich, 28 January 2019).

Let `G` be a group with normal subgroup `N` and `M` a `G`-module with trivial action.
The question asks whether the vanishing of `d₀` on the 0-row forces the differential
`d₂^{0,1} : H¹(N, M)^{G/N} → H²(G/N, M)` in the Hochschild–Serre spectral sequence to
always be zero.

`main` states the negative answer: there exist a finite group `G`, a normal subgroup
`N : Subgroup G`, a trivial `G`-module `A` (over a commutative ring `k`), a section
`s : G ⧸ N → G`, and a `G`-invariant homomorphism `φ : Additive N →+ A` representing a class
in `H¹(N, A)^{G/N}` whose Hochschild–Serre transgression `d₂^{0,1}([φ])` is nonzero in
`H²(G ⧸ N, A)` (and equivalently `φ` does not extend to a homomorphism `Additive G →+ A`).

Formalisation choices:
* Trivial `G`- and `(G ⧸ N)`-modules on `A` are `Rep.trivial k G A` and `Rep.trivial k (G ⧸ N) A`.
* Since `N` acts trivially on `A`, `H¹(N, A) ≃ (Additive N →+ A)` via
  `groupCohomology.H1IsoOfIsTrivial`, and `G`-invariance is conjugation invariance
  `IsGInvariant G N φ`.
* Given a section `s : G ⧸ N → G` of `QuotientGroup.mk`, the transgression `d₂^{0,1}([φ])`
  is represented in `groupCohomology.cocycles₂ (Rep.trivial k (G ⧸ N) A)` by the 2-cocycle
  `(q₁, q₂) ↦ φ (Additive.ofMul ⟨s q₁ * s q₂ * (s (q₁ * q₂))⁻¹, ...⟩)`.
-/

namespace OMA.S_mo_321915

/-- A homomorphism `φ : Additive N →+ A` is `G`-invariant (lies in `H¹(N, A)^{G/N}`) if it is
invariant under conjugation by every `g : G`. -/
def IsGInvariant (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    {A : Type*} [AddCommGroup A] (φ : Additive N →+ A) : Prop :=
  ∀ (g : G) (n : N),
    φ (Additive.ofMul ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› n.1 n.2 g⟩) =
      φ (Additive.ofMul n)

universe u v

/-- The 2-cocycle `(q₁, q₂) ↦ φ (s q₁ * s q₂ * (s (q₁ * q₂))⁻¹)` representing the
Hochschild–Serre transgression `d₂^{0,1}([φ]) ∈ H²(G ⧸ N, A)`. -/
noncomputable def transgressionCocycle (k : Type u) (G : Type u) [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] (A : Type v) [AddCommGroup A] [Module k A]
    (s : G ⧸ N → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (φ : Additive N →+ A) (hφ : IsGInvariant G N φ) :
    groupCohomology.cocycles₂ (Rep.trivial k (G ⧸ N) A) :=
  let factor : ∀ q₁ q₂ : G ⧸ N, N := fun q₁ q₂ =>
    ⟨s q₁ * s q₂ * (s (q₁ * q₂))⁻¹, by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hs q₁, hs q₂, hs (q₁ * q₂), mul_inv_cancel]⟩
  ⟨fun p => φ (Additive.ofMul (factor p.1 p.2)), by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro q₁ q₂ q₃
    change φ (Additive.ofMul (factor (q₁ * q₂) q₃)) + φ (Additive.ofMul (factor q₁ q₂)) =
      (Rep.trivial k (G ⧸ N) A).ρ q₁ (φ (Additive.ofMul (factor q₂ q₃))) +
        φ (Additive.ofMul (factor q₁ (q₂ * q₃)))
    rw [Representation.isTrivial_apply, add_comm (φ (Additive.ofMul (factor (q₁ * q₂) q₃)))]
    rw [← hφ (s q₁) (factor q₂ q₃)]
    rw [← map_add φ, ← map_add φ, ← ofMul_mul, ← ofMul_mul]
    congr 2
    ext
    simp only [factor, Subgroup.coe_mul]
    group⟩

/-- The answer is NO: there exist a finite group `G`, a normal subgroup `N`, a trivial
`G`-module `A`, a section `s : G ⧸ N → G`, and a `G`-invariant homomorphism `φ : Additive N →+ A`
whose transgression class `d₂^{0,1}([φ])` is nonzero in `H²(G ⧸ N, A)` (and `φ` does not extend
to `G`). -/
theorem main :
    ∃ (k : Type) (_ : CommRing k) (G : Type) (_ : Group G) (_ : Finite G)
      (N : Subgroup G) (_ : N.Normal) (A : Type) (_ : AddCommGroup A) (_ : Module k A)
      (s : G ⧸ N → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
      (φ : Additive N →+ A) (hφ : IsGInvariant G N φ),
      groupCohomology.H2π (Rep.trivial k (G ⧸ N) A)
          (transgressionCocycle k G N A s hs φ hφ) ≠ 0 ∧
        ¬ ∃ ψ : Additive G →+ A, ∀ n : N, ψ (Additive.ofMul n.1) = φ (Additive.ofMul n) := by
  sorry

end OMA.S_mo_321915
