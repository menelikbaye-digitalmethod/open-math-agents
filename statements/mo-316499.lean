import Mathlib

/-! Source: https://mathoverflow.net/questions/316499 -/

namespace OMA.S_mo_316499

/-- The integral representation obtained from a sign character. -/
abbrev signRep {G : Type*} [Group G] (χ : G →* ℤˣ) : Rep ℤ G :=
  Rep.of (show Representation ℤ G ℤ from
    { toFun := fun g => (χ g : ℤ) • LinearMap.id
      map_one' := by
        apply LinearMap.ext
        intro x
        change (χ 1 : ℤ) * x = x
        simp
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        change (χ (g * h) : ℤ) * x = (χ g : ℤ) * ((χ h : ℤ) * x)
        simp [mul_assoc] })

/-- Reduction mod two of the sign representation is trivial. The resulting
cohomology is isomorphic to the product of the preceding integral sign
cohomology modulo two and the two-torsion of the next integral sign
cohomology. These are the tensor and Tor terms over the integers. -/
theorem main : ∀ (G : Type) [Group G] (χ : G →* ℤˣ) (n : ℕ),
    let V := groupCohomology (signRep χ) n
    let W := groupCohomology (signRep χ) (n + 1)
    let U := groupCohomology (Rep.trivial ℤ G (ZMod 2)) n
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))) ×
      LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))) := by sorry

end OMA.S_mo_316499
