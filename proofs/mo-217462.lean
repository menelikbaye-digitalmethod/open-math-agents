import OMAStatements.S_mo_217462
import Mathlib

open Module

namespace OMA.P_mo_217462

variable {H : Type} [Group H]

theorem invol_trivial (e : MulAut H ≃* Multiplicative ℤ) (σ : MulAut H) (h : σ * σ = 1) :
    σ = 1 := by
  have h1 : e σ * e σ = 1 := by rw [← map_mul, h, map_one]
  have h2 : Multiplicative.toAdd (e σ) + Multiplicative.toAdd (e σ) = 0 := by
    rw [← toAdd_mul, h1]; rfl
  have h3 : e σ = 1 := by
    have : Multiplicative.toAdd (e σ) = 0 := by omega
    exact this
  exact e.injective (by rw [h3, map_one])

theorem comm_of (e : MulAut H ≃* Multiplicative ℤ) : ∀ a b : H, a * b = b * a := by
  haveI : IsCyclic (MulAut H) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let f := (MulAut.conj : H →* MulAut H).rangeRestrict
  have hf : f.ker ≤ Subgroup.center H := by
    intro x hx
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg (fun φ : MulAut H => φ g) hx
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc g * x = x * g * x⁻¹ * x := by rw [this]
      _ = x * g := by group
  intro a b
  exact (commGroupOfCyclicCenterQuotient f hf).mul_comm a b


theorem final : ∃ (G : Type) (_ : Group G), ∀ (H : Type) [Group H], IsEmpty (MulAut H ≃* G) := by
  classical
  refine ⟨Multiplicative ℤ, inferInstance, fun H _ => ⟨fun e => ?_⟩⟩
  have hc := comm_of e
  let ι : MulAut H :=
    { toFun := fun x => x⁻¹, invFun := fun x => x⁻¹, left_inv := fun x => inv_inv x,
      right_inv := fun x => inv_inv x, map_mul' := fun a b => by rw [mul_inv_rev, hc] }
  have hι : ι * ι = 1 := by
    ext x
    simp [ι]
  have hι1 := invol_trivial e ι hι
  have hinv : ∀ x : H, x⁻¹ = x := fun x => by
    have := congrArg (fun φ : MulAut H => φ x) hι1
    simpa [ι] using this
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  have h2 : ∀ x : Additive H, (2 : ℕ) • x = 0 := by
    intro x
    have hx : x + x = 0 := by
      change Additive.ofMul (Additive.toMul x * Additive.toMul x) = Additive.ofMul 1
      congr 1
      calc Additive.toMul x * Additive.toMul x
          = Additive.toMul x * (Additive.toMul x)⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel _
    rw [two_nsmul, hx]
  letI : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule h2
  let b := Basis.ofVectorSpace (ZMod 2) (Additive H)
  by_cases hs : Subsingleton (Basis.ofVectorSpaceIndex (ZMod 2) (Additive H))
  · have hr : Module.rank (ZMod 2) (Additive H) ≤ 1 := by
      rw [← b.mk_eq_rank'']
      exact Cardinal.le_one_iff_subsingleton.mpr hs
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hr
    have hall : ∀ σ : MulAut H, σ = 1 := by
      intro σ
      let f : Additive H ≃+ Additive H := MulEquiv.toAdditive σ
      have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
      have hfv : f v₀ = v₀ := by
        obtain ⟨s, hs⟩ := hv₀ (f v₀)
        rcases h01 s with rfl | rfl
        · rw [zero_smul] at hs
          have : v₀ = 0 := f.injective (by rw [← hs, map_zero])
          rw [this, map_zero]
        · rw [one_smul] at hs
          exact hs.symm
      have hf : ∀ y, f y = y := by
        intro y
        obtain ⟨r, rfl⟩ := hv₀ y
        rcases h01 r with rfl | rfl
        · rw [zero_smul, map_zero]
        · rw [one_smul]
          exact hfv
      ext x
      exact hf (Additive.ofMul x)
    have h1 := hall (e.symm (Multiplicative.ofAdd 1))
    have h3 : Multiplicative.ofAdd (1 : ℤ) = 1 := by
      have := congrArg e h1
      simpa using this
    exact absurd (congrArg Multiplicative.toAdd h3) (by decide)
  · rw [not_subsingleton_iff_nontrivial] at hs
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Basis.ofVectorSpaceIndex (ZMod 2) (Additive H))
    let τ : Additive H ≃ₗ[ZMod 2] Additive H := b.equiv b (_root_.Equiv.swap i j)
    have hττ : τ.trans τ = LinearEquiv.refl (ZMod 2) (Additive H) := by
      refine b.ext' fun k => ?_
      simp [τ, Basis.equiv_apply, _root_.Equiv.swap_apply_self]
    let σ : MulAut H := MulEquiv.toAdditive.symm τ.toAddEquiv
    have hσσ : σ * σ = 1 := by
      ext x
      have := congrArg (fun φ : Additive H ≃ₗ[ZMod 2] Additive H => φ (Additive.ofMul x)) hττ
      exact this
    have hσ1 := invol_trivial e σ hσσ
    have hbi : τ (b i) = b i := by
      have := congrArg (fun φ : MulAut H => φ (Additive.toMul (b i))) hσ1
      exact this
    have hbj : τ (b i) = b j := by simp [τ, Basis.equiv_apply]
    exact hij (b.injective (hbi.symm.trans hbj))

end OMA.P_mo_217462

theorem OMA.solution : type_of% @OMA.S_mo_217462.main := OMA.P_mo_217462.final
