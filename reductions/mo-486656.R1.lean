import OMAStatements.S_mo_486656

/-! Separate the elementary necessity and area identity from smooth division by
a submersion and the planar flow-box theorem. -/
namespace OMA.R_mo_486656_R1
noncomputable section
open OMA.S_mo_486656 Filter
open scoped Topology ContDiff

def H1 : Prop := ∀ φ : GermFun, Generates φ → Criterion φ

/-- Smooth division in submersion coordinates (Hadamard's lemma). -/
def H2 : Prop := ∀ φ : GermFun, smooth φ → Criterion φ →
  ∃ a p q : GermFun, smooth a ∧ smooth p ∧ smooth q ∧ a 0 = 0 ∧
    (p 0 ≠ 0 ∨ q 0 ≠ 0) ∧ ∀ᶠ z in 𝓝 (0 : Plane),
      A φ z = a z * p z ∧ B φ z = a z * q z

/-- Every nonsingular smooth planar one-form is locally a multiple of dv. -/
def H3 : Prop := ∀ p q : GermFun, smooth p → smooth q → (p 0 ≠ 0 ∨ q 0 ≠ 0) →
  ∃ h v : GermFun, smooth h ∧ smooth v ∧ v 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : Plane), p z = h z * dx v z ∧ q z = h z * dy v z

/-- Take the exterior derivative of x dy - dφ = u dv. -/
def H4 : Prop := ∀ φ u v : GermFun, smooth φ → smooth u → smooth v →
  (∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z) →
    ∀ᶠ z in 𝓝 (0 : Plane), jac u v z = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_486656.main := by
  intro necessity division coordinates area φ hφ
  refine ⟨necessity φ, ?_⟩
  intro criterion
  obtain ⟨a,p,q,ha,hp,hq,ha0,hn,hcoeff⟩ := division φ hφ criterion
  obtain ⟨h,v,hh,hv,hv0,hrep⟩ := coordinates p q hp hq hn
  let u : GermFun := fun z => a z * h z
  have hu : smooth u := (ha.and hh).mono (fun _ hx => hx.1.mul hx.2)
  have hboth : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z := by
    filter_upwards [hcoeff,hrep] with z hz hz'
    exact ⟨by change A φ z = (a z * h z) * dx v z; rw [hz.1,hz'.1,mul_assoc], by change B φ z = (a z * h z) * dy v z; rw [hz.2,hz'.2,mul_assoc]⟩
  refine ⟨u,v,hu,hv,by simp [u,ha0],hv0,?_⟩
  exact (area φ u v hφ hu hv hboth).and hboth

end
end OMA.R_mo_486656_R1
