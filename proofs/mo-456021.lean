import OMAStatements.S_mo_456021

namespace OMA.P_mo_456021

open OMA.S_mo_456021
noncomputable section

def shift (g : G) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ).prod
    (LinearMap.snd ℂ ℂ ℂ + (g.toAdd : ℂ) • LinearMap.fst ℂ ℂ ℂ)

theorem shift_apply (g : G) (v : ℂ × ℂ) :
    shift g v = (v.1, v.2 + (g.toAdd : ℂ) * v.1) := rfl

def shear : Representation ℂ G (ℂ × ℂ) where
  toFun := shift
  map_one' := by
    apply LinearMap.ext
    intro v
    rw [shift_apply]
    change (v.1, v.2 + ((0 : ℤ) : ℂ) * v.1) = v
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change shift (g * h) v = shift g (shift h v)
    simp only [shift_apply, Prod.mk.injEq, true_and]
    change v.2 + ((g.toAdd + h.toAdd : ℤ) : ℂ) * v.1 =
      v.2 + (h.toAdd : ℂ) * v.1 + (g.toAdd : ℂ) * v.1
    push_cast
    ring

def phi : (Representation.leftRegular ℂ G).IntertwiningMap shear :=
  (Representation.leftRegularMapEquiv shear).symm (1, 0)

theorem phi_single (g : G) :
    phi (MonoidAlgebra.single g 1) = (1, (g.toAdd : ℂ)) := by
  unfold phi
  rw [Representation.leftRegularMapEquiv_symm_single]
  change shift g (1, 0) = _
  simp [shift_apply]

def augmentation : R →ₗ[ℂ] ℂ := (LinearMap.fst ℂ ℂ ℂ).comp phi.toLinearMap
def moment : R →ₗ[ℂ] ℂ := (LinearMap.snd ℂ ℂ ℂ).comp phi.toLinearMap

theorem aug_single (g : G) : augmentation (MonoidAlgebra.single g 1) = 1 := by
  change (phi (MonoidAlgebra.single g 1)).1 = 1
  rw [phi_single]

theorem moment_single (g : G) : moment (MonoidAlgebra.single g 1) = (g.toAdd : ℂ) := by
  change (phi (MonoidAlgebra.single g 1)).2 = _
  rw [phi_single]

theorem aug_invariant (g : G) (x : R) :
    augmentation (Representation.leftRegular ℂ G g x) = augmentation x := by
  change (phi (Representation.leftRegular ℂ G g x)).1 = (phi x).1
  rw [phi.isIntertwining]
  change (shift g (phi x)).1 = _
  rw [shift_apply]

theorem moment_invariant (g : G) (x : R) (hx : x ∈ augmentation.ker) :
    moment (Representation.leftRegular ℂ G g x) = moment x := by
  change (phi x).1 = 0 at hx
  change (phi (Representation.leftRegular ℂ G g x)).2 = (phi x).2
  rw [phi.isIntertwining]
  change (shift g (phi x)).2 = _
  simp [shift_apply, hx]

theorem proper_kernel : augmentation.ker ≠ ⊤ := by
  intro h
  have h1 : MonoidAlgebra.single 1 (1 : ℂ) ∈ augmentation.ker := by rw [h]; exact Submodule.mem_top
  rw [LinearMap.mem_ker, aug_single] at h1
  exact one_ne_zero h1

theorem aug_surjective : Function.Surjective augmentation := by
  intro c
  exact ⟨c • MonoidAlgebra.single 1 1, by rw [map_smul, aug_single, smul_eq_mul, mul_one]⟩

theorem moment_surjective : Function.Surjective (moment.domRestrict augmentation.ker) := by
  intro c
  let t : R := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 - MonoidAlgebra.single 1 1
  have ht : t ∈ augmentation.ker := by simp [t, LinearMap.mem_ker, aug_single]
  have hm : moment t = 1 := by
    rw [show moment t = moment (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) -
        moment (MonoidAlgebra.single 1 1) from map_sub _ _ _, moment_single, moment_single]
    change ((1 : ℤ) : ℂ) - ((0 : ℤ) : ℂ) = 1
    norm_num
  exact ⟨⟨c • t, augmentation.ker.smul_mem c ht⟩, by
    change moment (c • t) = c
    simp [hm]⟩

theorem unique_quotient (H : Type) [Group H] (χ : Representation ℂ H ℂ)
    (f g : (Representation.leftRegular ℂ H).IntertwiningMap χ)
    (hf : f (MonoidAlgebra.single 1 1) ≠ 0) : ∃ c : ℂ, g = c • f := by
  let e := Representation.leftRegularMapEquiv χ
  have he : e f ≠ 0 := by
    intro h
    have h1 := congrArg e.symm h
    rw [LinearEquiv.symm_apply_apply, map_zero] at h1
    exact hf (by rw [h1]; simp)
  refine ⟨e g / e f, e.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he]

end

end OMA.P_mo_456021

open OMA.P_mo_456021

theorem OMA.solution : type_of% @OMA.S_mo_456021.main := by
  refine ⟨⟨augmentation, moment, proper_kernel, aug_surjective, moment_surjective,
    aug_invariant, ?_⟩, fun H _ χ f g hf => unique_quotient H χ f g hf⟩
  intro g x hx
  exact ⟨by rw [LinearMap.mem_ker, aug_invariant]; exact hx, moment_invariant g x hx⟩
