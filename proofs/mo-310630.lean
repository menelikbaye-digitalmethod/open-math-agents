import OMAStatements.S_mo_310630
import Mathlib

-- Problem mo-310630: the averaged lift X of a set-theoretic splitting need not satisfy Ker(X^2) = Ker(X),
-- and need not be semisimple.
-- Upstream: statements/mo-310630.lean (declaration OMA.S_mo_310630.main)
--
-- Counterexample: G = DihedralGroup 6, Q = DihedralGroup 2 (the Klein four group), pi reduces the index
-- mod 2, and s sends r 0, r 1, sr 0, sr 1 to r 2, r 1, sr 0, sr 1. For y = sr 5 - 1 one has X (X y) = 0
-- while the coefficient of r 1 in X y is -1/4. A semisimple operator f has Ker(f^2) = Ker(f): f restricted
-- to Ker(f^2) is semisimple and nilpotent, hence zero. So X is not semisimple either.

namespace OMA.P_mo_310630
open OMA.S_mo_310630 DihedralGroup

theorem coeff_avg_mul {G Q : Type} [Group G] [Fintype Q] (s : Q → G) (z : MonoidAlgebra ℂ G) (h : G) :
    (liftAverage s * z).coeff h = (Fintype.card Q : ℂ)⁻¹ * ∑ q, z.coeff ((s q)⁻¹ * h) := by
  rw [liftAverage, smul_mul_assoc, MonoidAlgebra.coeff_smul_apply, Finset.sum_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]

abbrev G := DihedralGroup 6
abbrev Q := DihedralGroup 2

def piFun : G → Q
  | r i => r (ZMod.castHom (by norm_num) (ZMod 2) i)
  | sr i => sr (ZMod.castHom (by norm_num) (ZMod 2) i)

def pi : G →* Q where
  toFun := piFun
  map_one' := by decide
  map_mul' := by decide

def sec : Q → G
  | r i => r (2 + 5 * (i.val : ZMod 6))
  | sr i => sr (i.val : ZMod 6)

theorem sec_spec : ∀ q, pi (sec q) = q := by decide

theorem pi_surj : Function.Surjective pi := fun q => ⟨sec q, sec_spec q⟩

noncomputable def y : MonoidAlgebra ℂ G := MonoidAlgebra.of ℂ G (sr 5) - MonoidAlgebra.of ℂ G 1

def yInt (g : G) : ℤ := (if g = sr 5 then 1 else 0) - (if g = 1 then 1 else 0)

theorem coeff_y (g : G) : y.coeff g = (yInt g : ℂ) := by
  rw [y, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply, yInt]
  push_cast
  simp only [eq_comm]

def T1 (h : G) : ℤ := ∑ q : Q, yInt ((sec q)⁻¹ * h)
def T2 (h : G) : ℤ := ∑ q : Q, ∑ q' : Q, yInt ((sec q')⁻¹ * ((sec q)⁻¹ * h))

theorem T2_zero : ∀ h, T2 h = 0 := by decide
theorem T1_r1 : T1 (r 1) = -1 := by decide

theorem coeff_Xy (h : G) : (liftAverage sec * y).coeff h = (Fintype.card Q : ℂ)⁻¹ * (T1 h : ℂ) := by
  rw [coeff_avg_mul, T1]; push_cast; simp only [coeff_y]

theorem coeff_XXy (h : G) :
    (liftAverage sec * (liftAverage sec * y)).coeff h =
      (Fintype.card Q : ℂ)⁻¹ * ((Fintype.card Q : ℂ)⁻¹ * (T2 h : ℂ)) := by
  rw [coeff_avg_mul]
  simp only [coeff_Xy, T1, T2]
  push_cast
  rw [← Finset.mul_sum]

theorem XXy : liftAverage sec * (liftAverage sec * y) = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [coeff_XXy, T2_zero]; simp

theorem Xy : liftAverage sec * y ≠ 0 := by
  intro h0
  have := congrArg (fun z : MonoidAlgebra ℂ G => z.coeff (r 1)) h0
  simp only [coeff_Xy, T1_r1] at this
  simp at this

theorem ker_ne : LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage sec * liftAverage sec)) ≠
    LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage sec)) := by
  intro he
  have h1 : y ∈ LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage sec * liftAverage sec)) := by
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_assoc]; exact XXy
  rw [he, LinearMap.mem_ker, LinearMap.mulLeft_apply] at h1
  exact Xy h1

theorem ker_of_semisimple {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) : LinearMap.ker (f * f) = LinearMap.ker f := by
  apply le_antisymm
  · set p := LinearMap.ker (f * f)
    have hp : p ∈ f.invtSubmodule := by
      rw [Module.End.mem_invtSubmodule f]
      intro v hv
      simp only [p, Submodule.mem_comap, LinearMap.mem_ker, Module.End.mul_apply] at hv ⊢
      rw [hv, map_zero]
    have hr := hf.restrict hp
    have hn : IsNilpotent (f.restrict ((Module.End.mem_invtSubmodule_iff_mapsTo f).mp hp)) := by
      refine ⟨2, LinearMap.ext fun x => Subtype.ext ?_⟩
      obtain ⟨v, hv⟩ := x
      rw [pow_two]
      exact hv
    have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hn hr
    intro v hv
    have := congrArg (fun φ => (φ ⟨v, hv⟩ : p)) h0
    simp only [LinearMap.restrict_apply, LinearMap.zero_apply] at this
    rw [LinearMap.mem_ker]
    exact congrArg Subtype.val this
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [Module.End.mul_apply, hv, map_zero]

end OMA.P_mo_310630

open OMA.P_mo_310630 in
theorem OMA.solution : type_of% @OMA.S_mo_310630.main := by
  refine ⟨fun H => ker_ne (H G Q pi pi_surj sec sec_spec), fun H => ker_ne ?_⟩
  have := ker_of_semisimple _ (H G Q pi pi_surj sec sec_spec)
  rw [LinearMap.mulLeft_mul]
  exact this
