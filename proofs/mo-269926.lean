import OMAStatements.S_mo_269926
import Mathlib
open OMA.S_mo_269926
open scoped BigOperators
private theorem decomp {A : Type*} [Ring A] {d : ℕ} (m : Fin d → A) : m = ∑ j, m j • Pi.single j (1 : A) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]
theorem OMA.solution : type_of% @OMA.S_mo_269926.main := by
  classical
  intro K _ n _ _
  constructor
  · intro d Y _ _ b
    let F : (Fin d → X K n) →ₗ[K] Y := ∑ j, (b.map.flip (basis j)).comp (LinearMap.proj j)
    have hF : ∀ x m, F (pair x m) = b.map x m := by
      intro x m
      conv_rhs => rw [decomp m]
      simp [F, LinearMap.sum_apply, pair, b.bal, basis]
    refine ⟨F, hF, ?_⟩
    intro g hg
    apply LinearMap.ext
    intro v
    have hv : v = ∑ j, pair (v j) (basis (K := K) j) := by
      funext i
      simp [Finset.sum_apply, pair, basis, Pi.single_apply, act, apply_ite, ite_smul]
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun j _ => (hg _ _).trans (hF _ _).symm)
  · intro s t a x m i
    conv_lhs => rw [decomp m]
    simp [pair, act, map_sum, Finset.sum_apply, Finset.sum_smul, basis, smul_smul]
