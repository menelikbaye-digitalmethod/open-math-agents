import OMAStatements.S_mo_323746
import Mathlib
open OMA.S_mo_323746
theorem OMA.solution : type_of% @OMA.S_mo_323746.main := by
  intro B V _ _ _ _ _ rank _ w alt nz cw J sq pos cJ csubI
  let F (x : B) : V x →ₗ[ℝ] V x := LinearMap.id - ((Complex.I • (LinearMap.id : V x →ₗ[ℂ] V x)).restrictScalars ℝ).comp (J x)
  have fe (x) (u : V x) : F x u = u - Complex.I • J x u := rfl
  have fj (x) (u : V x) : F x (J x u) = Complex.I • F x u := by
    simp [fe, sq, smul_sub, smul_smul, Complex.I_mul_I, sub_eq_add_neg, add_comm]
  have sur (x) : Function.Surjective (F x) := by
    letI : FiniteDimensional ℝ (V x) := Module.Finite.trans ℂ (V x)
    apply (LinearMap.injective_iff_surjective).mp
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    by_contra hn
    have he := sub_eq_zero.mp ((fe x u).symm.trans h)
    have hz : w x u (J x u) = 0 := by
      conv_lhs => arg 1; rw [he]
      simp [alt]
    simpa [hz] using pos x u hn
  let d (x : B) : Form ℝ (V x) := ((w x).restrictScalars₁₂ ℝ ℝ).compl₁₂ (F x) (F x)
  refine ⟨d, ?_, fun x u => alt x _, ?_, ?_⟩
  · intro A _ p u v hu hv
    change Continuous (fun a => w (p a) (F (p a) (u a)) (F (p a) (v a)))
    apply cw A p
    · exact csubI A p u _ hu (cJ.comp hu)
    · exact csubI A p v _ hv (cJ.comp hv)
  · intro x u v
    change w x (F x (J x u)) (F x v) = Complex.I * w x (F x u) (F x v)
    simp [fj, smul_eq_mul]
  · intro x
    obtain ⟨a,b,h⟩ := nz x
    obtain ⟨u,hu⟩ := sur x a
    obtain ⟨v,hv⟩ := sur x b
    exact ⟨u,v, by change w x (F x u) (F x v) ≠ 0; simpa [hu,hv] using h⟩
