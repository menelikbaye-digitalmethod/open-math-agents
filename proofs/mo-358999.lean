import OMAStatements.S_mo_358999
import Mathlib

/-!
Proof for mo-358999: normal matrices lift to normal elements along every surjective
star homomorphism from a C-star algebra onto the complex n by n matrices.

Idea. A normal matrix y has finite spectrum. Take an injective map v from the complex numbers
to the real numbers with v 0 = 0, and the Lagrange polynomials q (with q z = v z on the
spectrum of y together with 0) and p (with p (v z) = z there, so p 0 = 0). Then s = q(y) is
self-adjoint and p(s) = y by the continuous functional calculus. A self-adjoint lift t of s
exists (the self-adjoint part of any lift), and b = p(t), formed with the non-unital continuous
functional calculus of B, is normal and is mapped to p(s) = y, because star homomorphisms of
C-star algebras are continuous and commute with the functional calculus.
-/

namespace OMA.P_mo_358999

open scoped CStarAlgebra

/-- An injective map from the complex numbers to the real numbers (viewed inside the complex
numbers) that sends 0 to 0. -/
theorem exists_inj : ∃ v : ℂ → ℂ, Function.Injective v ∧ (∀ z, star (v z) = v z) ∧ v 0 = 0 := by
  obtain ⟨e⟩ : Nonempty (ℂ ≃ ℝ) := Cardinal.eq.mp (by rw [Cardinal.mk_complex, Cardinal.mk_real])
  refine ⟨fun z => ((e z - e 0 : ℝ) : ℂ), ?_, ?_, ?_⟩
  · intro a b hab
    have h : e a - e 0 = e b - e 0 := Complex.ofReal_injective hab
    exact e.injective (by linarith)
  · intro z
    exact Complex.conj_ofReal _
  · simp

/-- A normal element with finite spectrum of a unital C-star algebra lifts to a normal element
along every surjective star homomorphism from a (possibly non-unital) C-star algebra. -/
theorem lift_of_finite_spectrum {A B : Type*} [CStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : B →⋆ₙₐ[ℂ] A) (hφ : Function.Surjective φ) (y : A) (hy : IsStarNormal y)
    (hfin : (spectrum ℂ y).Finite) : ∃ b : B, IsStarNormal b ∧ φ b = y := by
  classical
  obtain ⟨v, hvinj, hvreal, hv0⟩ := exists_inj
  set σ : Finset ℂ := insert 0 hfin.toFinset with hσ
  have h0σ : (0 : ℂ) ∈ σ := Finset.mem_insert_self _ _
  have hspσ : ∀ z ∈ spectrum ℂ y, z ∈ σ := fun z hz =>
    Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hz)
  -- q takes the real value v z at each z of σ; p takes the value z at the node v z
  set q : Polynomial ℂ := Lagrange.interpolate σ id v with hq
  set p : Polynomial ℂ := Lagrange.interpolate σ v id with hp
  have hqe : ∀ z ∈ σ, q.eval z = v z := fun z hz =>
    Lagrange.eval_interpolate_at_node (v := id) v Function.injective_id.injOn hz
  have hpe : ∀ z ∈ σ, p.eval (v z) = z := fun z hz =>
    Lagrange.eval_interpolate_at_node (v := v) id hvinj.injOn hz
  have hp0 : p.eval 0 = 0 := by
    have := hpe 0 h0σ
    rwa [hv0] at this
  -- the self-adjoint element s = q(y)
  set s : A := cfc (fun z => q.eval z) y with hs
  have hsa : IsSelfAdjoint s := by
    rw [IsSelfAdjoint, hs, ← cfc_star]
    refine cfc_congr fun z hz => ?_
    show star (q.eval z) = q.eval z
    rw [hqe z (hspσ z hz), hvreal]
  -- p(s) = y
  have hps : cfc (fun z => p.eval z) s = y := by
    rw [hs, ← cfc_comp (fun z => p.eval z) (fun z => q.eval z) y hy
      p.continuous.continuousOn q.continuous.continuousOn]
    have : cfc (fun z => p.eval (q.eval z)) y = cfc (id : ℂ → ℂ) y := by
      refine cfc_congr fun z hz => ?_
      simp only [id]
      rw [hqe z (hspσ z hz), hpe z (hspσ z hz)]
    rw [show ((fun z => p.eval z) ∘ fun z => q.eval z) = fun z => p.eval (q.eval z) from rfl,
      this, cfc_id ℂ y]
  -- a self-adjoint lift t of s
  obtain ⟨b0, hb0⟩ := hφ s
  set t : B := (2⁻¹ : ℂ) • (b0 + star b0) with ht
  have hta : IsSelfAdjoint t := by
    rw [IsSelfAdjoint, ht, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hφt : φ t = s := by
    rw [ht, map_smul, map_add, map_star, hb0, hsa.star_eq, ← two_smul ℂ s, smul_smul]
    simp
  have htn : IsStarNormal t := hta.isStarNormal
  -- the normal lift b = p(t)
  refine ⟨cfcₙ (fun z => p.eval z) t, cfcₙ_predicate _ _, ?_⟩
  have hsn : IsStarNormal (φ t) := by rw [hφt]; exact hsa.isStarNormal
  rw [φ.map_cfcₙ (fun z => p.eval z) t p.continuous.continuousOn hp0 (map_continuous φ) htn hsn,
    hφt, cfcₙ_eq_cfc p.continuous.continuousOn hp0, hps]

end OMA.P_mo_358999

section

open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_358999.main := by
  intro n B _ φ hφ y hy
  exact OMA.P_mo_358999.lift_of_finite_spectrum φ hφ y hy (Matrix.finite_spectrum y)

end
