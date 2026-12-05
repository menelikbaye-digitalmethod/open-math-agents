import OMAStatements.S_mo_460657
import Mathlib

/-!
Disproof of MathOverflow 460657 (the question has no answers; this is a direct construction).
On `S^2 ⊆ ℝ^3` let `R x v = x × v` (the standard structure), let `p x = (-x₁, x₀, 0)`
(a tangent field), `q x = x × p x`, and `N x v = ⟪v, q x⟫ p x`. Since `⟪p, q⟫ = 0` we get
`N x ∘ N x = 0`, and `J x = (1 + N x) ∘ R x ∘ (1 - N x)` is a smooth almost complex
structure on `S^2`, given by polynomials. It does not preserve length: at `x = e₀`,
`J x e₂ = (0, -2, -1)` has squared norm `5`. Any cross product has `‖e₀ × e₂‖² = 1`, so no
cross product restricts to `J`.
-/

namespace OMA.P_mo_460657

open OMA.S_mo_460657

def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def P (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 1, x 0, 0]

def Q (x : Fin 3 → ℝ) : Fin 3 → ℝ := cr x (P x)

def Nf (x v : Fin 3 → ℝ) : Fin 3 → ℝ := (v ⬝ᵥ Q x) • P x

def jf (x v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr x (v - Nf x v) + Nf x (cr x (v - Nf x v))

def Jl (x : E 2) : E 2 →ₗ[ℝ] E 2 where
  toFun v := WithLp.toLp 2 (jf x.ofLp v.ofLp)
  map_add' a b := by
    ext i; fin_cases i <;> simp [jf, Nf, cr, P, Q, dotProduct, Fin.sum_univ_three] <;> ring
  map_smul' r a := by
    ext i; fin_cases i <;> simp [jf, Nf, cr, P, Q, dotProduct, Fin.sum_univ_three] <;> ring

noncomputable def J (x : E 2) : E 2 →L[ℝ] E 2 := LinearMap.toContinuousLinearMap (Jl x)

lemma J_apply (x v : E 2) (i : Fin 3) : J x v i = jf x.ofLp v.ofLp i := rfl

lemma J_ofLp (x v : E 2) : (J x v).ofLp = jf x.ofLp v.ofLp := rfl

lemma J_smooth : ContDiff ℝ (⊤ : ℕ∞) J := by
  refine contDiff_clm_apply_iff.2 fun y => (contDiff_piLp 2).2 fun i => ?_
  simp only [J_apply]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun x : E 2 => x 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : E 2 => x 1 := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : E 2 => x 2 := contDiff_piLp_apply 2
  fin_cases i <;> simp [jf, Nf, cr, P, Q, dotProduct, Fin.sum_univ_three] <;> fun_prop

lemma J_acs : IsAlmostComplexOnSphere 2 J := by
  intro x hx v hv
  have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq x
    simp [mem_sphere_zero_iff_norm.1 hx, Fin.sum_univ_three] at this
    linarith
  have hv' : x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using hv
  constructor
  · simp only [PiLp.inner_apply, J_apply]
    simp [jf, Nf, cr, P, Q, dotProduct, Fin.sum_univ_three]
    ring
  · ext i
    simp only [J_apply, J_ofLp]
    fin_cases i <;> simp [jf, Nf, cr, P, Q, dotProduct, Fin.sum_univ_three]
    · linear_combination x 0 * hv' - v 0 * hx'
    · linear_combination x 1 * hv' - v 1 * hx'
    · linear_combination x 2 * hv' - v 2 * hx'

end OMA.P_mo_460657

open OMA.P_mo_460657 OMA.S_mo_460657 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460657.main) := by
  intro h
  obtain ⟨c, ⟨-, -, hn⟩, hc⟩ := h 2 J J_smooth J_acs
  have hx : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Metric.sphere (0 : E 2) 1 := by simp
  have key := hc _ hx (EuclideanSpace.single 2 1) (by simp [EuclideanSpace.inner_single_left])
  have h1 := hn (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  rw [key, EuclideanSpace.norm_sq_eq] at h1
  simp [Fin.sum_univ_three, J_apply, jf, Nf, cr, P, Q, dotProduct] at h1
  simp [EuclideanSpace.inner_single_left] at h1
