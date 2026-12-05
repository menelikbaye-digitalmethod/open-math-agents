import OMAStatements.S_mo_485612
import Mathlib

/-!
# Disproof of MathOverflow 485612

Counterexample: take `G = alternatingGroup (Fin 4)` with the discrete topology (a finite compact
Hausdorff topological group), `π₁` the trivial 1-dimensional unitary representation on `ℂ`, and
`π₂` the 3-dimensional irreducible unitary representation on `EuclideanSpace ℂ (Fin 3)` obtained
by conjugating the standard permutation representation on the zero-sum hyperplane of `ℂ⁴` by the
orthonormal Klein four-group basis.

- Both `π₁` and `π₂` are strongly continuous, unitary, and irreducible.
- `π₁` and `π₂` are not unitarily equivalent (since `π₁` is trivial while `π₂` acts nontrivially).
- For every `g ∈ A₄`, `1 ∈ spectrum ℂ (π₁.op g)` and `1 ∈ spectrum ℂ (π₂.op g)` because every
  even permutation of `Fin 4` fixes a nonzero zero-sum vector in `ℂ⁴`.
-/

namespace MO485612

open OMA.S_mo_485612
open scoped InnerProductSpace

private abbrev G := alternatingGroup (Fin 4)

private local instance : TopologicalSpace G := ⊥
private local instance : DiscreteTopology G := ⟨rfl⟩

private abbrev H2 := EuclideanSpace ℂ (Fin 3)
private abbrev E4 := EuclideanSpace ℂ (Fin 4)

/-- Isometric embedding of `ℂ³` onto the zero-sum hyperplane of `ℂ⁴`. -/
private noncomputable def phi : H2 →ₗ[ℂ] E4 where
  toFun x := WithLp.toLp 2 fun i : Fin 4 =>
    match i with
    | 0 => (x 0 + x 1 + x 2) / 2
    | 1 => (x 0 - x 1 - x 2) / 2
    | 2 => (-x 0 + x 1 - x 2) / 2
    | 3 => (-x 0 - x 1 + x 2) / 2
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Orthogonal projection from `ℂ⁴` to `ℂ³` (left inverse to `phi`). -/
private noncomputable def psi : E4 →ₗ[ℂ] H2 where
  toFun y := WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | 0 => y 0 + y 1
    | 1 => y 0 + y 2
    | 2 => y 0 + y 3
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma phi_sum_zero (x : H2) : ∑ i : Fin 4, (phi x) i = 0 := by
  rw [Fin.sum_univ_four]
  change (x 0 + x 1 + x 2) / 2 + (x 0 - x 1 - x 2) / 2 +
    (-x 0 + x 1 - x 2) / 2 + (-x 0 - x 1 + x 2) / 2 = 0
  ring

private lemma psi_phi (x : H2) : psi (phi x) = x := by
  ext i
  fin_cases i
  · change (x 0 + x 1 + x 2) / 2 + (x 0 - x 1 - x 2) / 2 = x 0; ring
  · change (x 0 + x 1 + x 2) / 2 + (-x 0 + x 1 - x 2) / 2 = x 1; ring
  · change (x 0 + x 1 + x 2) / 2 + (-x 0 - x 1 + x 2) / 2 = x 2; ring

private lemma phi_psi_of_sum_zero (y : E4) (hy : ∑ i : Fin 4, y i = 0) :
    phi (psi y) = y := by
  rw [Fin.sum_univ_four] at hy
  ext i
  fin_cases i
  · change ((y 0 + y 1) + (y 0 + y 2) + (y 0 + y 3)) / 2 = y 0
    linear_combination (1 / 2 : ℂ) * hy
  · change ((y 0 + y 1) - (y 0 + y 2) - (y 0 + y 3)) / 2 = y 1
    linear_combination -(1 / 2 : ℂ) * hy
  · change (-(y 0 + y 1) + (y 0 + y 2) - (y 0 + y 3)) / 2 = y 2
    linear_combination -(1 / 2 : ℂ) * hy
  · change (-(y 0 + y 1) - (y 0 + y 2) + (y 0 + y 3)) / 2 = y 3
    linear_combination -(1 / 2 : ℂ) * hy

private lemma phi_inner (x y : H2) : ⟪phi x, phi y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  change (y 0 + y 1 + y 2) / 2 * starRingEnd ℂ ((x 0 + x 1 + x 2) / 2) +
    (y 0 - y 1 - y 2) / 2 * starRingEnd ℂ ((x 0 - x 1 - x 2) / 2) +
    (-y 0 + y 1 - y 2) / 2 * starRingEnd ℂ ((-x 0 + x 1 - x 2) / 2) +
    (-y 0 - y 1 + y 2) / 2 * starRingEnd ℂ ((-x 0 - x 1 + x 2) / 2) =
    y 0 * starRingEnd ℂ (x 0) + y 1 * starRingEnd ℂ (x 1) + y 2 * starRingEnd ℂ (x 2)
  simp only [map_div₀, map_add, map_sub, map_neg, Complex.conj_ofNat]
  ring

/-- Coordinate permutation linear map on `ℂ⁴`. -/
private def perm4 (g : G) : E4 →ₗ[ℂ] E4 where
  toFun y := WithLp.toLp 2 (fun i => y (g.1⁻¹ i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma perm4_sum_zero (g : G) (y : E4) (hy : ∑ i : Fin 4, y i = 0) :
    ∑ i : Fin 4, (perm4 g y) i = 0 := by
  change ∑ i : Fin 4, y (g.1⁻¹ i) = 0
  rw [Equiv.sum_comp g.1⁻¹ (fun i => y i), hy]

private lemma perm4_one (y : E4) : perm4 1 y = y := by
  ext i; rfl

private lemma perm4_mul (g h : G) (y : E4) : perm4 (g * h) y = perm4 g (perm4 h y) := by
  ext i
  change y ((g.1 * h.1)⁻¹ i) = y (h.1⁻¹ (g.1⁻¹ i))
  rw [mul_inv_rev]
  rfl

private lemma perm4_inner (g : G) (y z : E4) :
    ⟪perm4 g y, z⟫_ℂ = ⟪y, perm4 g⁻¹ z⟫_ℂ := by
  simp only [PiLp.inner_apply, perm4, LinearMap.coe_mk, AddHom.coe_mk]
  have hcomp := Equiv.sum_comp g.1 (fun i => ⟪y (g.1⁻¹ i), z i⟫_ℂ)
  rw [← hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Bounded linear operator on `H2 = EuclideanSpace ℂ (Fin 3)` induced by `g ∈ A₄`. -/
private noncomputable def permOp (g : G) : H2 →L[ℂ] H2 :=
  (psi.comp ((perm4 g).comp phi)).toContinuousLinearMap

private lemma phi_permOp (g : G) (x : H2) :
    phi (permOp g x) = perm4 g (phi x) :=
  phi_psi_of_sum_zero _ (perm4_sum_zero g _ (phi_sum_zero x))

private lemma permOp_one : permOp 1 = 1 := by
  ext x i
  change (psi (perm4 1 (phi x))) i = x i
  rw [perm4_one, psi_phi]

private lemma permOp_mul (g h : G) : permOp (g * h) = permOp g * permOp h := by
  ext x i
  change (psi (perm4 (g * h) (phi x))) i = (psi (perm4 g (phi (permOp h x)))) i
  rw [phi_permOp, perm4_mul]

private lemma permOp_star (g : G) : star (permOp g) = permOp g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← phi_inner (permOp g⁻¹ x) y, ← phi_inner x (permOp g y), phi_permOp, phi_permOp,
    perm4_inner, inv_inv]

private lemma permOp_mem_unitary (g : G) : permOp g ∈ unitary (H2 →L[ℂ] H2) := by
  rw [Unitary.mem_iff, permOp_star, ← permOp_mul, ← permOp_mul, inv_mul_cancel, mul_inv_cancel,
    permOp_one]
  exact ⟨rfl, rfl⟩

/-- The trivial 1-dimensional unitary representation of `A₄` on `ℂ`. -/
private noncomputable def pi1 : UnitaryRep G ℂ where
  toFun := 1
  stronglyContinuous := fun _ => continuous_of_discreteTopology

/-- The 3-dimensional irreducible unitary representation of `A₄` on `H2`. -/
private noncomputable def pi2 : UnitaryRep G H2 where
  toFun :=
    { toFun := fun g => ⟨permOp g, permOp_mem_unitary g⟩
      map_one' := Subtype.ext permOp_one
      map_mul' := fun g h => Subtype.ext (permOp_mul g h) }
  stronglyContinuous := fun _ => continuous_of_discreteTopology

private lemma pi1_op (g : G) : pi1.op g = 1 := rfl

private lemma pi1_irred : IsIrreducible pi1 := by
  refine ⟨inferInstance, fun W _ _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    rw [eq_top_iff]
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hW
      ext x
      exact ⟨fun hx => h x hx, fun hx => hx ▸ W.zero_mem⟩
    intro x _
    have hx : x = (x * v⁻¹) • v := by
      simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0]
    rw [hx]
    exact W.smul_mem _ hvW

/-- Standard basis vectors of `H2 = ℂ³`. -/
private def e1 : H2 := WithLp.toLp 2 fun i : Fin 3 => match i with | 0 => 1 | 1 => 0 | 2 => 0
private def e2 : H2 := WithLp.toLp 2 fun i : Fin 3 => match i with | 0 => 0 | 1 => 1 | 2 => 0
private def e3 : H2 := WithLp.toLp 2 fun i : Fin 3 => match i with | 0 => 0 | 1 => 0 | 2 => 1

private lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have h0 : e1 0 = (0 : H2) 0 := congrArg (fun x : H2 => x 0) h
  norm_num [e1] at h0

private def k1 : G :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    rfl⟩

private def k2 : G :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    rfl⟩

private def k3 : G :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    rfl⟩

private def r3 : G :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    rfl⟩

private lemma add_k1 (v : H2) : v + pi2.op k1 v = (2 * v 0) • e1 := by
  have h0 : k1.1⁻¹ 0 = 1 := by decide
  have h1 : k1.1⁻¹ 1 = 0 := by decide
  have h2 : k1.1⁻¹ 2 = 3 := by decide
  have h3 : k1.1⁻¹ 3 = 2 := by decide
  ext i
  fin_cases i
  · change v 0 + ((phi v) (k1.1⁻¹ 0) + (phi v) (k1.1⁻¹ 1)) = (2 * v 0) * 1
    rw [h0, h1]
    change v 0 + ((v 0 - v 1 - v 2) / 2 + (v 0 + v 1 + v 2) / 2) = (2 * v 0) * 1
    ring
  · change v 1 + ((phi v) (k1.1⁻¹ 0) + (phi v) (k1.1⁻¹ 2)) = (2 * v 0) * 0
    rw [h0, h2]
    change v 1 + ((v 0 - v 1 - v 2) / 2 + (-v 0 - v 1 + v 2) / 2) = (2 * v 0) * 0
    ring
  · change v 2 + ((phi v) (k1.1⁻¹ 0) + (phi v) (k1.1⁻¹ 3)) = (2 * v 0) * 0
    rw [h0, h3]
    change v 2 + ((v 0 - v 1 - v 2) / 2 + (-v 0 + v 1 - v 2) / 2) = (2 * v 0) * 0
    ring

private lemma add_k2 (v : H2) : v + pi2.op k2 v = (2 * v 1) • e2 := by
  have h0 : k2.1⁻¹ 0 = 2 := by decide
  have h1 : k2.1⁻¹ 1 = 3 := by decide
  have h2 : k2.1⁻¹ 2 = 0 := by decide
  have h3 : k2.1⁻¹ 3 = 1 := by decide
  ext i
  fin_cases i
  · change v 0 + ((phi v) (k2.1⁻¹ 0) + (phi v) (k2.1⁻¹ 1)) = (2 * v 1) * 0
    rw [h0, h1]
    change v 0 + ((-v 0 + v 1 - v 2) / 2 + (-v 0 - v 1 + v 2) / 2) = (2 * v 1) * 0
    ring
  · change v 1 + ((phi v) (k2.1⁻¹ 0) + (phi v) (k2.1⁻¹ 2)) = (2 * v 1) * 1
    rw [h0, h2]
    change v 1 + ((-v 0 + v 1 - v 2) / 2 + (v 0 + v 1 + v 2) / 2) = (2 * v 1) * 1
    ring
  · change v 2 + ((phi v) (k2.1⁻¹ 0) + (phi v) (k2.1⁻¹ 3)) = (2 * v 1) * 0
    rw [h0, h3]
    change v 2 + ((-v 0 + v 1 - v 2) / 2 + (v 0 - v 1 - v 2) / 2) = (2 * v 1) * 0
    ring

private lemma add_k3 (v : H2) : v + pi2.op k3 v = (2 * v 2) • e3 := by
  have h0 : k3.1⁻¹ 0 = 3 := by decide
  have h1 : k3.1⁻¹ 1 = 2 := by decide
  have h2 : k3.1⁻¹ 2 = 1 := by decide
  have h3 : k3.1⁻¹ 3 = 0 := by decide
  ext i
  fin_cases i
  · change v 0 + ((phi v) (k3.1⁻¹ 0) + (phi v) (k3.1⁻¹ 1)) = (2 * v 2) * 0
    rw [h0, h1]
    change v 0 + ((-v 0 - v 1 + v 2) / 2 + (-v 0 + v 1 - v 2) / 2) = (2 * v 2) * 0
    ring
  · change v 1 + ((phi v) (k3.1⁻¹ 0) + (phi v) (k3.1⁻¹ 2)) = (2 * v 2) * 0
    rw [h0, h2]
    change v 1 + ((-v 0 - v 1 + v 2) / 2 + (v 0 - v 1 - v 2) / 2) = (2 * v 2) * 0
    ring
  · change v 2 + ((phi v) (k3.1⁻¹ 0) + (phi v) (k3.1⁻¹ 3)) = (2 * v 2) * 1
    rw [h0, h3]
    change v 2 + ((-v 0 - v 1 + v 2) / 2 + (v 0 + v 1 + v 2) / 2) = (2 * v 2) * 1
    ring

private lemma r3_e1 : pi2.op r3 e1 = -e3 := by
  have h0 : r3.1⁻¹ 0 = 2 := by decide
  have h1 : r3.1⁻¹ 1 = 0 := by decide
  have h2 : r3.1⁻¹ 2 = 1 := by decide
  have h3 : r3.1⁻¹ 3 = 3 := by decide
  ext i
  fin_cases i
  · change (phi e1) (r3.1⁻¹ 0) + (phi e1) (r3.1⁻¹ 1) = -0
    rw [h0, h1]; norm_num [phi, e1]
  · change (phi e1) (r3.1⁻¹ 0) + (phi e1) (r3.1⁻¹ 2) = -0
    rw [h0, h2]; norm_num [phi, e1]
  · change (phi e1) (r3.1⁻¹ 0) + (phi e1) (r3.1⁻¹ 3) = -1
    rw [h0, h3]; norm_num [phi, e1]

private lemma r3_e3 : pi2.op r3 e3 = -e2 := by
  have h0 : r3.1⁻¹ 0 = 2 := by decide
  have h1 : r3.1⁻¹ 1 = 0 := by decide
  have h2 : r3.1⁻¹ 2 = 1 := by decide
  have h3 : r3.1⁻¹ 3 = 3 := by decide
  ext i
  fin_cases i
  · change (phi e3) (r3.1⁻¹ 0) + (phi e3) (r3.1⁻¹ 1) = -0
    rw [h0, h1]; norm_num [phi, e3]
  · change (phi e3) (r3.1⁻¹ 0) + (phi e3) (r3.1⁻¹ 2) = -1
    rw [h0, h2]; norm_num [phi, e3]
  · change (phi e3) (r3.1⁻¹ 0) + (phi e3) (r3.1⁻¹ 3) = -0
    rw [h0, h3]; norm_num [phi, e3]

private lemma r3_e2 : pi2.op r3 e2 = e1 := by
  have h0 : r3.1⁻¹ 0 = 2 := by decide
  have h1 : r3.1⁻¹ 1 = 0 := by decide
  have h2 : r3.1⁻¹ 2 = 1 := by decide
  have h3 : r3.1⁻¹ 3 = 3 := by decide
  ext i
  fin_cases i
  · change (phi e2) (r3.1⁻¹ 0) + (phi e2) (r3.1⁻¹ 1) = 1
    rw [h0, h1]; norm_num [phi, e2]
  · change (phi e2) (r3.1⁻¹ 0) + (phi e2) (r3.1⁻¹ 2) = 0
    rw [h0, h2]; norm_num [phi, e2]
  · change (phi e2) (r3.1⁻¹ 0) + (phi e2) (r3.1⁻¹ 3) = 0
    rw [h0, h3]; norm_num [phi, e2]

private lemma decomp_H2 (x : H2) : x = x 0 • e1 + x 1 • e2 + x 2 • e3 := by
  ext i
  fin_cases i <;> simp [e1, e2, e3]

private lemma pi2_irred : IsIrreducible pi2 := by
  refine ⟨⟨e1, 0, e1_ne_zero⟩, fun W _ hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext x
      exact ⟨fun hx => h x hx, fun hx => hx ▸ W.zero_mem⟩
    have hmem_one : e1 ∈ W ∨ e2 ∈ W ∨ e3 ∈ W := by
      by_cases h0 : v 0 ≠ 0
      · left
        have hm : (2 * v 0) • e1 ∈ W := add_k1 v ▸ W.add_mem hvW (hW k1 v hvW)
        have hne : (2 * v 0 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h0
        have hsm := W.smul_mem (2 * v 0)⁻¹ hm
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
        exact hsm
      · by_cases h1 : v 1 ≠ 0
        · right; left
          have hm : (2 * v 1) • e2 ∈ W := add_k2 v ▸ W.add_mem hvW (hW k2 v hvW)
          have hne : (2 * v 1 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h1
          have hsm := W.smul_mem (2 * v 1)⁻¹ hm
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
          exact hsm
        · by_cases h2 : v 2 ≠ 0
          · right; right
            have hm : (2 * v 2) • e3 ∈ W := add_k3 v ▸ W.add_mem hvW (hW k3 v hvW)
            have hne : (2 * v 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h2
            have hsm := W.smul_mem (2 * v 2)⁻¹ hm
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
            exact hsm
          · exfalso
            push Not at h0 h1 h2
            apply hv0
            ext i
            fin_cases i
            · exact h0
            · exact h1
            · exact h2
    have step13 : e1 ∈ W → e3 ∈ W := fun h => by
      have := hW r3 e1 h
      rw [r3_e1] at this
      exact neg_neg e3 ▸ W.neg_mem this
    have step32 : e3 ∈ W → e2 ∈ W := fun h => by
      have := hW r3 e3 h
      rw [r3_e3] at this
      exact neg_neg e2 ▸ W.neg_mem this
    have step21 : e2 ∈ W → e1 ∈ W := fun h => by
      have := hW r3 e2 h
      rwa [r3_e2] at this
    have hall : e1 ∈ W ∧ e2 ∈ W ∧ e3 ∈ W := by
      rcases hmem_one with h1 | h2 | h3
      · exact ⟨h1, step32 (step13 h1), step13 h1⟩
      · exact ⟨step21 h2, h2, step13 (step21 h2)⟩
      · exact ⟨step21 (step32 h3), step32 h3, h3⟩
    rw [eq_top_iff]
    intro x _
    rw [decomp_H2 x]
    exact W.add_mem (W.add_mem (W.smul_mem _ hall.1) (W.smul_mem _ hall.2.1))
      (W.smul_mem _ hall.2.2)

private lemma not_unitarilyEquiv : ¬ UnitarilyEquiv pi1 pi2 := by
  rintro ⟨U, hU⟩
  have h := hU k1 (U.symm e2)
  rw [pi1_op, one_apply_eq_self, U.apply_symm_apply] at h
  have hsum := add_k1 e2
  rw [← h] at hsum
  have h1 : (e2 + e2) 1 = ((2 * e2 0) • e1) 1 := congrArg (fun x : H2 => x 1) hsum
  norm_num [e1, e2] at h1

private lemma one_mem_spectrum_of_fixed {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (v : H) (hv : v ≠ 0) (hfix : T v = v) :
    (1 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hker : (u : H →L[ℂ] H) v = 0 := by
    rw [hu]
    simp [hfix]
  have hv0 : v = 0 := by
    calc v = ((↑u⁻¹ * ↑u : H →L[ℂ] H)) v := by simp
      _ = (↑u⁻¹ : H →L[ℂ] H) ((u : H →L[ℂ] H) v) := rfl
      _ = (↑u⁻¹ : H →L[ℂ] H) 0 := by rw [hker]
      _ = 0 := map_zero _
  exact hv hv0

private lemma one_mem_spectrum_pi1 (g : G) : (1 : ℂ) ∈ spectrum ℂ (pi1.op g) :=
  one_mem_spectrum_of_fixed (pi1.op g) 1 one_ne_zero rfl

private lemma even_perm_fin4_dichotomy (σ : Equiv.Perm (Fin 4))
    (hsign : Equiv.Perm.sign σ = 1) :
    (∃ d : Fin 4, σ d = d) ∨ (σ 0 ≠ 0 ∧ σ (σ 0) = 0) := by
  by_cases hfix : ∃ d : Fin 4, σ d = d
  · exact Or.inl hfix
  · right
    push Not at hfix
    refine ⟨hfix 0, ?_⟩
    by_contra h2
    have h0a : σ 0 ≠ 0 := hfix 0
    have ha0 : σ (σ 0) ≠ 0 := h2
    have hab : σ (σ 0) ≠ σ 0 := hfix (σ 0)
    set a := σ 0
    set b := σ a
    set c := σ b
    have hcb : c ≠ b := hfix b
    have hca : c ≠ a := fun h => h2 (σ.injective (by simpa [a, b, c] using h))
    have hc0 : c ≠ 0 := by
      intro hc0
      have hcard : ({0, a, b} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab.symm]
        · simp [h0a.symm, ha0.symm]
      have hne_univ : ({0, a, b} : Finset (Fin 4)) ≠ Finset.univ := by
        intro hu
        have := congrArg Finset.card hu
        rw [hcard, Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨d, -, hd⟩ : ∃ d ∈ (Finset.univ : Finset (Fin 4)), d ∉ ({0, a, b} : Finset (Fin 4)) := by
        by_contra hall
        push Not at hall
        apply hne_univ
        ext x
        exact ⟨fun _ => Finset.mem_univ x, fun hx => hall x hx⟩
      have hd0 : d ≠ 0 := fun h => hd (by simp [h])
      have hda : d ≠ a := fun h => hd (by simp [h])
      have hdb : d ≠ b := fun h => hd (by simp [h])
      have hsd0 : σ d ≠ 0 := fun h => hdb (σ.injective (h.trans hc0.symm))
      have hsda : σ d ≠ a := fun h => hd0 (σ.injective h)
      have hsdb : σ d ≠ b := fun h => hda (σ.injective h)
      have hmem4 : ∀ x : Fin 4, x = 0 ∨ x = a ∨ x = b ∨ x = d := by
        have h4 : ({0, a, b, d} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hdb.symm]
          · simp [hab.symm, hda.symm]
          · simp [h0a.symm, ha0.symm, hd0.symm]
        have huniv : ({0, a, b, d} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using h4)
        intro x
        have hx : x ∈ ({0, a, b, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx
      rcases hmem4 (σ d) with h | h | h | h
      · exact hsd0 h
      · exact hsda h
      · exact hsdb h
      · exact hfix d h
    have h4 : ({0, a, b, c} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcb.symm]
      · simp [hab.symm, hca.symm]
      · simp [h0a.symm, ha0.symm, hc0.symm]
    have huniv : ({0, a, b, c} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h4)
    have hsc0 : σ c = 0 := by
      have hmem : σ c ∈ ({0, a, b, c} : Finset (Fin 4)) := by
        rw [huniv]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact h
      · exact absurd (σ.injective h) hc0
      · exact absurd (σ.injective h) hca
      · exact absurd h (hfix c)
    have hσ_eq : σ = Equiv.swap 0 a * (Equiv.swap a b * Equiv.swap b c) := by
      ext x
      have hx : x ∈ ({0, a, b, c} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha0.symm hc0.symm,
          Equiv.swap_apply_of_ne_of_ne h0a.symm ha0.symm, a]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hca.symm,
          Equiv.swap_apply_of_ne_of_ne ha0 hab, b]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca hcb,
          Equiv.swap_apply_of_ne_of_ne hc0 hca, c]
      · simp [Equiv.Perm.mul_apply, hsc0]
    rw [hσ_eq, map_mul, map_mul,
      Equiv.Perm.sign_swap h0a.symm, Equiv.Perm.sign_swap hab.symm,
      Equiv.Perm.sign_swap hcb.symm] at hsign
    exact absurd hsign (by decide)

private lemma one_mem_spectrum_pi2_of_fixed_E4 (g : G) (y : E4)
    (hy_sum : ∑ i : Fin 4, y i = 0) (hy_ne : y ≠ 0) (hy_fix : perm4 g y = y) :
    (1 : ℂ) ∈ spectrum ℂ (pi2.op g) := by
  refine one_mem_spectrum_of_fixed (pi2.op g) (psi y) ?_ ?_
  · intro h
    apply hy_ne
    rw [← phi_psi_of_sum_zero y hy_sum, h, map_zero]
  · change psi (perm4 g (phi (psi y))) = psi y
    rw [phi_psi_of_sum_zero y hy_sum, hy_fix]

private lemma one_mem_spectrum_pi2 (g : G) : (1 : ℂ) ∈ spectrum ℂ (pi2.op g) := by
  have hsign : Equiv.Perm.sign g.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.2
  rcases even_perm_fin4_dichotomy g.1 hsign with ⟨d, hd⟩ | ⟨h0, h00⟩
  · let y : E4 := WithLp.toLp 2 (fun i : Fin 4 => if i = d then (-3 : ℂ) else 1)
    refine one_mem_spectrum_pi2_of_fixed_E4 g y ?_ ?_ ?_
    · change ∑ i : Fin 4, (if i = d then (-3 : ℂ) else 1) = 0
      fin_cases d <;> simp [Fin.sum_univ_four] <;> norm_num
    · intro hy
      have hyd : y d = (0 : E4) d := congrArg (fun z : E4 => z d) hy
      norm_num [y] at hyd
    · ext i
      change (if g.1.symm i = d then (-3 : ℂ) else 1) = if i = d then (-3 : ℂ) else 1
      have hiff : g.1.symm i = d ↔ i = d := by rw [Equiv.symm_apply_eq, hd]
      simp [hiff]
  · let y : E4 := WithLp.toLp 2 (fun i : Fin 4 => if i = 0 ∨ i = g.1 0 then (1 : ℂ) else -1)
    refine one_mem_spectrum_pi2_of_fixed_E4 g y ?_ ?_ ?_
    · change ∑ i : Fin 4, (if i = 0 ∨ i = g.1 0 then (1 : ℂ) else -1) = 0
      have ha : g.1 0 = 1 ∨ g.1 0 = 2 ∨ g.1 0 = 3 := by
        match h : g.1 0 with
        | 0 => exact absurd h h0
        | 1 => exact Or.inl rfl
        | 2 => exact Or.inr (Or.inl rfl)
        | 3 => exact Or.inr (Or.inr rfl)
      rcases ha with ha | ha | ha <;> simp [ha, Fin.sum_univ_four]
    · intro hy
      have hy0 : y 0 = (0 : E4) 0 := congrArg (fun z : E4 => z 0) hy
      norm_num [y] at hy0
    · ext i
      change (if g.1.symm i = 0 ∨ g.1.symm i = g.1 0 then (1 : ℂ) else -1) =
        if i = 0 ∨ i = g.1 0 then (1 : ℂ) else -1
      have hiff : (g.1.symm i = 0 ∨ g.1.symm i = g.1 0) ↔ (i = 0 ∨ i = g.1 0) := by
        constructor
        · rintro (h | h)
          · right; exact (g.1.symm_apply_eq.mp h)
          · left; exact (g.1.symm_apply_eq.mp h).trans h00
        · rintro (rfl | rfl)
          · right; exact g.1.symm_apply_eq.mpr h00.symm
          · left; exact g.1.symm_apply_eq.mpr rfl
      simp [hiff]

end MO485612

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485612.main) := by
  intro hmain
  let _ : TopologicalSpace MO485612.G := ⊥
  have _ : DiscreteTopology MO485612.G := ⟨rfl⟩
  obtain ⟨g, hdisj⟩ :=
    hmain MO485612.G ℂ MO485612.H2 MO485612.pi1 MO485612.pi2
      MO485612.pi1_irred MO485612.pi2_irred MO485612.not_unitarilyEquiv
  exact Set.disjoint_left.mp hdisj
    (MO485612.one_mem_spectrum_pi1 g)
    (MO485612.one_mem_spectrum_pi2 g)
