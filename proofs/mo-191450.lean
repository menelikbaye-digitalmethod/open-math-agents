import OMAStatements.S_mo_191450
import Mathlib

open OMA.S_mo_191450

namespace OMA.P_mo_191450

open Polynomial

variable {n : ℕ}

/-- `∏_{j ≠ i} (X - ω j)^2`. -/
noncomputable def R (ω : Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (ω j)) ^ 2

/-- The Hermite basis polynomial: vanishes at every node, derivative `1` at node `i` and `0`
at the other nodes. -/
noncomputable def q (ω : Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  C ((R ω i).eval (ω i))⁻¹ * ((X - C (ω i)) * R ω i)

theorem R_eval_self (ω : Fin n → ℂ) (hω : Function.Injective ω) (i : Fin n) :
    (R ω i).eval (ω i) ≠ 0 := by
  unfold R
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  have : ω i ≠ ω j := fun h => (Finset.mem_erase.mp hj).1 (hω h).symm
  exact pow_ne_zero 2 (sub_ne_zero.mpr this)

theorem R_split (ω : Fin n → ℂ) (i k : Fin n) (hki : k ≠ i) :
    R ω i = (X - C (ω k)) ^ 2 * ∏ j ∈ (Finset.univ.erase i).erase k, (X - C (ω j)) ^ 2 := by
  unfold R
  rw [Finset.mul_prod_erase (Finset.univ.erase i) (fun j => (X - C (ω j)) ^ 2)
    (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)]

theorem R_eval_other (ω : Fin n → ℂ) (i k : Fin n) (hki : k ≠ i) : (R ω i).eval (ω k) = 0 := by
  rw [R_split ω i k hki]; simp

theorem R_deriv_other (ω : Fin n → ℂ) (i k : Fin n) (hki : k ≠ i) :
    (derivative (R ω i)).eval (ω k) = 0 := by
  rw [R_split ω i k hki, derivative_mul]
  simp [derivative_pow]

theorem q_eval (ω : Fin n → ℂ) (i k : Fin n) : (q ω i).eval (ω k) = 0 := by
  unfold q
  by_cases h : k = i
  · subst h; simp
  · simp [R_eval_other ω i k h]

theorem q_deriv (ω : Fin n → ℂ) (hω : Function.Injective ω) (i k : Fin n) :
    (derivative (q ω i)).eval (ω k) = if k = i then 1 else 0 := by
  unfold q
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_mul, eval_C,
    eval_add, eval_sub, eval_X]
  split_ifs with h
  · subst h
    rw [sub_self, zero_mul, add_zero]
    exact inv_mul_cancel₀ (R_eval_self ω hω k)
  · rw [R_eval_other ω i k h, R_deriv_other ω i k h]; simp

theorem natDegree_R (ω : Fin n → ℂ) (i : Fin n) : (R ω i).natDegree ≤ 2 * (n - 1) := by
  unfold R
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ j ∈ Finset.univ.erase i, ((X - C (ω j)) ^ 2 : ℂ[X]).natDegree ≤ 2 := fun j _ => by
    rw [natDegree_pow, natDegree_X_sub_C]
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem natDegree_q (ω : Fin n → ℂ) (i : Fin n) : (q ω i).natDegree ≤ 2 * n - 1 := by
  unfold q
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X_sub_C]
  have := natDegree_R ω i
  have : 1 ≤ n := Fin.pos_iff_nonempty.mpr ⟨i⟩
  omega

/-- The linear conditions. -/
noncomputable def L (ω η : Fin n → ℂ) : ℂ[X] →ₗ[ℂ] (Fin n → ℂ) where
  toFun p i := (derivative p).eval (ω i) - η i * p.eval (ω i)
  map_add' p r := by funext i; simp; ring
  map_smul' c p := by funext i; simp; ring

theorem key_deg (d : ℕ) (p : ℂ[X]) : p.natDegree ≤ d ↔ p ∈ degreeLT ℂ (d + 1) := by
  rw [mem_degreeLT]
  by_cases hp : p = 0
  · subst hp; simp
  · rw [degree_eq_natDegree hp]
    norm_cast
    omega

end OMA.P_mo_191450

open OMA.P_mo_191450 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_191450.main := by
  intro n d ω η hω hd
  set S := degreeLT ℂ (d + 1)
  have hZ : Z n d ω η = S ⊓ LinearMap.ker (L ω η) := by
    ext p
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(key_deg d p).mp h1, ?_⟩
      funext i
      simp [L, h2 i]
    · rintro ⟨h1, h2⟩
      refine ⟨(key_deg d p).mpr h1, fun i => ?_⟩
      have := congrFun h2 i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      linear_combination this
  let L2 := (L ω η).domRestrict S
  have hsurj : Function.Surjective L2 := by
    intro c
    refine ⟨⟨∑ i, c i • q ω i, ?_⟩, ?_⟩
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [← key_deg]
      have := natDegree_q ω i
      omega
    · funext k
      simp only [L2, LinearMap.domRestrict_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
        derivative_sum, derivative_smul, eval_finsetSum, eval_smul, smul_eq_mul, q_eval,
        q_deriv ω hω, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite, mul_one]
      simp
  have hrank := LinearMap.finrank_range_add_finrank_ker L2
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrank
  have hS : Module.finrank ℂ S = d + 1 := by
    rw [(degreeLTEquiv ℂ (d + 1)).finrank_eq, Module.finrank_fin_fun]
  rw [hS] at hrank
  have hle : Z n d ω η ≤ S := by rw [hZ]; exact inf_le_left
  have hcomap : Submodule.comap S.subtype (Z n d ω η) = LinearMap.ker L2 := by
    ext p
    simp only [Submodule.mem_comap, Submodule.subtype_apply, hZ, Submodule.mem_inf,
      LinearMap.mem_ker, L2, LinearMap.domRestrict_apply]
    exact ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩
  have := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [hcomap] at this
  omega
