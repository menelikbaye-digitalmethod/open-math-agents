import OMAStatements.S_mo_299077
import Mathlib

namespace OMAX299077
open OMA.S_mo_299077 MeasureTheory CliffordAlgebra Real

noncomputable def L : Cl 2 →ₗ[ℝ] ℝ :=
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
    (CliffordAlgebra.equivExterior (Q 2)).toLinearMap

lemma sp_eq (a : Cl 2) : scalarPart a = L a := rfl

lemma Qsingle (i : Fin 2) : Q 2 (Pi.single i 1) = -1 := by
  simp [Q, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

lemma e_sq (i : Fin 2) : e i * e i = -1 := by
  rw [e, ι_sq_scalar, Qsingle]; simp

lemma L_one : L 1 = 1 := by
  simp [L]

lemma L_e (i : Fin 2) : L (e i) = 0 := by
  simp [L, e, equivExterior, changeFormEquiv, changeForm_ι, ExteriorAlgebra.algebraMapInv]

lemma L_ee : L (e 0 * e 1) = 0 := by
  simp only [L, e, equivExterior, changeFormEquiv, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_mk]
  rw [changeForm_ι_mul, changeForm_ι, contractLeft_ι]
  simp [ e, equivExterior, changeFormEquiv, changeForm_ι_mul, changeForm_ι, contractLeft_ι,
    ExteriorAlgebra.algebraMapInv, QuadraticMap.associated_apply, Q,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Pi.single_apply]
  all_goals (try norm_num)

lemma conj_z (i : Fin 2) (x : Fin 3 → ℝ) :
    conj (z i x) = x i.succ • (1 : Cl 2) + x 0 • e i := by
  simp only [conj, z, map_sub, map_smul, AlgHom.commutes, involute_ι, reverse.commutes, map_neg,
    e, reverse_ι, smul_neg, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one]
  all_goals simp [map_add, reverse.map_one, reverse_ι]

lemma sqA (u : Cl 2) (hu : u * u = -1) (a c : ℝ) :
    (a • (1 : Cl 2) + c • u) * (a • 1 + c • u) = (a ^ 2 - c ^ 2) • (1 : Cl 2) + (2 * a * c) • u := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hu]
  rw [sub_smul, show 2 * a * c = a * c + c * a by ring, add_smul, sq, sq, smul_neg]; abel

lemma sqB (u : Cl 2) (hu : u * u = -1) (a c : ℝ) :
    (a • (1 : Cl 2) - c • u) * (a • 1 - c • u) = (a ^ 2 - c ^ 2) • (1 : Cl 2) - (2 * a * c) • u := by
  simp only [sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hu]
  rw [sub_smul, show 2 * a * c = a * c + c * a by ring, add_smul, sq, sq, smul_neg]; abel

lemma dd (l : List (List (Fin 2))) (c : List (Fin 2)) (h : ∀ p ∈ l, p = c) (hc : c ∈ l) :
    l.dedup = [c] := by
  have nd := List.nodup_dedup l
  have hall : ∀ p ∈ l.dedup, p = c := fun p hp => h p (List.mem_dedup.1 hp)
  have e := List.eq_replicate_iff.2 ⟨rfl, hall⟩
  have h1 : l.dedup.length ≤ 1 := by
    have := nd; rw [e] at this; exact List.nodup_replicate.1 this
  have h2 : 0 < l.dedup.length := List.length_pos_of_mem (List.mem_dedup.2 hc)
  have h3 : l.dedup.length = 1 := by omega
  rw [e, h3]; rfl

lemma permdd (a : Fin 2) : ([a, a] : List (Fin 2)).permutations.dedup = [[a, a]] := by
  apply dd
  · intro p hp
    exact (List.perm_replicate (n := 2) (a := a)).1 (List.mem_permutations.1 hp)
  · exact List.mem_permutations.2 (List.Perm.refl _)

lemma Vα (x : Fin 3 → ℝ) : V (n := 2) ![2, 0] x = (1 / 2 : ℝ) • (z 0 x * z 0 x) := by
  have h1 : letters (n := 2) ![2, 0] = [0, 0] := by decide
  have h2 := permdd 0
  rw [V, h1, h2]; simp

lemma Vβ (x : Fin 3 → ℝ) : V (n := 2) ![0, 2] x = (1 / 2 : ℝ) • (z 1 x * z 1 x) := by
  have h1 : letters (n := 2) ![0, 2] = [1, 1] := by decide
  have h2 := permdd 1
  rw [V, h1, h2]; simp

lemma pointwise (x : Fin 3 → ℝ) :
    scalarPart (conj (V (n := 2) ![2, 0] x) * V (n := 2) ![0, 2] x)
      = (1 / 4) * ((x 1 ^ 2 - x 0 ^ 2) * (x 2 ^ 2 - x 0 ^ 2)) := by
  have hz : ∀ i : Fin 2, z i x = x i.succ • (1 : Cl 2) - x 0 • e i := by
    intro i; simp [z, Algebra.algebraMap_eq_smul_one]
  have hc : conj (z 0 x * z 0 x) = (x 1 • (1 : Cl 2) + x 0 • e 0) * (x 1 • 1 + x 0 • e 0) := by
    rw [conj, map_mul, reverse.map_mul, ← conj, conj_z]; rfl
  rw [Vα, Vβ, sp_eq, conj, map_smul, map_smul, ← conj, hc, hz 1, sqA _ (e_sq 0), sqB _ (e_sq 1)]
  simp only [smul_mul_smul_comm, add_mul, sub_mul, mul_sub, mul_add, one_mul, mul_one,
    map_smul, map_add, map_sub, L_one, L_e, L_ee, smul_eq_mul]
  simp
  ring

noncomputable def P (p : Fin 3 → ℕ) (x : Fin 3 → ℝ) : ℝ := ∏ i, (x i) ^ (p i) * exp (-2 * (x i) ^ 2)

lemma int1 (p : ℕ) : Integrable (fun t : ℝ => t ^ p * exp (-2 * t ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := (p : ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) p; linarith)
  simpa [Real.rpow_natCast] using this

lemma intP (p : Fin 3 → ℕ) : Integrable (P p) := by
  unfold P
  exact Integrable.fintype_prod (f := fun i t => t ^ (p i) * exp (-2 * t ^ 2)) (fun i => int1 (p i))

lemma integral_P (p : Fin 3 → ℕ) : ∫ x, P p x = ∏ i, ∫ t : ℝ, t ^ (p i) * exp (-2 * t ^ 2) := by
  unfold P
  exact integral_fintype_prod_eq_prod (f := fun i t => t ^ (p i) * exp (-2 * t ^ 2))

lemma M_eq (p : ℕ) (hp : Even p) : ∫ t : ℝ, t ^ p * exp (-2 * t ^ 2)
    = Real.Gamma (((p:ℝ) + 1) / 2) / (2:ℝ) ^ (((p:ℝ) + 1) / 2) := by
  have hab := integral_comp_abs (f := fun s : ℝ => s ^ p * exp (-2 * s ^ 2))
  simp only [hp.pow_abs, sq_abs] at hab
  rw [hab]
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (p : ℝ)) (b := 2) (by norm_num)
    (by have := Nat.cast_nonneg (α := ℝ) p; linarith) (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_two] at this
  rw [this, neg_div, Real.rpow_neg (by norm_num)]
  have hr : (0:ℝ) < 2 ^ (((p:ℝ) + 1) / 2) := by positivity
  field_simp

lemma P3eq (a b c : ℕ) (x : Fin 3 → ℝ) : P ![a, b, c] x =
    x 0 ^ a * exp (-2 * x 0 ^ 2) * (x 1 ^ b * exp (-2 * x 1 ^ 2)) * (x 2 ^ c * exp (-2 * x 2 ^ 2)) := by
  rw [P, Fin.prod_univ_three]; rfl

lemma integral_P3 (a b c : ℕ) : ∫ x, P ![a, b, c] x =
    (∫ t : ℝ, t ^ a * exp (-2 * t ^ 2)) * (∫ t : ℝ, t ^ b * exp (-2 * t ^ 2)) *
      (∫ t : ℝ, t ^ c * exp (-2 * t ^ 2)) := by
  rw [integral_P, Fin.prod_univ_three]; rfl

lemma m0 : ∫ t : ℝ, t ^ 0 * exp (-2 * t ^ 2) = Gamma (1/2) / (2:ℝ) ^ ((1:ℝ)/2) := by
  rw [M_eq 0 (by decide)]
  rw [show (((0:ℕ):ℝ) + 1) / 2 = 1 / 2 by norm_num]

lemma m2 : ∫ t : ℝ, t ^ 2 * exp (-2 * t ^ 2) = Gamma (1/2) / (2:ℝ) ^ ((1:ℝ)/2) / 4 := by
  rw [M_eq 2 (by decide)]
  rw [show (((2:ℕ):ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one]
  have hr : (0:ℝ) < 2 ^ ((1:ℝ)/2) := by positivity
  field_simp
  ring

lemma m4 : ∫ t : ℝ, t ^ 4 * exp (-2 * t ^ 2) = 3 * (Gamma (1/2) / (2:ℝ) ^ ((1:ℝ)/2)) / 16 := by
  rw [M_eq 4 (by decide)]
  rw [show (((4:ℕ):ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_one]
  have hr : (0:ℝ) < 2 ^ ((1:ℝ)/2) := by positivity
  field_simp
  ring

end OMAX299077

open OMAX299077 OMA.S_mo_299077 MeasureTheory Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299077.main) := by
  intro h
  have H := h 2 ![2, 0] ![0, 2] (by decide)
  have hf : (fun x : Fin (2 + 1) → ℝ => scalarPart (conj (V (n := 2) ![2, 0] x) * V (n := 2) ![0, 2] x) *
      Real.exp (-((2:ℕ):ℝ) * ∑ i, x i ^ 2)) = fun x => (1 / 4 : ℝ) *
        (P ![0, 2, 2] x - P ![2, 2, 0] x - P ![2, 0, 2] x + P ![4, 0, 0] x) := by
    funext x
    have he : Real.exp (-((2:ℕ):ℝ) * ∑ i, x i ^ 2)
        = Real.exp (-2 * x 0 ^ 2) * Real.exp (-2 * x 1 ^ 2) * Real.exp (-2 * x 2 ^ 2) := by
      rw [Fin.sum_univ_three, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [pointwise, he]
    rw [P3eq, P3eq, P3eq, P3eq]
    ring
  have i1 : Integrable (fun x : Fin (2 + 1) → ℝ => P ![0, 2, 2] x - P ![2, 2, 0] x - P ![2, 0, 2] x) :=
    ((intP _).sub (intP _)).sub (intP _)
  have i2 : Integrable (fun x : Fin (2 + 1) → ℝ => P ![0, 2, 2] x - P ![2, 2, 0] x) :=
    (intP _).sub (intP _)
  rw [hf, integral_const_mul, integral_add i1 (intP _),
    integral_sub i2 (intP _), integral_sub (intP _) (intP _),
    integral_P3, integral_P3, integral_P3, integral_P3, m0, m2, m4] at H
  have hg : 0 < Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
  have hr : (0:ℝ) < 2 ^ ((1:ℝ)/2) := by positivity
  have h3 : (Gamma (1/2) / (2:ℝ) ^ ((1:ℝ)/2)) ^ 3 / 32 = 0 := by rw [← H]; ring
  exact absurd h3 (by positivity)
