import OMAStatements.S_mo_397906
import Mathlib

namespace MO397906

open BoundedContinuousFunction

abbrev X := ℕ × ℕ →ᵇ ℝ

noncomputable def c (p : ℕ × ℕ) : ℝ := if p.1 = 0 then 1 / ((p.2 : ℝ) + 1) ^ 2 else 1

lemma c_nonneg (p : ℕ × ℕ) : 0 ≤ c p := by unfold c; split_ifs <;> positivity

lemma c_le_one (p : ℕ × ℕ) : c p ≤ 1 := by
  unfold c; split_ifs
  · rw [div_le_one (by positivity)]; nlinarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
  · exact le_rfl

noncomputable def mk (f : ℕ × ℕ → ℝ) (C : ℝ) (h : ∀ p, ‖f p‖ ≤ C) : X :=
  ofNormedAddCommGroupDiscrete f C h

@[simp] lemma mk_apply (f : ℕ × ℕ → ℝ) (C : ℝ) (h : ∀ p, ‖f p‖ ≤ C) (p : ℕ × ℕ) :
    mk f C h p = f p := rfl

lemma bnd (x : X) (p : ℕ × ℕ) : ‖c p * x (p.1 + 1, p.2)‖ ≤ ‖x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (c_nonneg p)]
  calc c p * ‖x (p.1 + 1, p.2)‖ ≤ 1 * ‖x‖ :=
        mul_le_mul (c_le_one p) (norm_coe_le_norm x _) (norm_nonneg _) zero_le_one
    _ = ‖x‖ := one_mul _

noncomputable def Tl : X →ₗ[ℝ] X where
  toFun x := mk (fun p => c p * x (p.1 + 1, p.2)) ‖x‖ (bnd x)
  map_add' x y := by ext p; simp [mul_add]
  map_smul' a x := by ext p; simp; ring

noncomputable def T : X →L[ℝ] X :=
  Tl.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (norm_le (norm_nonneg _)).2 (fun p => bnd x p))

@[simp] lemma T_apply (x : X) (p : ℕ × ℕ) : T x p = c p * x (p.1 + 1, p.2) := rfl

lemma c_succ (i j : ℕ) : c (i + 1, j) = 1 := by simp [c]

lemma c_zero (j : ℕ) : c (0, j) = 1 / ((j : ℝ) + 1) ^ 2 := by simp [c]

lemma range_eq : Set.range ⇑(T ^ 1) = Set.range ⇑(T ^ (1 + 1)) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    let x' : X := mk (fun p => if 2 ≤ p.1 then x (p.1 - 1, p.2) else 0) ‖x‖ (fun p => by
      split_ifs
      · exact norm_coe_le_norm x _
      · simp)
    refine ⟨x', ?_⟩
    ext ⟨i, j⟩
    simp only [pow_one, show (1 + 1 : ℕ) = 2 from rfl, pow_two, ContinuousLinearMap.mul_apply,
      T_apply, x', mk_apply, c_succ, one_mul]
    simp
  · rintro y ⟨x, rfl⟩
    exact ⟨T x, by simp [pow_two]⟩

lemma not_closed : ¬ IsClosed (Set.range ⇑(T ^ 1)) := by
  intro hc
  rw [pow_one] at hc
  let z : X := mk (fun p => if p.1 = 0 then 1 / ((p.2 : ℝ) + 1) else 0) 1 (fun p => by
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
    · simp)
  have hz : z ∈ closure (Set.range ⇑T) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let xN : X := mk (fun p => if p.1 = 1 ∧ p.2 < N then ((p.2 : ℝ) + 1) else 0) (N + 1)
      (fun p => by
        split_ifs with h
        · rw [Real.norm_of_nonneg (by positivity)]
          have : (p.2 : ℝ) < N := by exact_mod_cast h.2
          linarith
        · simp; positivity)
    refine ⟨T xN, ⟨xN, rfl⟩, lt_of_le_of_lt ?_ hN⟩
    refine (dist_le (by positivity)).2 (fun p => ?_)
    rcases p with ⟨i, j⟩
    rcases i with _ | i
    · simp only [T_apply, c_zero, z, xN, mk_apply]
      by_cases hj : j < N
      · have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        simp [hj]
        rw [show (((j : ℝ) + 1) ^ 2)⁻¹ * ((j : ℝ) + 1) = ((j : ℝ) + 1)⁻¹ by field_simp]
        simp; positivity
      · simp [hj]
        rw [abs_of_nonneg (by positivity)]
        have : (N : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        simp; linarith
    · simp [z, xN, c_succ]
      positivity
  rw [hc.closure_eq] at hz
  obtain ⟨x, hx⟩ := hz
  obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
  have h1 := congrArg (fun f : X => f (0, j)) hx
  simp only [T_apply, c_zero, z, mk_apply, if_true] at h1
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hxj : x (1, j) = (j : ℝ) + 1 := by
    field_simp at h1
    nlinarith [h1]
  have := norm_coe_le_norm x (1, j)
  rw [hxj, Real.norm_of_nonneg (by positivity)] at this
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_397906.main) := by
  intro h
  exact not_closed (h X T 1 le_rfl range_eq)

end MO397906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397906.main) := MO397906.disproof
