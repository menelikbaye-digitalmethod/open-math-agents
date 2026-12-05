import OMAStatements.S_mo_308418

open Set
open scoped lp

namespace OMA.S_mo_308418.Proof

abbrev X := ℓ²(ℕ, ℝ)

def D : Submodule ℝ X where
  carrier := {x | ∃ y : X, ∀ n : ℕ, y n = (n+1:ℝ)*x n}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x z ⟨y,hy⟩ ⟨w,hw⟩
    exact ⟨y+w,fun n ↦ by simp [hy,hw,mul_add]⟩
  smul_mem' := by
    rintro a x ⟨y,hy⟩
    exact ⟨a • y,fun n ↦ by simp [hy,mul_left_comm]⟩

noncomputable def T : D →ₗ[ℝ] X where
  toFun := fun x ↦ x.2.choose
  map_add' x y := by
    apply lp.ext; funext n
    rw [(x+y).2.choose_spec]
    simp [x.2.choose_spec,y.2.choose_spec,mul_add]
  map_smul' a x := by
    apply lp.ext; funext n
    rw [(a • x).2.choose_spec]
    simp [x.2.choose_spec,mul_left_comm]

noncomputable def e (j : ℕ) : X := lp.single 2 j 1

theorem edom (j : ℕ) : e j ∈ D := by
  refine ⟨(j+1:ℝ) • e j,?_⟩
  intro n
  by_cases eq : n=j
  · subst n; simp [e]
  · simp [e,Pi.single_eq_of_ne eq]

theorem Tdiag (j : ℕ) : T ⟨e j,edom j⟩ = (j+1:ℝ) • e j := by
  apply lp.ext; funext n
  change (edom j).choose n = _
  rw [(edom j).choose_spec]
  by_cases eq : n=j
  · subst n; simp
  · simp [e,Pi.single_eq_of_ne eq]

end OMA.S_mo_308418.Proof

open OMA.S_mo_308418.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308418.main) := by
  intro universal
  let A (s : ℝ) := (1+s^2) • T
  have unbounded (s : ℝ) : ¬ ∃ C : ℝ, ∀ v : D, ‖A s v‖ ≤ C * ‖(v:X)‖ := by
    rintro ⟨C,h⟩
    obtain ⟨j,hj⟩ := exists_nat_gt C
    have g := h ⟨e j,edom j⟩
    have h0 : 0 ≤ 1+s^2 := by positivity
    have hj' : 0 ≤ (j+1:ℝ) := by positivity
    simp only [A,LinearMap.smul_apply] at g
    rw [Tdiag j] at g
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,
      abs_of_nonneg hj',e,lp.norm_single (by norm_num : (0:ENNReal)<2),norm_one,mul_one] at g
    nlinarith [mul_nonneg (sq_nonneg s) hj']
  obtain ⟨h,eh⟩ := universal ℝ X (fun _ ↦ D) A unbounded 1 (fun _ ↦ e 0) (fun _ ↦ Set.univ)
    (fun _ _ ↦ edom 0) (fun _ ↦ MeasurableSet.univ)
  have val (s : ℝ) : h s 0 = 1+s^2 := by
    have he : h s = (1+s^2) • e 0 := by simpa [A,Tdiag] using eh s
    simp [he,e]
  let : Finite (Set.range h) := h.finite_range.to_subtype
  let seq (n : ℕ) : Set.range h := ⟨h (n:ℝ),(n:ℝ),rfl⟩
  apply not_injective_infinite_finite seq
  intro n m eq
  have ee := congrArg (fun z : Set.range h ↦ (z.1 : X) 0) eq
  change h (n:ℝ) 0 = h (m:ℝ) 0 at ee
  simp only [val,add_right_inj] at ee
  exact_mod_cast (pow_left_inj₀ (by positivity : (0:ℝ) ≤ n) (by positivity : (0:ℝ) ≤ m) (by decide : 2 ≠ 0)).mp ee
