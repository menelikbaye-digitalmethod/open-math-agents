import OMAStatements.S_mo_243023
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_243023
open Preadditive
theorem OMA.solution : type_of% @OMA.S_mo_243023.main := by
  intro C _ _ _ S h D t ht p hp hc E _ _ F _ _ n T z hz
  let q (i : ℕ) := D.b i - (-1 : ℤ)^(i+1) • p i
  have anti (i : ℕ) : D.e i ≫ q (i+1) = -(q i ≫ D.d (i+1)) := by
    have hh := D.square i
    have hb := eq_neg_of_add_eq_zero_left hh
    simp only [q, comp_add, comp_sub, sub_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← hc, comp_neg, neg_comp, sub_neg_eq_add, neg_sub, neg_neg, ← hc, pow_succ (-1 : ℤ) (i+1), mul_neg_one, neg_smul, hb]
    abel
  letI := h.epi_g
  letI := D.mc
  letI (i : ℕ) : Injective (D.I i) := D.injI i
  have hft : S.f ≫ (t - D.lift) = 0 := by simp [comp_sub, ht, D.fl]
  let k := h.exact.desc (t - D.lift) hft
  let l := Injective.factorThru k D.c
  have hl : S.g ≫ D.c ≫ l = t - D.lift := by simp [l,k]
  have base : D.c ≫ (q 0 - l ≫ D.d 0) = 0 := by
    apply (cancel_epi S.g).1
    have aux := D.aug
    have hh := congrArg (fun f => f ≫ D.d 0) hl
    simp only [sub_comp, Category.assoc] at hh
    simp [q, comp_sub, comp_add, hp, Category.assoc] at * <;> try abel_nf at *
    grind
  have step : ∀ i, ∃ (a : D.K i ⟶ D.I i) (b : D.K (i+1) ⟶ D.I (i+1)), D.e i ≫ b = q i - a ≫ D.d i := by
    intro i
    induction i with
    | zero =>
      refine ⟨l, D.exC.descToInjective _ base, D.exC.comp_descToInjective _ base⟩
    | succ i ih =>
      obtain ⟨a,b,hb⟩ := ih
      have hzero : D.e i ≫ (q (i+1) + b ≫ D.d (i+1)) = 0 := by
        rw [comp_add, anti, ← Category.assoc, hb, sub_comp (q i), Category.assoc, D.dd]
        simp
      exact ⟨-b, (D.exK i).descToInjective _ (by simpa using hzero), (D.exK i).comp_descToInjective _ (by simpa using hzero)⟩
  obtain ⟨a,b,hh⟩ := step n
  refine ⟨z ≫ F.map a, ?_⟩
  have hh' := congrArg (fun f => z ≫ F.map f) hh
  simp [q, F.map_comp, comp_sub, comp_zsmul, ← Category.assoc, hz] at hh'
  rw [Category.assoc]
  abel_nf at *
  grind
