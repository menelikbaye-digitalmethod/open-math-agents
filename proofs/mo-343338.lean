import OMAStatements.S_mo_343338
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Finset Nat Polynomial

open Polynomial OMA.S_mo_343338
open scoped Polynomial

private theorem coeff_mul_nonneg (f g : ℝ[X])
    (hf : ∀ j, 0 ≤ f.coeff j) (hg : ∀ j, 0 ≤ g.coeff j) (j : ℕ) :
    0 ≤ (f * g).coeff j := by
  rw [coeff_mul]
  exact sum_nonneg fun ij _ => mul_nonneg (hf ij.1) (hg ij.2)

private theorem bernoulli_prod_nonneg {n : ℕ} (ps : Fin n → ℝ) (s : Finset (Fin n))
    (hps : ∀ i, 0 ≤ ps i ∧ ps i ≤ 1) :
    ∀ j, 0 ≤ (∏ i ∈ s, bernoulliFactor (ps i)).coeff j := by
  induction s using Finset.induction_on with
  | empty =>
      intro j
      simp [coeff_one]
      split <;> norm_num
  | @insert i s hi ih =>
      rw [prod_insert hi]
      apply coeff_mul_nonneg _ _ _ ih
      intro j
      rw [bernoulliFactor, coeff_add, coeff_C, coeff_C_mul_X]
      split_ifs <;> linarith [(hps i).1, (hps i).2]

/- Differentiate the generating polynomial. Each term omits one factor,
   whose failure probability bounds that term by the full product. -/
theorem OMA.solution : type_of% @OMA.S_mo_343338.main := by
  intro n k ps p c hk hp hp1 hc hps hlevel
  obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero hk.ne'
  let f := distribution ps
  let g (i : Fin n) : ℝ[X] := ∏ a ∈ univ.erase i, bernoulliFactor (ps a)
  let odds := p / (1 - p)
  let lower := ∑ a ∈ range (j + 1), f.coeff a
  have one_p : 0 < 1 - p := sub_pos.mpr hp1
  have odds_nonneg : 0 ≤ odds := div_nonneg hp.le one_p.le
  have hps' (i : Fin n) : 0 ≤ ps i ∧ ps i ≤ 1 := ⟨(hps i).1, ((hps i).2.trans hp1).le⟩
  have hf : ∀ a, 0 ≤ f.coeff a := bernoulli_prod_nonneg ps univ hps'
  have hg (i : Fin n) : ∀ a, 0 ≤ (g i).coeff a :=
    bernoulli_prod_nonneg ps (univ.erase i) hps'
  have hder : f.derivative = ∑ i, g i * C (ps i) := by
    dsimp [f, distribution, g]
    rw [derivative_prod_finset]
    simp [bernoulliFactor, derivative_mul]
  have hterm (i : Fin n) : (g i).coeff j * ps i ≤ odds * f.coeff j := by
    have hsplit : f = g i * bernoulliFactor (ps i) :=
      (prod_erase_mul _ _ (mem_univ i)).symm
    have hlower : (g i).coeff j * (1 - ps i) ≤ f.coeff j := by
      rw [hsplit, bernoulliFactor, mul_add, coeff_add, coeff_mul_C]
      have hx (a : ℕ) : 0 ≤ (C (ps i) * X).coeff a := by
        rw [coeff_C_mul_X]
        split <;> linarith [(hps i).1]
      exact le_add_of_nonneg_right (coeff_mul_nonneg _ _ (hg i) hx j)
    have hodds : ps i ≤ odds * (1 - ps i) := by
      dsimp [odds]
      rw [div_mul_eq_mul_div, le_div_iff₀ one_p]
      nlinarith [(hps i).2.le]
    calc
      (g i).coeff j * ps i ≤ (g i).coeff j * (odds * (1 - ps i)) :=
        mul_le_mul_of_nonneg_left hodds (hg i j)
      _ = odds * ((g i).coeff j * (1 - ps i)) := by ring
      _ ≤ odds * f.coeff j := mul_le_mul_of_nonneg_left hlower odds_nonneg
  have hbound : f.coeff (j + 1) * (j + 1 : ℝ) ≤ (n : ℝ) * (odds * f.coeff j) := by
    have hd := congrArg (fun P : ℝ[X] => P.coeff j) hder
    simp only [coeff_derivative, finsetSum_coeff,
      coeff_mul_C] at hd
    rw [hd]
    simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => hterm i)
  have zero_pos : 0 < f.coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [f, distribution, eval_prod, bernoulliFactor,
      eval_add, eval_C, eval_mul, eval_X,
      mul_zero, add_zero]
    exact prod_pos fun i _ => sub_pos.mpr ((hps i).2.trans hp1)
  have lower_pos : 0 < lower := zero_pos.trans_le
    (single_le_sum (fun a _ => hf a) (mem_range.mpr (succ_pos j)))
  have prev_le : f.coeff j ≤ lower :=
    single_le_sum (fun a _ => hf a) (mem_range.mpr (lt_succ_self j))
  have level : (j + 1 : ℝ) = c * ((n : ℝ) * odds) := by
    rw [cast_succ] at hlevel
    rw [hlevel]
    dsimp [odds]
    ring
  have k_pos : (0 : ℝ) < j + 1 := by positivity
  have c_ne : c ≠ 0 := (zero_lt_one.trans hc).ne'
  change f.coeff (j + 1) / lower ≤ 1 / c
  apply (div_le_iff₀ lower_pos).2
  apply le_of_mul_le_mul_right _ k_pos
  calc
    f.coeff (j + 1) * (j + 1 : ℝ) ≤ (n : ℝ) * (odds * f.coeff j) := hbound
    _ ≤ (n : ℝ) * (odds * lower) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prev_le odds_nonneg) (cast_nonneg n)
    _ = 1 / c * lower * (j + 1 : ℝ) := by
      rw [level]
      field_simp
