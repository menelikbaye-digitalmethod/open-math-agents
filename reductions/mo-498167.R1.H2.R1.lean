/-
Copyright (c) 2022 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the adapted Mathlib integral estimates: Bhavik Mehta
Residue-class formalization and scaled recurrence: KSchonberg with Codex
-/
import OMAReductions.R_mo_498167_R1
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

/-!
The repeated-root case asks whether a sum of inverse squares at a positive rational
shift can be rational. Clearing the shift denominator gives a series on a single
arithmetic progression. Splitting that progression into its residue classes modulo
a prime gives an induction on the modulus. Euler's Basel sum and Cartwright's
integral give the initial irrational value. In particular, at every prime modulus
at least one nonzero residue class has irrational sum.

The integral and its estimates are adapted from Bhavik Mehta's formalization in
Mathlib.Analysis.Real.Pi.Irrational (Apache 2.0). The scaled integer recurrence
uses the rationality of the square of the angle.
-/

namespace OMA.R_mo_498167_R1_H2_R1

/-- For a prime modulus, rationality propagates between its nonzero residues. -/
def H1 : Prop :=
  let R := fun a d : ℕ => ∃ q : ℚ,
    HasSum (fun n : ℕ => (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ)
  ∀ p : ℕ, p.Prime → 2 < p → ∀ a b : ℕ,
    0 < a → a < p → 0 < b → b < p → R a p → R b p

/-- At a composite modulus, rationality propagates among prime subdivisions
of the same progression with smaller common difference. -/
def H2 : Prop :=
  let R := fun a d : ℕ => ∃ q : ℚ,
    HasSum (fun n : ℕ => (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ)
  ∀ a d p : ℕ, 0 < a → a ≤ d → 1 < d → p.Prime →
    ∀ i j : Fin p, R (a + d * i.val) (d * p) → R (a + d * j.val) (d * p)

section Proof

open intervalIntegral MeasureTheory.MeasureSpace Set Real
open scoped Nat

/-- Cartwright's integral, specialized to a rational-square assumption. -/
theorem irrational_pi_squared : Irrational (Real.pi ^ 2) := by
  let I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

  have I_def (n : ℕ) (θ : ℝ) : I n θ = ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ) := rfl

  have I_zero {θ : ℝ} : I 0 θ * θ = 2 * sin θ := by
    rw [mul_comm, I_def]
    simp [mul_integral_comp_mul_right, two_mul]

  have recursion' {θ : ℝ} (n : ℕ) :
      I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
        2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
    rw [I_def]
    let f (x : ℝ) : ℝ := 1 - x ^ 2
    let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
    let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
    let v₁ (x : ℝ) : ℝ := sin (x * θ)
    let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
    let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
    let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
    let v₂ (x : ℝ) : ℝ := cos (x * θ)
    let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
    have hfd : Continuous f := by fun_prop
    have hu₁d : Continuous u₁' := by fun_prop
    have hv₁d : Continuous v₁' := by fun_prop
    have hu₂d : Continuous u₂' := by fun_prop
    have hv₂d : Continuous v₂' := by fun_prop
    have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
    have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
    have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
    have hf (x) : HasDerivAt f (- 2 * x) x := by
      convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
      simp
    have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
      convert! (hf x).pow _ using 1
      simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
      ring
    have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
    have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
      convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
      simp only [u₂']
      ring
    have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
    convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
    · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
    rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
      (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
      zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
    convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
    · rw [← integral_const_mul]
      congr 1 with x
      dsimp [u₁', v₁, u₂, v₂']
      ring
    rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
      (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
      mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
    have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
      cases n with
      | zero => simp [u₂']
      | succ n => ring!
    simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
    have : Continuous v₂ := by fun_prop
    rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
    · congr 1
      simp_rw [integral_const_mul]
      ring!
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

  have recursion {θ : ℝ} (n : ℕ) :
      I (n + 2) θ * θ ^ 2 =
        2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
    rw [recursion' (n + 1)]
    push_cast
    ring

  have I_one {θ : ℝ} : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
    rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
    ring

  have I_pos {n : ℕ} : 0 < I n (π / 2) := by
    refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
    refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
    · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨hx.1.le, hx.2⟩
    refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
    nlinarith [hx.1, hx.2, pi_pos]

  have I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
    rw [← norm_of_nonneg I_pos.le]
    refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
    intro x hx
    simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
    rw [norm_eq_abs, abs_mul, abs_pow]
    refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
    rw [abs_le]
    constructor <;> nlinarith

  have scaled_recurrence (θ : ℝ) (n : ℕ) :
      I (n + 2) θ * θ ^ (2 * (n + 2) + 1) / ((n + 2).factorial : ℝ) =
        2 * (2 * (n : ℝ) + 3) * (I (n + 1) θ * θ ^ (2 * (n + 1) + 1) / ((n + 1).factorial : ℝ)) -
        4 * θ ^ 2 * (I n θ * θ ^ (2 * n + 1) / (n.factorial : ℝ)) := by
    have h := recursion (θ := θ) n
    have he : 2 * (n + 2) + 1 = 2 * n + 1 + 2 + 2 := by omega
    have he' : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by omega
    rw [he, he', pow_add θ (2 * n + 1 + 2) 2, pow_add θ (2 * n + 1) 2]
    simp only [Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul]
    field_simp
    linear_combination (θ ^ (2 * n + 1) * θ ^ 2) * h

  rintro ⟨q, hq⟩
  let θ := Real.pi / 2
  have hθ : 0 < θ := Real.pi_div_two_pos
  let v : ℚ := q / 4
  have hv : (v : ℝ) = θ ^ 2 := by
    dsimp [v, θ]
    push_cast
    nlinarith [hq]
  let B : ℤ := (v.den : ℤ)
  let A : ℤ := v.num
  have hb : 0 < B := by dsimp [B]; exact_mod_cast v.den_pos
  have hB : (0 : ℝ) < B := by exact_mod_cast hb
  have hab : (B : ℝ) * θ ^ 2 = A := by
    have fr := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den v)
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at fr
    dsimp [B, A]
    rw [← hv, ← fr]
    push_cast
    field_simp
  let u := fun n : ℕ => I n θ * θ ^ (2 * n + 1) / (n.factorial : ℝ)
  have hu (n : ℕ) : u (n+2) = 2 * (2 * (n : ℝ) + 3) * u (n+1) - 4 * θ ^ 2 * u n :=
    scaled_recurrence θ n
  have hi : ∀ n : ℕ, ∃ z : ℤ, (B : ℝ) ^ n * u n = z := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      refine ⟨2, ?_⟩
      simp [u, θ, I_zero]
    | one =>
      refine ⟨4 * B, ?_⟩
      have h := I_one (θ := θ)
      simp [θ] at h
      dsimp [u, θ]
      norm_num [h]
      ring
    | more n ih0 ih1 =>
      obtain ⟨z, hz⟩ := ih0
      obtain ⟨w, hw⟩ := ih1
      refine ⟨2 * (2 * (n : ℤ) + 3) * B * w - 4 * A * B * z, ?_⟩
      push_cast
      rw [hu, ← hz, ← hw, ← hab, pow_succ, pow_succ]
      ring
  have hsmall : Filter.Tendsto (fun n : ℕ => (2 * θ) *
      (((B : ℝ) * θ ^ 2) ^ n / (n.factorial : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((B : ℝ) * θ ^ 2)).const_mul (2 * θ)
  obtain ⟨n, hn⟩ := (hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists
  obtain ⟨z, hz⟩ := hi n
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hpos : 0 < (z : ℝ) := by
    rw [← hz]
    exact mul_pos (pow_pos hB n) (div_pos (mul_pos I_pos (pow_pos hθ _)) hfac)
  have hlt : (z : ℝ) < 1 := by
    apply lt_of_le_of_lt _ hn
    rw [← hz]
    dsimp [u]
    calc
      (B : ℝ) ^ n * (I n θ * θ ^ (2*n+1) / (n.factorial : ℝ)) ≤
          (B : ℝ) ^ n * (2 * θ ^ (2*n+1) / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (I_le n) (pow_nonneg hθ.le _)) hfac.le) (pow_nonneg hB.le _)
      _ = _ := by rw [pow_succ, pow_mul, mul_pow]; ring
  have hzi : 0 < z := by exact_mod_cast hpos
  have hz1 : z < 1 := by exact_mod_cast hlt
  omega

private theorem sum_residues {a d p : ℕ} (hp : 0 < p) (q : Fin p → ℝ)
    (h : ∀ j : Fin p, HasSum
      (fun n : ℕ => ((((d * p) * n + (a + d * j.val) : ℕ) : ℝ) ^ 2)⁻¹) (q j)) :
    HasSum (fun n : ℕ => (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹) (∑ j, q j) := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let f := fun n : ℕ => (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹
  have rows (j : Fin p) : HasSum (fun n : ℕ => f (n * p + j.val)) (q j) := by
    convert h j using 1
    ext n
    dsimp [f]
    congr 3
    ring
  let e := (Equiv.prodComm (Fin p) ℕ).trans (Nat.divModEquiv p).symm
  have hprod : HasSum (fun ji : Fin p × ℕ => f (e ji)) (∑ j, q j) := by
    let g := fun ji : Fin p × ℕ => f (e ji)
    have hsum : Summable g := (summable_prod_of_nonneg (f := g) (fun x => by
      dsimp [g, f]
      positivity)).2 ⟨fun j => (rows j).summable, (hasSum_fintype _).summable⟩
    have hf := hsum.hasSum.prod_fiberwise (g := fun j => q j) rows
    exact hf.unique (hasSum_fintype _) ▸ hsum.hasSum
  exact e.hasSum_iff.mp hprod

private theorem reassemble {a d p : ℕ} (hp : 0 < p)
    (hs : ∀ j : Fin p, ∃ q : ℚ, HasSum
      (fun n : ℕ => ((((d * p) * n + (a + d * j.val) : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ)) :
    ∃ q : ℚ, HasSum (fun n : ℕ => (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ) := by
  choose q h using hs
  refine ⟨∑ j, q j, ?_⟩
  rw [Rat.cast_sum]
  exact sum_residues hp _ h

private theorem basel_shift :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
  simpa [one_div] using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

private theorem multiples (p : ℕ) :
    HasSum (fun n : ℕ => (((p * n + p : ℕ) : ℝ) ^ 2)⁻¹)
      ((Real.pi ^ 2 / 6) / (p : ℝ) ^ 2) := by
  apply (basel_shift.div_const ((p : ℝ) ^ 2)).congr_fun
  intro n
  rw [← Nat.mul_succ, Nat.cast_mul, mul_pow, mul_inv_rev, div_eq_mul_inv]

/-- At least one nonzero residue modulo every prime has an irrational sum.
The multiples of the prime contribute precisely the Basel sum divided by its square. -/
theorem not_all_prime_residues_rational (p : ℕ) (hp : p.Prime) :
    ¬ (∀ a : ℕ, 0 < a → a < p → ∃ q : ℚ,
      HasSum (fun n : ℕ => (((p * n + a : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ)) := by
  classical
  intro hall
  let Z := Real.pi ^ 2 / 6
  let last : Fin p := ⟨p-1, by have := hp.pos; omega⟩
  have rows (j : Fin p) : ∃ q : ℚ,
      HasSum (fun n : ℕ => (((p*n + (1+j.val) : ℕ) : ℝ) ^ 2)⁻¹)
        ((q : ℝ) + if j = last then Z / (p : ℝ) ^ 2 else 0) := by
    by_cases hj : j = last
    · subst j
      have hv : 1 + last.val = p := by dsimp [last]; have := hp.pos; omega
      exact ⟨0, by simpa [hv, Z] using multiples p⟩
    · have hv : j.val ≠ p-1 := fun h => hj (Fin.ext h)
      obtain ⟨q, hq⟩ := hall (1 + j.val) (by omega) (by have := j.isLt; omega)
      exact ⟨q, by simpa [hj] using hq⟩
  choose q h using rows
  have joined := sum_residues (a := 1) (d := 1) hp.pos
    (fun j => (q j : ℝ) + if j = last then Z / (p : ℝ)^2 else 0)
    (fun j => by simpa only [one_mul] using h j)
  simp only [one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at joined
  have hz := joined.unique basel_shift
  have hpR : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hn : (p : ℝ) ^ 2 ≠ 0 := by positivity
  have hm : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  apply irrational_pi_squared
  refine ⟨6 * (∑ j, q j) * (p : ℚ)^2 / ((p : ℚ)^2 - 1), ?_⟩
  push_cast
  dsimp [Z] at hz
  field_simp [hn] at hz
  field_simp [hm]
  linarith

/-- Every prime modulus has a nonzero residue class whose inverse-square
series converges to an irrational real number. -/
theorem exists_irrational_prime_residue (p : ℕ) (hp : p.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ ∃ x : ℝ,
      HasSum (fun n : ℕ => (((p * n + a : ℕ) : ℝ) ^ 2)⁻¹) x ∧ Irrational x := by
  classical
  by_contra none
  apply not_all_prime_residues_rational p hp
  intro a ha hap
  by_contra no_rat
  have inj : Function.Injective (fun n : ℕ => p * n + a) := by
    intro m n he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel he)
  have hs : Summable (fun n : ℕ => (((p * n + a : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h := hasSum_zeta_two.summable.comp_injective inj
    change Summable (fun n : ℕ => (1 : ℝ) / (((p * n + a : ℕ) : ℝ) ^ 2)) at h
    simpa only [one_div] using h
  apply none
  refine ⟨a, ha, hap, _, hs.hasSum, fun ⟨q, hq⟩ => no_rat ⟨q, ?_⟩⟩
  rw [hq]
  exact hs.hasSum

private theorem prime_case (h : H1) (p : ℕ) (hp : p.Prime) (a : ℕ)
    (ha : 0 < a) (hap : a ≤ p) : ¬ ∃ q : ℚ,
    HasSum (fun n : ℕ => (((p * n + a : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ) := by
  rintro ⟨q, hq⟩
  by_cases he : a = p
  · subst a
    have hz := hq.unique (multiples p)
    apply irrational_pi_squared
    refine ⟨6 * q * (p : ℚ)^2, ?_⟩
    push_cast
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hn] at hz
    linarith
  · apply not_all_prime_residues_rational p hp
    intro b hb hbp
    by_cases hp2 : p = 2
    · have : b = a := by omega
      subst b
      exact ⟨q, hq⟩
    · exact h p hp (by have := hp.two_le; omega) a b ha (by omega) hb hbp ⟨q, hq⟩

private theorem base_case :
    ¬ ∃ q : ℚ, HasSum (fun n : ℕ => (((1 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hb := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hq' : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (q : ℝ) := by
    simpa only [one_mul, one_div] using hq
  have ht : (q : ℝ) = Real.pi ^ 2 / 6 := by
    apply hq'.unique
    simpa using hb
  apply irrational_pi_squared
  refine ⟨6 * q, ?_⟩
  push_cast
  linarith

private theorem all_moduli {R : ℕ → ℕ → Prop} (h1 : ¬ R 1 1)
    (primes : ∀ p : ℕ, p.Prime → ∀ a, 0 < a → a ≤ p → ¬ R a p)
    (glue : ∀ a d p : ℕ, 0 < p → (∀ j : Fin p, R (a + d * j.val) (d * p)) → R a d)
    (transfer : ∀ a d p : ℕ, 0 < a → a ≤ d → 1 < d → p.Prime →
      ∀ i j : Fin p, R (a + d * i.val) (d * p) → R (a + d * j.val) (d * p))
    (d : ℕ) : ∀ a : ℕ, 0 < a → a ≤ d → ¬ R a d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha had hr
    by_cases hd : d = 1
    · subst d
      have : a = 1 := by omega
      subst a
      exact h1 hr
    obtain ⟨p, hp, e, rfl⟩ := Nat.exists_prime_and_dvd hd
    have he : 0 < e := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at had; omega
    by_cases he1 : e = 1
    · subst e
      simp only [Nat.mul_one] at had hr
      exact primes p hp a ha had hr
    have hlt : e < p * e := by nlinarith [hp.two_le]
    let b := (a - 1) % e + 1
    let j := (a - 1) / e
    have hb : b ≤ e := Nat.succ_le_of_lt (Nat.mod_lt _ he)
    have hj : j < p := (Nat.div_lt_iff_lt_mul he).2 (by omega)
    have hdecomp : b + e * j = a := by
      dsimp [b, j]
      have := Nat.mod_add_div (a - 1) e
      omega
    have row : R (b + e * j) (e * p) := by
      simpa [hdecomp, Nat.mul_comm e p] using hr
    exact ih e hlt b (Nat.zero_lt_succ _) hb
      (glue b e p hp.pos (fun k => transfer b e p (Nat.zero_lt_succ _) hb (by omega) hp ⟨j, hj⟩ k row))

theorem main : H1 → H2 → OMA.R_mo_498167_R1.H2 := by
  intro hp transfer r hr hr1 q hq
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  let a := r.num.toNat
  let d := r.den
  have ha : 0 < a := by dsimp [a]; omega
  have hd : 0 < d := r.den_pos
  have repr : (a : ℚ) / (d : ℚ) = r := by
    dsimp [a, d]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
    exact Rat.num_div_den r
  have had : a ≤ d := by
    have hr' : (a : ℚ) / (d : ℚ) ≤ 1 := repr.trans_le hr1
    have := (div_le_iff₀ (by exact_mod_cast hd : (0 : ℚ) < d)).mp hr'
    exact_mod_cast (show (a : ℚ) ≤ d by simpa using this)
  let R := fun a d : ℕ => ∃ q : ℚ,
    HasSum (fun n : ℕ => (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹) (q : ℝ)
  apply all_moduli (R := R) base_case (prime_case hp) (fun _ _ _ hpos => reassemble hpos) transfer d a ha had
  refine ⟨q / (d : ℚ) ^ 2, ?_⟩
  have hreal : (r : ℝ) = (a : ℝ) / (d : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun t : ℚ => (t : ℝ)) repr.symm
  have factor (n : ℕ) : (((n : ℝ) + r) ^ 2)⁻¹ / (d : ℝ) ^ 2 =
      (((d * n + a : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [hreal]
    push_cast
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have ht : (d : ℝ) * n + a ≠ 0 := by positivity
    field_simp
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  exact (hq.div_const ((d : ℝ) ^ 2)).congr_fun (fun n => (factor n).symm)

end Proof

end OMA.R_mo_498167_R1_H2_R1
