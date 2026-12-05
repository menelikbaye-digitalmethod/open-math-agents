import OMAStatements.S_oeis_a338193
import Mathlib

/-!
# OEIS A338193: Kurkov's triangle gives the e.g.f. of the integral equation

Every rational power series `A` with constant term one and
`A' A - 2 X A'^2 = A^2 - X A A'` has `n! [X^n] A = f(0, n-1)` for every `n >= 1`.
The cleared equation is a quadratic in `A'`; with `D = 1 - X R`, where `R` is the large
Schroeder series, it factors through `D^2 - (1 + X) D + 2 X = 0`, which leaves the linear
equation `D A' = A` and hence a unique solution. That solution is `F 0 * D`, where the rows
`F j` of Kurkov's triangle satisfy `F j = F 0 * R^j`.

Source of the Lean proof: the-omega-institute/trureturing, files
D5/S1/Recurrence/Residue/IntegralEGFComposition.lean,
D5/S1/Recurrence/Residue/QuarticEGFFixedPoint.lean and
D5/S1/Recurrence/Algebraic/SchroderIntegralEGF.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: modules concatenated, metadata headers and
axiom printouts removed, the triangle `f` taken from the statement file, and a final bridge from
the statement's differential equation to the source's integral equation added.
-/

section
open PowerSeries Finset

namespace D5.S1.Recurrence.Residue.IntegralEGFComposition

/-- Factorial-normalized coefficient of a rational formal power series. -/
noncomputable def eCoeff (f : PowerSeries ℚ) (n : ℕ) : ℚ := n.factorial * coeff n f

@[simp] theorem eCoeff_zero (f : PowerSeries ℚ) : eCoeff f 0 = constantCoeff f := by
  simp [eCoeff, coeff_zero_eq_constantCoeff]

@[simp] theorem eCoeff_derivative (f : PowerSeries ℚ) (n : ℕ) :
    eCoeff (PowerSeries.derivative (R := ℚ) f) n = eCoeff f (n + 1) := by
  simp [eCoeff, coeff_derivative, Nat.factorial_succ]
  ring

@[simp] theorem eCoeff_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    eCoeff (X * f) (n + 1) = (n + 1 : ℚ) * eCoeff f n := by
  simp [eCoeff, Nat.factorial_succ, mul_assoc]

@[simp] theorem eCoeff_exp (n : ℕ) : eCoeff (exp ℚ) n = 1 := by
  simp [eCoeff, coeff_exp, Nat.factorial_ne_zero]

@[simp] theorem eCoeff_X (n : ℕ) : eCoeff (X : PowerSeries ℚ) n = if n = 1 then 1 else 0 := by
  by_cases h : n = 1 <;> simp [eCoeff, coeff_X, h]

/-- The integral chain-rule recurrence; the inner sequence has implicit constant term zero. -/
def composition {R : Type*} [CommSemiring R] (f g : ℕ → R) : ℕ → R
  | 0 => f 0
  | n + 1 => ∑ i : Fin (n + 1), (n.choose i : R) *
      composition (fun j => f (j + 1)) g i * g (n - i + 1)
termination_by n => n

theorem composition_congr {R : Type*} [CommSemiring R] {f f' g g' : ℕ → R}
    {n : ℕ} (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    composition f g n = composition f' g' n := by
  induction n using Nat.strong_induction_on generalizing f f' with
  | h n ih =>
    cases n with
    | zero => simpa only [composition] using hf 0 (by omega)
    | succ n =>
      simp only [composition]
      apply sum_congr rfl
      intro i _
      rw [ih i i.isLt (fun j hj => hf (j + 1) (by omega))
        (fun j hj => hg j (by omega)), hg (n - i + 1) (by omega)]

end D5.S1.Recurrence.Residue.IntegralEGFComposition

end

section
open PowerSeries Finset
open D5.S1.Recurrence.Residue.IntegralEGFComposition

namespace D5.S1.Recurrence.Residue.QuarticEGFFixedPoint

noncomputable def encode (s : ℕ → ℚ) : PowerSeries ℚ := mk (fun n => s n / n.factorial)

@[simp] theorem eCoeff_encode (s : ℕ → ℚ) (n : ℕ) : eCoeff (encode s) n = s n := by
  simp only [encode, eCoeff, coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)

theorem eCoeff_ext {f g : PowerSeries ℚ} (h : ∀ n, eCoeff f n = eCoeff g n) : f = g := by
  ext n
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) (h n)

@[simp] theorem constantCoeff_encode (s : ℕ → ℚ) : constantCoeff (encode s) = s 0 := by
  rw [← eCoeff_zero, eCoeff_encode]

def identity {R : Type*} [Zero R] [One R] (n : ℕ) : R := if n = 1 then 1 else 0

def iterate {R : Type*} [CommSemiring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0 => identity
  | k + 1 => composition f (iterate f k)

theorem iterate_congr {R : Type*} [CommSemiring R] {f g : ℕ → R} {n : ℕ}
    (h : ∀ i ≤ n, f i = g i) (k : ℕ) : iterate f k n = iterate g k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply composition_congr h
    intro i hi
    exact ih (fun j hj => h j (hj.trans hi))

noncomputable def iterateComp (f : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => X
  | k + 1 => f.subst (iterateComp f k)

@[simp] theorem iterateComp_zero_coeff {f : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (k : ℕ) : constantCoeff (iterateComp f k) = 0 := by
  induction k with
  | zero => simp [iterateComp]
  | succ k ih => exact constantCoeff_subst_eq_zero ih f hf

def step {R : Type*} [CommSemiring R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => (n + 1 : R) * composition (fun _ => 1) (iterate f 4) n

theorem step_contract {R : Type*} [CommSemiring R] {f g : ℕ → R} {d : ℕ}
    (h : ∀ i < d, f i = g i) : ∀ i < d + 1, step f i = step g i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    simp only [step]
    congr 1
    apply composition_congr (fun _ _ => rfl)
    intro j hj
    exact iterate_congr (fun k hk => h k (by omega)) 4

def approximation : ℕ → ℕ → ℕ
  | 0 => fun n => n
  | d + 1 => step (approximation d)

theorem approximation_stable {d stage : ℕ} (h : d ≤ stage) :
    ∀ i < d, approximation d i = approximation stage i := by
  induction d generalizing stage with
  | zero => intro i hi; omega
  | succ d ih =>
    cases stage with
    | zero => omega
    | succ stage => exact step_contract (ih (by omega))

/-- The sequence is constructed in the natural numbers, without assuming integrality. -/
def a (n : ℕ) : ℕ := approximation (n + 1) n

theorem a_agrees (d : ℕ) : ∀ i < d, a i = approximation d i := by
  intro i hi
  exact approximation_stable (by omega : i + 1 ≤ d) i (by omega)

theorem a_fixed : a = step a := by
  funext n
  have h := step_contract (a_agrees (n + 1)) n (by omega)
  exact (a_agrees (n + 2) n (by omega)).trans h.symm

@[simp] theorem a_zero : a 0 = 0 := by rw [a_fixed]; rfl

noncomputable def A : PowerSeries ℚ := encode (fun n => a n)

end D5.S1.Recurrence.Residue.QuarticEGFFixedPoint

end

section
/-
Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/25663;
primitive_zero and derivative_primitive.
primitive_zero: proof_shape: bind-only; escape_witness: none;
consumers: BalaQuarticEGFEventualDivisibility.integral_agree, source_exists_unique,
sourceSinh_constant and source_system.
derivative_primitive: proof_shape: bind-only; escape_witness: none;
consumer: BalaQuarticEGFEventualDivisibility.source_system.
Direct frozen dependencies for these two declarations: none.
-/

open PowerSeries Finset
open D5.S1.Recurrence.Residue.IntegralEGFComposition
open D5.S1.Recurrence.Residue.QuarticEGFFixedPoint (encode eCoeff_encode eCoeff_ext)

namespace D5.S1.Recurrence.Algebraic.SchroderIntegralEGF

open OMA.S_oeis_a338193 (f)

private noncomputable def F (j : ℕ) : PowerSeries ℚ := encode (fun m => f j m)
noncomputable def R : PowerSeries ℚ := largeSchroderSeries.map (Nat.castRingHom ℚ)

theorem R_eq : R = 1 + X * R + X * R ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simpa only [map_add, map_one, map_mul, map_X, map_pow, R] using h

theorem R_zero : constantCoeff R = 1 := by
  simp [R, ← coeff_zero_eq_constantCoeff, coeff_map]
private theorem F_zero (j : ℕ) : constantCoeff (F j) = 1 := by simp [F, f]
private theorem F_coeff (j m : ℕ) : eCoeff (F j) m = (f j m : ℚ) := eCoeff_encode _ _

private theorem row_eq (j : ℕ) : F (j + 1) = F j + X * (F (j + 1) + F (j + 2)) := by
  apply eCoeff_ext
  intro m
  cases m with
  | zero => simp [eCoeff_zero, F_zero]
  | succ m =>
    have hadd (a b : PowerSeries ℚ) (k : ℕ) : eCoeff (a+b) k = eCoeff a k + eCoeff b k := by
      simp [eCoeff, mul_add]
    rw [hadd, eCoeff_X_mul, hadd, F_coeff, F_coeff, F_coeff, F_coeff, f]
    push_cast
    ring

private theorem model_row (j : ℕ) : F 0 * R ^ (j+1) = F 0 * R ^ j +
    X * (F 0 * R ^ (j+1) + F 0 * R ^ (j+2)) := by
  have h := R_eq
  rw [pow_succ, show j+2 = (j+1)+1 by omega, pow_succ, pow_succ]
  linear_combination F 0 * R ^ j * h

/-- At each degree, induction along the rows identifies the entire infinite family. -/
private theorem row_factor (j : ℕ) : F j = F 0 * R ^ j := by
  have h : ∀ m j, coeff m (F j) = coeff m (F 0 * R ^ j) := by
    intro m
    induction m with
    | zero => intro j; simp [coeff_zero_eq_constantCoeff, F_zero, R_zero]
    | succ m ih =>
      intro j
      induction j with
      | zero => simp
      | succ j hj =>
        have hF := congrArg (coeff (m+1)) (row_eq j)
        have hG := congrArg (coeff (m+1)) (model_row j)
        simp only [map_add, coeff_succ_X_mul] at hF hG
        rw [hj, ih, ih] at hF
        exact hF.trans hG.symm
  ext m
  exact h m j

private noncomputable def B : PowerSeries ℚ := F 0 * (1 - X * R)
private theorem B_zero : constantCoeff B = 1 := by simp [B, F_zero]
private theorem B_derivative : PowerSeries.derivative (R := ℚ) B = F 0 := by
  have hb : B = F 0 - X * F 1 := by rw [row_factor 1]; simp only [pow_one, B]; ring
  apply eCoeff_ext
  intro m
  rw [eCoeff_derivative, hb]
  have hsub (a b : PowerSeries ℚ) (k : ℕ) : eCoeff (a-b) k = eCoeff a k - eCoeff b k := by
    simp [eCoeff, mul_sub]
  rw [hsub]
  rw [F_coeff, eCoeff_X_mul, F_coeff, F_coeff, f]
  push_cast
  ring

private noncomputable def D : PowerSeries ℚ := 1 - X * R

private theorem D_zero : constantCoeff D = 1 := by simp [D]
private theorem D_quadratic : D ^ 2 - (1 + X) * D + 2 * X = 0 := by
  dsimp [D]
  linear_combination -X * R_eq

private def Algebraic (S : PowerSeries ℚ) : Prop :=
  (1 + X) * S * PowerSeries.derivative (R := ℚ) S - 2 * X * (PowerSeries.derivative (R := ℚ) S) ^ 2 - S ^ 2 = 0

private theorem B_algebraic : Algebraic B := by
  unfold Algebraic
  rw [B_derivative]
  change (1+X) * (F 0 * D) * F 0 - 2*X*(F 0)^2 - (F 0 * D)^2 = 0
  linear_combination -(F 0)^2 * D_quadratic

private theorem algebraic_iff_linear (S : PowerSeries ℚ) (hS : constantCoeff S = 1) :
    Algebraic S ↔ D * PowerSeries.derivative (R := ℚ) S = S := by
  constructor
  · intro h
    have hz : (D * PowerSeries.derivative (R := ℚ) S - S) *
        (2*X*D*PowerSeries.derivative (R := ℚ) S - D^2*S) = 0 := by
      unfold Algebraic at h
      linear_combination -D^2 * h - D * S * PowerSeries.derivative (R := ℚ) S * D_quadratic
    have hn : 2*X*D*PowerSeries.derivative (R := ℚ) S - D^2*S ≠ 0 := by
      intro he
      have hc := congrArg constantCoeff he
      simp [D_zero, hS] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  · intro h
    have hD : D ≠ 0 := by intro hz; have := congrArg constantCoeff hz; simp [D_zero] at this
    apply (mul_left_cancel₀ (pow_ne_zero 2 hD))
    linear_combination -S^2 * D_quadratic +
      ((1+X)*D*S - 2*X*(D*PowerSeries.derivative (R := ℚ) S+S)) * h

noncomputable def primitive (S : PowerSeries ℚ) : PowerSeries ℚ :=
  mk (fun n => if n = 0 then 0 else coeff (n-1) S / n)

theorem primitive_zero (S : PowerSeries ℚ) : constantCoeff (primitive S) = 0 := by
  simp [primitive]

theorem derivative_primitive (S : PowerSeries ℚ) : PowerSeries.derivative (R := ℚ) (primitive S) = S := by
  ext n
  simp [primitive, coeff_derivative, Nat.cast_add, Nat.cast_one,
    show (n : ℚ) + 1 ≠ 0 by positivity]

/-- The original formal integral equation, with integral constant zero. -/
def Original (S : PowerSeries ℚ) : Prop :=
  constantCoeff S = 1 ∧ S = 1 + primitive
    (PowerSeries.derivative (R := ℚ) (X*S⁻¹) * (PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹))⁻¹)

private theorem original_iff_cleared (S : PowerSeries ℚ) (hS : constantCoeff S = 1) :
    Original S ↔ PowerSeries.derivative (R := ℚ) S * PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹) = PowerSeries.derivative (R := ℚ) (X*S⁻¹) := by
  have hd : constantCoeff (PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹)) ≠ 0 := by
    simp [Derivation.leibniz, constantCoeff_inv, hS]
  constructor
  · intro h
    have he := congrArg (PowerSeries.derivative (R := ℚ)) h.2
    simp only [map_add, derivative_one, derivative_primitive, zero_add] at he
    exact (eq_mul_inv_iff_mul_eq hd).mp he
  · intro h
    refine ⟨hS, PowerSeries.derivative.ext ?_ ?_⟩
    · simpa only [map_add, derivative_one, derivative_primitive, zero_add] using
        (eq_mul_inv_iff_mul_eq hd).mpr h
    · simp [hS, primitive_zero]

private theorem original_iff_algebraic (S : PowerSeries ℚ) (hS : constantCoeff S = 1) :
    Original S ↔ Algebraic S := by
  rw [original_iff_cleared S hS]
  have hSU : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel S (by simp [hS])
  have hS0 : S ≠ 0 := by intro hz; have := congrArg constantCoeff hz; simp [hS] at this
  have hN : PowerSeries.derivative (R := ℚ) (X*S⁻¹) * S^2 = S - X*PowerSeries.derivative (R := ℚ) S := by
    simp only [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul]
    calc
      _ = S*(S*S⁻¹) - X*PowerSeries.derivative (R := ℚ) S*(S*S⁻¹)^2 := by ring
      _ = _ := by rw [hSU]; ring
  have hQ : PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹) * S^3 = S - 2*X*PowerSeries.derivative (R := ℚ) S := by
    rw [pow_two, PowerSeries.mul_inv_rev]
    simp only [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul]
    calc
      _ = S*(S*S⁻¹)^2 - 2*X*PowerSeries.derivative (R := ℚ) S*(S*S⁻¹)^3 := by ring
      _ = _ := by rw [hSU]; ring
  have he : (PowerSeries.derivative (R := ℚ) S * PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹) - PowerSeries.derivative (R := ℚ) (X*S⁻¹)) * S^3 =
      (1+X)*S*PowerSeries.derivative (R := ℚ) S - 2*X*(PowerSeries.derivative (R := ℚ) S)^2 - S^2 := by
    calc
      _ = PowerSeries.derivative (R := ℚ) S * (PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹)*S^3) -
          S*(PowerSeries.derivative (R := ℚ) (X*S⁻¹)*S^2) := by ring
      _ = _ := by rw [hN, hQ]; ring
  unfold Algebraic
  rw [← he]
  exact ⟨fun h => by rw [h, sub_self, zero_mul],
    fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hS0))⟩

private theorem original_unique (S T : PowerSeries ℚ) (hS : Original S) (hT : Original T) :
    S = T := by
  have hlS := (algebraic_iff_linear S hS.1).mp ((original_iff_algebraic S hS.1).mp hS)
  have hlT := (algebraic_iff_linear T hT.1).mp ((original_iff_algebraic T hT.1).mp hT)
  have hD : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel D (by simp [D_zero])
  have heS : PowerSeries.derivative (R := ℚ) S = D⁻¹ * S := by
    conv_rhs => rw [← hlS, ← mul_assoc, hD, one_mul]
  have heT : PowerSeries.derivative (R := ℚ) T = D⁻¹ * T := by
    conv_rhs => rw [← hlT, ← mul_assoc, hD, one_mul]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hS.1.trans hT.1.symm
    | succ n =>
      have hs : coeff n (D⁻¹*S) = coeff n (D⁻¹*T) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hb := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih ij.2 (by omega)]
      have hS' := congrArg (coeff n) heS
      have hT' := congrArg (coeff n) heT
      rw [coeff_derivative] at hS' hT'
      exact mul_right_cancel₀ (by positivity : (n : ℚ)+1 ≠ 0)
        (hS'.trans (hs.trans hT'.symm))

private theorem B_original : Original B := (original_iff_algebraic B B_zero).mpr B_algebraic

/-- The source integral equation has exactly one rational formal solution of constant term one. -/
theorem original_exists_unique : ∃! S : PowerSeries ℚ, Original S :=
  ⟨B, B_original, fun S hS => original_unique S B hS B_original⟩

/-- A is chosen solely by the original integral equation and its initial condition. -/
noncomputable def A : PowerSeries ℚ := Classical.choose original_exists_unique

/-- The chosen series satisfies the original equation. -/
theorem A_original : Original A := (Classical.choose_spec original_exists_unique).1

/-- The OEIS conjecture, for every positive index, with factorial normalization. -/
theorem egf_coeff_eq_f (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℚ) * PowerSeries.coeff n A = (f 0 (n - 1) : ℚ) := by
  have hBA : B = A := original_unique B A B_original A_original
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change eCoeff A (m+1) = (f 0 m : ℚ)
  rw [← hBA, ← eCoeff_derivative, B_derivative, F_coeff]

end D5.S1.Recurrence.Algebraic.SchroderIntegralEGF

end


open PowerSeries D5.S1.Recurrence.Algebraic.SchroderIntegralEGF in
theorem OMA.solution : type_of% @OMA.S_oeis_a338193.main := by
  intro S hS hode n hn
  have hAlg : (1 + X) * S * derivative ℚ S - 2 * X * (derivative ℚ S) ^ 2 - S ^ 2 = 0 := by
    linear_combination hode
  have hO : Original S := (original_iff_algebraic S hS).mpr hAlg
  have hSA : S = A := original_unique S A hO A_original
  rw [hSA, mul_comm]
  exact egf_coeff_eq_f n hn
