import OMAStatements.S_oeis_a333090
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic
import Mathlib.Tactic.Ring

-- Shared Schröder cubic divisibility via the linear and quadratic Cartier moments.
-- The degree-three cleared numerator is determined by exact diagonal coefficients.

section

namespace OMA.SchroderAdapter

open PowerSeries
open scoped PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- Only the first n + 1 summands of the outer series can affect the nth
coefficient after a substitution with zero constant term. -/
theorem coeff_subst_mul_trunc (f w m : R⟦X⟧) (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (f.subst w * m) =
      ∑ i ∈ Finset.range (n + 1), coeff i f * coeff n (w ^ i * m) := by
  have hsubst := HasSubst.of_constantCoeff_zero' hw
  let tail := mk fun i => coeff (i + (n + 1)) f
  have hsplit : f.subst w =
      w ^ (n + 1) * tail.subst w + ((f.trunc (n + 1) : R⟦X⟧).subst w) := by
    calc
      f.subst w = (X ^ (n + 1) * tail + (f.trunc (n + 1) : R⟦X⟧)).subst w :=
        congrArg (fun g : R⟦X⟧ => g.subst w) (eq_X_pow_mul_shift_add_trunc (n + 1) f)
      _ = _ := by rw [subst_add hsubst, subst_mul hsubst, subst_pow hsubst, subst_X hsubst]
  have htail : coeff n (w ^ (n + 1) * tail.subst w * m) = 0 := by
    obtain ⟨q, hq⟩ := X_dvd_iff.2 hw
    simp only [hq, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (Nat.not_succ_le_self n)]
  rw [hsplit, add_mul, map_add, htail, zero_add, subst_coe hsubst, Polynomial.aeval_def,
    eval₂_trunc_eq_sum_range, Finset.sum_mul, map_sum]
  simp only [PowerSeries.algebraMap_eq, mul_assoc, coeff_C_mul]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The diagonal Jacobian calculation for a substitution w with w * u = X. -/
private lemma jacobian_coeff (w u : R⟦X⟧) (hwu : w * u = X) (hw : constantCoeff w = 0)
    {i n : ℕ} (hin : i ≤ n) :
    coeff n (w ^ i * (u ^ (n + 1) * derivative R w)) = if i = n then 1 else 0 := by
  have hD : u * derivative R w = 1 - w * derivative R u := by
    have h := (derivative R).leibniz w u
    rw [hwu, derivative_X] at h
    simpa [smul_eq_mul, eq_sub_iff_add_eq, add_comm] using h.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hin
  have hf :
      w ^ i * (u ^ (j + i + 1) * derivative R w) =
        X ^ i * (u ^ j * (1 - w * derivative R u)) := by
    calc
      _ = (w * u) ^ i * (u ^ j * (u * derivative R w)) := by
        rw [mul_pow, pow_succ, pow_add]
        ring
      _ = _ := by rw [hwu, hD]
  rw [hf, coeff_X_pow_mul]
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff, hw]
  | succ j =>
    have hprod : u ^ (j + 1) * (1 - w * derivative R u) =
        u ^ (j + 1) - (u ^ j * derivative R u) * X := by
      rw [← hwu, pow_succ]
      ring
    rw [hprod, map_sub, coeff_succ_mul_X]
    have hderive := congrArg (coeff j) (derivative_pow u (j + 1))
    have hcast : (((j + 1 : ℕ) : R⟦X⟧)) = C ((j + 1 : ℕ) : R) :=
      (map_natCast C _).symm
    have hcoeff : coeff (j + 1) (u ^ (j + 1)) = coeff j (u ^ j * derivative R u) := by
      have hj : (j : R) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero j)
      apply mul_right_cancel₀ hj
      simpa only [coeff_derivative, Nat.add_sub_cancel, hcast, mul_assoc,
        coeff_C_mul, Nat.cast_add, Nat.cast_one, mul_comm ((j : R) + 1)] using hderive
    rw [hcoeff, sub_self, if_neg (by omega : i ≠ j + 1 + i)]

/-- The weighted change of variables for coefficient extraction, in a form
that avoids Laurent series and applies over any characteristic-zero domain. -/
theorem coeff_change_variable (f w u : R⟦X⟧) (hwu : w * u = X)
    (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (f.subst w * (u ^ (n + 1) * derivative R w)) = coeff n f := by
  rw [coeff_subst_mul_trunc f w _ hw n]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), coeff i f * (if i = n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [jacobian_coeff w u hwu hw (Finset.mem_range_succ_iff.1 hi)]
    _ = _ := by simp [Finset.sum_ite_eq', mul_ite]

end Domain

end OMA.SchroderAdapter

end

section

namespace OMA.SchroderAdapter

open PowerSeries
open scoped BigOperators

abbrev Series := PowerSeries ℚ

/-- The same binomial-Catalan convolution as in all three registered statements. -/
def schroeder (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), (n + j).choose (n - j) * catalan j

noncomputable def registeredSeries : PowerSeries ℤ :=
  mk fun n => (schroeder n : ℤ)

noncomputable def geom : Series := mk 1

theorem geom_den : geom * (1 - X) = 1 :=
  mk_one_mul_one_sub_eq_one ℚ

theorem coeff_prefix (F : Series) (n : ℕ) :
    coeff n (F * geom) = ∑ j ∈ Finset.range (n + 1), coeff j F := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom]

private theorem geom_pow_coeff (d n : ℕ) :
    coeff n (geom ^ (d + 1)) = ((d + n).choose d : ℚ) := by
  have hd : (1 - X : Series) ≠ 0 := by
    intro h
    have h' := congrArg (constantCoeff (R := ℚ)) h
    simp at h'
  have heq : geom ^ (d + 1) = (mk fun j => ((d + j).choose d : ℚ)) := by
    apply mul_right_cancel₀ (pow_ne_zero (d + 1) hd)
    calc
      geom ^ (d + 1) * (1 - X) ^ (d + 1) = 1 := by
        rw [← mul_pow, geom_den, one_pow]
      _ = (mk fun j => ((d + j).choose d : ℚ)) * (1 - X) ^ (d + 1) :=
        (mk_add_choose_mul_one_sub_pow_eq_one ℚ d).symm
  rw [heq, coeff_mk]

private noncomputable def Cq : Series := mk fun n => (catalan n : ℚ)

private theorem Cq_fixed : Cq = 1 + X * Cq ^ 2 := by
  have hmap : Cq = map (Nat.castRingHom ℚ) catalanSeries := by
    ext n
    simp [Cq, coeff_map]
  have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X, ← hmap] at h
  calc
    Cq = Cq ^ 2 * X + 1 := h.symm
    _ = 1 + X * Cq ^ 2 := by ring

private noncomputable def U : Series := X * geom ^ 2

private theorem U_zero : constantCoeff U = 0 := by simp [U]

/-- Schröder's generating series from Catalan substitution. -/
noncomputable def Sq : Series := geom * Cq.subst U

private theorem Sq_coeff (n : ℕ) :
    coeff n Sq = (schroeder n : ℚ) := by
  rw [Sq, mul_comm geom, coeff_subst_mul_trunc Cq U geom U_zero]
  unfold schroeder
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Finset.mem_range_succ_iff.mp hj
  have he : U ^ j * geom = X ^ j * geom ^ (2 * j + 1) := by
    unfold U
    rw [mul_pow, ← pow_mul, pow_succ, mul_assoc]
  have htop : 2 * j + (n - j) = n + j := by omega
  have hchoose : (n + j).choose (2 * j) = (n + j).choose (n - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [Cq, coeff_mk, he, coeff_X_pow_mul', if_pos hle, geom_pow_coeff, htop, hchoose, mul_comm]

theorem registeredSeries_map : registeredSeries.map (Int.castRingHom ℚ) = Sq := by
  ext n
  rw [Sq_coeff, coeff_map, registeredSeries, coeff_mk]
  norm_cast

theorem Sq_fixed : Sq = 1 + X * Sq + X * Sq ^ 2 := by
  have hu := HasSubst.of_constantCoeff_zero' U_zero
  let φ : Series →ₐ[ℚ] Series := substAlgHom hu
  have hcat : Cq.subst U = 1 + U * (Cq.subst U) ^ 2 := by
    simpa only [φ, coe_substAlgHom, map_add, map_one, map_mul, map_pow, substAlgHom_X]
      using congrArg φ Cq_fixed
  have hmul : Sq * (1 - X) = Cq.subst U := by
    calc
      _ = (geom * (1 - X)) * Cq.subst U := by unfold Sq; ring
      _ = _ := by rw [geom_den, one_mul]
  calc
    Sq = Sq * (1 - X) + X * Sq := by ring
    _ = Cq.subst U + X * Sq := by rw [hmul]
    _ = (1 + U * (Cq.subst U) ^ 2) + X * Sq := by rw [← hcat]
    _ = 1 + X * Sq + X * Sq ^ 2 := by simp only [Sq, U]; ring

end OMA.SchroderAdapter

end

section

namespace OMA.SchroderAdapter

open PowerSeries
open scoped BigOperators

/-- The Möbius series used in the integer coefficient tower. -/
noncomputable def Rq : Series := (1 + X) * geom

/-- The signed substitution Jacobian used in the tower. -/
noncomputable def Hq : Series := geom - 2 * (1 + X ^ 2 : Series)⁻¹

theorem Rq_den : Rq * (1 - X) = 1 + X := by
  rw [Rq, mul_assoc, geom_den, mul_one]

theorem Hq_den : (Hq - geom) * (1 + X ^ 2) = -2 := by
  have hh : (1 + X ^ 2 : Series)⁻¹ * (1 + X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  calc
    _ = -2 * ((1 + X ^ 2 : Series)⁻¹ * (1 + X ^ 2)) := by unfold Hq; ring
    _ = _ := by rw [hh, mul_one]

private theorem Rq_const : constantCoeff Rq = 1 := by simp [Rq, geom]

private noncomputable def W : Series := X * Rq⁻¹

private theorem W_zero : constantCoeff W = 0 := by simp [W]

private theorem W_mul : W * Rq = X := by
  rw [W, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [Rq_const]; exact one_ne_zero), mul_one]

private theorem W_subst : HasSubst W :=
  HasSubst.of_constantCoeff_zero' W_zero

private theorem geom_subst_den : geom.subst W * (1 - W) = 1 := by
  let φ : Series →ₐ[ℚ] Series := substAlgHom W_subst
  simpa only [φ, map_mul, map_sub, map_one, coe_substAlgHom, substAlgHom_X]
    using congrArg φ geom_den

private theorem fixed_unique {F G : Series}
    (hF : F = 1 + W * F + W * F ^ 2) (hG : G = 1 + W * G + W * G ^ 2) : F = G := by
  have hn : (1 - W * (1 + F + G)) ≠ 0 := by
    intro h
    have h' := congrArg (constantCoeff (R := ℚ)) h
    simp [W_zero] at h'
  have hp : (1 - W * (1 + F + G)) * (F - G) = 0 := by
    calc
      _ = (F - (1 + W * F + W * F ^ 2)) -
          (G - (1 + W * G + W * G ^ 2)) := by ring
      _ = _ := by simp only [← hF, ← hG, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)

private theorem Sq_subst : Sq.subst W = Rq := by
  apply fixed_unique
  · let φ : Series →ₐ[ℚ] Series := substAlgHom W_subst
    simpa only [φ, map_add, map_mul, map_pow, map_one, coe_substAlgHom, substAlgHom_X]
      using congrArg φ Sq_fixed
  · have hR : Rq = 1 + X + X * Rq := by
      linear_combination Rq_den
    calc
      Rq = 1 + X + X * Rq := hR
      _ = 1 + W * Rq + W * Rq ^ 2 := by rw [pow_two, ← mul_assoc, W_mul]

private theorem Rq_derivative : derivative ℚ Rq * (1 - X) = 1 + Rq := by
  have h := (derivative ℚ).leibniz Rq (1 - X)
  rw [Rq_den] at h
  simp only [map_add, map_sub, derivative_one, derivative_X, zero_add, zero_sub, smul_eq_mul] at h
  linear_combination -h

private theorem jacobian : Rq * derivative ℚ W * geom.subst W = -Hq := by
  have hWder : Rq * derivative ℚ W = 1 - W * derivative ℚ Rq := by
    have h := (derivative ℚ).leibniz W Rq
    rw [W_mul, derivative_X] at h
    simp only [smul_eq_mul] at h
    linear_combination -h
  have hden : (1 - W) * Rq * (1 - X) = 1 + X ^ 2 := by
    rw [sub_mul, one_mul, W_mul, sub_mul, Rq_den]
    ring
  have hzero_mul : (Hq * (1 - W) + 1 - W * derivative ℚ Rq) * (Rq * (1 - X)) = 0 := by
    calc
      _ = Hq * ((1 - W) * Rq * (1 - X)) + Rq * (1 - X) -
          (W * Rq) * (derivative ℚ Rq * (1 - X)) := by ring
      _ = Hq * (1 + X ^ 2) + (1 + X) - X * (1 + Rq) := by
        rw [hden, Rq_den, W_mul, Rq_derivative]
      _ = (Hq - geom) * (1 + X ^ 2) + geom * (1 - X) + 1 := by
        unfold Rq
        ring
      _ = _ := by rw [Hq_den, geom_den]; ring
  have hnorm : (Rq * (1 - X)) ≠ 0 := by
    rw [Rq_den]
    intro h
    have h' := congrArg (constantCoeff (R := ℚ)) h
    simp at h'
  have hzero := (mul_eq_zero.mp hzero_mul).resolve_right hnorm
  have hgeom : (1 - W) ≠ 0 := by
    intro h
    have h' := congrArg (constantCoeff (R := ℚ)) h
    simp [W_zero] at h'
  apply mul_right_cancel₀ hgeom
  calc
    _ = Rq * derivative ℚ W := by rw [mul_assoc, geom_subst_den, mul_one]
    _ = 1 - W * derivative ℚ Rq := hWder
    _ = _ := by linear_combination hzero

/-- The exact Schröder prefix under the change of variables X ↦ X/R. -/
theorem rational_prefix (m n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), coeff j (Sq ^ m)) =
      -coeff n (Hq * Rq ^ (m + n)) := by
  calc
    _ = coeff n (Sq ^ m * geom) := (coeff_prefix _ _).symm
    _ = coeff n ((Sq ^ m * geom).subst W * (Rq ^ (n + 1) * derivative ℚ W)) :=
      (coeff_change_variable _ W Rq W_mul W_zero n).symm
    _ = coeff n (-(Hq * Rq ^ (m + n))) := by
      rw [subst_mul W_subst, subst_pow W_subst, Sq_subst]
      apply congrArg (coeff n)
      calc
        _ = Rq ^ (m + n) * (Rq * derivative ℚ W * geom.subst W) := by
          rw [pow_succ Rq n, pow_add Rq m n]
          ring
        _ = _ := by rw [jacobian]; ring
    _ = _ := by rw [map_neg]

end OMA.SchroderAdapter

end

section

namespace OMA.SchroderTower

open PowerSeries

/-- Coefficients of the integer series representing (1+X)/(1-X). -/
def R : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else 2

/-- Coefficients of 1/(1-X) - 2/(1+X^2), in order mod four. -/
def H : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n % 2 = 1 then 1 else if n % 4 = 0 then -1 else 3

private def geom : PowerSeries ℤ := PowerSeries.mk fun _ => 1

private def quarter : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

theorem R_coeff (n : ℕ) : R.coeff n = if n = 0 then 1 else 2 :=
  PowerSeries.coeff_mk _ _

theorem H_coeff (n : ℕ) :
    H.coeff n = if n % 2 = 1 then 1 else if n % 4 = 0 then -1 else 3 :=
  PowerSeries.coeff_mk _ _

private theorem geom_coeff (n : ℕ) : geom.coeff n = 1 := PowerSeries.coeff_mk _ _

private theorem quarter_coeff (n : ℕ) :
    quarter.coeff n = if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0 :=
  PowerSeries.coeff_mk _ _

private theorem R_eq_geom : R = (1 + X) * geom := by
  rw [add_mul, one_mul, mul_comm X geom, ← pow_one X]
  ext n
  simp only [R_coeff, map_add, geom_coeff, PowerSeries.coeff_mul_X_pow']
  cases n <;> simp

private theorem H_eq_geom : H = geom - 2 * quarter := by
  rw [two_mul]
  ext n
  simp only [H_coeff, map_sub, geom_coeff, map_add, quarter_coeff]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have hp : n % 2 = 0 := by omega
    norm_num [h, hp]
  · have hp : n % 2 = 1 := by omega
    norm_num [h, hp]
  · have hp : n % 2 = 0 := by omega
    norm_num [h, hp]
  · have hp : n % 2 = 1 := by omega
    norm_num [h, hp]

private theorem geom_mul_den : geom * (1 - X) = 1 := by
  rw [mul_sub, mul_one, ← pow_one X]
  ext n
  simp only [map_sub, geom_coeff, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  cases n <;> simp

private theorem quarter_mul_den : quarter * (1 + X ^ 2) = 1 := by
  rw [mul_add, mul_one]
  ext n
  simp only [map_add, quarter_coeff, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  by_cases hn : n < 2
  · interval_cases n <;> decide
  have hle : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  simp only [if_pos hle, if_neg hn0]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have hr : (n - 2) % 4 = 2 := by omega
    norm_num [h, hr]
  · have hr : (n - 2) % 4 = 3 := by omega
    norm_num [h, hr]
  · have hr : (n - 2) % 4 = 0 := by omega
    norm_num [h, hr]
  · have hr : (n - 2) % 4 = 1 := by omega
    norm_num [h, hr]

noncomputable def Rrat : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) R

noncomputable def Hrat : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) H

theorem Rrat_eq : Rrat = (1 + X) * (1 - X)⁻¹ := by
  have h : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by simp
  apply (PowerSeries.eq_mul_inv_iff_mul_eq h).2
  unfold Rrat
  have hZ : R * (1 - X) = (1 + X) := by
    rw [R_eq_geom, mul_assoc, geom_mul_den, mul_one]
  simpa using congrArg (PowerSeries.map (Int.castRingHom ℚ)) hZ

theorem Hrat_eq : Hrat = (1 - X)⁻¹ - 2 * (1 + X ^ 2)⁻¹ := by
  have h₁ : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by simp
  have h₂ : constantCoeff (1 + X ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
  have hg : PowerSeries.map (Int.castRingHom ℚ) geom = (1 - X)⁻¹ := by
    rw [← one_mul ((1 - X : PowerSeries ℚ)⁻¹)]
    apply (PowerSeries.eq_mul_inv_iff_mul_eq h₁).2
    simpa using congrArg (PowerSeries.map (Int.castRingHom ℚ)) geom_mul_den
  have hq : PowerSeries.map (Int.castRingHom ℚ) quarter = (1 + X ^ 2)⁻¹ := by
    rw [← one_mul ((1 + X ^ 2 : PowerSeries ℚ)⁻¹)]
    apply (PowerSeries.eq_mul_inv_iff_mul_eq h₂).2
    simpa using congrArg (PowerSeries.map (Int.castRingHom ℚ)) quarter_mul_den
  have htwo : PowerSeries.map (Int.castRingHom ℚ) (2 : PowerSeries ℤ) =
      (2 : PowerSeries ℚ) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp only [Hrat, H_eq_geom, map_sub, map_mul, hg, hq, htwo]

theorem Hrat_coeff (n : ℕ) :
    Hrat.coeff n = if Odd n then 1 else 1 - 2 * (-1 : ℚ) ^ (n / 2) := by
  rw [Hrat, PowerSeries.coeff_map, H_coeff]
  by_cases hodd : Odd n
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
    simp [hodd, hmod]
  have hmod : n % 2 ≠ 1 := fun h => hodd (Nat.odd_iff.mpr h)
  by_cases hfour : n % 4 = 0
  · have he : Even (n / 2) := Nat.even_iff.mpr (by omega)
    norm_num [hodd, hmod, hfour, he.neg_one_pow]
  · have ho : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
    norm_num [hodd, hmod, hfour, ho.neg_one_pow]

theorem R_mul_den : R * (1 - X) = 1 + X := by
  rw [R_eq_geom, mul_assoc, geom_mul_den, mul_one]

theorem H_coeff_mul_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    H.coeff (m * n) = H.coeff n := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hm
  have h2 : (m * n) % 2 = n % 2 := by
    rw [Nat.mul_mod, hmod, one_mul, Nat.mod_mod]
  have h4 : (m * n) % 4 = 0 ↔ n % 4 = 0 := by
    rw [Nat.mul_mod]
    have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm4 with hm4 | hm4 <;>
      rcases hn4 with hn4 | hn4 | hn4 | hn4 <;> norm_num [hm4, hn4]
  simp only [H_coeff, h2, h4]

@[simp] theorem Rrat_const : constantCoeff Rrat = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Rrat, PowerSeries.coeff_map, R_coeff]
  simp

/-- The common integer coefficient in the three registered Schröder statements. -/
noncomputable def bulk (r N : ℕ) : ℤ := (H * R ^ N).coeff ((r + 1) * N)

end OMA.SchroderTower

end

section

namespace OMA.SchroderAdapter

open PowerSeries
open OMA.SchroderTower (R H R_coeff H_coeff R_mul_den)

private noncomputable def f (a b : ℕ) : ℤ := coeff b (H * R ^ a)

private def signedResidue (w : ℤ) : ℤ :=
  if w % 4 = 0 then -2 else if w % 4 = 2 then 2 else 0

private theorem signedResidue_neighbors (w : ℤ) :
    signedResidue (w + 1) + signedResidue (w - 1) = 0 := by
  have h : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have hp : (w + 1) % 4 = 1 := by omega
    have hm : (w - 1) % 4 = 3 := by omega
    norm_num [signedResidue, hp, hm]
  · have hp : (w + 1) % 4 = 2 := by omega
    have hm : (w - 1) % 4 = 0 := by omega
    norm_num [signedResidue, hp, hm]
  · have hp : (w + 1) % 4 = 3 := by omega
    have hm : (w - 1) % 4 = 1 := by omega
    norm_num [signedResidue, hp, hm]
  · have hp : (w + 1) % 4 = 0 := by omega
    have hm : (w - 1) % 4 = 2 := by omega
    norm_num [signedResidue, hp, hm]

private theorem signedResidue_neg (w : ℤ) :
    signedResidue (-w) = signedResidue w := by
  have h : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have hn : (-w) % 4 = 0 := by omega
    norm_num [signedResidue, h, hn]
  · have hn : (-w) % 4 = 3 := by omega
    norm_num [signedResidue, h, hn]
  · have hn : (-w) % 4 = 2 := by omega
    norm_num [signedResidue, h, hn]
  · have hn : (-w) % 4 = 1 := by omega
    norm_num [signedResidue, h, hn]

private theorem signedResidue_cast (a : ℕ) :
    signedResidue (a : ℤ) = coeff a H - 1 := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have hi : (a : ℤ) % 4 = 0 := by omega
    have hs : a % 2 = 0 := by omega
    norm_num [signedResidue, H_coeff, h, hi, hs]
  · have hi : (a : ℤ) % 4 = 1 := by omega
    have hs : a % 2 = 1 := by omega
    norm_num [signedResidue, H_coeff, h, hi, hs]
  · have hi : (a : ℤ) % 4 = 2 := by omega
    have hs : a % 2 = 0 := by omega
    norm_num [signedResidue, H_coeff, h, hi, hs]
  · have hi : (a : ℤ) % 4 = 3 := by omega
    have hs : a % 2 = 1 := by omega
    norm_num [signedResidue, H_coeff, h, hi, hs]

private theorem f_zero_right (a : ℕ) : f a 0 = -1 := by
  have hH : constantCoeff H = -1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, H_coeff]
    norm_num
  have hR : constantCoeff R = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, R_coeff]
    norm_num
  simp [f, coeff_zero_eq_constantCoeff_apply, hH, hR]

private theorem f_zero_left (a : ℕ) : f 0 a = coeff a H := by simp [f]

private theorem f_succ_succ (a b : ℕ) :
    f (a + 1) (b + 1) = f a (b + 1) + f (a + 1) b + f a b := by
  have hmul : (H * R ^ (a + 1)) * (1 - X) = (H * R ^ a) * (1 + X) := by
    rw [pow_succ, ← mul_assoc H, mul_assoc (H * R ^ a), R_mul_den]
  have he := congrArg (coeff (b + 1)) hmul
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_succ_mul_X] at he
  unfold f
  linarith

private theorem f_symm (a b : ℕ) :
    f a b + f b a = signedResidue ((a : ℤ) - (b : ℤ)) := by
  induction a generalizing b with
  | zero =>
    rw [f_zero_left, f_zero_right, Nat.cast_zero, zero_sub, signedResidue_neg,
      signedResidue_cast]
    ring
  | succ a ha =>
    induction b with
    | zero =>
      rw [f_zero_right, f_zero_left, Nat.cast_zero, sub_zero, signedResidue_cast]
      ring
    | succ b hb =>
      rw [f_succ_succ a b, f_succ_succ b a]
      calc
        _ = (f a (b + 1) + f (b + 1) a) +
            (f (a + 1) b + f b (a + 1)) + (f a b + f b a) := by ring
        _ = _ := by
          rw [ha (b + 1), hb, ha b]
          push_cast
          have hp : ((a : ℤ) + 1 - (b : ℤ)) = (a : ℤ) - b + 1 := by ring
          have hm : ((a : ℤ) - ((b : ℤ) + 1)) = (a : ℤ) - b - 1 := by ring
          have he : ((a : ℤ) + 1 - ((b : ℤ) + 1)) = (a : ℤ) - b := by ring
          rw [hp, hm, he]
          linear_combination signedResidue_neighbors ((a : ℤ) - b)

theorem reciprocal_coeff (r n : ℕ) :
    -coeff n (H * R ^ (r * n + n)) =
      OMA.SchroderTower.bulk r n + 1 - coeff (r * n) H := by
  have hn : (r + 1) * n = r * n + n := by rw [add_mul, one_mul]
  have h := f_symm ((r + 1) * n) n
  have hu : (((r + 1) * n : ℕ) : ℤ) - (n : ℤ) = (r * n : ℕ) := by
    push_cast
    ring
  rw [hu, signedResidue_cast, hn] at h
  unfold f at h
  unfold OMA.SchroderTower.bulk
  rw [hn]
  linarith

end OMA.SchroderAdapter

end

section

namespace OMA.SchroderAdapter

open PowerSeries
open scoped BigOperators
open OMA.SchroderTower (R H Rrat Hrat Rrat_eq Hrat_eq bulk H_coeff_mul_odd)

private theorem geom_inv : geom = (1 - X : Series)⁻¹ := by
  rw [← one_mul ((1 - X : Series)⁻¹)]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 geom_den

private theorem map_R : R.map (Int.castRingHom ℚ) = Rq := by
  change Rrat = Rq
  rw [Rrat_eq, Rq, geom_inv]

private theorem map_H : H.map (Int.castRingHom ℚ) = Hq := by
  change Hrat = Hq
  rw [Hrat_eq, Hq, geom_inv]

theorem integer_prefix (m n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), coeff j (registeredSeries ^ m)) =
      -coeff n (H * R ^ (m + n)) := by
  let ι := Int.castRingHom ℚ
  have hi : Function.Injective ι := Int.cast_injective
  apply hi
  calc
    ι (∑ j ∈ Finset.range (n + 1), coeff j (registeredSeries ^ m)) =
        ∑ j ∈ Finset.range (n + 1), coeff j (Sq ^ m) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← coeff_map, map_pow, registeredSeries_map]
    _ = -coeff n (Hq * Rq ^ (m + n)) := rational_prefix m n
    _ = ι (-coeff n (H * R ^ (m + n))) := by
      rw [map_neg, ← coeff_map, map_mul (PowerSeries.map ι),
        map_pow (PowerSeries.map ι), map_H, map_R]

noncomputable def registeredSequence (r n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), coeff j (registeredSeries ^ (r * n))

theorem registeredSequence_eq (r n : ℕ) :
    registeredSequence r n = bulk r n + 1 - coeff (r * n) H := by
  rw [registeredSequence, integer_prefix, reciprocal_coeff]

theorem reduce_to_bulk (r p n k : ℕ) (hp : Odd p) (hk : 1 ≤ k)
    (hbulk : (p : ℤ) ^ (3 * k) ∣ bulk r (n * p ^ k) - bulk r (n * p ^ (k - 1))) :
    (p : ℤ) ^ (3 * k) ∣ registeredSequence r (n * p ^ k) -
      registeredSequence r (n * p ^ (k - 1)) := by
  have hN : r * (n * p ^ k) = p * (r * (n * p ^ (k - 1))) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  rw [registeredSequence_eq, registeredSequence_eq, hN,
    H_coeff_mul_odd hp]
  convert hbulk using 1
  ring

/-- Integer congruence needed by the exact registration at multiplier `r`. -/
def BulkTower (r : ℕ) : Prop :=
  ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
    (p : ℤ) ^ (3 * k) ∣ bulk r (n * p ^ k) - bulk r (n * p ^ (k - 1))

end OMA.SchroderAdapter

end

section

namespace OMA.SchroderAdapter

theorem registered090 (hbulk : BulkTower 1) :
    type_of% @OMA.S_oeis_a333090.main := by
  intro p n k hp hp5 _ hk
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  simpa only [OMA.S_oeis_a333090.a, OMA.S_oeis_a333090.S,
    OMA.S_oeis_a333090.schroeder, registeredSequence, registeredSeries, schroeder, one_mul]
    using reduce_to_bulk 1 p n k ho hk (hbulk p n k hp hp5 hk)

end OMA.SchroderAdapter

end

section

namespace OMA.SchroderTower

open PowerSeries

/-- For primes at least five, the factorial loss leaves three powers once the
Taylor degree reaches three. -/
theorem schroder_factorial_valuation_le {p d : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 3 ≤ d) :
    padicValNat p d.factorial ≤ d - 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := d) (by omega)
  have h' : 4 * padicValNat p d.factorial < d :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)) h
  omega

theorem schroder_rat_factorial_valuation_le {p d : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 3 ≤ d) :
    padicValRat p (d.factorial : ℚ) ≤ (d : ℤ) - 3 := by
  rw [padicValRat.of_nat]
  have h := schroder_factorial_valuation_le hp hp5 hd
  omega

/-- The rational valuation condition is precisely prime-power divisibility
for a coefficient known to be integral. -/
theorem int_dvd_of_rat_valuation {p e : ℕ} {z : ℤ} (hp : p.Prime)
    (h : (z : ℚ) = 0 ∨ (e : ℤ) ≤ padicValRat p (z : ℚ)) :
    (p : ℤ) ^ e ∣ z := by
  rw [padicValInt_dvd_iff_of_ne_one hp.ne_one]
  rcases h with hz | hval
  · left
    exact_mod_cast hz
  · right
    rw [padicValRat.of_int] at hval
    exact_mod_cast hval

/-- Casting the literal series commutes with all coefficient operations in bulk. -/
theorem rat_coeff_bulk_series (N j : ℕ) :
    (Hrat * Rrat ^ N).coeff j = ((H * R ^ N).coeff j : ℚ) := by
  rw [Hrat, Rrat, ← map_pow, ← map_mul, PowerSeries.coeff_map]
  rfl

/-- Read a common coefficient of two Cartier extractions and return the exact
integer divisibility needed by any of the registered Schröder statements. -/
theorem bulk_dvd_of_cartier_coeffs (r p n k : ℕ) (hp : p.Prime)
    (h : ∀ j : ℕ,
      (Hrat * Rrat ^ (p ^ k * n)).coeff (p ^ k * j) -
        (Hrat * Rrat ^ (p ^ (k - 1) * n)).coeff (p ^ (k - 1) * j) = 0 ∨
      ((3 * k : ℕ) : ℤ) ≤ padicValRat p
        ((Hrat * Rrat ^ (p ^ k * n)).coeff (p ^ k * j) -
          (Hrat * Rrat ^ (p ^ (k - 1) * n)).coeff (p ^ (k - 1) * j))) :
    (p : ℤ) ^ (3 * k) ∣ bulk r (p ^ k * n) - bulk r (p ^ (k - 1) * n) := by
  let j := (r + 1) * n
  have hj : (r + 1) * (p ^ k * n) = p ^ k * j := by
    dsimp [j]
    ac_rfl
  have hj' : (r + 1) * (p ^ (k - 1) * n) = p ^ (k - 1) * j := by
    dsimp [j]
    ac_rfl
  have hv := h j
  rw [rat_coeff_bulk_series, rat_coeff_bulk_series, ← hj, ← hj', ← Int.cast_sub] at hv
  exact int_dvd_of_rat_valuation hp hv

end OMA.SchroderTower

end

section

open Finset
open scoped BigOperators

namespace OMA.SchroderTower

variable {K : Type*} [CommRing K]

/-- Keep coefficients at multiples of the stride and divide their indices by it. -/
noncomputable def cartier (p : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun j => PowerSeries.coeff (p * j) f

@[simp] theorem coeff_cartier (p j : ℕ) (f : PowerSeries K) :
    PowerSeries.coeff j (cartier p f) = PowerSeries.coeff (p * j) f :=
  PowerSeries.coeff_mk _ _

@[simp] theorem cartier_one_stride (f : PowerSeries K) : cartier 1 f = f := by
  ext j
  simp

@[simp] theorem cartier_zero (p : ℕ) : cartier p (0 : PowerSeries K) = 0 := by
  ext j
  simp

@[simp] theorem cartier_add (p : ℕ) (f g : PowerSeries K) :
    cartier p (f + g) = cartier p f + cartier p g := by
  ext j
  simp

@[simp] theorem cartier_sub (p : ℕ) (f g : PowerSeries K) :
    cartier p (f - g) = cartier p f - cartier p g := by
  ext j
  simp

@[simp] theorem cartier_C_mul (p : ℕ) (a : K) (f : PowerSeries K) :
    cartier p (PowerSeries.C a * f) = PowerSeries.C a * cartier p f := by
  ext j
  simp only [coeff_cartier, PowerSeries.coeff_C_mul]

theorem cartier_sum {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → PowerSeries K) :
    cartier p (∑ i ∈ s, f i) = ∑ i ∈ s, cartier p (f i) := by
  ext j
  simp only [coeff_cartier, map_sum]

theorem cartier_comp (p q : ℕ) (f : PowerSeries K) :
    cartier p (cartier q f) = cartier (q * p) f := by
  ext j
  simp only [coeff_cartier, Nat.mul_assoc]

/-- Expanded factors can be pulled through Cartier extraction. -/
theorem cartier_expand_mul {p : ℕ} (hp0 : p ≠ 0) (F G : PowerSeries K) :
    cartier p (PowerSeries.expand p hp0 F * G) = F * cartier p G := by
  ext n
  rw [coeff_cartier, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_cartier]
  let S := (range (p * n + 1)).filter (fun i => p ∣ i)
  calc
    _ = ∑ i ∈ S, (PowerSeries.expand p hp0 F).coeff i * G.coeff (p * n - i) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hnot
      have hno : ¬ p ∣ i := fun h => hnot (mem_filter.mpr ⟨hi, h⟩)
      rw [PowerSeries.coeff_expand_of_not_dvd p hp0 F hno, zero_mul]
    _ = _ := by
      symm
      refine sum_nbij' (fun i => p * i) (fun i => i / p) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p ?_)), dvd_mul_right p i⟩
        exact Nat.le_of_lt_succ (mem_range.mp hi)
      · intro i hi
        obtain ⟨hi, hd⟩ := mem_filter.mp hi
        obtain ⟨j, rfl⟩ := hd
        have hle : p * j ≤ p * n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hle' : j ≤ n := Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hp0)
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)]
        exact mem_range.mpr (Nat.lt_succ_of_le hle')
      · intro i _
        exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)
      · intro i hi
        obtain ⟨j, rfl⟩ := (mem_filter.mp hi).2
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)]
      · intro i _
        rw [PowerSeries.coeff_expand_mul, ← Nat.mul_sub_left_distrib]

/-- The rational logarithm left after removing indices divisible by p. -/
noncomputable def logDefect (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if Odd j ∧ ¬ p ∣ j then 2 / (j : ℚ) else 0

@[simp] theorem coeff_logDefect (p j : ℕ) :
    (logDefect p).coeff j = if Odd j ∧ ¬ p ∣ j then 2 / (j : ℚ) else 0 :=
  PowerSeries.coeff_mk _ _

@[simp] theorem logDefect_const (p : ℕ) : (logDefect p).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logDefect]
  simp

end OMA.SchroderTower

end

section

open scoped BigOperators
open Finset PowerSeries

namespace OMA.SchroderTower

/-- The rational p-adic filtration, with zero in every level. -/
def ValGE (p : ℕ) (e : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ e ≤ padicValRat p q

def SeriesValGE (p : ℕ) (e : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∀ j, ValGE p e (coeff j f)

variable {p : ℕ}

namespace ValGE

theorem zero (e : ℤ) : ValGE p e 0 := Or.inl rfl

theorem mono {e f : ℤ} {a : ℚ} (ha : ValGE p f a) (hef : e ≤ f) : ValGE p e a :=
  ha.imp id (hef.trans ·)

theorem neg {e : ℤ} {a : ℚ} (ha : ValGE p e a) : ValGE p e (-a) := by
  rcases ha with rfl | ha
  · simp [ValGE]
  · exact Or.inr (by simpa using ha)

variable [Fact p.Prime]

theorem add {e : ℤ} {a b : ℚ} (ha : ValGE p e a) (hb : ValGE p e b) :
    ValGE p e (a + b) := by
  by_cases ha0 : a = 0
  · simpa only [ha0, zero_add] using hb
  by_cases hb0 : b = 0
  · simpa only [hb0, add_zero] using ha
  by_cases h : a + b = 0
  · exact Or.inl h
  exact Or.inr ((le_min (ha.resolve_left ha0) (hb.resolve_left hb0)).trans
    (padicValRat.min_le_padicValRat_add h))

theorem sub {e : ℤ} {a b : ℚ} (ha : ValGE p e a) (hb : ValGE p e b) :
    ValGE p e (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem mul {e f : ℤ} {a b : ℚ} (ha : ValGE p e a) (hb : ValGE p f b) :
    ValGE p (e + f) (a * b) := by
  by_cases h : a * b = 0
  · exact Or.inl h
  have ha0 : a ≠ 0 := fun h' => h (by simp [h'])
  have hb0 : b ≠ 0 := fun h' => h (by simp [h'])
  right
  rw [padicValRat.mul ha0 hb0]
  exact add_le_add (ha.resolve_left ha0) (hb.resolve_left hb0)

omit [Fact p.Prime] in
theorem integral_int (a : ℤ) : ValGE p 0 (a : ℚ) := by
  right
  rw [padicValRat.of_int, padicValInt]
  positivity

omit [Fact p.Prime] in
theorem integral_nat (a : ℕ) : ValGE p 0 (a : ℚ) := by
  right
  exact zero_le_padicValRat_of_nat a

theorem p_pow (k : ℕ) : ValGE p (k : ℤ) ((p : ℚ) ^ k) := by
  right
  simp [padicValRat.self (Fact.out : p.Prime).one_lt]

theorem of_dvd_int {k : ℕ} {a : ℤ} (h : (p : ℤ) ^ k ∣ a) : ValGE p (k : ℤ) (a : ℚ) := by
  obtain ⟨z, rfl⟩ := h
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, add_zero] using
    (p_pow (p := p) k).mul (integral_int (p := p) z)

theorem of_dvd_nat {k a : ℕ} (h : p ^ k ∣ a) : ValGE p (k : ℤ) (a : ℚ) := by
  obtain ⟨z, rfl⟩ := h
  simpa only [Nat.cast_mul, Nat.cast_pow, add_zero] using
    (p_pow (p := p) k).mul (integral_nat (p := p) z)

theorem unit_inv_int {a : ℤ} (ha : ¬(p : ℤ) ∣ a) : ValGE p 0 (a : ℚ)⁻¹ := by
  right
  simp [padicValInt.eq_zero_of_not_dvd ha]

theorem unit_inv_nat {a : ℕ} (ha : ¬p ∣ a) : ValGE p 0 (a : ℚ)⁻¹ := by
  right
  simp [padicValNat.eq_zero_of_not_dvd ha]

theorem pow {a : ℚ} (ha : ValGE p 0 a) (d : ℕ) : ValGE p 0 (a ^ d) := by
  induction d with
  | zero => simp [ValGE]
  | succ d ih => simpa [pow_succ] using ih.mul ha

theorem sum {α : Type*} {e : ℤ} (s : Finset α) (f : α → ℚ)
    (h : ∀ a ∈ s, ValGE p e (f a)) : ValGE p e (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (p := p) e
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih (fun b hb => h b (mem_insert_of_mem hb)))

theorem sum_sub {α : Type*} {e : ℤ} (s : Finset α) (f g : α → ℚ)
    (h : ∀ a ∈ s, ValGE p e (f a - g a)) :
    ValGE p e ((∑ a ∈ s, f a) - ∑ a ∈ s, g a) := by
  rw [← Finset.sum_sub_distrib]
  exact sum s _ h

theorem sub_pow {e : ℤ} {a b : ℚ} (ha : ValGE p 0 a) (hb : ValGE p 0 b)
    (hab : ValGE p e (a - b)) (d : ℕ) : ValGE p e (a ^ d - b ^ d) := by
  induction d with
  | zero => simpa using zero (p := p) e
  | succ d ih =>
    have h₁ : ValGE p e (a * (a ^ d - b ^ d)) := by simpa using ha.mul ih
    have h₂ : ValGE p e ((a - b) * b ^ d) := by simpa using hab.mul (hb.pow d)
    convert h₁.add h₂ using 1
    ring

theorem inv_sub_inv {e : ℤ} {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hai : ValGE p 0 a⁻¹) (hbi : ValGE p 0 b⁻¹)
    (h : ValGE p e (b - a)) : ValGE p e (a⁻¹ - b⁻¹) := by
  have hs : ValGE p e ((b - a) * a⁻¹ * b⁻¹) := by simpa using (h.mul hai).mul hbi
  convert hs using 1
  field_simp [ha, hb]

theorem cancel_unit {e : ℤ} {a b : ℚ} (ha : a ≠ 0) (hai : ValGE p 0 a⁻¹)
    (h : ValGE p e (a * b)) : ValGE p e b := by
  have hh : ValGE p e (a⁻¹ * (a * b)) := by simpa using hai.mul h
  simpa [← mul_assoc, ha] using hh

end ValGE

variable [Fact p.Prime]

namespace SeriesValGE

theorem add {e : ℤ} {a b : PowerSeries ℚ} (ha : SeriesValGE p e a) (hb : SeriesValGE p e b) :
    SeriesValGE p e (a + b) := by
  intro j
  simpa using (ha j).add (hb j)

theorem sub {e : ℤ} {a b : PowerSeries ℚ} (ha : SeriesValGE p e a) (hb : SeriesValGE p e b) :
    SeriesValGE p e (a - b) := by
  intro j
  simpa using (ha j).sub (hb j)

theorem mul {e f : ℤ} {a b : PowerSeries ℚ} (ha : SeriesValGE p e a) (hb : SeriesValGE p f b) :
    SeriesValGE p (e + f) (a * b) := by
  intro j
  rw [PowerSeries.coeff_mul]
  exact ValGE.sum _ _ (fun i _ => (ha i.1).mul (hb i.2))

end SeriesValGE
end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open PowerSeries

theorem bulk_dvd_of_cartier_valuation (r p n k : ℕ) (hp : p.Prime)
    (h : SeriesValGE p (3 * (k : ℤ))
      (cartier (p ^ k) (Hrat * Rrat ^ (p ^ k * n)) -
        cartier (p ^ (k - 1)) (Hrat * Rrat ^ (p ^ (k - 1) * n)))) :
    (p : ℤ) ^ (3 * k) ∣ bulk r (p ^ k * n) - bulk r (p ^ (k - 1) * n) := by
  apply bulk_dvd_of_cartier_coeffs r p n k hp
  intro j
  simpa only [ValGE, map_sub, coeff_cartier, Nat.cast_mul, Nat.cast_ofNat] using h j

/-- Remove the common invertible normalizing factor without changing the
valuation lower bound of the coefficientwise difference. -/
theorem remove_bulk_normalization {p n : ℕ} [Fact p.Prime] {e : ℤ}
    {a b : PowerSeries ℚ}
    (h : SeriesValGE p e ((Rrat ^ n)⁻¹ * a - (Rrat ^ n)⁻¹ * b)) :
    SeriesValGE p e (a - b) := by
  have hR : SeriesValGE p 0 (Rrat ^ n) := by
    intro j
    rw [Rrat, ← map_pow, PowerSeries.coeff_map]
    exact ValGE.integral_int _
  have h' := hR.mul h
  have hunit : Rrat ^ n * (Rrat ^ n)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simpa only [zero_add, mul_sub, ← mul_assoc, hunit, one_mul] using h'

end OMA.SchroderTower

end

section

open PowerSeries Finset
open scoped PowerSeries BigOperators

namespace OMA.SchroderTower

private abbrev QSeriesSchroderScalar := PowerSeries ℚ

private theorem diagonal_of_derivative (F G : QSeriesSchroderScalar)
    (hF : constantCoeff F = 1)
    (hkey : G * (F - X) = -(F - X * derivative ℚ F)) (n : ℕ) :
    coeff n (G * F ^ n) = -1 := by
  have hunit : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F (by simp [hF])
  let W : QSeriesSchroderScalar := 1 - X * derivative ℚ F * F⁻¹
  let U : QSeriesSchroderScalar := X * F⁻¹
  have hku : G * (1 - U) = -W := by
    have h := congrArg (fun f : QSeriesSchroderScalar => f * F⁻¹) hkey
    change (G * (F - X)) * F⁻¹ = -(F - X * derivative ℚ F) * F⁻¹ at h
    rw [mul_assoc, sub_mul, hunit, neg_mul, sub_mul, hunit] at h
    exact h
  have hpow (j : ℕ) (hj : j ≤ n) :
      F ^ n * (F⁻¹) ^ j = F ^ (n - j) := by
    calc
      _ = F ^ (n - j) * (F * F⁻¹) ^ j := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      _ = _ := by rw [hunit, one_pow, mul_one]
  have hdiag (d : ℕ) (hd : 0 < d) : coeff d (F ^ d * W) = 0 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hpow' : F ^ (b + 1) * F⁻¹ = F ^ b := by
      rw [pow_succ, mul_assoc, hunit, mul_one]
    have hder : derivative ℚ (F ^ (b + 1)) =
        C (b + 1 : ℚ) * (F ^ (b + 1) * F⁻¹) * derivative ℚ F := by
      rw [hpow', derivative_pow, Nat.add_sub_cancel]
      congr 1
      rw [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    have hident :
        C (b + 1 : ℚ) * (F ^ (b + 1) * W) =
          C (b + 1 : ℚ) * F ^ (b + 1) - derivative ℚ (F ^ (b + 1)) * X ^ 1 := by
      rw [hder, pow_one]
      dsimp only [W]
      ring
    have h := congrArg (coeff (b + 1)) hident
    change coeff (b + 1) _ = coeff (b + 1) _ at h
    rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_mul_X_pow, coeff_derivative] at h
    have hz : (b + 1 : ℚ) * coeff (b + 1) (F ^ (b + 1) * W) = 0 := by
      linarith
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hterm (j : ℕ) (hj : j ≤ n) :
      coeff n (F ^ n * (W * U ^ j)) = if j = n then 1 else 0 := by
    have hshape : F ^ n * (W * U ^ j) = (F ^ n * (F⁻¹) ^ j) * W * X ^ j := by
      dsimp only [U]
      rw [mul_pow]
      ring
    rw [hshape, hpow j hj, coeff_mul_X_pow', if_pos hj]
    by_cases he : j = n
    · simp [he, W, coeff_zero_eq_constantCoeff_apply]
    · rw [if_neg he]
      exact hdiag _ (by omega)
  have htail : coeff n (F ^ n * (G * U ^ (n + 1))) = 0 := by
    have hshape : F ^ n * (G * U ^ (n + 1)) =
        (F ^ n * G * (F⁻¹) ^ (n + 1)) * X ^ (n + 1) := by
      dsimp only [U]
      rw [mul_pow]
      ring
    rw [hshape, coeff_mul_X_pow', if_neg (by omega)]
  have hgeom : G * (1 - U ^ (n + 1)) =
      -(W * ∑ j ∈ range (n + 1), U ^ j) := by
    have hg : (1 - U) * (∑ j ∈ range (n + 1), U ^ j) = 1 - U ^ (n + 1) := by
      simpa only [mul_comm] using geom_sum_mul_neg U (n + 1)
    rw [← hg, ← mul_assoc, hku, neg_mul]
  calc
    coeff n (G * F ^ n) = coeff n (F ^ n * (G * (1 - U ^ (n + 1)))) := by
      rw [mul_sub, mul_one, mul_sub, map_sub, htail, sub_zero, mul_comm]
    _ = -(∑ j ∈ range (n + 1), coeff n (F ^ n * (W * U ^ j))) := by
      rw [hgeom, mul_neg, map_neg, mul_sum, mul_sum, map_sum]
    _ = -1 := by
      congr 1
      rw [sum_congr rfl (fun j hj => hterm j (Nat.le_of_lt_succ (mem_range.mp hj)))]
      simp

theorem derivative_Rrat_mul :
    derivative ℚ Rrat * (1 - X) ^ 2 = (2 : QSeriesSchroderScalar) := by
  let a : QSeriesSchroderScalar := 1 - X
  have ha := PowerSeries.inv_mul_cancel a (by simp [a])
  change derivative ℚ Rrat * a ^ 2 = 2
  rw [Rrat_eq]
  change derivative ℚ ((1 + X) * a⁻¹) * a ^ 2 = 2
  have hda : derivative ℚ a = -1 := by
    simp [a]
  simp only [Derivation.leibniz, smul_eq_mul, derivative_inv', hda,
    map_add, PowerSeries.derivative_one, derivative_X, zero_add, mul_neg]
  calc
    _ = (1 + X) * (a⁻¹ * a) ^ 2 + a * (a⁻¹ * a) := by ring
    _ = 2 := by rw [ha, one_pow, mul_one, mul_one]; dsimp [a]; ring

private theorem derivative_key :
    Hrat * (Rrat - X) = -(Rrat - X * derivative ℚ Rrat) := by
  let a : QSeriesSchroderScalar := 1 - X
  let b : QSeriesSchroderScalar := 1 + X
  let c : QSeriesSchroderScalar := 1 + X ^ 2
  have ha := PowerSeries.inv_mul_cancel a (by simp [a])
  have hc := PowerSeries.inv_mul_cancel c (by simp [c])
  have ha0 : a ≠ 0 := by
    intro h
    have hz := congrArg constantCoeff h
    simp [a] at hz
  have hr : Rrat * a = b := by rw [Rrat_eq]; change (b * a⁻¹) * a = b; rw [mul_assoc, ha, mul_one]
  have hrc : (Rrat - X) * a = c := by rw [sub_mul, hr]; dsimp [a, b, c]; ring
  have hhd : Hrat * c * a = c - 2 * a := by
    rw [Hrat_eq]
    change (a⁻¹ - 2 * c⁻¹) * c * a = _
    calc
      _ = (a⁻¹ * a) * c - 2 * (c⁻¹ * c) * a := by ring
      _ = _ := by rw [ha, hc, one_mul, mul_one]
  have hder : derivative ℚ Rrat * a ^ 2 = 2 := derivative_Rrat_mul
  apply mul_right_cancel₀ (pow_ne_zero 2 ha0)
  calc
    _ = (Hrat * ((Rrat - X) * a)) * a := by ring
    _ = c - 2 * a := by rw [hrc, hhd]
    _ = -(Rrat - X * derivative ℚ Rrat) * a ^ 2 := by
      rw [neg_mul, sub_mul, mul_assoc X, hder, pow_two, ← mul_assoc Rrat, hr]
      dsimp [a, b, c]
      ring

theorem coeff_scalar (n : ℕ) : coeff n (Hrat * Rrat ^ n) = -1 :=
  diagonal_of_derivative Rrat Hrat Rrat_const derivative_key n

end OMA.SchroderTower

end

section

open PowerSeries Finset
open scoped PowerSeries BigOperators

namespace OMA.SchroderTower

private abbrev AnalyticSeries := PowerSeries ℚ

/-- Substitute a series with zero constant coefficient into the formal exponential. -/
noncomputable def expAt (f : AnalyticSeries) : AnalyticSeries := (PowerSeries.exp ℚ).subst f

theorem coeff_expAt {f : AnalyticSeries} (hf : constantCoeff f = 0) (j N : ℕ) (hN : j ≤ N) :
    coeff j (expAt f) = ∑ d ∈ range (N + 1), (1 / (d.factorial : ℚ)) * coeff j (f ^ d) := by
  rw [expAt, coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  have hexp (d : ℕ) : coeff d (PowerSeries.exp ℚ) = 1 / (d.factorial : ℚ) := by simp
  simp only [hexp, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  apply mem_range.mpr
  by_contra! h
  apply hd
  change (1 / (d.factorial : ℚ)) * coeff j (f ^ d) = 0
  rw [coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast (show j < d by omega))
    (le_order_pow_of_constantCoeff_eq_zero d hf)), mul_zero]

theorem expAt_const {f : AnalyticSeries} (hf : constantCoeff f = 0) :
    constantCoeff (expAt f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expAt hf 0 0 le_rfl]
  simp

theorem expAt_derivative {f : AnalyticSeries} (hf : constantCoeff f = 0) :
    derivative ℚ (expAt f) = expAt f * derivative ℚ f := by
  rw [expAt, derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

private theorem eq_of_same_log_derivative {F G A : AnalyticSeries}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1)
    (hDF : derivative ℚ F = F * A) (hDG : derivative ℚ G = G * A) : F = G := by
  have hunit := PowerSeries.inv_mul_cancel G (by simp [hG])
  have hprod : F * G⁻¹ = 1 := by
    apply derivative.ext
    · rw [PowerSeries.derivative_one, Derivation.leibniz, derivative_inv', hDF, hDG]
      simp only [smul_eq_mul]
      calc
        _ = (F * G⁻¹ * A) * (1 - G⁻¹ * G) := by ring
        _ = 0 := by rw [hunit, sub_self, mul_zero]
    · rw [map_mul, constantCoeff_inv, hF, hG]
      simp
  calc
    F = F * (G⁻¹ * G) := by rw [hunit, mul_one]
    _ = G := by rw [← mul_assoc, hprod, one_mul]

theorem expAt_add {f g : AnalyticSeries} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    expAt (f + g) = expAt f * expAt g := by
  have hab : constantCoeff (f + g) = 0 := by simp [hf, hg]
  apply eq_of_same_log_derivative (A := derivative ℚ f + derivative ℚ g)
  · exact expAt_const hab
  · rw [map_mul, expAt_const hf, expAt_const hg, mul_one]
  · rw [expAt_derivative hab, map_add]
  · rw [Derivation.leibniz, expAt_derivative hf, expAt_derivative hg]
    simp only [smul_eq_mul]
    ring

theorem expAt_expand (p : ℕ) (hp : p ≠ 0) {f : AnalyticSeries} (hf : constantCoeff f = 0) :
    expAt (PowerSeries.expand p hp f) = PowerSeries.expand p hp (expAt f) :=
  (PowerSeries.expand_subst p hp (HasSubst.of_constantCoeff_zero' hf) (PowerSeries.exp ℚ)).symm

/-- The odd logarithm log((1+X)/(1-X)). -/
noncomputable def oddLog : AnalyticSeries :=
  PowerSeries.mk fun j => if Odd j then 2 / (j : ℚ) else 0

@[simp] theorem oddLog_const : constantCoeff oddLog = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [oddLog]

private theorem coeff_oddLog_derivative (j : ℕ) :
    coeff j (derivative ℚ oddLog) = if Even j then 2 else 0 := by
  rw [coeff_derivative]
  simp only [oddLog, coeff_mk]
  have h : Odd (j + 1) ↔ Even j := by
    rw [Nat.odd_iff, Nat.even_iff]
    omega
  simp only [h, Nat.cast_add, Nat.cast_one]
  split_ifs with hj
  · have hj' : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ (by simpa using hj')
  · rw [zero_mul]

private theorem oddLog_derivative_mul :
    derivative ℚ oddLog * (1 - X ^ 2) = C (2 : ℚ) := by
  ext j
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_oddLog_derivative, coeff_C]
  by_cases h : j < 2
  · interval_cases j <;> norm_num
  · have h2 : 2 ≤ j := Nat.le_of_not_lt h
    have h0 : j ≠ 0 := by omega
    have he : Even (j - 2) ↔ Even j := by
      rw [Nat.even_iff, Nat.even_iff]
      omega
    simp only [if_pos h2, coeff_oddLog_derivative, he, sub_self]
    simp [h0]

theorem oddLog_derivative_Rrat :
    derivative ℚ oddLog * Rrat = derivative ℚ Rrat := by
  let a : AnalyticSeries := 1 - X
  have ha : a ≠ 0 := by
    intro he
    have hz := congrArg constantCoeff he
    simp [a] at hz
  have hra : Rrat * a = 1 + X := by
    rw [Rrat_eq]
    change (1 + X) * a⁻¹ * a = _
    rw [mul_assoc, PowerSeries.inv_mul_cancel a (by simp [a]), mul_one]
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  calc
    _ = derivative ℚ oddLog * ((Rrat * a) * a) := by ring
    _ = derivative ℚ oddLog * (1 - X ^ 2) := by rw [hra]; dsimp [a]; ring
    _ = 2 := oddLog_derivative_mul.trans
      (by simpa only [Nat.cast_ofNat] using map_natCast (PowerSeries.C (R := ℚ)) 2)
    _ = _ := derivative_Rrat_mul.symm

theorem expAt_n_oddLog (n : ℕ) : expAt (C (n : ℚ) * oddLog) = Rrat ^ n := by
  have harg : constantCoeff (C (n : ℚ) * oddLog) = 0 := by simp
  have hdc : derivative ℚ (C (n : ℚ) * oddLog) =
      C (n : ℚ) * derivative ℚ oddLog := by
    simp only [Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero, add_zero]
  apply eq_of_same_log_derivative (A := C (n : ℚ) * derivative ℚ oddLog)
  · exact expAt_const harg
  · simp [Rrat_const]
  · rw [expAt_derivative harg, hdc]
  · cases n with
    | zero => simp
    | succ n =>
      rw [derivative_pow, Nat.succ_sub_one, ← oddLog_derivative_Rrat, pow_succ]
      simp only [map_natCast]
      ring

theorem logDefect_p_mul {p : ℕ} (hp : Odd p) (hp0 : p ≠ 0) :
    C (p : ℚ) * logDefect p = C (p : ℚ) * oddLog - PowerSeries.expand p hp0 oddLog := by
  ext j
  simp only [map_sub, coeff_C_mul, coeff_logDefect]
  by_cases hj : p ∣ j
  · obtain ⟨t, rfl⟩ := hj
    rw [coeff_expand_mul]
    have hodd : Odd (p * t) ↔ Odd t := by
      rw [Nat.odd_iff, Nat.odd_iff, Nat.mul_mod, Nat.odd_iff.mp hp]
      omega
    simp only [dvd_mul_right, not_true_eq_false, and_false, if_false, mul_zero,
      oddLog, coeff_mk, hodd]
    split_ifs with ht
    · have ht0 : (t : ℚ) ≠ 0 := by
        exact_mod_cast (show t ≠ 0 by rw [Nat.odd_iff] at ht; omega)
      have hp0' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
      push_cast
      field_simp; ring
    · simp
  · rw [coeff_expand_of_not_dvd p hp0 _ hj]
    simp [hj, oddLog]

end OMA.SchroderTower

end

section

open PowerSeries Finset
open scoped PowerSeries BigOperators

namespace OMA.SchroderTower

private abbrev TaylorSeries := PowerSeries ℚ

/-- The logarithm of the unit remaining after removing the p^k expansion of R. -/
noncomputable def towerLog (p : ℕ) (hp : p ≠ 0) : ℕ → TaylorSeries
  | 0 => 0
  | k + 1 => C (p : ℚ) * (towerLog p hp k +
      PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (logDefect p))

@[simp] theorem towerLog_const (p : ℕ) (hp : p ≠ 0) (k : ℕ) :
    constantCoeff (towerLog p hp k) = 0 := by
  induction k with
  | zero => simp [towerLog]
  | succ k ih => simp [towerLog, ih]

private theorem towerLog_eq (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k : ℕ) :
    towerLog p hp k = C ((p : ℚ) ^ k) * oddLog -
      PowerSeries.expand (p ^ k) (pow_ne_zero k hp) oddLog := by
  induction k with
  | zero =>
    simp [towerLog]
  | succ k ih =>
    let M := PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (R := ℚ)
    have hM (r : ℚ) : M (C r) = C r := PowerSeries.expand_C _ _ _
    have hpLog := congrArg M (logDefect_p_mul hodd hp)
    simp only [map_mul, map_sub, hM] at hpLog
    have hcomp : M (PowerSeries.expand p hp oddLog) =
        PowerSeries.expand (p ^ (k + 1)) (pow_ne_zero _ hp) oddLog := by
      simpa only [pow_succ] using
        (PowerSeries.expand_mul (p ^ k) (pow_ne_zero k hp) p hp oddLog).symm
    have hC : C ((p : ℚ) ^ (k + 1)) = C (p : ℚ) * C ((p : ℚ) ^ k) := by
      rw [pow_succ, map_mul, mul_comm]
    rw [towerLog, ih]
    change C (p : ℚ) * (C ((p : ℚ) ^ k) * oddLog - M oddLog + M (logDefect p)) = _
    rw [show C (p : ℚ) * (C ((p : ℚ) ^ k) * oddLog - M oddLog + M (logDefect p)) =
        C (p : ℚ) * (C ((p : ℚ) ^ k) * oddLog) - C (p : ℚ) * M oddLog +
          C (p : ℚ) * M (logDefect p) by ring, hpLog, hcomp, hC]
    ring

private theorem towerLog_factor (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k n : ℕ) :
    expAt (C (n : ℚ) * towerLog p hp k) *
      PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (Rrat ^ n) =
        Rrat ^ (p ^ k * n) := by
  let M := PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (R := ℚ)
  have h₁ : constantCoeff (C (n : ℚ) * towerLog p hp k) = 0 := by simp
  have h₂ : constantCoeff (C (n : ℚ) * oddLog) = 0 := by simp
  have h₃ : constantCoeff (M (C (n : ℚ) * oddLog)) = 0 := by
    simp [M]
  change expAt (C (n : ℚ) * towerLog p hp k) * M (Rrat ^ n) = _
  rw [← expAt_n_oddLog n, ← expAt_expand _ _ h₂, ← expAt_add h₁ h₃, ← expAt_n_oddLog (p ^ k * n)]
  congr 1
  rw [towerLog_eq p hp hodd, map_mul, PowerSeries.expand_C, Nat.cast_mul, Nat.cast_pow, map_mul]
  ring

noncomputable def normalized (p : ℕ) (hp : p ≠ 0) (k n : ℕ) : TaylorSeries :=
  cartier (p ^ k) (Hrat * expAt (C (n : ℚ) * towerLog p hp k))

/-- The adjacent difference with k+1 as its upper depth. -/
noncomputable def normalizedDifference (p : ℕ) (hp : p ≠ 0) (k n : ℕ) : TaylorSeries :=
  normalized p hp (k + 1) n - normalized p hp k n

theorem cartier_power_eq_normalized (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k n : ℕ) :
    cartier (p ^ k) (Hrat * Rrat ^ (p ^ k * n)) = Rrat ^ n * normalized p hp k n := by
  rw [← towerLog_factor p hp hodd k n]
  rw [show Hrat * (expAt (C (n : ℚ) * towerLog p hp k) *
      PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (Rrat ^ n)) =
        PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (Rrat ^ n) *
          (Hrat * expAt (C (n : ℚ) * towerLog p hp k)) by ring]
  exact cartier_expand_mul _ _ _

private noncomputable def rawMoment (p : ℕ) (hp : p ≠ 0) (k d : ℕ) : TaylorSeries :=
  cartier (p ^ k) (Hrat * (towerLog p hp k) ^ d)

/-- The adjacent Taylor moment, scaled by d!, with k+1 as its upper depth. -/
noncomputable def moment (p : ℕ) (hp : p ≠ 0) (k d : ℕ) : TaylorSeries :=
  rawMoment p hp (k + 1) d - rawMoment p hp k d

private theorem rawMoment_succ (p : ℕ) (hp : p ≠ 0) (k d : ℕ) :
    rawMoment p hp (k + 1) d =
      C ((p : ℚ) ^ d) * cartier p (∑ j ∈ range (d + 1),
        C (d.choose j : ℚ) * logDefect p ^ (d - j) * rawMoment p hp k j) := by
  let M := PowerSeries.expand (p ^ k) (pow_ne_zero k hp) (R := ℚ)
  unfold rawMoment
  rw [towerLog, mul_pow, ← map_pow, mul_left_comm Hrat, cartier_C_mul, pow_succ,
    ← cartier_comp p (p ^ k)]
  congr 2
  rw [add_pow, mul_sum, cartier_sum]
  refine sum_congr rfl fun j hj => ?_
  change cartier (p ^ k)
    (Hrat * (towerLog p hp k ^ j * M (logDefect p) ^ (d - j) *
      (d.choose j : TaylorSeries))) = _
  rw [show Hrat * (towerLog p hp k ^ j * M (logDefect p) ^ (d - j) *
      (d.choose j : TaylorSeries)) =
      C (d.choose j : ℚ) * (M (logDefect p ^ (d - j)) * (Hrat * towerLog p hp k ^ j)) by
    rw [map_pow, map_natCast]
    ring, cartier_C_mul, cartier_expand_mul]
  ring

theorem moment_succ (p : ℕ) (hp : p ≠ 0) (k d : ℕ) :
    moment p hp (k + 1) d =
      C ((p : ℚ) ^ d) * cartier p (∑ j ∈ range (d + 1),
        C (d.choose j : ℚ) * logDefect p ^ (d - j) * moment p hp k j) := by
  unfold moment
  rw [rawMoment_succ p hp (k + 1) d, rawMoment_succ p hp k d,
    ← mul_sub, ← cartier_sub, ← sum_sub_distrib]
  simp_rw [← mul_sub]

theorem moment_base (p : ℕ) (hp : p ≠ 0) (d : ℕ) (hd : 0 < d) :
    moment p hp 0 d = C ((p : ℚ) ^ d) * cartier p (Hrat * logDefect p ^ d) := by
  have r0 : rawMoment p hp 0 d = 0 := by
    simp [rawMoment, towerLog, zero_pow hd.ne']
  have log1 : towerLog p hp 1 = C (p : ℚ) * logDefect p := by simp [towerLog]
  rw [moment, r0, sub_zero, rawMoment, log1, mul_pow, ← map_pow,
    mul_left_comm Hrat, cartier_C_mul, pow_one]

theorem cartier_Hrat (p : ℕ) (hodd : Odd p) : cartier p Hrat = Hrat := by
  ext j
  simp only [Hrat, coeff_cartier, coeff_map, H_coeff_mul_odd hodd]

theorem moment_zero_degree (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k : ℕ) :
    moment p hp k 0 = 0 := by
  have hH (k : ℕ) : cartier (p ^ k) Hrat = Hrat := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← cartier_comp p (p ^ k), ih, cartier_Hrat p hodd]
  simp [moment, rawMoment, hH]

private theorem coeff_mul_expAt (A : TaylorSeries) {f : TaylorSeries}
    (hf : constantCoeff f = 0) (j N : ℕ) (hN : j ≤ N) :
    coeff j (A * expAt f) =
      ∑ d ∈ range (N + 1), (1 / (d.factorial : ℚ)) * coeff j (A * f ^ d) := by
  rw [coeff_mul]
  calc
    _ = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j, coeff a.1 A *
        (∑ d ∈ range (N + 1), (1 / (d.factorial : ℚ)) * coeff a.2 (f ^ d)) := by
      refine sum_congr rfl ?_
      intro a ha
      rw [coeff_expAt hf a.2 N]
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      omega
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro d _
      rw [coeff_mul, mul_sum]
      refine sum_congr rfl ?_
      intro a _
      ring

private theorem coeff_normalized (p : ℕ) (hp : p ≠ 0) (k n j N : ℕ)
    (hN : p ^ k * j ≤ N) :
    coeff j (normalized p hp k n) =
      ∑ d ∈ range (N + 1), ((n : ℚ) ^ d / (d.factorial : ℚ)) *
        coeff j (rawMoment p hp k d) := by
  have hf : constantCoeff (C (n : ℚ) * towerLog p hp k) = 0 := by simp
  rw [normalized, coeff_cartier, coeff_mul_expAt Hrat hf _ N hN]
  refine sum_congr rfl ?_
  intro d _
  rw [rawMoment, coeff_cartier, mul_pow, ← map_pow, mul_left_comm Hrat, coeff_C_mul]
  ring

theorem coeff_normalizedDifference (p : ℕ) (hp : p ≠ 0) (k n j N : ℕ)
    (hN : p ^ (k + 1) * j ≤ N) :
    coeff j (normalizedDifference p hp k n) =
      ∑ d ∈ range (N + 1), ((n : ℚ) ^ d / (d.factorial : ℚ)) *
        coeff j (moment p hp k d) := by
  have hpk : p ^ k ≤ p ^ (k + 1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_left (p ^ k) (Nat.pos_of_ne_zero hp)
  rw [normalizedDifference, map_sub, coeff_normalized _ _ _ _ _ _ hN,
    coeff_normalized _ _ _ _ _ _ ((Nat.mul_le_mul_right j hpk).trans hN), ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [moment, map_sub, mul_sub]

theorem normalized_const (p : ℕ) (hp : p ≠ 0) (k n : ℕ) :
    constantCoeff (normalized p hp k n) = constantCoeff Hrat := by
  rw [← coeff_zero_eq_constantCoeff_apply, normalized, coeff_cartier, mul_zero,
    coeff_zero_eq_constantCoeff_apply, map_mul, expAt_const (by simp), mul_one]

theorem normalizedDifference_const (p : ℕ) (hp : p ≠ 0) (k n : ℕ) :
    constantCoeff (normalizedDifference p hp k n) = 0 := by
  rw [normalizedDifference, map_sub, normalized_const, normalized_const, sub_self]

theorem normalizedDifference_scalar (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k : ℕ) :
    coeff 1 (normalizedDifference p hp k 1) = 0 := by
  let D := normalizedDifference p hp k 1
  have hser : Rrat * D =
      cartier (p ^ (k + 1)) (Hrat * Rrat ^ (p ^ (k + 1))) -
        cartier (p ^ k) (Hrat * Rrat ^ (p ^ k)) := by
    dsimp only [D, normalizedDifference]
    rw [mul_sub]
    simpa using congrArg₂ (· - ·) (cartier_power_eq_normalized p hp hodd (k + 1) 1).symm
      (cartier_power_eq_normalized p hp hodd k 1).symm
  have h := congrArg (coeff 1) hser
  have hD : coeff 0 D = 0 := by
    simpa only [D, coeff_zero_eq_constantCoeff_apply] using normalizedDifference_const p hp k 1
  have hR : coeff 0 Rrat = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, Rrat_const]
  change coeff 1 _ = coeff 1 _ at h
  simp only [map_sub, coeff_cartier, mul_one, coeff_scalar, sub_self] at h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [Finset.sum_range_succ, hD, hR, D] using h

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open Finset PowerSeries
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem val_series_constant {a : ℚ} {e : ℤ} (ha : ValGE p e a) :
    SeriesValGE p e (PowerSeries.C a) := by
  intro j
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact ha
  · exact ValGE.zero e

private theorem val_series_pow {a : PowerSeries ℚ} (ha : SeriesValGE p 0 a) (d : ℕ) :
    SeriesValGE p 0 (a ^ d) := by
  induction d with
  | zero =>
    simpa using val_series_constant (ValGE.integral_nat (p := p) 1)
  | succ d ih =>
    simpa only [pow_succ, zero_add] using ih.mul ha

omit [Fact p.Prime] in
private theorem val_series_cartier {e : ℤ} {f : PowerSeries ℚ} (h : SeriesValGE p e f)
    (l : ℕ) : SeriesValGE p e (cartier l f) := by
  intro j
  simpa only [coeff_cartier] using h (l * j)

private theorem val_series_sum {ι : Type*} {e : ℤ} (s : Finset ι)
    (f : ι → PowerSeries ℚ) (h : ∀ i ∈ s, SeriesValGE p e (f i)) :
    SeriesValGE p e (∑ i ∈ s, f i) := by
  intro j
  rw [map_sum]
  exact ValGE.sum s (fun i => (f i).coeff j) (fun i hi => h i hi j)

omit [Fact p.Prime] in
theorem val_series_H : SeriesValGE p 0 Hrat := by
  intro j
  rw [Hrat, PowerSeries.coeff_map]
  exact ValGE.integral_int _

theorem val_series_logDefect : SeriesValGE p 0 (logDefect p) := by
  intro j
  rw [coeff_logDefect]
  split_ifs with hj
  · simpa [div_eq_mul_inv] using (ValGE.integral_nat (p := p) 2).mul
      (ValGE.unit_inv_nat hj.2)
  · exact ValGE.zero 0

/-- The base Taylor moment contains an explicit factor p^d. -/
theorem moment_val_base (hp : p ≠ 0) (d : ℕ) (hd : 0 < d) :
    SeriesValGE p (d : ℤ) (moment p hp 0 d) := by
  rw [moment_base p hp d hd]
  have h := (val_series_H (p := p)).mul (val_series_pow (val_series_logDefect (p := p)) d)
  simpa only [zero_add, add_zero] using
    (val_series_constant (ValGE.p_pow (p := p) d)).mul (val_series_cartier h p)

/-- Once every previous moment is known modulo the previous cubic modulus,
the recurrence gives d extra powers in degree d. -/
theorem moment_val_succ (hp : p ≠ 0) (k d : ℕ)
    (prev : ∀ j, SeriesValGE p (3 * (k + 1 : ℕ) : ℤ) (moment p hp k j)) :
    SeriesValGE p ((3 * (k + 1 : ℕ) : ℤ) + (d : ℤ)) (moment p hp (k + 1) d) := by
  rw [moment_succ]
  have h := val_series_sum (range (d + 1))
      (fun j => PowerSeries.C (d.choose j : ℚ) * logDefect p ^ (d - j) * moment p hp k j)
      (fun j _ => by
        simpa only [zero_add] using
          ((val_series_constant (ValGE.integral_nat (p := p) (d.choose j))).mul
            (val_series_pow val_series_logDefect (d - j))).mul (prev j))
  simpa only [add_comm] using
    (val_series_constant (ValGE.p_pow (p := p) d)).mul (val_series_cartier h p)

/-- Factorial weighting loses no more than d−3 in the high degrees. -/
theorem high_factorial_term (hp5 : 5 ≤ p) {d n : ℕ} (hd : 3 ≤ d) {e : ℤ} {a : ℚ}
    (ha : ValGE p (e + (d : ℤ) - 3) a) :
    ValGE p e (((n : ℚ) ^ d / (d.factorial : ℚ)) * a) := by
  let loss := padicValRat p (d.factorial : ℚ)
  have hfinv : ValGE p (-loss) ((d.factorial : ℚ)⁻¹) :=
    Or.inr (by rw [padicValRat.inv])
  have hn := (ValGE.integral_nat (p := p) n).pow d
  have hterm := (hn.mul hfinv).mul ha
  have hle := schroder_rat_factorial_valuation_le (Fact.out : p.Prime) hp5 hd
  have hgoal : e ≤ 0 + -loss + (e + (d : ℤ) - 3) := by
    dsimp only [loss]
    omega
  simpa only [div_eq_mul_inv] using hterm.mono hgoal

private theorem factorial_term_one (n : ℕ) {e : ℤ} {a : ℚ} (ha : ValGE p e a) :
    ValGE p e (((n : ℚ) ^ (1 : ℕ) / ((1 : ℕ).factorial : ℚ)) * a) := by
  simpa using (ValGE.integral_nat (p := p) n).mul ha

private theorem factorial_term_two (hp5 : 5 ≤ p) (n : ℕ) {e : ℤ} {a : ℚ} (ha : ValGE p e a) :
    ValGE p e (((n : ℚ) ^ (2 : ℕ) / ((2 : ℕ).factorial : ℚ)) * a) := by
  have hndvd : ¬ p ∣ 2 := fun h => by
    have hp := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  have hi := ValGE.unit_inv_nat (p := p) hndvd
  have hn := (ValGE.integral_nat (p := p) n).pow 2
  norm_num [div_eq_mul_inv] at hi ⊢
  simpa only [zero_add] using (hn.mul hi).mul ha

/-- Once the value of the difference at a p-unit is known, the degree-two
term is forced by the bounds on every other degree. -/
theorem moment_two_of_difference_val (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p)
    (k n j : ℕ) (hndvd : ¬ p ∣ n)
    (e : ℤ) (h1 : SeriesValGE p e (moment p hp k 1))
    (hh : ∀ d : ℕ, 3 ≤ d → SeriesValGE p (e + (d : ℤ) - 3) (moment p hp k d))
    (hz : ValGE p e (coeff j (normalizedDifference p hp k n))) :
    ValGE p e (coeff j (moment p hp k 2)) := by
  let N := p ^ (k + 1) * j + 2
  let F := fun d : ℕ => ((n : ℚ) ^ d / (d.factorial : ℚ)) * coeff j (moment p hp k d)
  have hN : p ^ (k + 1) * j ≤ N := by simp [N]
  have hsum : ValGE p e (∑ d ∈ range (N + 1), F d) := by
    rw [← coeff_normalizedDifference p hp k n j N hN]
    exact hz
  have htwo : 2 ∈ range (N + 1) := by simp [N]
  have hsum' : ValGE p e (∑ d ∈ (range (N + 1)).erase 2, F d) := by
    refine ValGE.sum _ _ (fun d hd => ?_)
    have hnot := (mem_erase.mp hd).1
    rcases (show d = 0 ∨ d = 1 ∨ 3 ≤ d by omega) with rfl | rfl | hlarge
    · simpa only [F, moment_zero_degree p hp hodd, map_zero, mul_zero] using
        (ValGE.zero (p := p) e)
    · exact factorial_term_one n (h1 j)
    · exact high_factorial_term hp5 hlarge (hh d hlarge j)
  have hhalf : ValGE p e (F 2) := by
    have hsub := hsum.sub hsum'
    rw [← sum_erase_add _ _ htwo] at hsub
    simpa using hsub
  have hi := (ValGE.unit_inv_nat hndvd).pow 2
  have hmul := ((ValGE.integral_nat (p := p) 2).mul hi).mul hhalf
  have hn : n ≠ 0 := fun hn => hndvd (hn ▸ dvd_zero p)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  convert hmul using 1
  · simp
  · norm_num [F]
    field_simp [hnq]

/-- Valuation of a normalized coefficient, obtained by summing the
factorial-weighted moments through the finite coefficient bound. -/
theorem normalized_difference_coeff_val (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p)
    (k n j : ℕ) (e : ℤ) (h1 : SeriesValGE p e (moment p hp k 1))
    (h2 : ValGE p e (coeff j (moment p hp k 2)))
    (hh : ∀ d : ℕ, 3 ≤ d → SeriesValGE p (e + (d : ℤ) - 3) (moment p hp k d)) :
    ValGE p e (coeff j (normalizedDifference p hp k n)) := by
  rw [coeff_normalizedDifference p hp k n j (p ^ (k + 1) * j) le_rfl]
  refine ValGE.sum _ _ (fun d _ => ?_)
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | rfl | hlarge
  · simpa only [moment_zero_degree p hp hodd, map_zero, mul_zero] using
      (ValGE.zero (p := p) e)
  · exact factorial_term_one n (h1 j)
  · exact factorial_term_two hp5 n h2
  · exact high_factorial_term hp5 hlarge (hh d hlarge j)

theorem normalized_difference_val (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p)
    (k n : ℕ) (e : ℤ) (h1 : SeriesValGE p e (moment p hp k 1))
    (h2 : SeriesValGE p e (moment p hp k 2))
    (hh : ∀ d : ℕ, 3 ≤ d → SeriesValGE p (e + (d : ℤ) - 3) (moment p hp k d)) :
    SeriesValGE p e (normalizedDifference p hp k n) :=
  fun j => normalized_difference_coeff_val hp hodd hp5 k n j e h1 (h2 j) hh

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open Finset PowerSeries
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem exact_difference_diagonal (hp : p ≠ 0) (hodd : Odd p) (k n : ℕ) :
    coeff n (Rrat ^ n * normalizedDifference p hp k n) = 0 := by
  have hprod :
      Rrat ^ n * normalizedDifference p hp k n =
        cartier (p ^ (k + 1)) (Hrat * Rrat ^ (p ^ (k + 1) * n)) -
          cartier (p ^ k) (Hrat * Rrat ^ (p ^ k * n)) := by
    rw [normalizedDifference, mul_sub, ← cartier_power_eq_normalized p hp hodd (k + 1) n,
      ← cartier_power_eq_normalized p hp hodd k n]
  rw [hprod, map_sub, coeff_cartier, coeff_cartier, coeff_scalar, coeff_scalar, sub_self]

omit [Fact p.Prime] in
private theorem Rrat_pow_coeff_integral (n j : ℕ) : ValGE p 0 (coeff j (Rrat ^ n)) := by
  rw [Rrat, ← map_pow, PowerSeries.coeff_map]
  exact ValGE.integral_int _

/-- The exact diagonal identities at the positive p-units below p determine
the same low coefficients of the quadratic Taylor moment, by triangularity. -/
theorem low_moment_two_val (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p)
    (k : ℕ) (e : ℤ) (h1 : SeriesValGE p e (moment p hp k 1))
    (hh : ∀ d : ℕ, 3 ≤ d → SeriesValGE p (e + (d : ℤ) - 3) (moment p hp k d)) :
    ∀ m : ℕ, m < p → ValGE p e (coeff m (moment p hp k 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero =>
      apply moment_two_of_difference_val hp hodd hp5 k 1 0 (Fact.out : p.Prime).not_dvd_one e h1 hh
      have hz : coeff 0 (normalizedDifference p hp k 1) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, normalizedDifference_const]
      rw [hz]
      exact ValGE.zero e
    | succ m =>
      let n := m + 1
      have hn : 0 < n := by dsimp [n]; omega
      have hndvd : ¬ p ∣ n := fun hd => Nat.not_le_of_lt hm (Nat.le_of_dvd hn hd)
      apply moment_two_of_difference_val hp hodd hp5 k n n hndvd e h1 hh
      let D := normalizedDifference p hp k n
      have hR : coeff 0 (Rrat ^ n) = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, Rrat_const, one_pow]
      let f := fun i : ℕ => coeff i (Rrat ^ n) * coeff (n - i) D
      have hexact := exact_difference_diagonal hp hodd k n
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hexact
      change (∑ i ∈ range (n + 1), f i) = 0 at hexact
      rw [Finset.sum_range_succ'] at hexact
      have htail : ValGE p e (∑ i ∈ range n, f (i + 1)) := by
        refine ValGE.sum _ _ (fun i hi => ?_)
        have hlt : n - (i + 1) < n := Nat.sub_lt hn (by omega)
        have hjp : n - (i + 1) < p := hlt.trans hm
        have hq := ih _ hlt hjp
        have hD := normalized_difference_coeff_val hp hodd hp5 k n _ e h1 hq hh
        simpa only [f, D, zero_add] using (Rrat_pow_coeff_integral (p := p) n (i + 1)).mul hD
      have hlast : f 0 = -(∑ i ∈ range n, f (i + 1)) := by linarith
      have hv : ValGE p e (f 0) := by rw [hlast]; exact htail.neg
      simpa only [f, D, Nat.sub_zero, hR, one_mul] using hv

end OMA.SchroderTower

end

section

open PowerSeries Finset
open scoped BigOperators

namespace OMA.SchroderTower

private abbrev QSeriesSchroderQuadraticFormula := PowerSeries ℚ

/-- The scaled quadratic contribution from one nonzero valuation of the second index. -/
noncomputable def mixed (p k i : ℕ) : QSeriesSchroderQuadraticFormula :=
  C (2 / (p : ℚ) ^ i) *
    cartier (p ^ (k - i)) (logDefect p * cartier (p ^ i) (Hrat * logDefect p))

/-- The complete quadratic coefficient after the initial factor p^(2k) is removed. -/
noncomputable def quadratic (p k : ℕ) : QSeriesSchroderQuadraticFormula :=
  cartier (p ^ k) (Hrat * logDefect p ^ 2) + ∑ i ∈ Ico 1 k, mixed p k i

theorem moment_linear (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k : ℕ) :
    moment p hp k 1 =
      C ((p : ℚ) ^ (k + 1)) * cartier (p ^ (k + 1)) (Hrat * logDefect p) := by
  induction k with
  | zero => simpa using moment_base p hp 1 (by decide)
  | succ k ih =>
    have h : moment p hp (k + 1) 1 = C (p : ℚ) * cartier p (moment p hp k 1) := by
      simpa [Finset.sum_range_succ, moment_zero_degree p hp hodd k] using moment_succ p hp k 1
    have hC : C ((p : ℚ) ^ (k + 1 + 1)) = C (p : ℚ) * C ((p : ℚ) ^ (k + 1)) := by
      rw [pow_succ, map_mul, mul_comm]
    rw [h, ih, cartier_C_mul, cartier_comp, ← pow_succ p (k + 1), hC, mul_assoc]

private theorem mixed_shift (p k i : ℕ) (hi : i ≤ k) :
    mixed p (k + 1) i = cartier p (mixed p k i) := by
  rw [mixed, mixed, cartier_C_mul, cartier_comp,
    show k + 1 - i = (k - i) + 1 by omega, pow_succ]

private theorem quadratic_succ (p k : ℕ) (hk : 1 ≤ k) :
    quadratic p (k + 1) = cartier p (quadratic p k) + mixed p (k + 1) k := by
  rw [quadratic, Finset.sum_Ico_succ_top hk, quadratic, cartier_add,
    cartier_sum, cartier_comp, pow_succ]
  have hsum : ∑ i ∈ Ico 1 k, mixed p (k + 1) i =
      ∑ i ∈ Ico 1 k, cartier p (mixed p k i) :=
    sum_congr rfl fun i hi => mixed_shift p k i (mem_Ico.mp hi).2.le
  rw [hsum, add_assoc]

private theorem moment_two_step (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k : ℕ) :
    moment p hp (k + 1) 2 =
      C ((p : ℚ) ^ 2) *
        cartier p (C (2 : ℚ) * logDefect p * moment p hp k 1 + moment p hp k 2) := by
  have hC : C (2 : ℚ) = (2 : QSeriesSchroderQuadraticFormula) := by
    simpa only [Nat.cast_ofNat] using map_natCast (PowerSeries.C (R := ℚ)) 2
  simpa [Finset.sum_range_succ, moment_zero_degree p hp hodd k, hC]
    using moment_succ p hp k 2

theorem moment_quadratic (p : ℕ) (hp : p ≠ 0) (hodd : Odd p) (k : ℕ) :
    moment p hp k 2 = C ((p : ℚ) ^ (2 * (k + 1))) * quadratic p (k + 1) := by
  induction k with
  | zero => simpa [quadratic] using moment_base p hp 2 (by decide)
  | succ k ih =>
    rw [moment_two_step p hp hodd, moment_linear p hp hodd, ih,
      quadratic_succ p (k + 1) (by omega), mixed]
    rw [show k + 1 + 1 - (k + 1) = 1 by omega, pow_one]
    let L := cartier (p ^ (k + 1)) (Hrat * logDefect p)
    let Q := quadratic p (k + 1)
    have hpc : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    have hsplit : C (2 : ℚ) * logDefect p * (C ((p : ℚ) ^ (k + 1)) * L) =
        C (2 * (p : ℚ) ^ (k + 1)) * (logDefect p * L) := by
      rw [map_mul]
      ring
    change C ((p : ℚ) ^ 2) * cartier p
      (C (2 : ℚ) * logDefect p * (C ((p : ℚ) ^ (k + 1)) * L) +
        C ((p : ℚ) ^ (2 * (k + 1))) * Q) =
      C ((p : ℚ) ^ (2 * (k + 1 + 1))) *
        (cartier p Q + C (2 / (p : ℚ) ^ (k + 1)) * cartier p (logDefect p * L))
    rw [hsplit, cartier_add, cartier_C_mul, cartier_C_mul]
    have hA : (p : ℚ) ^ (2 * (k + 1 + 1)) =
        (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1 + 1) = 2 + 2 * (k + 1) by omega, pow_add]
    have hB : (p : ℚ) ^ (2 * (k + 1)) * (2 / (p : ℚ) ^ (k + 1)) =
        2 * (p : ℚ) ^ (k + 1) := by
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
      field_simp
    have hCA : C ((p : ℚ) ^ (2 * (k + 1 + 1))) =
        C ((p : ℚ) ^ 2) * C ((p : ℚ) ^ (2 * (k + 1))) := by rw [hA, map_mul]
    have hCB : C ((p : ℚ) ^ (2 * (k + 1))) * C (2 / (p : ℚ) ^ (k + 1)) =
        C (2 * (p : ℚ) ^ (k + 1)) := by rw [← map_mul, hB]
    rw [hCA, ← hCB]
    ring

end OMA.SchroderTower

end

section

open Finset
open scoped BigOperators

namespace OMA.SchroderTower

variable {p : ℕ} [Fact p.Prime]

def unitInvTerm (p d j : ℕ) : ℚ :=
  if p ∣ j then 0 else ((j : ℚ)⁻¹) ^ d

def unitInvSum (p K d : ℕ) : ℚ :=
  ∑ j ∈ range K, unitInvTerm p d j

def oddUnits (p K : ℕ) : Finset ℕ :=
  (range K).filter (fun j => Odd j ∧ ¬p ∣ j)

def oddInvSum (p K d : ℕ) : ℚ :=
  ∑ j ∈ oddUnits p K, ((j : ℚ)⁻¹) ^ d

omit [Fact p.Prime] in
theorem mem_oddUnits {K j : ℕ} :
    j ∈ oddUnits p K ↔ j < K ∧ Odd j ∧ ¬p ∣ j := by
  simp [oddUnits]

theorem unitInvTerm_integral (d j : ℕ) : ValGE p 0 (unitInvTerm p d j) := by
  by_cases hj : p ∣ j
  · simpa [unitInvTerm, hj] using ValGE.zero (p := p) 0
  · simpa [unitInvTerm, hj] using (ValGE.unit_inv_nat hj).pow d

theorem unitInvTerm_congr {k a b : ℕ} (hk : 0 < k) (hab : a ≡ b [MOD p ^ k]) (d : ℕ) :
    ValGE p (k : ℤ) (unitInvTerm p d a - unitInvTerm p d b) := by
  have hd := hab.dvd_iff (dvd_pow_self p hk.ne')
  by_cases ha : p ∣ a
  · simpa [unitInvTerm, ha, hd.mp ha] using ValGE.zero (p := p) (k : ℤ)
  · have hb : ¬p ∣ b := fun h => ha (hd.mpr h)
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (fun h : a = 0 => ha (by simp [h]))
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun h : b = 0 => hb (by simp [h]))
    have hdiv : (p : ℤ) ^ k ∣ (b : ℤ) - (a : ℤ) := by simpa using hab.dvd
    have hdiff : ValGE p (k : ℤ) ((b : ℚ) - (a : ℚ)) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using ValGE.of_dvd_int hdiv
    have hai := ValGE.unit_inv_nat ha
    have hbi := ValGE.unit_inv_nat hb
    simpa [unitInvTerm, ha, hb] using hai.sub_pow hbi
      (ValGE.inv_sub_inv ha0 hb0 hai hbi hdiff) d

theorem unitInvSum_blocks {k : ℕ} (hk : 0 < k) (t d : ℕ) :
    ValGE p (k : ℤ) (unitInvSum p (p ^ k * t) d - (t : ℚ) * unitInvSum p (p ^ k) d) := by
  induction t with
  | zero => simpa [unitInvSum] using ValGE.zero (p := p) (k : ℤ)
  | succ t ih =>
    let P := p ^ k
    have hblock : ValGE p (k : ℤ)
        ((∑ j ∈ range P, unitInvTerm p d (P * t + j)) - unitInvSum p P d) := by
      unfold unitInvSum
      apply ValGE.sum_sub
      intro j _
      exact unitInvTerm_congr hk Nat.ModEq.modulus_mul_add d
    change ValGE p (k : ℤ) (unitInvSum p (P * (t + 1)) d -
      ((t + 1 : ℕ) : ℚ) * unitInvSum p P d)
    rw [Nat.mul_add, mul_one, unitInvSum, sum_range_add, Nat.cast_add, Nat.cast_one]
    change ValGE p (k : ℤ)
      (unitInvSum p (P * t) d + (∑ j ∈ range P, unitInvTerm p d (P * t + j)) -
        ((t : ℚ) + 1) * unitInvSum p P d)
    convert ih.add hblock using 1
    ring

/-- Complete inverse-power sums at level k+1 have valuation at least k. -/
theorem complete_unitInvSum (k d : ℕ) :
    ValGE p (k : ℤ) (unitInvSum p (p ^ (k + 1)) d) := by
  induction k with
  | zero =>
    apply ValGE.sum
    exact fun j _ => unitInvTerm_integral d j
  | succ k ih =>
    have hd := unitInvSum_blocks (p := p) (k := k + 1) (Nat.succ_pos k) p d
    have hs : ValGE p ((k + 1 : ℕ) : ℤ) ((p : ℚ) * unitInvSum p (p ^ (k + 1)) d) := by
      simpa only [pow_one, Nat.cast_add, Nat.cast_one, add_comm] using
        (ValGE.p_pow (p := p) 1).mul ih
    simpa [pow_succ] using hd.add hs

private def doubleResid (P j : ℕ) : ℕ := if 2*j < P then 2*j else 2*j-P

private theorem doubleResid_mod (P j : ℕ) (hj : j < P) :
    doubleResid P j ≡ 2*j [MOD P] := by
  have hle : doubleResid P j ≤ 2*j := by unfold doubleResid; split <;> omega
  apply (Nat.modEq_iff_dvd' hle).mpr
  unfold doubleResid
  split
  · simp
  · have h : 2*j-(2*j-P) = P := by omega
    rw [h]

private theorem doubleResid_sum (P : ℕ) (hP : Odd P) (f : ℕ → ℚ) :
    (∑ j ∈ range P, f (doubleResid P j)) = ∑ j ∈ range P, f j := by
  have hPo := Nat.odd_iff.mp hP
  refine Finset.sum_bij (fun j _ => doubleResid P j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_range] at hj ⊢
    unfold doubleResid
    split <;> omega
  · intro a ha b hb hab
    rw [mem_range] at ha hb
    unfold doubleResid at hab
    split at hab <;> split at hab <;> omega
  · intro b hb
    rw [mem_range] at hb
    by_cases h : b % 2 = 0
    · refine ⟨b/2, mem_range.mpr (by omega), ?_⟩
      unfold doubleResid
      split <;> omega
    · refine ⟨(b+P)/2, mem_range.mpr (by omega), ?_⟩
      unfold doubleResid
      split <;> omega

/-- The complete unit reciprocal-square sum vanishes modulo p^k for p≥5. -/
theorem complete_unit_invSq (hp5 : 5 ≤ p) (k : ℕ) :
    ValGE p (k : ℤ) (unitInvSum p (p ^ k) 2) := by
  rcases k with _ | k
  · simp [unitInvSum, unitInvTerm, ValGE]
  have hk : 0 < k + 1 := Nat.succ_pos k
  have hp : p.Prime := Fact.out
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hp3 : ¬p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  let P := p ^ (k + 1)
  have hP : Odd P := (hp.odd_of_ne_two (by omega)).pow
  have heq : (∑ j ∈ range P, unitInvTerm p 2 (doubleResid P j)) =
      unitInvSum p P 2 := doubleResid_sum P hP _
  have hscale (j : ℕ) : unitInvTerm p 2 (2*j) = (1/4 : ℚ) * unitInvTerm p 2 j := by
    by_cases hj : p ∣ j
    · simp [unitInvTerm, hj, dvd_mul_of_dvd_right hj 2]
    · have hj2 := hp.not_dvd_mul hp2 hj
      simp only [unitInvTerm, if_neg hj2, if_neg hj]
      push_cast
      rw [mul_inv_rev, mul_pow]
      ring
  have hsum := ValGE.sum_sub (p := p) (e := ((k + 1 : ℕ) : ℤ)) (range P)
    (fun j => unitInvTerm p 2 (doubleResid P j))
    (fun j => unitInvTerm p 2 (2*j))
    (fun j hj => unitInvTerm_congr hk (doubleResid_mod P j (mem_range.mp hj)) 2)
  simp_rw [heq, hscale, ← mul_sum] at hsum
  have hthree : ValGE p ((k + 1 : ℕ) : ℤ) ((3 : ℚ) * unitInvSum p P 2) := by
    have hh := (ValGE.integral_nat (p := p) 4).mul hsum
    simp only [Nat.cast_ofNat, zero_add] at hh
    change ValGE p ((k + 1 : ℕ) : ℤ)
      (4 * (unitInvSum p P 2 - (1/4 : ℚ) * unitInvSum p P 2)) at hh
    convert hh using 1
    ring
  exact ValGE.cancel_unit (by norm_num) (by simpa using ValGE.unit_inv_nat hp3) hthree

theorem unit_invSq_blocks (hp5 : 5 ≤ p) {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ValGE p (k : ℤ) (unitInvSum p (p ^ k * t) 2) := by
  have h₁ := unitInvSum_blocks (p := p) hk t 2
  have h₂ := (ValGE.integral_nat (p := p) t).mul (complete_unit_invSq hp5 k)
  simp only [zero_add] at h₂
  simpa using h₁.add h₂

end OMA.SchroderTower

end

section

open Finset
open scoped BigOperators

namespace OMA.SchroderTower

variable {p : ℕ} [Fact p.Prime]

private def unitIndices (p K : ℕ) : Finset ℕ := (range K).filter (fun j => ¬p ∣ j)

private def evenUnits (p K : ℕ) : Finset ℕ :=
  (unitIndices p K).filter (fun j => ¬ Odd j)

omit [Fact p.Prime] in
private theorem mem_unitIndices {K j : ℕ} :
    j ∈ unitIndices p K ↔ j < K ∧ ¬p ∣ j := by
  simp [unitIndices]

omit [Fact p.Prime] in
private theorem mem_evenUnits {K j : ℕ} :
    j ∈ evenUnits p K ↔ j < K ∧ ¬ Odd j ∧ ¬p ∣ j := by
  simp [evenUnits, mem_unitIndices, and_assoc, and_comm]

private theorem unitInvSum_eq (p K d : ℕ) :
    unitInvSum p K d = ∑ j ∈ unitIndices p K, ((j : ℚ)⁻¹) ^ d := by
  classical
  unfold unitInvSum unitIndices
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro j _
  by_cases hj : p ∣ j <;> simp [unitInvTerm, hj]

private theorem odd_even_split (p K d : ℕ) :
    oddInvSum p K d + (∑ j ∈ evenUnits p K, ((j : ℚ)⁻¹) ^ d) = unitInvSum p K d := by
  have ho : (unitIndices p K).filter Odd = oddUnits p K := by
    ext j
    simp only [mem_filter, mem_unitIndices, mem_oddUnits]
    constructor
    · rintro ⟨⟨hlt, hu⟩, ho⟩
      exact ⟨hlt, ho, hu⟩
    · rintro ⟨hlt, ho, hu⟩
      exact ⟨⟨hlt, hu⟩, ho⟩
  unfold oddInvSum evenUnits
  rw [← ho, unitInvSum_eq]
  exact sum_filter_add_sum_filter_not _ _ _

omit [Fact p.Prime] in
theorem reflect_unit {K j : ℕ} (hK : p ∣ K) (hj : j ≤ K) (hu : ¬p ∣ j) :
    ¬p ∣ K-j := by
  intro h
  exact hu (by simpa only [show K - (K-j) = j by omega] using Nat.dvd_sub hK h)

theorem reflect_inv_add {k K j : ℕ} (hk : 0 < k) (hK : p^k ∣ K)
    (hj : j < K) (hu : ¬p ∣ j) :
    ValGE p (k : ℤ) ((j : ℚ)⁻¹ + ((K-j : ℕ) : ℚ)⁻¹) := by
  have hj0 : (j : ℚ) ≠ 0 := by
    exact_mod_cast (fun h : j = 0 => hu (by simp [h]))
  have hb0 : ((K-j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb := reflect_unit ((dvd_pow_self p hk.ne').trans hK) hj.le hu
  have hc : ValGE p (k : ℤ) (((K-j : ℕ) : ℚ) - (-(j : ℚ))) := by
    rw [Nat.cast_sub hj.le]
    simpa using ValGE.of_dvd_nat hK
  have hni : ValGE p 0 (-(j : ℚ))⁻¹ := by simpa using (ValGE.unit_inv_nat hu).neg
  have h := ValGE.inv_sub_inv (neg_ne_zero.mpr hj0) hb0 hni (ValGE.unit_inv_nat hb) hc
  simpa [sub_eq_add_neg, neg_add, add_comm] using h.neg

theorem reflect_sq_congr {k K j : ℕ} (hk : 0 < k) (hK : p^k ∣ K)
    (hj : j < K) (hu : ¬p ∣ j) :
    ValGE p (k : ℤ) ((((K-j : ℕ) : ℚ)⁻¹) ^ 2 - ((j : ℚ)⁻¹) ^ 2) := by
  have ha := ValGE.unit_inv_nat hu
  have hb := ValGE.unit_inv_nat (reflect_unit ((dvd_pow_self p hk.ne').trans hK) hj.le hu)
  have hc : ValGE p (k : ℤ) ((((K-j : ℕ) : ℚ)⁻¹) - (-(j : ℚ)⁻¹)) := by
    simpa [add_comm] using reflect_inv_add hk hK hj hu
  simpa using hb.sub_pow ha.neg hc 2

private theorem even_sq_sum_double (hp2 : ¬p ∣ 2) (n : ℕ) :
    (∑ j ∈ evenUnits p (2*n), ((j : ℚ)⁻¹) ^ 2) =
      (1/4 : ℚ) * unitInvSum p n 2 := by
  rw [unitInvSum_eq, mul_sum]
  symm
  have hp : p.Prime := Fact.out
  refine Finset.sum_bij (fun j _ => 2*j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hlt, hunit⟩ := mem_unitIndices.mp hj
    exact mem_evenUnits.mpr ⟨by omega, Nat.not_odd_iff.mpr (by omega), hp.not_dvd_mul hp2 hunit⟩
  · intro a ha b hb h
    omega
  · intro b hb
    obtain ⟨hlt, hbodd, hunit⟩ := mem_evenUnits.mp hb
    have hpar := Nat.not_odd_iff.mp hbodd
    have heq : 2*(b/2) = b := by omega
    refine ⟨b/2, mem_unitIndices.mpr ⟨by omega, ?_⟩, heq⟩
    intro h
    exact hunit (by simpa only [heq] using dvd_mul_of_dvd_right h 2)
  · intro j _
    push_cast
    rw [mul_inv_rev, mul_pow]
    ring

/-- In the odd unit part of any prefix divisible by p^k, the square sum is p^k-divisible. -/
theorem odd_unit_invSq (hp5 : 5 ≤ p) {k K : ℕ} (hk : 0 < k) (hK : p^k ∣ K) :
    ValGE p (k : ℤ) (oddInvSum p K 2) := by
  have hp : p.Prime := Fact.out
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hfull : ValGE p (k : ℤ) (unitInvSum p K 2) := by
    obtain ⟨t, ht⟩ := hK
    rw [ht]
    exact unit_invSq_blocks hp5 hk t
  have hs := odd_even_split p K 2
  by_cases hodd : Odd K
  · have hKunit := (dvd_pow_self p hk.ne').trans hK
    have hKo := Nat.odd_iff.mp hodd
    have hmaps : ∀ j ∈ oddUnits p K, K-j ∈ evenUnits p K := by
      intro j hj
      obtain ⟨hlt, hjo, hju⟩ := mem_oddUnits.mp hj
      have hjpar := Nat.odd_iff.mp hjo
      exact mem_evenUnits.mpr ⟨by omega, Nat.not_odd_iff.mpr (by omega),
        reflect_unit hKunit hlt.le hju⟩
    have heq : (∑ j ∈ oddUnits p K, (((K-j : ℕ) : ℚ)⁻¹) ^ 2) =
         ∑ j ∈ evenUnits p K, ((j : ℚ)⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun j _ => K-j) hmaps ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab
        have hla := (mem_oddUnits.mp ha).1
        have hlb := (mem_oddUnits.mp hb).1
        omega
      · intro b hb
        obtain ⟨hlt, hbno, hbu⟩ := mem_evenUnits.mp hb
        have hbmod := Nat.not_odd_iff.mp hbno
        have hb0 : b ≠ 0 := fun h => hbu (by simp [h])
        refine ⟨K-b, mem_oddUnits.mpr ⟨by omega, Nat.odd_iff.mpr (by omega), ?_⟩, by omega⟩
        exact reflect_unit hKunit hlt.le hbu
    have hd : ValGE p (k : ℤ)
        ((∑ j ∈ evenUnits p K, ((j : ℚ)⁻¹)^2) - oddInvSum p K 2) := by
      rw [← heq, oddInvSum]
      exact ValGE.sum_sub _ _ _ (fun j hj =>
        reflect_sq_congr hk hK (mem_oddUnits.mp hj).1 (mem_oddUnits.mp hj).2.2)
    have ht : ValGE p (k : ℤ) ((2 : ℚ) * oddInvSum p K 2) := by
      rw [← hs] at hfull
      convert hfull.sub hd using 1
      ring
    exact ValGE.cancel_unit (by norm_num) (by simpa using ValGE.unit_inv_nat hp2) ht
  · obtain ⟨t, ht⟩ := hK
    have hP : Odd (p^k) := (hp.odd_of_ne_two (by omega)).pow
    have htodd : ¬ Odd t := fun h => hodd (by simpa only [ht] using hP.mul h)
    have htpar := Nat.not_odd_iff.mp htodd
    have hKa : K = p^k * (t/2) * 2 := by
      have ha : t = (t/2) * 2 := by omega
      calc
        K = p^k * t := ht
        _ = p^k * ((t/2)*2) := congrArg (fun x => p^k*x) ha
        _ = _ := by rw [mul_assoc]
    have hKb : K = 2 * (p^k * (t/2)) := hKa.trans (mul_comm _ _)
    have he : ValGE p (k : ℤ) (∑ j ∈ evenUnits p K, ((j : ℚ)⁻¹)^2) := by
      rw [hKb, even_sq_sum_double hp2]
      have h4 : ValGE p 0 (1/4 : ℚ) := by
        have hp4 := hp.not_dvd_mul hp2 hp2
        norm_num at hp4
        simpa [one_div] using ValGE.unit_inv_nat hp4
      simpa using h4.mul (unit_invSq_blocks hp5 hk (t/2))
    rw [← hs] at hfull
    simpa using hfull.sub he

end OMA.SchroderTower

end

section

open Finset PowerSeries
open scoped BigOperators

namespace OMA.SchroderTower

variable {p : ℕ} [Fact p.Prime]

private noncomputable def linearSum (p K : ℕ) : ℚ :=
  ∑ j ∈ oddUnits p K, Hrat.coeff (K-j) * (2/(j : ℚ))

omit [Fact p.Prime] in
theorem linear_coeff (K : ℕ) (hK : p ∣ K) :
    (Hrat * logDefect p).coeff K =
      ∑ j ∈ oddUnits p K, Hrat.coeff (K-j) * (2/(j : ℚ)) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  have hsub : oddUnits p K ⊆ range (K+1) :=
    fun _ hj => mem_range.mpr (Nat.lt_succ_of_lt (mem_oddUnits.mp hj).1)
  calc
    _ = ∑ j ∈ oddUnits p K, (logDefect p).coeff j * Hrat.coeff (K-j) := by
      refine sum_congr rfl ?_
      intro j hj
      obtain ⟨_, ho, hu⟩ := mem_oddUnits.mp hj
      simp [coeff_logDefect, ho, hu, mul_comm]
    _ = _ := by
      refine sum_subset hsub ?_
      intro j hj hout
      rw [coeff_logDefect, if_neg, zero_mul]
      intro ⟨ho, hu⟩
      have hjlt : j < K := by
        have hjle := Nat.le_of_lt_succ (mem_range.mp hj)
        exact lt_of_le_of_ne hjle (fun he => hu (by simpa only [he] using hK))
      exact hout (mem_oddUnits.mpr ⟨hjlt, ho, hu⟩)

omit [Fact p.Prime] in
private theorem linear_even_exact {K : ℕ} (hK : p ∣ K) (heven : ¬ Odd K) :
    linearSum p K =
      (K : ℚ) * ∑ j ∈ oddUnits p K, (j : ℚ)⁻¹ * ((K-j : ℕ) : ℚ)⁻¹ := by
  have hke := Nat.not_odd_iff.mp heven
  have hmaps : ∀ j ∈ oddUnits p K, K-j ∈ oddUnits p K := by
    intro j hj
    obtain ⟨hlt, hjo, hju⟩ := mem_oddUnits.mp hj
    have hjpar := Nat.odd_iff.mp hjo
    exact mem_oddUnits.mpr ⟨by omega, Nat.odd_iff.mpr (by omega), reflect_unit hK hlt.le hju⟩
  have hreflection : (∑ j ∈ oddUnits p K, ((K-j : ℕ) : ℚ)⁻¹) =
      ∑ j ∈ oddUnits p K, (j : ℚ)⁻¹ := by
    refine sum_nbij' (fun j => K-j) (fun j => K-j) hmaps hmaps ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro j hj
      have hlt := (mem_oddUnits.mp hj).1
      omega
  calc
    linearSum p K = ∑ j ∈ oddUnits p K, ((j : ℚ)⁻¹ + (j : ℚ)⁻¹) := by
      unfold linearSum
      refine sum_congr rfl ?_
      intro j hj
      obtain ⟨hlt, ho, _⟩ := mem_oddUnits.mp hj
      have hjo := Nat.odd_iff.mp ho
      have hko : Odd (K-j) := Nat.odd_iff.mpr (by omega)
      simp [Hrat_coeff, hko, div_eq_mul_inv, two_mul]
    _ = ∑ j ∈ oddUnits p K, ((j : ℚ)⁻¹ + ((K-j : ℕ) : ℚ)⁻¹) := by
      simp only [sum_add_distrib, hreflection]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      obtain ⟨hlt, ho, _⟩ := mem_oddUnits.mp hj
      have hjo := Nat.odd_iff.mp ho
      have ha : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb : ((K-j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hlt.le] at ⊢ hb
      field_simp [ha, hb]
      ring

private def absGap (K j : ℕ) : ℕ := if 2*j<K then K-2*j else 2*j-K

private theorem absGap_permute {K : ℕ} (hp2 : ¬p ∣ 2) (hK : p ∣ K) (ho : Odd K) (f : ℕ → ℚ) :
    (∑ j ∈ oddUnits p K, f (absGap K j)) = ∑ j ∈ oddUnits p K, f j := by
  have hKo := Nat.odd_iff.mp ho
  have hmap : Set.MapsTo (absGap K) (oddUnits p K : Set ℕ) (oddUnits p K : Set ℕ) := by
    intro j hj
    have hj' : j ∈ oddUnits p K := hj
    obtain ⟨hlt, hjo, hju⟩ := mem_oddUnits.mp hj'
    have hjpar := Nat.odd_iff.mp hjo
    have hp : p.Prime := Fact.out
    have hj2 := hp.not_dvd_mul hp2 hju
    change absGap K j ∈ oddUnits p K
    unfold absGap
    split
    · exact mem_oddUnits.mpr ⟨by omega, Nat.odd_iff.mpr (by omega), reflect_unit hK (by omega) hj2⟩
    · refine mem_oddUnits.mpr ⟨by omega, Nat.odd_iff.mpr (by omega), ?_⟩
      intro h
      exact hj2 (by simpa [Nat.sub_add_cancel (show K ≤ 2*j by omega)] using dvd_add h hK)
  have hinj : Set.InjOn (absGap K) (oddUnits p K : Set ℕ) := by
    intro a ha b hb hab
    change a ∈ oddUnits p K at ha
    change b ∈ oddUnits p K at hb
    have hao := Nat.odd_iff.mp (mem_oddUnits.mp ha).2.1
    have hbo := Nat.odd_iff.mp (mem_oddUnits.mp hb).2.1
    unfold absGap at hab
    split at hab <;> split at hab <;> omega
  exact sum_nbij (absGap K) hmap hinj
    (Finset.surjOn_of_injOn_of_card_le (absGap K) hmap hinj (le_refl _)) (fun _ _ => rfl)

private theorem absGap_weight {K j : ℕ} (hK : Odd K) (hj : Odd j) (hlt : j<K) :
    Hrat.coeff (K-absGap K j) * (2/((absGap K j : ℕ) : ℚ)) =
      2/((absGap K j : ℕ) : ℚ) - 4/(2*(j : ℚ) - (K : ℚ)) := by
  have hKo := Nat.odd_iff.mp hK
  have hjo := Nat.odd_iff.mp hj
  unfold absGap
  split
  · rename_i h
    have hi : K - (K - 2*j) = 2*j := by omega
    have hdiv : (2*j)/2 = j := by omega
    have he : ¬ Odd (2*j) := Nat.not_odd_iff.mpr (by omega)
    have hcast : ((K-2*j : ℕ) : ℚ) = - (2*(j : ℚ) - (K : ℚ)) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hi, Hrat_coeff, if_neg he, hdiv, hj.neg_one_pow, hcast]
    rw [div_neg]
    ring
  · rename_i h
    have hi : K - (2*j - K) = 2*(K-j) := by omega
    have hdiv : (2*(K-j))/2 = K-j := by omega
    have he : ¬Odd (2*(K-j)) := Nat.not_odd_iff.mpr (by omega)
    have hke : Even (K-j) := Nat.even_iff.mpr (by omega)
    have hcast : ((2*j-K : ℕ) : ℚ) = 2*(j : ℚ) - (K : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hi, Hrat_coeff, if_neg he, hdiv, hke.neg_one_pow, hcast]
    ring

private theorem linear_odd_exact {K : ℕ} (hp2 : ¬p ∣ 2) (hK : p ∣ K) (hodd : Odd K) :
    linearSum p K = -(K : ℚ) *
      ∑ j ∈ oddUnits p K, 2*(j : ℚ)⁻¹*(2*(j : ℚ) - (K : ℚ))⁻¹ := by
  have hKo := Nat.odd_iff.mp hodd
  unfold linearSum
  rw [← absGap_permute hp2 hK hodd (fun j => Hrat.coeff (K-j)*(2/(j : ℚ)))]
  calc
    _ = ∑ j ∈ oddUnits p K,
        (2/((absGap K j : ℕ) : ℚ) - 4/(2*(j : ℚ) - (K : ℚ))) := by
      refine sum_congr rfl ?_
      exact fun j hj => absGap_weight hodd (mem_oddUnits.mp hj).2.1 (mem_oddUnits.mp hj).1
    _ = ∑ j ∈ oddUnits p K, (2/(j : ℚ) - 4/(2*(j : ℚ) - (K : ℚ))) := by
      simp only [sum_sub_distrib]
      rw [absGap_permute hp2 hK hodd (fun j => 2/(j : ℚ))]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      have hjo := Nat.odd_iff.mp (mem_oddUnits.mp hj).2.1
      have ha : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb : 2*(j : ℚ) - (K : ℚ) ≠ 0 := by
        have hh : (2*j : ℕ) ≠ K := by omega
        exact sub_ne_zero.mpr (by exact_mod_cast hh)
      field_simp [ha, hb]
      ring

/-- At an odd multiple of p the linear coefficient is an exact shifted reciprocal sum. -/
theorem linear_odd_coeff {K : ℕ} (hp2 : ¬p ∣ 2) (hK : p ∣ K) (hodd : Odd K) :
    (Hrat * logDefect p).coeff K = -(K : ℚ) *
      ∑ j ∈ oddUnits p K, 2*(j : ℚ)⁻¹*(2*(j : ℚ) - (K : ℚ))⁻¹ := by
  rw [linear_coeff K hK]
  exact linear_odd_exact hp2 hK hodd

private theorem double_sub_inv {k K j : ℕ} (hp2 : ¬p ∣ 2) (hk : 0 < k)
    (hK : p^k ∣ K) (hj : ¬p ∣ j) :
    ValGE p (k : ℤ) (2*(2*(j : ℚ)-(K : ℚ))⁻¹ - (j : ℚ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have h2j := hp.not_dvd_mul hp2 hj
  have hpK : (p : ℤ) ∣ (K : ℤ) := by
    exact_mod_cast (dvd_pow_self p hk.ne').trans hK
  have hg : ¬(p : ℤ) ∣ (2*(j : ℤ) - (K : ℤ)) := by
    intro h
    have hh := dvd_add h hpK
    rw [sub_add_cancel] at hh
    exact h2j (by exact_mod_cast hh)
  have ha : 2*(j : ℚ)-(K : ℚ) ≠ 0 := by
    have h0 : (2*(j : ℤ) - (K : ℤ)) ≠ 0 := fun h => hg (by simp [h])
    exact_mod_cast h0
  have hb0 : (2*j : ℕ) ≠ 0 := fun h => h2j (by simp [h])
  have hb : 2*(j : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hai : ValGE p 0 (2*(j : ℚ)-(K : ℚ))⁻¹ := by
    simpa using ValGE.unit_inv_int hg
  have hbi : ValGE p 0 (2*(j : ℚ))⁻¹ := by
    simpa using ValGE.unit_inv_nat h2j
  have hdiff : ValGE p (k : ℤ) (2*(j : ℚ)-(2*(j : ℚ)-(K : ℚ))) := by
    convert ValGE.of_dvd_nat hK using 1
    ring
  have hv := (ValGE.integral_nat (p := p) 2).mul (ValGE.inv_sub_inv ha hb hai hbi hdiff)
  simp only [Nat.cast_ofNat, zero_add] at hv
  convert hv using 1
  rw [mul_inv_rev]
  ring

/-- The linear moment at any index divisible by p^k has valuation at least 2k. -/
theorem linear_valGE (hp5 : 5 ≤ p) {k K : ℕ} (hk : 0 < k) (hK : p^k ∣ K) :
    ValGE p (2*(k : ℤ)) ((Hrat * logDefect p).coeff K) := by
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hKp := (dvd_pow_self p hk.ne').trans hK
  have hS := odd_unit_invSq hp5 hk hK
  rw [linear_coeff K hKp]
  change ValGE p (2*(k : ℤ)) (linearSum p K)
  by_cases ho : Odd K
  · rw [linear_odd_exact hp2 hKp ho]
    let B := ∑ j ∈ oddUnits p K, 2*(j : ℚ)⁻¹*(2*(j : ℚ)-(K : ℚ))⁻¹
    have hd : ValGE p (k : ℤ) (B - oddInvSum p K 2) := by
      unfold B oddInvSum
      apply ValGE.sum_sub
      intro j hj
      have hu := (mem_oddUnits.mp hj).2.2
      have h := (ValGE.unit_inv_nat hu).mul (double_sub_inv hp2 hk hK hu)
      simp only [zero_add] at h
      convert h using 1
      ring
    have hB : ValGE p (k : ℤ) B := by simpa using hd.add hS
    rw [two_mul]
    change ValGE p ((k : ℤ) + k) (-(K : ℚ) * B)
    exact (ValGE.of_dvd_nat hK).neg.mul hB
  · rw [linear_even_exact hKp ho]
    let B := ∑ j ∈ oddUnits p K, (j : ℚ)⁻¹ * ((K-j : ℕ) : ℚ)⁻¹
    have hd : ValGE p (k : ℤ) (B + oddInvSum p K 2) := by
      unfold B oddInvSum
      rw [← sum_add_distrib]
      apply ValGE.sum
      intro j hj
      obtain ⟨hlt, _, hu⟩ := mem_oddUnits.mp hj
      have h := (ValGE.unit_inv_nat hu).mul (reflect_inv_add hk hK hlt hu)
      simp only [zero_add] at h
      convert h using 1
      ring
    have hB : ValGE p (k : ℤ) B := by simpa using hd.sub hS
    rw [two_mul]
    change ValGE p ((k : ℤ) + k) ((K : ℚ) * B)
    exact (ValGE.of_dvd_nat hK).mul hB

/-- Uniform linear Cartier vanishing for the b=2 Schröder kernel. -/
theorem uniform_linear (hp5 : 5 ≤ p) (k : ℕ) (hk : 0 < k) :
    SeriesValGE p (2*(k : ℤ)) (cartier (p^k) (Hrat * logDefect p)) := by
  intro j
  rw [coeff_cartier]
  exact linear_valGE hp5 hk (dvd_mul_right (p^k) j)

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open PowerSeries

/-- The common denominator of all Cartier quadratic contributions. -/
noncomputable def quadraticDenominator : PowerSeries ℚ := (1 - X ^ 2) ^ 2

variable {p : ℕ} [Fact p.Prime]

/-- Divisibility of the low coefficients and of the tail after multiplying by
the common denominator implies divisibility of the original series. -/
theorem val_of_quadratic_tail (e : ℤ) (f : PowerSeries ℚ)
    (elow : ∀ j : ℕ, j < 4 → ValGE p e (coeff j f))
    (etail : ∀ j : ℕ, 4 ≤ j → ValGE p e (coeff j (quadraticDenominator * f))) :
    SeriesValGE p e f := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 4
    · exact elow j hj
    have hj4 : 4 ≤ j := by omega
    have hj2 : 2 ≤ j := by omega
    have h2 := ih (j - 2) (by omega)
    have h4 := ih (j - 4) (by omega)
    have h := etail j hj4
    have hden : quadraticDenominator * f =
        (f - f * X ^ 2 - f * X ^ 2) + f * X ^ 4 := by
      unfold quadraticDenominator
      ring
    simp only [hden, map_add, map_sub, coeff_mul_X_pow', if_pos hj2, if_pos hj4] at h
    convert ((h.add h2).add h2).sub h4 using 1
    ring

private theorem moment_one_val (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p) (k : ℕ) :
    SeriesValGE p (3 * ((k + 1 : ℕ) : ℤ)) (moment p hp k 1) := by
  rw [moment_linear p hp hodd]
  intro j
  rw [coeff_C_mul]
  have h := (ValGE.p_pow (p := p) (k + 1)).mul (uniform_linear hp5 (k + 1) (by omega) j)
  convert h using 1
  ring

private theorem moment_two_tail (hp : p ≠ 0) (hodd : Odd p) (k : ℕ)
    (h : ∀ j : ℕ, 4 ≤ j →
      ValGE p ((k + 1 : ℕ) : ℤ) (coeff j (quadraticDenominator * quadratic p (k + 1)))) :
    ∀ j : ℕ, 4 ≤ j →
      ValGE p (3 * ((k + 1 : ℕ) : ℤ)) (coeff j (quadraticDenominator * moment p hp k 2)) := by
  intro j hj
  rw [moment_quadratic p hp hodd, mul_left_comm, coeff_C_mul]
  convert (ValGE.p_pow (p := p) (2 * (k + 1))).mul (h j hj) using 1
  push_cast
  ring

private theorem complete_moment_depth (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p)
    (k : ℕ)
    (tail : ∀ j : ℕ, 4 ≤ j →
      ValGE p ((k + 1 : ℕ) : ℤ) (coeff j (quadraticDenominator * quadratic p (k + 1))))
    (high : ∀ d : ℕ, 3 ≤ d →
      SeriesValGE p (3 * ((k + 1 : ℕ) : ℤ) + (d : ℤ) - 3) (moment p hp k d)) :
    ∀ d : ℕ, SeriesValGE p (3 * ((k + 1 : ℕ) : ℤ)) (moment p hp k d) := by
  have h₁ := moment_one_val hp hodd hp5 k
  have h₂ := val_of_quadratic_tail (3 * ((k + 1 : ℕ) : ℤ)) (moment p hp k 2)
      (fun j hj => low_moment_two_val hp hodd hp5 k _ h₁ high j (by omega))
      (moment_two_tail hp hodd k tail)
  intro d j
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | rfl | hd
  · rw [moment_zero_degree p hp hodd, map_zero]
    exact ValGE.zero _
  · exact h₁ j
  · exact h₂ j
  · exact (high d hd j).mono (by omega)

private theorem all_moment_bounds (hp : p ≠ 0) (hodd : Odd p) (hp5 : 5 ≤ p)
    (tail : ∀ K j : ℕ, 0 < K → 4 ≤ j →
      ValGE p (K : ℤ) (coeff j (quadraticDenominator * quadratic p K))) :
    ∀ k : ℕ,
      (∀ d : ℕ, SeriesValGE p (3 * ((k + 1 : ℕ) : ℤ)) (moment p hp k d)) ∧
      (∀ d : ℕ, 3 ≤ d →
        SeriesValGE p (3 * ((k + 1 : ℕ) : ℤ) + (d : ℤ) - 3) (moment p hp k d)) := by
  intro k
  induction k with
  | zero =>
    have high : ∀ d : ℕ, 3 ≤ d →
        SeriesValGE p (3 * ((0 + 1 : ℕ) : ℤ) + (d : ℤ) - 3) (moment p hp 0 d) := by
      intro d hd
      simpa using moment_val_base hp d (by omega)
    exact ⟨complete_moment_depth hp hodd hp5 0 (fun j hj => tail 1 j (by decide) hj) high, high⟩
  | succ k ih =>
    have high : ∀ d : ℕ, 3 ≤ d →
        SeriesValGE p (3 * ((k + 1 + 1 : ℕ) : ℤ) + (d : ℤ) - 3) (moment p hp (k + 1) d) := by
      intro d _
      convert moment_val_succ hp k d ih.1 using 1
      push_cast
      ring
    exact ⟨complete_moment_depth hp hodd hp5 (k + 1)
      (fun j hj => tail (k + 1 + 1) j (by omega) hj) high, high⟩

/-- The registered integer result, conditional only on the coefficient tail
of the cleared common quadratic numerator. -/
theorem bulk_dvd_of_quadratic_tail (r p n K : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hK : 0 < K)
    (tail : ∀ L j : ℕ, 0 < L → 4 ≤ j →
      ValGE p (L : ℤ) (coeff j (quadraticDenominator * quadratic p L))) :
    (p : ℤ) ^ (3 * K) ∣ bulk r (p ^ K * n) - bulk r (p ^ (K - 1) * n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two (by omega)
  let k := K - 1
  have hk : k + 1 = K := Nat.sub_add_cancel (by omega)
  have hM := all_moment_bounds hp.ne_zero hodd hp5 tail k
  have hD := normalized_difference_val hp.ne_zero hodd hp5 k n _ (hM.1 1) (hM.1 2) hM.2
  have hR : SeriesValGE p 0 (Rrat ^ n) := by
    intro j
    rw [Rrat, ← map_pow, PowerSeries.coeff_map]
    exact ValGE.integral_int _
  have h := hR.mul hD
  rw [zero_add, normalizedDifference, mul_sub,
    ← cartier_power_eq_normalized p hp.ne_zero hodd (k + 1) n,
    ← cartier_power_eq_normalized p hp.ne_zero hodd k n, hk] at h
  exact bulk_dvd_of_cartier_valuation r p n K hp h

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open PowerSeries

theorem pure_tail_of_block {p k : ℕ} [Fact p.Prime] (U B : Polynomial ℚ)
    (happrox : SeriesValGE p (k : ℤ)
      ((1 - X ^ (2 * p ^ k)) * logDefect p - (U : PowerSeries ℚ)))
    (hnum : Hrat * (U : PowerSeries ℚ) ^ 2 = (B : PowerSeries ℚ))
    (hdeg : B.natDegree < 4 * p ^ k) (j : ℕ) (hj : 4 ≤ j) :
    ValGE p (k : ℤ) (coeff j
      (quadraticDenominator * cartier (p ^ k) (Hrat * logDefect p ^ 2))) := by
  let P := p ^ k
  let T : PowerSeries ℚ := (1 - X ^ (2 * P)) * logDefect p
  have he : SeriesValGE p (k : ℤ) (T - (U : PowerSeries ℚ)) := happrox
  have hV := val_series_logDefect (p := p)
  have hT : SeriesValGE p 0 T := by
    intro m
    dsimp only [T]
    rw [sub_mul, one_mul, mul_comm (X ^ (2 * P)), map_sub, coeff_mul_X_pow']
    split_ifs
    · exact (hV m).sub (hV (m - 2 * P))
    · simpa using hV m
  have hU : SeriesValGE p 0 (U : PowerSeries ℚ) := by
    intro m
    have h := (hT m).sub ((he m).mono (by positivity))
    simpa only [map_sub, sub_sub_cancel] using h
  have hsq : SeriesValGE p (k : ℤ) (T ^ 2 - (U : PowerSeries ℚ) ^ 2) := by
    rw [show T ^ 2 - (U : PowerSeries ℚ) ^ 2 =
      (T + (U : PowerSeries ℚ)) * (T - (U : PowerSeries ℚ)) by ring]
    simpa only [zero_add] using (hT.add hU).mul he
  have hv : SeriesValGE p (k : ℤ) (Hrat * T ^ 2 - (B : PowerSeries ℚ)) := by
    rw [← hnum, ← mul_sub]
    simpa only [zero_add] using (val_series_H (p := p)).mul hsq
  have hpP : P ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hclear :
      quadraticDenominator * cartier P (Hrat * logDefect p ^ 2) = cartier P (Hrat * T ^ 2) := by
    rw [← cartier_expand_mul hpP]
    congr 1
    simp only [quadraticDenominator, map_pow, map_sub, map_one, expand_X, ← pow_mul, T]
    ring
  have hidx : B.natDegree < P * j :=
    hdeg.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left P hj)
  have hz : coeff (P * j) (B : PowerSeries ℚ) = 0 :=
    (Polynomial.coeff_coe _ _).trans (Polynomial.coeff_eq_zero_of_natDegree_lt hidx)
  have hfin := hv (P * j)
  rw [map_sub, hz, sub_zero] at hfin
  change ValGE p (k : ℤ) (coeff j (quadraticDenominator * cartier P (Hrat * logDefect p ^ 2)))
  rwa [hclear, coeff_cartier]

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open scoped BigOperators
open Finset Polynomial

variable {R : Type*} [CommRing R]

/-- One period of a series supported at odd exponents. -/
noncomputable def oddBlockPolynomial (P : ℕ) (w : ℕ → R) : R[X] :=
  ∑ i ∈ range P, C (w i) * X ^ (2 * i + 1)

theorem oddBlockPolynomial_natDegree_lt (P : ℕ) (hP : 0 < P) (w : ℕ → R) :
    (oddBlockPolynomial P w).natDegree < 2 * P := by
  have hb : (oddBlockPolynomial P w).natDegree ≤ 2 * P - 1 := by
    unfold oddBlockPolynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_X_pow_le (w i) (2 * i + 1)).trans (by omega)
  omega

theorem oddBlockPolynomial_coeff_even (P : ℕ) (w : ℕ → R) (i : ℕ) :
    (oddBlockPolynomial P w).coeff (2 * i) = 0 := by
  change Polynomial.lcoeff R (2 * i) (∑ j ∈ range P, C (w j) * X ^ (2 * j + 1)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

theorem oddBlockPolynomial_coeff_odd (P : ℕ) (w : ℕ → R) (i : ℕ) :
    (oddBlockPolynomial P w).coeff (2 * i + 1) = if i < P then w i else 0 := by
  change Polynomial.lcoeff R (2 * i + 1) (∑ j ∈ range P, C (w j) * X ^ (2 * j + 1)) = _
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < P
  · rw [if_pos hi, Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hji
      rw [if_neg (by omega)]
    · exact fun hn => (hn (mem_range.mpr hi)).elim
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [if_neg (by omega)]

/-- Pair the terms at exponents (2i+1) and (2P-(2i+1)). -/
private theorem oddBlockPolynomial_eq_pairs {P h : ℕ} {w : ℕ → R}
    (hP : P = 2 * h + 1) (href : ∀ i < P, w (P - 1 - i) = -w i)
    (hcenter : w h = 0) :
    oddBlockPolynomial P w =
      ∑ i ∈ range h, C (w i) * X ^ (2 * i + 1) *
        (1 - X ^ (4 * (h - i))) := by
  let f (i : ℕ) : R[X] := C (w i) * X ^ (2 * i + 1)
  change (∑ i ∈ range P, f i) = _
  have hsplit : P = (h + 1) + h := by omega
  rw [hsplit, sum_range_add f (h + 1) h, sum_range_succ f h]
  have hmid : f h = 0 := by simp [f, hcenter]
  rw [hmid, add_zero, ← sum_range_reflect (fun i => f ((h + 1) + i)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hrefl : (h + 1) + (h - 1 - i) = P - 1 - i := by omega
  have hexp : 2 * (P - 1 - i) + 1 = (2 * i + 1) + 4 * (h - i) := by omega
  simp only [f]
  rw [hrefl, href i (by omega), map_neg, hexp, pow_add]
  ring

/-- Antireflection of the odd weights yields a polynomial multiple of (1-X^4). -/
theorem oddBlockPolynomial_one_sub_X_four_dvd {P h : ℕ} {w : ℕ → R}
    (hP : P = 2 * h + 1) (href : ∀ i < P, w (P - 1 - i) = -w i)
    (hcenter : w h = 0) :
    (1 - X ^ 4 : R[X]) ∣ oddBlockPolynomial P w := by
  rw [oddBlockPolynomial_eq_pairs hP href hcenter]
  apply Finset.dvd_sum
  intro i _
  have hdiv : (1 - X ^ 4 : R[X]) ∣ 1 - X ^ (4 * (h - i)) := by
    rw [pow_mul]
    exact one_sub_dvd_one_sub_pow (X ^ 4) (h - i)
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨C (w i) * X ^ (2 * i + 1) * q, ?_⟩
  rw [hq]
  ring

theorem oddBlockPolynomial_den_dvd {P h : ℕ} {w : ℕ → R}
    (hP : P = 2 * h + 1) (href : ∀ i < P, w (P - 1 - i) = -w i)
    (hcenter : w h = 0) :
    ((1 - X) * (1 + X ^ 2) : R[X]) ∣ oddBlockPolynomial P w := by
  calc
    ((1 - X) * (1 + X ^ 2) : R[X]) ∣ 1 - X ^ 4 := ⟨1 + X, by ring⟩
    _ ∣ oddBlockPolynomial P w := oddBlockPolynomial_one_sub_X_four_dvd hP href hcenter

end OMA.SchroderTower

end

section

open PowerSeries Finset

namespace OMA.SchroderTower

private abbrev QSeriesSchroderPeriodProduct := PowerSeries ℚ

/-- The coefficients repeat after 2Q up to the specified p-adic order. -/
def StridePeriodic (p : ℕ) (e : ℤ) (Q : ℕ) (f : QSeriesSchroderPeriodProduct) : Prop :=
  ∀ j : ℕ, ValGE p e (coeff (2 * Q + j) f - coeff j f)

private noncomputable def periodicNumerator (Q : ℕ) (f : QSeriesSchroderPeriodProduct) : QSeriesSchroderPeriodProduct :=
  f * (1 - X ^ (2 * Q))

private theorem coeff_periodicNumerator (Q j : ℕ) (f : QSeriesSchroderPeriodProduct) :
    coeff j (periodicNumerator Q f) =
      coeff j f - if 2 * Q ≤ j then coeff (j - 2 * Q) f else 0 := by
  rw [periodicNumerator, mul_sub, mul_one, map_sub, coeff_mul_X_pow']

private theorem periodicNumerator_integral {p : ℕ} [Fact p.Prime] {Q : ℕ} {f : QSeriesSchroderPeriodProduct}
    (hf : SeriesValGE p 0 f) : SeriesValGE p 0 (periodicNumerator Q f) := by
  intro j
  rw [coeff_periodicNumerator]
  split_ifs
  · exact (hf j).sub (hf _)
  · simpa using hf j

private theorem periodicNumerator_trunc {p : ℕ} [Fact p.Prime] {e : ℤ} {Q : ℕ} {f : QSeriesSchroderPeriodProduct}
    (hper : StridePeriodic p e Q f) :
    SeriesValGE p e (periodicNumerator Q f - (trunc (2 * Q) f : QSeriesSchroderPeriodProduct)) := by
  intro j
  rw [map_sub, coeff_periodicNumerator, Polynomial.coeff_coe, coeff_trunc]
  by_cases hj : 2 * Q ≤ j
  · rw [if_pos hj, if_neg (Nat.not_lt.mpr hj), sub_zero]
    simpa only [Nat.add_sub_of_le hj] using hper (j - 2 * Q)
  · rw [if_neg hj, if_pos (Nat.lt_of_not_ge hj), sub_zero, sub_self]
    exact ValGE.zero e

private theorem trunc_integral {p : ℕ} [Fact p.Prime] (N : ℕ) {f : QSeriesSchroderPeriodProduct}
    (hf : SeriesValGE p 0 f) : SeriesValGE p 0 (trunc N f : QSeriesSchroderPeriodProduct) := by
  intro j
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs
  · exact hf j
  · exact ValGE.zero 0

private theorem coeff_trunc_product_tail (Q N : ℕ) (f g : QSeriesSchroderPeriodProduct) (hN : 4 * Q ≤ N) :
    coeff N ((trunc (2 * Q) f : QSeriesSchroderPeriodProduct) * (trunc (2 * Q) g : QSeriesSchroderPeriodProduct)) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro a ha
  have hsum := mem_antidiagonal.mp ha
  have ht : ¬ (a.1 < 2 * Q ∧ a.2 < 2 * Q) := by omega
  simp only [Polynomial.coeff_coe, coeff_trunc]
  split_ifs <;> simp_all

/-- The rational generating function of the extracted product has a numerator
of degree at most three modulo the common period precision. -/
theorem periodic_cartier_product_tail {p : ℕ} [Fact p.Prime] {e : ℤ} {Q : ℕ}
    (hQ : Q ≠ 0) {f g : QSeriesSchroderPeriodProduct}
    (hf : SeriesValGE p 0 f) (hg : SeriesValGE p 0 g)
    (hF : StridePeriodic p e Q f) (hG : StridePeriodic p e Q g)
    (j : ℕ) (hj : 4 ≤ j) :
    ValGE p e (coeff j (((1 - X ^ 2) ^ 2) * cartier Q (f * g))) := by
  let F := periodicNumerator Q f
  let G := periodicNumerator Q g
  let F₀ : QSeriesSchroderPeriodProduct := trunc (2 * Q) f
  let G₀ : QSeriesSchroderPeriodProduct := trunc (2 * Q) g
  have hDiff : SeriesValGE p e (F * G - F₀ * G₀) := by
    have h₁ : SeriesValGE p e ((F - F₀) * G) := by
      simpa only [add_zero] using
        (periodicNumerator_trunc hF).mul (periodicNumerator_integral hg (Q := Q))
    have h₂ : SeriesValGE p e (F₀ * (G - G₀)) := by
      simpa only [zero_add] using
        (trunc_integral (2 * Q) hf).mul (periodicNumerator_trunc hG)
    convert h₁.add h₂ using 1
    ring_nf
  have hTail : coeff (Q * j) (F₀ * G₀) = 0 :=
    coeff_trunc_product_tail Q (Q * j) f g (by
      simpa only [Nat.mul_comm 4 Q] using Nat.mul_le_mul_left Q hj)
  have hv : ValGE p e (coeff (Q * j) (F * G)) := by
    simpa only [map_sub, hTail, sub_zero] using hDiff (Q * j)
  have hExpand :
      PowerSeries.expand Q hQ (((1 : QSeriesSchroderPeriodProduct) - X ^ 2) ^ 2) = (1 - X ^ (2 * Q)) ^ 2 := by
    simp only [map_pow, map_sub, map_one, PowerSeries.expand_X, ← pow_mul, Nat.mul_comm Q 2]
  have hpull : cartier Q (F * G) = (1 - X ^ 2) ^ 2 * cartier Q (f * g) := by
    rw [← cartier_expand_mul hQ, hExpand]
    dsimp only [F, G, periodicNumerator]
    ring_nf
  rw [← hpull, coeff_cartier]
  exact hv

private theorem logDefect_as_unitInvTerm (p j : ℕ) :
    coeff j (logDefect p) = if Odd j then 2 * unitInvTerm p 1 j else 0 := by
  by_cases ho : Odd j <;> by_cases hu : p ∣ j <;>
    simp [coeff_logDefect, unitInvTerm, ho, hu, div_eq_mul_inv]

theorem logDefect_stride_period {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : 0 < a) :
    StridePeriodic p (a : ℤ) (p ^ a) (logDefect p) := by
  intro j
  simp only [logDefect_as_unitInvTerm]
  have hp : Odd (2 * p ^ a + j) ↔ Odd j := by
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  simp only [hp]
  by_cases hj : Odd j
  · simp only [if_pos hj, ← mul_sub]
    have hmod : 2 * p ^ a + j ≡ j [MOD p ^ a] := by
      rw [Nat.mul_comm 2]
      exact Nat.ModEq.modulus_mul_add
    simpa only [zero_add, Nat.cast_ofNat] using (ValGE.integral_nat (p := p) 2).mul
      (unitInvTerm_congr ha hmod 1)
  · simp only [if_neg hj, sub_self]
    exact ValGE.zero _

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open PowerSeries

private def rawOddLogWeight (p i : ℕ) : ℚ :=
  2 * unitInvTerm p 1 (2 * i + 1)

private theorem rawOddLogWeight_eq (p i : ℕ) :
    (logDefect p).coeff (2 * i + 1) = rawOddLogWeight p i := by
  have ho : Odd (2 * i + 1) := ⟨i, rfl⟩
  simp [rawOddLogWeight, coeff_logDefect, unitInvTerm, ho, div_eq_mul_inv]

private theorem evenLogDefect_coeff (p i : ℕ) : (logDefect p).coeff (2 * i) = 0 := by
  have he : ¬ Odd (2 * i) := fun h => by have := Nat.odd_iff.mp h; omega
  simp [coeff_logDefect, he]

/-- Preserve the first half of the odd logarithm block and reflect it with opposite sign. -/
def reflectedLogWeight (p P i : ℕ) : ℚ :=
  if i ≤ P / 2 then rawOddLogWeight p i else -rawOddLogWeight p (P - 1 - i)

/-- A rational block with exact antireflection and the correct coefficients modulo the prime power. -/
noncomputable def reflectedLogBlock (p P : ℕ) : Polynomial ℚ :=
  oddBlockPolynomial P (reflectedLogWeight p P)

theorem reflectedLogBlock_natDegree_lt (p P : ℕ) (hP : 0 < P) :
    (reflectedLogBlock p P).natDegree < 2 * P :=
  oddBlockPolynomial_natDegree_lt P hP _

variable {p : ℕ}

private theorem reflectedLogWeight_center {k h : ℕ} (hk : 0 < k)
    (hP : p ^ k = 2 * h + 1) : reflectedLogWeight p (p ^ k) h = 0 := by
  have hc : h ≤ p ^ k / 2 := by omega
  have hd : p ∣ 2 * h + 1 := by rw [← hP]; exact dvd_pow_self p hk.ne'
  simp [reflectedLogWeight, hc, rawOddLogWeight, unitInvTerm, hd]

private theorem reflectedLogWeight_reflect {k h : ℕ} (hk : 0 < k)
    (hP : p ^ k = 2 * h + 1) (i : ℕ) (hi : i < p ^ k) :
    reflectedLogWeight p (p ^ k) (p ^ k - 1 - i) =
      -reflectedLogWeight p (p ^ k) i := by
  let P := p ^ k
  change P = 2 * h + 1 at hP
  change i < P at hi
  change reflectedLogWeight p P (P - 1 - i) = -reflectedLogWeight p P i
  by_cases hc : i = h
  · subst i
    rw [show P - 1 - h = h by omega, reflectedLogWeight_center hk hP, neg_zero]
  by_cases hl : i < h
  · unfold reflectedLogWeight
    rw [if_neg (by omega), if_pos (by omega),
      show P - 1 - (P - 1 - i) = i by omega]
  · unfold reflectedLogWeight
    rw [if_pos (by omega), if_neg (by omega), neg_neg]

theorem reflectedLogBlock_den_dvd {k : ℕ} (hp : Odd p) (hk : 0 < k) :
    ((1 - Polynomial.X) * (1 + Polynomial.X ^ 2) : Polynomial ℚ) ∣
      reflectedLogBlock p (p ^ k) := by
  obtain ⟨h, hh⟩ : Odd (p ^ k) := hp.pow
  exact oddBlockPolynomial_den_dvd hh (reflectedLogWeight_reflect hk hh)
    (reflectedLogWeight_center hk hh)

variable [Fact p.Prime]

private theorem rawOddLogWeight_integral (i : ℕ) : ValGE p 0 (rawOddLogWeight p i) := by
  simpa only [rawOddLogWeight, add_zero, Nat.cast_ofNat] using
    (ValGE.integral_nat (p := p) 2).mul (unitInvTerm_integral (p := p) 1 (2 * i + 1))

private theorem reflectedLogWeight_integral (P i : ℕ) : ValGE p 0 (reflectedLogWeight p P i) := by
  unfold reflectedLogWeight
  split
  · exact rawOddLogWeight_integral _
  · exact (rawOddLogWeight_integral _).neg

theorem reflectedLogBlock_integral (P : ℕ) :
    SeriesValGE p 0 (reflectedLogBlock p P : PowerSeries ℚ) := by
  intro j
  rw [Polynomial.coeff_coe, reflectedLogBlock]
  obtain ⟨i, hj | hj⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · rw [hj, oddBlockPolynomial_coeff_even]
    exact ValGE.zero 0
  · rw [hj, oddBlockPolynomial_coeff_odd]
    split
    · exact reflectedLogWeight_integral P i
    · exact ValGE.zero 0

private theorem reflectedLogWeight_approx {k : ℕ} (hk : 0 < k) (i : ℕ) (hi : i < p ^ k) :
    ValGE p (k : ℤ) (rawOddLogWeight p i - reflectedLogWeight p (p ^ k) i) := by
  let P := p ^ k
  let a := 2 * i + 1
  change ValGE p (k : ℤ) (rawOddLogWeight p i - reflectedLogWeight p P i)
  change i < P at hi
  by_cases hl : i ≤ P / 2
  · simpa only [reflectedLogWeight, if_pos hl, sub_self] using ValGE.zero (p := p) (k : ℤ)
  have hK : p ^ k ∣ 2 * P := dvd_mul_left _ _
  have hpK : p ∣ 2 * P := (dvd_pow_self p hk.ne').trans hK
  have ha : a < 2 * P := by dsimp [a]; omega
  have hmate : 2 * (P - 1 - i) + 1 = 2 * P - a := by dsimp [a]; omega
  rw [reflectedLogWeight, if_neg hl, sub_neg_eq_add]
  simp only [rawOddLogWeight, unitInvTerm, pow_one, hmate]
  change ValGE p (k : ℤ) (2 * (if p ∣ a then 0 else (a : ℚ)⁻¹) +
    2 * (if p ∣ 2 * P - a then 0 else ((2 * P - a : ℕ) : ℚ)⁻¹))
  by_cases hd : p ∣ a
  · have hm : p ∣ 2 * P - a := Nat.dvd_sub hpK hd
    simpa only [if_pos hd, if_pos hm, mul_zero, add_zero] using ValGE.zero (p := p) (k : ℤ)
  · have hm : ¬ p ∣ 2 * P - a := reflect_unit hpK ha.le hd
    rw [if_neg hd, if_neg hm, ← mul_add]
    simpa only [zero_add, Nat.cast_ofNat] using
      (ValGE.integral_nat (p := p) 2).mul (reflect_inv_add hk hK ha hd)

/-- Clearing the period denominator gives the reflected block to full prime-power precision. -/
theorem reflectedLogBlock_approx {k : ℕ} (hk : 0 < k) :
    SeriesValGE p (k : ℤ)
      ((1 - PowerSeries.X ^ (2 * p ^ k)) * logDefect p -
        (reflectedLogBlock p (p ^ k) : PowerSeries ℚ)) := by
  let P := p ^ k
  have hP : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hper := logDefect_stride_period (p := p) hk
  intro j
  change ValGE p (k : ℤ) (coeff j
    ((1 - PowerSeries.X ^ (2 * P)) * logDefect p -
      (reflectedLogBlock p P : PowerSeries ℚ)))
  rw [map_sub, sub_mul, one_mul, map_sub, coeff_X_pow_mul', Polynomial.coeff_coe]
  by_cases htail : 2 * P ≤ j
  · have hz : (reflectedLogBlock p P).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((reflectedLogBlock_natDegree_lt p P hP).trans_le htail)
    rw [if_pos htail, hz, sub_zero]
    have hh := hper (j - 2 * P)
    change ValGE p (k : ℤ)
      (coeff (2 * P + (j - 2 * P)) (logDefect p) - coeff (j - 2 * P) (logDefect p)) at hh
    rwa [Nat.add_sub_of_le htail] at hh
  rw [if_neg htail, sub_zero, reflectedLogBlock]
  obtain ⟨i, hj | hj⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · rw [hj, evenLogDefect_coeff, oddBlockPolynomial_coeff_even, sub_self]
    exact ValGE.zero _
  · have hi : i < P := by omega
    rw [hj, rawOddLogWeight_eq, oddBlockPolynomial_coeff_odd, if_pos hi]
    exact reflectedLogWeight_approx hk i hi

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open PowerSeries Finset
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]

/-- The numerator obtained by clearing H's denominator against one copy of U. -/
noncomputable def pureNumerator (U Q : R[X]) : R[X] :=
  (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) * U * Q

theorem pure_numerator_natDegree_lt [Nontrivial R] {P : ℕ} (hP : 0 < P)
    {U Q : R[X]} (hU : U = ((1 - Polynomial.X) * (1 + Polynomial.X ^ 2)) * Q)
    (hdeg : U.natDegree < 2 * P) :
    (pureNumerator U Q).natDegree < 4 * P := by
  by_cases hq : Q = 0
  · simpa [pureNumerator, hq] using (show 0 < 4 * P by omega)
  let A : R[X] := Polynomial.X - Polynomial.C 1
  let E : R[X] := Polynomial.X ^ 2 + Polynomial.C 1
  have hA : A.IsMonicOfDegree 1 := Polynomial.isMonicOfDegree_X_sub_one 1
  have hE : E.IsMonicOfDegree 2 :=
    (Polynomial.isMonicOfDegree_X_pow R 2).add_right (by simp)
  have hD : (A * E).IsMonicOfDegree 3 := hA.mul hE
  have hsgn : ((1 - Polynomial.X) * (1 + Polynomial.X ^ 2) : R[X]) = -(A * E) := by
    simp only [A, E, map_one]
    ring
  have hUdeg : U.natDegree = 3 + Q.natDegree := by
    rw [hU, hsgn, neg_mul, Polynomial.natDegree_neg,
      hD.monic.natDegree_mul' hq, hD.natDegree_eq]
  let N : R[X] := Polynomial.X ^ 2 + 2 * Polynomial.X - 1
  have hlin : ((2 : R[X]) * Polynomial.X).natDegree ≤ 1 := by
    change ((2 : R[X]) * Polynomial.X).natDegree ≤ 0 + 1
    exact Polynomial.natDegree_mul_le_of_le (by simp) Polynomial.natDegree_X_le
  have hN : N.natDegree ≤ 2 := by
    change (Polynomial.X ^ 2 + (2 : R[X]) * Polynomial.X - 1).natDegree ≤ 2
    have hsum : (Polynomial.X ^ 2 + (2 : R[X]) * Polynomial.X).natDegree ≤ 2 :=
      Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le 2)
        (hlin.trans (by decide))
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hsum (show (1 : R[X]).natDegree ≤ 2 by simp))
  have hNU : (N * U).natDegree ≤ N.natDegree + U.natDegree := Polynomial.natDegree_mul_le
  have hB : (N * U * Q).natDegree ≤ (N * U).natDegree + Q.natDegree :=
    Polynomial.natDegree_mul_le
  change (N * U * Q).natDegree < 4 * P
  omega

theorem pure_numerator_coeff_zero {U Q : R[X]} (hU : U.coeff 0 = 0) :
    (pureNumerator U Q).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero] at hU ⊢
  simp [pureNumerator, Polynomial.eval_mul, hU]

private theorem Hrat_mul_pure_den :
    ((1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2)) * Hrat =
      PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1 := by
  let A : PowerSeries ℚ := 1 - PowerSeries.X
  let E : PowerSeries ℚ := 1 + PowerSeries.X ^ 2
  have hA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by simp [A])
  have hE : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel E (by simp [E])
  rw [Hrat_eq]
  change (A * E) * (A⁻¹ - 2 * E⁻¹) =
    PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1
  calc
    _ = E * (A * A⁻¹) - 2 * A * (E * E⁻¹) := by ring
    _ = _ := by
      rw [hA, hE]
      simp only [A, E, mul_one]
      ring

/-- Clear the fixed kernel denominator against one copy of the log block. -/
theorem Hrat_mul_block_sq {U Q : ℚ[X]}
    (hU : U = ((1 - Polynomial.X) * (1 + Polynomial.X ^ 2)) * Q) :
    Hrat * (U : PowerSeries ℚ) ^ 2 = (pureNumerator U Q : PowerSeries ℚ) := by
  let D : PowerSeries ℚ := (1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2)
  let N : PowerSeries ℚ := PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1
  have hD : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [D])
  have hu : (U : PowerSeries ℚ) = D * (Q : PowerSeries ℚ) := by
    simpa [D] using congrArg (fun t : ℚ[X] => (t : PowerSeries ℚ)) hU
  have hb : (pureNumerator U Q : PowerSeries ℚ) =
      N * (U : PowerSeries ℚ) * (Q : PowerSeries ℚ) := by
    have htwo : ((2 : ℚ[X]) : PowerSeries ℚ) = 2 :=
      map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) 2
    simp [pureNumerator, N, htwo]
  rw [hb]
  apply hD.mul_left_cancel
  calc
    D * (Hrat * (U : PowerSeries ℚ) ^ 2) = (D * Hrat) * (U : PowerSeries ℚ) ^ 2 := by ring
    _ = N * (U : PowerSeries ℚ) ^ 2 := by
      rw [show D * Hrat = N from Hrat_mul_pure_den]
    _ = N * (U : PowerSeries ℚ) * (D * (Q : PowerSeries ℚ)) := by
      rw [← hu, pow_two, mul_assoc]
    _ = D * (N * (U : PowerSeries ℚ) * (Q : PowerSeries ℚ)) := by ring

end OMA.SchroderTower

end

section

open Finset PowerSeries
open scoped BigOperators

namespace OMA.SchroderTower

variable {p : ℕ} [Fact p.Prime]

private theorem sum_range_even_odd (f : ℕ → ℚ) (m : ℕ) :
    (∑ j ∈ range (2*m), f j) =
      (∑ j ∈ range m, f (2*j)) + ∑ j ∈ range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    rw [sum_range_succ f (2*m+1), sum_range_succ f (2*m), ih,
      sum_range_succ (fun j => f (2*j)) m, sum_range_succ (fun j => f (2*j+1)) m]
    ring

private theorem unitInvSum_even_split (hp2 : ¬p ∣ 2) (m d : ℕ) :
    unitInvSum p (2*m) d =
      ((2 : ℚ)⁻¹)^d * unitInvSum p m d + oddInvSum p (2*m) d := by
  have hp : p.Prime := Fact.out
  have heven (j : ℕ) : unitInvTerm p d (2*j) = ((2 : ℚ)⁻¹)^d * unitInvTerm p d j := by
    by_cases hj : p ∣ j
    · simp [unitInvTerm, hj, hj.mul_left 2]
    · simp only [unitInvTerm, if_neg (hp.not_dvd_mul hp2 hj), if_neg hj]
      push_cast
      rw [mul_inv_rev, mul_pow, mul_comm]
  have hodd : oddInvSum p (2*m) d = ∑ j ∈ range m, unitInvTerm p d (2*j+1) := by
    unfold oddInvSum oddUnits
    rw [sum_filter]
    let f (j : ℕ) : ℚ := if Odd j ∧ ¬p ∣ j then ((j : ℚ)⁻¹)^d else 0
    change (∑ j ∈ range (2*m), f j) = _
    rw [sum_range_even_odd]
    have hz : (∑ j ∈ range m, f (2*j)) = 0 := by
      apply sum_eq_zero
      intro j _
      have he : ¬ Odd (2*j) := Nat.not_odd_iff.mpr (by omega)
      simp [f, he]
    rw [hz, zero_add]
    refine sum_congr rfl ?_
    intro j _
    have ho : Odd (2*j+1) := Nat.odd_iff.mpr (by omega)
    by_cases hd : p ∣ 2*j+1 <;> simp [f, unitInvTerm, ho, hd]
  unfold unitInvSum
  rw [sum_range_even_odd, hodd, mul_sum]
  simp only [heven]

private theorem lower_fullInvSum (k d m : ℕ) :
    ValGE p (k : ℤ) (unitInvSum p (p^(k+1)*m) d) := by
  have h := (unitInvSum_blocks (p := p) (Nat.succ_pos k) m d).mono
    (show (k : ℤ) ≤ ((k+1 : ℕ) : ℤ) by omega)
  have hm : ValGE p (k : ℤ) ((m : ℚ) * unitInvSum p (p^(k+1)) d) := by
    simpa using (ValGE.integral_nat (p := p) m).mul (complete_unitInvSum k d)
  simpa using h.add hm

/-- Arbitrary inverse powers on an even odd-unit prefix retain k powers at modulus p^(k+1). -/
theorem lower_even_oddInvSum (hp2 : ¬p ∣ 2) {K k : ℕ} (hKe : Even K) (hK : p^(k+1) ∣ K)
    (d : ℕ) : ValGE p (k : ℤ) (oddInvSum p K d) := by
  obtain ⟨t, ht⟩ := hK
  have hp : p.Prime := Fact.out
  have hpne : p ≠ 2 := fun h => hp2 (by simp [h])
  have hP : Odd (p^(k+1)) := (hp.odd_of_ne_two hpne).pow
  have htno : ¬Odd t := fun ho => (Nat.not_odd_iff_even.mpr hKe)
    (by simpa only [ht] using hP.mul ho)
  have htmod := Nat.not_odd_iff.mp htno
  let m := t/2
  have ht2 : t = 2*m := by dsimp [m]; omega
  have hsplit : K = 2*(p^(k+1)*m) := by
    calc
      K = p^(k+1)*t := ht
      _ = p^(k+1)*(2*m) := congrArg (fun x => p^(k+1)*x) ht2
      _ = _ := by ring
  have hfull := lower_fullInvSum (p := p) k d t
  rw [← ht] at hfull
  rw [hsplit, unitInvSum_even_split hp2] at hfull
  have hhalf : ValGE p (k : ℤ) (((2 : ℚ)⁻¹)^d * unitInvSum p (p^(k+1)*m) d) := by
    simpa using (ValGE.unit_inv_nat hp2).pow d |>.mul (lower_fullInvSum k d m)
  rw [hsplit]
  simpa using hfull.sub hhalf

/-- Reciprocal terms with a shifted second denominator. -/
def shiftedInvSum (p K s d : ℕ) : ℚ :=
  ∑ j ∈ oddUnits p K, ((j : ℚ)⁻¹)^d * (2*(j : ℚ)-(s : ℚ))⁻¹

theorem shifted_inv_unit (hp2 : ¬p ∣ 2) {s j : ℕ} (hs : p ∣ s) (hj : ¬p ∣ j) :
    ¬(p : ℤ) ∣ (2*(j : ℤ) - (s : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hsj : (p : ℤ) ∣ (s : ℤ) := by exact_mod_cast hs
  intro h
  have hd := dvd_add h hsj
  rw [sub_add_cancel] at hd
  exact hp.not_dvd_mul hp2 hj (by exact_mod_cast hd)

theorem shifted_inv_integral (hp2 : ¬p ∣ 2) {s j : ℕ} (hs : p ∣ s) (hj : ¬p ∣ j) :
    ValGE p 0 (2*(j : ℚ)-(s : ℚ))⁻¹ := by
  simpa using ValGE.unit_inv_int (shifted_inv_unit hp2 hs hj)

private theorem shifted_inv_nonzero (hp2 : ¬p ∣ 2) {s j : ℕ} (hs : p ∣ s) (hj : ¬p ∣ j) :
    2*(j : ℚ)-(s : ℚ) ≠ 0 := by
  have h : (2*(j : ℤ)-(s : ℤ)) ≠ 0 := fun h =>
    shifted_inv_unit hp2 hs hj (by simp [h])
  exact_mod_cast h

private theorem shifted_integral (hp2 : ¬p ∣ 2) {K s : ℕ} (hs : p ∣ s) (d : ℕ) :
    ValGE p 0 (shiftedInvSum p K s d) := by
  apply ValGE.sum
  intro j hj
  have hu := (mem_oddUnits.mp hj).2.2
  simpa using ((ValGE.unit_inv_nat hu).pow d).mul (shifted_inv_integral hp2 hs hu)

private theorem shifted_step (hp2 : ¬p ∣ 2) {K s : ℕ} (hs : p ∣ s) (d : ℕ) :
    2 * shiftedInvSum p K s d = oddInvSum p K (d+1) + (s : ℚ)*shiftedInvSum p K s (d+1) := by
  unfold shiftedInvSum oddInvSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j hj
  have hu := (mem_oddUnits.mp hj).2.2
  have hj0 : (j : ℚ) ≠ 0 := by
    exact_mod_cast (fun h : j = 0 => hu (by simp [h]))
  have hs0 := shifted_inv_nonzero hp2 hs hu
  rw [pow_succ]
  field_simp [hj0, hs0]
  ring

/-- Each application of the shifted-denominator identity adds one power of p
until the bound for the complete unshifted power sums is reached. -/
theorem shifted_lower_of_step {K m : ℕ} (A : ℕ → ℚ) {a s : ℚ}
    (ha : a ≠ 0) (hai : ValGE p 0 a⁻¹) (hs : ValGE p 1 s)
    (hInt : ∀ d, ValGE p 0 (A d))
    (hstep : ∀ d, a * A d = oddInvSum p K (d+1) + s*A (d+1))
    (hbase : ∀ d, ValGE p (m : ℤ) (oddInvSum p K d)) :
    ∀ d, ValGE p (m : ℤ) (A d) := by
  have step (b : ℕ) (hb : b ≤ m) : ∀ d, ValGE p (b : ℤ) (A d) := by
    induction b with
    | zero =>
      intro d
      exact hInt d
    | succ b ih =>
      intro d
      have h₁ := (hbase (d+1)).mono (show ((b+1 : ℕ) : ℤ) ≤ (m : ℤ) by omega)
      have h₂ : ValGE p ((b+1 : ℕ) : ℤ) (s*A (d+1)) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hs.mul (ih (by omega) (d+1))
      have h := h₁.add h₂
      rw [← hstep d] at h
      exact ValGE.cancel_unit ha hai h
  exact step m le_rfl

private theorem shifted_lower (hp2 : ¬p ∣ 2) {K s m : ℕ} (hs : p ∣ s)
    (hbase : ∀ d, ValGE p (m : ℤ) (oddInvSum p K d)) :
    ∀ d, ValGE p (m : ℤ) (shiftedInvSum p K s d) :=
  shifted_lower_of_step (shiftedInvSum p K s) (by norm_num)
    (by simpa using ValGE.unit_inv_nat hp2)
    (by simpa using ValGE.of_dvd_nat (show p^1 ∣ s by simpa using hs))
    (shifted_integral hp2 hs) (shifted_step hp2 hs) hbase

theorem shifted_even_order (hp5 : 5 ≤ p) {K s k : ℕ} (hKe : Even K) (hk : 0 < k)
    (hK : p^k ∣ K) (hs : p ∣ s) : ValGE p (k : ℤ) (shiftedInvSum p K s 1) := by
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h₁ := odd_unit_invSq hp5 hk hK
  have h₂ : ValGE p ((m+1 : ℕ) : ℤ) ((s : ℚ) * shiftedInvSum p K s 2) := by
    have hs1 := ValGE.of_dvd_nat (show p^1 ∣ s by simpa using hs)
    have hs₂ := shifted_lower hp2 hs (lower_even_oddInvSum hp2 hKe hK) 2
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hs1.mul hs₂
  have h := h₁.add h₂
  rw [← shifted_step hp2 hs 1] at h
  exact ValGE.cancel_unit (by norm_num) (by simpa using ValGE.unit_inv_nat hp2) h

theorem shifted_self_order (hp5 : 5 ≤ p) {s i : ℕ} (hi : 0 < i) (hs : p^i ∣ s) :
    ValGE p (i : ℤ) (shiftedInvSum p s s 1) := by
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hsp := (dvd_pow_self p hi.ne').trans hs
  have h₁ := odd_unit_invSq hp5 hi hs
  have h₂ : ValGE p (i : ℤ) ((s : ℚ) * shiftedInvSum p s s 2) := by
    simpa using (ValGE.of_dvd_nat hs).mul (shifted_integral hp2 hsp 2)
  have h := h₁.add h₂
  rw [← shifted_step hp2 hsp 1] at h
  exact ValGE.cancel_unit (by norm_num) (by simpa using ValGE.unit_inv_nat hp2) h

end OMA.SchroderTower

end

section

open Finset PowerSeries
open scoped BigOperators

namespace OMA.SchroderTower

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem even_linear_prefix {K : ℕ} (hK : p ∣ K) (hE : Even K) :
    (Hrat * logDefect p).coeff K = 2 * oddInvSum p K 1 := by
  rw [linear_coeff K hK, oddInvSum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hjlt, hJo, _⟩ := mem_oddUnits.mp hj
  have hOdd : Odd (K - j) := by
    rw [Nat.odd_iff] at hJo ⊢
    rw [Nat.even_iff] at hE
    omega
  rw [Hrat_coeff, if_pos hOdd, one_mul, pow_one, div_eq_mul_inv]

omit [Fact p.Prime] in
private theorem odd_inv_block {K B : ℕ} (hK : p ∣ K) (hE : Even K) :
    oddInvSum p (K + B) 1 - oddInvSum p K 1 =
      ∑ j ∈ oddUnits p B, ((K + j : ℕ) : ℚ)⁻¹ := by
  unfold oddInvSum oddUnits
  simp only [sum_filter, pow_one]
  rw [sum_range_add, add_sub_cancel_left]
  refine sum_congr rfl fun j _ => ?_
  have hOdd : Odd (K + j) ↔ Odd j := by
    rw [Nat.even_iff] at hE
    rw [Nat.odd_iff, Nat.odd_iff, Nat.add_mod, hE, zero_add, Nat.mod_mod]
  have hDvd : p ∣ K + j ↔ p ∣ j := (Nat.dvd_add_iff_right hK).symm
  simp only [hOdd, hDvd]

/-- Translating an even prefix by 2p^k preserves the linear coefficient
through order k+i, when the prefix is a multiple of p^i. -/
theorem even_linear_period (hp5 : 5 ≤ p) {i k K : ℕ}
    (hi : 0 < i) (hik : i < k) (hK : p ^ i ∣ K) (hE : Even K) :
    ValGE p ((k : ℤ) + i)
      ((Hrat * logDefect p).coeff (K + 2 * p ^ k) - (Hrat * logDefect p).coeff K) := by
  let B : ℕ := 2 * p ^ k
  let A (d : ℕ) : ℚ :=
    ∑ j ∈ oddUnits p B, ((j : ℚ)⁻¹) ^ d * ((K + j : ℕ) : ℚ)⁻¹
  have hk : 0 < k := by omega
  have hB : p ^ k ∣ B := ⟨2, by dsimp [B]; ring⟩
  have hBE : Even B := ⟨p^k, by dsimp [B]; omega⟩
  have hKp : p ∣ K := (dvd_pow_self p hi.ne').trans hK
  have hBp : p ∣ B := (dvd_pow_self p hk.ne').trans hB
  have hp2 : ¬p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hiK : ValGE p (i : ℤ) (K : ℚ) := ValGE.of_dvd_nat hK
  have hInt (d : ℕ) : ValGE p 0 (A d) := by
    apply ValGE.sum
    intro j hj
    have hjp := (mem_oddUnits.mp hj).2.2
    have hKj : ¬p ∣ K+j := fun hh => hjp ((Nat.dvd_add_iff_right hKp).mpr hh)
    simpa only [zero_add] using ((ValGE.unit_inv_nat hjp).pow d).mul (ValGE.unit_inv_nat hKj)
  have h_step (d : ℕ) : A d = oddInvSum p B (d + 1) - (K : ℚ) * A (d + 1) := by
    dsimp only [A, oddInvSum]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun he =>
      (mem_oddUnits.mp hj).2.2 (by simp [he])
    have hKj0 : (K : ℚ) + (j : ℚ) ≠ 0 := by positivity
    push_cast
    have hfrac : ((K : ℚ) + j)⁻¹ = (j : ℚ)⁻¹ -
        (K : ℚ) * (j : ℚ)⁻¹ * ((K : ℚ) + j)⁻¹ := by
      field_simp [hj0, hKj0]; ring
    calc
      _ = ((j : ℚ)⁻¹) ^ d * ((j : ℚ)⁻¹ -
          (K : ℚ) * (j : ℚ)⁻¹ * ((K : ℚ) + j)⁻¹) := by rw [← hfrac]
      _ = _ := by rw [pow_succ]; ring
  have hBase (d : ℕ) : ValGE p ((k - 1 : ℕ) : ℤ) (oddInvSum p B d) := by
    apply lower_even_oddInvSum hp2 hBE
    simpa only [Nat.sub_add_cancel hk] using hB
  have hA2 : ValGE p ((k - 1 : ℕ) : ℤ) (A 2) := by
    have hs : ValGE p 1 (-(K : ℚ)) := hiK.neg.mono (by omega)
    refine shifted_lower_of_step A (a := 1) (s := -(K : ℚ)) one_ne_zero
      (by simpa using ValGE.integral_nat (p := p) 1) hs hInt ?_ hBase 2
    intro d
    rw [one_mul, h_step d]
    ring
  have hS1 : ValGE p (2 * (k : ℤ)) (oddInvSum p B 1) := by
    have hTwoInv : ValGE p 0 (2 : ℚ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using ValGE.unit_inv_nat hp2
    have hTwice : ValGE p (2 * (k : ℤ)) (2 * oddInvSum p B 1) := by
      rw [← even_linear_prefix hBp hBE]
      exact linear_valGE hp5 hk hB
    exact ValGE.cancel_unit (by decide) hTwoInv hTwice
  have hS2 : ValGE p (k : ℤ) (oddInvSum p B 2) := odd_unit_invSq hp5 hk hB
  have hFinal : ValGE p ((k : ℤ) + i) (A 0) := by
    have hA : A 0 = oddInvSum p B 1 - (K : ℚ) * oddInvSum p B 2 + (K : ℚ) ^ 2 * A 2 := by
      rw [h_step 0, h_step 1]
      ring
    rw [hA]
    have hvK2 := (hiK.mul hiK).mul hA2
    have hh := (hS1.mono (show (k : ℤ) + i ≤ 2 * (k : ℤ) by omega)).sub
      ((hiK.mul hS2).mono (show (k : ℤ) + i ≤ (i : ℤ) + k by omega))
    apply hh.add
    rw [pow_two]
    exact hvK2.mono (by omega)
  have hCoeff := (ValGE.integral_nat (p := p) 2).mul hFinal
  rw [even_linear_prefix (dvd_add hKp hBp) (hE.add hBE),
    even_linear_prefix hKp hE, ← mul_sub, odd_inv_block hKp hE]
  simpa only [A, pow_zero, one_mul, zero_add, Nat.cast_ofNat] using hCoeff

end OMA.SchroderTower

end

section

open PowerSeries

namespace OMA.SchroderTower

private abbrev QSeriesSchroderMixedTail := PowerSeries ℚ

private theorem reciprocal_power_val {p : ℕ} [Fact p.Prime] (d : ℕ) :
    ValGE p (-(d : ℤ)) (((p : ℚ) ^ d)⁻¹) := by
  right
  rw [padicValRat.inv, padicValRat.pow, padicValRat.self (Fact.out : p.Prime).one_lt, mul_one]

/-- Remove p^(2i) from the linear moment, apply the periodic-product bound,
and restore the factor p^i belonging to the mixed moment. -/
theorem mixed_tail_of_linear_period {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hV : SeriesValGE p 0 (logDefect p)) {k i j : ℕ} (hi : 0 < i) (hik : i < k)
    (hj : 4 ≤ j)
    (hperiod : ∀ K : ℕ, p ^ i ∣ K →
      ValGE p ((k : ℤ) + i)
        ((Hrat * logDefect p).coeff (K + 2 * p ^ k) - (Hrat * logDefect p).coeff K)) :
    ValGE p (k : ℤ) (coeff j (((1 - X ^ 2) ^ 2) * mixed p k i)) := by
  let F := cartier (p ^ i) (Hrat * logDefect p)
  let c : ℚ := ((p : ℚ) ^ (2 * i))⁻¹
  let W : QSeriesSchroderMixedTail := C c * F
  let Q := p ^ (k - i)
  have hp : Nat.Prime p := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hQ : Q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hc : ValGE p (-(2 * (i : ℤ))) c := by
    simpa only [c, Nat.cast_mul, Nat.cast_ofNat] using reciprocal_power_val (p := p) (2 * i)
  have hW : SeriesValGE p 0 W := by
    intro x
    rw [show W = C c * F from rfl, coeff_C_mul]
    simpa only [neg_add_cancel] using hc.mul (uniform_linear hp5 i hi x)
  have hPeriod : StridePeriodic p ((k - i : ℕ) : ℤ) Q W := by
    intro x
    have hPow : p ^ i * Q = p ^ k := by
      dsimp only [Q]
      rw [← pow_add, Nat.add_sub_of_le hik.le]
    have harg : p ^ i * (2 * Q + x) = p ^ i * x + 2 * p ^ k := by
      calc
        _ = p ^ i * x + 2 * (p ^ i * Q) := by ring
        _ = _ := by rw [hPow]
    have hL := hperiod (p ^ i * x) (dvd_mul_right _ _)
    simp only [W, coeff_C_mul, ← mul_sub, F, coeff_cartier, harg]
    convert hc.mul hL using 1
    rw [Nat.cast_sub hik.le]
    ring
  have hVPeriod : StridePeriodic p ((k - i : ℕ) : ℤ) Q (logDefect p) :=
    logDefect_stride_period (Nat.sub_pos_of_lt hik)
  have hProd := periodic_cartier_product_tail hQ hV hW hVPeriod hPeriod j hj
  have hScale : mixed p k i = C (2 * (p : ℚ) ^ i) * cartier Q (logDefect p * W) := by
    unfold mixed
    change C (2 / (p : ℚ) ^ i) * cartier Q (logDefect p * F) =
      C (2 * (p : ℚ) ^ i) * cartier Q (logDefect p * (C c * F))
    rw [mul_left_comm (logDefect p), cartier_C_mul, ← mul_assoc, ← map_mul]
    have hC : (2 * (p : ℚ) ^ i) * c = 2 / (p : ℚ) ^ i := by
      dsimp only [c]
      rw [show 2 * i = i * 2 by omega, pow_mul]
      field_simp [pow_ne_zero i hp0]
    rw [hC]
  rw [hScale, mul_left_comm, coeff_C_mul]
  have hS : ValGE p (i : ℤ) (2 * (p : ℚ) ^ i) := by
    simpa only [zero_add, Nat.cast_ofNat] using
      (ValGE.integral_nat (p := p) 2).mul (ValGE.p_pow (p := p) i)
  convert hS.mul hProd using 1
  rw [Nat.cast_sub hik.le]
  ring

end OMA.SchroderTower

end

section

open Finset PowerSeries
open scoped BigOperators

namespace OMA.SchroderTower

variable {p : ℕ} [Fact p.Prime]

private theorem inv_sub_of_int_gap {a b : ℤ} {T k : ℕ} (hk : 0 < k) (hT : p^k ∣ T)
    (heq : a-b=(T : ℤ)) (hb : ¬(p : ℤ) ∣ b) :
    ValGE p (k : ℤ) ((a : ℚ)⁻¹ - (b : ℚ)⁻¹) := by
  have hTp : (p : ℤ) ∣ (T : ℤ) := by
    exact_mod_cast (dvd_pow_self p hk.ne').trans hT
  have ha : ¬(p : ℤ) ∣ a := by
    intro h
    have hba : a-(T : ℤ) = b := by omega
    exact hb (hba ▸ dvd_sub h hTp)
  have ha0 : (a : ℚ) ≠ 0 := by
    exact_mod_cast (fun h : a = 0 => ha (by simp [h]))
  have hb0 : (b : ℚ) ≠ 0 := by
    exact_mod_cast (fun h : b = 0 => hb (by simp [h]))
  have hc : (b : ℚ)-(a : ℚ) = -(T : ℚ) := by
    have hcast : (a : ℚ)-(b : ℚ) = (T : ℚ) := by exact_mod_cast heq
    linarith
  have hv : ValGE p (k : ℤ) ((b : ℚ)-(a : ℚ)) := by
    rw [hc]
    exact (ValGE.of_dvd_nat hT).neg
  exact ValGE.inv_sub_inv ha0 hb0 (ValGE.unit_inv_int ha) (ValGE.unit_inv_int hb) hv

private def shiftedTerm (p a j : ℕ) : ℚ :=
  if Odd j ∧ ¬p∣j then (j : ℚ)⁻¹*(2*(j : ℚ)-(a : ℚ))⁻¹ else 0

private theorem shifted_one_range (p K a : ℕ) :
    shiftedInvSum p K a 1 = ∑ j ∈ range K, shiftedTerm p a j := by
  simp [shiftedInvSum, oddUnits, shiftedTerm, sum_filter]

/-- Shifting both the cutoff and its reciprocal parameter by an even
multiple of p^k leaves the harmonic sum unchanged modulo p^k. -/
theorem shifted_period (hp5 : 5 ≤ p) {s T k : ℕ} (hk : 0 < k) (hs : p ∣ s)
    (hTe : Even T) (hT : p^k ∣ T) :
    ValGE p (k : ℤ) (shiftedInvSum p (T+s) (T+s) 1 - shiftedInvSum p s s 1) := by
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hTp := (dvd_pow_self p hk.ne').trans hT
  have hTs : p ∣ T+s := dvd_add hTp hs
  have hmain := shifted_even_order hp5 hTe hk hT hTs
  have htail : ValGE p (k : ℤ)
      ((∑ j ∈ range s, shiftedTerm p (T+s) (T+j)) -
        ∑ j ∈ range s, shiftedTerm p s j) := by
    apply ValGE.sum_sub
    intro j _
    have hpar : Odd (T+j) ↔ Odd j := by
      have ht := Nat.even_iff.mp hTe
      simp only [Nat.odd_iff]
      omega
    have hdiv : p ∣ T+j ↔ p ∣ j := by
      constructor
      · intro h
        simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h hTp
      · exact dvd_add hTp
    by_cases hj : Odd j ∧ ¬p∣j
    · have hju := hj.2
      have htu : ¬p∣T+j := fun h => hju (hdiv.mp h)
      have hjo : Odd (T+j) ∧ ¬p∣T+j := ⟨hpar.mpr hj.1, htu⟩
      have hjz : ¬(p : ℤ) ∣ (j : ℤ) := by exact_mod_cast hju
      have h₁ : ValGE p (k : ℤ) (((T+j : ℕ) : ℚ)⁻¹ - (j : ℚ)⁻¹) := by
        have heq : ((T+j : ℕ) : ℤ)-(j : ℤ)=(T : ℤ) := by push_cast; ring
        simpa using inv_sub_of_int_gap hk hT heq hjz
      have h₂ : ValGE p (k : ℤ)
          ((2*((T+j : ℕ) : ℚ)-((T+s : ℕ) : ℚ))⁻¹ - (2*(j : ℚ)-(s : ℚ))⁻¹) := by
        have heq : (2*((T+j : ℕ) : ℤ)-((T+s : ℕ) : ℤ)) -
            (2*(j : ℤ)-(s : ℤ)) = (T : ℤ) := by push_cast; ring
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
          inv_sub_of_int_gap hk hT heq (shifted_inv_unit hp2 hs hju)
      have ha := h₁.mul (shifted_inv_integral hp2 hTs htu)
      have hb := (ValGE.unit_inv_nat hju).mul h₂
      simp only [add_zero, zero_add] at ha hb
      simp only [shiftedTerm, if_pos hj, if_pos hjo]
      convert ha.add hb using 1
      ring
    · have hshift : ¬(Odd (T+j) ∧ ¬p∣T+j) := fun h =>
        hj ⟨hpar.mp h.1, fun h' => h.2 (hdiv.mpr h')⟩
      simp only [shiftedTerm, if_neg hj, if_neg hshift, sub_zero]
      exact ValGE.zero (p := p) _
  rw [shifted_one_range] at hmain
  rw [shifted_one_range, shifted_one_range, sum_range_add]
  convert hmain.add htail using 1
  ring

private theorem linear_shifted_coeff' {K : ℕ} (hp2 : ¬p ∣ 2) (hK : p ∣ K) (ho : Odd K) :
    (Hrat*logDefect p).coeff K = -2*(K : ℚ)*shiftedInvSum p K K 1 := by
  rw [linear_odd_coeff hp2 hK ho, shiftedInvSum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_one]
  ring

/-- A shift by an even multiple of p^k preserves the odd linear coefficient
modulo p^(k+i) whenever its index is already a multiple of p^i. -/
theorem odd_linear_period (hp5 : 5 ≤ p) {s T i k : ℕ} (hi : 0 < i) (hik : i ≤ k)
    (hso : Odd s) (hs : p^i ∣ s) (hTe : Even T) (hT : p^k ∣ T) :
    ValGE p ((k : ℤ)+i) ((Hrat*logDefect p).coeff (T+s) - (Hrat*logDefect p).coeff s) := by
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hk : 0 < k := by omega
  have hsp := (dvd_pow_self p hi.ne').trans hs
  have hTi := (pow_dvd_pow p hik).trans hT
  have hTsp := dvd_add ((dvd_pow_self p hk.ne').trans hT) hsp
  have hTo : Odd (T+s) := hTe.add_odd hso
  have hshift := shifted_period hp5 hk hsp hTe hT
  have hself := shifted_self_order hp5 hi (dvd_add hTi hs)
  have h₁ := (ValGE.of_dvd_nat hT).mul hself
  have h₂ : ValGE p ((k : ℤ)+i)
      ((s : ℚ)*(shiftedInvSum p (T+s) (T+s) 1 - shiftedInvSum p s s 1)) := by
    simpa only [add_comm] using (ValGE.of_dvd_nat hs).mul hshift
  have ht := (ValGE.integral_nat (p := p) 2).neg.mul (h₁.add h₂)
  simp only [Nat.cast_ofNat, zero_add] at ht
  rw [linear_shifted_coeff' hp2 hTsp hTo, linear_shifted_coeff' hp2 hsp hso]
  convert ht using 1
  push_cast
  ring

theorem odd_linear_period_cartier (hp5 : 5 ≤ p) {i k n : ℕ} (hi : 0 < i) (hik : i ≤ k)
    (hn : Odd n) :
    ValGE p ((k : ℤ)+i)
      ((cartier (p^i) (Hrat*logDefect p)).coeff (n+2*p^(k-i)) -
        (cartier (p^i) (Hrat*logDefect p)).coeff n) := by
  have hp : p.Prime := Fact.out
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hs : p^i∣p^i*n := dvd_mul_right _ _
  have hso : Odd (p^i*n) := hpo.pow.mul hn
  have hT : p^k∣2*p^k := dvd_mul_left _ _
  have hTe : Even (2*p^k) := even_two.mul_right _
  rw [coeff_cartier, coeff_cartier]
  have heq : p^i*(n+2*p^(k-i))=2*p^k+p^i*n := by
    rw [Nat.mul_add]
    have hp' : p^i*p^(k-i)=p^k := by rw [← pow_add, add_comm i, Nat.sub_add_cancel hik]
    calc
      p^i*n+p^i*(2*p^(k-i)) = 2*(p^i*p^(k-i))+p^i*n := by ring
      _ = _ := by rw [hp']
  rw [heq]
  exact odd_linear_period hp5 hi hik hso hs hTe hT

end OMA.SchroderTower

end

section

open PowerSeries

namespace OMA.SchroderTower

/-- Every mixed term has a numerator of degree at most three modulo p^k
over the common denominator. -/
theorem mixed_tail {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {k i j : ℕ}
    (hi : 0 < i) (hik : i < k) (hj : 4 ≤ j) :
    ValGE p (k : ℤ) (coeff j (((1 - X ^ 2) ^ 2) * mixed p k i)) := by
  refine mixed_tail_of_linear_period hp5 val_series_logDefect hi hik hj ?_
  intro K hK
  by_cases h : Odd K
  · have hT : p ^ k ∣ 2 * p ^ k := ⟨2, by ring⟩
    have hE : Even (2 * p ^ k) := ⟨p ^ k, by omega⟩
    simpa only [Nat.add_comm (2 * p ^ k) K] using
      odd_linear_period hp5 hi hik.le h hK hE hT
  · exact even_linear_period hp5 hi hik hK (Nat.even_iff.mpr (Nat.not_odd_iff.mp h))

end OMA.SchroderTower

end

section

namespace OMA.SchroderTower

open Finset PowerSeries
open scoped BigOperators

private theorem cleared_quadratic_tail {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (k j : ℕ) (hk : 0 < k) (hj : 4 ≤ j) :
    ValGE p (k : ℤ) (coeff j (quadraticDenominator * quadratic p k)) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two (by omega)
  let U := reflectedLogBlock p (p ^ k)
  obtain ⟨Q, hQ⟩ := reflectedLogBlock_den_dvd (p := p) hodd hk
  have hP : 0 < p ^ k := pow_pos hp.pos _
  have hU : U = ((1 - Polynomial.X) * (1 + Polynomial.X ^ 2)) * Q := hQ
  have pure := pure_tail_of_block U (pureNumerator U Q)
    (reflectedLogBlock_approx (p := p) hk) (Hrat_mul_block_sq hU)
    (pure_numerator_natDegree_lt hP hU (reflectedLogBlock_natDegree_lt p (p ^ k) hP)) j hj
  rw [quadratic, mul_add, map_add, Finset.mul_sum, map_sum]
  refine pure.add (ValGE.sum _ _ (fun i hi => ?_))
  have hi' := Finset.mem_Ico.mp hi
  simpa only [quadraticDenominator] using mixed_tail hp5 (by omega : 0 < i) hi'.2 hj

/-- The cubic supercongruence for the common integral Schröder coefficient. -/
theorem bulk_dvd (r p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (p : ℤ) ^ (3 * k) ∣ bulk r (p ^ k * n) - bulk r (p ^ (k - 1) * n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact bulk_dvd_of_quadratic_tail r p n k hp hp5 hk (cleared_quadratic_tail hp5)

end OMA.SchroderTower

end

section

theorem OMA.solution : type_of% @OMA.S_oeis_a333090.main := by
  apply OMA.SchroderAdapter.registered090
  intro p n k hp hp5 hk
  simpa only [Nat.mul_comm n] using OMA.SchroderTower.bulk_dvd 1 p n k hp hp5 hk

end
