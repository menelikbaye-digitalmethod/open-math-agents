import OMAStatements.S_oeis_a268369

-- Problem: A268369 Mathar recurrence: a(n) = [y^n] T_n(y)^3 and a cubic-form Euler certificate
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a268369.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A268369

noncomputable section

open Polynomial

abbrev RowPoly := Polynomial ℚ
abbrev BiPoly := Polynomial RowPoly

def step : BiPoly := X^2 + X + C X

def row (n : ℕ) : RowPoly := (step^n).coeff n

def innerD : Derivation ℚ BiPoly BiPoly :=
  PolynomialModule.equivPolynomialSelf.compDer derivative'.mapCoeffs

theorem innerD_coeff (p : BiPoly) (k : ℕ) :
    (innerD p).coeff k = derivative (p.coeff k) := rfl

theorem innerD_step : innerD step = 1 := by
  have hx : innerD (X : BiPoly) = 0 := by
    change PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs X) = 0
    rw [Derivation.mapCoeffs_X, map_zero]
  have hy : innerD (C (X : RowPoly)) = 1 := by
    ext i
    rw [innerD_coeff, coeff_C]
    split_ifs with h <;> simp_all [coeff_one]
  simp [step, Derivation.leibniz, pow_two, hx, hy]

theorem innerD_pow (j : ℕ) :
    innerD (step^(j+1)) = C ((j:RowPoly)+1) * step^j := by
  rw [Derivation.leibniz_pow, innerD_step]
  simp [Nat.cast_succ, nsmul_eq_mul, smul_eq_mul]

theorem outerD_step : derivative step = 2*X+1 := by
  simp only [step, map_add, derivative_pow, derivative_X, derivative_C, Nat.reduceSub,
    pow_one, mul_one, add_zero, map_ofNat, Nat.cast_ofNat]

theorem outer_balance (k : ℕ) (g : BiPoly) :
    (X * derivative g - C (k:RowPoly) * g).coeff k = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, Nat.cast_succ]
    ring

theorem rowDiff (j : ℕ) :
    2*X*derivative (row (j+1)) = ((j:RowPoly)+1)*(row (j+1)-row j) := by
  have h : X*derivative (step^(j+1)) - C ((j:RowPoly)+1)*step^(j+1) =
      C ((j:RowPoly)+1)*step^(j+1) -
      C ((j:RowPoly)+1)*(X*step^j) -
      C (2*(X:RowPoly)) * innerD (step^(j+1)) := by
    rw [innerD_pow, derivative_pow_succ, outerD_step, pow_succ]
    simp only [map_mul, map_ofNat]
    unfold step
    ring
  have hz := outer_balance (j+1) (step^(j+1))
  rw [Nat.cast_succ, h] at hz
  simp only [coeff_sub, coeff_C_mul, coeff_X_mul, innerD_coeff] at hz
  unfold row
  linear_combination -hz

theorem rowThree (j : ℕ) :
    ((j:RowPoly)+2)*row (j+2) = (2*(j:RowPoly)+3)*row (j+1) -
      ((j:RowPoly)+1)*(1-4*X)*row j := by
  let g : BiPoly := (X^2-C (X:RowPoly))*step^(j+1)
  have h : X*derivative g - C ((j:RowPoly)+2)*g =
      C ((j:RowPoly)+2)*step^(j+2) -
      C (2*(j:RowPoly)+3)*(X*step^(j+1)) +
      C (((j:RowPoly)+1)*(1-4*X))*(X^2*step^j) := by
    dsimp [g]
    rw [derivative_mul, derivative_sub, derivative_C, derivative_pow_succ step j, outerD_step]
    simp only [derivative_pow, derivative_X, Nat.reduceSub, pow_one, mul_one,
      sub_zero, map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast]
    rw [show j+2 = (j+1)+1 by omega, pow_succ step (j+1), pow_succ step j]
    unfold step
    ring
  have hz := outer_balance (j+2) g
  rw [Nat.cast_add, Nat.cast_ofNat, h] at hz
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul] at hz
  unfold row
  linear_combination hz

def occurrences {n : ℕ} (b : Fin n → Fin 3) (v : Fin 3) : ℕ :=
  ∑ k, if b k = v then 1 else 0

def weight {n : ℕ} (b : Fin n → Fin 3) : ℕ := ∑ k, (b k : ℕ)

def total {n : ℕ} (A : Fin 3 → Fin n → Fin 3) (v : Fin 3) : ℕ :=
  ∑ i, occurrences (A i) v

theorem occurrences_sum {n : ℕ} (b : Fin n → Fin 3) :
    occurrences b 0 + occurrences b 1 + occurrences b 2 = n := by
  unfold occurrences
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _k : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro k _
      generalize b k = v
      fin_cases v <;> decide
    _ = _ := by simp

theorem weight_sum {n : ℕ} (b : Fin n → Fin 3) :
    weight b = occurrences b 1 + 2*occurrences b 2 := by
  unfold weight occurrences
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  generalize b k = v
  fin_cases v <;> decide

theorem total_card {n : ℕ} (A : Fin 3 → Fin n → Fin 3) (v : Fin 3) :
    (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = total A v := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rfl

theorem array_conditions {n : ℕ} (A : Fin 3 → Fin n → Fin 3) :
    ((∀ v, total A v = n) ∧ (∀ i j, weight (A i) = weight (A j))) ↔
    ((∀ i, weight (A i) = n) ∧ total A 0 = n) := by
  have w₀ := weight_sum (A 0)
  have w₁ := weight_sum (A 1)
  have w₂ := weight_sum (A 2)
  constructor
  · rintro ⟨hc, hw⟩
    have h₁ := hc 1
    have h₂ := hc 2
    simp only [total, Fin.sum_univ_three] at h₁ h₂
    have e₁ := hw 1 0
    have e₂ := hw 2 0
    have e₀ : weight (A 0) = n := by omega
    exact ⟨fun i => (hw i 0).trans e₀, hc 0⟩
  · rintro ⟨hw, hz⟩
    refine ⟨?_, fun i j => (hw i).trans (hw j).symm⟩
    have h (i : Fin 3) : occurrences (A i) 0 = occurrences (A i) 2 := by
      have := occurrences_sum (A i)
      have hh := weight_sum (A i)
      rw [hw] at hh
      omega
    have h₀ := hw 0
    have h₁ := hw 1
    have h₂ := hw 2
    have e₀ := h 0
    have e₁ := h 1
    have e₂ := h 2
    intro v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> decide
    rcases hv with rfl | rfl | rfl <;> simp only [total, Fin.sum_univ_three] at hz ⊢ <;> omega

def letter (v : Fin 3) : BiPoly :=
  C ((X : RowPoly) ^ (if v = 0 then 1 else 0 : ℕ)) * X^(v:ℕ)

theorem sum_letters : ∑ v : Fin 3, letter v = step := by
  simp [Fin.sum_univ_three, letter, step]
  ring

theorem row_expansion (n : ℕ) :
    row n = ∑ b : Fin n → Fin 3, if weight b = n then X^(occurrences b 0) else 0 := by
  classical
  have h : step^n = ∏ _i : Fin n, ∑ v : Fin 3, letter v := by simp [sum_letters]
  rw [Fintype.prod_sum] at h
  have term (b : Fin n → Fin 3) : ∏ i, letter (b i) =
      C ((X : RowPoly)^(occurrences b 0)) * X^(weight b) := by
    simp only [letter, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      occurrences, weight]
  simp_rw [term] at h
  unfold row
  rw [h, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro b _
  rw [coeff_C_mul_X_pow]
  simp [eq_comm]

theorem diagonal_count (n : ℕ) :
    ((row n)^3).coeff n = (OMA.S_oeis_a268369.a n : ℚ) := by
  classical
  let w (b : Fin n → Fin 3) : RowPoly := if weight b = n then X^(occurrences b 0) else 0
  have pp : (row n)^3 = ∏ _i : Fin 3, ∑ b : Fin n → Fin 3, w b := by
    simp [← row_expansion, w]
  rw [Fintype.prod_sum] at pp
  have term (A : Fin 3 → Fin n → Fin 3) : ∏ i, w (A i) =
      if ∀ i, weight (A i) = n then X^(total A 0) else 0 := by
    split_ifs with h
    · simp only [w, if_pos (h _), Finset.prod_pow_eq_pow_sum, total]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi])
  simp_rw [term] at pp
  rw [pp, finsetSum_coeff]
  unfold OMA.S_oeis_a268369.a
  rw [Finset.filter_filter, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro A _
  simp only [total_card]
  change _ = if (∀ v, total A v = n) ∧ (∀ i j, weight (A i) = weight (A j)) then (1:ℚ) else 0
  simp only [array_conditions]
  by_cases h : ∀ i, weight (A i) = n
  · rw [if_pos h]
    simp [h, coeff_X_pow, eq_comm]
  · rw [if_neg h]
    simp [h]

end
end A268369

namespace A268369
noncomputable section
open Polynomial

section
variable {R : Type*} [CommRing R]

def r0 (n : R) : R := 1057*n^2-3473*n+2902
def r1 (n : R) : R := -(n-1)*(14798*n^5-63420*n^4+104199*n^3-81821*n^2+31698*n-4968)
def r2 (n : R) : R := -235711*n^6+1717323*n^5-5084885*n^4+7773081*n^3-6422772*n^2+2716308*n-472176
def r3 (n : R) : R := -96*(6*n-11)*(6*n-13)*(1057*n^2-1359*n+486)*(n-2)^2

def stepQ (n y v w : R) : R := (2*n-3)*(v+w)-(n-2)*(1-4*y)*v
def stepR (n y v w : R) : R := (2*n-1)*stepQ n y v w-(n-1)^2*(1-4*y)*(v+w)
def rG (n y v w : R) : R :=
  4*n*r0 n*(stepR n y v w)^3 + 4*r1 n*y*(stepQ n y v w)^3 +
  4*(n-1)^3*(r2 n*y^2*(v+w)^3 + r3 n*y^3*v^3)
def ca00 (n : R) : R := 4 * (-n^3*(n - 1)^3*(1057*n^2 - 3473*n + 2902))
def ca01 (n : R) : R := 2 * (-3*n^2*(n - 1)^2*(7*n^2 - 15*n + 6)*(1057*n^2 - 3473*n + 2902))
def ca02 (n : R) : R := 2 * (-3*n*(n - 1)*(1057*n^2 - 3473*n + 2902)*(25*n^4 - 108*n^3 + 161*n^2 - 96*n + 20))
def ca03 (n : R) : R := 1 * (-(1057*n^2 - 3473*n + 2902)*(183*n^6 - 1197*n^5 + 3117*n^4 - 4113*n^3 + 2898*n^2 - 1044*n + 152))
def ca10 (n : R) : R := 4 * (-(n - 1)^2*(39109*n^6 - 222574*n^5 + 443802*n^4 - 341056*n^3 + 43189*n^2 + 36666*n - 4968))
def ca11 (n : R) : R := 2 * (-3*(n - 1)*(206115*n^7 - 1633820*n^6 + 5192228*n^5 - 8389526*n^4 + 7148961*n^3 - 2934238*n^2 + 378312*n + 39744))
def ca12 (n : R) : R := 4 * (-3*(215628*n^8 - 2181950*n^7 + 9394553*n^6 - 22426360*n^5 + 32377356*n^4 - 28875144*n^3 + 15513891*n^2 - 4597118*n + 577200))
def ca13 (n : R) : R := 2 * (-(216685*n^8 - 2244615*n^7 + 9807420*n^6 - 23557954*n^5 + 33938937*n^4 - 29958171*n^3 + 15803202*n^2 - 4555752*n + 548304))
def ca20 (n : R) : R := 4 * (-2*(n - 1)*(245224*n^7 - 2049825*n^6 + 6782724*n^5 - 11200516*n^4 + 9384546*n^3 - 3309195*n^2 - 56214*n + 214920))
def ca21 (n : R) : R := 4 * (-6*(392147*n^8 - 4213202*n^7 + 19140319*n^6 - 47986074*n^5 + 72519165*n^4 - 67554486*n^3 + 37854401*n^2 - 11677158*n + 1521000))
def ca22 (n : R) : R := 4 * (-6*(48622*n^8 - 674517*n^7 + 3580369*n^6 - 9909876*n^5 + 15912796*n^4 - 15297985*n^3 + 8636273*n^2 - 2624098*n + 326472))
def ca23 (n : R) : R := 4 * (2*(n - 1)^3*(68705*n^5 - 363155*n^4 + 699765*n^3 - 584973*n^2 + 207666*n - 42504))
def ca30 (n : R) : R := 4 * (-32*(31710*n^8 - 440316*n^7 + 2418651*n^6 - 7041299*n^5 + 12024133*n^4 - 12410459*n^3 + 7593024*n^2 - 2528280*n + 351864))
def ca31 (n : R) : R := 4 * (96*(27482*n^8 - 238278*n^7 + 871977*n^6 - 1764464*n^5 + 2179632*n^4 - 1712931*n^3 + 855684*n^2 - 253536*n + 34920))
def ca32 (n : R) : R := 4 * (384*(n - 1)^3*(1057*n^2 - 3473*n + 2902)*(4*n^3 - 12*n^2 + 10*n - 3))
def ca33 (n : R) : R := 4 * (128*(n - 1)^6*(1057*n^2 - 3473*n + 2902))
def ca40 (n : R) : R := 4 * (-128*(n - 2)^3*(14798*n^5 - 63420*n^4 + 104199*n^3 - 81821*n^2 + 31698*n - 4968))

def fH (n y v w : R) : R :=
  ca00 n*v^3 +
  ca01 n*v^2*w +
  ca02 n*v*w^2 +
  ca03 n*w^3 +
  ca10 n*y*v^3 +
  ca11 n*y*v^2*w +
  ca12 n*y*v*w^2 +
  ca13 n*y*w^3 +
  ca20 n*y^2*v^3 +
  ca21 n*y^2*v^2*w +
  ca22 n*y^2*v*w^2 +
  ca23 n*y^2*w^3 +
  ca30 n*y^3*v^3 +
  ca31 n*y^3*v^2*w +
  ca32 n*y^3*v*w^2 +
  ca33 n*y^3*w^3 +
  ca40 n*y^4*v^3

def fY (n y v w : R) : R :=
  ca10 n*v^3 +
  ca11 n*v^2*w +
  ca12 n*v*w^2 +
  ca13 n*w^3 +
  2*ca20 n*y*v^3 +
  2*ca21 n*y*v^2*w +
  2*ca22 n*y*v*w^2 +
  2*ca23 n*y*w^3 +
  3*ca30 n*y^2*v^3 +
  3*ca31 n*y^2*v^2*w +
  3*ca32 n*y^2*v*w^2 +
  3*ca33 n*y^2*w^3 +
  4*ca40 n*y^3*v^3

def fV (n y v w : R) : R :=
  3*ca00 n*v^2 +
  2*ca01 n*v*w +
  ca02 n*w^2 +
  3*ca10 n*y*v^2 +
  2*ca11 n*y*v*w +
  ca12 n*y*w^2 +
  3*ca20 n*y^2*v^2 +
  2*ca21 n*y^2*v*w +
  ca22 n*y^2*w^2 +
  3*ca30 n*y^3*v^2 +
  2*ca31 n*y^3*v*w +
  ca32 n*y^3*w^2 +
  3*ca40 n*y^4*v^2

def fW (n y v w : R) : R :=
  ca01 n*v^2 +
  2*ca02 n*v*w +
  3*ca03 n*w^2 +
  ca11 n*y*v^2 +
  2*ca12 n*y*v*w +
  3*ca13 n*y*w^2 +
  ca21 n*y^2*v^2 +
  2*ca22 n*y^2*v*w +
  3*ca23 n*y^2*w^2 +
  ca31 n*y^3*v^2 +
  2*ca32 n*y^3*v*w +
  3*ca33 n*y^3*w^2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem certSymbolic (n y v w : R) :
  2*(1-4*y)*(y*fY n y v w - n*fH n y v w) +
  ((n-2)*w-4*(n-3)*y*v)*fV n y v w +
  (-4*y*((n-2)*w-(n-3)*v))*fW n y v w =
    2*(1-4*y)*rG n y v w := by
  unfold fY fH fV fW rG stepR stepQ r0 r1 r2 r3 ca00 ca01 ca02 ca03 ca10 ca11 ca12 ca13 ca20 ca21 ca22 ca23 ca30 ca31 ca32 ca33 ca40
  ring

end

abbrev RP := Polynomial ℚ

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem derivH (n v w : RP) (hc : derivative n = 0) :
    derivative (fH n X v w) =
      fY n X v w + derivative v*fV n X v w + derivative w*fW n X v w := by
  have e00 : derivative (ca00 n) = 0 := by simp [ca00, derivative_mul, derivative_pow, hc]
  have e01 : derivative (ca01 n) = 0 := by simp [ca01, derivative_mul, derivative_pow, hc]
  have e02 : derivative (ca02 n) = 0 := by simp [ca02, derivative_mul, derivative_pow, hc]
  have e03 : derivative (ca03 n) = 0 := by simp [ca03, derivative_mul, derivative_pow, hc]
  have e10 : derivative (ca10 n) = 0 := by simp [ca10, derivative_mul, derivative_pow, hc]
  have e11 : derivative (ca11 n) = 0 := by simp [ca11, derivative_mul, derivative_pow, hc]
  have e12 : derivative (ca12 n) = 0 := by simp [ca12, derivative_mul, derivative_pow, hc]
  have e13 : derivative (ca13 n) = 0 := by simp [ca13, derivative_mul, derivative_pow, hc]
  have e20 : derivative (ca20 n) = 0 := by simp [ca20, derivative_mul, derivative_pow, hc]
  have e21 : derivative (ca21 n) = 0 := by simp [ca21, derivative_mul, derivative_pow, hc]
  have e22 : derivative (ca22 n) = 0 := by simp [ca22, derivative_mul, derivative_pow, hc]
  have e23 : derivative (ca23 n) = 0 := by simp [ca23, derivative_mul, derivative_pow, hc]
  have e30 : derivative (ca30 n) = 0 := by simp [ca30, derivative_mul, derivative_pow, hc]
  have e31 : derivative (ca31 n) = 0 := by simp [ca31, derivative_mul, derivative_pow, hc]
  have e32 : derivative (ca32 n) = 0 := by simp [ca32, derivative_mul, derivative_pow, hc]
  have e33 : derivative (ca33 n) = 0 := by simp [ca33, derivative_mul, derivative_pow, hc]
  have e40 : derivative (ca40 n) = 0 := by simp [ca40, derivative_mul, derivative_pow, hc]
  simp only [fH,fY,fV,fW, map_add, derivative_mul, derivative_pow, derivative_X,
    e00,e01,e02,e03,e10,e11,e12,e13,e20,e21,e22,e23,e30,e31,e32,e33,e40]
  norm_num
  simp only [map_ofNat]
  ring

theorem certEuler (n v w : RP) (hc : derivative n = 0)
    (hv : 2*(1-4*X)*X*derivative v = (n-2)*w-4*(n-3)*X*v)
    (hw : 2*(1-4*X)*X*derivative w = -4*X*((n-2)*w-(n-3)*v)) :
    X*derivative (fH n X v w) - n * fH n X v w = rG n X v w := by
  have hnz : 2*(1-4*X : RP) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    norm_num at h0
  apply mul_left_cancel₀ hnz
  rw [derivH n v w hc]
  linear_combination certSymbolic n X v w + fV n X v w * hv + fW n X v w * hw

theorem rowAlgebra (T : ℕ → RP)
    (hd : ∀ j : ℕ, 2*X*derivative (T (j+1)) = ((j:RP)+1)*(T (j+1)-T j))
    (hr : ∀ j : ℕ, ((j:RP)+2)*T (j+2) = (2*(j:RP)+3)*T (j+1) -
        ((j:RP)+1)*(1-4*X)*T j) (k : ℕ) :
    let n : RP := (k:RP)+4
    let h := fH n X (T (k+1)) (T (k+2)-T (k+1))
    X*derivative h - n*h =
      4*(n-1)^3*(n^4*r0 n*(T (k+4))^3 + r1 n*(X*(T (k+3))^3) +
        r2 n*(X^2*(T (k+2))^3) + r3 n*(X^3*(T (k+1))^3)) := by
  dsimp only
  have d₀ := hd k
  have d₁ := hd (k+1)
  have p₀ := hr k
  have p₁ := hr (k+1)
  have p₂ := hr (k+2)
  push_cast at d₁ p₁ p₂
  let v := T (k+1)
  let u := T (k+2)
  let w := u-v
  let n : RP := (k:RP)+4
  change X*derivative (fH n X v w)-n*fH n X v w = _
  have hc : derivative n = 0 := by simp [n]
  have hv : 2*(1-4*X)*X*derivative v = (n-2)*w-4*(n-3)*X*v := by
    dsimp [v,w,u,n]
    linear_combination (1-4*X)*d₀ - p₀
  have hw : 2*(1-4*X)*X*derivative w = -4*X*((n-2)*w-(n-3)*v) := by
    dsimp [v,w,u,n] at hv ⊢
    rw [map_sub]
    linear_combination (1-4*X)*d₁ - hv
  have hq : (n-1)*T (k+3) = stepQ n X v w := by
    dsimp [stepQ,v,w,u,n]
    linear_combination p₁
  have ht : n*(n-1)*T (k+4) = stepR n X v w := by
    unfold stepR
    rw [← hq]
    dsimp [n,w,u,v]
    linear_combination ((k:RP)+3)*p₂
  rw [certEuler n v w hc hv hw]
  change rG n X v w = 4*(n-1)^3*_
  unfold rG
  rw [← ht, ← hq]
  have hwv : v+w=u := by unfold w; ring
  rw [hwv]
  change _ = 4*(n-1)^3*(n^4*r0 n*(T (k+4))^3 + r1 n*(X*(T (k+3))^3) +
    r2 n*(X^2*u^3) + r3 n*(X^3*v^3))
  ring

theorem coeffEuler (k : ℕ) (q : RP) :
    (X*derivative q-((k:RP)+4)*q).coeff (k+4) = 0 := by
  have hc : ((k:RP)+4) = C ((k:ℚ)+4) := by simp [map_ofNat]
  rw [coeff_sub, hc, coeff_C_mul, show k+4=k+3+1 by omega, coeff_X_mul, coeff_derivative]
  push_cast
  ring

theorem rowCoeffShift (T : ℕ → RP)
    (hd : ∀ j : ℕ, 2*X*derivative (T (j+1)) = ((j:RP)+1)*(T (j+1)-T j))
    (hr : ∀ j : ℕ, ((j:RP)+2)*T (j+2) = (2*(j:RP)+3)*T (j+1) -
        ((j:RP)+1)*(1-4*X)*T j) (k : ℕ) :
    let n : ℚ := (k:ℚ)+4
    n^4*r0 n*((T (k+4))^3).coeff (k+4) + r1 n*((T (k+3))^3).coeff (k+3) +
        r2 n*((T (k+2))^3).coeff (k+2) + r3 n*((T (k+1))^3).coeff (k+1) = 0 := by
  have h := congrArg (fun p : RP => p.coeff (k+4)) (rowAlgebra T hd hr k)
  try dsimp only at h
  rw [coeffEuler] at h
  let n : ℚ := (k:ℚ)+4
  have hc : (k:RP)+4 = C n := by simp [n, map_ofNat]
  have h0 : C n^4*r0 (C n : RP) = C (n^4*r0 n) := by simp [map_ofNat, r0]
  have h1 : r1 (C n : RP) = C (r1 n) := by simp [map_ofNat, r1]
  have h2 : r2 (C n : RP) = C (r2 n) := by simp [map_ofNat, r2]
  have h3 : r3 (C n : RP) = C (r3 n) := by simp [map_ofNat, r3]
  have hs : 4*(C n-1 : RP)^3 = C (4*(n-1)^3) := by simp [map_ofNat]
  rw [hc, hs, h0,h1,h2,h3] at h
  simp only [coeff_C_mul,coeff_add] at h
  rw [coeff_X_mul,coeff_X_pow_mul _ 2 (k+2),coeff_X_pow_mul _ 3 (k+1)] at h
  have hp : 0 < n-1 := by dsimp [n]; have := Nat.cast_nonneg (α := ℚ) k; linarith
  have hx : 4*(n-1)^3 ≠ 0 := by positivity
  exact (mul_eq_zero.mp h.symm).resolve_left hx

theorem rowRecurrence (T : ℕ → RP)
    (hd : ∀ j : ℕ, 2*X*derivative (T (j+1)) = ((j:RP)+1)*(T (j+1)-T j))
    (hr : ∀ j : ℕ, ((j:RP)+2)*T (j+2) = (2*(j:RP)+3)*T (j+1) -
        ((j:RP)+1)*(1-4*X)*T j) (n : ℕ) (hn : 4 ≤ n) :
    (n:ℚ)^4*(1057*(n:ℚ)^2-3473*n+2902)*((T n)^3).coeff n -
    ((n:ℚ)-1)*(14798*(n:ℚ)^5-63420*n^4+104199*n^3-81821*n^2+31698*n-4968)*
      ((T (n-1))^3).coeff (n-1) +
    (-235711*(n:ℚ)^6+1717323*n^5-5084885*n^4+7773081*n^3-6422772*n^2+2716308*n-472176)*
      ((T (n-2))^3).coeff (n-2) -
    96*(6*(n:ℚ)-11)*(6*n-13)*(1057*(n:ℚ)^2-1359*n+486)*((n:ℚ)-2)^2*
      ((T (n-3))^3).coeff (n-3) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+4 := ⟨n-4, by omega⟩
  have h := rowCoeffShift T hd hr k
  try dsimp only at h
  unfold r0 r1 r2 r3 at h
  rw [show k+4-1=k+3 by omega, show k+4-2=k+2 by omega, show k+4-3=k+1 by omega]
  push_cast
  linear_combination h

end
end A268369

open A268369 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268369.main := by
  intro n hn
  have h := rowRecurrence row rowDiff rowThree n hn
  simp only [diagonal_count] at h
  exact_mod_cast h
