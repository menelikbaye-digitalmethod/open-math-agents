import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1

/-! The support in Bellaïche–Nicolas (6.18) counts integers with an odd number of
representations by weighted odd squares, conditional only on Jacobi's cube identity. -/

-- uses note #439252

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

def H1 : Prop := ∀ degree : ℕ, PowerSeries.coeff degree (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) =
    if ∃ root : ℕ, 2 * degree = root * (root + 1) then 1 else 0

def H2 : Prop := ∀ bound : ℝ, exp (exp 24) < bound →
  let logHeight := log (log bound)
  ∀ exponent height : ℕ, height + 1 = 2 ^ exponent → 4 ≤ height →
    logHeight ≤ 8 * (height : ℝ) → 4 * ((height : ℝ) - 1) < logHeight →
    let places := range (exponent + 1)
    let count := ((range (⌊bound⌋₊ + 1)).filter fun degree =>
      Odd (((places.finsuppAntidiag degree).filter fun parts =>
        ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)).card
    let order := height - 1
    0.05 * π ^ 2 * bound * (logHeight - log logHeight) ^ order ≤
      (count : ℝ) * ((order.factorial : ℝ) * 4 ^ (order + 1)) * log bound

section Coefficients

private theorem binary_power (series : PowerSeries (ZMod 2)) (exponent : ℕ) :
    series ^ (2 ^ exponent) = PowerSeries.expand (2 ^ exponent) (by positivity) series := by
  have same : iterateFrobenius (ZMod 2) 2 exponent = RingHom.id (ZMod 2) := Subsingleton.elim _ _
  have power := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) series exponent
  rw [same, MvPowerSeries.map_id] at power
  exact power.symm

private theorem triangular_iff (degree : ℕ) :
    (∃ root : ℕ, degree + 1 = (2 * root + 1) ^ 2) ↔
    8 ∣ degree ∧ ∃ root : ℕ, 2 * (degree / 8) = root * (root + 1) := by
  constructor
  · rintro ⟨root, square⟩
    obtain ⟨half, twice⟩ := Nat.two_dvd_mul_add_one root
    have shape : degree = 8 * half := by nlinarith [square, twice]
    subst degree
    exact ⟨dvd_mul_right _ _, root, by simpa using twice.symm⟩
  · rintro ⟨⟨half, rfl⟩, root, triangle⟩
    simp at triangle
    exact ⟨root, by nlinarith [triangle]⟩

private theorem delta_coeff (jacobi : H1) (degree : ℕ) :
    PowerSeries.coeff degree (PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) =
      if ∃ root : ℕ, degree = (2 * root + 1) ^ 2 then 1 else 0 := by
  let euler := PowerSeries.pentagonalSeries (ZMod 2)
  have expanded : euler ^ 24 = PowerSeries.expand 8 (by decide) (euler ^ 3) := by
    calc
      euler ^ 24 = (euler ^ 3) ^ (2 ^ 3) := by rw [← pow_mul]; norm_num
      _ = _ := binary_power _ 3
  change PowerSeries.coeff degree (PowerSeries.X * euler ^ 24) = _
  rw [expanded]
  cases degree with
  | zero =>
    have absent : ¬ ∃ root : ℕ, 0 = (2 * root + 1) ^ 2 := by
      rintro ⟨root, same⟩
      have positive : 0 < (2 * root + 1) ^ 2 := by positivity
      omega
    simp [PowerSeries.coeff_zero_eq_constantCoeff, absent]
  | succ degree =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    change (if 8 ∣ degree then PowerSeries.coeff (degree / 8) (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) else 0) = _
    rw [jacobi]
    by_cases square : ∃ root : ℕ, degree + 1 = (2 * root + 1) ^ 2
    · obtain ⟨divisible, triangle⟩ := (triangular_iff degree).mp square
      simp [divisible, triangle, square]
    · have incompatible := (triangular_iff degree).not.mp square
      by_cases divisible : 8 ∣ degree
      · have triangle : ¬ ∃ root : ℕ, 2 * (degree / 8) = root * (root + 1) :=
          fun witness => incompatible ⟨divisible, witness⟩
        rw [if_pos divisible, if_neg triangle, if_neg square]
      · simp [divisible, square]

private theorem scaled_coeff (jacobi : H1) (place degree : ℕ) :
    PowerSeries.coeff degree ((PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) ^ (4 ^ place)) =
      if ∃ root : ℕ, degree = 4 ^ place * (2 * root + 1) ^ 2 then 1 else 0 := by
  have base : (4 : ℕ) ^ place = 2 ^ (2 * place) := by rw [pow_mul]; norm_num
  conv_lhs => rw [base, binary_power, PowerSeries.coeff_expand, ← base, delta_coeff jacobi]
  by_cases square : ∃ root : ℕ, degree = 4 ^ place * (2 * root + 1) ^ 2
  · obtain ⟨root, same⟩ := square
    have divisible : 4 ^ place ∣ degree := ⟨_, same⟩
    have divided : ∃ root : ℕ, degree / 4 ^ place = (2 * root + 1) ^ 2 :=
      ⟨root, by rw [same, Nat.mul_div_cancel_left _ (by positivity)]⟩
    rw [if_pos divisible, if_pos divided, if_pos ⟨root, same⟩]
  · by_cases divisible : 4 ^ place ∣ degree
    · have missing : ¬ ∃ root : ℕ, degree / 4 ^ place = (2 * root + 1) ^ 2 := by
        rintro ⟨root, same⟩
        exact square ⟨root, by rw [← same, Nat.mul_div_cancel' divisible]⟩
      simp [divisible, missing, square]
    · simp [divisible, square]

private theorem geometric (length : ℕ) : (4 ^ length - 1) / 3 = ∑ place ∈ range length, 4 ^ place := by
  have exactSum : 3 * (∑ place ∈ range length, 4 ^ place) + 1 = 4 ^ length := by
    induction length with
    | zero => simp
    | succ length previous => rw [sum_range_succ, pow_succ]; omega
  omega

private theorem geometric_product (series : PowerSeries (ZMod 2)) (length : ℕ) :
    series ^ (∑ place ∈ range length, 4 ^ place) = ∏ place ∈ range length, series ^ (4 ^ place) := by
  induction length with
  | zero => simp
  | succ length previous => rw [sum_range_succ, prod_range_succ, pow_add, previous]

private theorem odd_representations (jacobi : H1) (length degree : ℕ) :
    PowerSeries.coeff degree ((PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) ^
      ((4 ^ length - 1) / 3)) ≠ 0 ↔ Odd ((((range length).finsuppAntidiag degree).filter fun parts =>
      ∀ place ∈ range length, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card) := by
  rw [geometric, geometric_product, PowerSeries.coeff_prod]
  simp_rw [scaled_coeff jacobi, Finset.prod_boole]
  rw [Finset.sum_boole, ZMod.natCast_ne_zero_iff_odd]

end Coefficients

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1.H2 := by
  intro jacobi arithmetic limit _ large
  dsimp only
  intro exponent height power minimum lower upper
  have bound : exp (exp 24) < 8 * limit := by linarith
  have counted := arithmetic (8 * limit) bound exponent height power minimum lower upper
  dsimp only at counted ⊢
  simp_rw [odd_representations jacobi]
  rw [show 0.4 * π ^ 2 * limit = 0.05 * π ^ 2 * (8 * limit) by ring]
  exact counted

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1
