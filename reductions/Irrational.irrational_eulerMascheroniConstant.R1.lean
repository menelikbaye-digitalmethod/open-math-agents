import FormalConjectures.Wikipedia.Irrational
import Mathlib

/-! Sondow's logarithmic criterion for Euler's constant, arXiv:math/0209070.
Here L is the logarithm of the integer product in equation (3).
H1 isolates the small positive remainder obtained from the integral identity.
H2 is the open arithmetic condition from the irrationality criterion. -/

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R1

def H1 : Prop :=
  let d (n : ℕ) := (Finset.Icc 1 (2*n)).lcm id
  let L (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n,
    ∑ i ∈ Finset.Icc 0 (min (k-1) (n-k)),
      ∑ j ∈ Finset.Icc (i+1) (n-i),
        ((2 * (d n / j) * (n.choose i)^2 : ℕ) : ℝ) * Real.log (n+k : ℕ)
  ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℤ,
    let r := ((d n * (2*n).choose n : ℕ) : ℝ) * Real.eulerMascheroniConstant + L n - z
    0 ≤ r ∧ r < (1/2 : ℝ)^n

def H2 : Prop :=
  let d (n : ℕ) := (Finset.Icc 1 (2*n)).lcm id
  let L (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n,
    ∑ i ∈ Finset.Icc 0 (min (k-1) (n-k)),
      ∑ j ∈ Finset.Icc (i+1) (n-i),
        ((2 * (d n / j) * (n.choose i)^2 : ℕ) : ℝ) * Real.log (n+k : ℕ)
  ∀ N : ℕ, ∃ n ≥ N, (1/2 : ℝ)^n ≤ Int.fract (L n)

theorem main : H1 → H2 → type_of% @Irrational.irrational_eulerMascheroniConstant := by
  intro estimate oscillation
  let d (n : ℕ) := (Finset.Icc 1 (2*n)).lcm id
  let L (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n,
    ∑ i ∈ Finset.Icc 0 (min (k-1) (n-k)),
      ∑ j ∈ Finset.Icc (i+1) (n-i),
        ((2 * (d n / j) * (n.choose i)^2 : ℕ) : ℝ) * Real.log (n+k : ℕ)
  obtain ⟨N, hN⟩ := estimate
  rintro ⟨q, hq⟩
  obtain ⟨n, hn, hlarge⟩ := oscillation (max N q.den)
  have hmem : q.den ∈ Finset.Icc 1 (2*n) := Finset.mem_Icc.mpr
    ⟨q.den_pos, by omega⟩
  obtain ⟨t, ht⟩ : q.den ∣ d n := Finset.dvd_lcm (f := id) hmem
  obtain ⟨z, hz⟩ := hN n (by omega)
  let a : ℤ := (t : ℤ) * (Nat.choose (2*n) n : ℤ) * q.num
  have hq' : (q : ℝ) * q.den = q.num := by
    exact_mod_cast Rat.mul_den_eq_num q
  have ha : ((d n * (2*n).choose n : ℕ) : ℝ) * Real.eulerMascheroniConstant = a := by
    rw [← hq, ht]
    push_cast
    dsimp [a]
    push_cast
    linear_combination (t : ℝ) * ((2*n).choose n : ℝ) * hq'
  change 0 ≤ ((d n * (2*n).choose n : ℕ) : ℝ) * Real.eulerMascheroniConstant + L n - z ∧
    ((d n * (2*n).choose n : ℕ) : ℝ) * Real.eulerMascheroniConstant + L n - z < (1/2 : ℝ)^n at hz
  rw [ha, add_comm (a : ℝ)] at hz
  have hf := Int.fract_eq_self.mpr ⟨hz.1, lt_of_lt_of_le hz.2
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))⟩
  rw [Int.fract_sub_intCast, Int.fract_add_intCast] at hf
  change (1/2 : ℝ)^n ≤ Int.fract (L n) at hlarge
  linarith [hz.2]

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R1
