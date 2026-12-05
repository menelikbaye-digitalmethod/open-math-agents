import OMAStatements.S_oeis_a280443

-- Credit: @DanielZagaynov

/-!
For each odd prime, the two hypotheses use the same polynomial over its residue
field. Its squared linear factors are indexed by the odd positions among the
first half of the odd residues. The finite sum is the coefficient obtained by
dividing this polynomial by a binomial with constant term one.
-/

namespace OMA.R_oeis_a280443_R1

open OMA.S_oeis_a280443

private theorem numerator_quotient_ne_one (x : ℚ) (m p : ℕ) (hm : 0 < m)
    (hp : p.Prime) (hpm : p ∣ m) (hpx : (p : ℤ) ∣ x.num) :
    x.num / (x / (m : ℚ)).num ≠ 1 := by
  by_cases hx : x.num = 0
  · simp [hx]
  let g := (x.den * (m : ℤ)).gcd x.num
  have pos : (0 : ℤ) < x.den * (m : ℤ) := by positivity
  have hnum : (x / (m : ℚ)).num = x.num / (g : ℤ) := by
    rw [Rat.div_def', Rat.num_divInt]
    simp [g, Int.sign_eq_one_of_pos pos]
  have hg : (g : ℤ) ∣ x.num := Int.gcd_dvd_right _ _
  have hpg : (p : ℤ) ∣ (g : ℤ) := by
    apply Int.dvd_coe_gcd
    · exact dvd_mul_of_dvd_right (by exact_mod_cast hpm) _
    · exact hpx
  have cancel := Int.ediv_mul_cancel hg
  have hz : x.num / (g : ℤ) ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at cancel
    exact hx cancel.symm
  rw [hnum]
  intro eq
  have eqg : (g : ℤ) = 1 := by
    nth_rw 1 [← cancel] at eq
    simpa [Int.mul_ediv_cancel_left _ hz] using eq
  rw [eqg] at hpg
  have : p ∣ 1 := by exact_mod_cast hpg
  exact hp.not_dvd_one this

def H1 : Prop :=
  ∀ E c : ℕ → ℚ, E 0 = 1 →
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0) →
    c 0 = 1 →
    (∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k)) →
    ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
    (((p : ℤ) ∣ (c n).num) ↔
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
    (∑ i ∈ Finset.range (n / t + 1),
      ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t)) = 0)

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 2 * n ∧
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
    (∑ i ∈ Finset.range (n / t + 1),
      ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t)) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280443.main := by
  intro h1 h2 E c hE0 hE hc0 hc
  obtain ⟨N,hN⟩ := h2
  refine ⟨max 1 N, ?_⟩
  intro n hn
  obtain ⟨p,hp,hodd,hle,hzero⟩ := hN n ((le_max_right 1 N).trans hn)
  have hpx := (h1 E c hE0 hE hc0 hc p n hp hodd ((le_max_left 1 N).trans hn)).mpr hzero
  exact numerator_quotient_ne_one (c n) _ p (Nat.factorial_pos _) hp
    (Nat.dvd_factorial hp.pos hle) hpx

end OMA.R_oeis_a280443_R1
