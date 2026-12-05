import FormalConjectures.OEIS.«114362»

/-!
# Reduction of `OeisA114362.conjecture1`

The Dirichlet series and the Bernoulli formula reduce the irrationality
claim to the existence of arbitrarily small nonzero integer linear forms.
-/

-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA114362_conjecture1_R1

private theorem irrational_div_of_small_linear_forms {x y : ℝ} (hy : 0 < y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a b : ℤ, 0 < |(a : ℝ) * x - (b : ℝ) * y| ∧
      |(a : ℝ) * x - (b : ℝ) * y| < ε) :
    Irrational (x / y) := by
  intro hrat
  obtain ⟨q, hq⟩ := hrat
  have hv : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hratio : x / y = (q.num : ℝ) / (q.den : ℝ) := by
    calc
      x / y = (q : ℝ) := hq.symm
      _ = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hx : x = (q.num : ℝ) / (q.den : ℝ) * y := (div_eq_iff hy.ne').mp hratio
  obtain ⟨a, b, hpos, hlt⟩ := h (y / q.den) (div_pos hy hv)
  have hfactor : (a : ℝ) * x - (b : ℝ) * y =
      ((a * q.num - b * (q.den : ℤ) : ℤ) : ℝ) * (y / q.den) := by
    rw [hx]
    push_cast
    field_simp [hv.ne']
  have hint : a * q.num - b * (q.den : ℤ) ≠ 0 := by
    intro hz
    simp [hfactor, hz] at hpos
  have hlower : (1 : ℝ) ≤ |((a * q.num - b * (q.den : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint
  rw [hfactor, abs_mul, abs_of_pos (div_pos hy hv)] at hlt
  exact (not_lt_of_ge (le_mul_of_one_le_left (div_pos hy hv).le hlower)) hlt

/-- The Dirichlet series at a natural exponent greater than one is real and positive. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    let A := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ n
    riemannZeta (n : ℂ) = (A : ℂ) ∧ 0 < A

/-- An even zeta value is a nonzero rational multiple of the corresponding power of pi. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ c : ℚ, c ≠ 0 ∧
    riemannZeta (2 * n : ℂ) = (c : ℂ) * (Real.pi : ℂ) ^ (2 * n)

/-- The two real quantities admit arbitrarily small nonzero integer linear forms. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let A := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ n
    ∀ ε : ℝ, 0 < ε →
      ∃ a b : ℤ, 0 < |(a : ℝ) * Real.pi ^ (2 * n) - (b : ℝ) * A ^ 2| ∧
        |(a : ℝ) * Real.pi ^ (2 * n) - (b : ℝ) * A ^ 2| < ε

theorem main : H1 → H2 → H3 → type_of% @OeisA114362.conjecture1 := by
  intro h₁ h₂ h₃ n hn hodd
  obtain ⟨hz, hA⟩ := h₁ n hn
  obtain ⟨c, hc, heven⟩ := h₂ n hn
  have hirr := irrational_div_of_small_linear_forms (pow_pos hA 2) (h₃ n hn hodd)
  have hscaled := hirr.ratCast_mul hc
  rw [hz, heven, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, mul_div_assoc]
  exact hscaled

end OMA.R_OeisA114362_conjecture1_R1
