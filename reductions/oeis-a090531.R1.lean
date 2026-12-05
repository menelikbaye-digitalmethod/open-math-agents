import OMAStatements.S_oeis_a090531

/-!
The witness 241920 covers every divisor of 8 factorial. For other moduli,
separate the squarefree case from the problem of increasing an exponent
of a prime already dividing the modulus.
-/

namespace OMA.R_oeis_a090531_R1

private theorem certified_base {d : ℕ} (hd : d ∣ (8 : ℕ).factorial) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime := by
  refine ⟨241920, by decide, hd.trans (by decide), ?_, ?_⟩
  · norm_num
  · norm_num

/-- Establish a twin-prime center for each squarefree modulus outside the checked base. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → ¬ d ∣ (8 : ℕ).factorial →
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime

/-- Increase the exponent of an existing prime divisor of a modulus that has a witness. -/
def H2 : Prop :=
  ∀ d p : ℕ, p.Prime → p ∣ d → ¬ d * p ∣ (8 : ℕ).factorial →
    (∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime) →
    ∃ m : ℕ, 0 < m ∧ d * p ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090531.main := by
  intro squarefree_case lift_case
  have every_modulus (d : ℕ) : 0 < d →
      ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      by_cases base : d ∣ (8 : ℕ).factorial
      · exact certified_base base
      by_cases squarefree : Squarefree d
      · exact squarefree_case d squarefree base
      · rw [Nat.squarefree_iff_prime_squarefree] at squarefree
        push Not at squarefree
        obtain ⟨p, hp, hpp⟩ := squarefree
        have hpd : p ∣ d := (dvd_mul_right p p).trans hpp
        have hmul : d / p * p = d := Nat.div_mul_cancel hpd
        have hquot : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
        have hpquot : p ∣ d / p := (Nat.dvd_div_iff_mul_dvd hpd).2 hpp
        have hsmaller : d / p < d := Nat.div_lt_self hd hp.one_lt
        have hlift := lift_case (d / p) p hp hpquot (by simpa only [hmul] using base)
          (ih (d / p) hsmaller hquot)
        simpa only [hmul] using hlift
  intro n _
  exact every_modulus n.factorial (Nat.factorial_pos n)

end OMA.R_oeis_a090531_R1
