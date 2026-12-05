import OMAStatements.S_oeis_a047363

-- Credit: @perturbedmuffin
-- The modular exclusion follows the argument of @loopstudioapp in reduction R1.

namespace OMA.R_oeis_a047363_R2

open Polynomial

/-- The cubic translates by a positive noncube are irreducible over the rationals. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → (∀ k : ℕ, c ≠ k ^ 3) →
    Irreducible ((X : ℚ[X]) ^ 3 - C (c : ℚ)) ∧
    Irreducible ((X : ℚ[X]) ^ 3 + C (c : ℚ))

/-- Schinzel's simultaneous-prime implication for this particular cubic family. -/
def H2 : Prop :=
  ∀ c : ℕ, 0 < c →
    Irreducible ((X : ℚ[X]) ^ 3 - C (c : ℚ)) →
    Irreducible ((X : ℚ[X]) ^ 3 + C (c : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ r : ℤ,
      ¬(q : ℤ) ∣ r ∧ ¬(q : ℤ) ∣ (r ^ 3 - (c : ℤ)) ∧ ¬(q : ℤ) ∣ (r ^ 3 + (c : ℤ))) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ c < p ^ 3 ∧
      Nat.Prime (p ^ 3 - c) ∧ Nat.Prime (p ^ 3 + c)}

section

private lemma local_avoidance (m : ℕ) (h₁ : m % 7 ≠ 1) (h₆ : m % 7 ≠ 6)
    (q : ℕ) (hq : q.Prime) :
    ∃ r : ℤ, ¬(q : ℤ) ∣ r ∧ ¬(q : ℤ) ∣ (r ^ 3 - ((6 * m : ℕ) : ℤ)) ∧
      ¬(q : ℤ) ∣ (r ^ 3 + ((6 * m : ℕ) : ℤ)) := by
  push_cast
  by_cases h : ¬ (q : ℤ) ∣ (1 - 6 * (m : ℤ)) ∧ ¬ (q : ℤ) ∣ (1 + 6 * (m : ℤ))
  · refine ⟨1, ?_, by simpa using h⟩
    intro hd
    exact hq.not_dvd_one (by exact_mod_cast hd)
  have hbad : (q : ℤ) ∣ (1 - 6 * (m : ℤ)) ∨ (q : ℤ) ∣ (1 + 6 * (m : ℤ)) := by
    tauto
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hbad with ⟨z, hz⟩ | ⟨z, hz⟩ <;> norm_num at hz <;> omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    rcases hbad with ⟨z, hz⟩ | ⟨z, hz⟩ <;> norm_num at hz <;> omega
  have hq7 : q ≠ 7 := by
    rintro rfl
    rcases hbad with ⟨z, hz⟩ | ⟨z, hz⟩ <;> norm_num at hz <;> omega
  have avoid_prime {v : ℕ} (hv : v.Prime) (hne : q ≠ v) : ¬ (q : ℤ) ∣ (v : ℤ) := by
    intro hd
    have hd' : q ∣ v := by exact_mod_cast hd
    exact hne ((hv.eq_one_or_self_of_dvd q hd').resolve_left hq.ne_one)
  have h9 : ¬ (q : ℤ) ∣ 9 := by
    intro hd
    have hd' : q ∣ 3 * 3 := by exact_mod_cast hd
    have hthree : q ∣ 3 := (hq.dvd_mul.mp hd').elim id id
    exact avoid_prime Nat.prime_three hq3 (by exact_mod_cast hthree)
  have h7 : ¬ (q : ℤ) ∣ 7 := avoid_prime (by norm_num) hq7
  refine ⟨2, avoid_prime Nat.prime_two hq2, ?_, ?_⟩
  · norm_num
    intro hd
    rcases hbad with hb | hb
    · exact h7 (by
        rw [← show 8 - 6 * (m : ℤ) - (1 - 6 * (m : ℤ)) = 7 by ring]
        exact dvd_sub hd hb)
    · exact h9 (by
        rw [← show 8 - 6 * (m : ℤ) + (1 + 6 * (m : ℤ)) = 9 by ring]
        exact dvd_add hd hb)
  · norm_num
    intro hd
    rcases hbad with hb | hb
    · exact h9 (by
        rw [← show 8 + 6 * (m : ℤ) + (1 - 6 * (m : ℤ)) = 9 by ring]
        exact dvd_add hd hb)
    · exact h7 (by
        rw [← show 8 + 6 * (m : ℤ) - (1 + 6 * (m : ℤ)) = 7 by ring]
        exact dvd_sub hd hb)

private lemma cube_mod_seven {p : ℕ} (h : p % 7 ≠ 0) :
    p ^ 3 % 7 = 1 ∨ p ^ 3 % 7 = 6 := by
  rw [Nat.pow_mod]
  have : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 7 <;> simp_all

private lemma finite_exclusion {m : ℕ} (hm : 0 < m) (h16 : m % 7 = 1 ∨ m % 7 = 6) :
    Set.Finite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 3 ∧
      Nat.Prime (p ^ 3 - 6 * m) ∧ Nat.Prime (p ^ 3 + 6 * m)} := by
  apply (Set.finite_Iic (6 * m + 7)).subset
  rintro p ⟨hp, hlt, hminus, hplus⟩
  simp only [Set.mem_Iic]
  by_contra! hlarge
  have hp7 : p % 7 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with e | e <;> omega
  have hcube := cube_mod_seven hp7
  have hle : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
  generalize p ^ 3 = x at hcube hle hlt hminus hplus
  have hcases : (x - 6 * m) % 7 = 0 ∨ (x + 6 * m) % 7 = 0 := by omega
  rcases hcases with h | h
  · rcases hminus.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  · rcases hplus.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047363.main := by
  intro hirred hschinzel m hm hcube
  constructor
  · intro hinf
    by_contra h
    exact hinf (finite_exclusion hm (by omega))
  · intro h
    have hc : 0 < 6 * m := by omega
    obtain ⟨hminus, hplus⟩ := hirred (6 * m) hc hcube
    exact hschinzel (6 * m) hc hminus hplus
      (fun q hq => local_avoidance m (by omega) (by omega) q hq)

end

end OMA.R_oeis_a047363_R2
