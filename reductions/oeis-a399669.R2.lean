import OMAStatements.S_oeis_a399669

-- Reduction oeis-a399669.R2 of A399669
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a399669_R2

/-- When 3 does not divide n, a partition of 2n+2 with summands above 5
lets one choose a summand congruent to 2 modulo 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 105 < n → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

/-- For the other residue class, require a Goldbach partition in the class
2 modulo the least prime not dividing 2n. The bound on the summand makes
the predecessor a proper multiple of this prime. The case n = 165 is
handled by an explicit partition. -/
def H2 : Prop :=
  ∀ n : ℕ, 105 < n → 3 ∣ n → n ≠ 165 → ¬ (2 * n - 1).Prime →
    ∃ l p q : ℕ, l.Prime ∧ ¬ l ∣ 2 * n ∧
      (∀ r : ℕ, r.Prime → r < l → r ∣ 2 * n) ∧
      p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ l + 2 < q ∧ l ∣ q - 2

lemma new_summand_of_divisor {n p q l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : p + q = 2 * n + 2) (hl : 2 ≤ l) (hlarge : l + 2 < q) (hdiv : l ∣ q - 2) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime := by
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · rw [show 2 * n - p = q - 2 by omega]
    intro hprime
    have h := (Nat.dvd_prime_two_le hprime hl).mp hdiv
    omega
  · rwa [show 2 * n + 2 - p = q by omega]

lemma prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (hlarge : 5 < p) :
    p % 3 ≠ 0 := by
  intro hmod
  have h := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
    (Nat.dvd_iff_mod_eq_zero.mpr hmod)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399669.main := by
  intro hEasy hHard n hn
  by_cases hPrev : (2 * n - 1).Prime
  · refine ⟨2 * n - 1, hPrev, by omega, ?_, ?_⟩
    · rw [show 2 * n - (2 * n - 1) = 1 by omega]
      exact Nat.not_prime_one
    · rw [show 2 * n + 2 - (2 * n - 1) = 3 by omega]
      exact Nat.prime_three
  by_cases h3 : 3 ∣ n
  · by_cases h165 : n = 165
    · subst n
      exact ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨l, p, q, hl, _, _, hp, hq, hs, hlarge, hdiv⟩ := hHard n hn h3 h165 hPrev
      exact new_summand_of_divisor hp hq hs hl.two_le hlarge hdiv
  · obtain ⟨p, q, hp, hq, hp5, hq5, hs⟩ := hEasy n hn h3 hPrev
    have hp3 := prime_mod_three_ne_zero hp hp5
    have hq3 := prime_mod_three_ne_zero hq hq5
    have hn3 : n % 3 ≠ 0 := fun h ↦ h3 (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hres : p % 3 = 2 ∨ q % 3 = 2 := by omega
    rcases hres with hp2 | hq2
    · exact new_summand_of_divisor hq hp (by omega) (by decide : 2 ≤ 3)
        (by omega) (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    · exact new_summand_of_divisor hp hq hs (by decide : 2 ≤ 3)
        (by omega) (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

end OMA.R_oeis_a399669_R2
