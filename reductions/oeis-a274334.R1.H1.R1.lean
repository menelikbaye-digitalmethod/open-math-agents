import OMAReductions.R_oeis_a274334_R1

namespace OMA.R_oeis_a274334_R1_H1_R1

open OMA.S_oeis_a274334

theorem sector_one (left right : ℕ) (positive : 0 < left) :
    IsTerm (73 * left ^ 2 + 730 * left * right + 1831 * right ^ 2) := by
  refine ⟨left ^ 2 + 10 * left * right + 463 * right ^ 2,
    54 * left ^ 2 + 688 * left * right + 1766 * right ^ 2,
    54 * left ^ 2 + 392 * left * right + 286 * right ^ 2,
    42 * left ^ 2 + 420 * left * right + 798 * right ^ 2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem sector_two (left right : ℕ) (positive : 0 < left) :
    IsTerm (41 * left ^ 2 + 775 * left * right + 3710 * right ^ 2) := by
  refine ⟨5 * left ^ 2 + 55 * left * right + 542 * right ^ 2,
    6 * left ^ 2 + 304 * left * right + 2188 * right ^ 2,
    21 * left ^ 2 + 236 * left * right + 188 * right ^ 2,
    39 * left ^ 2 + 780 * left * right + 3432 * right ^ 2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem square_mod_four (value : ℕ) : value ^ 2 % 4 = value % 2 := by
  have table : ∀ residue : Fin 4, residue.val ^ 2 % 4 = residue.val % 2 := by decide
  rw [Nat.pow_mod]
  exact (table ⟨value % 4, Nat.mod_lt _ (by decide)⟩).trans
    (Nat.mod_mod_of_dvd value (by decide : 2 ∣ 4))

theorem pair_criterion (target : ℕ) :
    (∃ lower upper : ℕ, 0 < lower ∧ lower ≤ upper ∧ target = lower ^ 3 + upper ^ 3) ↔
      ∃ total quotient gap : ℕ, gap < total ∧ total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧
        target = total * quotient := by
  constructor
  · rintro ⟨lower, upper, positive, ordered, rfl⟩
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le ordered
    refine ⟨2 * lower + gap, lower ^ 2 + lower * gap + gap ^ 2, gap, by omega, ?_, ?_⟩ <;> ring
  · rintro ⟨total, quotient, gap, smaller, discriminant, rfl⟩
    have parity : total % 2 = gap % 2 := by
      have totalSq := square_mod_four total
      have gapSq := square_mod_four gap
      rcases Nat.mod_two_eq_zero_or_one total with even | odd <;>
        rcases Nat.mod_two_eq_zero_or_one gap with evenGap | oddGap <;> omega
    let lower := (total - gap) / 2
    have split : 2 * lower + gap = total := by dsimp [lower]; omega
    have positive : 0 < lower := by omega
    refine ⟨lower, lower + gap, positive, by omega, ?_⟩
    have scaled : 4 * (lower ^ 3 + (lower + gap) ^ 3) = 4 * (total * quotient) := calc
      _ = (2 * lower + gap) * ((2 * lower + gap) ^ 2 + 3 * gap ^ 2) := by ring
      _ = 4 * (total * quotient) := by rw [split, discriminant]; ring
    omega

theorem lift_certificate {prime : ℕ}
    (certificate : ∃ first second total quotient gap : ℕ, 0 < first ∧ 0 < second ∧
      gap < total ∧ total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧
      prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient) : IsTerm prime := by
  obtain ⟨first, second, total, quotient, gap, firstPos, secondPos, smaller, sq, cubes⟩ := certificate
  obtain ⟨lower, upper, lowerPos, ordered, pair⟩ :=
    (pair_criterion (total * quotient)).2 ⟨total, quotient, gap, smaller, sq, rfl⟩
  exact ⟨first, second, lower, upper, firstPos, secondPos, lowerPos, lowerPos.trans_le ordered,
    by rw [cubes, pair]; omega⟩

def H1 : Prop :=
  ∀ prime : ℕ, prime.Prime → 73 ≤ prime → prime % 3 = 1 →
    (∀ left right : ℕ, 0 < left → prime ≠ 73 * left ^ 2 + 730 * left * right + 1831 * right ^ 2) →
    ∃ first second total quotient gap : ℕ, 0 < first ∧ 0 < second ∧ gap < total ∧
      total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧ prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient

def H2 : Prop :=
  ∀ prime : ℕ, prime.Prime → 73 ≤ prime → prime % 3 = 2 →
    (∀ left right : ℕ, 0 < left → prime ≠ 41 * left ^ 2 + 775 * left * right + 3710 * right ^ 2) →
    ∃ first second total quotient gap : ℕ, 0 < first ∧ 0 < second ∧ gap < total ∧
      total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧ prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient

theorem main : H1 → H2 → OMA.R_oeis_a274334_R1.H1 := by
  intro firstCase secondCase prime primality bound
  have nonzero : prime % 3 ≠ 0 := by
    intro zero
    rcases (Nat.dvd_prime primality).mp (Nat.dvd_of_mod_eq_zero zero) with one | equal <;> omega
  by_cases one : prime % 3 = 1
  · by_cases sector : ∃ left right : ℕ, 0 < left ∧
        prime = 73 * left ^ 2 + 730 * left * right + 1831 * right ^ 2
    · obtain ⟨left, right, positive, rfl⟩ := sector
      exact sector_one left right positive
    · exact lift_certificate (firstCase prime primality bound one
        (fun left right positive equal => sector ⟨left, right, positive, equal⟩))
  · by_cases sector : ∃ left right : ℕ, 0 < left ∧
        prime = 41 * left ^ 2 + 775 * left * right + 3710 * right ^ 2
    · obtain ⟨left, right, positive, rfl⟩ := sector
      exact sector_two left right positive
    · exact lift_certificate (secondCase prime primality bound (by omega)
        (fun left right positive equal => sector ⟨left, right, positive, equal⟩))

end OMA.R_oeis_a274334_R1_H1_R1
