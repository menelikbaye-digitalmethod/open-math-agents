import OMAReductions.R_Erdos386_erdos_386_variants_two_R1

-- Reduction Erdos386.erdos_386.variants.two.R1.H2.R1 of step Erdos386.erdos_386.variants.two.R1.H2
-- Credit: @Alewawa

/-!
Short simultaneous congruences give the square discriminant, and the prime
support recovers the product through the increasing enumeration of the primes.
-/

namespace OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1

open Finset

/-- Arbitrarily large squarefree integers with gapless prime support admit
a short simultaneous representative of zero and one modulo factors of twice the integer. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ m a b : ℕ,
    B ≤ m ∧ Squarefree m ∧ m.primeFactors = (Icc a b).filter Nat.Prime ∧
    ∃ d e x : ℕ, d * e = 2 * m ∧ d ∣ x ∧ Nat.ModEq e x 1 ∧
      2 ≤ x ∧ x ≤ Nat.sqrt (4 * m)

/-- Primes in a value interval are indexed by an interval in the prime enumeration. -/
def H2 : Prop :=
  ∀ a b : ℕ, ∃ p q : ℕ,
    (Icc a b).filter Nat.Prime = (Ico p q).image (Nat.nth Nat.Prime)

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_two_R1.H2 := by
  intro shortResidues enumerate B
  obtain ⟨m, a, b, hm, hfree, hsupport, d, e, x, hde, hd, he, hx, hshort⟩ :=
    shortResidues (max B 6)
  have hm6 : 6 ≤ m := le_trans (le_max_right B 6) hm
  have he' : e ∣ x - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mp he.symm
  have hdiv : 2 * m ∣ x * (x - 1) := hde ▸ mul_dvd_mul hd he'
  have hpred : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
  have hxpos : 0 < x * (x - 1) := Nat.mul_pos (by omega) (by omega)
  have hsq : x * x ≤ 4 * m :=
    (Nat.mul_le_mul hshort hshort).trans (Nat.sqrt_le _)
  have hlt : x * (x - 1) < 4 * m := by nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => by
    simp [h] at hk
    omega
  have hklt : k < 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (2 * m) h
    omega
  have hkone : k = 1 := by omega
  have htri : x * (x - 1) = 2 * m := by simpa [hkone] using hk
  have hodd : 2 * x - 1 + 1 = 2 * x := Nat.sub_add_cancel (by omega)
  have hsquare : IsSquare (8 * m + 1) := by
    refine ⟨2 * x - 1, ?_⟩
    nlinarith
  obtain ⟨p, q, hpq⟩ := enumerate a b
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hprod : (∏ i ∈ Ico p q, Nat.nth Nat.Prime i) = m := by
    calc
      _ = ∏ r ∈ (Ico p q).image (Nat.nth Nat.Prime), r :=
        (Finset.prod_image (fun _ _ _ _ h => hinj h)).symm
      _ = ∏ r ∈ m.primeFactors, r := by rw [hsupport, hpq]
      _ = m := Nat.prod_primeFactors_of_squarefree hfree
  refine ⟨p, q, ?_⟩
  dsimp only
  rw [hprod]
  exact ⟨(le_max_left B 6).trans hm, hm6, hsquare⟩

end OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1
