import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-!
# Binary index bound when the exponent at five is four modulo eight

The other repeated odd prime is either congruent to two or to one modulo three.
Each residue class is handled by a separate uniform bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 8 = 4 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ∀ y : ℕ, y ∈ S → y ≠ 5 → y % 3 = 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 8 = 4 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    ∀ y : ℕ, y ∈ S → y ≠ 5 → y % 3 = 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨A1,h1⟩ ⟨A2,h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hc h5 he5 h3 ha hi hr heven hsrc hsq hlarge
  have hex : ∃ y ∈ S, y ≠ 5 := by
    by_contra hall
    have hsub : S ⊆ {5} := fun q hq =>
      Finset.mem_singleton.mpr (by
        by_contra hne
        exact False.elim (hall ⟨q, hq, hne⟩))
    have := Finset.card_le_card hsub
    simp [hc] at this
  obtain ⟨y,hy,y5⟩ := hex
  have hp := (hS y).mp hy |>.1
  have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | hodd
    · subst y; omega
    · have hy03 : y % 3 ≠ 0 := by
        intro h0
        have h3y : 3 ∣ y := Nat.dvd_of_mod_eq_zero h0
        have heq : y = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3y).symm
        subst heq
        have hmem : 3 ∈ S := hy
        have h9 : 9 ∣ n := (hS 3).mp hmem |>.2.2
        have hge : 2 ≤ n.factorization 3 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn.2.ne').mp
            (show 3 ^ 2 ∣ n from by simpa [pow_two] using h9)
        omega
      omega
  rcases hy3 with hmod1 | hmod2
  · exact Nat.le_trans (h2 n hn S hS hc h5 he5 h3 ha hi hr heven hsrc hsq hlarge y hy y5 hmod1)
      (le_max_right _ _)
  · exact Nat.le_trans (h1 n hn S hS hc h5 he5 h3 ha hi hr heven hsrc hsq hlarge y hy y5 hmod2)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R2