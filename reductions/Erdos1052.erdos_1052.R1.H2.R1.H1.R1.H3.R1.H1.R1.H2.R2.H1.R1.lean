import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2

/-! # Saturated incoming valuations at 3 and 5 when the exponent of 3 is two

For a unitary perfect number n with 3^2 exactly dividing n, the factors
p^e + 1 (p^e exactly dividing n) carry in total at most two factors of 3,
and, when 5 divides n exactly once, at most one factor of 5, which is
already used by 3^2 + 1 = 10. The family is split by the exponent of 5
and the parity of the exponent of 2, and each branch records the resulting
exclusions for every prime power of n. In the branches with 5 exactly
dividing n, the table for 5 and the clause on 17, 19, 29 become redundant
and are dropped. The three uniform bounds on the exponent of 2 stay open.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1
-- Credit: @survexman

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2 (odd_charge_le)

-- Exponent of 5 is one, exponent of 2 is odd: both budgets are saturated by 2, 3, 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → n.factorization 5 = 1 → Odd (padicValNat 2 n) →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → ¬ 3 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n ≤ A

-- Exponent of 5 is one, exponent of 2 is even: one unit of the budget at 3 is left.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → n.factorization 5 = 1 → ¬ Odd (padicValNat 2 n) →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, p ≠ 5 → ¬ 9 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ 5 → q ≠ 5 → p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 3 ∣ q ^ n.factorization q + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n ≤ A

-- Exponent of 5 is at least two.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n ≤ A

theorem charge_one {n q p c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors)
    (h1 : q ^ c ∣ p ^ n.factorization p + 1) : c ≤ n.factorization q := by
  have hb := odd_charge_le hn hq hq2 {p} (by simpa using hp) (fun _ => c)
    (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact h1)
  simpa using hb

theorem charge_two {n q p r c d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hpr : p ≠ r) (h1 : q ^ c ∣ p ^ n.factorization p + 1)
    (h2 : q ^ d ∣ r ^ n.factorization r + 1) : c + d ≤ n.factorization q := by
  have hb := odd_charge_le hn hq hq2 {p, r}
    (by intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hp
        · rw [Finset.mem_singleton.mp hx]; exact hr)
    (fun x => if x = p then c else d)
    (by intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa using h1
        · rw [Finset.mem_singleton.mp hx, if_neg hpr.symm]; exact h2)
  rw [Finset.sum_pair hpr, if_pos rfl, if_neg hpr.symm] at hb
  exact hb

theorem charge_three {n q p r s c d e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hs : s ∈ n.primeFactors) (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (h1 : q ^ c ∣ p ^ n.factorization p + 1)
    (h2 : q ^ d ∣ r ^ n.factorization r + 1)
    (h3 : q ^ e ∣ s ^ n.factorization s + 1) : c + d + e ≤ n.factorization q := by
  have hb := odd_charge_le hn hq hq2 {p, r, s}
    (by intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hp
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr
        · rw [Finset.mem_singleton.mp hx]; exact hs)
    (fun x => if x = p then c else if x = r then d else e)
    (by intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa using h1
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [if_neg hpr.symm, if_pos rfl]; exact h2
        · rw [Finset.mem_singleton.mp hx, if_neg hps.symm, if_neg hrs.symm]; exact h3)
  rw [Finset.sum_insert (by simp [hpr, hps]), Finset.sum_pair hrs, if_pos rfl,
    if_neg hpr.symm, if_pos rfl, if_neg hps.symm, if_neg hrs.symm] at hb
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨A1 + A2 + A3, fun n hn S hS hc h3e h5d hcnt _ c5 c7 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have p3 : (3 : ℕ).Prime := Nat.prime_three
  have p5 : (5 : ℕ).Prime := Nat.prime_five
  have m3 : 3 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h3e]; decide)
  have m5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p5, h5d, hn0⟩
  have c3 : (5 : ℕ) ^ 1 ∣ 3 ^ n.factorization 3 + 1 := by rw [h3e]; decide
  have h5pos : 1 ≤ n.factorization 5 := p5.factorization_pos_of_dvd hn0 h5d
  rcases Nat.lt_or_ge 1 (n.factorization 5) with h5big | h5small
  · -- exponent of 5 at least two
    have m5S : 5 ∈ S := (hS 5).mpr ⟨p5, by decide,
      (p5.pow_dvd_iff_le_factorization hn0).mpr h5big⟩
    have := h3 n hn S hS hc h3e h5big hcnt
      (fun p hp h27 => by
        have := charge_one (c := 3) hn p3 (by decide) hp (by simpa using h27)
        omega)
      (fun p hp q hq hpq hp3 hq9 => by
        have := charge_two (c := 1) (d := 2) hn p3 (by decide) hp hq hpq
          (by simpa using hp3) (by simpa using hq9)
        omega)
      (c5 m5S) c7
    omega
  · have h5e : n.factorization 5 = 1 := by omega
    have c53 : (3 : ℕ) ^ 1 ∣ 5 ^ n.factorization 5 + 1 := by rw [h5e]; decide
    have no5 : ∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1 := by
      intro p hp hp3 h
      have := charge_two (c := 1) (d := 1) hn p5 (by decide) m3 hp (Ne.symm hp3) c3
        (by simpa using h)
      omega
    by_cases hodd : Odd (padicValNat 2 n)
    · have f2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      have m2 : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by
        rw [f2]; exact fun h0 => by rw [h0] at hodd; exact absurd hodd (by decide))
      have c23 : (3 : ℕ) ^ 1 ∣ 2 ^ n.factorization 2 + 1 := by
        rw [f2]
        have := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
        simpa using this
      have := h1 n hn S hS hc h3e h5e hodd hcnt
        (fun h9 => by
          have := charge_two (c := 2) (d := 1) hn p3 (by decide) m2 m5 (by decide)
            (by rw [f2]; simpa using h9) c53
          omega)
        (fun p hp hp2 hp5 h => by
          have := charge_three (c := 1) (d := 1) (e := 1) hn p3 (by decide) m2 m5 hp
            (by decide) (Ne.symm hp2) (Ne.symm hp5) c23 c53 (by simpa using h)
          omega)
        no5 c7
      omega
    · have := h2 n hn S hS hc h3e h5e hodd hcnt
        (fun p hp hp5 h9 => by
          have := charge_two (c := 1) (d := 2) hn p3 (by decide) m5 hp (Ne.symm hp5) c53
            (by simpa using h9)
          omega)
        (fun p hp q hq hp5 hq5 hpq hp3 hq3 => by
          have := charge_three (c := 1) (d := 1) (e := 1) hn p3 (by decide) m5 hp hq
            (Ne.symm hp5) (Ne.symm hq5) hpq c53 (by simpa using hp3) (by simpa using hq3)
          omega)
        no5 c7
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1
