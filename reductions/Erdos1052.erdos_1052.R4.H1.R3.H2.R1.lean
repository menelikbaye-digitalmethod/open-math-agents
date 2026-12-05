import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3
import Mathlib.NumberTheory.Multiplicity

/-!
The unitary divisor product gives the exponent of three as a sum over the
prime powers in the factorization. Only primes congruent to two modulo three
with odd exponent contribute. Lifting the exponent splits each contribution
into the valuations of the prime's successor and of its exponent.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

/-- Bound the number of prime powers contributing a factor of three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ C

/-- Bound the power of three dividing the successor of each contributing prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) → padicValNat 3 (p + 1) ≤ A

/-- Bound the power of three dividing each contributing exponent. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) → padicValNat 3 (n.factorization p) ≤ B

private lemma contribution (p e : ℕ) :
    padicValNat 3 (1 + p ^ e) =
      if p % 3 = 2 ∧ Odd e then padicValNat 3 (p + 1) + padicValNat 3 e else 0 := by
  split_ifs with h
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨hp, he⟩ := h
    simpa only [one_pow, Nat.add_comm 1] using
      (padicValNat.pow_add_pow (p := 3) (x := p) (y := 1) (by decide)
        (by omega) (by omega) he)
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hr : p ^ e % 3 = 2 := by omega
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | he
    · rw [pow_add, Nat.mul_mod] at hr
      have hk := Nat.mod_lt (p ^ k) (by decide : 0 < 3)
      interval_cases p ^ k % 3 <;> contradiction
    · have hp : p % 3 ≠ 2 := fun hp => h ⟨hp, he⟩
      rw [Nat.pow_mod] at hr
      rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with hp | hp
      · simp [hp, zero_pow he.pos.ne'] at hr
      · simp [hp] at hr

/-- Taking the exponent of three in the unitary divisor product gives an exact sum. -/
private lemma valuation_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 3 n =
      ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
        (padicValNat 3 (p + 1) + padicValNat 3 (n.factorization p)) := by
  have h := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  have hpos : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  simp only [Nat.factorization_prod_apply hpos,
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h
  rw [← Nat.factorization_def n Nat.prime_three, ← h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => (Nat.factorization_def _ Nat.prime_three).trans
    (contribution p (n.factorization p))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H2 := by
  rintro ⟨C, hC⟩ ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨C * (A + B), fun n hn => ?_⟩
  rw [valuation_sum hn]
  let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  calc
    _ ≤ ∑ _p ∈ S, (A + B) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpn, hr, he⟩ := Finset.mem_filter.mp hp
      exact Nat.add_le_add (hA n hn p hpn hr he) (hB n hn p hpn hr he)
    _ = S.card * (A + B) := by simp
    _ ≤ C * (A + B) := Nat.mul_le_mul_right _ (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1
