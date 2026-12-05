import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Bounds on the two classes of simple odd prime divisors yield a bound on the
number of distinct prime factors in each Q-valuation case.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators

private abbrev Pval : ℕ := 59649589127497217
private abbrev Qval : ℕ := 5704689200685129054721

private def BranchHyp (n : ℕ) (S : Finset ℕ) : Prop :=
  let a := padicValNat 2 n
  let e := n.factorization Pval
  let f := n.factorization Qval
  let T := ((n.primeFactors.erase 2).erase Pval).erase Qval
  Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
  3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
  31 ∣ n ∧
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
  223 ∣ n ∧ 607 ∣ n ∧
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
  5 ≤ S.card ∧ S.card ≤ 44 ∧ (∀ z ∈ S, 4201 ≤ z) ∧
  (∃ z₀ ∈ S, z₀.Prime ∧ 4201 ≤ z₀ ∧ z₀ ≤ 1100219 ∧
    z₀ ∉ ({59932673, 169093633, 84546817, 6450963654976918500832014827521, Pval, Qval} : Finset ℕ)) ∧
  128 ≤ a ∧ a % 256 = 128 ∧
  Pval ^ 16 ∣ n ∧ e % 128 ≠ 64 ∧ e % 256 ≠ 128 ∧
  Qval ^ 8 ∣ n ∧ 29824794563748608 ≤ f ∧ f % 512 = 256 ∧
  e % (Qval - 1) ≠ (Qval - 1) / 2 ∧
  f % (Pval - 1) = (Pval - 1) / 2 ∧
  59932673 ∈ S ∧
  4 ≤ n.factorization 59932673 ∧ n.factorization 59932673 % 8 = 4 ∧
  6450963654976918500832014827521 ∈ S ∧
  e = (1 + a.factorization Pval) + (1 + f.factorization Pval) +
      (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Pval) ∧
  f = (1 + a.factorization Qval) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Qval) ∧
  (1 ≤ a.factorization Qval ∨
    29824794563748607 ≤ ∑ z ∈ T, (z ^ n.factorization z + 1).factorization Qval)

private def simpleOddPrimes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors.erase 2 \ S

private def binaryDivisor (n p : ℕ) : Prop :=
  p ∣ 2 ^ padicValNat 2 n + 1

private instance (n p : ℕ) : Decidable (binaryDivisor n p) :=
  inferInstanceAs (Decidable (p ∣ 2 ^ padicValNat 2 n + 1))

/-- Simple odd primes dividing the binary shift when the exponent contributes to the Q-valuation. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    1 ≤ (padicValNat 2 n).factorization Qval →
    ((simpleOddPrimes n S).filter (binaryDivisor n)).card ≤ K

/-- The other simple odd primes when the exponent contributes to the Q-valuation. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    1 ≤ (padicValNat 2 n).factorization Qval →
    ((simpleOddPrimes n S).filter (fun p => ¬ binaryDivisor n p)).card ≤ K

/-- Simple odd primes dividing the binary shift when the Q-valuation comes from odd components. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    (padicValNat 2 n).factorization Qval = 0 →
    ((simpleOddPrimes n S).filter (binaryDivisor n)).card ≤ K

/-- The other simple odd primes when the Q-valuation comes from odd components. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    (padicValNat 2 n).factorization Qval = 0 →
    ((simpleOddPrimes n S).filter (fun p => ¬ binaryDivisor n p)).card ≤ K

private theorem bounded_dyadic_of_bounded_support (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card ≤ K → padicValNat 2 n ≤ A := by
  classical
  let F := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  refine ⟨F.toFinset.sup (padicValNat 2), ?_⟩
  intro n hn hcard
  apply Finset.le_sup (f := padicValNat 2)
  apply F.mem_toFinset.mpr
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hcard, hn, rfl⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ ⟨K₃, h₃⟩ ⟨K₄, h₄⟩
  obtain ⟨A, hA⟩ := bounded_dyadic_of_bounded_support (max (K₁ + K₂) (K₃ + K₄) + 45)
  change ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    BranchHyp n S → 169093633 ∈ S → padicValNat 2 n ≤ A
  refine ⟨A, ?_⟩
  intro n S hbranch h169
  have hsimple : (simpleOddPrimes n S).card ≤ max (K₁ + K₂) (K₃ + K₄) := by
    rw [← Finset.card_filter_add_card_filter_not (s := simpleOddPrimes n S) (binaryDivisor n)]
    by_cases hq : (padicValNat 2 n).factorization Qval = 0
    · exact (Nat.add_le_add (h₃ n S hbranch h169 hq) (h₄ n S hbranch h169 hq)).trans
        (le_max_right _ _)
    · have hpos : 1 ≤ (padicValNat 2 n).factorization Qval := Nat.pos_of_ne_zero hq
      exact (Nat.add_le_add (h₁ n S hbranch h169 hpos) (h₂ n S hbranch h169 hpos)).trans
        (le_max_left _ _)
  rcases hbranch with ⟨hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hS₄₄, _⟩
  have hncard : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    simpa only [Finset.sdiff_singleton_eq_erase, Finset.card_singleton] using
      (Finset.card_le_card_sdiff_add_card (s := n.primeFactors) (t := {2}))
  have hoddcard : (n.primeFactors.erase 2).card ≤ (simpleOddPrimes n S).card + S.card :=
    Finset.card_le_card_sdiff_add_card
  apply hA n hn
  calc
    n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := hncard
    _ ≤ (simpleOddPrimes n S).card + S.card + 1 := Nat.add_le_add_right hoddcard 1
    _ ≤ max (K₁ + K₂) (K₃ + K₄) + 44 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hsimple hS₄₄) 1
    _ = max (K₁ + K₂) (K₃ + K₄) + 45 := Nat.add_assoc _ 44 1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
