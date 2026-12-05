import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3


/-!
# Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3

The target is the uniform bound padicValNat 2 n ≤ A on the 8191-absent branch
with repeated-prime support S.card ≤ 4.  We split on the total support size
n.primeFactors.card: whether it is at least 7.

H1 is the target with one substantive extra premise, 7 ≤ n.primeFactors.card:
the large-support case, which is the open finiteness bottleneck.  Deleting that
one premise recovers the target verbatim.  H2 is the proved complementary bridge:
when n.primeFactors.card < 7, the merged Subbarao-Warren lemma
finite_card_primeFactors makes the family a finite union of finite sets, and a
finite set of naturals has a maximum, giving an explicit uniform bound.  main
composes the two branches with max and a by_cases on the support size.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R2

open Finset

/-- The open part: the uniform bound on the large-support family 7 ≤ ω(n). -/
def H1 : Prop :=

  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (¬43 ∣ padicValNat 2 n) →
    (S.card = 2 → ∀ z ∈ S,z ≠ 65537 → z<8050 ∧ (z%3 = 2 → z<4340)) →
    (¬(8191 ∣ n ∧ ¬8191^2 ∣ n)) → S.card ≤ 4 →
    (¬(7927 ∣ n ∧ ¬7927^2 ∣ n) → S.card = 2) →
    7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

/-- Proved bridge: small support ω(n) < 7 makes the family finite, hence bounded. -/
def H2 : Prop :=

  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (¬43 ∣ padicValNat 2 n) →
    (S.card = 2 → ∀ z ∈ S,z ≠ 65537 → z<8050 ∧ (z%3 = 2 → z<4340)) →
    (¬(8191 ∣ n ∧ ¬8191^2 ∣ n)) → S.card ≤ 4 →
    (¬(7927 ∣ n ∧ ¬7927^2 ∣ n) → S.card = 2) →
    ¬ 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 16000000 in
lemma small_support_bound : H2 := by
  classical
  have hk : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = k → padicValNat 2 n ≤ B := by
    intro k
    let s : Finset ℕ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).toFinset
    refine ⟨s.sup (fun n => padicValNat 2 n), ?_⟩
    intro n hn hcard
    have hmem : n ∈ s := by
      simp [s, hn, hcard]
    exact Finset.le_sup hmem
  let B : ℕ → ℕ := fun k => Classical.choose (hk k)
  have hB : ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card = k → padicValNat 2 n ≤ B k := by
    intro k
    exact Classical.choose_spec (hk k)
  refine ⟨(Finset.range 7).sup B, ?_⟩
  intro n hn hsq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res ferm no43 pair pos k4 k7 hbig
  have hlt : n.primeFactors.card < 7 := Nat.lt_of_not_ge hbig
  have hle6 : n.primeFactors.card ≤ 6 := Nat.le_of_lt_succ hlt
  have hmem : n.primeFactors.card ∈ Finset.range 7 := by
    simpa only [Finset.mem_range] using hlt
  exact le_trans (hB (n.primeFactors.card) n hn rfl) (Finset.le_sup hmem)

set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hn hsq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res ferm no43 pair pos k4 k7
  by_cases hbig : 7 ≤ n.primeFactors.card
  · exact (hA1 n hn hsq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res ferm no43 pair pos k4 k7 hbig).trans (Nat.le_max_left A1 A2)
  · exact (hA2 n hn hsq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 sm h223 h991 h1783 ha thick card res ferm no43 pair pos k4 k7 hbig).trans (Nat.le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R2
