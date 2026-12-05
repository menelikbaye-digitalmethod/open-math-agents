import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1

/-! Compare the two binary components before and after the deletion in #59375.
The quotient remaining at the smaller component consists of the unmarked powers for
the full component and the powers of primes which lose divisibility upon deletion.
Every such prime detects a deleted prime in its multiplicative order. A cardinality
bound makes uniform bounds for the two factors sufficient.
The single-component cancellation theorem is due to @sobrien032 (#59375).
The support estimate is adapted from @strantalis (3114c9ad47). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1
open Finset

/-- The exact product left by cancellation and the order restriction on every extra prime. -/
def H1 : Prop :=
  ∀n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀S : Finset ℕ,
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S,128≤z ∧ S.card+3≤z) →
    ∏z∈S,(((z:ℚ)+1)/(z-2-S.card))≤2101/2097 →
    padicValNat 2 n%128=64 → (274177∈S ∨ 137089∈S) →
    let a := padicValNat 2 n
    let G := a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏p∈a.primeFactors \ G,p^a.factorization p
    let D := (a.primeFactors \ G).filter (fun q=>q∣2^a+1 ∧ ¬q∣2^M+1)
    M/Nat.gcd M (2^M+1) = (a/Nat.gcd a (2^a+1)) * ∏q∈D,q^a.factorization q ∧
    D.card≤516 ∧ ∀q∈D,q∈S ∧ q%3=1 ∧ 2556673≤q ∧
      ∃p∈G, p∈S ∧ 3329≤p ∧ 768*p∣q-1

/-- Bound the residual product for the full binary component, before any deletion. -/
def H2 : Prop :=
  ∃U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a:=padicValNat 2 n
    a/Nat.gcd a (2^a+1)≤U

/-- Bound each lost prime power uniformly in the prime. Its multiplicative order
must detect a different, smaller, shared prime of residue two. -/
def H3 : Prop :=
  ∃V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a := padicValNat 2 n
    let G := a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏p∈a.primeFactors \ G,p^a.factorization p
    ∀q∈S, q∣a → q%3=1 → q∣2^a+1 → ¬q∣2^M+1 → 2556673≤q →
      (∃p∈G,p∈S ∧ 3329≤p ∧ 768*p∣q-1) → q^a.factorization q≤V

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro classify small powers
  obtain ⟨U,hu⟩ := small
  obtain ⟨V,hv⟩ := powers
  refine ⟨U*(max 1 V)^516,?_⟩
  intro n hn sq S hs dom adm four h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anc
  let a := padicValNat 2 n
  let G := a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
  let M := ∏p∈a.primeFactors \ G,p^a.factorization p
  let D := (a.primeFactors \ G).filter (fun q=>q∣2^a+1 ∧ ¬q∣2^M+1)
  have facts := classify n hn S hs dom adm dy anc
  change M/Nat.gcd M (2^M+1) = (a/Nat.gcd a (2^a+1)) * ∏q∈D,q^a.factorization q ∧
    D.card≤516 ∧ ∀q∈D,q∈S ∧ q%3=1 ∧ 2556673≤q ∧ ∃p∈G,p∈S ∧ 3329≤p ∧ 768*p∣q-1 at facts
  obtain ⟨eq,card,edges⟩ := facts
  have hU := hu n hn sq S hs dom adm four h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anc
  have block := hv n hn sq S hs dom adm four h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anc
  change M/Nat.gcd M (2^M+1) ≤ _
  rw [eq]
  apply Nat.mul_le_mul hU
  calc
    ∏q∈D,q^a.factorization q ≤ ∏_q∈D,max 1 V := by
      apply prod_le_prod'
      intro q hq
      obtain ⟨hsq,mod3,big,edge⟩ := edges q hq
      obtain ⟨keep,hit,lost⟩ := mem_filter.mp hq
      exact (block q hsq (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp keep).1) mod3 hit lost big edge).trans (le_max_right 1 V)
    _ = (max 1 V)^D.card := by simp
    _ ≤ (max 1 V)^516 := Nat.pow_le_pow_right (by omega) card

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1
