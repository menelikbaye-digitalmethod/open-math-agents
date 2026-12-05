import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @sarrazola

/-!
Exponent descent in the two-prime kernel S = {65537, q}.

Write t = a/16. Every residue-two prime of 2^a+1 other than 5 is repeated,
because 5 alone supplies the simple prime 3. So in this kernel it is 65537
or q. If a residue-two prime r of the seed divides t, then the quotient
(x^r+1)/(x+1) with x = 2^(16 t/r) is 1 modulo 3 and has r exactly once.
So it carries a new residue-two seed prime p with r dividing p-1
(ExponentDescent.successor in the reduction of PR 51096). For r = 65537
this p exceeds 65537 > q, and for r = q it must be 65537, which forces q to
divide 65536. Either way p is not in S.

The first step records the two exclusions. The 65537-part of t is trivial,
and so is the q-part when q is 2 modulo 3 and divides the seed. The second
step keeps the bound on a with these exclusions added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Exponent descent: neither residue-two kernel prime that divides the seed divides t. -/
def H1 : Prop :=
  ∀ q : Fin 40422, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 48 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    2735 ≤ q.val → S = {65537, q.val} →
    ¬ 65537 ∣ padicValNat 2 n / 16 ∧
      (q.val % 3 = 2 → q.val ∣ 2 ^ padicValNat 2 n + 1 → ¬ q.val ∣ padicValNat 2 n / 16)

/-- The two-prime kernel with seed purity and the two descent exclusions. -/
def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 16 → p ∣ 2 ^ padicValNat 2 n + 1 →
      p = 65537 ∨ p = q.val) →
    ¬ 65537 ∣ padicValNat 2 n / 16 →
    (q.val % 3 = 2 → q.val ∣ 2 ^ padicValNat 2 n + 1 → ¬ q.val ∣ padicValNat 2 n / 16) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q
  obtain ⟨A, bound⟩ := h2 q
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32
    h65 hq hSeq h128 pure
  obtain ⟨e1, e2⟩ := h1 q n hn S hS h3 h5 h48 h32 hq hSeq
  exact bound n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32
    h65 hq hSeq h128 pure e1 e2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
