import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2

/-!
# Repeated odd-prime witness, split unitary balance, and cross-divisibility for R1.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H3` (`4 ∣ a` branch with non-squarefree odd part)
into four steps:
- `H1`: non-squarefreeness of `n / 2 ^ a` yields a repeated odd prime `r ∈ n.primeFactors`
  with `r ≠ 2` and `2 ≤ n.factorization r`.
- `H2`: `4 ≤ padicValNat 2 n`, exact split unitary balance over `{2}`, `R`, `S`, and prime-count
  bound `S.card + R.card ≤ padicValNat 2 n + 1`.
- `H3`: `2 ^ a + 1 ∣ n / 2 ^ a` and coprime cross-divisibility of every `q ^ e_q` (`q ∈ R`).
- `H4`: uniform bound `padicValNat 2 n ≤ A` under these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

/-- Non-squarefreeness of the odd part forces a repeated odd prime factor `r ∈ n.primeFactors`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r

/-- Exact split unitary balance, `4 ≤ padicValNat 2 n`, and `S.card + R.card ≤ padicValNat 2 n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ padicValNat 2 n ∧
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) ∧
    S.card + R.card ≤ padicValNat 2 n + 1

/-- Odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` and coprime cross-divisibility of every
repeated odd prime power `q ^ e_q` (`q ∈ R`). -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))

/-- Uniform bound on `padicValNat 2 n` in the `0 mod 4` branch equipped with a repeated odd
prime witness, `4 ≤ a`, odd-part divisibility, and cross-divisibility. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    4 ≤ padicValNat 2 n → S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn hnsq ha1 h4a hnot3 hnot5 hq8 => ?_⟩
  have hrep := h1 n hn hnsq
  obtain ⟨ha4, hbal, hcnt⟩ := h2 n hn ha1 h4a
  obtain ⟨hodd_dvd, hcross⟩ := h3 n hn ha1 hbal
  exact hA n hn hnsq ha1 h4a hnot3 hnot5 hq8 hrep ha4 hcnt hodd_dvd hcross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1
