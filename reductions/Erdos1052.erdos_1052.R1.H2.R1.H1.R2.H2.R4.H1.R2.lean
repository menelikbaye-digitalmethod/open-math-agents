import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4
import Mathlib

/-!
# Kernel-simple decomposition and 2-adic balance on fixed repeated-prime fibers

`OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H1` asks for a uniform bound `A` on `a = v_2(n)`
when `K`, a repeated odd prime `z`, and `e = v_z(n)` are fixed, for unitary perfect numbers `n`
whose non-simple odd prime set `S` is non-admissible, satisfies `S.card ≤ K`, and has `z ∈ S`.

This reduction splits out two provable structural invariants (distinct from `R1`):
- `H1`: Parameter validity (`1 ≤ K`, `z.Prime`, `z ≠ 2`, `2 ≤ e`, `1 ≤ a`) and the exact
  unitary product split over `{2}`, the non-simple odd primes `S`, and the simple odd primes
  `P = n.primeFactors \ insert 2 S`.
- `H2`: The 2-adic prime-count inequality `S.card + P.card ≤ a + 1` and odd-part divisibility
  `(2 ^ a + 1) ∣ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p)`.
- `H3`: The remaining fiber-bound problem equipped with these exact structural equations.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R2

open Finset
open scoped BigOperators

/-- Parameter validity and kernel-simple factorization of the unitary divisor balance equation. -/
def H1 : Prop :=
  ∀ K z e a n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S → n.factorization 2 = a → n.factorization z = e →
    1 ≤ K ∧ z.Prime ∧ z ≠ 2 ∧ 2 ≤ e ∧ 1 ≤ a ∧
    (∀ p ∈ n.primeFactors \ insert 2 S, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1) ∧
    (2 ^ a + 1) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
      (∏ p ∈ n.primeFactors \ insert 2 S, (p + 1)) =
      2 ^ (a + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ n.primeFactors \ insert 2 S, p)

/-- 2-adic prime-count bound and odd-part divisibility by `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ K z e a n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S → n.factorization 2 = a → n.factorization z = e →
    S.card + (n.primeFactors \ insert 2 S).card ≤ a + 1 ∧
    (2 ^ a + 1) ∣ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ n.primeFactors \ insert 2 S, p)

/-- Fiber bound for surviving pairs carrying the kernel-simple balance equation and 2-adic count bound. -/
def H3 : Prop :=
  ∀ K z e : ℕ, ∃ A : ℕ, ∀ a : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    1 ≤ K ∧ z.Prime ∧ z ≠ 2 ∧ 2 ≤ e ∧ 1 ≤ a ∧
    (∀ p ∈ n.primeFactors \ insert 2 S, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1) ∧
    (2 ^ a + 1) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
      (∏ p ∈ n.primeFactors \ insert 2 S, (p + 1)) =
      2 ^ (a + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ n.primeFactors \ insert 2 S, p) ∧
    S.card + (n.primeFactors \ insert 2 S).card ≤ a + 1 ∧
    (2 ^ a + 1) ∣ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ n.primeFactors \ insert 2 S, p)) → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H1 := by
  intro h1 h2 h3 K z e
  obtain ⟨A, hA⟩ := h3 K z e
  refine ⟨A, fun a hw ⟨n, hn, hnsq, S, hS, hbad, hK, hz, ha, he⟩ => ?_⟩
  obtain ⟨hKpos, hzp, hz2, he2, ha1, hsimple, hbal⟩ :=
    h1 K z e a n hn hnsq S hS hbad hK hz ha he
  obtain ⟨hcount, hdvd⟩ :=
    h2 K z e a n hn hnsq S hS hbad hK hz ha he
  exact hA a hw ⟨n, hn, hnsq, S, hS, hbad, hK, hz, ha, he,
    hKpos, hzp, hz2, he2, ha1, hsimple, hbal, hcount, hdvd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R2
