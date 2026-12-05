import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1

/-! A reduction of the fixed-budget prime-index bound to a signed-digit estimate
and a bound at fixed five-exponent.

KaleidoKurt's earlier reduction (PR 54746) splits the prime divisors of the
unitary perfect number into the two components used here. It builds on the
binary-exponent reduction of MacChan1203, Graham's prime paths as formalized
by adammcarter, and the modulo-eight restriction of RGerhardt-Pressmind,
aroth01, DPS0340, and npnelson. The estimate in H1 is the signed base-five
weight argument of kaleidoKurt's research team, applied to the component of
1 + 5^e after the forced factors 13 and 7 have been removed. Bounding the
binary prime index at a fixed supplier and a fixed e then suffices, since
H1 leaves only finitely many e at each binary five-budget. The base 13
uses the comparisons 3^17 < 2^27 and 5^27 < 13^17.
https://github.com/lefttosolve2/open-math-agents/pull/54746
https://github.com/lefttosolve2/open-math-agents/pull/49842
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    2 < n.factorization 5 → n.factorization 5 % 4 = 2 →
    padicValNat 2 n % 4 = 2 →
    ∀ F G : Finset ℕ, Disjoint F G → F∪G = (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ)) →
    (∃ i j : ℕ, (2^(padicValNat 2 n)+1)*(∏ p∈F,(p+1)) = 2^i*5^j*(∏ p∈F,p)) →
    (∃ i j : ℕ, (1+5^(n.factorization 5))*(∏ p∈G,(p+1)) = 2^i*5^j*(∏ p∈G,p)) →
    81 * (n.factorization 5 / 2) < 13 ^ ((∑ p∈F,(p+1).factorization 5) + 1)

def H2 : Prop := ∀ q ∈ ([11,23,29,47,59] : List ℕ), ∀ e : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, n.factorization 5 = e → Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n / 2 → ¬ 5 ∣ padicValNat 2 n / 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    n.factorization 5 % 668 ≠ 334 →
    q ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ∃ j : ℕ, r+1 = (6*j+4)*q) →
    ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2 → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1.H3 := by
  classical
  intro weight fixed q hq S
  let bound (e : ℕ) := (fixed q hq e).choose
  let exponents := Finset.range (2 * 13 ^ (S + 1) + 3)
  refine ⟨exponents.sup bound, ?_⟩
  intro n hn hs he ev sieve ao a14 val seed e4 d13 d7 a12 a4 nd3 nd5 divs e334 qn edge
    F G dis cover left right cost p prime divides
  have estimate := weight n hn hs (by omega) e4 a4 F G dis cover left right
  have increase : (13 : ℕ) ^ ((∑ r∈F,(r+1).factorization 5) + 1) ≤ 13 ^ (S + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ cost)
  have small := estimate.trans_le increase
  have member : n.factorization 5 ∈ exponents := Finset.mem_range.mpr (by omega)
  have atExponent : p ≤ bound (n.factorization 5) :=
    (fixed q hq (n.factorization 5)).choose_spec n rfl hn hs he ev sieve ao a14 val seed
      e4 d13 d7 a12 a4 nd3 nd5 divs e334 qn edge p prime divides
  exact atExponent.trans (Finset.le_sup (f := bound) member)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1
