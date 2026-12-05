import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`.
- `H2`: Three-adic valuation lower bound over any finite set `P` of bases.
- `H3`: Evenness `1 ≤ n.factorization 2` and seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R3

/-- Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`. -/
def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Three-adic valuation lower bound over any finite set `P` of bases. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Evenness `1 ≤ n.factorization 2` and seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
  (
    ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
        ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
          let b := 2^a*c
          let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
          let m := ∏ l ∈ T, l
          let A := u*(∏ l ∈ T, (1+l))
          let B := (2*b)*m
          let n := A/(A.gcd B)
          let v := B/(A.gcd B)
          let k := (n+1).gcd v
          let P := (n+1)/k
          5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → ¬ k.Coprime m →
          (let x := P.minFac
           let y := P/x
           x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
            P=x*y ∧ v=k*((1+x)*(1+y)) ∧
            let W := insert n (insert x (insert y T))
            4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →
            P ≤ K*(v/k-P)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R3
