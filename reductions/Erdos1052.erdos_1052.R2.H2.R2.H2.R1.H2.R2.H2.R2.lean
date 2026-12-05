import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

/-!
# Two-adic valuation laws for odd prime powers and Fermat-type seeds (R2) for Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`.
- `H2`: Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`.
- `H3`: Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R2

/-- Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

/-- Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

/-- Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`. -/
def H3 : Prop :=
  ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2) →
  (∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)) →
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

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R2
