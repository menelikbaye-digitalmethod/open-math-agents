import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

/-!
# External squares close whole cores and whole residue classes of the exponent

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H1`: bound, uniformly in `a`,
the unary parents `p = 2^e q - 1` above the core whose sole odd child is a Mersenne prime
`q = 2^m - 1` with `m ≡ 1 (mod 4)`.

Write `σ = K(c) = ∏_{v ∣ c} (1 + v^{v_v(c)})`, so that `σ*(2^a c) = (2^a + 1) σ`.
If an odd prime `g ∤ c` has `g² ∣ (2^a + 1) σ`, the balance
`σ*(2^a c) ∏ (1+p) = 2^{a+1} c ∏ p` is impossible: `g` is coprime to `2^{a+1} c`, and the
product of the distinct primes of `S` has `g`-adic valuation at most one (`H1`).

This closes, with bound `0`, two infinite families of cases of the parent statement:

* whole cores: every `c` with an external square in `σ`, e.g. `c = 7² m`
  (`1 + 7² = 2·5²`, `gcd(m, 35) = 1`), `c = 41² m` (`1 + 41² = 2·29²`) or `c = 5³ m`
  (`1 + 5³ = 2·3²·7`), for all `a`;
* whole residue classes of `a` for each remaining core: if `3 ∤ c`, every `a ≡ 3 (mod 6)`
  (`9 ∣ 2^a + 1`); if `3 ∣ c`, `5 ∤ c`, every `a ≡ 10 (mod 20)`; and if an external prime
  `g ∣ σ` has even order of `2`, the class `a ≡ ord_g(2)/2` (e.g. `c = 9`: `a ≡ 2 (mod 4)`;
  `c = 25`: `a ≡ 6 (mod 12)`).

The remaining bound `H2` is the parent statement restricted to the other cores and, for each,
to the other exponents. No constant is added to the bound.
The pattern follows the external-square closures of PRs 57311 and 81431.

Credit: @m-miyawaki-m
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2

open Finset
open scoped Classical

/-- An external odd prime cannot divide `(2^a+1) σ` twice when the balance holds. -/
def H1 : Prop :=
  ∀ (a c : ℕ) (S : Finset ℕ), Odd c → 0 < a → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ (2^a*c).primeFactors, (1 + p^(2^a*c).factorization p)) * (∏ p ∈ S, (1 + p))
      = (2*(2^a*c)) * (∏ p ∈ S, p) →
    ∀ g : ℕ, g.Prime → g ≠ 2 → ¬ g ∣ c →
      ¬ g*g ∣ (2^a+1) * ∏ v ∈ c.primeFactors, (1 + v^c.factorization v)

/-- Remaining bound: the parent statement for cores without an external square in `σ`,
and exponents without an external square in `(2^a+1) σ`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    (∀ g : ℕ, g.Prime → g ≠ 2 → ¬ g ∣ c →
      ¬ g*g ∣ ∏ v ∈ c.primeFactors, (1 + v^c.factorization v)) →
    ∃ h K : ℕ, ∀ a : ℕ, (∀ g : ℕ, g.Prime → g ≠ 2 → ¬ g ∣ c →
      ¬ g*g ∣ (2^a+1) * ∏ v ∈ c.primeFactors, (1 + v^c.factorization v)) → ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let d := fun v => ordCompl[2] (1+v)
    let j := fun v : ℕ => (1+v).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    (X.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=1 ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0=q → (∀ i<l, x (i+1)+1=2^e*x i) →
        (∀ i≤l, (x i).Prime) → l < if q∣2^e-1 then q else m) ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0=q → (∀ i<l, x (i+1)+1=2*x i) →
        (x l).Prime → x l∣2^a+1 → a.factorization 2≤l))).card≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 c hc pw
  by_cases core : ∀ g : ℕ, g.Prime → g ≠ 2 → ¬ g ∣ c →
      ¬ g*g ∣ ∏ v ∈ c.primeFactors, (1 + v^c.factorization v)
  · obtain ⟨h, K, hB⟩ := h2 c hc pw core
    refine ⟨h, K, ?_⟩
    intro a S
    by_cases seed : ∀ g : ℕ, g.Prime → g ≠ 2 → ¬ g ∣ c →
        ¬ g*g ∣ (2^a+1) * ∏ v ∈ c.primeFactors, (1 + v^c.factorization v)
    · exact hB a seed S
    · intro b σ u d j E up N X ha _ _ prime bal
      exfalso
      simp only [not_forall, not_not] at seed
      obtain ⟨g, hg, h2g, hgc, hd⟩ := seed
      exact h1 a c S hc (by omega) (fun p hp => (prime p hp).1) bal g hg h2g hgc hd
  · refine ⟨0, 0, ?_⟩
    intro a S b σ u d j E up N X ha _ _ prime bal
    exfalso
    simp only [not_forall, not_not] at core
    obtain ⟨g, hg, h2g, hgc, hd⟩ := core
    exact h1 a c S hc (by omega) (fun p hp => (prime p hp).1) bal g hg h2g hgc
      (Dvd.dvd.mul_left hd _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2
