import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2
import Mathlib.NumberTheory.Chebyshev

/-!
# Limiting prime forests when an escaping seed shift meets the fixed core

A fixed odd prime t dividing the core must divide one marked shift infinitely
often. Every finite part of the limiting support then uses strictly less
than the available t-adic valuation. Its Euler product is exactly 2c/σ*(c).
If it contains finitely many Mersenne primes, it is, outside a finite set,
the disjoint union of at least two infinite chains q(n+1)+1=2^e(n)q(n).

The extraction is the first step. The other two steps ask whether both
marked primes can escape in each of these two situations. They concern
actual balanced completions, and preserve the common core valuation deficit.

Credit: @manolosake. The core-hitting shift-child step is due to @DPS0340
and the registered seed-pair bound to @eltociear. The factored balance is
due to @Progren. The finite forcing work builds on @edzhuang with forest
discussion by @sobrien032. S. W. Graham (1989) introduced the finite
prime-chain method for squarefree odd parts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1

open Filter Topology Classical

def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ), Odd c →
    (∀ n, 0 < a n ∧ (∀ q ∈ S n, q.Prime ∧ ¬q ∣ 2^(a n)*c) ∧
      σ (2^(a n)*c)*(∏ q ∈ S n, (1+q)) = (2*(2^(a n)*c))*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    Tendsto a atTop atTop → Tendsto (fun n => min (p n) (r n)) atTop atTop →
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ q, ∀ᶠ n in atTop, q ∈ S (φ n) ↔ q ∈ L) ∧ L.Infinite ∧
      Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) ∧
      (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) ∧
      ({q ∈ L | ∃ k : ℕ, 1+q=2^k}.Infinite ∨
       ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n))

def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    ({q ∈ L | ∃ k : ℕ, 1+q=2^k}.Infinite) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

def H3 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H1 := by
  intro compact mersenne chains
  classical
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  let good (c a : ℕ) (S : Finset ℕ) (p r : ℕ) : Prop :=
    let b := 2^a*c
    let u := σ b
    5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) ∧
      p ∈ S ∧ r ∈ S ∧ p ≠ r ∧ p*r ∣ 2^a+1 ∧ 3<p ∧ 3<r ∧
      1 < ordCompl[2] (1+p) ∧ 1 < ordCompl[2] (1+r) ∧
      (¬Nat.Coprime (1+p) c ∨ ¬Nat.Coprime (1+r) c)
  by_contra failBound
  have witnesses : ∃ c : ℕ, Odd c ∧ (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) ∧
      ∀ B : ℕ, ∃ a S p r, good c a S p r ∧ B < min p r := by
    by_contra none
    apply failBound
    intro c hc hpow
    by_contra nobound
    apply none
    refine ⟨c,hc,hpow,?_⟩
    intro B
    by_contra noSeq
    apply nobound
    refine ⟨B,?_⟩
    intro a S b u ha hs hsub hq hbal p r hp hr pair ps rs ne p3 r3 po ro hit
    by_contra! hmin
    exact noSeq ⟨a,S,p,r,⟨ha,hs,hsub,hq,hbal,ps,rs,ne,pair,p3,r3,po,ro,hit⟩,hmin⟩
  obtain ⟨c,hc,hpow,h⟩ := witnesses
  choose a S p r goodAt grows using fun n : ℕ => h (2^n+1)
  have exponents (n : ℕ) : n < a n := by
    obtain ⟨_,_,_,_,_,_,_,_,pair,_⟩ := goodAt n
    have pd := (dvd_mul_right (p n) (r n)).trans pair
    have ple := Nat.le_of_dvd (by positivity : 0 < 2^(a n)+1) pd
    have hmin := grows n
    have hlo := min_le_left (p n) (r n)
    by_contra! hn
    have hpow' := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => (exponents n).le) tendsto_id
  have hroots : Tendsto (fun n => min (p n) (r n)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
    intro n
    have hp : n < 2^n := Nat.lt_two_pow_self
    have hg := grows n
    omega
  obtain ⟨L,φ,hφ,stable,_,value,slack,shape⟩ := compact c a S p r hc (fun n => by
    obtain ⟨ha,_,_,hp,hb,pm,rm,_,_,_,_,_,_,hit⟩ := goodAt n
    exact ⟨by omega,hp,hb,pm,rm,hit⟩) ha hroots
  have diverge : Tendsto (fun n => min ((p ∘ φ) n) ((r ∘ φ) n)) atTop atTop :=
    hroots.comp hφ.tendsto_atTop
  rcases shape with many | rays
  · exact mersenne c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow
      (fun n => goodAt (φ n)) stable value slack many diverge
  · exact chains c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow
      (fun n => goodAt (φ n)) stable value slack rays diverge

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1
