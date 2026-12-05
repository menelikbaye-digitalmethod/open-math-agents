import OMAReductions.R_Erdos387_erdos_387_R1
import Mathlib

/-! Sub-reduction of `H2` of `Erdos387.erdos_387.R1` (the simultaneous counting statement)
into the separate divisor regimes of Bui-Naprienko-Pratt-Zaharescu, *Binomial coefficients with
divisors avoiding an interval*, arXiv:2605.21221, Section 6.

Fixed data: a window constant `B`, a large `k`, a covering progression `n ≡ a [MOD M]` with
cofactors `g i ≥ B`, the scale `X = t^(600*k^100)` and the sifted sample
`S = {n ∈ (X, 2X] : n ≡ a [MOD M], every prime factor p of n.choose k has p^(3^k) ≥ X}`
(the set counted in (6.3) of the paper, with `z = X^(3^(-k))`).
A divisor of `n.choose k` in `(n/B, n]` is written `∏ i, u i` with `u i ∣ (n - i) / g i`.
- `H1` (elementary: sieve only; Propositions 6.1, 6.2 and 6.5): some `u i > X^(101/200)`
  (divisor switching), or `n.choose k` has two close primes `X^(1/(2k)) < r < q ≤ X^(101/300)`,
  `q < X^(1/k^4) * r`.
- `H2` (Proposition 6.3, Weil bound for Kloosterman sums): all `u i ≤ X^(101/200)` and some
  `u i > X^(101/300)`.
- `H3` (Proposition 6.4, bilinear forms in short incomplete Kloosterman sums): all
  `u i ≤ X^(101/300)` and some `u i = r * s` with `r, s > X^(1/k^100)`.
- `H4` (Proposition 6.6, q-van der Corput): all `u i ≤ X^(101/300)`, `u i = f i * q i` with
  `f i ≤ X^(3/k^100)` and `q i` equal to 1 or a prime above `X^(1/k^100)`, and the largest `q i`
  exceeds every other one by the factor `X^(1/k^4)`.
Each hypothesis says the regime occupies less than 1/8 (H1, H2) or 1/4 (H3, H4) of `S` for all
large `t`; in particular each contains the lower-bound sieve `S ≠ ∅` of Proposition 6.1. -/
-- Credit: @LordMike

namespace OMA.R_Erdos387_erdos_387_R1_H2_R1
open Finset Filter
open scoped Classical

/-- Elementary regimes (BNPZ Propositions 6.2 and 6.5, relative to the sieve lower bound 6.1):
a factor above `X^(101/200)`, or two close prime factors of the binomial coefficient. -/
def H1 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k+1)).filter Nat.Prime, p^(Nat.log p k+1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬p ∣ n.choose k) →
  ∀ᶠ t : ℕ in atTop,
    let X := t^(600*k^100)
    let S := (Ioc X (2*X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → X ≤ p^3^k)
    8*(S.filter (fun n =>
      (∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        ∃ i, t^(303*k^100) < u i) ∨
      (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ∣ n.choose k ∧ r ∣ n.choose k ∧ t^(300*k^99) < r ∧
        r < q ∧ q ≤ t^(202*k^100) ∧ q < t^(600*k^96)*r))).card < S.card

/-- Medium factor regime (BNPZ Proposition 6.3; Weil bound for Kloosterman sums). -/
def H2 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k+1)).filter Nat.Prime, p^(Nat.log p k+1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬p ∣ n.choose k) →
  ∀ᶠ t : ℕ in atTop,
    let X := t^(600*k^100)
    let S := (Ioc X (2*X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → X ≤ p^3^k)
    8*(S.filter (fun n =>
      ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        (∀ i, u i ≤ t^(303*k^100)) ∧ ∃ i, t^(202*k^100) < u i)).card < S.card

/-- Convenient factorization regime (BNPZ Proposition 6.4; bilinear forms in short incomplete
Kloosterman sums). -/
def H3 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k+1)).filter Nat.Prime, p^(Nat.log p k+1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬p ∣ n.choose k) →
  ∀ᶠ t : ℕ in atTop,
    let X := t^(600*k^100)
    let S := (Ioc X (2*X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → X ≤ p^3^k)
    4*(S.filter (fun n =>
      ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        (∀ i, u i ≤ t^(202*k^100)) ∧ ∃ i r s, u i = r*s ∧ t^600 < r ∧ t^600 < s)).card < S.card

/-- Almost-prime factors with a dominant prime (BNPZ Proposition 6.6; q-van der Corput). -/
def H4 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k+1)).filter Nat.Prime, p^(Nat.log p k+1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬p ∣ n.choose k) →
  ∀ᶠ t : ℕ in atTop,
    let X := t^(600*k^100)
    let S := (Ioc X (2*X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → X ≤ p^3^k)
    4*(S.filter (fun n =>
      ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        (∀ i, u i ≤ t^(202*k^100)) ∧ ∃ f q : Fin k → ℕ,
        (∀ i, u i = f i*q i ∧ f i ≤ (t^600)^3 ∧ (q i = 1 ∨ (q i).Prime ∧ t^600 < q i)) ∧
        ∃ i j, i ≠ j ∧ t^(300*k^99) < q j ∧ q j < q i ∧ q i ≤ t^(202*k^100) ∧
          (∀ l, q l ≤ q i) ∧ (∀ l, l ≠ i → q l ≤ q j) ∧
          ∀ l, l ≠ i → t^(600*k^96)*q l ≤ q i)).card < S.card

lemma cofactor_dvd_choose (n k : ℕ) (g : Fin k → ℕ) (pg : ∏ i, g i = k.factorial)
    (dg : ∀ i : Fin k, g i ∣ n-i) (i : Fin k) : (n-i)/g i ∣ n.choose k := by
  rw [OMA.R_Erdos387_erdos_387_R1.cofactorization n k g pg dg]
  exact Finset.dvd_prod_of_mem (fun i : Fin k => (n-i)/g i) (Finset.mem_univ i)

lemma core (B k t a M : ℕ) (g : Fin k → ℕ) (R : ℕ → Prop) (A A' C D : Finset ℕ)
    (ht : max (2*B) k ≤ t) (hk : 3 ≤ k) (pg : ∏ i, g i = k.factorial)
    (dg : ∀ n > k, n ≡ a [MOD M] → ∀ i : Fin k, g i ∣ n-i)
    (hA : 8*A.card < ((Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter
      (fun n => n ≡ a [MOD M] ∧ R n)).card)
    (hA' : 8*A'.card < ((Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter
      (fun n => n ≡ a [MOD M] ∧ R n)).card)
    (hC : 4*C.card < ((Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter
      (fun n => n ≡ a [MOD M] ∧ R n)).card)
    (hD : 4*D.card < ((Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter
      (fun n => n ≡ a [MOD M] ∧ R n)).card)
    (mA : ∀ n ∈ (Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter (fun n => n ≡ a [MOD M] ∧ R n),
      ((∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        ∃ i, t^(303*k^100) < u i) ∨
      (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ∣ n.choose k ∧ r ∣ n.choose k ∧ t^(300*k^99) < r ∧
        r < q ∧ q ≤ t^(202*k^100) ∧ q < t^(600*k^96)*r)) → n ∈ A)
    (mA' : ∀ n ∈ (Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter (fun n => n ≡ a [MOD M] ∧ R n),
      (∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        (∀ i, u i ≤ t^(303*k^100)) ∧ ∃ i, t^(202*k^100) < u i) → n ∈ A')
    (mC : ∀ n ∈ (Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter (fun n => n ≡ a [MOD M] ∧ R n),
      (∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        (∀ i, u i ≤ t^(202*k^100)) ∧ ∃ i r s, u i = r*s ∧ t^600 < r ∧ t^600 < s) → n ∈ C)
    (mD : ∀ n ∈ (Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter (fun n => n ≡ a [MOD M] ∧ R n),
      (∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) ∧ n < B*(∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
        (∀ i, u i ≤ t^(202*k^100)) ∧ ∃ f q : Fin k → ℕ,
        (∀ i, u i = f i*q i ∧ f i ≤ (t^600)^3 ∧ (q i = 1 ∨ (q i).Prime ∧ t^600 < q i)) ∧
        ∃ i j, i ≠ j ∧ t^(300*k^99) < q j ∧ q j < q i ∧ q i ≤ t^(202*k^100) ∧
          (∀ l, q l ≤ q i) ∧ (∀ l, l ≠ i → q l ≤ q j) ∧
          ∀ l, l ≠ i → t^(600*k^96)*q l ≤ q i) → n ∈ D) :
    ∃ E : Fin 4 → Finset ℕ,
      (∀ j, 4*(E j).card < ((Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter
        (fun n => n ≡ a [MOD M] ∧ R n)).card) ∧
      ∀ n ∈ (Ioc (t^(600*k^100)) (2*t^(600*k^100))).filter (fun n => n ≡ a [MOD M] ∧ R n),
        k < n ∧ t^(600*k^100) ≤ 2*n ∧ n ≤ 2*t^(600*k^100) ∧ n ≡ a [MOD M] ∧
        ∀ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n-i)/g i) →
          n < B*(∏ i, u i) → (∏ i, u i) ≤ n →
          ((∃ i, t^(202*k^100) < u i) → n ∈ E 0) ∧
          ((∀ i, u i ≤ t^(202*k^100)) → (∃ i r s, u i = r*s ∧ t^600 < r ∧ t^600 < s) → n ∈ E 1) ∧
          ((∀ i, u i ≤ t^(202*k^100)) → ∀ f q : Fin k → ℕ, (∀ i, u i = f i*q i ∧ f i ≤ (t^600)^3 ∧
            (q i = 1 ∨ (q i).Prime ∧ t^600 < q i)) → ∀ i j, i ≠ j → t^(300*k^99) < q j →
            q j < q i → q i ≤ t^(202*k^100) →
            (∀ l, q l ≤ q i) → (∀ l, l ≠ i → q l ≤ q j) →
            (q i < t^(600*k^96)*q j → n ∈ E 2) ∧
            ((∀ l, l ≠ i → t^(600*k^96)*q l ≤ q i) → n ∈ E 3)) := by
  refine ⟨![A ∪ A', C, A, D], ?_, ?_⟩
  · intro j
    have hu := Finset.card_union_le A A'
    fin_cases j
    · show 4*(A ∪ A').card < _
      omega
    · exact hC
    · show 4*A.card < _
      omega
    · exact hD
  · intro n hn
    obtain ⟨hI, hmod, -⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hI
    have tk : k ≤ t := (le_max_right _ _).trans ht
    have t1 : 1 ≤ t := by have := le_max_left (2*B) k; omega
    have tX : t ≤ t^(600*k^100) := Nat.le_self_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))) t
    have kn : k < n := by omega
    refine ⟨kn, by omega, hi, hmod, ?_⟩
    intro u ud w1 w2
    refine ⟨?_, ?_, ?_⟩
    · intro big
      show n ∈ A ∪ A'
      by_cases h : ∃ i, t^(303*k^100) < u i
      · exact Finset.mem_union_left _ (mA n hn (Or.inl ⟨u, ud, w1, w2, h⟩))
      · push Not at h
        exact Finset.mem_union_right _ (mA' n hn ⟨u, ud, w1, w2, h, big⟩)
    · intro all sp
      show n ∈ C
      exact mC n hn ⟨u, ud, w1, w2, all, sp⟩
    · intro all f q hf i j ij lo' lt hi' mx sm
      have Wpos : 1 ≤ t^(300*k^99) := Nat.one_le_pow _ _ t1
      have pj : (q j).Prime := ((hf j).2.2.resolve_left (by omega)).1
      have pi : (q i).Prime := ((hf i).2.2.resolve_left (by omega)).1
      have dv (l : Fin k) : q l ∣ n.choose k :=
        (Dvd.intro_left (f l) (hf l).1.symm).trans
          ((ud l).trans (cofactor_dvd_choose n k g pg (dg n kn hmod) l))
      refine ⟨?_, ?_⟩
      · intro near
        show n ∈ A
        exact mA n hn (Or.inr ⟨q i, q j, pi, pj, dv i, dv j, lo', lt, hi', near⟩)
      · intro far
        show n ∈ D
        exact mD n hn ⟨u, ud, w1, w2, all, f, q, hf, i, j, ij, lo', lt, hi', mx, sm, far⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos387_erdos_387_R1.H2 := by
  intro h1 h2 h3 h4 B hB
  obtain ⟨K1, e1⟩ := h1 B hB
  obtain ⟨K2, e2⟩ := h2 B hB
  obtain ⟨K3, e3⟩ := h3 B hB
  obtain ⟨K4, e4⟩ := h4 B hB
  refine ⟨max (max K1 K2) (max K3 K4), fun k hk a g => ?_⟩
  intro M gb pg prog
  have c1 := e1 k (by omega) a g gb pg prog
  have c2 := e2 k (by omega) a g gb pg prog
  have c3 := e3 k (by omega) a g gb pg prog
  have c4 := e4 k (by omega) a g gb pg prog
  obtain ⟨t, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ht⟩⟩ :=
    ((((c1.and c2).and c3).and c4).and (eventually_ge_atTop (max (2*B) k))).exists
  obtain ⟨E, hE⟩ := core B k t a M g _ _ _ _ _ ht (by omega) pg (fun n hn hm => (prog n hn hm).1)
    a1 a2 a3 a4
    (fun n hn h => Finset.mem_filter.mpr ⟨hn, h⟩) (fun n hn h => Finset.mem_filter.mpr ⟨hn, h⟩)
    (fun n hn h => Finset.mem_filter.mpr ⟨hn, h⟩) (fun n hn h => Finset.mem_filter.mpr ⟨hn, h⟩)
  exact ⟨t, ht, _, E, hE⟩

end OMA.R_Erdos387_erdos_387_R1_H2_R1
