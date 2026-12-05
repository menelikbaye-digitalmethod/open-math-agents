import OMAReductions.R_Erdos387_erdos_387_R1
import Mathlib

/-!
Decoupled Euler-product reduction of `Erdos387.erdos_387.R1.H2` (BNPZ, arXiv:2605.21221,
Section 6, Propositions 6.1-6.6) on the polynomial-ratio `t`-rough sifted sample
`S(t) = {n ∈ Ioc X (2 * X) | n ≡ a [MOD M] ∧ ∀ p prime, p ∣ n.choose k → t ≤ p}`
with `X = t^(600 * k^100)` (`z = t = X^(1 / (600 * k^100))`, sieve ratio `s = 300 * k^100`)
and explicit Euler-product benchmark
`L(k, M, X, t) = (X / M) * ∏_{p ∈ (k, t), p prime} (1 - k / p)`.

Author: @Narden91.

Unlike `R1` (`#46307`, which uses `z = X^(3^(-k))` and entangles `S.card` inside every
hypothesis without preprocessing), this reduction cleanly decouples the lower-bound sieve
from all upper-bound exception regimes against the exact Euler product `L` and performs the
algebraic preprocessing for Propositions 6.2, 6.5, and 6.6 unconditionally in `main`:
- `H1` (BNPZ Prop. 6.1, pure lower-bound Fundamental Lemma sieve): `L / 2 ≤ S.card`,
  with zero mention of divisor allocations `u`, `v`, `f`, or `q`;
- `H2` (BNPZ Props. 6.2 & 6.5, pure upper-bound sieve regimes): bounds the divisor-switched
  small-cofactor set (`v < t^(297 * k^100)`, `P < 2 * t^(297 * k^100)`, `g i * v < B * P`,
  `(n - i) * P ≤ n * (g i * v)`) by `< L / 16` and the simplified prime-pair close-prime
  set (`W < q < p < V * q ≤ U`, `p ∣ (n - i) / g i`, `q ∣ (n - j) / g j`) by `< L / 8`;
- `H3` (BNPZ Props. 6.3 & 6.4, Kloosterman / bilinear exponential-sum regimes): bounds the
  medium-large factor set (`u l ≤ t^(303 * k^100)`, some `u i > t^(202 * k^100)`) by
  `< L / 16` and the balanced-split set (`u i = r * s`, `r, s > t^600`) by `< L / 8`;
- `H4` (BNPZ Prop. 6.6, `q`-van der Corput dominant-prime regime): bounds the sharpened
  separated-top-prime set (with proved `(q i).Prime`, `V * W < q i ≤ U`, and
  `t^(396 * k^100) < ∏_{l ≠ i} (f l * q l)`) by `< L / 8`.
-/

namespace OMA.R_Erdos387_erdos_387_R1_H2_R2

open Finset
open scoped Classical

/-- BNPZ Proposition 6.1 (pure lower-bound Fundamental Lemma sieve): the `t`-rough
sifted sample `S(t)` in `(X, 2X]` with `n ≡ a [MOD M]` satisfies `L / 2 ≤ S.card`
against the exact Euler product `L = (X / M) * ∏_{k < p < t} (1 - k / p)`. -/
def H1 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ n.choose k) →
  ∃ t0 : ℕ, ∀ t ≥ max (max (2 * B) k) t0,
    let X := t ^ (600 * k ^ 100)
    let L : ℝ := (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    let S := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p)
    L / 2 ≤ (S.card : ℝ)

/-- BNPZ Propositions 6.2 and 6.5 (pure upper-bound sieve regimes): the divisor-switched
small-cofactor set (`v < t^(297 * k^100)`, `P < 2 * t^(297 * k^100)`) has size `< L / 16`
and the simplified close-prime pair set (`W < q < p < V * q ≤ U`) has size `< L / 8`. -/
def H2 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ n.choose k) →
  ∃ t0 : ℕ, ∀ t ≥ max (max (2 * B) k) t0,
    let X := t ^ (600 * k ^ 100)
    let L : ℝ := (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    let S := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p)
    ((S.filter (fun n => ∃ i : Fin k, ∃ v : ℕ, ∃ u : Fin k → ℕ,
      v ∣ (n - i) / g i ∧ 1 ≤ v ∧ v < t ^ (297 * k ^ 100) ∧
      (∀ l, l ≠ i → u l ∣ (n - l) / g l ∧ 1 ≤ u l) ∧
      (∏ l ∈ univ.erase i, u l) < 2 * t ^ (297 * k ^ 100) ∧
      g i * v < B * (∏ l ∈ univ.erase i, u l) ∧
      (n - i) * (∏ l ∈ univ.erase i, u l) ≤ n * (g i * v))).card : ℝ) < L / 16 ∧
    ((S.filter (fun n => ∃ i j : Fin k, i ≠ j ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      t ^ (300 * k ^ 99) < q ∧ q < p ∧ p < t ^ (600 * k ^ 96) * q ∧ p ≤ t ^ (202 * k ^ 100) ∧
      p ∣ (n - i) / g i ∧ q ∣ (n - j) / g j)).card : ℝ) < L / 8

/-- BNPZ Propositions 6.3 and 6.4 (Kloosterman and bilinear short Kloosterman regimes):
the medium-large factor set (`u l ≤ t^(303 * k^100)`, some `u i > t^(202 * k^100)`) has
size `< L / 16` and the balanced-split set (`u i = r * s`, `r, s > t^600`) has size
`< L / 8`. -/
def H3 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ n.choose k) →
  ∃ t0 : ℕ, ∀ t ≥ max (max (2 * B) k) t0,
    let X := t ^ (600 * k ^ 100)
    let L : ℝ := (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    let S := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p)
    ((S.filter (fun n => ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n - i) / g i) ∧
      n < B * (∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
      (∀ i, u i ≤ t ^ (303 * k ^ 100)) ∧ (∃ i, t ^ (202 * k ^ 100) < u i))).card : ℝ) < L / 16 ∧
    ((S.filter (fun n => ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n - i) / g i) ∧
      n < B * (∏ i, u i) ∧ (∏ i, u i) ≤ n ∧ (∀ i, u i ≤ t ^ (202 * k ^ 100)) ∧
      (∃ i r s, u i = r * s ∧ t ^ 600 < r ∧ t ^ 600 < s))).card : ℝ) < L / 8

/-- BNPZ Proposition 6.6 (`q`-van der Corput dominant-prime regime): the sharpened
separated-top-prime set (with proved `(q i).Prime`, `V * W < q i ≤ U`, and
`t^(396 * k^100) < ∏_{l ≠ i} (f l * q l)`) has size `< L / 8`. -/
def H4 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ n.choose k) →
  ∃ t0 : ℕ, ∀ t ≥ max (max (2 * B) k) t0,
    let X := t ^ (600 * k ^ 100)
    let L : ℝ := (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    let S := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p)
    ((S.filter (fun n => ∃ f q : Fin k → ℕ, (∀ i, f i * q i ∣ (n - i) / g i ∧
      f i * q i ≤ t ^ (202 * k ^ 100) ∧ f i ≤ (t ^ 600) ^ 3 ∧
      (q i = 1 ∨ (q i).Prime ∧ t ^ 600 < q i)) ∧
      n < B * (∏ i, f i * q i) ∧ (∏ i, f i * q i) ≤ n ∧
      ∃ i j : Fin k, i ≠ j ∧ (q i).Prime ∧ t ^ (300 * k ^ 99) < q j ∧
        t ^ (300 * k ^ 99 + 600 * k ^ 96) < q i ∧ q i ≤ t ^ (202 * k ^ 100) ∧
        t ^ (396 * k ^ 100) < ∏ l ∈ univ.erase i, (f l * q l) ∧
        ∀ l, l ≠ i → t ^ (600 * k ^ 96) * q l ≤ q i)).card : ℝ) < L / 8

/-- Scale lower bound: for `k ≥ 3` and `t ≥ max (2 * B) k`, `k < t ^ (600 * k ^ 100)`. -/
lemma k_lt_X {B k t : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k) (ht : max (2 * B) k ≤ t) :
    k < t ^ (600 * k ^ 100) := by
  have htk : k ≤ t := (le_max_right (2 * B) k).trans ht
  have ht2 : 2 ≤ t := by
    have : 2 * B ≤ t := (le_max_left (2 * B) k).trans ht
    omega
  have hexp : 2 ≤ 600 * k ^ 100 := by
    have : 1 ≤ k ^ 100 := Nat.one_le_pow 100 k (by omega)
    omega
  calc
    k ≤ t := htk
    _ < t ^ 2 := by nlinarith
    _ ≤ t ^ (600 * k ^ 100) := Nat.pow_le_pow_right (by omega) hexp

/-- Positivity of the Euler-product benchmark `L` for all `k ≥ 3` and `t ≥ max (2 * B) k`. -/
lemma euler_prod_pos {B k t : ℕ} (hB : 3 ≤ B) (ht : max (2 * B) k ≤ t) :
    let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
    let X := t ^ (600 * k ^ 100)
    (0 : ℝ) < (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p) := by
  dsimp only
  have ht_pos : 0 < t := by have := le_max_left (2 * B) k; omega
  have hX_pos : (0 : ℝ) < (t ^ (600 * k ^ 100) : ℕ) := by
    exact_mod_cast Nat.pow_pos ht_pos
  have hM_pos : (0 : ℝ) <
      (∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1) : ℕ) := by
    exact_mod_cast Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.Prime.pos (Finset.mem_filter.mp hp).2)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p) := by
    refine Finset.prod_pos fun p hp => ?_
    have hkp : k < p := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.Prime.pos (Finset.mem_filter.mp hp).2
    have hkpR : (k : ℝ) < (p : ℝ) := by exact_mod_cast hkp
    rw [sub_pos, div_lt_one hp_pos]
    exact hkpR
  exact mul_pos (div_pos hX_pos hM_pos) hprod_pos

/-- Exponent comparison for the separated-prime cofactor lower bound:
`1 + 1800 + 202 * k ^ 100 ≤ 204 * k ^ 100` whenever `3 ≤ k`. -/
lemma exp_sep_le {k : ℕ} (hk : 3 ≤ k) : 1 + 1800 + 202 * k ^ 100 ≤ 204 * k ^ 100 := by
  have h1 : 3 ^ 7 ≤ k ^ 7 := Nat.pow_le_pow_left hk 7
  have h2 : k ^ 7 ≤ k ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 2187 ≤ k ^ 100 := by omega
  omega

/-- Product factorization of `X = t ^ (600 * k ^ 100)` at the `101/200` cutoff. -/
lemma X_eq_U1_mul_C1 (t k : ℕ) :
    t ^ (600 * k ^ 100) = t ^ (303 * k ^ 100) * t ^ (297 * k ^ 100) := by
  rw [← pow_add]
  congr 1
  ring

/-- Product factorization of `X` at the `204/600` separated-prime cutoff. -/
lemma X_eq_sep_mul (t k : ℕ) :
    t ^ (600 * k ^ 100) = t ^ (204 * k ^ 100) * t ^ (396 * k ^ 100) := by
  rw [← pow_add]
  congr 1
  ring

/-- Unconditional divisor-switching theorem (BNPZ Prop. 6.2 preprocessing):
any allocated factorization with some `u i > t ^ (303 * k ^ 100)` yields a small
cofactor `v ∣ (n - i) / g i` with `1 ≤ v < t ^ (297 * k ^ 100)` and complementary
product `P < 2 * t ^ (297 * k ^ 100)` satisfying the switched window inequalities
`g i * v < B * P` and `(n - i) * P ≤ n * (g i * v)`. -/
lemma divisor_switch_large {B k t n : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k) (ht : max (2 * B) k ≤ t)
    (hnX : t ^ (600 * k ^ 100) < n) (hn2X : n ≤ 2 * t ^ (600 * k ^ 100))
    {g u : Fin k → ℕ} (hgB : ∀ i, B ≤ g i) (hgdvd : ∀ i : Fin k, g i ∣ n - i)
    (hudvd : ∀ i : Fin k, u i ∣ (n - i) / g i)
    (hlo : n < B * (∏ i, u i)) (hhi : (∏ i, u i) ≤ n)
    {i : Fin k} (hbig : t ^ (303 * k ^ 100) < u i) :
    ∃ v : ℕ, v ∣ (n - i) / g i ∧ 1 ≤ v ∧ v < t ^ (297 * k ^ 100) ∧
      (∀ l, l ≠ i → u l ∣ (n - l) / g l ∧ 1 ≤ u l) ∧
      (∏ l ∈ univ.erase i, u l) < 2 * t ^ (297 * k ^ 100) ∧
      g i * v < B * (∏ l ∈ univ.erase i, u l) ∧
      (n - i) * (∏ l ∈ univ.erase i, u l) ≤ n * (g i * v) := by
  have hkn : k < n := (k_lt_X hB hk ht).trans hnX
  have hn_pos : 0 < n := by omega
  have hni_pos : 0 < n - i.val := by omega
  have hgi_pos : 0 < g i := by have := hgB i; omega
  have ht_pos : 0 < t := by have := le_max_left (2 * B) k; omega
  have hU1_pos : 0 < t ^ (303 * k ^ 100) := Nat.pow_pos ht_pos
  have hui_pos : 0 < u i := lt_trans hU1_pos hbig
  obtain ⟨v, hv_eq⟩ := hudvd i
  have hvdvd : v ∣ (n - i) / g i := ⟨u i, by rw [hv_eq, mul_comm]⟩
  have hmul_eq : g i * (u i * v) = n - i := by
    rw [← hv_eq, Nat.mul_div_cancel' (hgdvd i)]
  have hv_pos : 1 ≤ v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, mul_zero, mul_zero] at hmul_eq
    omega
  have hprod_split : ∏ l, u l = u i * ∏ l ∈ univ.erase i, u l :=
    (Finset.mul_prod_erase univ u (mem_univ i)).symm
  have hul_pos : ∀ l : Fin k, 1 ≤ u l := by
    intro l
    by_contra h0
    have hl0 : u l = 0 := by omega
    have hz : (∏ j, u j) = 0 := Finset.prod_eq_zero (mem_univ l) hl0
    rw [hz, mul_zero] at hlo
    omega
  have hP_pos : 0 < ∏ l ∈ univ.erase i, u l :=
    Finset.prod_pos (fun l _ => hul_pos l)
  have hXeq := X_eq_U1_mul_C1 t k
  have hv_lt : v < t ^ (297 * k ^ 100) := by
    have h1 : 3 * (t ^ (303 * k ^ 100) * v) < g i * (u i * v) := by
      have ha : 3 ≤ g i := hB.trans (hgB i)
      have hb : t ^ (303 * k ^ 100) * v < u i * v := Nat.mul_lt_mul_of_pos_right hbig hv_pos
      calc
        3 * (t ^ (303 * k ^ 100) * v) ≤ g i * (t ^ (303 * k ^ 100) * v) :=
          Nat.mul_le_mul_right _ ha
        _ < g i * (u i * v) := Nat.mul_lt_mul_of_pos_left hb hgi_pos
    have h2 : g i * (u i * v) ≤ 2 * (t ^ (303 * k ^ 100) * t ^ (297 * k ^ 100)) := by
      rw [hmul_eq, ← hXeq]
      exact (Nat.sub_le n i.val).trans hn2X
    have h3 : t ^ (303 * k ^ 100) * (3 * v) < t ^ (303 * k ^ 100) * (2 * t ^ (297 * k ^ 100)) := by
      linarith
    have h4 : 3 * v < 2 * t ^ (297 * k ^ 100) := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hP_lt : (∏ l ∈ univ.erase i, u l) < 2 * t ^ (297 * k ^ 100) := by
    have h1 : t ^ (303 * k ^ 100) * (∏ l ∈ univ.erase i, u l) <
        u i * (∏ l ∈ univ.erase i, u l) := Nat.mul_lt_mul_of_pos_right hbig hP_pos
    have h2 : u i * (∏ l ∈ univ.erase i, u l) ≤
        t ^ (303 * k ^ 100) * (2 * t ^ (297 * k ^ 100)) := by
      rw [← hprod_split]
      calc
        ∏ l, u l ≤ n := hhi
        _ ≤ 2 * t ^ (600 * k ^ 100) := hn2X
        _ = t ^ (303 * k ^ 100) * (2 * t ^ (297 * k ^ 100)) := by rw [hXeq]; ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)
  have hgv_lt : g i * v < B * (∏ l ∈ univ.erase i, u l) := by
    have hgv_pos : 0 < g i * v := Nat.mul_pos hgi_pos hv_pos
    have h1 : n * (g i * v) < B * (∏ l, u l) * (g i * v) :=
      Nat.mul_lt_mul_of_pos_right hlo hgv_pos
    have h2 : B * (∏ l, u l) * (g i * v) = B * (g i * (u i * v)) * (∏ l ∈ univ.erase i, u l) := by
      rw [hprod_split]; ring
    have h3 : B * (g i * (u i * v)) * (∏ l ∈ univ.erase i, u l) ≤
        n * (B * (∏ l ∈ univ.erase i, u l)) := by
      rw [hmul_eq]
      have hsub : n - i.val ≤ n := Nat.sub_le n i.val
      calc
        B * (n - i.val) * (∏ l ∈ univ.erase i, u l) ≤
            B * n * (∏ l ∈ univ.erase i, u l) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B hsub)
        _ = n * (B * (∏ l ∈ univ.erase i, u l)) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (h2 ▸ h1) h3)
  have hniP_le : (n - i) * (∏ l ∈ univ.erase i, u l) ≤ n * (g i * v) := by
    have h1 : (∏ l, u l) * (g i * v) ≤ n * (g i * v) := Nat.mul_le_mul_right _ hhi
    have h2 : (∏ l, u l) * (g i * v) = (n - i) * (∏ l ∈ univ.erase i, u l) := by
      rw [hprod_split, ← hmul_eq]; ring
    linarith
  exact ⟨v, hvdvd, hv_pos, hv_lt, fun l _ => ⟨hudvd l, hul_pos l⟩, hP_lt, hgv_lt, hniP_le⟩

/-- Unconditional separated-top-prime bounds (BNPZ Prop. 6.6 preprocessing):
extracts `(q i).Prime`, `V * W < q i`, and the cofactor lower bound
`t ^ (396 * k ^ 100) < ∏_{l ≠ i} (f l * q l)`. -/
lemma separated_prime_bounds {B k t n : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k) (ht : max (2 * B) k ≤ t)
    (hnX : t ^ (600 * k ^ 100) < n) {f q : Fin k → ℕ}
    (hfq_le : ∀ l, f l ≤ (t ^ 600) ^ 3 ∧ (q l = 1 ∨ (q l).Prime ∧ t ^ 600 < q l))
    (hlo : n < B * (∏ l, f l * q l))
    {i j : Fin k} (hij : i ≠ j)
    (hWj : t ^ (300 * k ^ 99) < q j) (hji : q j < q i) (hqiU : q i ≤ t ^ (202 * k ^ 100))
    (hsep : ∀ l, l ≠ i → t ^ (600 * k ^ 96) * q l ≤ q i) :
    (q i).Prime ∧ t ^ (300 * k ^ 99 + 600 * k ^ 96) < q i ∧
      t ^ (396 * k ^ 100) < ∏ l ∈ univ.erase i, (f l * q l) := by
  have ht_pos : 0 < t := by have := le_max_left (2 * B) k; omega
  have hW_ge1 : 1 ≤ t ^ (300 * k ^ 99) := Nat.one_le_pow _ _ ht_pos
  have hqi_gt1 : 1 < q i := by omega
  have hqi_prime : (q i).Prime := ((hfq_le i).2.resolve_left (by omega)).1
  have hV_pos : 0 < t ^ (600 * k ^ 96) := Nat.pow_pos ht_pos
  have hVW_lt : t ^ (300 * k ^ 99 + 600 * k ^ 96) < q i := by
    have h1 : t ^ (600 * k ^ 96) * t ^ (300 * k ^ 99) < t ^ (600 * k ^ 96) * q j :=
      Nat.mul_lt_mul_of_pos_left hWj hV_pos
    have h2 : t ^ (600 * k ^ 96) * q j ≤ q i := hsep j hij.symm
    have heq : t ^ (300 * k ^ 99 + 600 * k ^ 96) = t ^ (600 * k ^ 96) * t ^ (300 * k ^ 99) := by
      rw [pow_add, mul_comm]
    rw [heq]
    exact lt_of_lt_of_le h1 h2
  have hBt : B ≤ t := by
    have : 2 * B ≤ t := (le_max_left (2 * B) k).trans ht
    omega
  have hBfq_le : B * (f i * q i) ≤ t ^ (204 * k ^ 100) := by
    have h1 : B * (f i * q i) ≤ t * ((t ^ 600) ^ 3 * t ^ (202 * k ^ 100)) :=
      Nat.mul_le_mul hBt (Nat.mul_le_mul (hfq_le i).1 hqiU)
    have h2 : t * ((t ^ 600) ^ 3 * t ^ (202 * k ^ 100)) = t ^ (1 + 1800 + 202 * k ^ 100) := by
      simp only [pow_add, pow_mul, pow_one]
      ring
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_right ht_pos (exp_sep_le hk))
  have hprod_split : ∏ l, f l * q l = (f i * q i) * ∏ l ∈ univ.erase i, (f l * q l) :=
    (Finset.mul_prod_erase univ (fun l => f l * q l) (mem_univ i)).symm
  have hD_gt : t ^ (396 * k ^ 100) < ∏ l ∈ univ.erase i, (f l * q l) := by
    have h1 : t ^ (204 * k ^ 100) * t ^ (396 * k ^ 100) <
        t ^ (204 * k ^ 100) * (∏ l ∈ univ.erase i, (f l * q l)) := by
      calc
        t ^ (204 * k ^ 100) * t ^ (396 * k ^ 100) = t ^ (600 * k ^ 100) :=
          (X_eq_sep_mul t k).symm
        _ < n := hnX
        _ < B * (∏ l, f l * q l) := hlo
        _ = (B * (f i * q i)) * (∏ l ∈ univ.erase i, (f l * q l)) := by
          rw [hprod_split]; ring
        _ ≤ t ^ (204 * k ^ 100) * (∏ l ∈ univ.erase i, (f l * q l)) :=
          Nat.mul_le_mul_right _ hBfq_le
    exact Nat.lt_of_mul_lt_mul_left h1
  exact ⟨hqi_prime, hVW_lt, hD_gt⟩

/-- Decoupled real-to-nat bridge for a single exception set bounded by `L / 8`. -/
lemma four_mul_lt_of_real_bound {E S : Finset ℕ} {L : ℝ}
    (hS : L / 2 ≤ (S.card : ℝ)) (hE : (E.card : ℝ) < L / 8) : 4 * E.card < S.card := by
  have hR : ((4 * E.card : ℕ) : ℝ) < (S.card : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hR

/-- Decoupled real-to-nat bridge for the union of two `L / 16`-bounded exception sets. -/
lemma four_mul_union_lt_of_real_bounds {A B S : Finset ℕ} {L : ℝ}
    (hS : L / 2 ≤ (S.card : ℝ)) (hA : (A.card : ℝ) < L / 16) (hB : (B.card : ℝ) < L / 16) :
    4 * (A ∪ B).card < S.card := by
  have hu : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  exact four_mul_lt_of_real_bound hS (by linarith)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos387_erdos_387_R1.H2 := by
  intro h1 h2 h3 h4 B hB
  obtain ⟨K1, hK1⟩ := h1 B hB
  obtain ⟨K2, hK2⟩ := h2 B hB
  obtain ⟨K3, hK3⟩ := h3 B hB
  obtain ⟨K4, hK4⟩ := h4 B hB
  refine ⟨max (max K1 K2) (max K3 K4), ?_⟩
  intro k hk a g M hgb hpg hprog
  have hk3 : 3 ≤ k := (le_max_left 3 _).trans hk
  have hkK : max (max K1 K2) (max K3 K4) ≤ k := (le_max_right 3 _).trans hk
  have hk1 : max 3 K1 ≤ k := max_le hk3 (le_trans (le_trans (le_max_left K1 K2) (le_max_left _ _)) hkK)
  have hk2 : max 3 K2 ≤ k := max_le hk3 (le_trans (le_trans (le_max_right K1 K2) (le_max_left _ _)) hkK)
  have hk3' : max 3 K3 ≤ k := max_le hk3 (le_trans (le_trans (le_max_left K3 K4) (le_max_right _ _)) hkK)
  have hk4 : max 3 K4 ≤ k := max_le hk3 (le_trans (le_trans (le_max_right K3 K4) (le_max_right _ _)) hkK)
  obtain ⟨t1, ht1⟩ := hK1 k hk1 a g hgb hpg hprog
  obtain ⟨t2, ht2⟩ := hK2 k hk2 a g hgb hpg hprog
  obtain ⟨t3, ht3⟩ := hK3 k hk3' a g hgb hpg hprog
  obtain ⟨t4, ht4⟩ := hK4 k hk4 a g hgb hpg hprog
  let t : ℕ := max (max (2 * B) k) (max (max t1 t2) (max t3 t4))
  have htBk : max (2 * B) k ≤ t := le_max_left _ _
  have ht_all : max (max t1 t2) (max t3 t4) ≤ t := le_max_right _ _
  have hS_lo := ht1 t (max_le htBk (le_trans (le_trans (le_max_left t1 t2) (le_max_left _ _)) ht_all))
  obtain ⟨hE0a_hi, hE2_hi⟩ :=
    ht2 t (max_le htBk (le_trans (le_trans (le_max_right t1 t2) (le_max_left _ _)) ht_all))
  obtain ⟨hE0b_hi, hE1_hi⟩ :=
    ht3 t (max_le htBk (le_trans (le_trans (le_max_left t3 t4) (le_max_right _ _)) ht_all))
  have hE3_hi :=
    ht4 t (max_le htBk (le_trans (le_trans (le_max_right t3 t4) (le_max_right _ _)) ht_all))
  let X : ℕ := t ^ (600 * k ^ 100)
  let L : ℝ := (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
  let S : Finset ℕ := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M] ∧
    ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p)
  let E0a : Finset ℕ := S.filter (fun n => ∃ i : Fin k, ∃ v : ℕ, ∃ u : Fin k → ℕ,
    v ∣ (n - i) / g i ∧ 1 ≤ v ∧ v < t ^ (297 * k ^ 100) ∧
    (∀ l, l ≠ i → u l ∣ (n - l) / g l ∧ 1 ≤ u l) ∧
    (∏ l ∈ univ.erase i, u l) < 2 * t ^ (297 * k ^ 100) ∧
    g i * v < B * (∏ l ∈ univ.erase i, u l) ∧
    (n - i) * (∏ l ∈ univ.erase i, u l) ≤ n * (g i * v))
  let E0b : Finset ℕ := S.filter (fun n => ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n - i) / g i) ∧
    n < B * (∏ i, u i) ∧ (∏ i, u i) ≤ n ∧
    (∀ i, u i ≤ t ^ (303 * k ^ 100)) ∧ (∃ i, t ^ (202 * k ^ 100) < u i))
  let E1 : Finset ℕ := S.filter (fun n => ∃ u : Fin k → ℕ, (∀ i : Fin k, u i ∣ (n - i) / g i) ∧
    n < B * (∏ i, u i) ∧ (∏ i, u i) ≤ n ∧ (∀ i, u i ≤ t ^ (202 * k ^ 100)) ∧
    (∃ i r s, u i = r * s ∧ t ^ 600 < r ∧ t ^ 600 < s))
  let E2 : Finset ℕ := S.filter (fun n => ∃ i j : Fin k, i ≠ j ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    t ^ (300 * k ^ 99) < q ∧ q < p ∧ p < t ^ (600 * k ^ 96) * q ∧ p ≤ t ^ (202 * k ^ 100) ∧
    p ∣ (n - i) / g i ∧ q ∣ (n - j) / g j)
  let E3 : Finset ℕ := S.filter (fun n => ∃ f q : Fin k → ℕ, (∀ i, f i * q i ∣ (n - i) / g i ∧
    f i * q i ≤ t ^ (202 * k ^ 100) ∧ f i ≤ (t ^ 600) ^ 3 ∧
    (q i = 1 ∨ (q i).Prime ∧ t ^ 600 < q i)) ∧
    n < B * (∏ i, f i * q i) ∧ (∏ i, f i * q i) ≤ n ∧
    ∃ i j : Fin k, i ≠ j ∧ (q i).Prime ∧ t ^ (300 * k ^ 99) < q j ∧
      t ^ (300 * k ^ 99 + 600 * k ^ 96) < q i ∧ q i ≤ t ^ (202 * k ^ 100) ∧
      t ^ (396 * k ^ 100) < ∏ l ∈ univ.erase i, (f l * q l) ∧
      ∀ l, l ≠ i → t ^ (600 * k ^ 96) * q l ≤ q i)
  have hS_lo' : L / 2 ≤ (S.card : ℝ) := hS_lo
  have hE0a_le : (E0a.card : ℝ) < L / 16 := hE0a_hi
  have hE0b_le : (E0b.card : ℝ) < L / 16 := hE0b_hi
  have hE1_le : (E1.card : ℝ) < L / 8 := hE1_hi
  have hE2_le : (E2.card : ℝ) < L / 8 := hE2_hi
  have hE3_le : (E3.card : ℝ) < L / 8 := hE3_hi
  let E : Fin 4 → Finset ℕ := fun j =>
    match j.val with
    | 0 => E0a ∪ E0b
    | 1 => E1
    | 2 => E2
    | _ => E3
  refine ⟨t, htBk, S, E, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact four_mul_union_lt_of_real_bounds hS_lo' hE0a_le hE0b_le
    · exact four_mul_lt_of_real_bound hS_lo' hE1_le
    · exact four_mul_lt_of_real_bound hS_lo' hE2_le
    · exact four_mul_lt_of_real_bound hS_lo' hE3_le
  · intro n hnS
    obtain ⟨hnI, hnM, _⟩ := Finset.mem_filter.mp hnS
    obtain ⟨hnX, hn2X⟩ := Finset.mem_Ioc.mp hnI
    have hkn : k < n := (k_lt_X hB hk3 htBk).trans hnX
    have hgdvd : ∀ i : Fin k, g i ∣ n - i := (hprog n hkn hnM).1
    refine ⟨hkn, by omega, hn2X, hnM, ?_⟩
    intro u hudvd hlo hhi
    refine ⟨?_, ?_, ?_⟩
    · intro hbigU
      by_cases hbig1 : ∃ i : Fin k, t ^ (303 * k ^ 100) < u i
      · obtain ⟨i, hi⟩ := hbig1
        obtain ⟨v, hvdvd, hv1, hvlt, hul, hPlt, hgv, hniP⟩ :=
          divisor_switch_large hB hk3 htBk hnX hn2X hgb hgdvd hudvd hlo hhi hi
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hnS, i, v, u, hvdvd, hv1, hvlt, hul, hPlt, hgv, hniP⟩)
      · push Not at hbig1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hnS, u, hudvd, hlo, hhi, hbig1, hbigU⟩)
    · intro hallU hsplit
      exact Finset.mem_filter.mpr ⟨hnS, u, hudvd, hlo, hhi, hallU, hsplit⟩
    · intro hallU f q hfq i j hij hWj hji hqiU _ _
      have ht_pos : 0 < t := by have := le_max_left (2 * B) k; omega
      have hW_ge1 : 1 ≤ t ^ (300 * k ^ 99) := Nat.one_le_pow _ _ ht_pos
      have hqj_prime : (q j).Prime := ((hfq j).2.2.resolve_left (by omega)).1
      have hqi_prime : (q i).Prime := ((hfq i).2.2.resolve_left (by omega)).1
      have hqi_dvd : q i ∣ (n - i) / g i :=
        (dvd_mul_left (q i) (f i)).trans ((hfq i).1 ▸ hudvd i)
      have hqj_dvd : q j ∣ (n - j) / g j :=
        (dvd_mul_left (q j) (f j)).trans ((hfq j).1 ▸ hudvd j)
      constructor
      · intro hnear
        exact Finset.mem_filter.mpr
          ⟨hnS, i, j, hij, q i, q j, hqi_prime, hqj_prime, hWj, hji, hnear, hqiU, hqi_dvd, hqj_dvd⟩
      · intro hfar
        have hprod_eq : (∏ l, u l) = ∏ l, f l * q l :=
          Finset.prod_congr rfl (fun l _ => (hfq l).1)
        obtain ⟨hqi_p, hVW, hDgt⟩ := separated_prime_bounds hB hk3 htBk hnX
          (fun l => (hfq l).2) (hprod_eq ▸ hlo) hij hWj hji hqiU hfar
        exact Finset.mem_filter.mpr
          ⟨hnS, f, q, fun l => ⟨(hfq l).1 ▸ hudvd l, (hfq l).1 ▸ hallU l, (hfq l).2.1, (hfq l).2.2⟩,
            hprod_eq ▸ hlo, hprod_eq ▸ hhi, i, j, hij, hqi_p, hWj, hVW, hqiU, hDgt, hfar⟩

end OMA.R_Erdos387_erdos_387_R1_H2_R2
