import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1

/-!
Extract the forced repeated prime `4365089 ∣ (65537 ^ 16 + 1) / 2 ∣ n` and sieve its exponent
`e' = n.factorization 4365089`:
- `4365089` is prime and divides `n`; if `e' = 1` then `17 ∣ 4365089 + 1 ∣ 2 * n`, contradicting
  the `q < 1899` whitelist, hence `4365089 ∈ S`, `Even e'`, and `3 ≤ S.card` (via `{z, 65537, 4365089} ⊆ S`),
  while `48 ≤ a`, `a % 32 = 16`, and `¬ 3 ∣ a` upgrade `48 ≤ a` to `80 ≤ a`.
- Sieving `4365089 ^ e' + 1 ∣ 2 * n` at `k = 8` (`97`), `k = 16` (`193`), `k = 32` (`769`), and
  `k = 128` (`257`) decomposes `e'` into `H1` (`e' % 4 = 2`, `(4365089 ^ 2 + 1) / 2 ∣ n`),
  `H2` (`e' % 8 = 4`, `(4365089 ^ 4 + 1) / 2 ∣ n`), `H3` (`e' % 128 = 64`), and `H4` (`256 ∣ e'`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H1.R1.H1.R1
-- Credit: @konradber11-png

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1 (component_dvd)

private lemma dvd_pow_add_one_of_zmod {p k q : ℕ} (h : (p : ZMod q) ^ k + 1 = 0) : q ∣ p ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private lemma odd_mult_dvd {p k e : ℕ} (he : e % (2 * k) = k) : p ^ k + 1 ∣ p ^ e + 1 := by
  have hdiv := Nat.div_add_mod e (2 * k)
  rw [he] at hdiv
  have hshape : k * (2 * (e / (2 * k)) + 1) = e := by
    calc
      _ = 2 * k * (e / (2 * k)) + k := by ring
      _ = e := hdiv
  have hodd : Odd (2 * (e / (2 * k)) + 1) := ⟨e / (2 * k), rfl⟩
  have hmul := Odd.nat_add_dvd_pow_add_pow (p ^ k) 1 hodd
  rwa [one_pow, ← pow_mul, hshape] at hmul

private lemma exclude_small_1899 {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n)
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hq : q.Prime) (hcop : Nat.Coprime q 2) (hsmall : q < 1899)
    (hother : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨
      q = 223 ∨ q = 991 ∨ q = 1783)) :
    ¬ q ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩
  have hcomp := component_dvd hmem h
  have hqn : q ∣ n := (Nat.Coprime.dvd_mul_left hcop).mp (hd.trans hcomp)
  exact hother (sm q hq hqn hsmall)

private lemma prime_4365089 : (4365089 : ℕ).Prime := by norm_num

private lemma prime_65537 : (65537 : ℕ).Prime := by norm_num

private lemma big_ne {x : ℕ} (hx : x < 140000) : (4365089 : ℕ) ≠ x := by omega

private lemma ge_eighty {a : ℕ} (h48 : 48 ≤ a) (hr : a % 32 = 16) (h3 : ¬ 3 ∣ a) : 80 ≤ a := by
  omega

private lemma strata {e : ℕ} (h2 : e % 2 = 0) (h8 : e % 16 ≠ 8) (h16 : e % 32 ≠ 16)
    (h32 : e % 64 ≠ 32) (h128 : e % 256 ≠ 128) :
    e % 4 = 2 ∨ e % 8 = 4 ∨ e % 128 = 64 ∨ 256 ∣ e := by
  omega

private lemma cert97 : (4365089 : ZMod 97) ^ 8 + 1 = 0 := by decide

private lemma cert193 : (4365089 : ZMod 193) ^ 16 + 1 = 0 := by decide

private lemma cert769 : (4365089 : ZMod 769) ^ 32 + 1 = 0 := by
  rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul]; decide

private lemma cert257 : (4365089 : ZMod 257) ^ 128 + 1 = 0 := by
  rw [show (128 : ℕ) = 16 * 8 by rfl, pow_mul]; decide

private lemma half_two : 2 * ((4365089 ^ 2 + 1) / 2) = 4365089 ^ 2 + 1 := by decide +kernel

private lemma half_four : 2 * ((4365089 ^ 4 + 1) / 2) = 4365089 ^ 4 + 1 := by decide +kernel

private lemma forced_4365089_in_S {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hdiv16 : (65537 ^ 16 + 1) / 2 ∣ n) :
    4365089 ∈ S ∧ 4365089 ∣ n := by
  have hp : (4365089 : ℕ).Prime := prime_4365089
  have hseed2 : 4365089 ∣ 65537 ^ 16 + 1 := dvd_pow_add_one_of_zmod (by decide)
  have h2eq : 2 * ((65537 ^ 16 + 1) / 2) = 65537 ^ 16 + 1 := by decide +kernel
  have hseed : 4365089 ∣ (65537 ^ 16 + 1) / 2 :=
    (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 4365089 2)).mp (h2eq ▸ hseed2)
  have hpn : 4365089 ∣ n := hseed.trans hdiv16
  refine ⟨(hS 4365089).mpr ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr ?_⟩, hpn⟩
  by_contra hlow
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
  have h1 : n.factorization 4365089 = 1 := by omega
  have hexcl := exclude_small_1899 h hp hpn sm
    (q := 17) (by norm_num) (by decide) (by decide) (by decide)
  rw [h1, pow_one] at hexcl
  exact hexcl (by decide)

def H1 : Prop :=
  ∀ z : Fin 140000, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      ∏ p ∈ N, (((p : ℚ) + 1) / (p - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2 ^ a + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ a →
    2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    3 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n → ¬43 ∣ a →
    (8191 ∣ n ∧ ¬8191 ^ 2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7) →
    (z : ℕ) ∈ S → (z : ℕ) ≠ 65537 → (∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p) →
    ¬3 ∣ a → ¬7 ∣ a → n.factorization 65537 % 32 = 16 → (65537 ^ 16 + 1) / 2 ∣ n →
    4365089 ∈ S → n.factorization 4365089 % 4 = 2 → (4365089 ^ 2 + 1) / 2 ∣ n → a ≤ A

def H2 : Prop :=
  ∀ z : Fin 140000, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      ∏ p ∈ N, (((p : ℚ) + 1) / (p - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2 ^ a + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ a →
    2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    3 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n → ¬43 ∣ a →
    (8191 ∣ n ∧ ¬8191 ^ 2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7) →
    (z : ℕ) ∈ S → (z : ℕ) ≠ 65537 → (∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p) →
    ¬3 ∣ a → ¬7 ∣ a → n.factorization 65537 % 32 = 16 → (65537 ^ 16 + 1) / 2 ∣ n →
    4365089 ∈ S → n.factorization 4365089 % 8 = 4 → (4365089 ^ 4 + 1) / 2 ∣ n → a ≤ A

def H3 : Prop :=
  ∀ z : Fin 140000, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      ∏ p ∈ N, (((p : ℚ) + 1) / (p - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2 ^ a + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ a →
    2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    3 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n → ¬43 ∣ a →
    (8191 ∣ n ∧ ¬8191 ^ 2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7) →
    (z : ℕ) ∈ S → (z : ℕ) ≠ 65537 → (∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p) →
    ¬3 ∣ a → ¬7 ∣ a → n.factorization 65537 % 32 = 16 → (65537 ^ 16 + 1) / 2 ∣ n →
    4365089 ∈ S → n.factorization 4365089 % 128 = 64 → a ≤ A

def H4 : Prop :=
  ∀ z : Fin 140000, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      ∏ p ∈ N, (((p : ℚ) + 1) / (p - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2 ^ a + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ a →
    2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    3 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n → ¬43 ∣ a →
    (8191 ∣ n ∧ ¬8191 ^ 2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7) →
    (z : ℕ) ∈ S → (z : ℕ) ≠ 65537 → (∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p) →
    ¬3 ∣ a → ¬7 ∣ a → n.factorization 65537 % 32 = 16 → (65537 ^ 16 + 1) / 2 ∣ n →
    4365089 ∈ S → 256 ∣ n.factorization 4365089 → a ≤ A

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1.H1 := by
  intro h1 h2 h3 h4 z
  obtain ⟨A₁, hA₁⟩ := h1 z
  obtain ⟨A₂, hA₂⟩ := h2 z
  obtain ⟨A₃, hA₃⟩ := h3 z
  obtain ⟨A₄, hA₄⟩ := h4 z
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n a h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha thick
    k2 res hF no43 _pair m8191 k10 k7 hz ne least no3 no7 low hdiv16
  obtain ⟨h43S, h43n⟩ := forced_4365089_in_S h hS sm hdiv16
  have hp43 : (4365089 : ℕ).Prime := prime_4365089
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨prime_65537, by decide, hF⟩
  have hsub3 : ({4365089, 65537, (z : ℕ)} : Finset ℕ) ⊆ S :=
    insert_subset h43S (insert_subset h65S (singleton_subset_iff.mpr hz))
  have h43not : (4365089 : ℕ) ∉ ({65537, (z : ℕ)} : Finset ℕ) := by
    rw [mem_insert, mem_singleton, not_or]
    exact ⟨by decide, big_ne z.isLt⟩
  have h65not : (65537 : ℕ) ∉ ({(z : ℕ)} : Finset ℕ) := by
    simp only [mem_singleton]
    exact ne.symm
  have hcard3_eq : ({4365089, 65537, (z : ℕ)} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem h43not, card_insert_of_notMem h65not, card_singleton]
  have hk3 : 3 ≤ S.card := hcard3_eq ▸ card_le_card hsub3
  have ha80 : 80 ≤ a := ge_eighty ha res no3
  have hS_adm : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p :=
    fun p hp => ⟨((hS p).mp hp).1, adm p hp⟩
  have heven : Even (n.factorization 4365089) :=
    (univCond S (fun _ hp => hp) hS_adm prod).2 4365089 h43S (by decide)
  have he_pos : 1 ≤ n.factorization 4365089 :=
    hp43.factorization_pos_of_dvd h.2.ne' h43n
  have hmem43 : 4365089 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp43, h43n, h.2.ne'⟩
  have hcomp43 := component_dvd hmem43 h
  let e := n.factorization 4365089
  have no_res (k q : ℕ) (hq : q.Prime) (hcop : Nat.Coprime q 2) (hsmall : q < 1899)
      (hout : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨
        q = 223 ∨ q = 991 ∨ q = 1783))
      (hcert : (4365089 : ZMod q) ^ k + 1 = 0) : e % (2 * k) ≠ k := by
    intro hmod
    exact exclude_small_1899 h hp43 h43n sm hq hcop hsmall hout
      ((dvd_pow_add_one_of_zmod hcert).trans (odd_mult_dvd hmod))
  have hb8 : e % 16 ≠ 8 :=
    no_res 8 97 (by norm_num) (by decide) (by decide) (by decide) cert97
  have hb16 : e % 32 ≠ 16 :=
    no_res 16 193 (by norm_num) (by decide) (by decide) (by decide) cert193
  have hb32 : e % 64 ≠ 32 :=
    no_res 32 769 (by norm_num) (by decide) (by decide) (by decide) cert769
  have hb128 : e % 256 ≠ 128 :=
    no_res 128 257 (by norm_num) (by decide) (by decide) (by decide) cert257
  have he_even_mod : e % 2 = 0 := Nat.even_iff.mp heven
  have hstrata : e % 4 = 2 ∨ e % 8 = 4 ∨ e % 128 = 64 ∨ 256 ∣ e :=
    strata he_even_mod hb8 hb16 hb32 hb128
  rcases hstrata with hmod2 | hmod4 | hmod64 | hdiv256
  · have hblk : 4365089 ^ 2 + 1 ∣ 2 * n := (odd_mult_dvd (p := 4365089) (k := 2) (e := n.factorization 4365089)
      (show n.factorization 4365089 % (2 * 2) = 2 from hmod2)).trans hcomp43
    have hhalf : (4365089 ^ 2 + 1) / 2 ∣ n := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      exact half_two ▸ hblk
    exact (hA₁ n h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha80 thick
      hk3 res hF no43 m8191 k10 k7 hz ne least no3 no7 low hdiv16 h43S hmod2 hhalf).trans
      (le_max_left _ _)
  · have hblk : 4365089 ^ 4 + 1 ∣ 2 * n := (odd_mult_dvd (p := 4365089) (k := 4) (e := n.factorization 4365089)
      (show n.factorization 4365089 % (2 * 4) = 4 from hmod4)).trans hcomp43
    have hhalf : (4365089 ^ 4 + 1) / 2 ∣ n := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      exact half_four ▸ hblk
    exact (hA₂ n h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha80 thick
      hk3 res hF no43 m8191 k10 k7 hz ne least no3 no7 low hdiv16 h43S hmod4 hhalf).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hA₃ n h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha80 thick
      hk3 res hF no43 m8191 k10 k7 hz ne least no3 no7 low hdiv16 h43S hmod64).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hA₄ n h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha80 thick
      hk3 res hF no43 m8191 k10 k7 hz ne least no3 no7 low hdiv16 h43S hdiv256).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R1
