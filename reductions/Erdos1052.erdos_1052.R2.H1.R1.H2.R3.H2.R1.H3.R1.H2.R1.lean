import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-!
# Ascending Simple-Forest Termination, Telescoping Capacity, and Root Classification

In `Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H3.R1`, large simple `q`-donors (`p ∈ S` with
`q ∣ p + 1` and `q ^ q < p`) were classified according to their immediate Euler-product source.
Hypothesis `H2` isolated those donors whose immediate source is a larger simple prime `r ∈ S`
(`2 * p ≤ r + 1 ∧ p ∣ r + 1`).

Here we walk the unique-source relation all the way through the simple-prime forest `(S, src)`
and prove seven unconditional structural results before splitting by the terminal root:

1. **Simple-forest termination (`reaches_top_of_simple_parent`)**: Every `p ∈ S` with a simple
   parent reaches, in `1 ≤ k` steps (`k + 1 ≤ S.card`), a top-level simple prime `t ∈ S` having
   no simple parent (`¬ ∃ u ∈ S, t ∣ u + 1`) and satisfying `2 ^ k * (p - 1) ≤ t - 1` and
   `2 * q ^ q < t`.
2. **Non-simple root classification (`top_source_trichotomy`)**: Every top-level simple prime
   `t ∈ S` has a unique Euler-product source `z ∈ n.primeFactors` outside `S`, forcing either
   `z = 2`, `z ∈ R \ {q}`, or `z = q`, with `2 * t ∣ 1 + z ^ n.factorization z` whenever `z ≠ 2`.
3. **2-adic multiplicative order at exit primes (`two_adic_order_of_dvd_one_add_pow`)**: For any
   odd prime `t ∣ 1 + z ^ e` (`e ≠ 0`), `2 ^ (e.factorization 2 + 1) ∣ t - 1`; when `z = q` and
   `q ^ q < t`, `DonorSources.high_order` also gives `q < orderOf (q : ZMod t)`.
4. **Forest mass conservation (`simple_forest_telescoping`)**: For any subset `U ⊆ S` of
   top-level simple primes, partitioning the non-top descendants `W \ U` by their unique parent
   in `W` yields `2 * ∑_{y ∈ C(x)} (y - 1) ≤ x - 1` at every `x ∈ W`, which telescopes to
   `∑_{y ∈ W \ U} (y - 1) ≤ ∑_{t ∈ U} (t - 1)`.
5. **Decoupled root capacity bounds**: Combining `simple_forest_telescoping` with prime-product
   divisibility in `1 + z ^ n.factorization z` bounds the shifted donor sums on each branch by
   `2 ^ n.factorization 2` (`z = 2`), `∑_{z ∈ R \ {q}} z ^ n.factorization z` (`z ∈ R \ {q}`),
   and `(q ^ n.factorization q - 1) / 2` (`z = q`).
6. **Global 2-adic and `q`-adic valuation ceilings**: For `4 ≤ S.card` and `q ∈ R`, we prove
   `5 ≤ n.factorization 2`, `S.card ≤ n.factorization 2`, and
   `(S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q`.

Credit: @fullstackzach
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1

open Finset
open Classical
open scoped BigOperators

/-- Large simple `q`-donors whose ascending simple-source chain exits `S` at a top-level simple
prime `t` dividing the binary Fermat factor `1 + 2 ^ n.factorization 2`, equipped with
exponential chain growth, 2-adic multiplicative order at `t`, and the forest telescoping bound
`∑ p ∈ B, (p - 1) ≤ 2 ^ n.factorization 2`. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let B := (S.filter (fun p => q ∣ p + 1)).filter (fun p => q ^ q < p ∧
      ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        t ∣ 1 + 2 ^ n.factorization 2 ∧
        2 ^ ((n.factorization 2).factorization 2 + 1) ∣ t - 1 ∧
        2 * q ^ q < t ∧
        ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
          2 ^ k * (p - 1) ≤ t - 1 ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
    4 ≤ S.card → q ∈ R → 5 ≤ n.factorization 2 → S.card ≤ n.factorization 2 →
      B.card ≤ n.factorization q → (∑ p ∈ B, (p - 1)) ≤ 2 ^ n.factorization 2 →
      B.card ≤ K

/-- Large simple `q`-donors whose ascending simple-source chain exits `S` at a top-level simple
prime `t` dividing `1 + z ^ n.factorization z` for an external repeated odd prime `z ∈ R \ {q}`,
equipped with `2 * t ∣ 1 + z ^ n.factorization z`, 2-adic multiplicative order at `t`, and the
forest telescoping bound across `R.erase q`. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := (S.filter (fun p => q ∣ p + 1)).filter (fun p => q ^ q < p ∧
      ∃ z ∈ R, z ≠ q ∧ ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        2 * t ∣ 1 + z ^ n.factorization z ∧
        2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 ∧
        2 * q ^ q < t ∧
        ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
          2 ^ k * (p - 1) ≤ t - 1 ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
    4 ≤ S.card → q ∈ R → 5 ≤ n.factorization 2 → S.card ≤ n.factorization 2 →
      E.card ≤ n.factorization q →
      2 * (∑ p ∈ E, (p - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z →
      E.card ≤ K

/-- Large simple `q`-donors whose ascending simple-source chain exits `S` at a top-level simple
prime `t` dividing `1 + q ^ n.factorization q` (indirect reciprocal chains), equipped with
`q < orderOf (q : ZMod t)`, 2-adic multiplicative order at `t`, and the forest telescoping bound
`2 * (∑ p ∈ Q, (p - 1)) + 1 ≤ q ^ n.factorization q`. -/
def H3 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let Q := (S.filter (fun p => q ∣ p + 1)).filter (fun p => q ^ q < p ∧
      ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        2 * t ∣ 1 + q ^ n.factorization q ∧
        q < orderOf (q : ZMod t) ∧
        2 ^ ((n.factorization q).factorization 2 + 1) ∣ t - 1 ∧
        2 * q ^ q < t ∧
        ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
          2 ^ k * (p - 1) ≤ t - 1 ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
    4 ≤ S.card → q ∈ R → 5 ≤ n.factorization 2 → S.card ≤ n.factorization 2 →
      Q.card ≤ n.factorization q →
      2 * (∑ p ∈ Q, (p - 1)) + 1 ≤ q ^ n.factorization q →
      Q.card ≤ K

/-- Euler balance equation for unitary perfect numbers, imported from `R2`. -/
lemma unitary_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

/-- Every element of `S` is an odd prime at least `3` and at most `n`. -/
lemma mem_simple_props {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)) :
    p.Prime ∧ p ≠ 2 ∧ 3 ≤ p ∧ p ≤ n := by
  obtain ⟨hmem, hp2, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
  have h2 := hpp.two_le
  exact ⟨hpp, hp2, by omega, Nat.le_of_dvd hn hpd⟩

/-- A product of distinct primes each dividing `m` divides `m`. -/
lemma prod_primes_dvd {A : Finset ℕ} {m : ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ p ∣ m) : (∏ p ∈ A, p) ∣ m := by
  induction A using Finset.induction with
  | empty => simp
  | insert p A hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prop := hA p (Finset.mem_insert_self p A)
    have hrest : ∀ q ∈ A, q.Prime ∧ q ∣ m := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ A, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prop.1 (hrest q hq).1).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hp_prop.2 (ih hrest)

/-- If `2 ∣ m` and `A` consists of distinct odd primes dividing `m`, then `2 * ∏ p ∈ A, p ∣ m`. -/
lemma two_mul_prod_odd_primes_dvd {A : Finset ℕ} {m : ℕ}
    (h2 : 2 ∣ m) (hA : ∀ p ∈ A, p.Prime ∧ p ≠ 2 ∧ p ∣ m) :
    2 * (∏ p ∈ A, p) ∣ m := by
  have hprod : (∏ p ∈ A, p) ∣ m := prod_primes_dvd fun p hp => ⟨(hA p hp).1, (hA p hp).2.2⟩
  have hcop : Nat.Coprime 2 (∏ p ∈ A, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes Nat.prime_two (hA p hp).1).mpr (hA p hp).2.1.symm
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hprod

/-- Superadditivity of products over integers at least `3`: `(∑ x ∈ A, (x - 1)) + 1 ≤ ∏ x ∈ A, x`. -/
lemma sum_sub_one_add_one_le_prod {A : Finset ℕ} (hA : ∀ x ∈ A, 3 ≤ x) :
    (∑ x ∈ A, (x - 1)) + 1 ≤ ∏ x ∈ A, x := by
  induction A using Finset.induction with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha3 : 3 ≤ a := hA a (Finset.mem_insert_self a A)
    have hrest : ∀ x ∈ A, 3 ≤ x := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have hih := ih hrest
    have hPpos : 1 ≤ ∏ x ∈ A, x := Finset.one_le_prod fun x hx => by have := hrest x hx; omega
    have hmul : (a - 1) + (∏ x ∈ A, x) ≤ a * (∏ x ∈ A, x) := by
      have h1 : (a - 1) * 1 ≤ (a - 1) * (∏ x ∈ A, x) := Nat.mul_le_mul_left (a - 1) hPpos
      have h2 : (a - 1) * (∏ x ∈ A, x) + (∏ x ∈ A, x) = a * (∏ x ∈ A, x) := by
        calc
          (a - 1) * (∏ x ∈ A, x) + (∏ x ∈ A, x) = ((a - 1) + 1) * (∏ x ∈ A, x) := by ring
          _ = a * (∏ x ∈ A, x) := by rw [Nat.sub_add_cancel (by omega)]
      omega
    omega

/-- In `ZMod t` for an odd prime `t`, `-1 ≠ 1`. -/
lemma zmod_neg_one_ne_one {t : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) : (-1 : ZMod t) ≠ 1 := by
  intro heq
  have htwo : (2 : ZMod t) = 0 := by linear_combination -heq
  have hdvd : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast htwo)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have := ht.two_le
  omega

/-- General 2-adic multiplicative order theorem: if `t` is an odd prime dividing `1 + z ^ e`
with `e ≠ 0`, then `2 ^ (e.factorization 2 + 1) ∣ t - 1`. -/
theorem two_adic_order_of_dvd_one_add_pow {t z e : ℕ} (ht : t.Prime) (ht2 : t ≠ 2)
    (he : e ≠ 0) (hdvd : t ∣ 1 + z ^ e) :
    2 ^ (e.factorization 2 + 1) ∣ t - 1 := by
  let : Fact t.Prime := ⟨ht⟩
  obtain ⟨k, m, hm_odd, he_eq⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hk_eq : e.factorization 2 = k := by
    have hm_ndvd : ¬(2 ∣ m) := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact hm_odd
    rw [he_eq, Nat.factorization_mul (by positivity) hm_odd.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm_ndvd, add_zero]
  rw [hk_eq]
  let y : ZMod t := (z : ZMod t) ^ m
  have hcast : ((z ^ e + 1 : ℕ) : ZMod t) = 0 :=
    (ZMod.natCast_eq_zero_iff (z ^ e + 1) t).mpr (by simpa [Nat.add_comm] using hdvd)
  have hneg : y ^ (2 ^ k) = -1 := by
    push_cast at hcast
    have hy : y ^ (2 ^ k) = (z : ZMod t) ^ e := by
      dsimp [y]
      rw [← pow_mul, Nat.mul_comm m (2 ^ k), ← he_eq]
    rw [hy]
    linear_combination hcast
  have hy_nz : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow (by positivity)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  have htop : y ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    ring
  have hne1 : y ^ (2 ^ k) ≠ 1 := hneg.symm ▸ zmod_neg_one_ne_one ht ht2
  have hord : orderOf y = 2 ^ (k + 1) := orderOf_eq_prime_pow hne1 htop
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hy_nz

/-- Exponential growth along any simple chain: `2 ^ k * (f 0 - 1) ≤ f k - 1`. -/
lemma chain_pow_two_mul_le {k : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ i < k, 2 * f i ≤ f (i + 1) + 1) :
    2 ^ k * (f 0 - 1) ≤ f k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih : 2 ^ k * (f 0 - 1) ≤ f k - 1 :=
      ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hk : 2 * f k ≤ f (k + 1) + 1 := hstep k (Nat.lt_succ_self k)
    have hstep_sub : 2 * (f k - 1) ≤ f (k + 1) - 1 := by omega
    calc
      2 ^ (k + 1) * (f 0 - 1) = 2 * (2 ^ k * (f 0 - 1)) := by rw [pow_succ']; ring
      _ ≤ 2 * (f k - 1) := Nat.mul_le_mul_left 2 hih
      _ ≤ f (k + 1) - 1 := hstep_sub

/-- Any ascending chain inside `S` is strictly monotone on `0..k`, hence `k + 1 ≤ S.card`. -/
lemma chain_length_le_card {S : Finset ℕ} {k : ℕ} {f : ℕ → ℕ}
    (hS3 : ∀ x ∈ S, 3 ≤ x)
    (hmem : ∀ i ≤ k, f i ∈ S)
    (hstep : ∀ i < k, 2 * f i ≤ f (i + 1) + 1) :
    k + 1 ≤ S.card := by
  have hlt : ∀ i j, i < j → j ≤ k → f i < f j := by
    intro i j hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
      have hj3 : 3 ≤ f j := hS3 (f j) (hmem j (by omega))
      have hnext : 2 * f j ≤ f (j + 1) + 1 := hstep j (by omega)
      by_cases hij_eq : i = j
      · subst hij_eq; omega
      · have hprev := ih (by omega) (by omega)
        omega
  have hinj : Set.InjOn f (Finset.range (k + 1)) := by
    intro a ha b hb hab
    have ha_le : a ≤ k := by have := Finset.mem_range.mp ha; omega
    have hb_le : b ≤ k := by have := Finset.mem_range.mp hb; omega
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_lt (hlt a b h hb_le))
    · rfl
    · exact absurd hab.symm (ne_of_lt (hlt b a h ha_le))
  have hsub : (Finset.range (k + 1)).image f ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (by have := Finset.mem_range.mp hi; omega)
  calc
    k + 1 = (Finset.range (k + 1)).card := (Finset.card_range (k + 1)).symm
    _ = ((Finset.range (k + 1)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Walking `S` from any `p ∈ S` terminates at a top-level simple prime `t ∈ S` having no
parent in `S`. -/
lemma reaches_top_aux {n : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
    ∀ m p : ℕ, n - p ≤ m → p ∈ S →
      ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        ∃ (k : ℕ) (f : ℕ → ℕ), f 0 = p ∧ f k = t ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) := by
  intro S m
  induction m with
  | zero =>
    intro p hm hpS
    by_cases hex : ∃ u ∈ S, p ∣ u + 1
    · obtain ⟨u, huS, hpu⟩ := hex
      have hp_props := mem_simple_props hn hpS
      have hu_props := mem_simple_props hn huS
      have hedge : 2 * p ≤ u + 1 ∧ p ∣ u + 1 :=
        DonorSources.simple_edge huS hpS
          ⟨(Finset.mem_filter.mp huS).1, by
            rw [(Finset.mem_filter.mp huS).2.2, pow_one, Nat.add_comm]; exact hpu⟩
      omega
    · refine ⟨p, hpS, hex, 0, fun _ => p, rfl, rfl, ?_, ?_⟩
      · intro _ _; exact hpS
      · intro i hi; omega
  | succ m ih =>
    intro p hm hpS
    by_cases hex : ∃ u ∈ S, p ∣ u + 1
    · obtain ⟨r, hrS, hpr⟩ := hex
      have hp_props := mem_simple_props hn hpS
      have hr_props := mem_simple_props hn hrS
      have hedge : 2 * p ≤ r + 1 ∧ p ∣ r + 1 :=
        DonorSources.simple_edge hrS hpS
          ⟨(Finset.mem_filter.mp hrS).1, by
            rw [(Finset.mem_filter.mp hrS).2.2, pow_one, Nat.add_comm]; exact hpr⟩
      have hmr : n - r ≤ m := by omega
      obtain ⟨t, htS, htop, k', f', hf0, hfk, hfmem, hfstep⟩ := ih r hmr hrS
      refine ⟨t, htS, htop, k' + 1, fun i => if i = 0 then p else f' (i - 1),
        rfl, by dsimp only; rw [if_neg (Nat.succ_ne_zero k'), Nat.add_sub_cancel, hfk], ?_, ?_⟩
      · intro i hi
        by_cases hi0 : i = 0
        · simp [hi0, hpS]
        · simp only [hi0, ↓reduceIte]
          exact hfmem (i - 1) (by omega)
      · intro i hi
        by_cases hi0 : i = 0
        · simp [hi0, hf0, hedge.1, hedge.2]
        · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
          dsimp only
          rw [if_neg hi0, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
          have hstep' := hfstep (i - 1) (by omega)
          simpa only [Nat.sub_add_cancel hi_pos] using hstep'
    · refine ⟨p, hpS, hex, 0, fun _ => p, rfl, rfl, ?_, ?_⟩
      · intro _ _; exact hpS
      · intro i hi; omega

/-- Every `p ∈ S` with a simple parent (`∃ r ∈ S, 2 * p ≤ r + 1 ∧ p ∣ r + 1`) reaches a
top-level simple prime `t ∈ S` in `1 ≤ k` steps, with `k + 1 ≤ S.card` and
`2 ^ k * (p - 1) ≤ t - 1`. -/
theorem reaches_top_of_simple_parent {n p : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
    p ∈ S → (∃ r ∈ S, 2 * p ≤ r + 1 ∧ p ∣ r + 1) →
      ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
          2 ^ k * (p - 1) ≤ t - 1 ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) := by
  intro S hpS ⟨r, hrS, h2pr, hpr⟩
  obtain ⟨t, htS, htop, k, f, hf0, hfk, hfmem, hfstep⟩ :=
    reaches_top_aux hn (n - p) p le_rfl hpS
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    subst hk_zero
    have hpt : p = t := hf0.symm.trans hfk
    subst hpt
    exact htop ⟨r, hrS, hpr⟩
  have hpow : 2 ^ k * (p - 1) ≤ t - 1 := by
    have h := chain_pow_two_mul_le (fun i hi => (hfstep i hi).1)
    simpa [hf0, hfk] using h
  have hlen : k + 1 ≤ S.card :=
    chain_length_le_card (fun x hx => (mem_simple_props hn hx).2.2.1) hfmem
      (fun i hi => (hfstep i hi).1)
  exact ⟨t, htS, htop, k, f, hk1, hlen, hf0, hfk, hpow, hfmem, hfstep⟩

/-- Every top-level simple prime `t ∈ S` has a unique Euler-product source `z ∈ n.primeFactors`
outside `S`, so either `z = 2`, `z ∈ R \ {q}`, or `z = q`. -/
theorem top_source_trichotomy {n q t : ℕ}
    (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
    let R := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1)
    q ∈ R → t ∈ S → ¬(∃ u ∈ S, t ∣ u + 1) →
      (2 ∈ n.primeFactors ∧ t ∣ 1 + 2 ^ n.factorization 2) ∨
      (∃ z ∈ R, z ≠ q ∧ 2 * t ∣ 1 + z ^ n.factorization z) ∨
      (2 * t ∣ 1 + q ^ n.factorization q) := by
  intro S R hqR htS htop
  obtain ⟨z, ⟨hz_mem, htz⟩, _⟩ := DonorSources.unique_source htS E
  have hz_not_S : z ∉ S := by
    intro hzS
    have hz1 : n.factorization z = 1 := (Finset.mem_filter.mp hzS).2.2
    exact htop ⟨z, hzS, by simpa [hz1, Nat.add_comm] using htz⟩
  by_cases hz2 : z = 2
  · subst hz2
    exact Or.inl ⟨hz_mem, htz⟩
  · have hzR : z ∈ R := by
      refine Finset.mem_filter.mpr ⟨hz_mem, hz2, ?_⟩
      intro hz1
      exact hz_not_S (Finset.mem_filter.mpr ⟨hz_mem, hz2, hz1⟩)
    have hz_prime : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd (z ^ n.factorization z) := (hz_prime.odd_of_ne_two hz2).pow
    have h2_dvd : 2 ∣ 1 + z ^ n.factorization z := by
      obtain ⟨m, hm⟩ := hz_odd
      omega
    obtain ⟨htm, ht2, _⟩ := Finset.mem_filter.mp htS
    have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors htm
    have hcop : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht_prime).mpr ht2.symm
    have h2t : 2 * t ∣ 1 + z ^ n.factorization z := hcop.mul_dvd_of_dvd_of_dvd h2_dvd htz
    by_cases hzq : z = q
    · subst hzq
      exact Or.inr (Or.inr h2t)
    · exact Or.inr (Or.inl ⟨z, hzR, hzq, h2t⟩)

lemma twice_le_sub_one_of_bounds {s p x : ℕ}
    (h1 : s + 1 ≤ p) (h2 : 2 * p ≤ x + 1) : 2 * s ≤ x - 1 := by omega

lemma le_of_twice_le_of_add_eq {a b c : ℕ}
    (h1 : 2 * a ≤ c) (h2 : a + b = c) : a ≤ b := by omega

lemma le_of_chain_add_one {a w u p z : ℕ}
    (h1 : a ≤ w) (h2 : w ≤ u) (h3 : u + 1 ≤ p) (h4 : p ≤ 1 + z) : a ≤ z := by omega

lemma twice_le_of_add_one_le_of_twice_le {a p z : ℕ}
    (h1 : a + 1 ≤ p) (h2 : 2 * p ≤ 1 + z) : 2 * a ≤ z := by omega

lemma twice_le_of_chain {a w u z : ℕ}
    (h1 : a ≤ w) (h2 : w ≤ u) (h3 : 2 * u ≤ z) : 2 * a ≤ z := by omega

lemma twice_add_one_le_of_chain {a w u p z : ℕ}
    (h1 : a ≤ w) (h2 : w ≤ u) (h3 : u + 1 ≤ p) (h4 : 2 * p ≤ 1 + z) : 2 * a + 1 ≤ z := by omega

/-- Forest mass conservation (telescoping inequality): for any subset `U ⊆ S` of top-level simple
primes, let `W` be the set of all `p ∈ S` reaching `U` via a simple chain. Then
`∑ y ∈ W \ U, (y - 1) ≤ ∑ t ∈ U, (t - 1)`. -/
theorem simple_forest_telescoping {n : ℕ} (hn : 0 < n)
    (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
    ∀ U : Finset ℕ, U ⊆ S → (∀ t ∈ U, ¬(∃ u ∈ S, t ∣ u + 1)) →
      let W := S.filter (fun p => ∃ t ∈ U, ∃ (k : ℕ) (f : ℕ → ℕ),
        f 0 = p ∧ f k = t ∧ (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, f i ∣ f (i + 1) + 1))
      (∑ y ∈ W \ U, (y - 1)) ≤ ∑ t ∈ U, (t - 1) := by
  intro S U hUS hUtop W
  have hUW : U ⊆ W := by
    intro t htU
    refine Finset.mem_filter.mpr ⟨hUS htU, t, htU, 0, fun _ => t, rfl, rfl, ?_, ?_⟩
    · intro _ _; exact hUS htU
    · intro i hi; omega
  let C : ℕ → Finset ℕ := fun x => (W \ U).filter (fun y => y ∣ x + 1)
  have hdisj : (W : Set ℕ).PairwiseDisjoint C := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
    obtain ⟨hyW, hyx₁⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨_, hyx₂⟩ := Finset.mem_filter.mp hy₂
    have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyW).1).1
    have hx₁S : x₁ ∈ S := (Finset.mem_filter.mp hx₁).1
    have hx₂S : x₂ ∈ S := (Finset.mem_filter.mp hx₂).1
    obtain ⟨r, hr, huniq⟩ := DonorSources.unique_source hyS E
    have h₁ : x₁ = r := huniq x₁ ⟨(Finset.mem_filter.mp hx₁S).1,
      by simpa [(Finset.mem_filter.mp hx₁S).2.2, Nat.add_comm] using hyx₁⟩
    have h₂ : x₂ = r := huniq x₂ ⟨(Finset.mem_filter.mp hx₂S).1,
      by simpa [(Finset.mem_filter.mp hx₂S).2.2, Nat.add_comm] using hyx₂⟩
    exact h₁.trans h₂.symm
  have hbiUnion : W.biUnion C = W \ U := by
    ext y
    simp only [Finset.mem_biUnion, C, Finset.mem_filter]
    constructor
    · rintro ⟨x, _, hy, _⟩
      exact hy
    · intro hyWU
      obtain ⟨hyW, hyU⟩ := Finset.mem_sdiff.mp hyWU
      obtain ⟨hyS, t, htU, k, f, hf0, hfk, hfmem, hfstep⟩ := Finset.mem_filter.mp hyW
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_zero : k = 0 := by omega
        subst hk_zero
        exact hyU ((hf0.symm.trans hfk) ▸ htU)
      refine ⟨f 1, ?_, hyWU, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hfmem 1 hk_pos, t, htU, k - 1, fun i => f (i + 1),
          rfl, by dsimp only; rw [Nat.sub_add_cancel hk_pos, hfk], ?_, ?_⟩
        · intro i hi
          exact hfmem (i + 1) (by omega)
        · intro i hi
          exact hfstep (i + 1) (by omega)
      · simpa [hf0] using hfstep 0 hk_pos
  have hlocal : ∀ x ∈ W, 2 * (∑ y ∈ C x, (y - 1)) ≤ x - 1 := by
    intro x hxW
    have hxS : x ∈ S := (Finset.mem_filter.mp hxW).1
    obtain ⟨hxp, hx2, hx3, _⟩ := mem_simple_props hn hxS
    have hx_odd : Odd x := hxp.odd_of_ne_two hx2
    have h2_dvd : 2 ∣ x + 1 := by
      obtain ⟨m, hm⟩ := hx_odd
      omega
    have hC_props : ∀ y ∈ C x, y.Prime ∧ y ≠ 2 ∧ y ∣ x + 1 := by
      intro y hy
      obtain ⟨hyWU, hyx⟩ := Finset.mem_filter.mp hy
      have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyWU).1).1
      obtain ⟨hyp, hy2, _, _⟩ := mem_simple_props hn hyS
      exact ⟨hyp, hy2, hyx⟩
    have hC3 : ∀ y ∈ C x, 3 ≤ y := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1).1
      exact (mem_simple_props hn hyS).2.2.1
    have hdvd : 2 * (∏ y ∈ C x, y) ∣ x + 1 := two_mul_prod_odd_primes_dvd h2_dvd hC_props
    have hle_prod : 2 * (∏ y ∈ C x, y) ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hdvd
    have hsum_prod : (∑ y ∈ C x, (y - 1)) + 1 ≤ ∏ y ∈ C x, y := sum_sub_one_add_one_le_prod hC3
    exact twice_le_sub_one_of_bounds hsum_prod hle_prod
  have htwice : 2 * (∑ y ∈ W \ U, (y - 1)) ≤ ∑ x ∈ W, (x - 1) := by
    rw [← hbiUnion, Finset.sum_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_le_sum hlocal
  have hsplit : (∑ y ∈ W \ U, (y - 1)) + (∑ t ∈ U, (t - 1)) = ∑ x ∈ W, (x - 1) :=
    Finset.sum_sdiff hUW (f := fun x => x - 1)
  exact le_of_twice_le_of_add_eq htwice hsplit

/-- If `4 ≤ S.card` for a unitary perfect number `n`, then `5 ≤ n.factorization 2`. -/
theorem five_le_two_factorization {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    5 ≤ n.factorization 2 := by
  by_contra hlt5
  have ha : n.factorization 2 < 5 := by omega
  have hsmall := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn ha
  have hdvd180 : n ∣ 180 := by
    rcases hsmall with rfl | rfl | rfl <;> decide
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hsub : S ⊆ ({3, 5} : Finset ℕ) := by
    intro p hpS
    obtain ⟨hpm, hp2, _⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
    have hp180 : p ∣ 4 * (9 * 5) := hpn.trans hdvd180
    rcases hpp.dvd_mul.mp hp180 with hp4 | hp45
    · have hp2_dvd : p ∣ 2 := hpp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
      exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hp2_dvd) hp2
    · rcases hpp.dvd_mul.mp hp45 with hp9 | hp5
      · have hp3_dvd : p ∣ 3 := hpp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hp9)
        have hp3 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hp3_dvd
        simp [hp3]
      · have hp5_eq := (Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 5)).mp hp5
        simp [hp5_eq]
  have hcard : S.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
  have h42 : 4 ≤ 2 := hS4.trans hcard
  omega

/-- If `q ∈ R`, then `S.card ≤ n.factorization 2`. -/
theorem simple_card_le_two_factorization {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    q ∈ R → S.card ≤ n.factorization 2 := by
  intro S R hqR
  obtain ⟨hpos, hE⟩ := unitary_balance hn
  obtain ⟨hqm, hq2, hqe⟩ := Finset.mem_filter.mp hqR
  have hq_not_S : q ∉ S := fun h => hqe (Finset.mem_filter.mp h).2.2
  have hsub : insert q S ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hqm
    · exact (Finset.mem_filter.mp hxS).1
  have h2_each : ∀ x ∈ insert q S, 2 ∣ 1 + x ^ n.factorization x := by
    intro x hx
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hsub hx)
    have hx2 : x ≠ 2 := by
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hq2
      · exact (Finset.mem_filter.mp hxS).2.1
    have hx_odd : Odd (x ^ n.factorization x) := (hxp.odd_of_ne_two hx2).pow
    obtain ⟨m, hm⟩ := hx_odd
    omega
  have hdvd : 2 ^ (insert q S).card ∣ 2 * n := by
    rw [← hE, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h2_each).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2 * n ≠ 0)).mp hdvd
  rw [Finset.card_insert_of_notMem hq_not_S, Nat.factorization_mul (by decide) hpos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization_self] at hval
  omega

/-- Every subset of `S.filter (fun p => q ∣ p + 1)` has cardinality at most `n.factorization q`. -/
theorem donors_card_le_q_factorization {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    q ∈ R → (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q := by
  intro S R hqR
  have hdvd_gcd := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3.donor_power (q := q) hn hqR
  have hdvd_core : q ^ (S.filter (fun p => q ∣ p + 1)).card ∣
      ∏ p ∈ R, p ^ n.factorization p := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
  have hcore_n : (∏ p ∈ R, p ^ n.factorization p) ∣ n := by
    calc
      (∏ p ∈ R, p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset R n.primeFactors _ (Finset.filter_subset _ _)
      _ = n := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne'
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
  exact (hqp.pow_dvd_iff_le_factorization hn.2.ne').mp (hdvd_core.trans hcore_n)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 q
  obtain ⟨K₁, hK₁⟩ := h1 q
  obtain ⟨K₂, hK₂⟩ := h2 q
  obtain ⟨K₃, hK₃⟩ := h3 q
  refine ⟨K₁ + K₂ + K₃, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let D := S.filter (fun p => q ∣ p + 1)
  let L := D.filter (fun p => q ^ q < p ∧ (∃ r ∈ S, 2 * p ≤ r + 1 ∧ p ∣ r + 1))
  let B := D.filter (fun p => q ^ q < p ∧
    ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
      t ∣ 1 + 2 ^ n.factorization 2 ∧
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ t - 1 ∧
      2 * q ^ q < t ∧
      ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
        2 ^ k * (p - 1) ≤ t - 1 ∧
        (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
  let E := D.filter (fun p => q ^ q < p ∧
    ∃ z ∈ R, z ≠ q ∧ ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
      2 * t ∣ 1 + z ^ n.factorization z ∧
      2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 ∧
      2 * q ^ q < t ∧
      ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
        2 ^ k * (p - 1) ≤ t - 1 ∧
        (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
  let Q := D.filter (fun p => q ^ q < p ∧
    ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
      2 * t ∣ 1 + q ^ n.factorization q ∧
      q < orderOf (q : ZMod t) ∧
      2 ^ ((n.factorization q).factorization 2 + 1) ∣ t - 1 ∧
      2 * q ^ q < t ∧
      ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧
        2 ^ k * (p - 1) ≤ t - 1 ∧
        (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
  change 4 ≤ S.card → q ∈ R → L.card ≤ K₁ + K₂ + K₃
  intro hS4 hqR
  obtain ⟨hpos, hbal⟩ := unitary_balance hn
  have h5 : 5 ≤ n.factorization 2 := five_le_two_factorization hn hS4
  have hScard : S.card ≤ n.factorization 2 := simple_card_le_two_factorization hn hqR
  have hDcard : D.card ≤ n.factorization q := donors_card_le_q_factorization hn hqR
  have hBcard : B.card ≤ n.factorization q :=
    (Finset.card_le_card (Finset.filter_subset _ D)).trans hDcard
  have hEcard : E.card ≤ n.factorization q :=
    (Finset.card_le_card (Finset.filter_subset _ D)).trans hDcard
  have hQcard : Q.card ≤ n.factorization q :=
    (Finset.card_le_card (Finset.filter_subset _ D)).trans hDcard
  obtain ⟨hqm, hq2, _⟩ := Finset.mem_filter.mp hqR
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd (q ^ q) := (hqp.odd_of_ne_two hq2).pow
  -- 1. Decoupled forest telescoping bound for B (binary root z = 2)
  have hBsum : (∑ p ∈ B, (p - 1)) ≤ 2 ^ n.factorization 2 := by
    let U₂ := S.filter (fun t => ¬(∃ u ∈ S, t ∣ u + 1) ∧ t ∣ 1 + 2 ^ n.factorization 2)
    have hU₂S : U₂ ⊆ S := Finset.filter_subset _ S
    have hU₂top : ∀ t ∈ U₂, ¬(∃ u ∈ S, t ∣ u + 1) := fun t ht => (Finset.mem_filter.mp ht).2.1
    have htel := simple_forest_telescoping hpos hbal U₂ hU₂S hU₂top
    let W₂ := S.filter (fun p => ∃ t ∈ U₂, ∃ (k : ℕ) (f : ℕ → ℕ),
      f 0 = p ∧ f k = t ∧ (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, f i ∣ f (i + 1) + 1))
    have hBW : B ⊆ W₂ \ U₂ := by
      intro p hpB
      obtain ⟨hpD, _, t, htS, htop, ht2, _, _, k, f, hk1, _, hf0, hfk, _, hfmem, hfstep⟩ :=
        Finset.mem_filter.mp hpB
      have hpS : p ∈ S := (Finset.mem_filter.mp hpD).1
      have htU₂ : t ∈ U₂ := Finset.mem_filter.mpr ⟨htS, htop, ht2⟩
      have hpW₂ : p ∈ W₂ := Finset.mem_filter.mpr ⟨hpS, t, htU₂, k, f, hf0, hfk, hfmem,
        fun i hi => (hfstep i hi).2⟩
      have hp_not_U₂ : p ∉ U₂ := by
        intro hpU₂
        exact (Finset.mem_filter.mp hpU₂).2.1 ⟨f 1, hfmem 1 hk1, by simpa [hf0] using (hfstep 0 hk1).2⟩
      exact Finset.mem_sdiff.mpr ⟨hpW₂, hp_not_U₂⟩
    have hU₂_dvd : (∏ t ∈ U₂, t) ∣ 1 + 2 ^ n.factorization 2 :=
      prod_primes_dvd fun t ht =>
        ⟨(mem_simple_props hpos (hU₂S ht)).1, (Finset.mem_filter.mp ht).2.2⟩
    have hU₂_le : (∏ t ∈ U₂, t) ≤ 1 + 2 ^ n.factorization 2 :=
      Nat.le_of_dvd (by positivity) hU₂_dvd
    have hU₂_sum : (∑ t ∈ U₂, (t - 1)) + 1 ≤ ∏ t ∈ U₂, t :=
      sum_sub_one_add_one_le_prod fun t ht => (mem_simple_props hpos (hU₂S ht)).2.2.1
    have hsub_sum : (∑ p ∈ B, (p - 1)) ≤ ∑ y ∈ W₂ \ U₂, (y - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBW fun _ _ _ => Nat.zero_le _
    exact le_of_chain_add_one hsub_sum htel hU₂_sum hU₂_le
  -- 2. Decoupled forest telescoping bound for E (external repeated roots z ∈ R \ {q})
  have hEsum : 2 * (∑ p ∈ E, (p - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z := by
    let Uₑ := S.filter (fun t => ¬(∃ u ∈ S, t ∣ u + 1) ∧
      ∃ z ∈ R.erase q, 2 * t ∣ 1 + z ^ n.factorization z)
    have hUₑS : Uₑ ⊆ S := Finset.filter_subset _ S
    have hUₑtop : ∀ t ∈ Uₑ, ¬(∃ u ∈ S, t ∣ u + 1) := fun t ht => (Finset.mem_filter.mp ht).2.1
    have htel := simple_forest_telescoping hpos hbal Uₑ hUₑS hUₑtop
    let Wₑ := S.filter (fun p => ∃ t ∈ Uₑ, ∃ (k : ℕ) (f : ℕ → ℕ),
      f 0 = p ∧ f k = t ∧ (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, f i ∣ f (i + 1) + 1))
    have hEW : E ⊆ Wₑ \ Uₑ := by
      intro p hpE
      obtain ⟨hpD, _, z, hzR, hzq, t, htS, htop, htz, _, _, k, f, hk1, _, hf0, hfk, _, hfmem, hfstep⟩ :=
        Finset.mem_filter.mp hpE
      have hpS : p ∈ S := (Finset.mem_filter.mp hpD).1
      have htUₑ : t ∈ Uₑ := Finset.mem_filter.mpr ⟨htS, htop, z, Finset.mem_erase.mpr ⟨hzq, hzR⟩, htz⟩
      have hpWₑ : p ∈ Wₑ := Finset.mem_filter.mpr ⟨hpS, t, htUₑ, k, f, hf0, hfk, hfmem,
        fun i hi => (hfstep i hi).2⟩
      have hp_not_Uₑ : p ∉ Uₑ := by
        intro hpUₑ
        exact (Finset.mem_filter.mp hpUₑ).2.1 ⟨f 1, hfmem 1 hk1, by simpa [hf0] using (hfstep 0 hk1).2⟩
      exact Finset.mem_sdiff.mpr ⟨hpWₑ, hp_not_Uₑ⟩
    let Uz : ℕ → Finset ℕ := fun z => Uₑ.filter (fun t => 2 * t ∣ 1 + z ^ n.factorization z)
    have hUz_disj : (R.erase q : Set ℕ).PairwiseDisjoint Uz := by
      intro z₁ hz₁ z₂ hz₂ hne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ => hne ?_
      obtain ⟨htUₑ, htz₁⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨_, htz₂⟩ := Finset.mem_filter.mp ht₂
      have htS : t ∈ S := hUₑS htUₑ
      have hz₁m : z₁ ∈ n.primeFactors := (Finset.mem_filter.mp (Finset.mem_erase.mp hz₁).2).1
      have hz₂m : z₂ ∈ n.primeFactors := (Finset.mem_filter.mp (Finset.mem_erase.mp hz₂).2).1
      obtain ⟨r, _, huniq⟩ := DonorSources.unique_source htS hbal
      have h₁ : z₁ = r := huniq z₁ ⟨hz₁m, (dvd_mul_left t 2).trans htz₁⟩
      have h₂ : z₂ = r := huniq z₂ ⟨hz₂m, (dvd_mul_left t 2).trans htz₂⟩
      exact h₁.trans h₂.symm
    have hUₑ_eq : (R.erase q).biUnion Uz = Uₑ := by
      ext t
      simp only [Finset.mem_biUnion, Uz, Finset.mem_filter]
      constructor
      · rintro ⟨z, _, ht, _⟩
        exact ht
      · intro ht
        obtain ⟨_, _, z, hz, htz⟩ := Finset.mem_filter.mp ht
        exact ⟨z, hz, ht, htz⟩
    have hUz_bound : ∀ z ∈ R.erase q, 2 * (∑ t ∈ Uz z, (t - 1)) ≤ z ^ n.factorization z := by
      intro z hz
      have hzR : z ∈ R := (Finset.mem_erase.mp hz).2
      obtain ⟨hzm, hz2, _⟩ := Finset.mem_filter.mp hzR
      have hzp : z.Prime := Nat.prime_of_mem_primeFactors hzm
      have h2_dvd : 2 ∣ 1 + z ^ n.factorization z :=
        (odd_one.add_odd (hzp.odd_of_ne_two hz2).pow).two_dvd
      have hdvd : 2 * (∏ t ∈ Uz z, t) ∣ 1 + z ^ n.factorization z := by
        refine two_mul_prod_odd_primes_dvd h2_dvd fun t ht => ?_
        obtain ⟨htUₑ, htz⟩ := Finset.mem_filter.mp ht
        obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos (hUₑS htUₑ)
        exact ⟨htp, ht2, (dvd_mul_left t 2).trans htz⟩
      have hle_prod : 2 * (∏ t ∈ Uz z, t) ≤ 1 + z ^ n.factorization z :=
        Nat.le_of_dvd (by positivity) hdvd
      have hsum_prod : (∑ t ∈ Uz z, (t - 1)) + 1 ≤ ∏ t ∈ Uz z, t :=
        sum_sub_one_add_one_le_prod fun t ht =>
          (mem_simple_props hpos (hUₑS (Finset.mem_filter.mp ht).1)).2.2.1
      exact twice_le_of_add_one_le_of_twice_le hsum_prod hle_prod
    have hUₑ_sum : 2 * (∑ t ∈ Uₑ, (t - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z := by
      rw [← hUₑ_eq, Finset.sum_biUnion hUz_disj, Finset.mul_sum]
      exact Finset.sum_le_sum hUz_bound
    have hsub_sum : (∑ p ∈ E, (p - 1)) ≤ ∑ y ∈ Wₑ \ Uₑ, (y - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hEW fun _ _ _ => Nat.zero_le _
    exact twice_le_of_chain hsub_sum htel hUₑ_sum
  -- 3. Decoupled forest telescoping bound for Q (reciprocal root z = q)
  have hQsum : 2 * (∑ p ∈ Q, (p - 1)) + 1 ≤ q ^ n.factorization q := by
    let U_q := S.filter (fun t => ¬(∃ u ∈ S, t ∣ u + 1) ∧ 2 * t ∣ 1 + q ^ n.factorization q)
    have hUqS : U_q ⊆ S := Finset.filter_subset _ S
    have hUqtop : ∀ t ∈ U_q, ¬(∃ u ∈ S, t ∣ u + 1) := fun t ht => (Finset.mem_filter.mp ht).2.1
    have htel := simple_forest_telescoping hpos hbal U_q hUqS hUqtop
    let W_q := S.filter (fun p => ∃ t ∈ U_q, ∃ (k : ℕ) (f : ℕ → ℕ),
      f 0 = p ∧ f k = t ∧ (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, f i ∣ f (i + 1) + 1))
    have hQW : Q ⊆ W_q \ U_q := by
      intro p hpQ
      obtain ⟨hpD, _, t, htS, htop, htq, _, _, _, k, f, hk1, _, hf0, hfk, _, hfmem, hfstep⟩ :=
        Finset.mem_filter.mp hpQ
      have hpS : p ∈ S := (Finset.mem_filter.mp hpD).1
      have htUq : t ∈ U_q := Finset.mem_filter.mpr ⟨htS, htop, htq⟩
      have hpWq : p ∈ W_q := Finset.mem_filter.mpr ⟨hpS, t, htUq, k, f, hf0, hfk, hfmem,
        fun i hi => (hfstep i hi).2⟩
      have hp_not_Uq : p ∉ U_q := by
        intro hpUq
        exact (Finset.mem_filter.mp hpUq).2.1 ⟨f 1, hfmem 1 hk1, by simpa [hf0] using (hfstep 0 hk1).2⟩
      exact Finset.mem_sdiff.mpr ⟨hpWq, hp_not_Uq⟩
    have h2_dvd : 2 ∣ 1 + q ^ n.factorization q :=
      (odd_one.add_odd (hqp.odd_of_ne_two hq2).pow).two_dvd
    have hdvd : 2 * (∏ t ∈ U_q, t) ∣ 1 + q ^ n.factorization q := by
      refine two_mul_prod_odd_primes_dvd h2_dvd fun t ht => ?_
      obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos (hUqS ht)
      exact ⟨htp, ht2, (dvd_mul_left t 2).trans (Finset.mem_filter.mp ht).2.2⟩
    have hle_prod : 2 * (∏ t ∈ U_q, t) ≤ 1 + q ^ n.factorization q :=
      Nat.le_of_dvd (by positivity) hdvd
    have hsum_prod : (∑ t ∈ U_q, (t - 1)) + 1 ≤ ∏ t ∈ U_q, t :=
      sum_sub_one_add_one_le_prod fun t ht => (mem_simple_props hpos (hUqS ht)).2.2.1
    have hsub_sum : (∑ p ∈ Q, (p - 1)) ≤ ∑ y ∈ W_q \ U_q, (y - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQW fun _ _ _ => Nat.zero_le _
    exact twice_add_one_le_of_chain hsub_sum htel hsum_prod hle_prod
  -- 4. Every p ∈ L belongs to B ∪ E ∪ Q
  have hincl : L ⊆ (B ∪ E) ∪ Q := by
    intro p hpL
    obtain ⟨hpD, hlarge, hex_parent⟩ := Finset.mem_filter.mp hpL
    have hpS : p ∈ S := (Finset.mem_filter.mp hpD).1
    obtain ⟨hpp, hp2, _, _⟩ := mem_simple_props hpos hpS
    have hp_odd : Odd p := hpp.odd_of_ne_two hp2
    obtain ⟨t, htS, htop, k, f, hk1, hlen, hf0, hfk, hpow, hfmem, hfstep⟩ :=
      reaches_top_of_simple_parent hpos hpS hex_parent
    obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos htS
    have ht_large : 2 * q ^ q < t := by
      have h2le : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      have hmul : 2 * (p - 1) ≤ 2 ^ k * (p - 1) := by simpa using Nat.mul_le_mul_right (p - 1) h2le
      obtain ⟨a, ha⟩ := hq_odd
      obtain ⟨b, hb⟩ := hp_odd
      omega
    rcases top_source_trichotomy hbal hqR htS htop with ⟨_, ht2_dvd⟩ | ⟨z, hzR, hzq, htz⟩ | htq
    · have ha_ne : n.factorization 2 ≠ 0 := by omega
      have hord2 : 2 ^ ((n.factorization 2).factorization 2 + 1) ∣ t - 1 :=
        two_adic_order_of_dvd_one_add_pow htp ht2 ha_ne ht2_dvd
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
      exact Finset.mem_filter.mpr ⟨hpD, hlarge, t, htS, htop, ht2_dvd, hord2, ht_large,
        k, f, hk1, hlen, hf0, hfk, hpow, hfmem, hfstep⟩
    · obtain ⟨hzm, _, _⟩ := Finset.mem_filter.mp hzR
      have hz_ne : n.factorization z ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hzm)
      have hordz : 2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 :=
        two_adic_order_of_dvd_one_add_pow htp ht2 hz_ne ((dvd_mul_left t 2).trans htz)
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      exact Finset.mem_filter.mpr ⟨hpD, hlarge, z, hzR, hzq, t, htS, htop, htz, hordz, ht_large,
        k, f, hk1, hlen, hf0, hfk, hpow, hfmem, hfstep⟩
    · have hq_ne : n.factorization q ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hqm)
      have hordq : 2 ^ ((n.factorization q).factorization 2 + 1) ∣ t - 1 :=
        two_adic_order_of_dvd_one_add_pow htp ht2 hq_ne ((dvd_mul_left t 2).trans htq)
      have hq_le_qq : q ≤ q ^ q := by simpa using Nat.pow_le_pow_right hqp.pos hqp.one_lt.le
      have hqq_lt_t : q ^ q < t := by omega
      have hhigh : q < orderOf (q : ZMod t) :=
        DonorSources.high_order htp hqp hqq_lt_t (lt_of_le_of_lt hq_le_qq hqq_lt_t)
      refine Finset.mem_union.mpr (Or.inr ?_)
      exact Finset.mem_filter.mpr ⟨hpD, hlarge, t, htS, htop, htq, hhigh, hordq, ht_large,
        k, f, hk1, hlen, hf0, hfk, hpow, hfmem, hfstep⟩
  calc
    L.card ≤ ((B ∪ E) ∪ Q).card := Finset.card_le_card hincl
    _ ≤ (B ∪ E).card + Q.card := Finset.card_union_le _ _
    _ ≤ B.card + E.card + Q.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ K₁ + K₂ + K₃ := Nat.add_le_add
        (Nat.add_le_add (hK₁ n hn hS4 hqR h5 hScard hBcard hBsum)
          (hK₂ n hn hS4 hqR h5 hScard hEcard hEsum))
        (hK₃ n hn hS4 hqR h5 hScard hQcard hQsum)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1
