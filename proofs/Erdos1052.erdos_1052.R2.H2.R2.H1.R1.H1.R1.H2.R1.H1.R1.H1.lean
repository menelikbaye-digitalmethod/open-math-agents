import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Bounding Distinct Odd Prime Factors of the Binary Exponent via Pairwise Coprime Fermat Cofactors

For `s = padicValNat 2 a ≥ 3` (`d = 2^s ≥ 8`) and `t = a.divMaxPow 2`, each odd prime factor
`q ∈ Q = t.primeFactors` yields an integer cofactor `Φ_q = (2^(d*q) + 1) / (2^d + 1)` dividing
`(2^a + 1) / (2^d + 1)`. Using multiplicative orders modulo prime divisors together with the
2-term `p`-adic lifting lemma `padicValNat.pow_add_pow`, the cofactors `Φ_q` (`q ∈ Q`) are
pairwise coprime, so their product divides `2^a + 1`.

Iteratively partitioning the unitary balance across `q ∈ Q` via `split_two_sources` allocates a
separate factor `C_q` of `2 * b = 2^(a+1) * c` to each `q ∈ Q`. If `ordCompl[2] C_q = 1`, the
strict gain cap `< 2` forces a pure dyadic neutral extension from base `2^s` to `2^s * q`
(`3 * 2^s ≤ 2^s * q`), which by Graham's successor-forest leaf-loss estimate forces both
`2^s + 1` and `2^(2^s + 2) - 3` to be prime, contradicting a modulo 15/11 obstruction for all
`2^s ≥ 8`. Hence every `q ∈ Q` consumes at least one odd prime factor (with multiplicity) of `c`,
giving `Q.card ≤ ∑ p ∈ c.primeFactors, c.factorization p` and proving `H1` with `E = Q`.

Credit: @ChristFollower873461. Adapts the successor-forest leaf-loss, source-splitting, and
binary-base modulo-15 exclusion machinery from merged proof
`Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R4.H1` (Rob Van, drdedge, itsrainingmani).
-/

namespace Erdos1052.R2H2PrimeQuotients

open Finset
open scoped Classical BigOperators

private theorem leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i + 1 → r ∣ j + 1 → i = j)
    (grow : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → 2 * r ≤ i + 1) :
    ∏ r ∈ T, (((r : ℚ) + 1) / r) ≤ ∏ r ∈ E, (((r : ℚ) + 1) / (r - 1)) := by
  classical
  let I := T \ E
  let u (r : ℕ) : ℚ := (r + 1) / r
  let v (r : ℕ) : ℚ := (r + 1) / (r - 1)
  let w (r : ℕ) : ℚ := r / (r - 1)
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    exact uniq _ (hf i hi).1 _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
      (hf i hi).2 (he ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact (hf i hi).1
  have pos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have wone {r : ℕ} (hr : r ∈ T) : 1 ≤ w r := by
    have h := pos hr
    exact (le_div_iff₀ (by linarith : 0 < (r : ℚ) - 1)).mpr (by linarith)
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) := by
    have h1 := pos (hf i hi).1
    have h2 := pos (mem_sdiff.mp hi).1
    have h3 : 2 * (f i : ℚ) ≤ (i : ℚ) + 1 := by
      exact_mod_cast grow _ (hf i hi).1 _ (mem_sdiff.mp hi).1 (hf i hi).2
    apply (div_le_div_iff₀ (by linarith : 0 < (i : ℚ) - 1)
      (by linarith : 0 < (f i : ℚ) - 1)).mpr
    nlinarith
  have paid : ∏ i ∈ I, v i ≤ ∏ r ∈ T, w r := calc
    _ ≤ ∏ i ∈ I, w (f i) := Finset.prod_le_prod (fun i hi => by
      have h := pos (mem_sdiff.mp hi).1; dsimp [v]; positivity) bound
    _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le inc
      (fun r hr => (wone (inc hr)).trans' zero_le_one) (fun r hr _ => wone hr)
  have eq : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have h := pos hr
    dsimp [u, v, w]
    field_simp
  have hu : 0 ≤ ∏ r ∈ T, u r := by
    apply Finset.prod_nonneg; intro r _; dsimp [u]; positivity
  have total := mul_le_mul_of_nonneg_right paid hu
  rw [eq] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r := Finset.prod_sdiff sub
  rw [← split] at total
  have vi : 0 < ∏ r ∈ I, v r := by
    apply Finset.prod_pos
    intro r hr
    have h := pos (mem_sdiff.mp hr).1
    dsimp [v]; positivity
  exact le_of_mul_le_mul_left total vi

private theorem retention_loss (T : Finset ℕ) (f : ℕ → ℚ)
    (nonneg : ∀ r ∈ T, 0 ≤ f r) (atMostOne : ∀ r ∈ T, f r ≤ 1) :
    1 - ∏ r ∈ T, f r ≤ ∑ r ∈ T, (1 - f r) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have hmem (r : ℕ) (hr : r ∈ T) : r ∈ insert x T := Finset.mem_insert_of_mem hr
    have old := ih (fun r hr => nonneg r (hmem r hr)) (fun r hr => atMostOne r (hmem r hr))
    have hprod : ∏ r ∈ T, f r ≤ 1 :=
      Finset.prod_le_one (fun r hr => nonneg r (hmem r hr)) (fun r hr => atMostOne r (hmem r hr))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hxle := atMostOne x (Finset.mem_insert_self x T)
    nlinarith only [old, mul_nonneg (sub_nonneg.mpr hxle) (sub_nonneg.mpr hprod)]

private theorem leaf_loss (T E : Finset ℕ) (sub : E ⊆ T)
    (oddPrime : ∀ r ∈ T, r.Prime ∧ r ≠ 2)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i + 1 → r ∣ j + 1 → i = j) :
    1 - ∏ r ∈ T, ((r : ℚ) / (r + 1)) ≤ ∑ r ∈ E, (2 / ((r : ℚ) + 1)) := by
  classical
  have large (r : ℕ) (hr : r ∈ T) : 1 < r := (oddPrime r hr).1.one_lt
  have grow (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T) (dv : r ∣ i + 1) : 2 * r ≤ i + 1 := by
    obtain ⟨t, ht⟩ := dv
    have ro := (oddPrime r hr).1.odd_of_ne_two (oddPrime r hr).2
    have io := (oddPrime i hi).1.odd_of_ne_two (oddPrime i hi).2
    have two : 2 ≤ t := by
      by_contra! small
      obtain ⟨a, ha⟩ := ro
      obtain ⟨b, hb⟩ := io
      rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst t <;> simp at ht
      omega
    simpa [ht, Nat.mul_comm] using Nat.mul_le_mul_right r two
  have charge := leaf_product T E sub large child uniq grow
  have positive (r : ℕ) (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have prodpos : 0 < ∏ r ∈ T, (((r : ℚ) + 1) / r) := by
    apply Finset.prod_pos
    intro r hr
    have := positive r hr
    positivity
  have inv := one_div_le_one_div_of_le prodpos charge
  simp only [one_div, ← Finset.prod_inv_distrib, inv_div] at inv
  have leaf (r : ℕ) (hr : r ∈ E) : 0 ≤ ((r : ℚ) - 1) / (r + 1) := by
    have h := positive r (sub hr)
    positivity
  have leafle (r : ℕ) (_ : r ∈ E) : ((r : ℚ) - 1) / (r + 1) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℚ) < r + 1)).mpr
    linarith
  have losses := retention_loss E (fun r => ((r : ℚ) - 1) / (r + 1)) leaf leafle
  refine (sub_le_sub_left inv 1).trans (losses.trans ?_)
  exact le_of_eq (Finset.sum_congr rfl fun r _ => by field_simp; ring)

private theorem mersenne_leaf_loss (T : Finset ℕ)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1 + p = 2 ^ k) ∨ (∃ q ∈ T, q ∣ 1 + p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1 + p → q ∣ 1 + r → p = r) :
    1 - ∏ p ∈ T, ((p : ℚ) / (p + 1)) ≤
      ∑ p ∈ T.filter (fun q => ∃ k : ℕ, 1 + q = 2 ^ k), (2 / ((p : ℚ) + 1)) := by
  classical
  apply leaf_loss T _ (Finset.filter_subset _ _) oddPrime
  · intro p hp
    obtain ⟨hpT, hpN⟩ := Finset.mem_sdiff.mp hp
    simpa only [Nat.add_comm 1] using
      (closed p hpT).resolve_left (fun h => hpN (Finset.mem_filter.mpr ⟨hpT, h⟩))
  · simpa only [Nat.add_comm 1] using uniqueParent

private theorem odd_geometric_tail (K : Finset ℕ) (b : ℕ)
    (large : ∀ k ∈ K, b ≤ k) (odd : ∀ k ∈ K, Odd k) :
    (∑ k ∈ K, (1 / 2 : ℚ) ^ k) ≤ (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ b := by
  induction K using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert k K lower ih =>
    have hk : k ∈ insert k K := Finset.mem_insert_self k K
    have inc (r : ℕ) (hr : r ∈ K) : r ∈ insert k K := Finset.mem_insert_of_mem hr
    have step (r : ℕ) (hr : r ∈ K) : k + 2 ≤ r := by
      obtain ⟨i, hi⟩ := odd k hk
      obtain ⟨j, hj⟩ := odd r (inc r hr)
      have := lower r hr
      omega
    have next := ih (k + 2) step (fun r hr => odd r (inc r hr))
    have nmem : k ∉ K := fun h => (Nat.lt_irrefl k) (lower k h)
    rw [Finset.sum_insert nmem]
    rw [pow_add] at next
    have lepow := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℚ) ≤ 1) (large k hk)
    linarith

private theorem missing_first_leaf_charge (T : Finset ℕ) {d : ℕ}
    (_ : 2 ≤ d) (hT : ∀ p ∈ T, p.Prime) (large : ∀ p ∈ T, 2 ^ d < p)
    (missing : 2 ^ (d + 1) - 1 ∉ T) :
    (∑ p ∈ T.filter (fun q => ∃ k : ℕ, 1 + q = 2 ^ k), (2 / ((p : ℚ) + 1))) ≤
      (2 / 3 : ℚ) * (1 / 2 : ℚ) ^ d := by
  classical
  let L := T.filter (fun q => ∃ k : ℕ, 1 + q = 2 ^ k)
  let j (p : ℕ) := (1 + p).factorization 2
  have shape (p : ℕ) (hp : p ∈ L) : 1 + p = 2 ^ (j p) := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    have hj : j p = k := by
      dsimp only [j]
      rw [hk]
      exact Nat.factorization_pow_self Nat.prime_two
    rwa [hj]
  have indexes (p : ℕ) (hp : p ∈ L) : d + 2 ≤ j p ∧ Odd (j p) := by
    have hpT := (Finset.mem_filter.mp hp).1
    have big := large p hpT
    have pow_gt : 2 ^ d < (2 : ℕ) ^ (j p) := by rw [← shape p hp]; omega
    have j_gt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp pow_gt
    have jb : j p ≠ d + 1 := by
      intro e
      have val := shape p hp
      rw [e] at val
      exact missing (show 2 ^ (d + 1) - 1 ∈ T from (by simpa [show 2 ^ (d + 1) - 1 = p by omega] using hpT))
    have mers : mersenne (j p) = p := by
      dsimp only [mersenne]
      have := shape p hp
      omega
    have prime := Nat.Prime.of_mersenne (mers ▸ hT p hpT)
    exact ⟨by omega, prime.odd_of_ne_two (by omega)⟩
  have inj : Set.InjOn j L := by
    intro u hu v hv same
    have eq : 1 + u = 1 + v := (shape u hu).trans ((congrArg ((2 : ℕ) ^ ·) same).trans (shape v hv).symm)
    omega
  have all (k : ℕ) (hk : k ∈ L.image j) : d + 2 ≤ k ∧ Odd k := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact indexes p hp
  have tail := odd_geometric_tail (L.image j) (d + 2) (fun k hk => (all k hk).1) (fun k hk => (all k hk).2)
  rw [Finset.sum_image inj] at tail
  have total : (∑ p ∈ L, 2 / ((p : ℚ) + 1)) = 2 * (∑ p ∈ L, (1 / 2 : ℚ) ^ (j p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have cast : 1 + (p : ℚ) = 2 ^ (j p) := by exact_mod_cast shape p hp
    rw [add_comm (p : ℚ) 1, cast, div_pow, one_pow]
    ring
  change (∑ p ∈ L, _) ≤ _
  rw [total]
  rw [pow_add] at tail
  linarith

private theorem extension_gap {d a : ℕ} (hd : 2 ≤ d) (ha : 3 * d ≤ a) :
    (2 / 3 : ℚ) * (1 / 2 : ℚ) ^ d < 1 - ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a) := by
  let y := (1 / 2 : ℚ) ^ d
  let z := (1 / 2 : ℚ) ^ a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1 / 4 := by
    calc y ≤ (1 / 2 : ℚ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1 / 4 := by norm_num
  have cube : z ≤ y ^ 3 := by
    dsimp only [z, y]
    rw [← pow_mul, Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have ratio : ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a) = (1 + z) / (1 + y) := by
    dsimp only [z, y]
    simp only [div_pow, one_pow]
    field_simp
  rw [ratio]
  change 2 / 3 * y < 1 - (1 + z) / (1 + y)
  have base : (1 + z) / (1 + y) ≤ 1 - y + y ^ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 + y)).mpr
    nlinarith only [cube]
  nlinarith only [base, yi, mul_nonneg yi.le (sub_nonneg.mpr ye)]

private theorem forced_mersenne_in_extension {d a : ℕ} (T : Finset ℕ)
    (hd : 2 ≤ d) (ha : 3 * d ≤ a) (large : ∀ p ∈ T, 2 ^ d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1 + p = 2 ^ k) ∨ (∃ q ∈ T, q ∣ 1 + p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1 + p → q ∣ 1 + r → p = r)
    (ratio : (∏ p ∈ T, (p : ℚ) / (p + 1)) = ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a)) :
    2 ^ (d + 1) - 1 ∈ T := by
  classical
  by_contra missing
  have tree := mersenne_leaf_loss T oddPrime closed uniqueParent
  have charge := missing_first_leaf_charge T hd (fun p hp => (oddPrime p hp).1) large missing
  rw [ratio] at tree
  exact (not_lt_of_ge (tree.trans charge)) (extension_gap hd ha)

private theorem prune_one_terminal (T : Finset ℕ) {m B : ℕ} (hm : m ∈ T) (hB : 0 < B)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1 + p = 2 ^ k) ∨ (∃ q ∈ T, q ∣ 1 + p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1 + p → q ∣ 1 + r → p = r)
    (largeParent : ∀ p ∈ T, m ∣ 1 + p → B * m ≤ 1 + p) :
    1 - ∏ p ∈ T, ((p : ℚ) / (p + 1)) ≤
      (1 + 2 / (B : ℚ)) / (m + 1) + ∑ p ∈ (T.erase m).filter (fun q => ∃ k : ℕ, 1 + q = 2 ^ k),
        (2 / ((p : ℚ) + 1)) := by
  classical
  let R := T.erase m
  let L := R.filter (fun q => ∃ k : ℕ, 1 + q = 2 ^ k)
  let W := R.filter (fun p => m ∣ 1 + p)
  let w (p : ℕ) : ℚ := 2 / ((p : ℚ) + 1)
  let v (p : ℕ) : ℚ := p / ((p : ℚ) + 1)
  have sub : R ⊆ T := Finset.erase_subset _ _
  have tree : 1 - ∏ p ∈ R, v p ≤ ∑ p ∈ L ∪ W, w p := by
    apply leaf_loss R (L ∪ W) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (fun p hp => oddPrime p (sub hp))
    · intro p hp
      obtain ⟨hR, hn⟩ := Finset.mem_sdiff.mp hp
      have hL : p ∉ L := fun h => hn (Finset.mem_union_left W h)
      obtain ⟨q, hq, dv⟩ := (closed p (sub hR)).resolve_left (fun h => hL (Finset.mem_filter.mpr ⟨hR, h⟩))
      have ne : q ≠ m := by
        rintro rfl
        exact hn (Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hR, dv⟩))
      exact ⟨q, Finset.mem_erase.mpr ⟨ne, hq⟩, by simpa only [Nat.add_comm 1] using dv⟩
    · intro q hq p hp r hr h1 h2
      exact uniqueParent q (sub hq) p (sub hp) r (sub hr) (by simpa only [Nat.add_comm 1] using h1)
        (by simpa only [Nat.add_comm 1] using h2)
  have disj : Disjoint L W := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hw
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    have dv := (Finset.mem_filter.mp hw).2
    rw [hk] at dv
    exact (oddPrime m hm).2 ((Nat.prime_dvd_prime_iff_eq (oddPrime m hm).1 Nat.prime_two).mp
      ((oddPrime m hm).1.dvd_of_dvd_pow dv))
  rw [Finset.sum_union disj] at tree
  have mpos : (0 : ℚ) < m := by exact_mod_cast (oddPrime m hm).1.pos
  have Bpos : (0 : ℚ) < B := by exact_mod_cast hB
  have parentCost : ∑ p ∈ W, w p ≤ 2 / ((B : ℚ) * m) := by
    by_cases non : W.Nonempty
    · obtain ⟨p, hp⟩ := non
      have sw : W = {p} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, ?_⟩
        intro r hr
        exact uniqueParent m hm r (sub (Finset.mem_filter.mp hr).1) p (sub (Finset.mem_filter.mp hp).1)
          (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hp).2
      rw [sw, Finset.sum_singleton]
      have big : (B : ℚ) * m ≤ (p : ℚ) + 1 := by
        have n := largeParent p (sub (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
        rw [Nat.add_comm 1] at n
        exact_mod_cast n
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos Bpos mpos) big
    · rw [Finset.not_nonempty_iff_eq_empty.mp non, Finset.sum_empty]
      positivity
  have vl : 0 ≤ v m := by dsimp only [v]; positivity
  have vu : v m ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℚ) < m + 1)).mpr
    linarith
  have weights : 0 ≤ ∑ p ∈ L, w p := Finset.sum_nonneg fun p _ => by dsimp only [w]; positivity
  have applyTree := mul_le_mul_of_nonneg_left (tree.trans (add_le_add le_rfl parentCost)) vl
  have exactCost : 1 - v m + v m * (2 / ((B : ℚ) * m)) = (1 + 2 / (B : ℚ)) / (m + 1) := by
    dsimp only [v]
    field_simp
    ring
  have oldCharge := mul_le_mul_of_nonneg_right vu weights
  change 1 - ∏ p ∈ T, v p ≤ _ + ∑ p ∈ L, w p
  rw [← Finset.mul_prod_erase T v hm]
  change 1 - v m * (∏ p ∈ R, v p) ≤ _ + ∑ p ∈ L, w p
  linarith only [applyTree, exactCost, oldCharge]

private theorem tail_charge_from (L : Finset ℕ) (b : ℕ)
    (shape : ∀ p ∈ L, ∃ k : ℕ, b ≤ k ∧ Odd k ∧ 1 + p = 2 ^ k) :
    (∑ p ∈ L, 2 / ((p : ℚ) + 1)) ≤ (8 / 3 : ℚ) * (1 / 2 : ℚ) ^ b := by
  classical
  choose! j jb jo js using shape
  have inj : Set.InjOn j L := by
    intro u hu v hv same
    have eq : 1 + u = 1 + v := (js u hu).trans ((congrArg ((2 : ℕ) ^ ·) same).trans (js v hv).symm)
    omega
  have indexes (k : ℕ) (hk : k ∈ L.image j) : b ≤ k ∧ Odd k := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨jb p hp, jo p hp⟩
  have cost := odd_geometric_tail (L.image j) b (fun k hk => (indexes k hk).1) (fun k hk => (indexes k hk).2)
  rw [Finset.sum_image inj] at cost
  have total : (∑ p ∈ L, 2 / ((p : ℚ) + 1)) = 2 * (∑ p ∈ L, (1 / 2 : ℚ) ^ (j p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have cast : 1 + (p : ℚ) = 2 ^ (j p) := by exact_mod_cast js p hp
    rw [add_comm (p : ℚ) 1, cast, div_pow, one_pow]
    ring
  linarith only [total, cost]

private theorem short_parent_in_extension {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3 * d ≤ a) (large : ∀ p ∈ T, 2 ^ d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1 + p = 2 ^ k) ∨ (∃ q ∈ T, q ∣ 1 + p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1 + p → q ∣ 1 + r → p = r)
    (ratio : (∏ p ∈ T, (p : ℚ) / (p + 1)) = ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a)) :
    let m := 2 ^ (d + 1) - 1
    ∃ p ∈ T, m ∣ 1 + p ∧ 1 + p < 8 * m := by
  classical
  intro m
  have hm := forced_mersenne_in_extension T (by omega : 2 ≤ d) ha large oddPrime closed uniqueParent ratio
  change m ∈ T at hm
  have mshape : 1 + m = 2 ^ (d + 1) := by
    dsimp only [m]
    have h : 0 < (2 : ℕ) ^ (d + 1) := by positivity
    omega
  have modd : Odd (d + 1) :=
    (Nat.Prime.of_mersenne (show (mersenne (d + 1)).Prime from (oddPrime m hm).1)).odd_of_ne_two (by omega)
  by_contra! h
  have far := prune_one_terminal T hm (by decide : 0 < 8) oddPrime closed uniqueParent h
  let L := (T.erase m).filter (fun q => ∃ k : ℕ, 1 + q = 2 ^ k)
  have more (p : ℕ) (hp : p ∈ L) : ∃ k : ℕ, d + 3 ≤ k ∧ Odd k ∧ 1 + p = 2 ^ k := by
    obtain ⟨hr, k, pow⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne, hpT⟩ := Finset.mem_erase.mp hr
    have dl : d < k := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [← pow]
      have := large p hpT
      omega
    have pk : k.Prime := Nat.Prime.of_mersenne (by
      have eq : mersenne k = p := by dsimp only [mersenne]; omega
      exact eq ▸ (oddPrime p hpT).1)
    have ko := pk.odd_of_ne_two (by omega)
    have nk : k ≠ d + 1 := by rintro rfl; omega
    refine ⟨k, ?_, ko, pow⟩
    obtain ⟨u, hu⟩ := modd
    obtain ⟨v, hv⟩ := ko
    omega
  have tail := tail_charge_from L (d + 3) more
  let y := (1 / 2 : ℚ) ^ d
  let z := (1 / 2 : ℚ) ^ a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1 / 32 := by
    calc y ≤ (1 / 2 : ℚ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1 / 32 := by norm_num
  have cube : z ≤ y ^ 3 := by
    dsimp only [z, y]
    rw [← pow_mul, Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have reform : ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a) = (1 + z) / (1 + y) := by
    dsimp only [z, y]
    simp only [div_pow, one_pow]
    field_simp
  have gt : (23 / 24 : ℚ) * y < 1 - (1 + z) / (1 + y) := by
    have base : (1 + z) / (1 + y) ≤ 1 - y + y ^ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + y)).mpr
      nlinarith only [cube]
    nlinarith only [base, yi, mul_nonneg yi.le (sub_nonneg.mpr ye)]
  have charge : (1 + 2 / (8 : ℚ)) / ((m : ℚ) + 1) = (5 / 8 : ℚ) * y := by
    have cast : 1 + (m : ℚ) = 2 ^ (d + 1) := by exact_mod_cast mshape
    rw [add_comm (m : ℚ) 1, cast, pow_succ]
    dsimp only [y]
    simp only [div_pow, one_pow]
    field_simp
    ring
  simp only [Nat.cast_ofNat] at far
  rw [ratio, reform, charge] at far
  rw [pow_add] at tail
  change 1 - (1 + z) / (1 + y) ≤ (5 / 8) * y + ∑ p ∈ L, _ at far
  change (∑ p ∈ L, _) ≤ (8 / 3) * (y * (1 / 2 : ℚ) ^ 3) at tail
  linarith only [far, tail, gt]

private theorem forced_second_prime {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3 * d ≤ a) (large : ∀ p ∈ T, 2 ^ d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1 + p = 2 ^ k) ∨ (∃ q ∈ T, q ∣ 1 + p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1 + p → q ∣ 1 + r → p = r)
    (avoidThree : ∀ p ∈ T, ¬ 3 ∣ 1 + p)
    (ratio : (∏ p ∈ T, (p : ℚ) / (p + 1)) = ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a)) :
    2 ^ (d + 2) - 3 ∈ T := by
  let m := 2 ^ (d + 1) - 1
  have hm : m ∈ T := forced_mersenne_in_extension T (by omega) ha large oddPrime closed uniqueParent ratio
  have mpos := (oddPrime m hm).1.pos
  have mprime := (oddPrime m hm).1
  have modd := mprime.odd_of_ne_two (oddPrime m hm).2
  obtain ⟨p, hp, dvd, small⟩ := short_parent_in_extension T hd ha large oddPrime closed uniqueParent ratio
  change m ∣ 1 + p at dvd
  change 1 + p < 8 * m at small
  obtain ⟨k, hk⟩ := dvd
  have kbelow : k < 8 := by
    apply (Nat.mul_lt_mul_left mpos).mp
    simpa only [← hk, Nat.mul_comm m 8] using small
  have kpos : 0 < k := by
    by_contra! zero
    simp [show k = 0 by omega] at hk
  have keven : Even k := by
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · have prodOdd := modd.mul ho
      rw [← hk] at prodOdd
      have shiftEven : Even (1 + p) := by
        simpa [Nat.add_comm 1] using ((oddPrime p hp).1.odd_of_ne_two (oddPrime p hp).2).add_one
      exact ((Nat.not_even_iff_odd.mpr prodOdd) shiftEven).elim
  have eq : k = 2 ∨ k = 4 ∨ k = 6 := by obtain ⟨t, ht⟩ := keven; omega
  rcases eq with eq | eq | eq
  · rw [eq] at hk
    have mshape : 1 + m = 2 ^ (d + 1) := by
      dsimp only [m]
      have h : 0 < (2 : ℕ) ^ (d + 1) := by positivity
      omega
    have power : (2 : ℕ) ^ (d + 2) = (2 ^ (d + 1)) * 2 := pow_succ 2 (d + 1)
    have result : 2 ^ (d + 2) - 3 = p := by omega
    simpa only [result] using hp
  · have expOdd : Odd (d + 1) :=
      (Nat.Prime.of_mersenne (show (mersenne (d + 1)).Prime from mprime)).odd_of_ne_two (by omega)
    have mshape : 1 + m = 2 ^ (d + 1) := by
      dsimp only [m]
      have h : 0 < (2 : ℕ) ^ (d + 1) := by positivity
      omega
    have twoMod : 2 ^ (d + 1) ≡ 2 [MOD 3] := by
      obtain ⟨j, hj⟩ := expOdd
      rw [hj, pow_succ, pow_mul]
      simpa only [one_pow, one_mul] using ((show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
    have mres : m % 3 = 1 := by change 2 ^ (d + 1) % 3 = 2 % 3 at twoMod; omega
    rw [eq] at hk
    have divides3 : 3 ∣ p := by omega
    have deq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (oddPrime p hp).1).mp divides3
    have big := large p hp
    have pd : 2 ^ 2 ≤ (2 : ℕ) ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [eq] at hk
    exact (avoidThree p hp (show 3 ∣ 1 + p by omega)).elim

private theorem composite_second_of_six_mod_ten {d : ℕ} (res : d % 10 = 6) :
    ¬ (2 ^ (d + 2) - 3).Prime := by
  have de : d + 2 = 10 * (d / 10) + 8 := by omega
  have cong : (2 : ℕ) ^ (d + 2) ≡ 3 [MOD 11] := by
    rw [de, pow_add, pow_mul]
    have one := ((show (2 : ℕ) ^ 10 ≡ 1 [MOD 11] by decide).pow (d / 10)).mul_right ((2 : ℕ) ^ 8)
    apply one.trans
    simpa only [one_pow, one_mul] using (show (2 : ℕ) ^ 8 ≡ 3 [MOD 11] by decide)
  have size : 2 ^ 8 ≤ (2 : ℕ) ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have dv : 11 ∣ 2 ^ (d + 2) - 3 := by
    change 2 ^ (d + 2) % 11 = 3 % 11 at cong
    omega
  intro prime
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) prime).mp dv
  omega

private theorem split_two_sources (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (eq : F * G * (∏ p ∈ P, (p + 1)) = M * (∏ p ∈ P, p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L ∪ R = P ∧ ∃ C D : ℕ, C * D = M ∧
      F * (∏ p ∈ L, (p + 1)) = C * (∏ p ∈ L, p) ∧ G * (∏ p ∈ R, (p + 1)) = D * (∏ p ∈ R, p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p ∈ P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq : q ∈ P) := P.le_max' q hq
      have ndiv (q) (hq : q ∈ P) : ¬ p ∣ q + 1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p = q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q + 1 = p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_, py⟩ := po
          obtain ⟨_, qy⟩ := qo
          omega
      have rhs : p ∣ M * (∏ q ∈ P, q) := (dvd_prod_of_mem (fun q : ℕ => q) pm).trans (dvd_mul_left _ _)
      rw [← eq] at rhs
      have fg : p ∣ F ∨ p ∣ G := by
        rcases prime.dvd_mul.mp rhs with h | h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q, hq, d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq : q ∈ T) := pr q (mem_of_mem_erase hq)
      rw [← mul_prod_erase P (fun q : ℕ => q + 1) pm, ← mul_prod_erase P (fun q : ℕ => q) pm] at eq
      rcases fg with ⟨f, hf⟩ | ⟨g, hg⟩
      · have next : (f * (p + 1)) * G * (∏ q ∈ T, (q + 1)) = M * (∏ q ∈ T, q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L, R, dis, un, C, D, cd, left, right⟩ := ih T smaller (f * (p + 1)) G sub next
        have outside : p ∉ L ∪ R := by rw [un]; exact notMem_erase _ _
        have l : p ∉ L := fun h => outside (mem_union_left _ h)
        have r : p ∉ R := fun h => outside (mem_union_right _ h)
        refine ⟨insert p L, R, Finset.disjoint_insert_left.mpr ⟨r, dis⟩, ?_, C, D, cd, ?_, right⟩
        · rw [insert_union, un, insert_erase pm]
        · rw [prod_insert l, prod_insert l, hf]
          linear_combination p * left
      · have next : F * (g * (p + 1)) * (∏ q ∈ T, (q + 1)) = M * (∏ q ∈ T, q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L, R, dis, un, C, D, cd, left, right⟩ := ih T smaller F (g * (p + 1)) sub next
        have outside : p ∉ L ∪ R := by rw [un]; exact notMem_erase _ _
        have l : p ∉ L := fun h => outside (mem_union_left _ h)
        have r : p ∉ R := fun h => outside (mem_union_right _ h)
        refine ⟨L, insert p R, Finset.disjoint_insert_right.mpr ⟨l, dis⟩, ?_, C, D, cd, left, ?_⟩
        · rw [union_insert, un, insert_erase pm]
        · rw [prod_insert r, prod_insert r, hg]
          linear_combination p * right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅, ∅, by simp, by simp, F, G, by simpa using eq, by simp, by simp⟩

private theorem fresh_closed {Q k : ℕ} {T : Finset ℕ} (primeT : ∀ q ∈ T, q.Prime)
    (bal : Q * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p)) :
    ∀ p ∈ T, (∃ j : ℕ, 1 + p = 2 ^ j) ∨ (∃ q ∈ T, q ∣ 1 + p) := by
  intro p hp
  by_cases he : ordCompl[2] (1 + p) = 1
  · left
    exact ⟨(1 + p).factorization 2, by simpa [he] using (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm⟩
  · obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd he
    have q2 : q ≠ 2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hdiv
    have dq := hdiv.trans (Nat.ordCompl_dvd (1 + p) 2)
    have dv := dvd_mul_of_dvd_right (dq.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1 + t) hp)) Q
    rw [bal] at dv
    rcases hq.dvd_mul.mp dv with h | h
    · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
    · obtain ⟨t, ht, eq⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      have et := (Nat.prime_dvd_prime_iff_eq hq (primeT t ht)).mp eq
      exact Or.inr ⟨q, et ▸ ht, dq⟩

private theorem fresh_ratio {d a Q : ℕ} {T : Finset ℕ} (da : d ≤ a)
    (fac : 2 ^ a + 1 = (2 ^ d + 1) * Q) (bal : Q * (∏ p ∈ T, (1 + p)) = 2 ^ (a - d) * (∏ p ∈ T, p)) :
    (∏ p ∈ T, (p : ℚ) / (p + 1)) = ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a) := by
  have f : (2 : ℚ) ^ a + 1 = (2 ^ d + 1) * Q := by exact_mod_cast fac
  have b : (Q : ℚ) * (∏ p ∈ T, (1 + (p : ℚ))) = 2 ^ (a - d) * (∏ p ∈ T, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℚ)) bal
  have split : (2 : ℚ) ^ (a - d) * 2 ^ d = 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel da]
  rw [Finset.prod_div_distrib]
  have pos : (0 : ℚ) < ∏ p ∈ T, (1 + (p : ℚ)) := Finset.prod_pos (by intros; positivity)
  simp_rw [add_comm (↑_ : ℚ) 1]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = ((2 : ℚ) ^ d + 1) * 2 ^ d * (2 ^ (a - d) * (∏ p ∈ T, (p : ℚ))) := by rw [← split]; ring
    _ = _ := by rw [← b, add_comm 1 ((2 : ℚ) ^ a), f]; ring

private theorem fresh_large {a d : ℕ} {T : Finset ℕ}
    (ratio : (∏ p ∈ T, (p : ℚ) / (p + 1)) = ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a)) :
    ∀ p ∈ T, 2 ^ d < p := by
  intro p hp
  let f : ℕ → ℚ := fun q => q / (q + 1)
  have e : (∏ q ∈ T.erase p, f q) ≤ 1 :=
    Finset.prod_le_one (by intros; dsimp [f]; positivity)
      (by intro q _; dsimp [f]; apply (div_le_one (by positivity)).mpr; linarith)
  have prodle : (∏ q ∈ T, f q) ≤ f p := by
    rw [← Finset.prod_erase_mul T f hp]; exact mul_le_of_le_one_left (by dsimp [f]; positivity) e
  change (∏ q ∈ T, (q : ℚ) / (q + 1)) ≤ (p : ℚ) / (p + 1) at prodle
  have lt : (2 : ℚ) ^ d / (2 ^ d + 1) < ((2 : ℚ) ^ a + 1) * 2 ^ d / ((2 ^ d + 1) * 2 ^ a) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [show 0 < (2 : ℚ) ^ d * (2 ^ d + 1) by positivity]
  rw [ratio] at prodle
  have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (lt.trans_le prodle)
  have comp : (2 : ℚ) ^ d < p := by linarith
  exact_mod_cast comp

private theorem child_of_fresh {Q k p q : ℕ} {T : Finset ℕ} (pr : ∀ z ∈ T, z.Prime)
    (bal : Q * (∏ z ∈ T, (1 + z)) = 2 ^ k * (∏ z ∈ T, z))
    (hp : p ∈ T) (hq : q.Prime) (q2 : q ≠ 2) (dv : q ∣ 1 + p) : q ∈ T := by
  have div := dvd_mul_of_dvd_right (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1 + z) hp)) Q
  rw [bal] at div
  rcases hq.dvd_mul.mp div with h | h
  · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
  · obtain ⟨t, ht, e⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq hq (pr t ht)).mp e) ▸ ht

private theorem source_baseline {d a F s : ℕ} {T : Finset ℕ} (da : d ≤ a)
    (prime : ∀ q ∈ T, q.Prime) (factor : 2 ^ a + 1 = (2 ^ d + 1) * F)
    (group : F * (∏ q ∈ T, (1 + q)) = 2 ^ s * (∏ q ∈ T, q)) : a - d ≤ s := by
  have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q h => (prime q h).pos)
  have inc : ∏ q ∈ T, q ≤ ∏ q ∈ T, (1 + q) := Finset.prod_le_prod' fun _ _ => by omega
  have lim : F ≤ 2 ^ s := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq group) pos
  by_contra! hs
  have small : s + 1 + d ≤ a := by omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) small
  change 2 ^ (s + 1 + d) ≤ (2 : ℕ) ^ a at powers
  rw [pow_add, pow_succ] at powers
  have enough := Nat.mul_le_mul_right (2 ^ d + 1) lim
  have one : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_pow _ _ (by decide)
  nlinarith only [factor, powers, enough, Nat.mul_le_mul_left (2 ^ s) one]

private abbrev Neutral (d a : ℕ) : Prop := ∃ (Q : ℕ) (T : Finset ℕ),
  (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2 ^ d + 1) * Q = 2 ^ a + 1 ∧
  Q * (∏ p ∈ T, (1 + p)) = 2 ^ (a - d) * (∏ p ∈ T, p)

private theorem one_parent {Q k : ℕ} {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : Q * (∏ p ∈ T, (1 + p)) = 2 ^ k * (∏ p ∈ T, p)) (q : ℕ) (hq : q ∈ T)
    (p : ℕ) (hp : p ∈ T) (r : ℕ) (hr : r ∈ T) (dp : q ∣ 1 + p) (dr : q ∣ 1 + r) : p = r := by
  classical
  by_contra ne
  have hqr := (pr q hq).1
  have fs : ({p, r} : Finset ℕ) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have dd : q ^ 2 ∣ ∏ p ∈ T, (1 + p) := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset (f := fun z : ℕ => 1 + z) _ _ fs)
    simpa [ne, pow_two] using Nat.mul_dvd_mul dp dr
  have full := dvd_mul_of_dvd_right dd Q
  rw [bal] at full
  have cop := (Nat.coprime_primes hqr Nat.prime_two).mpr (pr q hq).2
  have inT : q ^ 2 ∣ ∏ z ∈ T, z := ((cop.pow_left 2).pow_right k).dvd_of_dvd_mul_left full
  have nz : ∏ z ∈ T, z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z h => (pr z h).1.ne_zero
  have fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqr.ne_zero) nz).mpr inT q
  rw [hqr.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_prod (fun z h => (pr z h).1.ne_zero), Finsupp.finsetSum_apply] at fac
  have val : (∑ z ∈ T, z.factorization q) = ∑ z ∈ T, (if z = q then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [(pr z hz).1.factorization, Finsupp.single_apply]
  rw [val, Finset.sum_ite_eq'] at fac
  simp [hq] at fac

private theorem forced_pair {d a : ℕ} (hd : 5 ≤ d) (ha : 3 * d ≤ a) (n : Neutral d a) :
    (d + 1).Prime ∧ (2 ^ (d + 2) - 3 : ℕ).Prime := by
  obtain ⟨Q, T, pr, fac, bal⟩ := n
  have rat := fresh_ratio (by omega) fac.symm bal
  have large := fresh_large rat
  have closed := fresh_closed (fun z hz => (pr z hz).1) bal
  have uniq := one_parent pr bal
  have no3 (p) (hp : p ∈ T) (dv : 3 ∣ 1 + p) : False := by
    have small := child_of_fresh (fun z hz => (pr z hz).1) bal hp (by decide : Nat.Prime 3) (by decide) dv
    have := large 3 small
    have : 32 ≤ (2 : ℕ) ^ d := (Nat.pow_le_pow_right (by decide) hd : 2 ^ 5 ≤ (2 : ℕ) ^ d)
    omega
  have one := forced_mersenne_in_extension T (by omega) ha large pr closed uniq rat
  have two := forced_second_prime T hd ha large pr closed uniq no3 rat
  exact ⟨Nat.Prime.of_mersenne (pr _ one).1, (pr _ two).1⟩

private def forbidden_residue (x : ℕ) : Prop := x % 3 = 2 ∨ x % 5 = 1 ∨ x % 5 = 4

private instance (x : ℕ) : Decidable (forbidden_residue x) := by
  unfold forbidden_residue
  infer_instance

private def power_residues (q : ℕ) : Finset ℕ :=
  (Finset.range 5).image (fun j => q ^ j % 15)

private theorem power_residues_closed :
    ∀ (q r : Fin 15), r.val ∈ power_residues q.val →
      (r.val * q.val) % 15 ∈ power_residues q.val := by decide

private theorem power_residue_mem (q i : ℕ) : q ^ i % 15 ∈ power_residues (q % 15) := by
  induction i with
  | zero => exact Finset.mem_image.mpr ⟨0, by decide, by simp⟩
  | succ i ih =>
    let b : Fin 15 := ⟨q % 15, Nat.mod_lt _ (by decide)⟩
    let r : Fin 15 := ⟨q ^ i % 15, Nat.mod_lt _ (by decide)⟩
    have step := power_residues_closed b r ih
    rw [pow_succ, Nat.mul_mod]
    exact step

private theorem forbidden_of_mod_eq {x y : ℕ} (eq : x ≡ y [MOD 15])
    (bad : forbidden_residue x) : forbidden_residue y := by
  have three := eq.of_dvd (by decide : 3 ∣ 15)
  have five := eq.of_dvd (by decide : 5 ∣ 15)
  unfold forbidden_residue at *
  change x % 3 = y % 3 at three
  change x % 5 = y % 5 at five
  omega

private theorem prime_failure {x : ℕ} (bound : 5 ≤ x) (evenX : Even x)
    (bad : forbidden_residue x) :
    ¬ ((x + 1).Prime ∧ (2 ^ (x + 2) - 3).Prime) := by
  intro both
  rcases bad with res | res | res
  · have divisor : 3 ∣ x + 1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three both.1).mp divisor
    omega
  · have six : x % 10 = 6 := by obtain ⟨k, hk⟩ := evenX; omega
    exact composite_second_of_six_mod_ten six both.2
  · have divisor : 5 ∣ x + 1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) both.1).mp divisor
    omega

private theorem binary_base_impossible (s : ℕ) (bound : 5 ≤ 2 ^ s) :
    ¬ (((2 ^ s : ℕ) + 1).Prime ∧ (2 ^ (2 ^ s + 2) - 3).Prime) := by
  have nonzero : s ≠ 0 := by rintro rfl; norm_num at bound
  have evenX : Even ((2 : ℕ) ^ s) := Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) nonzero
  have table : ∀ r : Fin 15, r.val ∈ power_residues 2 → forbidden_residue r.val := by decide
  have mem := power_residue_mem 2 s
  have h := table ⟨2 ^ s % 15, Nat.mod_lt _ (by decide)⟩ mem
  exact prime_failure bound evenX (forbidden_of_mod_eq (Nat.mod_modEq _ _) h)

private theorem cap_subset {S L : Finset ℕ} (sub : L ⊆ S)
    (cap : (∏ p ∈ S, (p + 1)) < 2 * (∏ p ∈ S, p)) :
    (∏ p ∈ L, (p + 1)) < 2 * (∏ p ∈ L, p) := by
  classical
  let R := S \ L
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ hl hr => (mem_sdiff.mp hr).2 hl)
  have union : L ∪ R = S := union_sdiff_of_subset sub
  have inc : (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p + 1) := prod_le_prod' fun _ _ => by omega
  rw [← union, prod_union dis, prod_union dis] at cap
  have less := (Nat.mul_le_mul_left (∏ p ∈ L, (p + 1)) inc).trans_lt cap
  rw [← Nat.mul_assoc 2] at less
  exact Nat.lt_of_mul_lt_mul_right less

private theorem neutral_of_dyadic_payout {b m Q s : ℕ} {T : Finset ℕ} (om : Odd m)
    (prime : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (factor : 2 ^ (b * m) + 1 = (2 ^ b + 1) * Q)
    (cap : (∏ p ∈ T, (p + 1)) < 2 * (∏ p ∈ T, p))
    (bal : Q * (∏ p ∈ T, (p + 1)) = 2 ^ s * (∏ p ∈ T, p)) :
    Neutral b (b * m) := by
  let a := b * m
  have ba : b ≤ a := Nat.le_mul_of_pos_right _ om.pos
  have lim : Q ≤ 2 ^ (a - b) := by
    have mul : 2 ^ b * (2 : ℕ) ^ (a - b) = 2 ^ a := by rw [← pow_add, Nat.add_sub_of_le ba]
    have pos : 1 ≤ (2 : ℕ) ^ (a - b) := Nat.one_le_two_pow
    have upper : (2 ^ b + 1) * Q ≤ (2 ^ b + 1) * 2 ^ (a - b) := by
      rw [← factor]
      change 2 ^ a + 1 ≤ _
      nlinarith only [mul, pos]
    exact Nat.le_of_mul_le_mul_left upper (by positivity)
  have Qpos : 0 < Q := by by_contra! z; rw [show Q = 0 by omega] at factor; simp at factor
  have cp := Nat.mul_lt_mul_of_pos_left cap Qpos
  rw [bal] at cp
  have size : 2 ^ s < 2 * Q := Nat.lt_of_mul_lt_mul_right
    (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using cp :
      2 ^ s * (∏ p ∈ T, p) < (2 * Q) * (∏ p ∈ T, p))
  have high : s < (a - b) + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    simpa [pow_succ, Nat.mul_comm] using size.trans_le (Nat.mul_le_mul_left 2 lim)
  have group : Q * (∏ p ∈ T, (1 + p)) = 2 ^ s * (∏ p ∈ T, p) := by
    simpa only [Nat.add_comm 1] using bal
  have low : a - b ≤ s := source_baseline ba (fun p hp => (prime p hp).1) factor group
  exact ⟨Q, T, (fun p hp => ⟨(prime p hp).1, (prime p hp).2.ne'⟩), factor.symm,
    (show s = a - b by omega) ▸ group⟩

private theorem no_binary_prime_neutral {s q : ℕ} (hs : 3 ≤ s)
    (hqp : q.Prime) (hqo : Odd q) (hneut : Neutral (2 ^ s) (2 ^ s * q)) : False := by
  have hd : 5 ≤ (2 : ℕ) ^ s := calc
    5 ≤ 2 ^ 3 := by decide
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hq3 : 3 ≤ q := by
    obtain ⟨k, hk⟩ := hqo
    have := hqp.two_le
    omega
  have ha : 3 * 2 ^ s ≤ 2 ^ s * q := calc
    3 * 2 ^ s = 2 ^ s * 3 := Nat.mul_comm _ _
    _ ≤ 2 ^ s * q := Nat.mul_le_mul_left _ hq3
  exact binary_base_impossible s hd (forced_pair hd ha hneut)

private def phi (d q : ℕ) : ℕ := (2 ^ (d * q) + 1) / (2 ^ d + 1)

private theorem phi_mul_eq (d : ℕ) {q : ℕ} (hqo : Odd q) :
    (2 ^ d + 1) * phi d q = 2 ^ (d * q) + 1 := by
  have hdvd : 2 ^ d + 1 ∣ 2 ^ (d * q) + 1 := by
    simpa only [one_pow, ← pow_mul] using hqo.nat_add_dvd_pow_add_pow (2 ^ d) 1
  exact Nat.mul_div_cancel' hdvd

private theorem phi_dvd_cofactor (d : ℕ) {t q : ℕ} (ht : Odd t) (hqo : Odd q) (hq : q ∣ t) :
    phi d q ∣ (2 ^ (d * t) + 1) / (2 ^ d + 1) := by
  obtain ⟨m, rfl⟩ := hq
  have hm : Odd m := (Nat.odd_mul.mp ht).2
  have hdvd_full : 2 ^ d + 1 ∣ 2 ^ (d * (q * m)) + 1 := by
    simpa only [one_pow, ← pow_mul] using ht.nat_add_dvd_pow_add_pow (2 ^ d) 1
  have hW : (2 ^ d + 1) * ((2 ^ (d * (q * m)) + 1) / (2 ^ d + 1)) = 2 ^ (d * (q * m)) + 1 :=
    Nat.mul_div_cancel' hdvd_full
  have hdvd_step : 2 ^ (d * q) + 1 ∣ 2 ^ ((d * q) * m) + 1 := by
    simpa only [one_pow, ← pow_mul] using hm.nat_add_dvd_pow_add_pow (2 ^ (d * q)) 1
  rw [Nat.mul_assoc] at hdvd_step
  rw [← phi_mul_eq d hqo, ← hW] at hdvd_step
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ d + 1) hdvd_step

private theorem phi_coprime {d q₁ q₂ : ℕ} (hd : 0 < d)
    (hp1 : q₁.Prime) (hp2 : q₂.Prime) (ho1 : Odd q₁) (ho2 : Odd q₂) (hne : q₁ ≠ q₂) :
    Nat.Coprime (phi d q₁) (phi d q₂) := by
  by_contra hnc
  obtain ⟨r, hrp, hrdg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (phi d q₁) (phi d q₂) ≠ 1 from hnc)
  have hrd1 : r ∣ phi d q₁ := hrdg.trans (Nat.gcd_dvd_left _ _)
  have hrd2 : r ∣ phi d q₂ := hrdg.trans (Nat.gcd_dvd_right _ _)
  let B : ℕ := 2 ^ d
  have heq1 : (B + 1) * phi d q₁ = B ^ q₁ + 1 := by
    simpa only [B, pow_mul] using phi_mul_eq d ho1
  have heq2 : (B + 1) * phi d q₂ = B ^ q₂ + 1 := by
    simpa only [B, pow_mul] using phi_mul_eq d ho2
  have hrB1 : r ∣ B ^ q₁ + 1 := heq1 ▸ dvd_mul_of_dvd_right hrd1 (B + 1)
  have hrB2 : r ∣ B ^ q₂ + 1 := heq2 ▸ dvd_mul_of_dvd_right hrd2 (B + 1)
  have hBeven : Even B := Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) hd.ne'
  have hrne2 : r ≠ 2 := ((hBeven.pow_of_ne_zero hp1.ne_zero).add_one).ne_two_of_dvd_nat hrB1
  have hrodd : Odd r := hrp.odd_of_ne_two hrne2
  have hrnB : ¬ r ∣ B := fun h =>
    hrne2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h))
  let : Fact r.Prime := ⟨hrp⟩
  have hpow1 : (-(B : ZMod r)) ^ q₁ = 1 := by
    rw [ho1.neg_pow]
    have hz : ((B : ZMod r) ^ q₁) + 1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (B ^ q₁ + 1) r).mpr hrB1
    linear_combination -hz
  have hpow2 : (-(B : ZMod r)) ^ q₂ = 1 := by
    rw [ho2.neg_pow]
    have hz : ((B : ZMod r) ^ q₂) + 1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (B ^ q₂ + 1) r).mpr hrB2
    linear_combination -hz
  have ho_dvd1 : orderOf (-(B : ZMod r)) ∣ q₁ := orderOf_dvd_of_pow_eq_one hpow1
  have ho_dvd2 : orderOf (-(B : ZMod r)) ∣ q₂ := orderOf_dvd_of_pow_eq_one hpow2
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hp1 hp2).mpr hne
  have hdvdg : orderOf (-(B : ZMod r)) ∣ Nat.gcd q₁ q₂ := Nat.dvd_gcd ho_dvd1 ho_dvd2
  rw [hcop_q] at hdvdg
  have hbneg : -(B : ZMod r) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvdg)
  have hrbase : r ∣ B + 1 := by
    apply (ZMod.natCast_eq_zero_iff (B + 1) r).mp
    push_cast
    linear_combination -hbneg
  have hr_eq_q {q : ℕ} (hqp : q.Prime) (hqo : Odd q) (hrd : r ∣ phi d q)
      (heq : (B + 1) * phi d q = B ^ q + 1) : r = q := by
    have hphi0 : phi d q ≠ 0 := by intro e; simp [e] at heq
    have hv := padicValNat.pow_add_pow (p := r) (x := B) (y := 1) hrodd hrbase hrnB hqo
    rw [one_pow, ← heq, padicValNat.mul (by positivity : B + 1 ≠ 0) hphi0] at hv
    have hpos : 1 ≤ padicValNat r (phi d q) := (padicValNat_dvd_iff_le hphi0).mp (by simpa using hrd)
    have hrq : r ∣ q := by
      by_contra hn
      rw [padicValNat.eq_zero_of_not_dvd hn] at hv
      omega
    exact (Nat.prime_dvd_prime_iff_eq hrp hqp).mp hrq
  exact hne ((hr_eq_q hp1 ho1 hrd1 heq1).symm.trans (hr_eq_q hp2 ho2 hrd2 heq2))

private theorem prod_dvd_of_coprime {A : Finset ℕ} {f : ℕ → ℕ} {W : ℕ}
    (hcop : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.Coprime (f x) (f y))
    (hdvd : ∀ x ∈ A, f x ∣ W) : (∏ x ∈ A, f x) ∣ W := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ W := hdvd a (Finset.mem_insert_self a A)
    have h2 : (∏ x ∈ A, f x) ∣ W := ih
      (fun x hx y hy hne => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)
      (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hc : Nat.Coprime (f a) (∏ x ∈ A, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop a (Finset.mem_insert_self a A) x (Finset.mem_insert_of_mem hx) (fun e => ha (e ▸ hx))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private theorem card_le_cardFactors_of_prod_balance {s : ℕ} (hs : 3 ≤ s)
    (A : Finset ℕ) (hA : ∀ q ∈ A, q.Prime ∧ Odd q) :
    ∀ {K M : ℕ} {T : Finset ℕ}, 0 < M →
      (∀ p ∈ T, p.Prime ∧ 2 < p) →
      (∏ p ∈ T, (p + 1)) < 2 * (∏ p ∈ T, p) →
      (∏ q ∈ A, phi (2 ^ s) q) * K * (∏ p ∈ T, (p + 1)) = M * (∏ p ∈ T, p) →
      A.card ≤ ArithmeticFunction.cardFactors (ordCompl[2] M) := by
  induction A using Finset.induction_on with
  | empty => intros; simp
  | @insert q A hqA ih =>
    intro K M T hMpos hT hcap heqn
    have hq : q.Prime ∧ Odd q := hA q (Finset.mem_insert_self q A)
    have hA' : ∀ r ∈ A, r.Prime ∧ Odd r := fun r hr => hA r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hqA, Nat.mul_assoc (phi (2 ^ s) q)] at heqn
    obtain ⟨L, R, _, hun, C, D, hCD, hleft, hright⟩ :=
      split_two_sources T (phi (2 ^ s) q) ((∏ r ∈ A, phi (2 ^ s) r) * K) M hT heqn
    have hLsub : L ⊆ T := hun ▸ Finset.subset_union_left
    have hRsub : R ⊆ T := hun ▸ Finset.subset_union_right
    have hCDpos : 0 < C * D := hCD ▸ hMpos
    have hCpos : 0 < C := Nat.pos_of_mul_pos_right hCDpos
    have hDpos : 0 < D := Nat.pos_of_mul_pos_left hCDpos
    have hCcost : 1 ≤ ArithmeticFunction.cardFactors (ordCompl[2] C) := by
      by_contra! hzero_lt
      have hzero : ArithmeticFunction.cardFactors (ordCompl[2] C) = 0 := by omega
      have hone : ordCompl[2] C = 1 :=
        (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hzero).resolve_left
          (Nat.ordCompl_pos 2 hCpos.ne').ne'
      have hCeq : C = 2 ^ C.factorization 2 := by
        simpa [hone] using (Nat.ordProj_mul_ordCompl_eq_self C 2).symm
      rw [hCeq] at hleft
      have hfac : 2 ^ (2 ^ s * q) + 1 = (2 ^ 2 ^ s + 1) * phi (2 ^ s) q :=
        (phi_mul_eq (2 ^ s) hq.2).symm
      have hneut := neutral_of_dyadic_payout hq.2 (fun p hp => hT p (hLsub hp))
        hfac (cap_subset hLsub hcap) hleft
      exact no_binary_prime_neutral hs hq.1 hq.2 hneut
    have hDbound := ih hA' hDpos (fun p hp => hT p (hRsub hp)) (cap_subset hRsub hcap) hright
    have hcard : (insert q A).card = A.card + 1 := by simp [hqA]
    rw [hcard, ← hCD, Nat.ordCompl_mul,
      ArithmeticFunction.cardFactors_mul (Nat.ordCompl_pos 2 hCpos.ne').ne'
        (Nat.ordCompl_pos 2 hDpos.ne').ne']
    omega

theorem main_bound {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (hs : 3 ≤ padicValNat 2 a)
    (hSpr : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (a.divMaxPow 2).primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
  let s := padicValNat 2 a
  let d := 2 ^ s
  let t := a.divMaxPow 2
  let Q := t.primeFactors
  have ha0 : 0 < a := by omega
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hdt : d * t = a := Nat.pow_padicValNat_mul_divMaxPow 2 a
  have ht_odd : Odd t := Nat.not_even_iff_odd.mp fun e =>
    Nat.not_dvd_divMaxPow (by decide : 1 < 2) ha0.ne' (even_iff_two_dvd.mp e)
  have hQ : ∀ q ∈ Q, q.Prime ∧ Odd q ∧ q ∣ t := by
    intro q hq
    obtain ⟨hqp, hqt, _⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨hqp, ht_odd.of_dvd_nat hqt, hqt⟩
  have hprod_cof : (∏ q ∈ Q, phi d q) ∣ (2 ^ a + 1) / (2 ^ d + 1) := by
    apply prod_dvd_of_coprime
    · intro x hx y hy hne
      exact phi_coprime hd0 (hQ x hx).1 (hQ y hy).1 (hQ x hx).2.1 (hQ y hy).2.1 hne
    · intro x hx
      rw [← hdt]
      exact phi_dvd_cofactor d ht_odd (hQ x hx).2.1 (hQ x hx).2.2
  have hbase_dvd : 2 ^ d + 1 ∣ 2 ^ a + 1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha0
  have hprod_seed : (∏ q ∈ Q, phi d q) ∣ 2 ^ a + 1 := by
    rw [← Nat.mul_div_cancel' hbase_dvd]
    exact dvd_mul_of_dvd_right hprod_cof (2 ^ d + 1)
  obtain ⟨K₀, hK₀⟩ := hprod_seed
  let C₀ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hcle : c ≤ C₀ := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p ∈ c.primeFactors) => by omega :
      ∀ p ∈ c.primeFactors, p ^ c.factorization p ≤ 1 + p ^ c.factorization p))
  have hTpr (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p := by
    have no2 : p ≠ 2 := by
      rintro rfl
      exact (hSpr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)
    exact ⟨(hSpr p hp).1, lt_of_le_of_ne (hSpr p hp).1.two_le no2.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.split_core_sum ha0 hc] at hbal
  have heqn : (2 ^ a + 1) * C₀ * (∏ p ∈ S, (p + 1)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    simpa only [C₀, Nat.add_comm 1] using hbal
  have hcap : (∏ p ∈ S, (p + 1)) < 2 * (∏ p ∈ S, p) := by
    have less : 2 ^ a * c < (2 ^ a + 1) * C₀ :=
      (by nlinarith only [hc.pos] : 2 ^ a * c < (2 ^ a + 1) * c).trans_le (Nat.mul_le_mul_left _ hcle)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2 ^ a + 1) * C₀) bad
    have two := Nat.mul_lt_mul_of_pos_right less
      (show 0 < 2 * (∏ p ∈ S, p) by have := Finset.prod_pos (fun p h => (hTpr p h).1.pos); positivity)
    nlinarith only [heqn, one, two]
  have hfull : (∏ q ∈ Q, phi d q) * (K₀ * C₀) * (∏ p ∈ S, (p + 1)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    calc
      (∏ q ∈ Q, phi d q) * (K₀ * C₀) * (∏ p ∈ S, (p + 1))
          = ((∏ q ∈ Q, phi d q) * K₀) * C₀ * (∏ p ∈ S, (p + 1)) := by ring
      _ = (2 ^ a + 1) * C₀ * (∏ p ∈ S, (p + 1)) := by rw [← hK₀]
      _ = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := heqn
  have hpaid := card_le_cardFactors_of_prod_balance hs Q
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩)
    (show 0 < 2 * (2 ^ a * c) by have := hc.pos; positivity)
    hTpr hcap hfull
  rw [show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by rw [pow_succ]; ring,
    Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat),
    ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization] at hpaid
  exact hpaid

end Erdos1052.R2H2PrimeQuotients

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c hc _ a S
  dsimp only
  intro ha _ _ hSpr hbal _ _ hs
  refine ⟨(a.divMaxPow 2).primeFactors, Finset.Subset.rfl, ?_, ?_⟩
  · exact Erdos1052.R2H2PrimeQuotients.main_bound hc ha hs hSpr hbal
  · intro q hq
    simp at hq
