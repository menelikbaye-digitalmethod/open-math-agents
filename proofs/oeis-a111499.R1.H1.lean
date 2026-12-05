import OMAReductions.R_oeis_a111499_R1
import Mathlib
-- Step oeis-a111499.R1.H1: hypothesis H1 of reduction oeis-a111499.R1
-- Credit: @ehsanmok
-- Bitmask sieve of Eratosthenes up to 10^6 with a SWAR popcount, adapted from proofs/oeis-a067786.lean (by umarsxlim);
-- every count is checked by the kernel (decide +kernel) against a proven-correct prime mask.

namespace OMA.A111499H1
open Finset

private def pow2Fuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, n, base, acc =>
    if n = 0 then acc
    else if n % 2 = 1 then pow2Fuel f (n / 2) (base * base) (acc * base)
    else pow2Fuel f (n / 2) (base * base) acc

private def fastPow2 (n : Nat) : Nat := pow2Fuel 25 n 2 1

private lemma pow2Fuel_eq : ∀ f n b a, n < 2 ^ f → pow2Fuel f n b a = a * b ^ n
  | 0, n, b, a, hn => by
    have h0 : n = 0 := by omega
    subst h0; simp [pow2Fuel]
  | f + 1, n, b, a, hn => by
    unfold pow2Fuel
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [pow2Fuel_eq f (n / 2) (b * b) (a * b) hlt]
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hn_eq]
      rw [pow_succ, pow_mul]
      ring
    · have hlt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [pow2Fuel_eq f (n / 2) (b * b) a hlt]
      have hn_eq : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hn_eq]
      rw [pow_mul]
      ring

private lemma fastPow2_eq {n : ℕ} (hn : n < 2 ^ 25) : fastPow2 n = 2 ^ n := by
  rw [fastPow2, pow2Fuel_eq 25 n 2 1 hn, one_mul]

/-! ## Base-B digit extraction and bit testing -/

private lemma sum_pow_lt {B : ℕ} (hB : 2 ≤ B) : ∀ (r : ℕ) (c : ℕ → ℕ),
    (∀ j < r, c j < B) → ∑ j ∈ Finset.range r, c j * B ^ j < B ^ r
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_lt hB r c (fun j hj => hc j (by omega))
    have hcr : c r + 1 ≤ B := hc r (by omega)
    calc (∑ j ∈ Finset.range r, c j * B ^ j) + c r * B ^ r
      _ < B ^ r + c r * B ^ r := Nat.add_lt_add_right ih _
      _ = (c r + 1) * B ^ r := by ring
      _ ≤ B * B ^ r := Nat.mul_le_mul_right _ hcr
      _ = B ^ (r + 1) := by ring

private lemma digit_extract {B : ℕ} (hB : 2 ≤ B) (r : ℕ) (c : ℕ → ℕ)
    (hc : ∀ j < r, c j < B) (j : ℕ) (hj : j < r) :
    (∑ i ∈ Finset.range r, c i * B ^ i) / B ^ j % B = c j := by
  have hsplit : ∑ i ∈ Finset.range r, c i * B ^ i =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) := by
    have hr1 : r = j + (r - j) := by omega
    have hr2 : r - j = 1 + (r - j - 1) := by omega
    conv_lhs => rw [hr1, Finset.sum_range_add, hr2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have : j + (1 + i) = j + 1 + i := by omega
    rw [this, pow_add]
    ring
  rw [hsplit]
  have hlt : ∑ i ∈ Finset.range j, c i * B ^ i < B ^ j :=
    sum_pow_lt hB j c (fun i hi => hc i (by omega))
  have hBj_pos : 0 < B ^ j := pow_pos (by omega) j
  have hrew : (∑ i ∈ Finset.range j, c i * B ^ i) + c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      (c j + (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B) * B ^ j := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hBj_pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc j hj)]

private lemma geom_sum_base {B : ℕ} (hB : 2 ≤ B) : ∀ r : ℕ,
    (∑ j ∈ Finset.range r, (B - 1) * B ^ j) = B ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, geom_sum_base hB r]
    have h1 : 1 ≤ B ^ r := Nat.one_le_pow r B (by omega)
    have h3 : 1 ≤ B ^ (r + 1) := Nat.one_le_pow (r + 1) B (by omega)
    zify [h1, show 1 ≤ B by omega, h3]
    rw [pow_succ]; ring

private lemma geom_sum_pow2 (p : ℕ) (hp : 1 ≤ p) : ∀ r : ℕ,
    (∑ k ∈ Finset.range r, 2 ^ (k * p)) * (2 ^ p - 1) = 2 ^ (p * r) - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_pow2 p hp r]
    have h1 : 1 ≤ 2 ^ (p * r) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 2 ^ (p * (r + 1)) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3]
    rw [show p * (r + 1) = p * r + p by ring, pow_add, mul_comm r p]; ring

/-! ## Sieve bitmask specification -/

private def multMask (N p : Nat) : Nat :=
  let m := N / p
  let bp := fastPow2 p
  (fastPow2 (p * (m + 1)) - 1) / (bp - 1) - 1 - bp

private lemma multMask_eq_sum {N p : ℕ} (hp : 2 ≤ p) (hbound : p * (N / p + 1) < 2 ^ 25) :
    multMask N p = ∑ k ∈ Finset.Ico 2 (N / p + 1), 2 ^ (k * p) := by
  unfold multMask
  dsimp only
  have hp_lt : p < 2 ^ 25 := by
    have : 1 ≤ N / p + 1 := Nat.succ_pos _
    nlinarith
  rw [fastPow2_eq hbound, fastPow2_eq hp_lt]
  have hden_pos : 0 < 2 ^ p - 1 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  have hgeom := geom_sum_pow2 p (by omega) (N / p + 1)
  have hdiv : (2 ^ (p * (N / p + 1)) - 1) / (2 ^ p - 1) =
      ∑ k ∈ Finset.range (N / p + 1), 2 ^ (k * p) := by
    rw [← hgeom, Nat.mul_div_cancel _ hden_pos]
  rw [hdiv]
  rcases Nat.eq_zero_or_pos (N / p) with h0 | hpos
  · rw [h0]; simp
  · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
    · rw [← h1]; simp [Finset.sum_range_succ]
    · have hsplit : Finset.range (N / p + 1) = Finset.range 2 ∪ Finset.Ico 2 (N / p + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N / p + 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, pow_zero, one_mul]
      omega

private lemma multMask_testBit {N p n : ℕ} (hp : 2 ≤ p) (hbound : p * (N / p + 1) < 2 ^ 25) :
    (multMask N p).testBit n = true ↔ ∃ k, 2 ≤ k ∧ k ≤ N / p ∧ n = k * p := by
  rw [multMask_eq_sum hp hbound]
  let r := N / p + 1
  let c : ℕ → ℕ := fun j => if 2 ≤ j ∧ j < r then 1 else 0
  have hsum_eq : ∑ k ∈ Finset.Ico 2 r, 2 ^ (k * p) =
      ∑ j ∈ Finset.range (max r (n / p + 1)), c j * (2 ^ p) ^ j := by
    have hsub : Finset.Ico 2 r ⊆ Finset.range (max r (n / p + 1)) := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [c, hj.1, hj.2, and_self, ↓reduceIte, one_mul, ← pow_mul, mul_comm p j]
    · intro j _ hjn
      simp only [Finset.mem_Ico] at hjn
      simp only [c, hjn, ↓reduceIte, zero_mul]
  rw [hsum_eq]
  have hBp : 2 ≤ 2 ^ p := by
    have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : ∀ j < max r (n / p + 1), c j < 2 ^ p := by
    intro j _; dsimp [c]; split_ifs <;> omega
  have hdig := digit_extract hBp (max r (n / p + 1)) c hc (n / p) (by omega)
  -- Express testBit n via chunk n / p and offset n % p
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hn_div : n = (n / p) * p + n % p := (Nat.div_add_mod' n p).symm
  have hmod_lt : n % p < p := Nat.mod_lt n (by omega)
  have hpow_split : 2 ^ n = (2 ^ p) ^ (n / p) * 2 ^ (n % p) := by
    conv_lhs => rw [hn_div]
    rw [pow_add, ← pow_mul, mul_comm p (n / p)]
  rw [hpow_split, ← Nat.div_div_eq_div_mul]
  set Q := (∑ j ∈ Finset.range (max r (n / p + 1)), c j * (2 ^ p) ^ j) / (2 ^ p) ^ (n / p)
  have hQ_mod : Q % 2 ^ p = c (n / p) := hdig
  have hQ_split : Q = (Q / 2 ^ p) * 2 ^ p + c (n / p) := by
    rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ p)).symm
  have hdiv2 : Q / 2 ^ (n % p) = (Q / 2 ^ p) * 2 ^ (p - n % p) + c (n / p) / 2 ^ (n % p) := by
    conv_lhs => rw [hQ_split]
    have h2p : 2 ^ p = 2 ^ (p - n % p) * 2 ^ (n % p) := by
      rw [← pow_add]; congr 1; omega
    have hrew : (Q / 2 ^ p) * 2 ^ p + c (n / p) =
        2 ^ (n % p) * ((Q / 2 ^ p) * 2 ^ (p - n % p)) + c (n / p) := by
      rw [h2p]; ring
    rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
  rw [hdiv2]
  have h2even : 2 ∣ 2 ^ (p - n % p) := dvd_pow_self 2 (by omega)
  have hmod2 : ((Q / 2 ^ p) * 2 ^ (p - n % p) + c (n / p) / 2 ^ (n % p)) % 2 =
      (c (n / p) / 2 ^ (n % p)) % 2 := by
    obtain ⟨t, ht⟩ := h2even
    rw [ht, show (Q / 2 ^ p) * (2 * t) = 2 * ((Q / 2 ^ p) * t) by ring, Nat.mul_add_mod]
  rw [hmod2]
  simp only [decide_eq_true_eq]
  constructor
  · intro h1
    by_cases hrem : n % p = 0
    · rw [hrem, pow_zero, Nat.div_one] at h1
      dsimp [c] at h1
      split_ifs at h1 with hc_cond
      · exact ⟨n / p, hc_cond.1, by omega, by omega⟩
    · have hge2 : 2 ≤ 2 ^ (n % p) := by
        have : 2 ^ 1 ≤ 2 ^ (n % p) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hcle : c (n / p) ≤ 1 := by dsimp [c]; split_ifs <;> omega
      have hdz : c (n / p) / 2 ^ (n % p) = 0 := Nat.div_eq_of_lt (by omega)
      omega
  · rintro ⟨k, hk2, hkle, rfl⟩
    have hdiv_k : k * p / p = k := Nat.mul_div_cancel k (by omega)
    have hmod_k : k * p % p = 0 := Nat.mul_mod_left k p
    rw [hdiv_k, hmod_k, pow_zero, Nat.div_one]
    dsimp [c]
    have : 2 ≤ k ∧ k < r := ⟨hk2, by omega⟩
    simp [this]

private def buildCompMask (N : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => buildCompMask N ps (acc ||| multMask N p)

private lemma buildCompMask_testBit (N : ℕ) : ∀ (ps : List ℕ) (acc n : ℕ),
    (buildCompMask N ps acc).testBit n =
      (acc.testBit n || ps.any (fun p => (multMask N p).testBit n))
  | [], acc, n => by simp [buildCompMask]
  | p :: ps, acc, n => by
    simp only [buildCompMask, buildCompMask_testBit, Nat.testBit_or, List.any_cons, Bool.or_assoc]

private def primeMaskWith (N : Nat) (ps : List Nat) : Nat :=
  let full := fastPow2 (N + 1) - 4
  let comp := buildCompMask N ps 0
  full &&& (full ^^^ comp)

private lemma full_testBit {N n : ℕ} (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25) :
    (fastPow2 (N + 1) - 4).testBit n = decide (2 ≤ n ∧ n ≤ N) := by
  rw [fastPow2_eq hN25]
  have hsum : 2 ^ (N + 1) - 4 = ∑ j ∈ Finset.range (max (N + 1) (n + 1)),
      (if 2 ≤ j ∧ j ≤ N then 1 else 0) * 2 ^ j := by
    have hsub : Finset.Ico 2 (N + 1) ⊆ Finset.range (max (N + 1) (n + 1)) := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    have h1 : ∑ j ∈ Finset.range (max (N + 1) (n + 1)),
        (if 2 ≤ j ∧ j ≤ N then 1 else 0) * 2 ^ j =
        ∑ j ∈ Finset.Ico 2 (N + 1), 2 ^ j := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro j hj
        simp only [Finset.mem_Ico] at hj
        have : 2 ≤ j ∧ j ≤ N := by omega
        simp [this]
      · intro j _ hjn
        simp only [Finset.mem_Ico] at hjn
        have : ¬ (2 ≤ j ∧ j ≤ N) := by omega
        simp [this]
    rw [h1]
    have hgeom := geom_sum_base (B := 2) (by omega) (N + 1)
    simp only [Nat.reduceSub, one_mul] at hgeom
    have hsplit : Finset.range (N + 1) = Finset.range 2 ∪ Finset.Ico 2 (N + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj] at hgeom
    simp [Finset.sum_range_succ] at hgeom
    omega
  rw [hsum, Nat.testBit_eq_decide_div_mod_eq]
  have hdig := digit_extract (B := 2) (by omega) (max (N + 1) (n + 1))
    (fun j => if 2 ≤ j ∧ j ≤ N then 1 else 0)
    (fun j _ => by split_ifs <;> omega) n (by omega)
  rw [hdig]
  split_ifs with h <;> simp [h]

private lemma primeMaskWith_testBit {N : ℕ} {ps : List ℕ}
    (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25)
    (hps_ge : ∀ p ∈ ps, 2 ≤ p ∧ p * (N / p + 1) < 2 ^ 25)
    (hps_cover : ∀ q : ℕ, q.Prime → q * q ≤ N → q ∈ ps)
    {n : ℕ} (hn : n ≤ N) :
    (primeMaskWith N ps).testBit n = true ↔ n.Prime := by
  unfold primeMaskWith
  rw [Nat.testBit_and, Nat.testBit_xor, full_testBit hN hN25, buildCompMask_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hn2 : 2 ≤ n
  · have hdec : decide (2 ≤ n ∧ n ≤ N) = true := decide_eq_true ⟨hn2, hn⟩
    rw [hdec]
    simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro hno
      by_contra hnp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_mem : n.minFac ∈ ps := hps_cover n.minFac hmf_p (hmf_sq.trans hn)
      have hmf_ge2 : 2 ≤ n.minFac := hmf_p.two_le
      have hmf_bnd := (hps_ge n.minFac hmf_mem).2
      have htb : (multMask N n.minFac).testBit n = true :=
        (multMask_testBit (n := n) hmf_ge2 hmf_bnd).mpr ⟨n / n.minFac, ?_, ?_, ?_⟩
      · have := hno n.minFac hmf_mem
        rw [htb] at this; exact this rfl
      · have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ hmf_ge2
        have : n.minFac * 2 ≤ n := this.trans hmf_sq
        exact (Nat.le_div_iff_mul_le hmf_p.pos).mpr (by linarith)
      · exact Nat.div_le_div_right hn
      · exact (Nat.div_mul_cancel hmf_dvd).symm
    · intro hp q hq
      have hq_info := hps_ge q hq
      intro htb
      obtain ⟨k, hk2, _, hnk⟩ := (multMask_testBit hq_info.1 hq_info.2).mp htb
      have hqdvd : q ∣ n := ⟨k, by linarith⟩
      rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | hself
      · omega
      · nlinarith
  · have hdec : decide (2 ≤ n ∧ n ≤ N) = false := decide_eq_false (by omega)
    rw [hdec]
    simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega

/-! ## SWAR popcount specification -/

private def swarStep (allOnes : Nat) (k : Nat) (x : Nat) : Nat :=
  let w := fastPow2 k
  let mask := allOnes / (fastPow2 w + 1)
  (x &&& mask) + ((x >>> w) &&& mask)

private def swarLoop (allOnes : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, k, x => swarLoop allOnes fuel (k + 1) (swarStep allOnes k x)

private def swarPopcount (d : Nat) (x : Nat) : Nat :=
  let allOnes := fastPow2 (fastPow2 d) - 1
  swarLoop allOnes d 0 x

private def bitCount (x lo len : ℕ) : ℕ :=
  #{i ∈ Finset.Ico lo (lo + len) | x.testBit i = true}

private lemma bitCount_le (x lo len : ℕ) : bitCount x lo len ≤ len := by
  calc bitCount x lo len ≤ (Finset.Ico lo (lo + len)).card := Finset.card_filter_le _ _
    _ = len := by rw [Nat.card_Ico]; omega

private lemma bitCount_add (x lo a b : ℕ) :
    bitCount x lo (a + b) = bitCount x lo a + bitCount x (lo + a) b := by
  unfold bitCount
  have hsplit : Finset.Ico lo (lo + (a + b)) = Finset.Ico lo (lo + a) ∪ Finset.Ico (lo + a) (lo + a + b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico lo (lo + a)) (Finset.Ico (lo + a) (lo + a + b)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]

private lemma swarMask_eq {d k : ℕ} (hk : k < d) (_hd : 2 ^ d < 2 ^ 25) :
    (2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)), (2 ^ (2 ^ k) - 1) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have hw1 : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hgeom := geom_sum_base hB m
  have hpow_m : (2 ^ (2 * w)) ^ m = 2 ^ (2 ^ d) := by
    rw [← pow_mul, hdim]
  rw [hpow_m] at hgeom
  have hmul : (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 * w)) ^ j) * (2 ^ w + 1) =
      2 ^ (2 ^ d) - 1 := by
    rw [Finset.sum_mul, ← hgeom]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]
    rw [show 2 * w = w + w by ring, pow_add]; ring
  have hden_pos : 0 < 2 ^ w + 1 := by positivity
  rw [h2w, ← hmul, Nat.mul_div_cancel _ hden_pos]

private lemma land_swarMask_eq {d k x : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    x &&& ((2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1)) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)),
        ((x / 2 ^ (2 * j * 2 ^ k)) % 2 ^ (2 ^ k)) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hw_pos : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmask := swarMask_eq hk hd
  -- Prove equality by extensionality on testBit!
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask]
  by_cases hi : i < 2 ^ d
  · set q := i / (2 * w)
    set r := i % (2 * w)
    have hq_lt : q < m := by
      have : i < m * (2 * w) := by linarith
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    have hr_lt : r < 2 * w := Nat.mod_lt i (by omega)
    have hi_eq : i = q * (2 * w) + r := (Nat.div_add_mod' i (2 * w)).symm
    have hB : 2 ≤ 2 ^ (2 * w) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- Helper: testBit i of ∑ j < m, f j * (2^(2w))^j = (f q).testBit r!
    have hsum_tb : ∀ (f : ℕ → ℕ), (∀ j < m, f j < 2 ^ (2 * w)) →
        (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j).testBit i = (f q).testBit r := by
      intro f hf
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_i : 2 ^ i = (2 ^ (2 * w)) ^ q * 2 ^ r := by
        conv_lhs => rw [hi_eq]
        rw [pow_add, ← pow_mul, mul_comm (2 * w) q]
      rw [hpow_i, ← Nat.div_div_eq_div_mul]
      set Q := (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j) / (2 ^ (2 * w)) ^ q
      have hQ_mod : Q % 2 ^ (2 * w) = f q := digit_extract hB m f hf q hq_lt
      have hQ_split : Q = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q := by
        rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ (2 * w))).symm
      have hdiv2 : Q / 2 ^ r = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r) + f q / 2 ^ r := by
        conv_lhs => rw [hQ_split]
        have h2p : 2 ^ (2 * w) = 2 ^ (2 * w - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
        have hrew : (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q =
            2 ^ r * ((Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r)) + f q := by rw [h2p]; ring
        rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
      rw [hdiv2]
      obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (2 * w - r) := dvd_pow_self 2 (by omega)
      rw [ht, show (Q / 2 ^ (2 * w)) * (2 * t) = 2 * ((Q / 2 ^ (2 * w)) * t) by ring, Nat.mul_add_mod]
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [h2w]
    rw [hsum_tb (fun _ => 2 ^ w - 1) (fun _ _ => by omega)]
    rw [hsum_tb (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w) (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)]
    -- Now compare LHS: x.testBit i && (2^w - 1).testBit r  vs  RHS: ((x / 2^(2*q*w)) % 2^w).testBit r
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hrw : r < w
    · simp only [hrw, decide_true, Bool.and_true, Nat.testBit_mod_two_pow, Bool.true_and,
                 Nat.testBit_div_two_pow]
      congr 1; rw [hi_eq]; ring
    · simp only [hrw, decide_false, Bool.and_false, Nat.testBit_mod_two_pow, Bool.false_and]
  · -- i >= 2^d: both sides are < 2^(2^d), so testBit i = false!
    have hge : 2 ^ d ≤ i := by omega
    have hlhs_lt : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) < 2 ^ (2 ^ d) := by
      have : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) ≤ x :=
        Nat.and_le_left
      omega
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hrhs_lt : ∑ j ∈ Finset.range m,
        ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j < 2 ^ (2 ^ d) := by
      rw [h2w]
      have hB : 2 ≤ 2 ^ (2 * w) := by
        have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hs := sum_pow_lt hB m (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w)
        (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)
      rwa [← pow_mul, hdim] at hs
    rw [← Nat.testBit_and]
    have h1 : (x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlhs_lt (Nat.pow_le_pow_right (by omega) hge))
    have h2 : (∑ j ∈ Finset.range m, ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by omega) hge))
    rw [h1, h2]



private lemma swarStep_spec {d k orig cur : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25)
    (hcur_lt : cur < 2 ^ (2 ^ d))
    (hinv : ∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) :
    let nxt := swarStep (2 ^ (2 ^ d) - 1) k cur
    nxt < 2 ^ (2 ^ d) ∧
    ∀ j < 2 ^ (d - (k + 1)),
      (nxt / 2 ^ (j * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) = bitCount orig (j * 2 ^ (k + 1)) (2 ^ (k + 1)) := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hk25 : k < 2 ^ 25 := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega)
  have hw25 : w < 2 ^ 25 := by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hshr_lt : cur >>> w < 2 ^ (2 ^ d) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hcur_lt
  have hstep_eq : swarStep (2 ^ (2 ^ d) - 1) k cur =
      ∑ j ∈ Finset.range m,
        (bitCount orig (j * (2 * w)) (2 * w)) * (2 ^ (2 * w)) ^ j := by
    unfold swarStep
    dsimp only
    rw [fastPow2_eq hk25, fastPow2_eq hw25]
    rw [land_swarMask_eq hk hd hcur_lt, land_swarMask_eq hk hd hshr_lt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : 2 * j < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have hj2 : 2 * j + 1 < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have ha := hinv (2 * j) hj1
    have hb := hinv (2 * j + 1) hj2
    have hshr_div : (cur >>> w) / 2 ^ (2 * j * w) = cur / 2 ^ ((2 * j + 1) * w) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hshr_div, ha, hb, ← add_mul, h2w]
    congr 1
    have hlo : j * (2 * w) = 2 * j * w := by ring
    have hlo2 : 2 * j * w + w = (2 * j + 1) * w := by ring
    rw [hlo, show 2 * w = w + w by ring, bitCount_add, hlo2]
  have hlt_coeff : ∀ j < m, bitCount orig (j * (2 * w)) (2 * w) < 2 ^ (2 * w) := by
    intro j _
    calc bitCount orig (j * (2 * w)) (2 * w) ≤ 2 * w := bitCount_le _ _ _
      _ < 2 ^ (2 * w) := Nat.lt_two_pow_self
  dsimp only
  rw [hstep_eq]
  constructor
  · have hs := sum_pow_lt hB m (fun j => bitCount orig (j * (2 * w)) (2 * w)) hlt_coeff
    rwa [← pow_mul, hdim] at hs
  · intro j hj
    have hjm : j < m := by
      dsimp [m]; convert hj using 2; omega
    have hpow_j : 2 ^ (j * (2 * w)) = (2 ^ (2 * w)) ^ j := by
      rw [← pow_mul, mul_comm (2 * w) j]
    rw [h2w, hpow_j]
    exact digit_extract hB m (fun i => bitCount orig (i * (2 * w)) (2 * w)) hlt_coeff j hjm

private lemma swarLoop_spec (d : ℕ) (hd : 2 ^ d < 2 ^ 25) (orig : ℕ) :
    ∀ fuel k cur, fuel + k = d →
    cur < 2 ^ (2 ^ d) →
    (∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) →
    swarLoop (2 ^ (2 ^ d) - 1) fuel k cur = bitCount orig 0 (2 ^ d)
  | 0, k, cur, hkd, hcur_lt, hinv => by
    have hk : k = d := by omega
    subst hk
    simp only [swarLoop]
    have h0 := hinv 0 (by simp)
    simp only [zero_mul, pow_zero, Nat.div_one] at h0
    rwa [Nat.mod_eq_of_lt hcur_lt] at h0
  | fuel + 1, k, cur, hkd, hcur_lt, hinv => by
    simp only [swarLoop]
    have hk : k < d := by omega
    obtain ⟨hnxt_lt, hnxt_inv⟩ := swarStep_spec hk hd hcur_lt hinv
    exact swarLoop_spec d hd orig fuel (k + 1) _ (by omega) hnxt_lt hnxt_inv

private lemma swarPopcount_eq {d x : ℕ} (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    swarPopcount d x = bitCount x 0 (2 ^ d) := by
  unfold swarPopcount
  have hd25 : d < 2 ^ 25 := lt_of_lt_of_le Nat.lt_two_pow_self hd.le
  rw [fastPow2_eq hd25, fastPow2_eq hd]
  apply swarLoop_spec d hd x d 0 x (by omega) hx
  intro j _
  have hIco : Finset.Ico j (j + 1) = {j} := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  simp only [pow_zero, mul_one, pow_one, bitCount, hIco]
  by_cases htb : x.testBit j = true
  · have hmod : (x / 2 ^ j) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; exact htb
    rw [hmod, Finset.filter_singleton, if_pos htb, Finset.card_singleton]
  · have hmod : (x / 2 ^ j) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
      omega
    rw [hmod, Finset.filter_singleton, if_neg htb, Finset.card_empty]

private lemma swarPopcount_slice_eq {d pm A B : ℕ}
    (hd : 2 ^ d < 2 ^ 25) (hAB : B - A ≤ 2 ^ d) :
    swarPopcount d ((pm >>> (A + 1)) &&& (fastPow2 (B - A) - 1)) =
      #{i ∈ Finset.Ioc A B | pm.testBit i = true} := by
  have hBA25 : B - A < 2 ^ 25 := by omega
  rw [fastPow2_eq hBA25]
  set s := (pm >>> (A + 1)) &&& (2 ^ (B - A) - 1)
  have hs_lt : s < 2 ^ (2 ^ d) := by
    have h1 : s ≤ 2 ^ (B - A) - 1 := Nat.and_le_right
    have h2 : 2 ^ (B - A) ≤ 2 ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) hAB
    have h3 : 1 ≤ 2 ^ (B - A) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [swarPopcount_eq hd hs_lt]
  unfold bitCount
  rw [zero_add]
  refine Finset.card_bij (fun j _ => A + 1 + j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
    dsimp [s] at hj
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨⟨by omega, by omega⟩, hj.2.1⟩
  · intro a _ b _ hab; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hi
    refine ⟨i - (A + 1), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    dsimp [s]
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    have h1 : A + 1 + (i - (A + 1)) = i := by omega
    have h2 : i - (A + 1) < B - A := by omega
    simp [h1, h2, hi.2]

private lemma piFastD_eq_primeCounting {d N B : ℕ} {ps : List ℕ}
    (hd : 2 ^ d < 2 ^ 25) (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25)
    (hBN : B ≤ N) (hB_pow : B + 1 ≤ 2 ^ d)
    (hps_ge : ∀ p ∈ ps, 2 ≤ p ∧ p * (N / p + 1) < 2 ^ 25)
    (hps_cover : ∀ q : ℕ, q.Prime → q * q ≤ N → q ∈ ps) :
    swarPopcount d ((primeMaskWith N ps) &&& (fastPow2 (B + 1) - 1)) = Nat.primeCounting B := by
  have hB25 : B + 1 < 2 ^ 25 := by omega
  rw [fastPow2_eq hB25]
  set s := primeMaskWith N ps &&& (2 ^ (B + 1) - 1)
  have hs_lt : s < 2 ^ (2 ^ d) := by
    have h1 : s ≤ 2 ^ (B + 1) - 1 := Nat.and_le_right
    have h2 : 2 ^ (B + 1) ≤ 2 ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) hB_pow
    have h3 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [swarPopcount_eq hd hs_lt, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  unfold bitCount
  rw [zero_add]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, zero_le, true_and]
  dsimp [s]
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, htb, hilt⟩
    exact ⟨hilt, (primeMaskWith_testBit hN hN25 hps_ge hps_cover (by omega)).mp htb⟩
  · rintro ⟨hilt, hp⟩
    exact ⟨by omega, (primeMaskWith_testBit hN hN25 hps_ge hps_cover (by omega)).mpr hp, hilt⟩

private def primes1021 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

private def isComp31 (q : ℕ) : Bool :=
  decide (q < 2) ||
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun p => decide (p < q) && decide (q % p = 0))

private lemma not_prime_of_isComp31 {q : ℕ} (h : isComp31 q = true) : ¬ q.Prime := by
  intro hp
  unfold isComp31 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with hlt | ⟨p, hpmem, hlt, hmod⟩
  · have := hp.two_le; omega
  · have hp2 : 2 ≤ p := by
      have h : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), 2 ≤ x := by decide
      exact h p hpmem
    have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private def checkCovSweep : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, q, [] => isComp31 q && checkCovSweep fuel (q + 1) []
  | fuel + 1, q, p :: ps =>
    if q == p then checkCovSweep fuel (q + 1) ps
    else isComp31 q && checkCovSweep fuel (q + 1) (p :: ps)

private lemma checkCovSweep_sound : ∀ (fuel q : ℕ) (ps : List ℕ),
    checkCovSweep fuel q ps = true →
    ∀ x, q ≤ x → x < q + fuel → x.Prime → x ∈ ps
  | 0, _, _, _, x, h1, h2, _ => by omega
  | fuel + 1, q, [], hchk, x, h1, h2, hxp => by
    unfold checkCovSweep at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hxq : x = q
    · subst hxq; exact absurd hxp (not_prime_of_isComp31 hchk.1)
    · exact checkCovSweep_sound fuel (q + 1) [] hchk.2 x (by omega) (by omega) hxp
  | fuel + 1, q, p :: ps, hchk, x, h1, h2, hxp => by
    unfold checkCovSweep at hchk
    by_cases hqp : (q == p) = true
    · rw [if_pos hqp] at hchk
      have heq : q = p := beq_iff_eq.mp hqp
      by_cases hxq : x = q
      · subst hxq; rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (checkCovSweep_sound fuel (q + 1) ps hchk x (by omega) (by omega) hxp)
    · rw [if_neg hqp] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hxq : x = q
      · subst hxq; exact absurd hxp (not_prime_of_isComp31 hchk.1)
      · exact checkCovSweep_sound fuel (q + 1) (p :: ps) hchk.2 x (by omega) (by omega) hxp


set_option maxRecDepth 8192 in
private lemma primes1021_ge : ∀ p ∈ primes1021, 2 ≤ p ∧ p * (1000000 / p + 1) < 2 ^ 25 := by decide

set_option maxRecDepth 8192 in
private lemma primes1021_cov : ∀ q < 1022, q.Prime → q ∈ primes1021 := by
  have h : checkCovSweep 1022 0 primes1021 = true := by decide
  intro q hq hp
  exact checkCovSweep_sound 1022 0 primes1021 h q (Nat.zero_le _) (by omega) hp

private lemma pm1M_piFastD {d B : ℕ} (hd : 2 ^ d < 2 ^ 25) (hBN : B ≤ 1000000) (hBd : B + 1 ≤ 2 ^ d) :
    swarPopcount d ((primeMaskWith 1000000 primes1021) &&& (fastPow2 (B + 1) - 1)) =
      Nat.primeCounting B := by
  have hcov : ∀ q : ℕ, q.Prime → q * q ≤ 1000000 → q ∈ primes1021 := fun q hqp hqsq =>
    primes1021_cov q (by nlinarith) hqp
  exact piFastD_eq_primeCounting hd (by omega) (by norm_num) hBN hBd primes1021_ge hcov


theorem pc1000 : Nat.primeCounting 1000 = 168 := by
  rw [← pm1M_piFastD (d := 20) (B := 1000) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem pc10000 : Nat.primeCounting 10000 = 1229 := by
  rw [← pm1M_piFastD (d := 20) (B := 10000) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem pc100000 : Nat.primeCounting 100000 = 9592 := by
  rw [← pm1M_piFastD (d := 20) (B := 100000) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem pc1000000 : Nat.primeCounting 1000000 = 78498 := by
  rw [← pm1M_piFastD (d := 20) (B := 1000000) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

end OMA.A111499H1

theorem OMA.solution : OMA.R_oeis_a111499_R1.H1 :=
  ⟨OMA.A111499H1.pc1000, OMA.A111499H1.pc10000, OMA.A111499H1.pc100000, OMA.A111499H1.pc1000000⟩
