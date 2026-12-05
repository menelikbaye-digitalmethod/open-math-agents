import OMAReductions.R_oeis_a335360_R1_H2_R1
import Mathlib

/-!
# Finite exceptions in the Goldbach doubling comparison

Evaluating the odd-prime indicator polynomial at 2^14 packs its coefficients
into disjoint digit positions. On squaring, no coefficient reaches the base.
The digit at each even index counts ordered odd-prime representations. Adding
the diagonal correction recovers twice the unordered count in the statement.
A balanced finite check verifies the five exceptions below 2048 in the kernel.
-/

open scoped BigOperators

namespace GoldPack

private theorem get_packed_digit (B : ℕ) (hB : 0 < B) (m n : ℕ) (c : ℕ → ℕ)
    (hBound : ∀ k, c k < B) (hSupport : ∀ k, m ≤ k → c k = 0) :
    ((∑ k ∈ Finset.range m, c k * B ^ k) / B ^ n) % B = c n := by
  induction m generalizing n c with
  | zero =>
    simp [hSupport n (Nat.zero_le n)]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hsum : (∑ k ∈ Finset.range m, c (k + 1) * B ^ (k + 1)) =
        B * (∑ k ∈ Finset.range m, c (k + 1) * B ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ', mul_left_comm]
    rw [hsum]
    rw [add_comm]
    cases n with
    | zero =>
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hBound 0)]
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hBound 0), zero_add]
      exact ih n (fun k => c (k + 1)) (fun k => hBound (k + 1))
        (fun k hk => hSupport (k + 1) (Nat.succ_le_succ hk))

/-- The digit at position `n` of the square counts ordered pairs in `S` summing to `n`. -/
theorem square_digit (S : Finset ℕ) (B M n : ℕ) (hB : S.card < B)
    (hS : S ⊆ Finset.range M) :
    ((∑ k ∈ S, B ^ k) * (∑ k ∈ S, B ^ k) / B ^ n) % B =
      ((S ×ˢ S).filter fun ij => ij.1 + ij.2 = n).card := by
  let c (k : ℕ) := ((S ×ˢ S).filter fun ij => ij.1 + ij.2 = k).card
  have hmem (ij : ℕ × ℕ) (hij : ij ∈ S ×ˢ S) :
      ij.1 + ij.2 ∈ Finset.range (M + M) := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact Finset.mem_range.mpr (Nat.add_lt_add (Finset.mem_range.mp (hS hi))
      (Finset.mem_range.mp (hS hj)))
  have hBound (k : ℕ) : c k < B := by
    refine lt_of_le_of_lt (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) hB
    · intro ij hij
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
    · intro ij hij uv huv h
      have h₁ := (Finset.mem_filter.mp hij).2
      have h₂ := (Finset.mem_filter.mp huv).2
      exact Prod.ext h (by omega)
  have hSupport (k : ℕ) (hk : M + M ≤ k) : c k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ij hij
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hij
    exact (Nat.not_lt_of_ge hk) (he ▸ Finset.mem_range.mp (hmem ij hp))
  have hExpand : (∑ k ∈ S, B ^ k) * (∑ k ∈ S, B ^ k) =
      ∑ k ∈ Finset.range (M + M), c k * B ^ k := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← pow_add]
    rw [← Finset.sum_product S S (fun ij => B ^ (ij.1 + ij.2))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ => ij.1 + ij.2) hmem]
    congr 1
    ext k
    calc
      (∑ ij ∈ (S ×ˢ S).filter (fun ij => ij.1 + ij.2 = k), B ^ (ij.1 + ij.2)) =
          ∑ _ij ∈ (S ×ˢ S).filter (fun ij => ij.1 + ij.2 = k), B ^ k := by
        apply Finset.sum_congr rfl
        intro ij hij
        rw [(Finset.mem_filter.mp hij).2]
      _ = c k * B ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
  rw [hExpand]
  exact get_packed_digit B (Nat.zero_lt_of_lt hB) (M + M) n c hBound hSupport

end GoldPack

namespace GoldOrder

open Finset
open OMA.S_oeis_a335360 (G)

def S (M : ℕ) : Finset ℕ :=
  (range M).filter (fun p => p.Prime ∧ p ≠ 2)

def pairs (M n : ℕ) : Finset (ℕ × ℕ) :=
  ((S M) ×ˢ (S M)).filter (fun pq => pq.1 + pq.2 = n)

def C (M n : ℕ) : ℕ := (pairs M n).card

def diagonal (n : ℕ) : ℕ :=
  if n = 2 * (n / 2) ∧ (n / 2).Prime ∧ n / 2 ≠ 2 then 1 else 0

theorem two_mul_G (M n : ℕ) (hn : n < M) :
    2 * G n = C M n + diagonal n := by
  classical
  let P := pairs M n
  let A := P.filter (fun pq => pq.1 ≤ pq.2)
  let B := P.filter (fun pq => pq.2 ≤ pq.1)
  have memP (pq : ℕ × ℕ) : pq ∈ P ↔
      (pq.1 < M ∧ pq.1.Prime ∧ pq.1 ≠ 2) ∧
      (pq.2 < M ∧ pq.2.Prime ∧ pq.2 ≠ 2) ∧ pq.1 + pq.2 = n := by
    simp [P, pairs, S, and_assoc]
  have hA : G n = A.card := by
    unfold G
    apply Finset.card_bij (fun p _ => (p, n - p))
    · intro p hp
      obtain ⟨hp, hp', h2, hq', hq2, hpq⟩ := by
        simpa only [mem_filter, mem_range] using hp
      rw [show (p, n - p) ∈ A ↔ (p, n - p) ∈ P ∧ p ≤ n - p by simp [A]]
      exact ⟨(memP _).2 ⟨⟨by omega, hp', h2⟩, ⟨by omega, hq', hq2⟩, by omega⟩, hpq⟩
    · intro p _ q _ h
      exact congrArg Prod.fst h
    · rintro ⟨p, q⟩ hpq
      change (p, q) ∈ P.filter (fun pq => pq.1 ≤ pq.2) at hpq
      obtain ⟨hpq, hle⟩ := mem_filter.mp hpq
      obtain ⟨⟨_, hp, hp2⟩, ⟨_, hq, hq2⟩, hsum⟩ := (memP _).1 hpq
      change p + q = n at hsum
      have hsub : n - p = q := by omega
      refine ⟨p, ?_, by simp [hsub]⟩
      simp only [mem_filter, mem_range, hsub]
      exact ⟨by omega, hp, hp2, hq, hq2, hle⟩
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun pq _ => pq.swap)
    · intro pq hpq
      obtain ⟨hpq, hle⟩ := mem_filter.mp hpq
      obtain ⟨hp, hq, hsum⟩ := (memP _).1 hpq
      exact mem_filter.mpr ⟨(memP _).2 ⟨hq, hp, by simpa [add_comm] using hsum⟩, hle⟩
    · intro x _ y _ h
      exact Prod.swap_injective h
    · intro pq hpq
      obtain ⟨hpq, hle⟩ := mem_filter.mp hpq
      obtain ⟨hp, hq, hsum⟩ := (memP _).1 hpq
      exact ⟨pq.swap, mem_filter.mpr
        ⟨(memP _).2 ⟨hq, hp, by simpa [add_comm] using hsum⟩, hle⟩, Prod.swap_swap _⟩
  have hU : A ∪ B = P := by
    ext pq
    simp only [A, B, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_total pq.1 pq.2).elim (fun hle => Or.inl ⟨h, hle⟩) (fun hge => Or.inr ⟨h, hge⟩)⟩
  have hI : A ∩ B = if n = 2 * (n / 2) ∧ (n / 2).Prime ∧ n / 2 ≠ 2
      then {(n / 2, n / 2)} else ∅ := by
    ext ⟨p, q⟩
    simp only [A, B, mem_inter, mem_filter, memP]
    split
    · rename_i h
      simp only [mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, hsum⟩, hle⟩, _, hge⟩
        omega
      · rintro ⟨rfl, rfl⟩
        have hmem : n / 2 < M ∧ (n / 2).Prime ∧ n / 2 ≠ 2 := ⟨by omega, h.2⟩
        have hsum : n / 2 + n / 2 = n := by omega
        exact ⟨⟨⟨hmem, hmem, hsum⟩, le_rfl⟩, ⟨⟨hmem, hmem, hsum⟩, le_rfl⟩⟩
    · rename_i h
      simp only [notMem_empty, iff_false]
      rintro ⟨⟨⟨⟨_, hp, h2⟩, _, hsum⟩, hle⟩, _, hge⟩
      have heq : p = n / 2 := by omega
      exact h ⟨by omega, heq ▸ hp, heq ▸ h2⟩
  have hD : (A ∩ B).card = diagonal n := by
    rw [hI]
    unfold diagonal
    split <;> simp
  have hcard := Finset.card_union_add_card_inter A B
  rw [hU, hD, ← hAB, ← hA] at hcard
  change C M n + diagonal n = G n + G n at hcard
  omega

theorem G_le_iff (M m : ℕ) (hm : 2 ≤ m) (hM : 4 * m < M) :
    G (2 * m) ≤ G (4 * m) ↔ C M (2 * m) + (if m.Prime ∧ m ≠ 2 then 1 else 0) ≤ C M (4 * m) := by
  have h2 := two_mul_G M (2 * m) (by omega)
  have h4 := two_mul_G M (4 * m) hM
  have hD₂ : diagonal (2 * m) = (if m.Prime ∧ m ≠ 2 then 1 else 0) := by
    have hhalf : 2 * m / 2 = m := by omega
    simp [diagonal, hhalf]
  have hD₄ : diagonal (4 * m) = 0 := by
    have hhalf : 4 * m / 2 = 2 * m := by omega
    have hnot : ¬ (2 * m).Prime := by
      intro hp
      have hdvd : 2 ∣ 2 * m := dvd_mul_right 2 m
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    simp [diagonal, hhalf, hnot]
  rw [hD₂] at h2
  rw [hD₄, Nat.add_zero] at h4
  omega

end GoldOrder

open scoped BigOperators
namespace GoldEval

def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => n % d != 0 && trial n k (d+1)

theorem trial_spec (n k d : ℕ) :
    trial n k d = true ↔ ∀ e, d ≤ e → e < d+k → ¬ e ∣ n := by
  induction k generalizing d with
  | zero =>
    simp only [trial, true_iff]
    omega
  | succ k ih =>
    rw [trial, Bool.and_eq_true, ih]
    simp only [bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro ⟨ht, h⟩ e he hu
      by_cases he' : e = d
      · simpa [he'] using ht
      · exact h e (by omega) (by omega)
    · intro h
      exact ⟨h _ (by omega) (by omega), fun e he hu => h e (by omega) (by omega)⟩
def oddPrime (n : ℕ) : Bool :=
  (n > 2) && (n % 2 != 0) && trial n (n.sqrt - 1) 2

theorem oddPrime_spec (n : ℕ) : oddPrime n = true ↔ Nat.Prime n ∧ n ≠ 2 := by
  simp only [oddPrime, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, trial_spec]
  constructor
  · rintro ⟨⟨hn, _⟩, h⟩
    refine ⟨?_, by omega⟩
    by_contra hp
    let d := n.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdvd : d ∣ n := Nat.minFac_dvd n
    have hle := Nat.minFac_le_div (by omega : 0 < n) hp
    have hs : d ≤ n.sqrt := by
      apply Nat.le_sqrt.mpr
      calc
        d * d ≤ d * (n / d) := Nat.mul_le_mul_left d hle
        _ = n := Nat.mul_div_cancel' hdvd
    exact h d hd.two_le (by omega) hdvd
  · rintro ⟨hp, hn⟩
    have ht := hp.two_le
    have hs : n.sqrt < n := Nat.sqrt_lt_self (by omega)
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · intro hdvd
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hdvd) with h | h <;> omega
    · intro d hd hlt hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
def maskBlock (B M : ℕ) : ℕ → ℕ → ℕ
  | 0, start => if start < M && oddPrime start then 1 else 0
  | depth + 1, start =>
    maskBlock B M depth start +
      B ^ (2 ^ depth) * maskBlock B M depth (start + 2 ^ depth)

theorem maskBlock_eq (B M depth start : ℕ) :
    maskBlock B M depth start =
      ∑ i ∈ Finset.range (2 ^ depth),
        if start + i < M ∧ Nat.Prime (start + i) ∧ start + i ≠ 2 then B ^ i else 0 := by
  induction depth generalizing start with
  | zero =>
    simp only [maskBlock, pow_zero, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
    simp [Bool.and_eq_true, oddPrime_spec]
  | succ depth ih =>
    rw [maskBlock, ih, ih, pow_succ', two_mul, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_assoc, pow_add]
    split <;> simp_all

def mask (bits M : ℕ) : ℕ :=
  maskBlock (2 ^ bits) M (M.log2 + 1) 0

theorem mask_eq (bits M : ℕ) :
    mask bits M = ∑ p ∈ (Finset.range M).filter (fun p => Nat.Prime p ∧ p ≠ 2), (2 ^ bits) ^ p := by
  rw [mask, maskBlock_eq]
  simp only [Nat.zero_add]
  have hM : M ≤ 2 ^ (M.log2 + 1) := (Nat.lt_log2_self).le
  rw [Finset.sum_filter]
  symm
  calc
    _ = ∑ x ∈ Finset.range M, if x < M ∧ Nat.Prime x ∧ x ≠ 2 then (2 ^ bits) ^ x else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hM)
      intro i _ hi
      have hn : ¬ i < M := fun h => hi (Finset.mem_range.mpr h)
      simp [hn]




def digit (B x k : ℕ) : ℕ := x / B ^ k % B

theorem digit_low {B x k n : ℕ} (h : k < n) :
    digit B (x % B ^ n) k = digit B x k := by
  unfold digit
  have he : n = k + (n - k) := by omega
  rw [show B ^ n = B ^ k * B ^ (n-k) by nth_rw 1 [he]; rw [pow_add]]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self B (by omega)

theorem digit_high (B x k n : ℕ) :
    digit B (x / B ^ n) k = digit B x (n+k) := by
  simp only [digit, Nat.div_div_eq_div_mul, pow_add]

def checkBlock (B limit : ℕ) (test : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, start, left, right =>
    if start < limit then test start (left % B) (right % B) else true
  | depth + 1, start, left, right =>
    let lowStride := B ^ (2 * 2 ^ depth)
    let highStride := B ^ (4 * 2 ^ depth)
    checkBlock B limit test depth start (left % lowStride) (right % highStride) &&
      checkBlock B limit test depth (start + 2 ^ depth) (left / lowStride) (right / highStride)

theorem checkBlock_sound {B limit : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    {depth start left right : ℕ}
    (ok : checkBlock B limit test depth start left right = true)
    {i : ℕ} (hi : i < 2 ^ depth) (hl : start + i < limit) :
    test (start + i) (digit B left (2*i)) (digit B right (4*i)) = true := by
  induction depth generalizing start left right i with
  | zero =>
    have h : i = 0 := by simpa using hi
    subst i
    have hstart : start < limit := by simpa using hl
    simpa [checkBlock, digit, hstart] using ok
  | succ depth ih =>
    simp only [checkBlock, Bool.and_eq_true] at ok
    rw [pow_succ', two_mul] at hi
    by_cases h : i < 2 ^ depth
    · have hh := ih ok.1 h hl
      rw [digit_low (by omega), digit_low (by omega)] at hh
      exact hh
    · let j := i - 2 ^ depth
      have hj : j < 2 ^ depth := by dsimp [j]; omega
      have he : 2 ^ depth + j = i := by dsimp [j]; omega
      have hL : start + 2 ^ depth + j < limit := by simpa [Nat.add_assoc, he] using hl
      have hh := ih ok.2 hj hL
      rw [digit_high, digit_high, ← Nat.mul_add, ← Nat.mul_add, Nat.add_assoc, he] at hh
      exact hh

def check (bits limit left right : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  checkBlock (2^bits) limit test (limit.log2+1) 0 left right

theorem check_sound {bits limit left right : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (ok : check bits limit left right test = true) {i : ℕ} (hi : i < limit) :
    test i (digit (2^bits) left (2*i)) (digit (2^bits) right (4*i)) = true := by
  have hb : i < 2 ^ (limit.log2 + 1) := hi.trans Nat.lt_log2_self
  simpa using checkBlock_sound ok hb (by simpa using hi : 0 + i < limit)

end GoldEval




def GoldEval.exceptions (m : ℕ) : Bool :=
  m == 17 || m == 32 || m == 38 || m == 143 || m == 353

def GoldEval.exceptionTest (m left right : ℕ) : Bool :=
  decide (right < left + (if GoldEval.oddPrime m then 1 else 0)) ==
    GoldEval.exceptions m

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem GoldEval.packed2048 :
    GoldEval.check 14 2048 ((GoldEval.mask 14 8192)^2) ((GoldEval.mask 14 8192)^2)
      GoldEval.exceptionTest = true := by
  decide +kernel

theorem GoldEval.packed2048_sound {m : ℕ} (hm : m < 2048) :
    GoldEval.digit (2^14) ((GoldEval.mask 14 8192)^2) (4*m) <
      GoldEval.digit (2^14) ((GoldEval.mask 14 8192)^2) (2*m) +
        (if GoldEval.oddPrime m then 1 else 0) ↔
      m = 17 ∨ m = 32 ∨ m = 38 ∨ m = 143 ∨ m = 353 := by
  have h := GoldEval.check_sound GoldEval.packed2048 hm
  simp only [GoldEval.exceptionTest, beq_iff_eq, GoldEval.exceptions] at h
  simpa [or_assoc] using (Bool.eq_iff_iff.mp h)

open OMA.S_oeis_a335360 (G)

private theorem packed_pair_count_aux (bits M n : ℕ) (hb : (GoldOrder.S M).card < 2^bits) :
    GoldEval.digit (2^bits) ((GoldEval.mask bits M)^2) n = GoldOrder.C M n := by
  have ht := GoldPack.square_digit (GoldOrder.S M) (2^bits) M n hb (Finset.filter_subset _ _)
  simpa only [GoldEval.digit, GoldEval.mask_eq, GoldOrder.C, GoldOrder.pairs, GoldOrder.S, pow_two] using ht

private theorem packed_pair_count (n : ℕ) :
    GoldEval.digit (2^14) ((GoldEval.mask 14 8192)^2) n = GoldOrder.C 8192 n := by
  apply packed_pair_count_aux
  have h := Finset.card_le_card (show GoldOrder.S 8192 ⊆ Finset.range 8192 from Finset.filter_subset _ _)
  rw [Finset.card_range] at h
  omega

theorem OMA.solution : OMA.R_oeis_a335360_R1_H2_R1.H1 := by
  intro m hm
  by_cases hsmall : m < 2
  · interval_cases m <;> decide
  have hbound : 4*m < 8192 := by omega
  have hcmp := not_congr (GoldOrder.G_le_iff 8192 m (by omega) hbound)
  simp only [not_le] at hcmp
  have digits := GoldEval.packed2048_sound hm
  rw [packed_pair_count, packed_pair_count] at digits
  simp only [GoldEval.oddPrime_spec] at digits
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hcmp.trans digits

