import OMAStatements.S_oeis_a382954
import Mathlib

-- Sketch: n in [36, 150) by explicit partitions. For n >= 150, three disjoint classes of primes
-- <= 151 have subset sums covering [150, U_i]; each further prime q = n+1 is added to the class
-- with smallest U_i (Richert-style interval extension, valid while q <= U_i - 149). This works
-- as long as 1351 + (sum of primes in (151, n]) >= 5 n, checked by checkpoints below 10^6 and
-- by a Chebyshev bound on the number of primes in (0.42 n, n] beyond.

namespace OMA.A382954Pf
open Finset OMA.S_oeis_a382954

def Rep (A : Finset ℕ) (m : ℕ) : Prop := ∃ B ⊆ A, B.sum id = m
def Cov (A : Finset ℕ) (L U : ℕ) : Prop := ∀ m, L ≤ m → m ≤ U → Rep A m

lemma cov_insert {A : Finset ℕ} {L U q : ℕ} (h : Cov A L U) (hq : q ∉ A)
    (hqU : q + L ≤ U + 1) : Cov (insert q A) L (U + q) := by
  intro m hLm hmU
  by_cases hm : m ≤ U
  · obtain ⟨B, hB, hs⟩ := h m hLm hm
    exact ⟨B, hB.trans (subset_insert _ _), hs⟩
  · obtain ⟨B, hB, hs⟩ := h (m - q) (by omega) (by omega)
    refine ⟨insert q B, insert_subset_insert _ hB, ?_⟩
    rw [sum_insert (fun h => hq (hB h))]
    simp only [id] at hs ⊢
    omega

lemma cov_of_dec {A : Finset ℕ} {L U : ℕ}
    (h : ∀ m ∈ Icc L U, ∃ B ∈ A.powerset, B.sum id = m) : Cov A L U := by
  intro m h1 h2
  obtain ⟨B, hB, hs⟩ := h m (mem_Icc.mpr ⟨h1, h2⟩)
  exact ⟨B, mem_powerset.mp hB, hs⟩

/-- bitmask of subset sums -/
def mask : List ℕ → ℕ
  | [] => 1
  | p :: l => mask l ||| (mask l <<< p)

lemma mask_spec : ∀ (l : List ℕ), l.Nodup → ∀ m, (mask l).testBit m = true → Rep l.toFinset m
  | [], _, m, h => by
      have h' : (2 ^ 0).testBit m = true := h
      rw [Nat.testBit_two_pow] at h'
      have : m = 0 := by simpa [eq_comm] using h'
      subst this
      exact ⟨∅, by simp, by simp⟩
  | p :: l, hnd, m, h => by
      rw [List.nodup_cons] at hnd
      simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | ⟨hpm, h⟩
      · obtain ⟨B, hB, hs⟩ := mask_spec l hnd.2 m h
        refine ⟨B, fun x hx => ?_, hs⟩
        have := hB hx
        simp only [List.mem_toFinset, List.toFinset_cons, mem_insert] at this ⊢
        exact Or.inr this
      · obtain ⟨B, hB, hs⟩ := mask_spec l hnd.2 (m - p) h
        have hpB : p ∉ B := fun hp => hnd.1 (by simpa using hB hp)
        refine ⟨insert p B, fun x hx => ?_, ?_⟩
        · simp only [mem_insert] at hx
          simp only [List.toFinset_cons, mem_insert]
          rcases hx with rfl | hx
          · left; rfl
          · right; exact hB hx
        · rw [sum_insert hpB]
          simp only [id] at hs ⊢
          omega

lemma cov_of_mask (l : List ℕ) (hnd : l.Nodup) (L U : ℕ)
    (h : ∀ i < U + 1 - L, (mask l).testBit (L + i) = true) : Cov l.toFinset L U := by
  intro m h1 h2
  refine mask_spec l hnd m ?_
  have := h (m - L) (by omega)
  rwa [show L + (m - L) = m by omega] at this


def sig (P0 n : ℕ) : ℕ := ∑ p ∈ Ioc P0 n, if p.Prime then p else 0

lemma sig_succ {P0 n : ℕ} (h : P0 ≤ n) :
    sig P0 (n + 1) = sig P0 n + if (n + 1).Prime then n + 1 else 0 := by
  unfold sig
  rw [Finset.sum_Ioc_succ_top h]

lemma sig_mono {P0 m n : ℕ} (h : m ≤ n) : sig P0 m ≤ sig P0 n := by
  unfold sig
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => Nat.zero_le _)

structure Inv (L c P0 n : ℕ) (A1 A2 A3 : Finset ℕ) (U1 U2 U3 : ℕ) : Prop where
  p1 : ∀ p ∈ A1, p.Prime ∧ p ≤ n
  p2 : ∀ p ∈ A2, p.Prime ∧ p ≤ n
  p3 : ∀ p ∈ A3, p.Prime ∧ p ≤ n
  d12 : Disjoint A1 A2
  d13 : Disjoint A1 A3
  d23 : Disjoint A2 A3
  c1 : Cov A1 L U1
  c2 : Cov A2 L U2
  c3 : Cov A3 L U3
  b12 : U1 ≤ U2 + n
  b13 : U1 ≤ U3 + n
  b21 : U2 ≤ U1 + n
  b23 : U2 ≤ U3 + n
  b31 : U3 ≤ U1 + n
  b32 : U3 ≤ U2 + n
  s : 3 * L + c + sig P0 n ≤ U1 + U2 + U3

lemma Inv.swap12 {L c P0 n A1 A2 A3 U1 U2 U3} (h : Inv L c P0 n A1 A2 A3 U1 U2 U3) :
    Inv L c P0 n A2 A1 A3 U2 U1 U3 :=
  ⟨h.p2, h.p1, h.p3, h.d12.symm, h.d23, h.d13, h.c2, h.c1, h.c3, h.b21, h.b23, h.b12, h.b13,
    h.b32, h.b31, by have := h.s; omega⟩

lemma Inv.swap13 {L c P0 n A1 A2 A3 U1 U2 U3} (h : Inv L c P0 n A1 A2 A3 U1 U2 U3) :
    Inv L c P0 n A3 A2 A1 U3 U2 U1 :=
  ⟨h.p3, h.p2, h.p1, h.d23.symm, h.d13.symm, h.d12.symm, h.c3, h.c2, h.c1, h.b32, h.b31, h.b23,
    h.b21, h.b13, h.b12, by have := h.s; omega⟩

lemma Inv.lower1 {L c P0 n A1 A2 A3 U1 U2 U3} (h : Inv L c P0 n A1 A2 A3 U1 U2 U3)
    (hD : 5 * n ≤ c + sig P0 n) : L + n ≤ U1 := by
  have := h.s; have := h.b21; have := h.b31; omega

lemma Inv.step_min1 {L c P0 n A1 A2 A3 U1 U2 U3} (h : Inv L c P0 n A1 A2 A3 U1 U2 U3)
    (hP : P0 ≤ n) (hD : 5 * n ≤ c + sig P0 n) (hq : (n + 1).Prime) (m12 : U1 ≤ U2)
    (m13 : U1 ≤ U3) :
    Inv L c P0 (n + 1) (insert (n + 1) A1) A2 A3 (U1 + (n + 1)) U2 U3 := by
  have hlow := h.lower1 hD
  have nA : ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime ∧ p ≤ n) → n + 1 ∉ A :=
    fun A hA hm => by have := (hA _ hm).2; omega
  have up : ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime ∧ p ≤ n) → ∀ p ∈ A, p.Prime ∧ p ≤ n + 1 :=
    fun A hA p hp => ⟨(hA p hp).1, by have := (hA p hp).2; omega⟩
  have hs := h.s
  have hsig := sig_succ (P0 := P0) hP
  rw [if_pos hq] at hsig
  refine ⟨?_, up _ h.p2, up _ h.p3, ?_, ?_, h.d23, ?_, h.c2, h.c3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [mem_insert] at hp
    rcases hp with rfl | hp
    · exact ⟨hq, le_rfl⟩
    · exact up _ h.p1 p hp
  · exact disjoint_insert_left.mpr ⟨nA _ h.p2, h.d12⟩
  · exact disjoint_insert_left.mpr ⟨nA _ h.p3, h.d13⟩
  · exact cov_insert h.c1 (nA _ h.p1) (by omega)
  all_goals
    have := h.b12; have := h.b13; have := h.b21; have := h.b23; have := h.b31; have := h.b32
    omega

lemma Inv.step_np {L c P0 n A1 A2 A3 U1 U2 U3} (h : Inv L c P0 n A1 A2 A3 U1 U2 U3)
    (hP : P0 ≤ n) (hq : ¬ (n + 1).Prime) :
    Inv L c P0 (n + 1) A1 A2 A3 U1 U2 U3 := by
  have up : ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime ∧ p ≤ n) → ∀ p ∈ A, p.Prime ∧ p ≤ n + 1 :=
    fun A hA p hp => ⟨(hA p hp).1, by have := (hA p hp).2; omega⟩
  have hsig := sig_succ (P0 := P0) hP
  rw [if_neg hq] at hsig
  refine ⟨up _ h.p1, up _ h.p2, up _ h.p3, h.d12, h.d13, h.d23, h.c1, h.c2, h.c3, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals
    have := h.b12; have := h.b13; have := h.b21; have := h.b23; have := h.b31; have := h.b32
    have := h.s
    omega

def Good (L c P0 n : ℕ) : Prop := ∃ A1 A2 A3 U1 U2 U3, Inv L c P0 n A1 A2 A3 U1 U2 U3

lemma good_succ {L c P0 n : ℕ} (hP : P0 ≤ n) (hD : 5 * n ≤ c + sig P0 n) (h : Good L c P0 n) :
    Good L c P0 (n + 1) := by
  obtain ⟨A1, A2, A3, U1, U2, U3, h⟩ := h
  by_cases hq : (n + 1).Prime
  · by_cases m1 : U1 ≤ U2 ∧ U1 ≤ U3
    · exact ⟨_, _, _, _, _, _, h.step_min1 hP hD hq m1.1 m1.2⟩
    · by_cases m2 : U2 ≤ U1 ∧ U2 ≤ U3
      · exact ⟨_, _, _, _, _, _, h.swap12.step_min1 hP hD hq m2.1 m2.2⟩
      · exact ⟨_, _, _, _, _, _, h.swap13.step_min1 hP hD hq (by omega) (by omega)⟩
  · exact ⟨_, _, _, _, _, _, h.step_np hP hq⟩

lemma good_all {L c P0 : ℕ} (h0 : Good L c P0 P0) (hD : ∀ n, P0 ≤ n → 5 * n ≤ c + sig P0 n) :
    ∀ n, P0 ≤ n → Good L c P0 n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih => exact good_succ hn (hD n hn) ih

/-- the witness lemma -/
lemma pos_of_wit (n : ℕ) (hn : n ≠ 0) (B1 B2 B3 : Finset ℕ)
    (h1 : ∀ p ∈ B1, p.Prime) (h2 : ∀ p ∈ B2, p.Prime) (h3 : ∀ p ∈ B3, p.Prime)
    (s1 : B1.sum id = n) (s2 : B2.sum id = n) (s3 : B3.sum id = n)
    (d12 : Disjoint B1 B2) (d13 : Disjoint B1 B3) (d23 : Disjoint B2 B3) : 0 < a n := by
  have mem : ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → B.sum id = n → B ∈ primeSets n := by
    intro B hB hs
    simp only [primeSets, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, hs⟩
    simp only [mem_filter, mem_range]
    refine ⟨?_, hB p hp⟩
    have : p ≤ B.sum id := by
      have := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
      simpa using this
    omega
  have ne : ∀ B C : Finset ℕ, B.sum id = n → Disjoint B C → B ≠ C := by
    intro B C hs hd hBC
    subst hBC
    rw [disjoint_self_iff_empty] at hd
    subst hd
    simp at hs
    omega
  have n12 := ne B1 B2 s1 d12
  have n13 := ne B1 B3 s1 d13
  have n23 := ne B2 B3 s2 d23
  have m1 := mem B1 h1 s1
  have m2 := mem B2 h2 s2
  have m3 := mem B3 h3 s3
  have hsub : ({(B1, B2, B3), (B1, B3, B2), (B2, B1, B3), (B2, B3, B1), (B3, B1, B2),
      (B3, B2, B1)} : Finset (Finset ℕ × Finset ℕ × Finset ℕ)) ⊆ orderedTriples n := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    simp only [orderedTriples, mem_filter, mem_product]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [disjoint_comm]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_insert_of_notMem, card_singleton] at hcard
  · simp only [a, hn, if_false]
    omega
  all_goals simp_all [Ne.symm, eq_comm]

lemma pos_of_good {L c P0 n : ℕ} (hn : n ≠ 0) (h : Good L c P0 n)
    (hD : 5 * n ≤ c + sig P0 n) (m : ℕ) (hm0 : m ≠ 0) (hLm : L ≤ m) (hmn : m ≤ n) : 0 < a m := by
  obtain ⟨A1, A2, A3, U1, U2, U3, h⟩ := h
  have l1 := h.lower1 hD
  have l2 := h.swap12.lower1 hD
  have l3 := h.swap13.lower1 hD
  obtain ⟨B1, hB1, s1⟩ := h.c1 m hLm (by omega)
  obtain ⟨B2, hB2, s2⟩ := h.c2 m hLm (by omega)
  obtain ⟨B3, hB3, s3⟩ := h.c3 m hLm (by omega)
  exact pos_of_wit m hm0 B1 B2 B3 (fun p hp => (h.p1 p (hB1 hp)).1)
    (fun p hp => (h.p2 p (hB2 hp)).1) (fun p hp => (h.p3 p (hB3 hp)).1) s1 s2 s3
    (h.d12.mono hB1 hB2) (h.d13.mono hB1 hB3) (h.d23.mono hB2 hB3)

/-! ## Verified trial division for checkpoint lists -/

def nd (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (n % (k + 2) != 0) && nd n k

lemma nd_spec (n : ℕ) : ∀ k, nd n k = true → ∀ d, 2 ≤ d → d ≤ k + 1 → ¬ d ∣ n := by
  intro k
  induction k with
  | zero => intro _ d h1 h2; omega
  | succ k ih =>
    intro h d h1 h2 hd
    simp only [nd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_or_ge d (k + 2) with h3 | h3
    · exact ih h.2 d h1 (by omega) hd
    · have : d = k + 2 := by omega
      subst this
      exact h.1 (Nat.mod_eq_zero_of_dvd hd)

def kOf (n : ℕ) : ℕ :=
  if n < 4 then 0 else if n < 9 then 1 else if n < 25 then 3 else if n < 100 then 8
  else if n < 10000 then 98 else 1000

def isp (n : ℕ) : Bool := 2 ≤ n && n < (kOf n + 2) * (kOf n + 2) && nd n (kOf n)

lemma isp_spec {n : ℕ} (h : isp n = true) : n.Prime := by
  simp only [isp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, hnd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms => nd_spec n _ hnd m hm ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  by_contra hc
  have : (kOf n + 2) * (kOf n + 2) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
  omega

lemma sig_ge_of_set {P0 m : ℕ} (S : Finset ℕ)
    (h : ∀ p ∈ S, P0 < p ∧ p ≤ m ∧ isp p = true) : S.sum id ≤ sig P0 m := by
  have e : S.sum id = ∑ p ∈ S, if p.Prime then p else 0 :=
    sum_congr rfl (fun p hp => by rw [if_pos (isp_spec (h p hp).2.2)]; rfl)
  rw [e]
  unfold sig
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have := h p hp
    rw [mem_Ioc]; exact ⟨this.1, this.2.1⟩
  · intro _ _ _; exact Nat.zero_le _

lemma dens_of_set {P0 c m : ℕ} (S : Finset ℕ)
    (h : ∀ p ∈ S, P0 < p ∧ p ≤ m ∧ isp p = true) (n : ℕ) (hmn : m ≤ n)
    (hn : 5 * n ≤ c + S.sum id) : 5 * n ≤ c + sig P0 n := by
  have := sig_ge_of_set S h
  have := sig_mono (P0 := P0) hmn
  omega

abbrev WitOk (n : ℕ) (w : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  (∀ p ∈ w.1, isp p = true) ∧ (∀ p ∈ w.2.1, isp p = true) ∧ (∀ p ∈ w.2.2, isp p = true) ∧
  w.1.sum id = n ∧ w.2.1.sum id = n ∧ w.2.2.sum id = n ∧
  Disjoint w.1 w.2.1 ∧ Disjoint w.1 w.2.2 ∧ Disjoint w.2.1 w.2.2

lemma pos_of_witOk {n : ℕ} {w : Finset ℕ × Finset ℕ × Finset ℕ} (hn : n ≠ 0) (h : WitOk n w) :
    0 < a n :=
  pos_of_wit n hn w.1 w.2.1 w.2.2 (fun p hp => isp_spec (h.1 p hp))
    (fun p hp => isp_spec (h.2.1 p hp)) (fun p hp => isp_spec (h.2.2.1 p hp)) h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

lemma pos_of_tbl (tbl : List (ℕ × Finset ℕ × Finset ℕ × Finset ℕ))
    (hok : ∀ e ∈ tbl, WitOk e.1 e.2) (n : ℕ) (hn : n ≠ 0) (he : ∃ e ∈ tbl, e.1 = n) :
    0 < a n := by
  obtain ⟨e, he, rfl⟩ := he
  exact pos_of_witOk hn (hok e he)

/-- explicit partitions for `36 ≤ n < 150` -/
def tbl : List (ℕ × Finset ℕ × Finset ℕ × Finset ℕ) := [
(36, {31, 5}, {29, 7}, {23, 13}),
(37, {37}, {29, 5, 3}, {19, 11, 7}),
(38, {31, 7}, {23, 13, 2}, {19, 11, 5, 3}),
(39, {37, 2}, {31, 5, 3}, {19, 13, 7}),
(40, {37, 3}, {31, 7, 2}, {29, 11}),
(41, {41}, {31, 7, 3}, {23, 13, 5}),
(42, {37, 5}, {31, 11}, {29, 13}),
(43, {43}, {41, 2}, {31, 7, 5}),
(44, {41, 3}, {37, 7}, {31, 13}),
(45, {43, 2}, {31, 11, 3}, {23, 17, 5}),
(46, {43, 3}, {41, 5}, {37, 7, 2}),
(47, {47}, {37, 7, 3}, {31, 11, 5}),
(48, {43, 5}, {41, 7}, {37, 11}),
(49, {47, 2}, {41, 5, 3}, {31, 11, 7}),
(50, {47, 3}, {43, 7}, {37, 13}),
(51, {43, 5, 3}, {31, 13, 7}, {23, 17, 11}),
(52, {47, 5}, {43, 7, 2}, {41, 11}),
(53, {53}, {43, 7, 3}, {37, 11, 5}),
(54, {47, 7}, {43, 11}, {41, 13}),
(55, {53, 2}, {47, 5, 3}, {37, 11, 7}),
(56, {53, 3}, {47, 7, 2}, {43, 13}),
(57, {47, 7, 3}, {41, 11, 5}, {23, 19, 13, 2}),
(58, {53, 5}, {47, 11}, {43, 13, 2}),
(59, {59}, {47, 7, 5}, {43, 13, 3}),
(60, {53, 7}, {47, 13}, {43, 17}),
(61, {61}, {59, 2}, {53, 5, 3}),
(62, {59, 3}, {53, 7, 2}, {43, 19}),
(63, {61, 2}, {53, 7, 3}, {47, 11, 5}),
(64, {61, 3}, {59, 5}, {53, 11}),
(65, {53, 7, 5}, {47, 13, 3, 2}, {37, 17, 11}),
(66, {61, 5}, {59, 7}, {53, 13}),
(67, {67}, {59, 5, 3}, {47, 13, 7}),
(68, {61, 7}, {53, 13, 2}, {43, 17, 5, 3}),
(69, {67, 2}, {61, 5, 3}, {43, 19, 7}),
(70, {67, 3}, {61, 7, 2}, {59, 11}),
(71, {71}, {61, 7, 3}, {53, 13, 5}),
(72, {67, 5}, {61, 11}, {59, 13}),
(73, {73}, {71, 2}, {61, 7, 5}),
(74, {71, 3}, {67, 7}, {61, 13}),
(75, {73, 2}, {67, 5, 3}, {47, 17, 11}),
(76, {73, 3}, {71, 5}, {67, 7, 2}),
(77, {67, 7, 3}, {61, 11, 5}, {47, 17, 13}),
(78, {73, 5}, {71, 7}, {67, 11}),
(79, {79}, {71, 5, 3}, {61, 11, 7}),
(80, {73, 7}, {67, 13}, {61, 19}),
(81, {79, 2}, {73, 5, 3}, {61, 13, 7}),
(82, {79, 3}, {73, 7, 2}, {71, 11}),
(83, {83}, {73, 7, 3}, {67, 11, 5}),
(84, {79, 5}, {73, 11}, {71, 13}),
(85, {83, 2}, {73, 7, 5}, {71, 11, 3}),
(86, {83, 3}, {79, 7}, {73, 13}),
(87, {79, 5, 3}, {67, 13, 7}, {59, 17, 11}),
(88, {83, 5}, {79, 7, 2}, {71, 17}),
(89, {89}, {79, 7, 3}, {73, 11, 5}),
(90, {83, 7}, {79, 11}, {73, 17}),
(91, {89, 2}, {83, 5, 3}, {73, 11, 7}),
(92, {89, 3}, {83, 7, 2}, {79, 13}),
(93, {83, 7, 3}, {73, 13, 5, 2}, {59, 23, 11}),
(94, {89, 5}, {83, 11}, {79, 13, 2}),
(95, {83, 7, 5}, {79, 13, 3}, {67, 17, 11}),
(96, {89, 7}, {83, 13}, {79, 17}),
(97, {97}, {89, 5, 3}, {79, 11, 7}),
(98, {89, 7, 2}, {79, 19}, {73, 17, 5, 3}),
(99, {97, 2}, {89, 7, 3}, {83, 11, 5}),
(100, {97, 3}, {89, 11}, {83, 17}),
(101, {101}, {89, 7, 5}, {83, 13, 3, 2}),
(102, {97, 5}, {89, 13}, {83, 19}),
(103, {103}, {101, 2}, {89, 11, 3}),
(104, {101, 3}, {97, 7}, {89, 13, 2}),
(105, {103, 2}, {97, 5, 3}, {79, 19, 7}),
(106, {103, 3}, {101, 5}, {97, 7, 2}),
(107, {107}, {97, 7, 3}, {89, 13, 5}),
(108, {103, 5}, {101, 7}, {97, 11}),
(109, {109}, {107, 2}, {101, 5, 3}),
(110, {107, 3}, {103, 7}, {97, 13}),
(111, {109, 2}, {103, 5, 3}, {83, 17, 11}),
(112, {109, 3}, {107, 5}, {103, 7, 2}),
(113, {113}, {103, 7, 3}, {97, 11, 5}),
(114, {109, 5}, {107, 7}, {103, 11}),
(115, {113, 2}, {107, 5, 3}, {97, 11, 7}),
(116, {113, 3}, {109, 7}, {103, 13}),
(117, {109, 5, 3}, {97, 13, 7}, {89, 17, 11}),
(118, {113, 5}, {109, 7, 2}, {107, 11}),
(119, {109, 7, 3}, {103, 11, 5}, {89, 17, 13}),
(120, {113, 7}, {109, 11}, {107, 13}),
(121, {113, 5, 3}, {103, 11, 7}, {89, 19, 13}),
(122, {113, 7, 2}, {109, 13}, {103, 19}),
(123, {113, 7, 3}, {107, 11, 5}, {89, 19, 13, 2}),
(124, {113, 11}, {109, 13, 2}, {107, 17}),
(125, {113, 7, 5}, {109, 13, 3}, {97, 17, 11}),
(126, {113, 13}, {109, 17}, {107, 19}),
(127, {127}, {113, 11, 3}, {109, 13, 5}),
(128, {113, 13, 2}, {109, 19}, {107, 11, 7, 3}),
(129, {127, 2}, {113, 13, 3}, {107, 17, 5}),
(130, {127, 3}, {113, 17}, {109, 19, 2}),
(131, {131}, {113, 13, 5}, {109, 19, 3}),
(132, {127, 5}, {113, 19}, {109, 23}),
(133, {131, 2}, {113, 17, 3}, {109, 19, 5}),
(134, {131, 3}, {127, 7}, {113, 19, 2}),
(135, {127, 5, 3}, {113, 13, 7, 2}, {107, 17, 11}),
(136, {131, 5}, {127, 7, 2}, {113, 23}),
(137, {137}, {127, 7, 3}, {113, 19, 5}),
(138, {131, 7}, {127, 11}, {113, 23, 2}),
(139, {139}, {137, 2}, {131, 5, 3}),
(140, {137, 3}, {131, 7, 2}, {127, 13}),
(141, {139, 2}, {131, 7, 3}, {113, 23, 5}),
(142, {139, 3}, {137, 5}, {131, 11}),
(143, {131, 7, 5}, {127, 13, 3}, {113, 19, 11}),
(144, {139, 5}, {137, 7}, {131, 13}),
(145, {137, 5, 3}, {127, 11, 7}, {113, 19, 13}),
(146, {139, 7}, {131, 13, 2}, {127, 19}),
(147, {139, 5, 3}, {127, 13, 7}, {113, 23, 11}),
(148, {139, 7, 2}, {137, 11}, {131, 17}),
(149, {149}, {139, 7, 3}, {131, 13, 5})]

set_option maxRecDepth 200000 in
lemma tbl_ok : ∀ e ∈ tbl, WitOk e.1 e.2 := by decide

set_option maxRecDepth 200000 in
lemma tbl_cov : ∀ n ∈ Finset.Ico 36 150, ∃ e ∈ tbl, e.1 = n := by decide

/-! ## Checkpoint sets for the growth condition -/

def S1 : Finset ℕ := {157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269}
def S2 : Finset ℕ := {953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
  1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153}
def S3 : Finset ℕ := {6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
  6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563,
  6569, 6571, 6577}
def S4 : Finset ℕ := {38653, 38669, 38671, 38677, 38693, 38699, 38707, 38711, 38713, 38723,
  38729, 38737, 38747, 38749, 38767, 38783, 38791, 38803, 38821, 38833, 38839, 38851, 38861,
  38867, 38873, 38891, 38903, 38917, 38921, 38923}
def S5 : Finset ℕ := {232607, 232621, 232633, 232643, 232663, 232669, 232681, 232699, 232709,
  232711, 232741, 232751, 232753, 232777, 232801, 232811, 232819, 232823, 232847, 232853,
  232861, 232871, 232877, 232891, 232901, 232907, 232919, 232937, 232961, 232963}

set_option maxRecDepth 200000 in
lemma S1_ok : ∀ p ∈ S1, 151 < p ∧ p ≤ 270 ∧ isp p = true := by decide
set_option maxRecDepth 200000 in
lemma S2_ok : ∀ p ∈ S2, 151 < p ∧ p ≤ 1158 ∧ isp p = true := by decide
set_option maxRecDepth 200000 in
lemma S3_ok : ∀ p ∈ S3, 151 < p ∧ p ≤ 6580 ∧ isp p = true := by decide
set_option maxRecDepth 200000 in
lemma S4_ok : ∀ p ∈ S4, 151 < p ∧ p ≤ 38924 ∧ isp p = true := by decide
set_option maxRecDepth 200000 in
lemma S5_ok : ∀ p ∈ S5, 151 < p ∧ p ≤ 232974 ∧ isp p = true := by decide

set_option maxRecDepth 200000 in
lemma S_sums : 4443 ≤ S1.sum id ∧ 31550 ≤ S2.sum id ∧ 193270 ≤ S3.sum id ∧
    1163522 ≤ S4.sum id ∧ 6983700 ≤ S5.sum id := by decide

lemma dens_small (n : ℕ) (h0 : 151 ≤ n) (h1 : n < 1000000) : 5 * n ≤ 1351 + sig 151 n := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := S_sums
  rcases Nat.lt_or_ge n 270 with h | h
  · omega
  rcases Nat.lt_or_ge n 1158 with h' | h'
  · exact dens_of_set S1 S1_ok n h (by omega)
  rcases Nat.lt_or_ge n 6580 with h'' | h''
  · exact dens_of_set S2 S2_ok n h' (by omega)
  rcases Nat.lt_or_ge n 38924 with h3 | h3
  · exact dens_of_set S3 S3_ok n h'' (by omega)
  rcases Nat.lt_or_ge n 232974 with h4 | h4
  · exact dens_of_set S4 S4_ok n h3 (by omega)
  · exact dens_of_set S5 S5_ok n h4 (by omega)

def cl1 : List ℕ := [2, 7, 17, 31, 47, 59, 83, 101, 103, 107, 127]
def cl2 : List ℕ := [3, 11, 19, 29, 41, 43, 61, 71, 97, 139, 151]
def cl3 : List ℕ := [5, 13, 23, 37, 53, 67, 73, 79, 109, 113, 131, 149]

set_option maxRecDepth 100000 in
lemma base_good : Good 150 1351 151 151 := by
  have hp : ∀ l : List ℕ, (∀ p ∈ l, isp p = true ∧ p ≤ 151) →
      ∀ p ∈ l.toFinset, p.Prime ∧ p ≤ 151 :=
    fun l hl p hp => ⟨isp_spec (hl p (List.mem_toFinset.mp hp)).1,
      (hl p (List.mem_toFinset.mp hp)).2⟩
  have hsig : sig 151 151 = 0 := by simp [sig]
  refine ⟨cl1.toFinset, cl2.toFinset, cl3.toFinset, 548, 554, 699,
    hp _ (by decide), hp _ (by decide), hp _ (by decide), by decide, by decide, by decide,
    cov_of_mask _ (by decide) _ _ (by decide), cov_of_mask _ (by decide) _ _ (by decide),
    cov_of_mask _ (by decide) _ _ (by decide), by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hsig]⟩

lemma prime_count_interval_ge {α B : ℝ} (hα0 : 0 < α) (hα : α ≤ 21 / 50) (hB : 1000000 ≤ B) :
    B / (20 * Real.log B) ≤
      (((Finset.Ioc ⌊α * B⌋₊ ⌊B⌋₊).filter Nat.Prime).card : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 < B := by linarith
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  set N : ℕ := ⌊B⌋₊ with hNdef
  set M : ℕ := ⌊α * B⌋₊ with hMdef
  have hMN : M ≤ N := Nat.floor_mono (by nlinarith)
  have hNR : B - 1 < (N : ℝ) := Nat.sub_one_lt_floor B
  have hNRle : (N : ℝ) ≤ B := Nat.floor_le hBpos.le
  have hMRle : (M : ℝ) ≤ α * B := Nat.floor_le (by positivity)
  have hNpos : 0 < (N : ℝ) := by linarith
  -- Theta difference equals sum of log p over primes in (M, N]
  have hdiff_eq : Chebyshev.theta (N : ℝ) - Chebyshev.theta (M : ℝ) =
      ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log N, Chebyshev.theta_eq_sum_primesLE_log M]
    have hsub : Nat.primesLE M ⊆ Nat.primesLE N := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans hMN, hp.2⟩
    have hsdiff : Nat.primesLE N \ Nat.primesLE M = (Finset.Ioc M N).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hpN, hp⟩, hnot⟩
        exact ⟨⟨by by_contra hle; exact hnot ⟨by omega, hp⟩, hpN⟩, hp⟩
      · rintro ⟨⟨hpM, hpN⟩, hp⟩
        exact ⟨⟨hpN, hp⟩, fun h => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  -- Upper bound on the sum: each log p ≤ log B
  have hsum_le : ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, Real.log p ≤
      (((Finset.Ioc M N).filter Nat.Prime).card : ℝ) * Real.log B := by
    calc ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, Real.log p
        ≤ ∑ _p ∈ (Finset.Ioc M N).filter Nat.Prime, Real.log B := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.pos
          have hp_le : (p : ℝ) ≤ B := by
            have : p ≤ N := (Finset.mem_Ioc.mp hp'.1).2
            exact le_trans (by exact_mod_cast this) hNRle
          exact Real.log_le_log hp_pos hp_le
      _ = (((Finset.Ioc M N).filter Nat.Prime).card : ℝ) * Real.log B := by simp
  -- Lower bound on θ(N) - θ(M)
  have hthN := Chebyshev.theta_ge N
  have hthM : Chebyshev.theta (M : ℝ) ≤ Real.log 4 * (M : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.sqrt B := Real.sqrt_le_sqrt hNRle
  have hlogN : Real.log (N : ℝ) ≤ Real.log B := Real.log_le_log hNpos hNRle
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * B) :=
    Real.log_le_log (by linarith only [hNpos]) (by linarith only [hNRle, hB])
  have hlog_1e6 : Real.log (1000000 : ℝ) ≤ 14 := by
    have h1 : (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
    have h2 : Real.log (1000000 : ℝ) ≤ Real.log ((2 : ℝ) ^ (20 : ℕ)) :=
      Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith only [h2, hlog2_lt]
  have hlogB_tight : Real.log B ≤ 14 + 4 * (B / 1000000) ^ ((1 : ℝ) / 4) := by
    have hq_pos : 0 < (B / 1000000) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    rw [Real.log_rpow (by positivity), Real.log_div hBpos.ne' (by norm_num)] at h1
    linarith only [h1, hlog_1e6]
  have hsqrtB_ge : (1000 : ℝ) ≤ Real.sqrt B := by
    rw [show (1000 : ℝ) = Real.sqrt 1000000 by norm_num]
    exact Real.sqrt_le_sqrt hB
  have hsqrt_term1 : Real.sqrt B * 14 ≤ (14 / 1000 : ℝ) * B := by
    have h1 : Real.sqrt B * 1000 ≤ Real.sqrt B * Real.sqrt B :=
      mul_le_mul_of_nonneg_left hsqrtB_ge (Real.sqrt_nonneg B)
    rw [Real.mul_self_sqrt hBpos.le] at h1
    linarith only [h1]
  have hsqrt_term2 : Real.sqrt B * (4 * (B / 1000000) ^ ((1 : ℝ) / 4)) ≤ (4 / 1000 : ℝ) * B := by
    have h1 : (B / 1000000) ^ ((1 : ℝ) / 4) ≤ (B / 1000000) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hB]) (by norm_num)
    have h2 : (B / 1000000) ^ ((1 : ℝ) / 2) = Real.sqrt B / 1000 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hBpos.le]
      norm_num
    rw [h2] at h1
    have h3 : Real.sqrt B * (4 * (B / 1000000) ^ ((1 : ℝ) / 4)) ≤
        Real.sqrt B * (4 * (Real.sqrt B / 1000)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) (Real.sqrt_nonneg B)
    have h4 : Real.sqrt B * (4 * (Real.sqrt B / 1000)) = (4 / 1000 : ℝ) * B := by
      have hs := Real.mul_self_sqrt hBpos.le
      linear_combination (4 / 1000 : ℝ) * hs
    linarith only [h3, h4]
  have hsqrtB_logB : Real.sqrt B * Real.log B ≤ (18 / 1000 : ℝ) * B := by
    have h2 : Real.sqrt B * Real.log B ≤
        Real.sqrt B * (14 + 4 * (B / 1000000) ^ ((1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hlogB_tight (Real.sqrt_nonneg B)
    linarith only [h2, hsqrt_term1, hsqrt_term2]
  have hsqrt_log_tight : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (18 / 1000 : ℝ) * B := by
    have h1 : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt B * Real.log B :=
      mul_le_mul hsqrtN hlogN (Real.log_nonneg (by linarith only [hNR, hB])) (Real.sqrt_nonneg B)
    linarith only [h1, hsqrtB_logB]
  have hlogN1_le : Real.log ((N : ℝ) + 1) ≤ (1 / 1000 : ℝ) * B := by
    have h1 : Real.log (2 * B) = Real.log 2 + Real.log B :=
      Real.log_mul (by norm_num) hBpos.ne'
    have h2 : 1000 * Real.log B ≤ Real.sqrt B * Real.log B :=
      mul_le_mul_of_nonneg_right hsqrtB_ge hlogB.le
    linarith only [hlogN1, h1, h2, hsqrtB_logB, hlog2_lt, hB]
  have hdiff_ge : B / 20 ≤ Chebyshev.theta (N : ℝ) - Chebyshev.theta (M : ℝ) := by
    have hMle : (M : ℝ) ≤ (21 / 50 : ℝ) * B :=
      hMRle.trans (mul_le_mul_of_nonneg_right hα hBpos.le)
    have hMbound : Real.log 4 * (M : ℝ) ≤ (42 / 50 : ℝ) * B * Real.log 2 := by
      rw [hlog4]
      have := mul_le_mul_of_nonneg_left hMle (by linarith only [hlog2_gt] : (0 : ℝ) ≤ 2 * Real.log 2)
      linarith only [this]
    have hNbound : (B - 1) * Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hNR.le (by linarith only [hlog2_gt])
    have hmain : (8 / 50 : ℝ) * B * Real.log 2 - Real.log 2 ≥ (11 / 100 : ℝ) * B - 1 := by
      have h1 : (8 / 50 : ℝ) * (69 / 100 : ℝ) * B ≤ (8 / 50 : ℝ) * B * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hlog2_gt.le (by linarith only [hB] : (0 : ℝ) ≤ (8 / 50 : ℝ) * B)
        linarith only [this]
      linarith only [h1, hlog2_lt, hB]
    linarith only [hthN, hthM, hMbound, hNbound, hmain, hsqrt_log_tight, hlogN1_le, hB]
  rw [div_le_iff₀ (by positivity)]
  have hcomb : B / 20 ≤ (((Finset.Ioc M N).filter Nat.Prime).card : ℝ) * Real.log B :=
    hdiff_ge.trans (hdiff_eq ▸ hsum_le)
  linarith only [hcomb]

lemma tail_dens {P0 c : ℕ} (hP0 : P0 ≤ 400000) (n : ℕ) (hn : 1000000 ≤ n) :
    5 * n ≤ c + sig P0 n := by
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcount := prime_count_interval_ge (α := 21 / 50) (B := (n : ℝ)) (by norm_num) le_rfl hnR
  rw [Nat.floor_natCast] at hcount
  set M : ℕ := ⌊(21 / 50 : ℝ) * (n : ℝ)⌋₊ with hM
  set F := (Finset.Ioc M n).filter Nat.Prime with hF
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsq : (1000 : ℝ) ≤ Real.sqrt n := by
    rw [show (1000 : ℝ) = Real.sqrt 1000000 by
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hnR
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
    rw [Real.log_sqrt hnpos.le] at h1
    linarith
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have h12 : (12 : ℝ) ≤ (F.card : ℝ) := by
    refine le_trans ?_ hcount
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h12n : 12 ≤ F.card := by exact_mod_cast h12
  have hMge : 420000 ≤ M := by
    rw [hM]; apply Nat.le_floor; push_cast; linarith
  have hsum : F.card • (M + 1) ≤ ∑ p ∈ F, p := by
    apply Finset.card_nsmul_le_sum
    intro p hp
    rw [hF, Finset.mem_filter, Finset.mem_Ioc] at hp
    omega
  have hsig : ∑ p ∈ F, p ≤ sig P0 n := by
    unfold sig
    rw [hF, Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
    intro _ _ _; exact Nat.zero_le _
  have hfl : (21 / 50 : ℝ) * (n : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have h5 : 5 * n ≤ 12 * (M + 1) := by
    have : (5 * n : ℝ) ≤ 12 * ((M : ℝ) + 1) := by linarith
    exact_mod_cast this
  rw [smul_eq_mul] at hsum
  have : 12 * (M + 1) ≤ F.card * (M + 1) := Nat.mul_le_mul_right _ h12n
  omega

lemma dens_all (n : ℕ) (h0 : 151 ≤ n) : 5 * n ≤ 1351 + sig 151 n := by
  rcases Nat.lt_or_ge n 1000000 with h | h
  · exact dens_small n h0 h
  · exact tail_dens (by norm_num) n h

end OMA.A382954Pf

open OMA.A382954Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a382954.main := by
  intro n hn
  rcases Nat.lt_or_ge n 150 with hs | hs
  · exact pos_of_tbl tbl tbl_ok n (by omega) (tbl_cov n (Finset.mem_Ico.mpr ⟨by omega, hs⟩))
  · have hG := good_all base_good dens_all (max n 151) (le_max_right _ _)
    exact pos_of_good (by omega) hG (dens_all _ (le_max_right _ _)) n (by omega) hs
      (le_max_left _ _)
