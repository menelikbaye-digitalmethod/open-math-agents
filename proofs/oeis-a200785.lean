import OMAStatements.S_oeis_a200785
import Mathlib

/-!
Proof for A200785 (all conjectured formulas: general column recurrence, columns k = 1..7,
rows n = 1..7).

Words of length N over {0..m-1} with no x(i) < x(i+1) < x(i+2) are lists `l` with `gd l`.
Key identity (for N ≥ 1): the pairs (R, w) with R a strictly decreasing list (the reversal of an
increasing word, counted by choose m |R|), w a good word, |R| + |w| = N, are equinumerous for
|R| = 0 mod 3 and |R| = 1 mod 3. The explicit bijection `f` (inverse `g`) moves the first
letter of w onto R when R is empty or its head is smaller, and otherwise moves the top two
letters of R back in front of w. This is the run/cluster identity of Burstein-Mansour, i.e.
the generating function 1 / Sum_j (C(m,3j) x^(3j) - C(m,3j+1) x^(3j+1)). The column formulas are
specializations, the row polynomials follow by solving the recurrence for N ≤ 9 with
binomials written as polynomials in m.
-/

namespace OMA.P200785
open Finset

def gd : List ℕ → Bool
  | a :: b :: c :: t => !(decide (a < b) && decide (b < c)) && gd (b :: c :: t)
  | _ => true

def dc : List ℕ → Bool
  | a :: b :: t => decide (b < a) && dc (b :: t)
  | _ => true

def W (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | N + 1 => (range m ×ˢ W m N).image (fun p => p.1 :: p.2)

theorem mem_W (m : ℕ) : ∀ (N : ℕ) (l : List ℕ), l ∈ W m N ↔ l.length = N ∧ ∀ x ∈ l, x < m
  | 0, l => by simp [W, List.length_eq_zero_iff]; rintro rfl; simp
  | N + 1, l => by
    cases l with
    | nil => simp [W]
    | cons a t => simp [W, mem_W m N t]; tauto

theorem gd_cons2 (a b : ℕ) (t : List ℕ) (h : ¬ a < b) : gd (a :: b :: t) = gd (b :: t) := by
  cases t with
  | nil => simp [gd]
  | cons c t => simp [gd, h]

theorem gd_tail : ∀ (a : ℕ) (t : List ℕ), gd (a :: t) = true → gd t = true
  | a, [] , _ => by simp [gd]
  | a, [b], _ => by simp [gd]
  | a, b :: c :: t, h => by simp [gd] at h; exact h.2

theorem gd3 (a b c : ℕ) (t : List ℕ) : gd (a :: b :: c :: t) = true ↔
    ¬ (a < b ∧ b < c) ∧ gd (b :: c :: t) = true := by simp [gd]; intro; omega

theorem gd_iff : ∀ l : List ℕ, gd l = true ↔
    ∀ i (h : i + 2 < l.length), ¬ (l[i] < l[i+1] ∧ l[i+1] < l[i+2])
  | [] => by simp [gd]
  | [a] => by simp [gd]
  | [a, b] => by simp [gd]
  | a :: b :: c :: t => by
    rw [gd3, gd_iff (b :: c :: t)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact h i (by simp at hi ⊢; omega)
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      exact h (i + 1) (by simp at hi ⊢; omega)

theorem dc_cons : ∀ (a : ℕ) (t : List ℕ), dc (a :: t) = true ↔ dc t = true ∧ ∀ x ∈ t, x < a
  | a, [] => by simp [dc]
  | a, b :: t => by
    have ih := dc_cons b t
    simp only [dc, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h2, h3⟩, ?_⟩
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · exact h1
      · exact lt_trans (h3 x hx) h1
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨h4 b (by simp), h2, h3⟩

def DS (m L : ℕ) : Finset (List ℕ) := (W m L).filter (fun l => dc l = true)
def GS (m N : ℕ) : Finset (List ℕ) := (W m N).filter (fun l => gd l = true)

theorem card_DS : ∀ m L : ℕ, (DS m L).card = m.choose L
  | m, 0 => by simp [DS, W, Finset.filter_singleton, dc]
  | 0, L + 1 => by simp [DS, W]
  | m + 1, L + 1 => by
    have e : DS (m + 1) (L + 1) = DS m (L + 1) ∪ (DS m L).image (fun t => m :: t) := by
      ext l
      cases l with
      | nil => simp [DS, mem_W]
      | cons a t =>
        simp only [DS, mem_filter, mem_W, mem_union, mem_image, dc_cons, List.length_cons,
          List.mem_cons, forall_eq_or_imp, List.cons.injEq]
        constructor
        · rintro ⟨⟨hl, ha, ht⟩, hd, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
          · left
            exact ⟨⟨hl, ha, fun x hx => lt_trans (hlt x hx) ha⟩, hd, hlt⟩
          · right
            exact ⟨t, ⟨⟨by omega, hlt⟩, hd⟩, rfl, rfl⟩
        · rintro (⟨⟨hl, ha, ht⟩, hd, hlt⟩ | ⟨u, ⟨⟨hl, hu⟩, hd⟩, rfl, rfl⟩)
          · exact ⟨⟨hl, by omega, fun x hx => by have := ht x hx; omega⟩, hd, hlt⟩
          · exact ⟨⟨by omega, by omega, fun x hx => by have := hu x hx; omega⟩, hd, hu⟩
    rw [e, card_union_of_disjoint, card_image_of_injective _ (fun x y h => by simpa using h),
      card_DS m (L + 1), card_DS m L, Nat.choose_succ_succ, add_comm]
    rw [disjoint_left]
    rintro l hl hl'
    simp only [mem_image] at hl'
    obtain ⟨u, -, rfl⟩ := hl'
    simp [DS, mem_W] at hl


def Q (m N r : ℕ) : Finset (List ℕ × List ℕ) :=
  ((range (N + 1)).filter (fun i => 3 * i + r ≤ N)).biUnion
    (fun i => DS m (3 * i + r) ×ˢ GS m (N - (3 * i + r)))

theorem mem_Q (m N r : ℕ) (hr : r < 3) (R w : List ℕ) : (R, w) ∈ Q m N r ↔
    R.length % 3 = r ∧ R.length + w.length = N ∧ (∀ x ∈ R, x < m) ∧ (∀ x ∈ w, x < m) ∧
      dc R = true ∧ gd w = true := by
  simp only [Q, DS, GS, mem_biUnion, mem_filter, mem_range, mem_product, mem_W]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
    exact ⟨by omega, by omega, h2, h5, h3, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨R.length / 3, ⟨by omega, by omega⟩, ⟨⟨by omega, h3⟩, h5⟩, ⟨by omega, h4⟩, h6⟩

theorem card_Q (m N r : ℕ) : (Q m N r).card =
    ∑ i ∈ (range (N + 1)).filter (fun i => 3 * i + r ≤ N),
      m.choose (3 * i + r) * (GS m (N - (3 * i + r))).card := by
  rw [Q, card_biUnion]
  · refine sum_congr rfl (fun i _ => ?_)
    rw [card_product, card_DS]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    rintro ⟨R, w⟩ h1 h2
    simp only [DS, mem_product, mem_filter, mem_W] at h1 h2
    omega

def f : List ℕ × List ℕ → List ℕ × List ℕ
  | (r1 :: r2 :: R, []) => (R, [r2, r1])
  | (r1 :: r2 :: R, x :: w) => if x ≤ r1 then (R, r2 :: r1 :: x :: w) else (x :: r1 :: r2 :: R, w)
  | ([], x :: w) => ([x], w)
  | p => p

def g : List ℕ × List ℕ → List ℕ × List ℕ
  | (r :: R, a :: b :: w) => if r < a ∧ a < b then (b :: a :: r :: R, w) else (R, r :: a :: b :: w)
  | (r :: R, []) => (R, [r])
  | (r :: R, [a]) => (R, [r, a])
  | p => p


theorem key (m N : ℕ) (hN : 1 ≤ N) : (Q m N 0).card = (Q m N 1).card := by
  refine card_nbij' f g ?_ ?_ ?_ ?_
  · rintro ⟨R, w⟩ hp
    simp only [mem_coe, mem_Q m N _ (by norm_num : (0:ℕ) < 3),
      mem_Q m N _ (by norm_num : (1:ℕ) < 3)] at hp ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    rcases R with _ | ⟨r1, _ | ⟨r2, R⟩⟩
    · rcases w with _ | ⟨x, w⟩
      · simp at h2; omega
      · simp only [f]
        simp at h2 h4 ⊢
        exact ⟨by omega, h4.1, h4.2, by simp [dc], gd_tail _ _ h6⟩
    · simp at h1
    · simp only [dc_cons, List.mem_cons, forall_eq_or_imp, List.length_cons] at h1 h2 h3 h5
      rcases w with _ | ⟨x, w⟩
      · simp only [f]
        simp at h2 h4 ⊢
        exact ⟨by omega, by omega, h3.2.2, ⟨h3.2.1, h3.1⟩, h5.1.1, by simp [gd]⟩
      · by_cases hx : x ≤ r1
        · simp only [f, hx, if_true]
          simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at h2 h4 ⊢
          refine ⟨by omega, by omega, h3.2.2, ⟨h3.2.1, h3.1, h4⟩, h5.1.1, ?_⟩
          rw [gd3]
          refine ⟨by omega, ?_⟩
          rw [gd_cons2 _ _ _ (by omega)]
          exact h6
        · simp only [f, hx, if_false]
          simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, dc_cons] at h2 h4 ⊢
          refine ⟨by omega, by omega, ⟨h4.1, h3⟩, h4.2, ⟨h5, ?_⟩, gd_tail _ _ h6⟩
          refine ⟨by omega, by omega, fun y hy => by have := h5.2.2 y hy; omega⟩
  · rintro ⟨R, w⟩ hp
    simp only [mem_coe, mem_Q m N _ (by norm_num : (0:ℕ) < 3),
      mem_Q m N _ (by norm_num : (1:ℕ) < 3)] at hp ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    rcases R with _ | ⟨r, R⟩
    · simp at h1
    · simp only [dc_cons, List.mem_cons, forall_eq_or_imp, List.length_cons] at h1 h2 h3 h5
      rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
      · simp only [g]
        simp at h2 ⊢
        exact ⟨by omega, by omega, h3.2, h3.1, h5.1, by simp [gd]⟩
      · simp only [g]
        simp at h2 h4 ⊢
        exact ⟨by omega, by omega, h3.2, ⟨h3.1, h4⟩, h5.1, by simp [gd]⟩
      · by_cases hab : r < a ∧ a < b
        · simp only [g, hab, and_self, if_true]
          simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, dc_cons] at h2 h4 ⊢
          refine ⟨by omega, by omega, ⟨h4.2.1, h4.1, h3⟩, h4.2.2, ⟨⟨⟨h5.1, h5.2⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
            gd_tail _ _ (gd_tail _ _ h6)⟩
          · omega
          · intro y hy; have := h5.2 y hy; omega
          · omega
          · omega
          · intro y hy; have := h5.2 y hy; omega
        · simp only [g, hab, if_false]
          simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at h2 h4 ⊢
          refine ⟨by omega, by omega, h3.2, ⟨h3.1, h4⟩, h5.1, ?_⟩
          rw [gd3]
          exact ⟨hab, h6⟩
  · rintro ⟨R, w⟩ hp
    simp only [mem_coe, mem_Q m N _ (by norm_num : (0:ℕ) < 3)] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    rcases R with _ | ⟨r1, _ | ⟨r2, R⟩⟩
    · rcases w with _ | ⟨x, _ | ⟨a, _ | ⟨b, w⟩⟩⟩
      · simp at h2; omega
      · rfl
      · rfl
      · rw [gd3] at h6
        simp only [f, g, h6.1, if_false]
    · simp at h1
    · simp only [dc_cons, List.mem_cons, forall_eq_or_imp, List.length_cons] at h1 h2 h3 h5
      rcases R with _ | ⟨r, R⟩
      · simp at h1
      simp only [List.mem_cons, forall_eq_or_imp] at h5
      rcases w with _ | ⟨x, w⟩
      · simp only [f, g, h5.1.2.1, h5.2.1, true_and, if_true]
      · by_cases hx : x ≤ r1
        · simp only [f, hx, if_true, g, h5.1.2.1, h5.2.1, true_and]
        · rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
          · simp only [f, hx, if_false, g]
          · simp only [f, hx, if_false, g]
          · rw [gd3] at h6
            simp only [f, hx, if_false, g, h6.1, if_false]
  · rintro ⟨R, w⟩ hp
    simp only [mem_coe, mem_Q m N _ (by norm_num : (1:ℕ) < 3)] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    rcases R with _ | ⟨r, R⟩
    · simp at h1
    simp only [dc_cons, List.length_cons] at h1 h5
    have key2 : ∀ u : List ℕ, f (R, r :: u) = (r :: R, u) := by
      intro u
      rcases R with _ | ⟨r1, _ | ⟨r2, R⟩⟩
      · rfl
      · simp at h1
      · have : ¬ r ≤ r1 := by have := h5.2 r1 (by simp); omega
        simp only [f, this, if_false]
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
    · exact key2 []
    · exact key2 [a]
    · by_cases hab : r < a ∧ a < b
      · simp only [g, hab, and_self, if_true]
        rcases w with _ | ⟨x, w⟩
        · rfl
        · rw [gd3] at h6
          have : x ≤ b := by omega
          simp only [f, this, if_true]
      · simp only [g, hab, if_false]
        exact key2 _


theorem core (m N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ (range (N + 1)).filter (fun i => 3 * i + 0 ≤ N),
      m.choose (3 * i + 0) * (GS m (N - (3 * i + 0))).card =
    ∑ i ∈ (range (N + 1)).filter (fun i => 3 * i + 1 ≤ N),
      m.choose (3 * i + 1) * (GS m (N - (3 * i + 1))).card := by
  rw [← card_Q, ← card_Q, key m N hN]

theorem sum_fix (m N r K : ℕ) (hK : 3 * K + r ≤ N) (hz : m < 3 * (K + 1) + r) :
    ∑ i ∈ (range (N + 1)).filter (fun i => 3 * i + r ≤ N),
      m.choose (3 * i + r) * (GS m (N - (3 * i + r))).card =
    ∑ i ∈ range (K + 1), m.choose (3 * i + r) * (GS m (N - (3 * i + r))).card := by
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_filter, mem_range]
    omega
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

theorem card_GS0 (m : ℕ) : (GS m 0).card = 1 := by
  simp [GS, W, Finset.filter_singleton, gd]

theorem ch1 (m : ℕ) : (m.choose 1 : ℚ) = (((m:ℚ) - 0)) / 1 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch2 (m : ℕ) : (m.choose 2 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1)) / 2 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch3 (m : ℕ) : (m.choose 3 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch4 (m : ℕ) : (m.choose 4 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3)) / 24 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch5 (m : ℕ) : (m.choose 5 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4)) / 120 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch6 (m : ℕ) : (m.choose 6 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5)) / 720 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch7 (m : ℕ) : (m.choose 7 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5) * ((m:ℚ) - 6)) / 5040 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch8 (m : ℕ) : (m.choose 8 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5) * ((m:ℚ) - 6) * ((m:ℚ) - 7)) / 40320 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem ch9 (m : ℕ) : (m.choose 9 : ℚ) = (((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5) * ((m:ℚ) - 6) * ((m:ℚ) - 7) * ((m:ℚ) - 8)) / 362880 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

theorem q1 (m : ℕ) :
    ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1 := by
  have e0 := core m 1 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1] at e
  linear_combination e

theorem q2 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) :
    ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2 := by
  have e0 := core m 2 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p1

theorem q3 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) :
    ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3 := by
  have e0 := core m 3 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p2

theorem q4 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) (p3 : ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3) :
    ((GS m 4).card : ℚ) = (-1/4 : ℚ) * (m:ℚ)^1 + (-5/24 : ℚ) * (m:ℚ)^2 + (3/4 : ℚ) * (m:ℚ)^3 + (17/24 : ℚ) * (m:ℚ)^4 := by
  have e0 := core m 4 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3, ch4] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p3 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6) * p1

theorem q5 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) (p3 : ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3) (p4 : ((GS m 4).card : ℚ) = (-1/4 : ℚ) * (m:ℚ)^1 + (-5/24 : ℚ) * (m:ℚ)^2 + (3/4 : ℚ) * (m:ℚ)^3 + (17/24 : ℚ) * (m:ℚ)^4) :
    ((GS m 5).card : ℚ) = (-1/2 : ℚ) * (m:ℚ)^2 + (-1/12 : ℚ) * (m:ℚ)^3 + (1/1 : ℚ) * (m:ℚ)^4 + (7/12 : ℚ) * (m:ℚ)^5 := by
  have e0 := core m 5 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3, ch4, ch5] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p4 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6) * p2 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3)) / 24) * p1

theorem q6 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) (p3 : ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3) (p4 : ((GS m 4).card : ℚ) = (-1/4 : ℚ) * (m:ℚ)^1 + (-5/24 : ℚ) * (m:ℚ)^2 + (3/4 : ℚ) * (m:ℚ)^3 + (17/24 : ℚ) * (m:ℚ)^4) (p5 : ((GS m 5).card : ℚ) = (-1/2 : ℚ) * (m:ℚ)^2 + (-1/12 : ℚ) * (m:ℚ)^3 + (1/1 : ℚ) * (m:ℚ)^4 + (7/12 : ℚ) * (m:ℚ)^5) :
    ((GS m 6).card : ℚ) = (1/6 : ℚ) * (m:ℚ)^1 + (-97/360 : ℚ) * (m:ℚ)^2 + (-37/48 : ℚ) * (m:ℚ)^3 + (41/144 : ℚ) * (m:ℚ)^4 + (53/48 : ℚ) * (m:ℚ)^5 + (349/720 : ℚ) * (m:ℚ)^6 := by
  have e0 := core m 6 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3, ch4, ch5, ch6] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p5 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6) * p3 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3)) / 24) * p2

theorem q7 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) (p3 : ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3) (p4 : ((GS m 4).card : ℚ) = (-1/4 : ℚ) * (m:ℚ)^1 + (-5/24 : ℚ) * (m:ℚ)^2 + (3/4 : ℚ) * (m:ℚ)^3 + (17/24 : ℚ) * (m:ℚ)^4) (p5 : ((GS m 5).card : ℚ) = (-1/2 : ℚ) * (m:ℚ)^2 + (-1/12 : ℚ) * (m:ℚ)^3 + (1/1 : ℚ) * (m:ℚ)^4 + (7/12 : ℚ) * (m:ℚ)^5) (p6 : ((GS m 6).card : ℚ) = (1/6 : ℚ) * (m:ℚ)^1 + (-97/360 : ℚ) * (m:ℚ)^2 + (-37/48 : ℚ) * (m:ℚ)^3 + (41/144 : ℚ) * (m:ℚ)^4 + (53/48 : ℚ) * (m:ℚ)^5 + (349/720 : ℚ) * (m:ℚ)^6) :
    ((GS m 7).card : ℚ) = (1/7 : ℚ) * (m:ℚ)^1 + (3/20 : ℚ) * (m:ℚ)^2 + (-119/180 : ℚ) * (m:ℚ)^3 + (-13/16 : ℚ) * (m:ℚ)^4 + (89/144 : ℚ) * (m:ℚ)^5 + (93/80 : ℚ) * (m:ℚ)^6 + (2017/5040 : ℚ) * (m:ℚ)^7 := by
  have e0 := core m 7 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3, ch4, ch5, ch6, ch7] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p6 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6) * p4 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3)) / 24) * p3 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5)) / 720) * p1

theorem q8 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) (p3 : ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3) (p4 : ((GS m 4).card : ℚ) = (-1/4 : ℚ) * (m:ℚ)^1 + (-5/24 : ℚ) * (m:ℚ)^2 + (3/4 : ℚ) * (m:ℚ)^3 + (17/24 : ℚ) * (m:ℚ)^4) (p5 : ((GS m 5).card : ℚ) = (-1/2 : ℚ) * (m:ℚ)^2 + (-1/12 : ℚ) * (m:ℚ)^3 + (1/1 : ℚ) * (m:ℚ)^4 + (7/12 : ℚ) * (m:ℚ)^5) (p6 : ((GS m 6).card : ℚ) = (1/6 : ℚ) * (m:ℚ)^1 + (-97/360 : ℚ) * (m:ℚ)^2 + (-37/48 : ℚ) * (m:ℚ)^3 + (41/144 : ℚ) * (m:ℚ)^4 + (53/48 : ℚ) * (m:ℚ)^5 + (349/720 : ℚ) * (m:ℚ)^6) (p7 : ((GS m 7).card : ℚ) = (1/7 : ℚ) * (m:ℚ)^1 + (3/20 : ℚ) * (m:ℚ)^2 + (-119/180 : ℚ) * (m:ℚ)^3 + (-13/16 : ℚ) * (m:ℚ)^4 + (89/144 : ℚ) * (m:ℚ)^5 + (93/80 : ℚ) * (m:ℚ)^6 + (2017/5040 : ℚ) * (m:ℚ)^7) :
    ((GS m 8).card : ℚ) = (39/112 : ℚ) * (m:ℚ)^2 + (17/240 : ℚ) * (m:ℚ)^3 + (-3347/2880 : ℚ) * (m:ℚ)^4 + (-35/48 : ℚ) * (m:ℚ)^5 + (283/288 : ℚ) * (m:ℚ)^6 + (139/120 : ℚ) * (m:ℚ)^7 + (6679/20160 : ℚ) * (m:ℚ)^8 := by
  have e0 := core m 8 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p7 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6) * p5 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3)) / 24) * p4 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5)) / 720) * p2 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5) * ((m:ℚ) - 6)) / 5040) * p1

theorem q9 (m : ℕ) (p1 : ((GS m 1).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^1) (p2 : ((GS m 2).card : ℚ) = (1/1 : ℚ) * (m:ℚ)^2) (p3 : ((GS m 3).card : ℚ) = (-1/3 : ℚ) * (m:ℚ)^1 + (1/2 : ℚ) * (m:ℚ)^2 + (5/6 : ℚ) * (m:ℚ)^3) (p4 : ((GS m 4).card : ℚ) = (-1/4 : ℚ) * (m:ℚ)^1 + (-5/24 : ℚ) * (m:ℚ)^2 + (3/4 : ℚ) * (m:ℚ)^3 + (17/24 : ℚ) * (m:ℚ)^4) (p5 : ((GS m 5).card : ℚ) = (-1/2 : ℚ) * (m:ℚ)^2 + (-1/12 : ℚ) * (m:ℚ)^3 + (1/1 : ℚ) * (m:ℚ)^4 + (7/12 : ℚ) * (m:ℚ)^5) (p6 : ((GS m 6).card : ℚ) = (1/6 : ℚ) * (m:ℚ)^1 + (-97/360 : ℚ) * (m:ℚ)^2 + (-37/48 : ℚ) * (m:ℚ)^3 + (41/144 : ℚ) * (m:ℚ)^4 + (53/48 : ℚ) * (m:ℚ)^5 + (349/720 : ℚ) * (m:ℚ)^6) (p7 : ((GS m 7).card : ℚ) = (1/7 : ℚ) * (m:ℚ)^1 + (3/20 : ℚ) * (m:ℚ)^2 + (-119/180 : ℚ) * (m:ℚ)^3 + (-13/16 : ℚ) * (m:ℚ)^4 + (89/144 : ℚ) * (m:ℚ)^5 + (93/80 : ℚ) * (m:ℚ)^6 + (2017/5040 : ℚ) * (m:ℚ)^7) (p8 : ((GS m 8).card : ℚ) = (39/112 : ℚ) * (m:ℚ)^2 + (17/240 : ℚ) * (m:ℚ)^3 + (-3347/2880 : ℚ) * (m:ℚ)^4 + (-35/48 : ℚ) * (m:ℚ)^5 + (283/288 : ℚ) * (m:ℚ)^6 + (139/120 : ℚ) * (m:ℚ)^7 + (6679/20160 : ℚ) * (m:ℚ)^8) :
    ((GS m 9).card : ℚ) = (-1/9 : ℚ) * (m:ℚ)^1 + (481/2520 : ℚ) * (m:ℚ)^2 + (12227/18144 : ℚ) * (m:ℚ)^3 + (-523/1440 : ℚ) * (m:ℚ)^4 + (-28027/17280 : ℚ) * (m:ℚ)^5 + (-163/360 : ℚ) * (m:ℚ)^6 + (2221/1728 : ℚ) * (m:ℚ)^7 + (11341/10080 : ℚ) * (m:ℚ)^8 + (99377/362880 : ℚ) * (m:ℚ)^9 := by
  have e0 := core m 9 (by norm_num)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at e0
  norm_num [card_GS0] at e0
  have e := congrArg (Nat.cast : ℕ → ℚ) e0
  push_cast at e
  try simp only [ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8, ch9] at e
  linear_combination e + ((((m:ℚ) - 0)) / 1) * p8 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2)) / 6) * p6 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3)) / 24) * p5 - ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5)) / 720) * p3 + ((((m:ℚ) - 0) * ((m:ℚ) - 1) * ((m:ℚ) - 2) * ((m:ℚ) - 3) * ((m:ℚ) - 4) * ((m:ℚ) - 5) * ((m:ℚ) - 6)) / 5040) * p2


theorem bridge (n k : ℕ) : OMA.S_oeis_a200785.T n k = (GS (k + 1) (n + 2)).card := by
  unfold OMA.S_oeis_a200785.T
  refine card_bij (fun x _ => List.ofFn (fun j => (x j : ℕ))) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [GS, mem_filter, mem_W]
    refine ⟨⟨by simp, fun y hy => ?_⟩, ?_⟩
    · rw [List.mem_ofFn] at hy
      obtain ⟨j, rfl⟩ := hy
      exact (x j).isLt
    · rw [gd_iff]
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact hx ⟨i, by omega⟩
  · intro a _ b _ h
    have := List.ofFn_injective h
    funext j
    exact Fin.ext (congrFun this j)
  · intro l hl
    simp only [GS, mem_filter, mem_W] at hl
    obtain ⟨⟨hlen, hlt⟩, hg⟩ := hl
    refine ⟨fun j => ⟨l[j.1]'(by omega), hlt _ (List.getElem_mem _)⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [gd_iff] at hg
      intro i
      exact hg i.1 (by omega)
    · apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp only [List.getElem_ofFn]

theorem general (k n : ℕ) (h1 : 3 * (k / 3) + 1 < n) (h2 : 3 * ((k + 1) / 3) < n) :
    (0 : ℤ) = (∑ i ∈ range (k / 3 + 1),
        ((k + 1).choose (3 * i + 1) : ℤ) * OMA.S_oeis_a200785.T (n - (3 * i + 1)) k) -
      ∑ i ∈ range ((k + 1) / 3 + 1),
        ((k + 1).choose (3 * i) : ℤ) * OMA.S_oeis_a200785.T (n - 3 * i) k := by
  have e := core (k + 1) (n + 2) (by omega)
  rw [sum_fix (k + 1) (n + 2) 0 ((k + 1) / 3) (by omega) (by omega),
    sum_fix (k + 1) (n + 2) 1 (k / 3) (by omega) (by omega)] at e
  simp only [add_zero] at e
  have a1 : ∑ i ∈ range (k / 3 + 1),
      ((k + 1).choose (3 * i + 1) : ℤ) * OMA.S_oeis_a200785.T (n - (3 * i + 1)) k =
      ((∑ i ∈ range (k / 3 + 1),
        (k + 1).choose (3 * i + 1) * (GS (k + 1) (n + 2 - (3 * i + 1))).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl (fun i hi => ?_)
    simp only [mem_range] at hi
    rw [bridge, show n - (3 * i + 1) + 2 = n + 2 - (3 * i + 1) by omega, Nat.cast_mul]
  have a0 : ∑ i ∈ range ((k + 1) / 3 + 1),
      ((k + 1).choose (3 * i) : ℤ) * OMA.S_oeis_a200785.T (n - 3 * i) k =
      ((∑ i ∈ range ((k + 1) / 3 + 1),
        (k + 1).choose (3 * i) * (GS (k + 1) (n + 2 - 3 * i)).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl (fun i hi => ?_)
    simp only [mem_range] at hi
    rw [bridge, show n - 3 * i + 2 = n + 2 - 3 * i by omega, Nat.cast_mul]
  rw [a1, a0, e, sub_self]

end OMA.P200785

open OMA.P200785 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200785.main := by
  refine ⟨fun k n _ h1 h2 => general k n h1 h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h := general 1 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro n hn
    have h := general 2 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro n hn
    have h := general 3 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro n hn
    have h := general 4 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro n hn
    have h := general 5 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro n hn
    have h := general 6 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro n hn
    have h := general 7 n (by norm_num; omega) (by norm_num; omega)
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    linarith
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    show ((GS (k + 1) 3).card : ℚ) = _
    rw [r3]
    push_cast
    ring
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    have r4 := q4 (k + 1) r1 r2 r3
    show ((GS (k + 1) 4).card : ℚ) = _
    rw [r4]
    push_cast
    ring
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    have r4 := q4 (k + 1) r1 r2 r3
    have r5 := q5 (k + 1) r1 r2 r3 r4
    show ((GS (k + 1) 5).card : ℚ) = _
    rw [r5]
    push_cast
    ring
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    have r4 := q4 (k + 1) r1 r2 r3
    have r5 := q5 (k + 1) r1 r2 r3 r4
    have r6 := q6 (k + 1) r1 r2 r3 r4 r5
    show ((GS (k + 1) 6).card : ℚ) = _
    rw [r6]
    push_cast
    ring
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    have r4 := q4 (k + 1) r1 r2 r3
    have r5 := q5 (k + 1) r1 r2 r3 r4
    have r6 := q6 (k + 1) r1 r2 r3 r4 r5
    have r7 := q7 (k + 1) r1 r2 r3 r4 r5 r6
    show ((GS (k + 1) 7).card : ℚ) = _
    rw [r7]
    push_cast
    ring
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    have r4 := q4 (k + 1) r1 r2 r3
    have r5 := q5 (k + 1) r1 r2 r3 r4
    have r6 := q6 (k + 1) r1 r2 r3 r4 r5
    have r7 := q7 (k + 1) r1 r2 r3 r4 r5 r6
    have r8 := q8 (k + 1) r1 r2 r3 r4 r5 r6 r7
    show ((GS (k + 1) 8).card : ℚ) = _
    rw [r8]
    push_cast
    ring
  · intro k _
    rw [bridge]
    have r1 := q1 (k + 1)
    have r2 := q2 (k + 1) r1
    have r3 := q3 (k + 1) r1 r2
    have r4 := q4 (k + 1) r1 r2 r3
    have r5 := q5 (k + 1) r1 r2 r3 r4
    have r6 := q6 (k + 1) r1 r2 r3 r4 r5
    have r7 := q7 (k + 1) r1 r2 r3 r4 r5 r6
    have r8 := q8 (k + 1) r1 r2 r3 r4 r5 r6 r7
    have r9 := q9 (k + 1) r1 r2 r3 r4 r5 r6 r7 r8
    show ((GS (k + 1) 9).card : ℚ) = _
    rw [r9]
    push_cast
    ring
