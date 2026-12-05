import OMAStatements.S_oeis_a243228

-- Problem: A243228: Number of isoscent sequences of length n with exactly two ascents;
--   Colin Barker's conjectured g.f.
--   x^4*(3 - 5*x + x^2)*(1 - x - x^2) / ((1 - x)^3*(1 - 2*x)^2*(1 - 4*x + 3*x^2 + x^3)).
-- Upstream: statements/oeis-a243228.lean (declaration OMA.S_oeis_a243228.main)
-- Original proof: @timlantin. The same construction is used here, with one image per branch.
--
-- Proof sketch. A state is (i, t) = (last entry, number of level steps so far), with i <= t + 1.
-- c m k i t counts the ways to append m more entries with exactly k further ascents; it obeys the
-- recursion of the Maple program of A242351 (next entry j in 0..t+1; j < i descent, j = i level
-- step and t grows, j > i ascent). The lists are enumerated by a Finset E with the same recursion,
-- so a(n+1) = c n 2 0 0.
-- With q = 1/(1-x), u = 1/(1-2x), r = (1-x-x^2) u, w = 1/(1-4x+3x^2+x^3), the generating functions
-- in m are, for every state,
--   k = 0:  q^(i+1),
--   k = 1:  F1 i t = q^(t+1) u r^i - q^(i+2) (1 + i x),
--   k = 2:  Bt t   = q^(t+1) r^(t+2) w (1-2x) - r u q^(t+1) - (t+2) x q^(t+2) u - x^2 q^(t+2) u^2 + x q^3
--           (from the state i = 0).
-- Each closed form satisfies the functional equation given by the recursion (geometric sums over j;
-- the identities are linear combinations of the relations defining q, u, w), so the coefficients
-- agree by induction on m. Finally sum a(n) x^n = x * Bt 0, which is the conjectured function.

namespace OMA.P243228
open OMA.S_oeis_a243228 Finset

def valid (i t : ℕ) (l : List ℕ) : Prop :=
  ∀ n < l.length, l.getD n 0 ≤ 1 + t + levels (i :: l.take (n + 1))

theorem valid_cons (i t j : ℕ) (l : List ℕ) :
    valid i t (j :: l) ↔
      j ≤ 1 + t + (if i = j then 1 else 0) ∧ valid j (t + if i = j then 1 else 0) l := by
  unfold valid
  constructor
  · intro h
    refine ⟨?_, fun n hn => ?_⟩
    · have := h 0 (by simp)
      simpa [levels] using this
    · have := h (n + 1) (by simpa using hn)
      simp only [List.getD_cons_succ, List.take_succ_cons, levels] at this
      omega
  · rintro ⟨h0, h⟩ n hn
    cases n with
    | zero => simpa [levels] using h0
    | succ n =>
      have := h n (by simpa using hn)
      simp only [List.getD_cons_succ, List.take_succ_cons, levels]
      omega

def c : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, _, _ => if k = 0 then 1 else 0
  | m + 1, k, i, t => ∑ j ∈ range (t + 2),
      if j < i then c m k j t else if j = i then c m k j (t + 1)
      else if k = 0 then 0 else c m (k - 1) j t

def E : ℕ → ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, k, _, _ => if k = 0 then {[]} else ∅
  | m + 1, k, i, t => (range (t + 2)).biUnion fun j =>
      (if j < i then E m k j t else if j = i then E m k j (t + 1)
       else if k = 0 then ∅ else E m (k - 1) j t).image (List.cons j)

theorem mem_E (m : ℕ) : ∀ (k i t : ℕ) (l : List ℕ), i ≤ t + 1 →
    (l ∈ E m k i t ↔ l.length = m ∧ valid i t l ∧ ascents (i :: l) = k) := by
  induction m with
  | zero =>
    intro k i t l _
    cases l <;> by_cases hk : k = 0 <;> simp [E, valid, ascents, hk, eq_comm]
  | succ m ih =>
    intro k i t l hi
    cases l with
    | nil => simp [E]
    | cons j l =>
      rw [E, valid_cons, ascents]
      simp only [mem_biUnion, mem_range, mem_image, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, exists_eq_right_right]
      by_cases hj : j ≤ t + 1
      · by_cases hd : j < i
        · rw [if_pos hd, if_neg (by omega : i ≠ j), if_neg (by omega : ¬i < j), ih _ _ _ _ (by omega)]
          simp only [zero_add, add_zero, show j < t + 2 by omega, show j ≤ 1 + t by omega, true_and]
        · by_cases he : j = i
          · subst j
            simp only [lt_irrefl, if_false, if_true, zero_add]
            rw [ih _ _ _ _ (by omega)]
            simp only [show i < t + 2 by omega, show i ≤ 1 + t + 1 by omega, true_and]
          · rw [if_neg hd, if_neg he, if_neg (by omega : i ≠ j), if_pos (by omega : i < j)]
            by_cases hk : k = 0
            · simp [hk]
            · rw [if_neg hk, ih _ _ _ _ (by omega)]
              simp only [add_zero, show j < t + 2 by omega, show j ≤ 1 + t by omega, true_and]
              have ha : ascents (j :: l) = k - 1 ↔ 1 + ascents (j :: l) = k := by omega
              rw [ha]
      · have he : i ≠ j := by omega
        simp only [if_neg he, add_zero]
        omega

theorem card_E (m : ℕ) : ∀ (k i t : ℕ), i ≤ t + 1 → (E m k i t).card = c m k i t := by
  induction m with
  | zero => intro k i t _; by_cases hk : k = 0 <;> simp [E, c, hk]
  | succ m ih =>
    intro k i t hi
    rw [E, c, card_biUnion]
    · refine sum_congr rfl fun j hj => ?_
      rw [card_image_of_injective _ List.cons_injective]
      rw [mem_range] at hj
      split_ifs <;> first | exact ih _ _ _ (by omega) | rfl
    · intro x _ y _ hxy
      apply Finset.disjoint_left.2
      intro l hx hy
      obtain ⟨_, _, rfl⟩ := mem_image.1 hx
      obtain ⟨_, _, h⟩ := mem_image.1 hy
      exact hxy (List.cons.inj h.symm).1

theorem a_zero : a 0 = 0 := by
  unfold a
  have : {s : List ℕ | s.length = 0 ∧ IsIsoscent s ∧ ascents s = 2} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, _, h2⟩
    rw [List.length_eq_zero_iff] at h
    subst h
    simp [ascents] at h2
  rw [this, Set.ncard_empty]

theorem a_succ (n : ℕ) : a (n + 1) = c n 2 0 0 := by
  unfold a
  have : {s : List ℕ | s.length = n + 1 ∧ IsIsoscent s ∧ ascents s = 2} =
      ↑((E n 2 0 0).image (List.cons 0)) := by
    ext s
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      cases s with
      | nil => simp at h1
      | cons j l =>
        have hj : j = 0 := by simpa using h2
        subst hj
        refine ⟨l, (mem_E n 2 0 0 l (by omega)).2 ⟨by simpa using h1, ?_, h4⟩, rfl⟩
        intro k hk
        have := h3 (k + 1) (by simpa using hk)
        simpa using this
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨a1, a2, a3⟩ := (mem_E n 2 0 0 l (by omega)).1 hl
      refine ⟨by simp [a1], ⟨by simp, ?_⟩, a3⟩
      intro k hk
      cases k with
      | zero => simp
      | succ k =>
        have := a2 k (by simpa using hk)
        simpa using this
  rw [this, Set.ncard_coe_finset, card_image_of_injective _ (List.cons_injective), card_E n 2 0 0 (by omega)]


def F1 {R : Type*} [CommRing R] (x q u : R) (i t : ℕ) : R :=
  q ^ (t + 1) * u * ((1 - x - x ^ 2) * u) ^ i - q ^ (i + 2) * (1 + (i : R) * x)

def Bt {R : Type*} [CommRing R] (x q u w : R) (t : ℕ) : R :=
  q ^ (t + 1) * ((1 - x - x ^ 2) * u) ^ (t + 2) * w * (1 - 2 * x)
    - (1 - x - x ^ 2) * u * u * q ^ (t + 1) - x * q ^ (t + 2) * u * ((t : R) + 2)
    - x ^ 2 * q ^ (t + 2) * u ^ 2 + x * q ^ 3

theorem K0 {R : Type*} [CommRing R] (x q : R) (hq : q * (1 - x) = 1) (n : ℕ) :
    x * ∑ j ∈ range n, q ^ (j + 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; linear_combination (-(q ^ n)) * hq

theorem K1 {A : Type*} [CommRing A] (x q u : A) (hq : q * (1 - x) = 1)
    (hu : u * (1 - 2 * x) = 1) (i t : ℕ) :
    x * ∑ j ∈ range i, F1 x q u j t =
      q ^ (t + 2) * (((1 - x - x ^ 2) * u) ^ i - 1) - x * (i : A) * q ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [F1]
    push_cast
    linear_combination (-q ^ t*((1 - x - x ^ 2) * u) ^ i*q*u*x + q ^ i*(i : A)*q*x) * hq + (-q ^
      t*((1 - x - x ^ 2) * u) ^ i*q^2) * hu

theorem K3 {A : Type*} [CommRing A] (x q u : A) (hq : q * (1 - x) = 1)
    (hu : u * (1 - 2 * x) = 1) (i t : ℕ) :
    F1 x q u i t = x * F1 x q u i (t + 1)
      + (q ^ (t + 2) * (((1 - x - x ^ 2) * u) ^ i - 1) - x * (i : A) * q ^ (i + 1))
      + (q ^ (t + 2) - q ^ (i + 1)) := by
  simp only [F1]
  linear_combination (-q ^ t*((1 - x - x ^ 2) * u) ^ i*q*u - q ^ i*(i : A)*q*x - q ^ i*q) * hq +
    (q ^ t*((1 - x - x ^ 2) * u) ^ i*q^2) * hu

theorem K4 {A : Type*} [CommRing A] (x q u w : A) (hq : q * (1 - x) = 1)
    (hu : u * (1 - 2 * x) = 1) (hw : w * (1 - 4 * x + 3 * x ^ 2 + x ^ 3) = 1) (t : ℕ) :
    4 * Bt x q u w t = 4 * (x * Bt x q u w (t + 1)
      + (q ^ (t + 2) * (((1 - x - x ^ 2) * u) ^ (t + 2) - 1)
          - x * ((t + 2 : ℕ) : A) * q ^ (t + 2 + 1))
      - x * F1 x q u 0 t) := by
  simp only [F1, Bt]
  push_cast
  linear_combination (8*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^3*w*x^7 + 28*q ^ t*((1 - x - x ^ 2) *
    u) ^ t*q*u^3*w*x^6 + 16*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^3*w*x^5 - 24*q ^ t*((1 - x - x ^
    2) * u) ^ t*q*u^3*w*x^4 - 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^3*w*x^3 + 20*q ^ t*((1 - x -
    x ^ 2) * u) ^ t*q*u^3*w*x^2 - 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^3*w + 8*q ^ t*((1 - x - x
    ^ 2) * u) ^ t*q*u^2*w + 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^2*x^3 + 12*q ^ t*((1 - x - x ^
    2) * u) ^ t*q*u^2*x^2 + 8*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^2*x - 8*q ^ t*((1 - x - x ^ 2)
    * u) ^ t*q*u^2 - 9*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u*w + 2*q ^ t*((1 - x - x ^ 2) * u) ^
    t*q*w*x + 9*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*w - 8*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w*x^6
    - 36*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w*x^5 - 52*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w*x^4
    - 28*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w*x^3 - 24*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w*x^2
    - 44*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w*x + 36*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^3*w + 8*q
    ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x^4 + 20*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x^3 + 4*q
    ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x^2 - 8*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x - 64*q ^
    t*((1 - x - x ^ 2) * u) ^ t*u^2*w - 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*x^2 - 16*q ^ t*((1
    - x - x ^ 2) * u) ^ t*u^2*x + 8*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2 + 58*q ^ t*((1 - x - x ^
    2) * u) ^ t*u*w - 8*q ^ t*((1 - x - x ^ 2) * u) ^ t*w*x - 38*q ^ t*((1 - x - x ^ 2) * u) ^
    t*w - 4*q ^ t*q^2*(t : A)*u*x + 4*q ^ t*q^2*(t : A)*u - 4*q ^ t*q^2*(t : A) - 4*q ^
    t*q^2*u^2*x^2 - 4*q ^ t*q^2*u^2*x + 4*q ^ t*q^2*u^2 - 12*q ^ t*q^2*u*x + 4*q ^ t*q^2*u - 8*q
    ^ t*q^2 + 4*q ^ t*q*u^2*x^2 + 16*q ^ t*q*u^2*x - 8*q ^ t*q*u^2 + 12*q ^ t*q*u - 8*q ^ t*u^2*x
    + 4*q ^ t*u^2 - 4*q ^ t*u + 4*q^2*x) * hq + (4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q^2*u^2*w -
    4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q^2*u*w + 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q^2*u - 2*q ^
    t*((1 - x - x ^ 2) * u) ^ t*q^2*w*x^2 - 7*q ^ t*((1 - x - x ^ 2) * u) ^ t*q^2*w*x + 9*q ^
    t*((1 - x - x ^ 2) * u) ^ t*q^2*w - 40*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u^2*w + 36*q ^ t*((1
    - x - x ^ 2) * u) ^ t*q*u*w - 16*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u + 8*q ^ t*((1 - x - x ^
    2) * u) ^ t*q*w*x^2 + 28*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*w*x - 47*q ^ t*((1 - x - x ^ 2) *
    u) ^ t*q*w + 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x^5 + 20*q ^ t*((1 - x - x ^ 2) * u) ^
    t*u^2*w*x^4 + 36*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x^3 + 32*q ^ t*((1 - x - x ^ 2) * u) ^
    t*u^2*w*x^2 + 28*q ^ t*((1 - x - x ^ 2) * u) ^ t*u^2*w*x + 36*q ^ t*((1 - x - x ^ 2) * u) ^
    t*u^2*w - 2*q ^ t*((1 - x - x ^ 2) * u) ^ t*u*w*x^4 - 15*q ^ t*((1 - x - x ^ 2) * u) ^
    t*u*w*x^3 - 35*q ^ t*((1 - x - x ^ 2) * u) ^ t*u*w*x^2 - 34*q ^ t*((1 - x - x ^ 2) * u) ^
    t*u*w*x - 29*q ^ t*((1 - x - x ^ 2) * u) ^ t*u*w + 2*q ^ t*((1 - x - x ^ 2) * u) ^ t*u*x +
    9*q ^ t*((1 - x - x ^ 2) * u) ^ t*u + q ^ t*((1 - x - x ^ 2) * u) ^ t*w*x^3 + 3*q ^ t*((1 - x
    - x ^ 2) * u) ^ t*w*x^2 + 4*q ^ t*((1 - x - x ^ 2) * u) ^ t*w*x + 39*q ^ t*((1 - x - x ^ 2) *
    u) ^ t*w - q ^ t*((1 - x - x ^ 2) * u) ^ t - 4*q ^ t*q^3*(t : A) - 4*q ^ t*q^3*u - 8*q ^
    t*q^3 + 4*q ^ t*q^2*(t : A) + 12*q ^ t*q^2*u + 4*q ^ t*q^2 - 16*q ^ t*q*u + 4*q ^ t*u) * hu +
    (-4*q ^ t*((1 - x - x ^ 2) * u) ^ t*q^2*u + 16*q ^ t*((1 - x - x ^ 2) * u) ^ t*q*u + q ^
    t*((1 - x - x ^ 2) * u) ^ t*u^2 - 10*q ^ t*((1 - x - x ^ 2) * u) ^ t*u + q ^ t*((1 - x - x ^
    2) * u) ^ t) * hw

theorem K5 {A : Type*} [CommRing A] (x q u w : A) (hq : q * (1 - x) = 1)
    (hu : u * (1 - 2 * x) = 1) (hw : w * (1 - 4 * x + 3 * x ^ 2 + x ^ 3) = 1) :
    x * Bt x q u w 0 * ((1 - x) ^ 3 * (1 - 2 * x) ^ 2 * (1 - 4 * x + 3 * x ^ 2 + x ^ 3)) =
      x ^ 4 * (3 - 5 * x + x ^ 2) * (1 - x - x ^ 2) := by
  simp only [Bt]
  push_cast
  linear_combination (4*q^2*x^9 - 39*q^2*x^7 + 85*q^2*x^6 - 81*q^2*x^5 + 40*q^2*x^4 - 10*q^2*x^3
    + q^2*x^2 - 4*q*u^2*x^10 + 39*q*u^2*x^8 - 85*q*u^2*x^7 + 81*q*u^2*x^6 - 40*q*u^2*x^5 +
    10*q*u^2*x^4 - q*u^2*x^3 - 8*q*u*x^9 + 78*q*u*x^7 - 170*q*u*x^6 + 162*q*u*x^5 - 80*q*u*x^4 +
    20*q*u*x^3 - 2*q*u*x^2 - 4*q*x^8 - 4*q*x^7 + 35*q*x^6 - 50*q*x^5 + 31*q*x^4 - 9*q*x^3 + q*x^2
    - 8*u^2*w*x^13 - 12*u^2*w*x^12 + 94*u^2*w*x^11 - 41*u^2*w*x^10 - 265*u^2*w*x^9 +
    390*u^2*w*x^8 - 13*u^2*w*x^7 - 434*u^2*w*x^6 + 486*u^2*w*x^5 - 267*u^2*w*x^4 + 83*u^2*w*x^3 -
    14*u^2*w*x^2 + u^2*w*x + 4*u^2*x^10 + 8*u^2*x^9 - 39*u^2*x^8 + 11*u^2*x^7 + 93*u^2*x^6 -
    157*u^2*x^5 + 120*u^2*x^4 - 50*u^2*x^3 + 11*u^2*x^2 - u^2*x + 8*u*x^8 + 8*u*x^7 - 70*u*x^6 +
    100*u*x^5 - 62*u*x^4 + 18*u*x^3 - 2*u*x^2 + 4*x^7 + 8*x^6 - 27*x^5 + 23*x^4 - 8*x^3 + x^2) *
    hq + (4*u*w*x^12 + 8*u*w*x^11 - 43*u*w*x^10 - u*w*x^9 + 132*u*w*x^8 - 129*u*w*x^7 -
    58*u*w*x^6 + 188*u*w*x^5 - 149*u*w*x^4 + 59*u*w*x^3 - 12*u*w*x^2 + u*w*x - 2*u*x^9 - 5*u*x^8
    + 17*u*x^7 + 3*u*x^6 - 45*u*x^5 + 56*u*x^4 - 32*u*x^3 + 9*u*x^2 - u*x - 2*w*x^11 - 5*w*x^10 +
    19*w*x^9 + 10*w*x^8 - 61*w*x^7 + 34*w*x^6 + 46*w*x^5 - 71*w*x^4 + 39*w*x^3 - 10*w*x^2 + w*x +
    x^8 - x^7 - 13*x^6 + 27*x^5 - 14*x^4 - 4*x^3 + 5*x^2 - x) * hu + (-2*x^8 + x^7 + 8*x^6 -
    8*x^5 - 6*x^4 + 12*x^3 - 6*x^2 + x) * hw

open PowerSeries

noncomputable def qq : PowerSeries ℚ := (1 - X)⁻¹
noncomputable def uu : PowerSeries ℚ := (1 - 2 * X)⁻¹
noncomputable def ww : PowerSeries ℚ := (1 - 4 * X + 3 * X ^ 2 + X ^ 3)⁻¹

theorem hqq : qq * (1 - (X : PowerSeries ℚ)) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
theorem huu : uu * (1 - 2 * (X : PowerSeries ℚ)) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
theorem hww : ww * (1 - 4 * (X : PowerSeries ℚ) + 3 * X ^ 2 + X ^ 3) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

theorem four_ne : (4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h2 : PowerSeries.constantCoeff (4 : PowerSeries ℚ) = (4 : ℚ) := map_ofNat _ 4
  rw [h, map_zero] at h2
  norm_num at h2

theorem key0 (i : ℕ) : qq ^ (i + 1) = 1 + X * ∑ j ∈ range (i + 1), qq ^ (j + 1) := by
  linear_combination -(K0 X qq hqq (i + 1))

theorem keyF (i t : ℕ) (hi : i ≤ t + 1) :
    F1 X qq uu i t = X * (∑ j ∈ range i, F1 X qq uu j t + F1 X qq uu i (t + 1)
      + ∑ j ∈ Ico (i + 1) (t + 2), qq ^ (j + 1)) := by
  rw [sum_Ico_eq_sub _ (show i + 1 ≤ t + 2 by omega)]
  linear_combination K3 X qq uu hqq huu i t - K1 X qq uu hqq huu i t - K0 X qq hqq (t + 2) + K0 X qq hqq (i + 1)

theorem keyB (t : ℕ) :
    Bt X qq uu ww t = X * (Bt X qq uu ww (t + 1) + ∑ j ∈ Ico 1 (t + 2), F1 X qq uu j t) := by
  rw [sum_Ico_eq_sub _ (show 1 ≤ t + 2 by omega), sum_range_one]
  apply mul_left_cancel₀ four_ne
  linear_combination K4 X qq uu ww hqq huu hww t - 4 * K1 X qq uu hqq huu (t + 2) t

theorem c_succ (m k i t : ℕ) (hi : i ≤ t + 1) :
    c (m + 1) k i t = ∑ j ∈ range i, c m k j t + c m k i (t + 1)
      + ∑ j ∈ Ico (i + 1) (t + 2), (if k = 0 then 0 else c m (k - 1) j t) := by
  rw [c, ← sum_range_add_sum_Ico _ (show i + 1 ≤ t + 2 by omega), sum_range_succ]
  congr 1
  · congr 1
    · exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
    · simp
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [if_neg (by omega), if_neg (by omega)]

theorem C0 (m : ℕ) : ∀ i t : ℕ, i ≤ t + 1 → (c m 0 i t : ℚ) = coeff m (qq ^ (i + 1)) := by
  induction m with
  | zero => intro i t _; rw [key0 i]; simp [c]
  | succ m ih =>
    intro i t hi
    rw [c_succ m 0 i t hi, key0 i, map_add, coeff_succ_X_mul, map_sum, sum_range_succ]
    simp only [if_true, sum_const_zero, add_zero, coeff_one]
    push_cast
    rw [ih i (t + 1) (by omega), sum_congr rfl fun j hj => ih j t (by have := mem_range.1 hj; omega)]
    simp

theorem C1 (m : ℕ) : ∀ i t : ℕ, i ≤ t + 1 → (c m 1 i t : ℚ) = coeff m (F1 X qq uu i t) := by
  induction m with
  | zero => intro i t hi; rw [keyF i t hi]; simp [c]
  | succ m ih =>
    intro i t hi
    rw [c_succ m 1 i t hi, keyF i t hi, coeff_succ_X_mul, map_add, map_add, map_sum, map_sum]
    simp only [if_neg one_ne_zero, Nat.sub_self]
    push_cast
    rw [ih i (t + 1) (by omega), sum_congr rfl fun j hj => ih j t (by have := mem_range.1 hj; omega),
      sum_congr rfl fun j hj => C0 m j t (by have := mem_Ico.1 hj; omega)]

theorem C2 (m : ℕ) : ∀ t : ℕ, (c m 2 0 t : ℚ) = coeff m (Bt X qq uu ww t) := by
  induction m with
  | zero => intro t; rw [keyB t]; simp [c]
  | succ m ih =>
    intro t
    rw [c_succ m 2 0 t (by omega), keyB t, coeff_succ_X_mul, map_add, map_sum]
    simp only [range_zero, sum_empty, zero_add, if_neg (show (2 : ℕ) ≠ 0 by norm_num),
      show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    rw [ih (t + 1), sum_congr rfl fun j hj => C1 m j t (by have := mem_Ico.1 hj; omega)]

theorem gfQ : PowerSeries.mk (fun n => (a n : ℚ)) = X * Bt X qq uu ww 0 := by
  ext n
  cases n with
  | zero => simp [a_zero]
  | succ n => rw [coeff_mk, a_succ, coeff_succ_X_mul, C2]

end OMA.P243228

theorem OMA.solution : type_of% @OMA.S_oeis_a243228.main := by
  have hinj : Function.Injective (PowerSeries.map (Int.castRingHom ℚ)) := by
    intro f g h
    ext n
    have := congrArg (PowerSeries.coeff n) h
    simpa using this
  have hm : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => (OMA.S_oeis_a243228.a n : ℤ)) =
      PowerSeries.mk fun n => (OMA.S_oeis_a243228.a n : ℚ) := by
    ext n
    simp
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, hm, PowerSeries.map_X]
  rw [OMA.P243228.gfQ]
  exact OMA.P243228.K5 _ _ _ _ OMA.P243228.hqq OMA.P243228.huu OMA.P243228.hww
