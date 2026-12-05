import OMAStatements.S_oeis_a253490
import Mathlib

/-! Proof outline. An array is valid iff every pair of consecutive rows satisfies the horizontal
condition and every triple of consecutive rows the vertical and antidiagonal ones, so valid arrays
are counted row by row: the number of ways to finish an array depends only on its last two rows.
Rows are coded by 0..80 (base 3 digits), and the count of completions with t more rows is the
recursive function `G t a b` on codes, which the kernel evaluates directly (it shares repeated
subterms, so this is a table of 8 * 81 * 81 entries). The kernel checks, for every pair of last
rows, the relation G 7 + 11 G 5 = 6 G 6 + 6 G 4; since G (t + 1) a b is a sum of values G t b c,
the same relation propagates to all later t, and summing over the first two rows gives
a(k) + 11 a(k - 2) = 6 a(k - 1) + 6 a(k - 3) for k >= 8. Together with a(1..7), also computed by
the kernel, this gives the closed form for n > 4 and the generating function. -/

namespace OMA.Helpers_a253490

open OMA.S_oeis_a253490 Finset PowerSeries

abbrev Row := Fin 4 → Fin 3

/-- The block value of rows p, q at columns j, j', as in `blockValue`. -/
def bv (p q : Row) (j j' : Fin 4) : ℤ :=
  ((p j).val : ℤ) + ((q j').val : ℤ) - ((p j').val : ℤ) - ((q j).val : ℤ)

/-- Horizontal condition for two consecutive rows. -/
def Hr (p q : Row) : Prop := bv p q 0 1 ≤ bv p q 1 2 ∧ bv p q 1 2 ≤ bv p q 2 3

/-- Vertical and antidiagonal conditions for three consecutive rows. -/
def Vt (p q r : Row) : Prop :=
  bv p q 0 1 ≤ bv q r 0 1 ∧ bv p q 1 2 ≤ bv q r 1 2 ∧ bv p q 2 3 ≤ bv q r 2 3 ∧
    bv p q 1 2 ≤ bv q r 0 1 ∧ bv p q 2 3 ≤ bv q r 1 2

instance (p q : Row) : Decidable (Hr p q) := by unfold Hr; infer_instance

instance (p q r : Row) : Decidable (Vt p q r) := by unfold Vt; infer_instance

/-! ### Validity row by row -/

def HP {m : ℕ} (x : Fin m → Row) : Prop :=
  ∀ i (h : i + 1 < m), Hr (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩)

def VP {m : ℕ} (x : Fin m → Row) : Prop :=
  ∀ i (h : i + 2 < m), Vt (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) (x ⟨i + 2, h⟩)

lemma hor_iff {m : ℕ} (x : Fin m → Fin 4 → Fin 3) : Horizontal x ↔ HP x := by
  constructor
  · intro h i hi
    exact ⟨h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl 0 1 2 rfl rfl, h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl 1 2 3 rfl rfl⟩
  · intro h i i' hi j j' j'' hj hj'
    obtain ⟨i, hi0⟩ := i
    obtain ⟨i', hi1⟩ := i'
    obtain ⟨j, hj0⟩ := j
    obtain ⟨j', hj1⟩ := j'
    obtain ⟨j'', hj2⟩ := j''
    simp only at hi hj hj'
    subst hi hj hj'
    have H := h i hi1
    have hj : j < 2 := by omega
    interval_cases j
    · exact H.1
    · exact H.2

lemma ver_iff {m : ℕ} (x : Fin m → Fin 4 → Fin 3) : (Vertical x ∧ Antidiagonal x) ↔ VP x := by
  constructor
  · rintro ⟨hv, ha⟩ i hi
    exact ⟨hv ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl 0 1 rfl,
      hv ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl 1 2 rfl,
      hv ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl 2 3 rfl,
      ha ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl 0 1 2 rfl rfl,
      ha ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl 1 2 3 rfl rfl⟩
  · intro h
    constructor
    · intro i i' i'' hi hi' j j' hj
      obtain ⟨i, hi0⟩ := i
      obtain ⟨i', hi1⟩ := i'
      obtain ⟨i'', hi2⟩ := i''
      obtain ⟨j, hj0⟩ := j
      obtain ⟨j', hj1⟩ := j'
      simp only at hi hi' hj
      subst hi hi' hj
      have H := h i hi2
      have hj : j < 3 := by omega
      interval_cases j
      · exact H.1
      · exact H.2.1
      · exact H.2.2.1
    · intro i i' i'' hi hi' j j' j'' hj hj'
      obtain ⟨i, hi0⟩ := i
      obtain ⟨i', hi1⟩ := i'
      obtain ⟨i'', hi2⟩ := i''
      obtain ⟨j, hj0⟩ := j
      obtain ⟨j', hj1⟩ := j'
      obtain ⟨j'', hj2⟩ := j''
      simp only at hi hi' hj hj'
      subst hi hi' hj hj'
      have H := h i hi2
      have hj : j < 2 := by omega
      interval_cases j
      · exact H.2.2.2.1
      · exact H.2.2.2.2

/-- The conditions on the rows after the first two, given the first two rows p, q. -/
def OK : (t : ℕ) → Row → Row → (Fin t → Row) → Prop
  | 0, _, _, _ => True
  | t + 1, p, q, y => (Vt p q (y 0) ∧ Hr q (y 0)) ∧ OK t q (y 0) (Fin.tail y)

instance decOK : ∀ (t : ℕ) (p q : Row) (y : Fin t → Row), Decidable (OK t p q y)
  | 0, _, _, _ => instDecidableTrue
  | t + 1, _, _, _ => @instDecidableAnd _ _ _ (decOK t _ _ _)

lemma chain : ∀ (t : ℕ) (x : Fin (t + 2) → Row),
    (HP x ∧ VP x) ↔ Hr (x 0) (x 1) ∧ OK t (x 0) (x 1) (Fin.tail (Fin.tail x)) := by
  intro t
  induction t with
  | zero =>
    intro x
    constructor
    · rintro ⟨h, _⟩
      exact ⟨h 0 (by omega), trivial⟩
    · rintro ⟨h, _⟩
      refine ⟨fun i hi => ?_, fun i hi => absurd hi (by omega)⟩
      obtain rfl : i = 0 := by omega
      exact h
  | succ t ih =>
    intro x
    have e := ih (Fin.tail x)
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := e.mp ⟨fun i hi => h1 (i + 1) (by omega), fun i hi => h2 (i + 1) (by omega)⟩
      exact ⟨h1 0 (by omega), ⟨h2 0 (by omega), h3.1⟩, h3.2⟩
    · rintro ⟨a, ⟨b, c⟩, d⟩
      obtain ⟨h1, h2⟩ := e.mpr ⟨c, d⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact a
        | succ i => exact h1 i (by omega)
      · cases i with
        | zero => exact b
        | succ i => exact h2 i (by omega)

/-! ### Counting -/

lemma fib {m : ℕ} (R : Row → (Fin m → Row) → Prop) [∀ c y, Decidable (R c y)] :
    ((univ : Finset (Fin (m + 1) → Row)).filter (fun x => R (x 0) (Fin.tail x))).card =
      ∑ c : Row, ((univ : Finset (Fin m → Row)).filter (fun y => R c y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Row => x 0) (t := Finset.univ)
    (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy.2]; exact hy.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    exact hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

/-- The number of ways to add t rows after the rows p, q. -/
def CC (t : ℕ) (p q : Row) : ℕ := ((univ : Finset (Fin t → Row)).filter (fun y => OK t p q y)).card

lemma CC_zero (p q : Row) : CC 0 p q = 1 := by
  unfold CC
  rw [Finset.card_filter, Fintype.sum_unique]
  rfl

lemma CC_succ (t : ℕ) (p q : Row) :
    CC (t + 1) p q = ∑ r : Row, if Vt p q r ∧ Hr q r then CC t q r else 0 := by
  unfold CC
  refine (fib (fun r z => (Vt p q r ∧ Hr q r) ∧ OK t q r z)).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · congr 1
    ext z; simp [h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z _ ⟨h1, _⟩
    exact h h1

/-- The number of valid arrays of t + 2 rows starting with the rows p, q. -/
def K (t : ℕ) (p q : Row) : ℕ := if Hr p q then CC t p q else 0

lemma K_zero (p q : Row) : K 0 p q = if Hr p q then 1 else 0 := by
  unfold K; rw [CC_zero]

lemma K_succ (t : ℕ) (p q : Row) :
    K (t + 1) p q = if Hr p q then ∑ r : Row, (if Vt p q r then K t q r else 0) else 0 := by
  unfold K
  split_ifs with h
  · rw [CC_succ]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : Vt p q r <;> by_cases h2 : Hr q r <;> simp [h1, h2]
  · rfl

lemma a_eq (t : ℕ) : a (t + 1) = ∑ p : Row, ∑ q : Row, K t p q := by
  classical
  unfold a
  have e : ∀ x : Fin (t + 2) → Fin 4 → Fin 3, (Horizontal x ∧ Vertical x ∧ Antidiagonal x) ↔
      Hr (x 0) (x 1) ∧ OK t (x 0) (x 1) (Fin.tail (Fin.tail x)) := fun x => by
    rw [hor_iff, ver_iff]; exact chain t x
  rw [Finset.filter_congr (fun x _ => e x)]
  refine (fib (fun p z => Hr p (z 0) ∧ OK t p (z 0) (Fin.tail z))).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (fib (fun q w => Hr p q ∧ OK t p q w)).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold K CC
  split_ifs with h
  · congr 1
    ext z; simp [h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z _ ⟨h1, _⟩
    exact h h1

/-! ### Codes -/

/-- The row with base 3 digits of c. -/
def dec (c : ℕ) : Row := fun j => ⟨c / 3 ^ j.val % 3, Nat.mod_lt _ (by norm_num)⟩

def code (r : Row) : ℕ := (r 0).val + 3 * (r 1).val + 9 * (r 2).val + 27 * (r 3).val

lemma code_dec : ∀ c < 81, code (dec c) = c := by decide +kernel

lemma dec_code (r : Row) : dec (code r) = r := by
  funext j
  apply Fin.ext
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  fin_cases j <;> simp [dec, code] <;> omega

lemma sum_row (f : Row → ℕ) : ∑ r : Row, f r = ∑ c ∈ range 81, f (dec c) := by
  refine Finset.sum_nbij' code dec ?_ ?_ ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_range, code]
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    have h2 := (r 2).isLt
    have h3 := (r 3).isLt
    omega
  · intro c _; exact Finset.mem_univ _
  · intro r _; exact dec_code r
  · intro c hc; exact code_dec c (Finset.mem_range.mp hc)
  · intro r _; rw [dec_code]

lemma sum_range_list (n : ℕ) (f : ℕ → ℕ) : ∑ c ∈ range n, f c = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

def dg (c j : ℕ) : ℕ := c / 3 ^ j % 3

/-- The block value of the rows coded a, b at columns j, j + 1. -/
def ev (a b j : ℕ) : ℤ := (dg a j : ℤ) + (dg b (j + 1) : ℤ) - (dg a (j + 1) : ℤ) - (dg b j : ℤ)

/-- For codes a, b, c, d: ev a b j is at most ev c d k. -/
def le4 (a b j c d k : ℕ) : Bool :=
  Nat.ble (dg a j + dg b (j + 1) + dg c (k + 1) + dg d k) (dg c k + dg d (k + 1) + dg a (j + 1) + dg b j)

lemma le4_iff (a b j c d k : ℕ) : le4 a b j c d k = true ↔ ev a b j ≤ ev c d k := by
  unfold le4 ev
  rw [Nat.ble_eq]
  omega

def horB (a b : ℕ) : Bool := le4 a b 0 a b 1 && le4 a b 1 a b 2

def vtB (a b c : ℕ) : Bool :=
  le4 a b 0 b c 0 && le4 a b 1 b c 1 && le4 a b 2 b c 2 && le4 a b 1 b c 0 && le4 a b 2 b c 1

lemma hr_iff (a b : ℕ) : Hr (dec a) (dec b) ↔ horB a b = true := by
  simp only [horB, Bool.and_eq_true, le4_iff]
  exact Iff.rfl

lemma vt_iff (a b c : ℕ) : Vt (dec a) (dec b) (dec c) ↔ vtB a b c = true := by
  simp only [vtB, Bool.and_eq_true, le4_iff, and_assoc]
  exact Iff.rfl

/-- The codes c of the rows that may follow the row coded b horizontally. -/
def HL (b : ℕ) : List ℕ := (List.range 81).filter (horB b)

/-- The number of valid arrays of t + 2 rows starting with the rows coded a, b. -/
def G : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if horB a b then 1 else 0
  | t + 1, a, b => if horB a b then (((HL b).filter (vtB a b)).map (G t b)).sum else 0

lemma G_hor (t b c : ℕ) (h : horB b c = false) : G t b c = 0 := by
  cases t <;> simp [G, h]

lemma sum_ite_filter (L : List ℕ) (P Q : ℕ → Bool) (g : ℕ → ℕ) (hg : ∀ c, Q c = false → g c = 0) :
    (L.map (fun c => if P c = true then g c else 0)).sum = (((L.filter Q).filter P).map g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases hQ : Q x <;> cases hP : P x <;> simp [hQ, hP, ih, hg x]

lemma K_G (t : ℕ) : ∀ a b : ℕ, K t (dec a) (dec b) = G t a b := by
  induction t with
  | zero =>
    intro a b
    rw [K_zero]
    simp only [G, hr_iff]
  | succ t ih =>
    intro a b
    rw [K_succ, sum_row, sum_range_list]
    simp only [G, hr_iff, vt_iff, ih]
    rw [sum_ite_filter _ _ (horB b) _ (G_hor t b)]
    rfl

/-- The sum over the first two rows: a(t + 1). -/
def S (t : ℕ) : ℕ := ((List.range 81).map (fun a => ((List.range 81).map (G t a)).sum)).sum

lemma a_S (t : ℕ) : a (t + 1) = S t := by
  rw [a_eq, sum_row, sum_range_list, S]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [sum_row, sum_range_list]
  exact congrArg List.sum (List.map_congr_left fun y _ => K_G t x y)

/-! ### Kernel computations -/

lemma v0 : S 0 = 1388 := by decide +kernel

lemma v1 : S 1 = 3090 := by decide +kernel

lemma v2 : S 2 = 4196 := by decide +kernel

lemma v3 : S 3 = 6931 := by decide +kernel

lemma v4 : S 4 = 13528 := by decide +kernel

lemma v5 : S 5 = 29370 := by decide +kernel

lemma v6 : S 6 = 68992 := by decide +kernel

lemma base : ∀ a < 81, ∀ b < 81, G 7 a b + 11 * G 5 a b = 6 * G 6 a b + 6 * G 4 a b := by
  decide +kernel

/-! ### Recurrences -/

lemma lin_sum (L : List ℕ) (f1 f2 f3 f4 : ℕ → ℕ)
    (h : ∀ c ∈ L, f1 c + 11 * f3 c = 6 * f2 c + 6 * f4 c) :
    (L.map f1).sum + 11 * (L.map f3).sum = 6 * (L.map f2).sum + 6 * (L.map f4).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun c hc => h c (by simp [hc]))
    omega

lemma grec (t : ℕ) : ∀ a < 81, ∀ b < 81,
    G (t + 7) a b + 11 * G (t + 5) a b = 6 * G (t + 6) a b + 6 * G (t + 4) a b := by
  induction t with
  | zero => exact base
  | succ t ih =>
    intro a _ b hb
    rw [show t + 1 + 7 = (t + 7) + 1 by omega, show t + 1 + 6 = (t + 6) + 1 by omega,
      show t + 1 + 5 = (t + 5) + 1 by omega, show t + 1 + 4 = (t + 4) + 1 by omega]
    simp only [G]
    split_ifs
    · refine lin_sum _ _ _ _ _ fun c hc => ?_
      have hc' : c < 81 := List.mem_range.mp (List.mem_of_mem_filter (List.mem_of_mem_filter hc))
      exact ih b hb c hc'
    · rfl

lemma arec (t : ℕ) : (a (t + 8) : ℚ) + 11 * a (t + 6) = 6 * a (t + 7) + 6 * a (t + 5) := by
  have e : a (t + 8) + 11 * a (t + 6) = 6 * a (t + 7) + 6 * a (t + 5) := by
    rw [show t + 8 = (t + 7) + 1 by omega, show t + 7 = (t + 6) + 1 by omega,
      show t + 6 = (t + 5) + 1 by omega, show t + 5 = (t + 4) + 1 by omega, a_S, a_S, a_S, a_S]
    refine lin_sum _ _ _ _ _ fun x hx => ?_
    exact lin_sum _ _ _ _ _ fun y hy => grec t x (List.mem_range.mp hx) y (List.mem_range.mp hy)
  exact_mod_cast e

lemma a_val : (a 1 : ℚ) = 1388 ∧ (a 2 : ℚ) = 3090 ∧ (a 3 : ℚ) = 4196 ∧ (a 4 : ℚ) = 6931 ∧
    (a 5 : ℚ) = 13528 ∧ (a 6 : ℚ) = 29370 ∧ (a 7 : ℚ) = 68992 := by
  rw [show 1 = 0 + 1 from rfl, show 2 = 1 + 1 from rfl, show 3 = 2 + 1 from rfl, show 4 = 3 + 1 from rfl,
    show 5 = 4 + 1 from rfl, show 6 = 5 + 1 from rfl, show 7 = 6 + 1 from rfl]
  simp only [a_S, v0, v1, v2, v3, v4, v5, v6]
  norm_num

lemma gf_of (f : ℕ → ℚ) (v1 : f 1 = 1388) (v2 : f 2 = 3090) (v3 : f 3 = 4196) (v4 : f 4 = 6931)
    (v5 : f 5 = 13528) (v6 : f 6 = 29370) (v7 : f 7 = 68992)
    (r : ∀ t, f (t + 8) + 11 * f (t + 6) = 6 * f (t + 7) + 6 * f (t + 5)) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else f n) *
      ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
        X * (1388 - 5238 * X + 924 * X ^ 2 + 7417 * X ^ 3 - 442 * X ^ 4 - 733 * X ^ 5 -
          6 * X ^ 6) := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else f n) with hA
  have hD : A * ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
      A - PowerSeries.C (6 : ℚ) * (A * X ^ 1) + PowerSeries.C (11 : ℚ) * (A * X ^ 2) -
        PowerSeries.C (6 : ℚ) * (A * X ^ 3) := by
    simp only [map_ofNat]; ring
  have hN : (X * (1388 - 5238 * X + 924 * X ^ 2 + 7417 * X ^ 3 - 442 * X ^ 4 - 733 * X ^ 5 -
      6 * X ^ 6) : PowerSeries ℚ) =
      PowerSeries.C (1388 : ℚ) * X ^ 1 - PowerSeries.C (5238 : ℚ) * X ^ 2 +
        PowerSeries.C (924 : ℚ) * X ^ 3 + PowerSeries.C (7417 : ℚ) * X ^ 4 -
        PowerSeries.C (442 : ℚ) * X ^ 5 - PowerSeries.C (733 : ℚ) * X ^ 6 -
        PowerSeries.C (6 : ℚ) * X ^ 7 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk]
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> simp [v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 8 := ⟨k - 8, by omega⟩
    have e := r t
    simp only [show 1 ≤ t + 8 by omega, show 2 ≤ t + 8 by omega, show 3 ≤ t + 8 by omega, if_true,
      show t + 8 - 1 = t + 7 by omega, show t + 8 - 2 = t + 6 by omega,
      show t + 8 - 3 = t + 5 by omega, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false]
    simp only [coeff_C, show t + 7 ≠ 0 by omega, show t + 6 ≠ 0 by omega, show t + 5 ≠ 0 by omega,
      show 4 ≤ t + 8 by omega, show 5 ≤ t + 8 by omega, show 6 ≤ t + 8 by omega, show 7 ≤ t + 8 by omega,
      show t + 8 - 4 ≠ 0 by omega, show t + 8 - 5 ≠ 0 by omega, show t + 8 - 6 ≠ 0 by omega,
      show t + 8 - 7 ≠ 0 by omega, if_true, if_false]
    linear_combination e

lemma closed_of (f : ℕ → ℚ) (v5 : f 5 = 13528) (v6 : f 6 = 29370) (v7 : f 7 = 68992)
    (r : ∀ t, f (t + 8) + 11 * f (t + 6) = 6 * f (t + 7) + 6 * f (t + 5)) :
    ∀ n : ℕ, 4 < n → f n = 1655 + 247 * 2 ^ n + 49 * 3 ^ (n - 1) := by
  have key : ∀ m : ℕ, f (m + 5) = 1655 + 247 * 2 ^ (m + 5) + 49 * 3 ^ (m + 4) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.lt_or_ge m 3 with h | h
      · interval_cases m
        · rw [v5]; norm_num
        · rw [v6]; norm_num
        · rw [v7]; norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        have e := r k
        have e0 := ih k (by omega)
        have e1 := ih (k + 1) (by omega)
        have e2 := ih (k + 2) (by omega)
        rw [show k + 1 + 5 = k + 6 by omega, show k + 1 + 4 = k + 5 by omega] at e1
        rw [show k + 2 + 5 = k + 7 by omega, show k + 2 + 4 = k + 6 by omega] at e2
        rw [e0, e1, e2] at e
        rw [show k + 3 + 5 = k + 8 by omega, show k + 3 + 4 = k + 7 by omega]
        linear_combination e
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [key m, show m + 5 - 1 = m + 4 by omega]

theorem result : type_of% @OMA.S_oeis_a253490.main := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := a_val
  exact ⟨gf_of (fun n => (a n : ℚ)) v1 v2 v3 v4 v5 v6 v7 arec,
    closed_of (fun n => (a n : ℚ)) v5 v6 v7 arec⟩

end OMA.Helpers_a253490

theorem OMA.solution : type_of% @OMA.S_oeis_a253490.main := OMA.Helpers_a253490.result
