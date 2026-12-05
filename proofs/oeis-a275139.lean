import OMAStatements.S_oeis_a275139
import Mathlib

namespace OMA.Helpers_a275139

open OMA.S_oeis_a275139

abbrev Row := Fin 5 → Fin 3

def RowOK (u : Row) : Prop :=
  ∀ j : Fin 4, u j.castSucc ≠ u j.succ

def Compatible (u v : Row) : Prop :=
  ∀ j : Fin 3, u j.castSucc.castSucc ≠ v j.succ.succ

def Local {n : ℕ} (x : Fin n → Row) : Prop :=
  (∀ i, RowOK (x i)) ∧
    ∀ i k, i.val + 1 = k.val ∨ i.val + 2 = k.val → Compatible (x i) (x k)

private lemma in_offs (a b : ℤ) :
    (a,b) ∈ offs ↔ (a = -2 ∧ b = -2) ∨ (a = -1 ∧ b = -2) ∨ (a = 0 ∧ b = -1) := by
  simp [offs, Prod.mk.injEq]

private lemma row_at {u : Row} (h : RowOK u) {j k : Fin 5}
    (hs : j.val + 1 = k.val) : u j ≠ u k := by
  let t : Fin 4 := ⟨j.val, by have := k.isLt; omega⟩
  have hj : t.castSucc = j := Fin.ext rfl
  have hk : t.succ = k := Fin.ext hs
  simpa only [hj, hk] using h t

private lemma compatible_at {u v : Row} (h : Compatible u v) {j k : Fin 5}
    (hs : j.val + 2 = k.val) : u j ≠ v k := by
  let t : Fin 3 := ⟨j.val, by have := k.isLt; omega⟩
  have hj : t.castSucc.castSucc = j := Fin.ext rfl
  have hk : t.succ.succ = k := Fin.ext hs
  simpa only [hj, hk] using h t

theorem cond_iff_local {n : ℕ} (x : Fin n → Row) : Cond offs x ↔ Local x := by
  constructor
  · intro h
    constructor
    · intro i j
      apply h i i j.succ j.castSucc
      apply (in_offs _ _).2
      right; right
      change (i.val : ℤ) - i.val = 0 ∧ (j.val : ℤ) - (↑(j.val + 1) : ℤ) = -1
      omega
    · intro i k hik j
      apply h k i j.succ.succ j.castSucc.castSucc
      apply (in_offs _ _).2
      change ((i.val : ℤ) - k.val = -2 ∧ (j.val : ℤ) - (↑(j.val + 2) : ℤ) = -2) ∨
        ((i.val : ℤ) - k.val = -1 ∧ (j.val : ℤ) - (↑(j.val + 2) : ℤ) = -2) ∨ _
      rcases hik with h1 | h2
      · right; left; omega
      · left; omega
  · rintro ⟨hrow, hpair⟩ k i l j hm
    rcases (in_offs _ _).1 hm with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩
    · exact compatible_at (hpair i k (Or.inr (by omega))) (by omega)
    · exact compatible_at (hpair i k (Or.inl (by omega))) (by omega)
    · have hi : i = k := Fin.ext (by omega)
      rw [hi]
      exact row_at (hrow k) (by omega)

private lemma pos_of_fin_ne_zero {n : ℕ} {i : Fin (n+1)} (h : i ≠ 0) : 0 < i := by
  have hv : i.val ≠ 0 := fun e => h (Fin.ext e)
  change 0 < i.val
  omega

theorem rowMajor_iff_first_two {n : ℕ} (x : Fin (n+1) → Row) (hrow : RowOK (x 0)) :
    RowMajorNew x ↔ x 0 0 = 0 ∧ x 0 1 = 1 := by
  constructor
  · intro h
    have hz : x 0 0 = 0 := by
      by_contra hn
      obtain ⟨i,j,hij,_⟩ := h 0 0 0 (pos_of_fin_ne_zero hn)
      simpa using hij
    refine ⟨hz, ?_⟩
    have hd : x 0 0 ≠ x 0 1 := hrow 0
    have hn : (x 0 1).val ≠ 0 := fun e => hd (hz.trans (Fin.ext e).symm)
    have hu : ¬ 1 < (x 0 1).val := by
      intro hl
      obtain ⟨i,j,hij,he⟩ := h 0 1 1 hl
      rcases hij with hi | ⟨rfl, hj⟩
      · simpa using hi
      · have hj' : j = 0 := Fin.ext (by change j.val < 1 at hj; omega)
        rw [hj', hz] at he
        exact (by decide : (0 : Fin 3) ≠ 1) he
    exact Fin.ext (by change (x 0 1).val = 1; omega)
  · rintro ⟨hz, ho⟩ i j u hu
    by_cases h0 : u = 0
    · subst u
      refine ⟨0, 0, ?_, hz⟩
      by_cases hi : i = 0
      · subst i
        right
        refine ⟨rfl, pos_of_fin_ne_zero ?_⟩
        rintro rfl
        rw [hz] at hu
        exact (lt_irrefl _) hu
      · exact Or.inl (pos_of_fin_ne_zero hi)
    · have hval : u.val ≠ 0 := fun e => h0 (Fin.ext e)
      have huval : u.val < (x i j).val := hu
      have h1 : u = 1 := Fin.ext (by
        change u.val = 1
        have := (x i j).isLt
        omega)
      subst u
      refine ⟨0, 1, ?_, ho⟩
      by_cases hi : i = 0
      · subst i
        right
        refine ⟨rfl, ?_⟩
        by_contra hle
        have hv : ¬ 1 < j.val := hle
        have hj : j = 0 ∨ j = 1 := by
          by_cases hj0 : j.val = 0
          · exact Or.inl (Fin.ext hj0)
          · exact Or.inr (Fin.ext (by change j.val = 1; omega))
        rcases hj with rfl | rfl
        · rw [hz] at hu
          exact (by decide : ¬ (1 : Fin 3) < 0) hu
        · rw [ho] at hu
          exact (lt_irrefl _) hu
      · exact Or.inl (pos_of_fin_ne_zero hi)

end OMA.Helpers_a275139

namespace A275139Paths

open Finset
open scoped BigOperators

variable {R : Type*}

/-- Test each appended row against its two predecessors. -/
def extensionOK (edge : R → R → R → Bool) :
    {n : ℕ} → R → R → (Fin n → R) → Bool
  | 0, _, _, _ => true
  | n + 1, u, v, xs =>
      edge u v (xs 0) && extensionOK edge v (xs 0) (Fin.tail xs)

@[simp] theorem extensionOK_cons (edge : R → R → R → Bool) {n : ℕ}
    (u v w : R) (xs : Fin n → R) :
    extensionOK edge u v (Fin.cons w xs) =
      (edge u v w && extensionOK edge v w xs) := by
  simp [extensionOK]

variable [Fintype R]

/-- Partition a finite sum over arrays by the first row. -/
theorem sum_cons {A : Type*} [AddCommMonoid A] (n : ℕ)
    (f : (Fin (n + 1) → R) → A) :
    (∑ xs, f xs) = ∑ x : R, ∑ ys : Fin n → R, f (Fin.cons x ys) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => R)
  calc
    (∑ xs, f xs) = ∑ p : R × (Fin n → R), f (e p) := (e.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- Apply the transfer operator once to functions of the last two rows. -/
def advance {A : Type*} [AddCommMonoid A] (edge : R → R → R → Bool)
    (f : R → R → A) (u v : R) : A :=
  ∑ w : R, if edge u v w then f v w else 0

/-- Number of extensions of the given length, computed by transfer. -/
def ways (edge : R → R → R → Bool) : ℕ → R → R → ℕ
  | 0 => fun _ _ => 1
  | n + 1 => advance edge (ways edge n)

theorem sum_extensionOK (edge : R → R → R → Bool) (n : ℕ) (u v : R) :
    (∑ xs : Fin n → R, if extensionOK edge u v xs then 1 else 0) =
      ways edge n u v := by
  induction n generalizing u v with
  | zero =>
      simp [extensionOK, ways]
  | succ n ih =>
      rw [sum_cons, ways, advance]
      apply Finset.sum_congr rfl
      intro w _
      cases h : edge u v w with
      | false => simp [h]
      | true =>
          simpa only [extensionOK_cons, h, Bool.true_and, if_pos rfl, ite_true] using ih v w

/-- The first two rows must meet the initial conditions; every later row is
tested against its two predecessors. -/
def arrayOK (initial : R → R → Bool) (edge : R → R → R → Bool) {n : ℕ}
    (xs : Fin (n + 2) → R) : Bool :=
  initial (xs 0) ((Fin.tail xs) 0) &&
    extensionOK edge (xs 0) ((Fin.tail xs) 0) (Fin.tail (Fin.tail xs))

@[simp] theorem arrayOK_cons_cons (initial : R → R → Bool)
    (edge : R → R → R → Bool) {n : ℕ} (u v : R) (xs : Fin n → R) :
    arrayOK initial edge (Fin.cons u (Fin.cons v xs)) =
      (initial u v && extensionOK edge u v xs) := by
  simp [arrayOK]

/-- Count whole arrays with arbitrary initial-pair restrictions. This also
applies when the first two colors of the first row are fixed to 0 and 1. -/
theorem card_arrays (initial : R → R → Bool) (edge : R → R → R → Bool) (n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 2) → R)).filter
      (fun xs => arrayOK initial edge xs = true)).card =
      ∑ u : R, ∑ v : R, if initial u v then ways edge n u v else 0 := by
  let value := fun xs : Fin (n + 2) → R => if arrayOK initial edge xs then 1 else 0
  calc
    _ = ∑ xs, value xs := by simp [value]
    _ = ∑ u : R, ∑ ys : Fin (n + 1) → R, value (Fin.cons u ys) := sum_cons _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [sum_cons]
      apply Finset.sum_congr rfl
      intro v _
      cases h : initial u v with
      | false => simp [value, h]
      | true =>
          simpa only [value, arrayOK_cons_cons, h, Bool.true_and, if_pos rfl, ite_true]
            using sum_extensionOK edge n u v

end A275139Paths

namespace OMA.Helpers_a275139

open OMA.S_oeis_a275139 A275139Paths Finset
open scoped BigOperators

instance (u : Row) : Decidable (RowOK u) := by unfold RowOK; infer_instance
instance (u v : Row) : Decidable (Compatible u v) := by unfold Compatible; infer_instance

def pairValid (u v : Row) : Prop := RowOK u ∧ RowOK v ∧ Compatible u v

instance (u v : Row) : Decidable (pairValid u v) := by
  unfold pairValid; infer_instance

def edge (u v w : Row) : Bool :=
  decide (RowOK w ∧ Compatible u w ∧ Compatible v w)

def initial (u v : Row) : Bool :=
  decide (pairValid u v ∧ u 0 = 0 ∧ u 1 = 1)

theorem local_cons_iff {n : ℕ} (u : Row) (xs : Fin n → Row) :
    Local (Fin.cons u xs) ↔ RowOK u ∧ Local xs ∧
      ∀ j : Fin n, j.val = 0 ∨ j.val = 1 → Compatible u (xs j) := by
  constructor
  · intro h
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · simpa using h.1 0
    · intro i
      simpa using h.1 i.succ
    · intro i k hik
      have hk : i.succ.val + 1 = k.succ.val ∨ i.succ.val + 2 = k.succ.val := by
        simp only [Fin.val_succ]; omega
      simpa using h.2 i.succ k.succ hk
    · intro j hj
      have hk : (0 : Fin (n+1)).val + 1 = j.succ.val ∨
          (0 : Fin (n+1)).val + 2 = j.succ.val := by
        simp only [Fin.val_zero, Fin.val_succ]; omega
      simpa using h.2 0 j.succ hk
  · rintro ⟨hu, hxs, hfirst⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hu
      | succ i => simpa using hxs.1 i
    · intro i k hik
      cases k using Fin.cases with
      | zero =>
          simp only [Fin.val_zero] at hik
          omega
      | succ k =>
          cases i using Fin.cases with
          | zero =>
              have h : k.val = 0 ∨ k.val = 1 := by
                simp only [Fin.val_zero, Fin.val_succ] at hik; omega
              simpa using hfirst k h
          | succ i =>
              have h : i.val + 1 = k.val ∨ i.val + 2 = k.val := by
                simp only [Fin.val_succ] at hik; omega
              simpa using hxs.2 i k h

theorem local_cons_two {n : ℕ} (u : Row) (xs : Fin (n+2) → Row) :
    Local (Fin.cons u xs) ↔ RowOK u ∧ Compatible u (xs 0) ∧
      Compatible u (xs 1) ∧ Local xs := by
  rw [local_cons_iff]
  constructor
  · rintro ⟨hu, hxs, h⟩
    exact ⟨hu, h 0 (Or.inl rfl), h 1 (Or.inr rfl), hxs⟩
  · rintro ⟨hu, hv, hw, hxs⟩
    refine ⟨hu, hxs, ?_⟩
    intro j hj
    rcases hj with he | he
    · have h : j = 0 := Fin.ext he
      simpa only [h] using hv
    · have h : j = 1 := Fin.ext he
      simpa only [h] using hw

theorem local_pair_iff_extension (n : ℕ) (u v : Row) (xs : Fin n → Row) :
    Local (Fin.cons u (Fin.cons v xs)) ↔
      pairValid u v ∧ extensionOK edge u v xs = true := by
  induction n generalizing u v with
  | zero =>
      simp [Local, Fin.forall_fin_succ, pairValid, extensionOK] <;> tauto
  | succ n ih =>
      have hx : Fin.cons (xs 0) (Fin.tail xs) = xs := by simp
      conv_lhs => rw [← hx]
      conv_rhs => rw [← hx]
      rw [local_cons_two, ih]
      simp [extensionOK, edge, pairValid] <;> tauto

theorem arrayOK_iff_registered {n : ℕ} (x : Fin (n+2) → Row) :
    arrayOK initial edge x = true ↔ Cond offs x ∧ RowMajorNew x := by
  have hloc : Local x ↔ pairValid (x 0) ((Fin.tail x) 0) ∧
      extensionOK edge (x 0) ((Fin.tail x) 0) (Fin.tail (Fin.tail x)) = true := by
    simpa only [Fin.cons_self_tail] using
      local_pair_iff_extension n (x 0) ((Fin.tail x) 0) (Fin.tail (Fin.tail x))
  rw [cond_iff_local]
  constructor
  · intro h
    have h' : (pairValid (x 0) ((Fin.tail x) 0) ∧ x 0 0 = 0 ∧ x 0 1 = 1) ∧
        extensionOK edge (x 0) ((Fin.tail x) 0) (Fin.tail (Fin.tail x)) = true := by
      simpa only [arrayOK, initial, Bool.and_eq_true, decide_eq_true_eq] using h
    exact ⟨hloc.mpr ⟨h'.1.1, h'.2⟩, (rowMajor_iff_first_two x h'.1.1.1).mpr h'.1.2⟩
  · rintro ⟨hlocal, hmajor⟩
    obtain ⟨hp, he⟩ := hloc.mp hlocal
    have hfirst := (rowMajor_iff_first_two x hp.1).mp hmajor
    simpa only [arrayOK, initial, Bool.and_eq_true, decide_eq_true_eq] using
      (show (pairValid (x 0) ((Fin.tail x) 0) ∧ x 0 0 = 0 ∧ x 0 1 = 1) ∧ _
        from ⟨⟨hp, hfirst⟩, he⟩)

theorem a_eq_sum_ways (n : ℕ) : a (n+2) =
    ∑ u : Row, ∑ v : Row, if initial u v then ways edge n u v else 0 := by
  rw [← card_arrays initial edge n]
  unfold a
  congr 1
  apply Finset.filter_congr
  intro x _
  exact (arrayOK_iff_registered x).symm

end OMA.Helpers_a275139

namespace A275139Classes

/-- Rename the first two colors of the older row to zero and one. -/
def relativeColor (first second c : Fin 3) : Nat :=
  if c = first then 0 else if c = second then 1 else 2

/-- The code is the base-three encoding of the first three renamed colors
of the newer row. The flag records whether the older row starts in ABA. -/
def classIndex (repeats : Bool) (code : Nat) : Fin 10 :=
  match code with
  | 5  => if repeats then 8 else 9  -- 012
  | 7  => if repeats then 5 else 0  -- 021
  | 16 => if repeats then 3 else 0  -- 121
  | 19 => if repeats then 0 else 2  -- 201
  | 20 => if repeats then 1 else 4  -- 202
  | 23 => if repeats then 6 else 7  -- 212
  | _  => 0

def classOfPrefix (u0 u1 u2 v0 v1 v2 : Fin 3) : Fin 10 :=
  let color := relativeColor u0 u1
  classIndex (decide (u2 = u0)) (9 * color v0 + 3 * color v1 + color v2)

def classOf (u v : Fin 5 → Fin 3) : Fin 10 :=
  classOfPrefix (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

end A275139Classes

namespace A275139Quotient

/-- Matrix obtained by grouping compatible pairs of rows according to their successors. -/
def advance (f : Fin 10 → ℕ) : Fin 10 → ℕ := ![
    0,
    f 0 + f 1 + f 6 + f 8,
    f 0 + f 4 + f 7 + f 9,
    2*f 0 + f 3 + f 5,
    2*f 0 + 2*f 1 + 2*f 6 + 2*f 8,
    4*f 0 + f 2 + f 4 + f 7 + f 9,
    4*f 0 + 2*f 3 + 2*f 5,
    6*f 0 + 3*f 3 + 3*f 5,
    7*f 0 + 2*f 2 + f 4 + f 7 + f 9,
    10*f 0 + 3*f 2 + f 4 + f 7 + f 9]

def total (f : Fin 10 → ℕ) : ℕ :=
  72*f 0 + 8*f 1 + 12*f 2 + 12*f 3 + 4*f 4 + 12*f 5 +
    8*f 6 + 4*f 7 + 8*f 8 + 4*f 9

def v : ℕ → Fin 10 → ℕ
  | 0 => fun _ => 1
  | n+1 => advance (v n)

theorem initials : total (v 0) = 144 ∧ total (v 1) = 528 ∧ total (v 2) = 2320 ∧
    total (v 3) = 3*total (v 2) + 5*total (v 1) + total (v 0) := by decide

theorem vector_recurrence (n : ℕ) (t : Fin 10) :
    v (n+4) t = 3*v (n+3) t + 5*v (n+2) t + v (n+1) t := by
  induction n generalizing t with
  | zero => revert t; decide
  | succ n ih =>
    change advance (v (n+4)) t =
      3*advance (v (n+3)) t + 5*advance (v (n+2)) t + advance (v (n+1)) t
    have heq : v (n+4) = (fun i => 3*v (n+3) i + 5*v (n+2) i + v (n+1) i) :=
      funext ih
    rw [heq]
    fin_cases t <;> simp [advance] <;> ring

theorem scalar_recurrence (n : ℕ) :
    total (v (n+3)) = 3*total (v (n+2)) + 5*total (v (n+1)) + total (v n) := by
  cases n with
  | zero => exact initials.2.2.2
  | succ n =>
    have heq : v (n+4) = (fun i => 3*v (n+3) i + 5*v (n+2) i + v (n+1) i) :=
      funext (vector_recurrence n)
    change total (v (n+4)) = 3*total (v (n+3)) + 5*total (v (n+2)) + total (v (n+1))
    rw [heq]
    simp only [total]
    ring

end A275139Quotient

namespace A275139Algebra

open PowerSeries

/-- Barker's two formulas follow from the four initial terms and the recurrence. -/
theorem formulas (a : ℕ → ℕ)
    (h1 : a 1 = 8) (h2 : a 2 = 144) (h3 : a 3 = 528) (h4 : a 4 = 2320)
    (hrec : ∀ m : ℕ, a (m + 5) = 3 * a (m + 4) + 5 * a (m + 3) + a (m + 2)) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 + X) * (1 - 4 * X - X ^ 2)) =
      8 * X * (1 + 15 * X + 7 * X ^ 2 + X ^ 3) ∧
    ∀ n : ℕ, 1 < n → (a n : ℝ) = 8 * (2 * (-1) ^ n -
      (2 * ((2 - Real.sqrt 5) ^ n - (2 + Real.sqrt 5) ^ n)) / Real.sqrt 5) := by
  constructor
  · let G : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))
    change G * _ = _
    have hL : G * ((1 + X) * (1 - 4 * X - X ^ 2)) =
        G - C (3 : ℚ) * (G * X ^ 1) - C (5 : ℚ) * (G * X ^ 2) - G * X ^ 3 := by
      simp only [map_ofNat]
      ring
    have hR : (8 * X * (1 + 15 * X + 7 * X ^ 2 + X ^ 3) : PowerSeries ℚ) =
        C (8 : ℚ) * X ^ 1 + C (120 : ℚ) * X ^ 2 +
        C (56 : ℚ) * X ^ 3 + C (8 : ℚ) * X ^ 4 := by
      simp only [map_ofNat]
      ring
    rw [hL, hR]
    ext d
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C,
      G, coeff_mk]
    by_cases hd : d ≤ 4
    · interval_cases d <;> norm_num [h1, h2, h3, h4]
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 5 := ⟨d - 5, by omega⟩
      have h : (a (m + 5) : ℚ) =
          3 * a (m + 4) + 5 * a (m + 3) + a (m + 2) := by exact_mod_cast hrec m
      simp (disch := omega) only [if_pos, if_neg,
        show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega]
      linarith
  · let s : ℝ := Real.sqrt 5
    have hsq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hcub : s ^ 3 = 5 * s := by linear_combination s * hsq
    have hfour : s ^ 4 = 25 := by linear_combination (s ^ 2 + 5) * hsq
    let b (n : ℕ) := 8 * (2 * (-1 : ℝ) ^ n -
      (2 * ((2 - s) ^ n - (2 + s) ^ n)) / s)
    have root (t : ℝ) (ht : t ^ 3 = 3*t^2 + 5*t + 1) (m : ℕ) :
        t^(m + 5) = 3*t^(m + 4) + 5*t^(m + 3) + t^(m + 2) := by
      simp only [pow_add]
      linear_combination t^m * t^2 * ht
    have hm : (-1 : ℝ)^3 = 3*(-1)^2 + 5*(-1) + 1 := by norm_num
    have hl : (2-s)^3 = 3*(2-s)^2 + 5*(2-s) + 1 := by
      linear_combination (3-s) * hsq
    have hr : (2+s)^3 = 3*(2+s)^2 + 5*(2+s) + 1 := by
      linear_combination (3+s) * hsq
    have hb (m : ℕ) : b (m+5) = 3*b (m+4) + 5*b (m+3) + b (m+2) := by
      dsimp only [b]
      linear_combination 16 * root (-1) hm m - (16/s) * root (2-s) hl m +
        (16/s) * root (2+s) hr m
    have hb2 : b 2 = 144 := by
      dsimp [b]
      field_simp [hs] <;> nlinarith [hsq, hcub, hfour]
    have hb3 : b 3 = 528 := by
      dsimp [b]
      field_simp [hs] <;> nlinarith [hsq, hcub, hfour]
    have hb4 : b 4 = 2320 := by
      dsimp [b]
      field_simp [hs] <;> nlinarith [hsq, hcub, hfour]
    intro n
    change 1 < n → (a n : ℝ) = b n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | h5
      · rw [h2, hb2]; norm_num
      · rw [h3, hb3]; norm_num
      · rw [h4, hb4]; norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have h : (a (m+5) : ℝ) =
            3*a (m+4) + 5*a (m+3) + a (m+2) := by exact_mod_cast hrec m
        rw [h, hb, ih (m+4) (by omega) (by omega),
          ih (m+3) (by omega) (by omega), ih (m+2) (by omega) (by omega)]

end A275139Algebra

namespace OMA.Helpers_a275139

open scoped BigOperators

def rowList : List Row := [
  ![0,1,0,1,0],
  ![0,1,0,1,2],
  ![0,1,0,2,0],
  ![0,1,0,2,1],
  ![0,1,2,0,1],
  ![0,1,2,0,2],
  ![0,1,2,1,0],
  ![0,1,2,1,2],
  ![0,2,0,1,0],
  ![0,2,0,1,2],
  ![0,2,0,2,0],
  ![0,2,0,2,1],
  ![0,2,1,0,1],
  ![0,2,1,0,2],
  ![0,2,1,2,0],
  ![0,2,1,2,1],
  ![1,0,1,0,1],
  ![1,0,1,0,2],
  ![1,0,1,2,0],
  ![1,0,1,2,1],
  ![1,0,2,0,1],
  ![1,0,2,0,2],
  ![1,0,2,1,0],
  ![1,0,2,1,2],
  ![1,2,0,1,0],
  ![1,2,0,1,2],
  ![1,2,0,2,0],
  ![1,2,0,2,1],
  ![1,2,1,0,1],
  ![1,2,1,0,2],
  ![1,2,1,2,0],
  ![1,2,1,2,1],
  ![2,0,1,0,1],
  ![2,0,1,0,2],
  ![2,0,1,2,0],
  ![2,0,1,2,1],
  ![2,0,2,0,1],
  ![2,0,2,0,2],
  ![2,0,2,1,0],
  ![2,0,2,1,2],
  ![2,1,0,1,0],
  ![2,1,0,1,2],
  ![2,1,0,2,0],
  ![2,1,0,2,1],
  ![2,1,2,0,1],
  ![2,1,2,0,2],
  ![2,1,2,1,0],
  ![2,1,2,1,2]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem rowList_nodup : rowList.Nodup := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem vector_mem_rowList :
    ∀ a b c d e : Fin 3, (![a,b,c,d,e] : Row) ∈ rowList ↔
      RowOK (![a,b,c,d,e] : Row) := by decide

theorem mem_rowList_iff (u : Row) : u ∈ rowList ↔ RowOK u := by
  have hu : (![u 0, u 1, u 2, u 3, u 4] : Row) = u := by
    funext j; fin_cases j <;> rfl
  exact hu ▸ vector_mem_rowList (u 0) (u 1) (u 2) (u 3) (u 4)

private theorem list_sum_eq (l : List Row) (hl : l.Nodup) (f : Row → ℕ) :
    (∑ x ∈ l.toFinset, f x) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2]
    rfl

theorem sum_rows (f : Row → ℕ) (hf : ∀ w, ¬RowOK w → f w = 0) :
    (∑ w, f w) = (rowList.map f).sum := by
  rw [← list_sum_eq rowList rowList_nodup]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro w hw hw'
  apply hf
  intro good
  exact hw' (List.mem_toFinset.mpr ((mem_rowList_iff w).mpr good))

theorem sum_edge_rows (u v : Row) (g : Row → ℕ) :
    (∑ w, if edge u v w then g w else 0) =
    (rowList.map fun w => if edge u v w then g w else 0).sum := by
  apply sum_rows
  intro w hw
  simp [edge, hw]

end OMA.Helpers_a275139

namespace OMA.Helpers_a275139

open A275139Classes

/-- Successor class multiset, in increasing order, for each of the ten classes. -/
def destTypes (t : Fin 10) : List (Fin 10) :=
  ![[], [0, 1, 6, 8], [0, 4, 7, 9], [0, 0, 3, 5],
    [0, 0, 1, 1, 6, 6, 8, 8], [0, 0, 0, 0, 2, 4, 7, 9],
    [0, 0, 0, 0, 3, 3, 5, 5], [0, 0, 0, 0, 0, 0, 3, 3, 3, 5, 5, 5],
    [0, 0, 0, 0, 0, 0, 0, 2, 2, 4, 7, 9],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 4, 7, 9]] t

def prefixAllows (a b c d e f : Fin 3) (w : Row) : Bool :=
  decide (a ≠ w 2 ∧ b ≠ w 3 ∧ c ≠ w 4 ∧ d ≠ w 2 ∧ e ≠ w 3 ∧ f ≠ w 4)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prefix_successors : ∀ a b c d e f : Fin 3,
    a ≠ b → b ≠ c → d ≠ e → e ≠ f → a ≠ f →
    ((rowList.filter (prefixAllows a b c d e f)).map
      (fun w => classOfPrefix d e f (w 0) (w 1) (w 2))).Perm
      (destTypes (classOfPrefix a b c d e f)) := by
  decide

theorem destTypes_sum (g : Fin 10 → ℕ) (t : Fin 10) :
    ((destTypes t).map g).sum = A275139Quotient.advance g t := by
  fin_cases t <;> simp [destTypes, A275139Quotient.advance] <;> omega

private theorem weight_filter (l : List Row) (p : Row → Bool) (g : Row → ℕ) :
    (l.map (fun w => if p w then g w else 0)).sum = ((l.filter p).map g).sum := by
  induction l with
  | nil => rfl
  | cons w ws ih => cases h : p w <;> simp [h, ih]

theorem row_transfer (u v : Row) (h : pairValid u v) (g : Fin 10 → ℕ) :
    A275139Paths.advance edge (fun b c => g (classOf b c)) u v =
      A275139Quotient.advance g (classOf u v) := by
  unfold A275139Paths.advance
  rw [sum_edge_rows]
  let test := prefixAllows (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  have edge_eq (w : Row) (hw : w ∈ rowList) : edge u v w = test w := by
    have hrow := (mem_rowList_iff w).mp hw
    simp [edge, test, prefixAllows, Compatible, Fin.forall_fin_succ, hrow, and_assoc]
  have replace :
      (rowList.map (fun w => if edge u v w then g (classOf v w) else 0)) =
      (rowList.map (fun w => if test w then g (classOf v w) else 0)) :=
    List.map_congr_left fun w hw => by rw [edge_eq w hw]
  rw [replace, weight_filter]
  obtain ⟨hu, hv, hc⟩ := h
  have hp := prefix_successors (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
    (hu 0) (hu 1) (hv 0) (hv 1) (hc 0)
  have hs := (hp.map g).sum_eq
  simpa only [List.map_map, Function.comp_def, classOf, test, destTypes_sum] using hs

end OMA.Helpers_a275139

namespace OMA.Helpers_a275139

open OMA.S_oeis_a275139 A275139Classes
open scoped BigOperators

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem single_row : a 1 = 8 := by decide +kernel

private def basis (u v : Row) (i : Fin 10) : ℕ :=
  if initial u v then (if classOf u v = i then 1 else 0) else 0

private def weights : Fin 10 → ℕ := ![72,8,12,12,4,12,8,4,8,4]

private def countStarts (i : Fin 10) : ℕ :=
  (rowList.map fun u =>
    if u 0 = 0 ∧ u 1 = 1 then
      (rowList.map fun v => if Compatible u v ∧ classOf u v = i then 1 else 0).sum
    else 0).sum

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem countStarts_eq : ∀ i, countStarts i = weights i := by decide +kernel

private theorem basis_sum (i : Fin 10) :
    (∑ u : Row, ∑ v : Row, basis u v i) = weights i := by
  rw [← countStarts_eq]
  unfold countStarts
  rw [sum_rows (fun u => ∑ v : Row, basis u v i) (by
    intro u hu; simp [basis, initial, pairValid, hu])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have ru := (mem_rowList_iff u).mp hu
  by_cases hc : u 0 = 0 ∧ u 1 = 1
  · rw [if_pos hc, sum_rows (fun v => basis u v i) (by
      intro v hv; simp [basis, initial, pairValid, hv])]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have rv := (mem_rowList_iff v).mp hv
    by_cases huv : Compatible u v <;>
      simp [basis, initial, pairValid, ru, rv, hc.1, hc.2, huv]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : u 0 = 0
    · have h' : u 1 ≠ 1 := fun e => hc ⟨h,e⟩
      simp [basis, initial, h']
    · simp [basis, initial, h]

private theorem eval_basis (f : Fin 10 → ℕ) (u v : Row) :
    (if initial u v then f (classOf u v) else 0) =
    ∑ i : Fin 10, basis u v i * f i := by
  cases h : initial u v <;> simp [h, basis, ite_mul]

theorem starts (f : Fin 10 → ℕ) :
    (∑ u : Row, ∑ v : Row, if initial u v then f (classOf u v) else 0) =
    A275139Quotient.total f := by
  calc
    _ = ∑ u : Row, ∑ v : Row, ∑ i : Fin 10, basis u v i * f i := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      exact eval_basis f u v
    _ = ∑ u : Row, ∑ i : Fin 10, ∑ v : Row, basis u v i * f i := by
      apply Finset.sum_congr rfl; intro u _
      exact Finset.sum_comm
    _ = ∑ i : Fin 10, ∑ u : Row, ∑ v : Row, basis u v i * f i := Finset.sum_comm
    _ = ∑ i : Fin 10, weights i * f i := by
      apply Finset.sum_congr rfl; intro i _
      rw [← basis_sum]; simp only [Finset.sum_mul]
    _ = _ := by simp [Fin.sum_univ_succ, weights, A275139Quotient.total] <;> omega

end OMA.Helpers_a275139

namespace OMA.Helpers_a275139

open OMA.S_oeis_a275139 A275139Paths Finset PowerSeries
open scoped BigOperators

/-- The finite classification and its initial weights imply both registered formulas. -/
theorem class_formulas
    (a_one : a 1 = 8)
    (classOf : Row → Row → Fin 10)
    (row_transfer : ∀ u v : Row, pairValid u v → ∀ f : Fin 10 → ℕ,
      A275139Paths.advance edge (fun b c => f (classOf b c)) u v =
        A275139Quotient.advance f (classOf u v))
    (starts : ∀ f : Fin 10 → ℕ,
      (∑ u : Row, ∑ v : Row, if initial u v then f (classOf u v) else 0) =
        A275139Quotient.total f) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 + X) * (1 - 4 * X - X ^ 2)) =
      8 * X * (1 + 15 * X + 7 * X ^ 2 + X ^ 3) ∧
    ∀ n : ℕ, 1 < n → (a n : ℝ) = 8 * (2 * (-1) ^ n -
      (2 * ((2 - Real.sqrt 5) ^ n - (2 + Real.sqrt 5) ^ n)) / Real.sqrt 5) := by
  have hways (n : ℕ) (u v : Row) (huv : pairValid u v) :
      ways edge n u v = A275139Quotient.v n (classOf u v) := by
    induction n generalizing u v with
    | zero => rfl
    | succ n ih =>
        change A275139Paths.advance edge (ways edge n) u v =
          A275139Quotient.advance (A275139Quotient.v n) (classOf u v)
        rw [← row_transfer u v huv (A275139Quotient.v n)]
        unfold A275139Paths.advance
        apply Finset.sum_congr rfl
        intro w _
        cases he : edge u v w with
        | false => simp
        | true =>
            have hw : RowOK w ∧ Compatible u w ∧ Compatible v w := by
              simpa only [edge, decide_eq_true_eq] using he
            simpa using ih v w ⟨huv.2.1, hw.1, hw.2.2⟩
  have htotal (n : ℕ) : a (n+2) = A275139Quotient.total (A275139Quotient.v n) := by
    rw [a_eq_sum_ways, ← starts]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    cases hi : initial u v with
    | false => simp
    | true =>
        have hinit : pairValid u v ∧ u 0 = 0 ∧ u 1 = 1 := by
          simpa only [initial, decide_eq_true_eq] using hi
        simpa using hways n u v hinit.1
  apply A275139Algebra.formulas a a_one
    ((htotal 0).trans A275139Quotient.initials.1)
    ((htotal 1).trans A275139Quotient.initials.2.1)
    ((htotal 2).trans A275139Quotient.initials.2.2.1)
  intro m
  calc
    a (m+5) = A275139Quotient.total (A275139Quotient.v (m+3)) := htotal (m+3)
    _ = 3*A275139Quotient.total (A275139Quotient.v (m+2)) +
        5*A275139Quotient.total (A275139Quotient.v (m+1)) +
        A275139Quotient.total (A275139Quotient.v m) :=
          A275139Quotient.scalar_recurrence m
    _ = 3*a (m+4) + 5*a (m+3) + a (m+2) := by
      rw [← htotal (m+2), ← htotal (m+1), ← htotal m]

end OMA.Helpers_a275139

open OMA.Helpers_a275139 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275139.main :=
  class_formulas single_row A275139Classes.classOf row_transfer starts
