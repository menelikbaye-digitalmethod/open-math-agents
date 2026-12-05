import OMAStatements.S_oeis_a283850
import Mathlib

/-! Chai Wah Wu's recurrence and generating function for OEIS A283850 (Rule 734, x-axis from the origin to the
right edge, read in base 10). The automaton part (light cone, symmetry `symm`, the window simulator `Wst`,
`correct`, the 8-periodic window `winAll` and the band lemma `band`) is copied from the merged
proofs/oeis-a283864.lean (same rule; that sequence reads the left half-axis in base 2). Read from the
origin, the right half-axis is the mirror image of the left one, so (B-1) a(n) = (B-1) LvZ(n) + B^(n+1) - B^10
for n >= 21 with B = 10 and LvZ 4-periodic. -/


namespace OMA.Helpers_a283850
open OMA.S_oeis_a283850

theorem cell_succ (t : ℕ) (i j : ℤ) : cell 734 (t + 1) i j = Nat.testBit 734 ((cell 734 t i j).toNat +
    2 * ((cell 734 t (i + 1) j).toNat + (cell 734 t (i - 1) j).toNat + (cell 734 t i (j + 1)).toNat +
      (cell 734 t i (j - 1)).toNat)) := rfl

theorem cone : ∀ t : ℕ, ∀ x y : ℤ, (t : ℤ) < |x| + |y| → cell 734 t x y = false := by
  intro t
  induction t with
  | zero =>
    intro x y h
    show decide (x = 0 ∧ y = 0) = false
    simp only [decide_eq_false_iff_not, not_and]
    intro hx hy; subst hx hy; simp at h
  | succ t ih =>
    intro x y h
    rw [cell_succ, ih x y (by push_cast at h; omega), ih (x + 1) y (by push_cast at h; cases abs_cases x <;> cases abs_cases (x+1) <;> cases abs_cases y <;> omega),
      ih (x - 1) y (by push_cast at h; cases abs_cases x <;> cases abs_cases (x-1) <;> cases abs_cases y <;> omega),
      ih x (y + 1) (by push_cast at h; cases abs_cases x <;> cases abs_cases (y+1) <;> cases abs_cases y <;> omega),
      ih x (y - 1) (by push_cast at h; cases abs_cases x <;> cases abs_cases (y-1) <;> cases abs_cases y <;> omega)]
    decide

theorem symm : ∀ t : ℕ, ∀ x y : ℤ, cell 734 t (-x) y = cell 734 t x y := by
  intro t
  induction t with
  | zero => intro x y; show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0); simp
  | succ t ih =>
    intro x y
    rw [cell_succ, cell_succ, ih, show -x + 1 = -(x - 1) by ring, ih, show -x - 1 = -(x + 1) by ring, ih, ih, ih]
    congr 2; ring

/-- window coordinates: `u = x + t`. -/
def nb (t : ℕ) (u y : ℤ) : Bool := cell 734 t (u - t) y

theorem nb_succ (t : ℕ) (u y : ℤ) : nb (t + 1) u y = Nat.testBit 734 ((nb t (u - 1) y).toNat +
    2 * ((nb t u y).toNat + (nb t (u - 2) y).toNat + (nb t (u - 1) (y + 1)).toNat +
      (nb t (u - 1) (y - 1)).toNat)) := by
  unfold nb
  rw [cell_succ]
  have e0 : u - ((t + 1 : ℕ) : ℤ) = (u - 1) - t := by push_cast; ring
  have e1 : u - ((t + 1 : ℕ) : ℤ) + 1 = u - t := by push_cast; ring
  have e2 : u - ((t + 1 : ℕ) : ℤ) - 1 = (u - 2) - t := by push_cast; ring
  rw [e1, e2, e0]

theorem nb_neg (t : ℕ) (u y : ℤ) (h : u < 0) : nb t u y = false := by
  unfold nb; apply cone; cases abs_cases (u - t) <;> cases abs_cases y <;> omega


def R (c r l u d : Bool) : Bool := Nat.testBit 734 (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat))

def newRow (rc ra rb : ℕ) : ℕ :=
  let M := 2 ^ 23 - 1
  let c := (rc <<< 1) &&& M
  let r := rc &&& M
  let l := (rc <<< 2) &&& M
  let u := (ra <<< 1) &&& M
  let d := (rb <<< 1) &&& M
  let an := l ||| r ||| u ||| d
  let al := l &&& r &&& u &&& d
  let pa := l ^^^ r ^^^ u ^^^ d
  let s2 := (M ^^^ pa) &&& an &&& (M ^^^ al)
  ((M ^^^ c) &&& an &&& (M ^^^ al)) ||| (c &&& (M ^^^ s2))

theorem R_formula (c r l u d : Bool) :
    (((true ^^ c) && (l || r || u || d) && (true ^^ (l && r && u && d))) ||
      (c && (true ^^ ((true ^^ (l ^^ r ^^ u ^^ d)) && (l || r || u || d) && (true ^^ (l && r && u && d)))))) =
      R c r l u d := by
  cases c <;> cases r <;> cases l <;> cases u <;> cases d <;> decide

theorem newRow_bit (rc ra rb k : ℕ) (hk : k < 23) :
    (newRow rc ra rb).testBit k = R (decide (1 ≤ k) && rc.testBit (k - 1)) (rc.testBit k)
      (decide (2 ≤ k) && rc.testBit (k - 2)) (decide (1 ≤ k) && ra.testBit (k - 1))
      (decide (1 ≤ k) && rb.testBit (k - 1)) := by
  have hM : (2 ^ 23 - 1 : ℕ).testBit k = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  have hM' : Nat.testBit 8388607 k = true := hM
  simp only [newRow, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hM,
    Bool.and_true]
  rw [← R_formula]

def step (w : List ℕ) : List ℕ :=
  (List.range 45).map fun yi => newRow (w.getD yi 0) (w.getD (yi + 1) 0) (if yi = 0 then 0 else w.getD (yi - 1) 0)

def Wst : ℕ → List ℕ
  | 0 => (List.range 45).map fun yi => if yi = 22 then 1 else 0
  | t + 1 => step (Wst t)

def SV (t : ℕ) (u y : ℤ) : Bool := ((Wst t).getD (y + 22).toNat 0).testBit u.toNat

theorem getD_mapRange {α : Type} (n i : ℕ) (f : ℕ → α) (d : α) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

theorem getD_mapRange_out {α : Type} (n i : ℕ) (f : ℕ → α) (d : α) (h : n ≤ i) :
    ((List.range n).map f).getD i d = d := by
  rw [List.getD_eq_default _ _ (by simpa using h)]

theorem Wst_len (t : ℕ) : (Wst t).length = 45 := by
  cases t <;> simp [Wst, step]

theorem correct : ∀ t : ℕ, ∀ u y : ℤ, 0 ≤ u → |y| ≤ 22 - u → nb t u y = SV t u y := by
  intro t
  induction t with
  | zero =>
    intro u y hu hy
    have hy' : -22 ≤ y ∧ y ≤ 22 := by cases abs_cases y <;> constructor <;> omega
    unfold SV
    rw [show Wst 0 = (List.range 45).map fun yi => if yi = 22 then 1 else 0 from rfl,
      getD_mapRange _ _ _ _ (by omega)]
    show decide (u - ((0 : ℕ) : ℤ) = 0 ∧ y = 0) = _
    by_cases h : y = 0
    · subst h
      rw [if_pos (by omega), show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
      simp only [Nat.cast_zero, sub_zero, and_true, decide_eq_decide]
      omega
    · rw [if_neg (by omega)]; simp [h]
  | succ t ih =>
    intro u y hu hy
    have hy' : -22 ≤ y ∧ y ≤ 22 := by cases abs_cases y <;> constructor <;> omega
    have hu' : u ≤ 22 := by cases abs_cases y <;> omega
    have key : ∀ u' y' : ℤ, (u' < 0 ∨ (0 ≤ u' ∧ |y'| ≤ 22 - u')) →
        nb t u' y' = (decide (0 ≤ u') && SV t u' y') := by
      intro u' y' h
      rcases h with h | ⟨h1, h2⟩
      · rw [nb_neg t u' y' h]; simp; omega
      · rw [ih u' y' h1 h2]; simp [h1]
    rw [nb_succ]
    unfold SV
    rw [show Wst (t + 1) = step (Wst t) from rfl]
    unfold step
    rw [getD_mapRange _ _ _ _ (by omega), newRow_bit _ _ _ _ (by omega)]
    unfold R
    rw [key (u - 1) y (by cases abs_cases y <;> omega), key u y (Or.inr ⟨hu, hy⟩),
      key (u - 2) y (by cases abs_cases y <;> omega),
      key (u - 1) (y + 1) (by cases abs_cases y <;> cases abs_cases (y + 1) <;> omega),
      key (u - 1) (y - 1) (by cases abs_cases y <;> cases abs_cases (y - 1) <;> omega)]
    unfold SV
    have e1 : (y + 22).toNat + 1 = (y + 1 + 22).toNat := by omega
    have hn : ((u - 1).toNat) = u.toNat - 1 := by omega
    have hn2 : ((u - 2).toNat) = u.toNat - 2 := by omega
    rw [e1, hn, hn2]
    by_cases h0 : u = 0
    · subst h0; simp
    · have h1 : decide (1 ≤ u.toNat) = true := by simp; omega
      have hu1 : decide (0 ≤ u - 1) = true := by simp; omega
      rw [h1, hu1, show decide (0 ≤ u) = true by simp; omega]
      have e2 : (if (y + 22).toNat = 0 then 0 else (Wst t).getD ((y + 22).toNat - 1) 0) =
          (Wst t).getD (y - 1 + 22).toNat 0 := by
        by_cases hy0 : (y + 22).toNat = 0
        · exfalso; cases abs_cases y <;> omega
        · rw [if_neg hy0]; congr 1; omega
      rw [e2]
      by_cases h2 : u = 1
      · subst h2; simp
      · rw [show decide (2 ≤ u.toNat) = true by simp; omega, show decide (0 ≤ u - 2) = true by simp; omega]
        simp

def mk (yi : ℕ) : ℕ := 2 ^ (23 - (if yi ≤ 22 then 22 - yi else yi - 22)) - 1

def msk (w : List ℕ) : List ℕ := (List.range 45).map fun yi => w.getD yi 0 &&& mk yi

theorem perOK_t : msk (Wst 46) = msk (Wst 38) := by decide +kernel

theorem SV_per (u y : ℤ) (hu : 0 ≤ u) (hy : |y| ≤ 22 - u) : SV 46 u y = SV 38 u y := by
  have hy' : (y + 22).toNat < 45 := by cases abs_cases y <;> omega
  have h := congrArg (fun w => (w.getD (y + 22).toNat 0).testBit u.toNat) perOK_t
  simp only [msk] at h
  rw [getD_mapRange _ _ _ _ hy', getD_mapRange _ _ _ _ hy', Nat.testBit_and, Nat.testBit_and] at h
  have hm : (mk (y + 22).toNat).testBit u.toNat = true := by
    unfold mk; rw [Nat.testBit_two_pow_sub_one]; apply decide_eq_true
    split_ifs <;> cases abs_cases y <;> omega
  rw [hm, Bool.and_true, Bool.and_true] at h
  exact h

theorem per : ∀ t : ℕ, 38 ≤ t → ∀ u y : ℤ, 0 ≤ u → |y| ≤ 22 - u → nb (t + 8) u y = nb t u y := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro u y hu hy; rw [correct 46 u y hu hy, correct 38 u y hu hy]; exact SV_per u y hu hy
  | succ t ht ih =>
    intro u y hu hy
    have key : ∀ u' y' : ℤ, (u' < 0 ∨ (0 ≤ u' ∧ |y'| ≤ 22 - u')) → nb (t + 8) u' y' = nb t u' y' := by
      intro u' y' h
      rcases h with h | ⟨h1, h2⟩
      · rw [nb_neg _ _ _ h, nb_neg _ _ _ h]
      · exact ih u' y' h1 h2
    rw [show t + 1 + 8 = (t + 8) + 1 by omega, nb_succ (t + 8), nb_succ t,
      key (u - 1) y (by cases abs_cases y <;> omega), key u y (Or.inr ⟨hu, hy⟩),
      key (u - 2) y (by cases abs_cases y <;> omega),
      key (u - 1) (y + 1) (by cases abs_cases y <;> cases abs_cases (y + 1) <;> omega),
      key (u - 1) (y - 1) (by cases abs_cases y <;> cases abs_cases (y - 1) <;> omega)]

theorem per_red (t : ℕ) (ht : 38 ≤ t) (u y : ℤ) (hu : 0 ≤ u) (hy : |y| ≤ 22 - u) :
    nb t u y = nb (38 + (t - 38) % 8) u y := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < 46
    · congr 1; omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 8 := ⟨t - 8, by omega⟩
      rw [per s (by omega) u y hu hy, ih s (by omega) (by omega)]
      congr 2; omega

def Lv (t : ℕ) : ℕ := if t % 2 = 1 then 1023 else if t % 4 = 2 then 759 else 887

def winOK : Bool := (List.range 25).all fun i =>
  ((((Wst (i + 21)).getD 21 0 >>> 10) &&& 4095 == 4095) && (((Wst (i + 21)).getD 22 0 >>> 10) &&& 4095 == 4095)) &&
    ((((Wst (i + 21)).getD 23 0 >>> 10) &&& 4095 == 4095) && ((Wst (i + 21)).getD 22 0 &&& 1023 == Lv (i + 21)))

theorem winOK_t : winOK = true := by decide +kernel

theorem bitkey (x : ℕ) (hx : (x >>> 10) &&& 4095 = 4095) (v : ℕ) (h1 : 10 ≤ v) (h2 : v ≤ 21) :
    x.testBit v = true := by
  have := congrArg (fun z => z.testBit (v - 10)) hx
  simp only [Nat.testBit_and, Nat.testBit_shiftRight] at this
  rw [show 10 + (v - 10) = v by omega] at this
  have h4 : (4095 : ℕ).testBit (v - 10) = true := by
    rw [show (4095 : ℕ) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; apply decide_eq_true; omega
  rw [h4, Bool.and_true] at this; exact this

theorem win (t : ℕ) (h1 : 21 ≤ t) (h2 : t ≤ 45) :
    (∀ u : ℤ, 10 ≤ u → u ≤ 21 → ∀ y : ℤ, |y| ≤ 1 → nb t u y = true) ∧
      (∀ k : ℕ, k < 10 → nb t k 0 = (Lv t).testBit k) := by
  have h := winOK_t
  unfold winOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h (t - 21) (by omega)
  rw [show t - 21 + 21 = t by omega] at a1 a2 a3 a4
  constructor
  · intro u hu1 hu2 y hy
    rw [correct t u y (by omega) (by cases abs_cases y <;> omega)]
    unfold SV
    have : y = -1 ∨ y = 0 ∨ y = 1 := by cases abs_cases y <;> omega
    rcases this with rfl | rfl | rfl
    · rw [show ((-1 : ℤ) + 22).toNat = 21 from rfl]; exact bitkey _ a1 _ (by omega) (by omega)
    · rw [show ((0 : ℤ) + 22).toNat = 22 from rfl]; exact bitkey _ a2 _ (by omega) (by omega)
    · rw [show ((1 : ℤ) + 22).toNat = 23 from rfl]; exact bitkey _ a3 _ (by omega) (by omega)
  · intro k hk
    rw [correct t k 0 (by omega) (by simp; omega)]
    unfold SV
    rw [show ((0 : ℤ) + 22).toNat = 22 from rfl, show ((k : ℤ)).toNat = k by omega, ← a4,
      Nat.testBit_and, show (1023 : ℕ) = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [hk]

theorem winAll (t : ℕ) (h1 : 21 ≤ t) :
    (∀ u : ℤ, 10 ≤ u → u ≤ 21 → ∀ y : ℤ, |y| ≤ 1 → nb t u y = true) ∧
      (∀ k : ℕ, k < 10 → nb t k 0 = (Lv t).testBit k) := by
  by_cases h2 : t ≤ 45
  · exact win t h1 h2
  · have hw := win (38 + (t - 38) % 8) (by omega) (by omega)
    have hL : Lv t = Lv (38 + (t - 38) % 8) := by
      unfold Lv
      rw [show (38 + (t - 38) % 8) % 2 = t % 2 by omega, show (38 + (t - 38) % 8) % 4 = t % 4 by omega]
    constructor
    · intro u hu1 hu2 y hy
      rw [per_red t (by omega) u y (by omega) (by cases abs_cases y <;> omega)]
      exact hw.1 u hu1 hu2 y hy
    · intro k hk
      rw [per_red t (by omega) k 0 (by omega) (by simp; omega), hL]
      exact hw.2 k hk

theorem band : ∀ t : ℕ, 21 ≤ t → ∀ u : ℤ, 10 ≤ u → u ≤ t → ∀ y : ℤ, |y| ≤ 1 → nb t u y = true := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro u h1 h2 y hy; exact (winAll 21 le_rfl).1 u h1 (by exact_mod_cast h2) y hy
  | succ t ht ih =>
    intro u h1 h2 y hy
    have h2' : u ≤ (t : ℤ) + 1 := by push_cast at h2; exact h2
    by_cases hu : u ≤ 21
    · exact (winAll (t + 1) (by omega)).1 u h1 hu y hy
    · rw [nb_succ]
      have c : nb t (u - 1) y = true := ih (u - 1) (by omega) (by omega) y hy
      have l : nb t (u - 2) y = true := ih (u - 2) (by omega) (by omega) y hy
      have r : nb t u y = true := by
        by_cases hut : u ≤ t
        · exact ih u (by omega) hut y hy
        · have e : u = (t : ℤ) + 1 := by omega
          unfold nb
          rw [e, show (t : ℤ) + 1 - t = -((t : ℤ) - 1 - t) by ring, symm]
          exact ih ((t : ℤ) - 1) (by omega) (by omega) y hy
      rw [c, l, r]
      have hy0 : y = -1 ∨ y = 0 ∨ y = 1 := by cases abs_cases y <;> omega
      rcases hy0 with rfl | rfl | rfl
      · rw [show (-1 : ℤ) + 1 = 0 by norm_num, ih (u - 1) (by omega) (by omega) 0 (by norm_num)]
        cases nb t (u - 1) (-1 - 1) <;> decide
      · rw [ih (u - 1) (by omega) (by omega) (0 + 1) (by norm_num),
          ih (u - 1) (by omega) (by omega) (0 - 1) (by norm_num)]
        decide
      · rw [show (1 : ℤ) - 1 = 0 by norm_num, ih (u - 1) (by omega) (by omega) 0 (by norm_num)]
        cases nb t (u - 1) (1 + 1) <;> decide

def LvZ (n : ℕ) : ℤ := ∑ u ∈ Finset.range 10, if (Lv n).testBit u then (10 : ℤ) ^ u else 0

theorem LvZ_val (n : ℕ) : LvZ n = if n % 2 = 1 then 1111111111 else if n % 4 = 2 then 1011110111 else 1101110111 := by
  unfold LvZ Lv
  split_ifs <;> decide +kernel

theorem LvZ_period {n m : ℕ} (h : n % 4 = m % 4) : LvZ n = LvZ m := by
  rw [LvZ_val, LvZ_val, show n % 2 = m % 2 by omega, h]

theorem geomB (m : ℕ) : (10 - 1 : ℚ) * (∑ k ∈ Finset.range m, (10 : ℚ) ^ k) = (10 : ℚ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

theorem a_refl (n : ℕ) : a n = ∑ u ∈ Finset.range (n + 1), if nb n u 0 then (10 : ℤ) ^ u else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect (fun u : ℕ => if nb n (u : ℤ) 0 then (10 : ℤ) ^ u else 0) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  rw [show n + 1 - 1 - k = n - k by omega]
  have hc : cell 734 n (k : ℤ) 0 = nb n ((n - k : ℕ) : ℤ) 0 := by
    unfold nb
    rw [show ((n - k : ℕ) : ℤ) - n = -(k : ℤ) by omega, symm]
  rw [hc]

theorem formula (n : ℕ) (hn : 21 ≤ n) :
    (10 - 1 : ℚ) * a n = (10 - 1) * (LvZ n : ℚ) + (10 : ℚ) ^ (n + 1) - (10 : ℚ) ^ 10 := by
  have hb := winAll n hn
  have ha : (a n : ℚ) = ∑ u ∈ Finset.range (n + 1), if nb n u 0 then (10 : ℚ) ^ u else 0 := by
    rw [a_refl]
    push_cast
    rfl
  have hl : (LvZ n : ℚ) = ∑ u ∈ Finset.range 10, if (Lv n).testBit u then (10 : ℚ) ^ u else 0 := by
    unfold LvZ
    push_cast
    rfl
  rw [ha, hl, show n + 1 = 10 + (n - 9) by omega, Finset.sum_range_add]
  have h1 : (∑ u ∈ Finset.range 10, if nb n u 0 then (10 : ℚ) ^ u else 0) =
      ∑ u ∈ Finset.range 10, if (Lv n).testBit u then (10 : ℚ) ^ u else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [hb.2 u (by simpa using hu)]
  have h2 : (∑ k ∈ Finset.range (n - 9), if nb n ((10 + k : ℕ) : ℤ) 0 then (10 : ℚ) ^ (10 + k) else 0) =
      (10 : ℚ) ^ 10 * ∑ k ∈ Finset.range (n - 9), (10 : ℚ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n - 9 := by simpa using hk
    rw [band n hn _ (by push_cast; omega) (by push_cast; omega) 0 (by norm_num), if_pos rfl, pow_add]
  rw [h1, h2]
  have hg := geomB (n - 9)
  linear_combination (10 : ℚ) ^ 10 * hg

theorem recurrence (n : ℕ) (hn : 25 < n) :
    (a n : ℚ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 26 := ⟨n - 26, by omega⟩
  rw [show q + 26 - 1 = q + 25 by omega, show q + 26 - 4 = q + 22 by omega, show q + 26 - 5 = q + 21 by omega]
  have h0 := formula (q + 26) (by omega)
  have h1 := formula (q + 25) (by omega)
  have h4 := formula (q + 22) (by omega)
  have h5 := formula (q + 21) (by omega)
  rw [LvZ_period (show (q + 22) % 4 = (q + 26) % 4 by omega)] at h4
  rw [LvZ_period (show (q + 21) % 4 = (q + 25) % 4 by omega)] at h5
  linear_combination (h0 - 10 * h1 - h4 + 10 * h5) / (10 - 1)

def awR (n : ℕ) : ℤ := ∑ u ∈ Finset.range (n + 1), if ((Wst n).getD 22 0).testBit u then (10 : ℤ) ^ u else 0

theorem a_awR (n : ℕ) (hn : n ≤ 22) : a n = awR n := by
  rw [a_refl]
  unfold awR
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [correct n k 0 (by omega) (by simp; omega)]
  unfold SV
  rw [show ((0 : ℤ) + 22).toNat = 22 from rfl, show ((k : ℤ)).toNat = k by omega]

open PowerSeries

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by rw [a_awR 0 (by norm_num)]; decide +kernel)
private lemma v1 : (a 1 : ℚ) = 11 := by exact_mod_cast (show a 1 = 11 by rw [a_awR 1 (by norm_num)]; decide +kernel)
private lemma v2 : (a 2 : ℚ) = 111 := by exact_mod_cast (show a 2 = 111 by rw [a_awR 2 (by norm_num)]; decide +kernel)
private lemma v3 : (a 3 : ℚ) = 1111 := by exact_mod_cast (show a 3 = 1111 by rw [a_awR 3 (by norm_num)]; decide +kernel)
private lemma v4 : (a 4 : ℚ) = 10111 := by exact_mod_cast (show a 4 = 10111 by rw [a_awR 4 (by norm_num)]; decide +kernel)
private lemma v5 : (a 5 : ℚ) = 111111 := by exact_mod_cast (show a 5 = 111111 by rw [a_awR 5 (by norm_num)]; decide +kernel)
private lemma v6 : (a 6 : ℚ) = 1110111 := by exact_mod_cast (show a 6 = 1110111 by rw [a_awR 6 (by norm_num)]; decide +kernel)
private lemma v7 : (a 7 : ℚ) = 11111111 := by exact_mod_cast (show a 7 = 11111111 by rw [a_awR 7 (by norm_num)]; decide +kernel)
private lemma v8 : (a 8 : ℚ) = 101110111 := by exact_mod_cast (show a 8 = 101110111 by rw [a_awR 8 (by norm_num)]; decide +kernel)
private lemma v9 : (a 9 : ℚ) = 1111111111 := by exact_mod_cast (show a 9 = 1111111111 by rw [a_awR 9 (by norm_num)]; decide +kernel)
private lemma v10 : (a 10 : ℚ) = 11011110111 := by exact_mod_cast (show a 10 = 11011110111 by rw [a_awR 10 (by norm_num)]; decide +kernel)
private lemma v11 : (a 11 : ℚ) = 110111111111 := by exact_mod_cast (show a 11 = 110111111111 by rw [a_awR 11 (by norm_num)]; decide +kernel)
private lemma v12 : (a 12 : ℚ) = 1111101110111 := by exact_mod_cast (show a 12 = 1111101110111 by rw [a_awR 12 (by norm_num)]; decide +kernel)
private lemma v13 : (a 13 : ℚ) = 11111111111111 := by exact_mod_cast (show a 13 = 11111111111111 by rw [a_awR 13 (by norm_num)]; decide +kernel)
private lemma v14 : (a 14 : ℚ) = 111011011110111 := by exact_mod_cast (show a 14 = 111011011110111 by rw [a_awR 14 (by norm_num)]; decide +kernel)
private lemma v15 : (a 15 : ℚ) = 1111111111111111 := by exact_mod_cast (show a 15 = 1111111111111111 by rw [a_awR 15 (by norm_num)]; decide +kernel)
private lemma v16 : (a 16 : ℚ) = 11111111101110111 := by exact_mod_cast (show a 16 = 11111111101110111 by rw [a_awR 16 (by norm_num)]; decide +kernel)
private lemma v17 : (a 17 : ℚ) = 111111111111111111 := by exact_mod_cast (show a 17 = 111111111111111111 by rw [a_awR 17 (by norm_num)]; decide +kernel)
private lemma v18 : (a 18 : ℚ) = 1111111011011110111 := by exact_mod_cast (show a 18 = 1111111011011110111 by rw [a_awR 18 (by norm_num)]; decide +kernel)
private lemma v19 : (a 19 : ℚ) = 11111111111111111111 := by exact_mod_cast (show a 19 = 11111111111111111111 by rw [a_awR 19 (by norm_num)]; decide +kernel)
private lemma v20 : (a 20 : ℚ) = 111111110111101110111 := by exact_mod_cast (show a 20 = 111111110111101110111 by rw [a_awR 20 (by norm_num)]; decide +kernel)
private lemma v21 : (a 21 : ℚ) = 1111111111111111111111 := by exact_mod_cast (show a 21 = 1111111111111111111111 by rw [a_awR 21 (by norm_num)]; decide +kernel)
private lemma v22 : (a 22 : ℚ) = 11111111111111011110111 := by exact_mod_cast (show a 22 = 11111111111111011110111 by rw [a_awR 22 (by norm_num)]; decide +kernel)
private lemma v23 : (a 23 : ℚ) = 111111111111111111111111 := by exact_mod_cast (show a 23 = 111111111111111111111111 by have h := formula 23 (by norm_num); rw [LvZ_val] at h; norm_num at h; exact_mod_cast (by linarith : (a 23 : ℚ) = 111111111111111111111111))
private lemma v24 : (a 24 : ℚ) = 1111111111111111101110111 := by exact_mod_cast (show a 24 = 1111111111111111101110111 by have h := formula 24 (by norm_num); rw [LvZ_val] at h; norm_num at h; exact_mod_cast (by linarith : (a 24 : ℚ) = 1111111111111111101110111))
private lemma v25 : (a 25 : ℚ) = 11111111111111111111111111 := by exact_mod_cast (show a 25 = 11111111111111111111111111 by have h := formula 25 (by norm_num); rw [LvZ_val] at h; norm_num at h; exact_mod_cast (by linarith : (a 25 : ℚ) = 11111111111111111111111111))

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 26) : ℚ) + (-10 : ℚ) * (a (m + 25) : ℚ) + (-1 : ℚ) * (a (m + 22) : ℚ) + (10 : ℚ) * (a (m + 21) : ℚ) = 0 := by
  have h := recurrence (m + 26) (by omega)
  rw [show m + 26 - 1 = m + 25 by omega, show m + 26 - 4 = m + 22 by omega, show m + 26 - 5 = m + 21 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * (10 * X ^ 5 - X ^ 4 - 10 * X + 1 : PowerSeries ℚ) = -10000000000000 * X ^ 25 + 1000000000000 * X ^ 24 - 1000000000000 * X ^ 23 + 100000000000 * X ^ 22 + 10000000000000 * X ^ 21 - 1000000000000 * X ^ 20 - 10000000000 * X ^ 16 + 1001000000000 * X ^ 15 - 100000000000 * X ^ 14 + 10000000000 * X ^ 12 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 10000000 * X ^ 8 + 10000 * X ^ 7 - 1000 * X ^ 6 + 10000 * X ^ 5 - 1000 * X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have el : ∀ S : PowerSeries ℚ, S * (10 * X ^ 5 - X ^ 4 - 10 * X + 1 : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-10 : ℚ) * (S * X ^ 1) + PowerSeries.C (-1 : ℚ) * (S * X ^ 4) + PowerSeries.C (10 : ℚ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (-10000000000000 * X ^ 25 + 1000000000000 * X ^ 24 - 1000000000000 * X ^ 23 + 100000000000 * X ^ 22 + 10000000000000 * X ^ 21 - 1000000000000 * X ^ 20 - 10000000000 * X ^ 16 + 1001000000000 * X ^ 15 - 100000000000 * X ^ 14 + 10000000000 * X ^ 12 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 10000000 * X ^ 8 + 10000 * X ^ 7 - 1000 * X ^ 6 + 10000 * X ^ 5 - 1000 * X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (-1000 : ℚ) + (X ^ 5 : PowerSeries ℚ) * PowerSeries.C (10000 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (-1000 : ℚ) + (X ^ 7 : PowerSeries ℚ) * PowerSeries.C (10000 : ℚ) + (X ^ 8 : PowerSeries ℚ) * PowerSeries.C (-10000000 : ℚ) + (X ^ 9 : PowerSeries ℚ) * PowerSeries.C (100000000 : ℚ) + (X ^ 10 : PowerSeries ℚ) * PowerSeries.C (-100000000 : ℚ) + (X ^ 12 : PowerSeries ℚ) * PowerSeries.C (10000000000 : ℚ) + (X ^ 14 : PowerSeries ℚ) * PowerSeries.C (-100000000000 : ℚ) + (X ^ 15 : PowerSeries ℚ) * PowerSeries.C (1001000000000 : ℚ) + (X ^ 16 : PowerSeries ℚ) * PowerSeries.C (-10000000000 : ℚ) + (X ^ 20 : PowerSeries ℚ) * PowerSeries.C (-1000000000000 : ℚ) + (X ^ 21 : PowerSeries ℚ) * PowerSeries.C (10000000000000 : ℚ) + (X ^ 22 : PowerSeries ℚ) * PowerSeries.C (100000000000 : ℚ) + (X ^ 23 : PowerSeries ℚ) * PowerSeries.C (-1000000000000 : ℚ) + (X ^ 24 : PowerSeries ℚ) * PowerSeries.C (1000000000000 : ℚ) + (X ^ 25 : PowerSeries ℚ) * PowerSeries.C (-10000000000000 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 26 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 26 := ⟨n - 26, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA.Helpers_a283850

theorem OMA.solution : type_of% @OMA.S_oeis_a283850.main :=
  ⟨OMA.Helpers_a283850.recurrence, OMA.Helpers_a283850.generating_function⟩
