import OMAStatements.S_oeis_a270935
import Mathlib
-- oeis-a270935: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace CAOEISA270935Aux

open OMA.S_oeis_a270935

def pat (b : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool :=
  fun i j => if (i, j) ∈ L then !b else b

def inBox (L : List (ℤ × ℤ)) : Prop :=
  ∀ p ∈ L, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2

lemma pat_far (b : Bool) (L : List (ℤ × ℤ)) (hL : inBox L) (u v : ℤ)
    (h : ¬(-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2)) : pat b L u v = b := by
  unfold pat
  have hm : (u, v) ∉ L := fun hm => h (hL _ hm)
  simp [hm]

def seven : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

lemma mem_seven (x : ℤ) (h1 : -3 ≤ x) (h2 : x ≤ 3) : x ∈ seven := by
  unfold seven
  simp
  omega

def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

lemma cell_succ (code t : ℕ) : cell code (t + 1) = nxt code (cell code t) := by
  funext i j
  rw [cell]
  rfl

lemma cell_zero (code : ℕ) : cell code 0 = pat false [(0, 0)] := by
  funext i j
  unfold pat
  rw [cell]
  by_cases h : i = 0 ∧ j = 0
  · simp [h]
  · have h' : ¬ ((i, j) = ((0 : ℤ), (0 : ℤ))) := fun e => h (Prod.mk.injEq _ _ _ _ |>.mp e)
    simp [h, h']

lemma step_pat (code : ℕ) (b b' : Bool) (L L' : List (ℤ × ℤ)) (hL : inBox L) (hL' : inBox L')
    (hr : code.testBit (b.toNat + 2 * (b.toNat + b.toNat + b.toNat + b.toNat)) = b')
    (hbox : ∀ x ∈ seven, ∀ y ∈ seven, nxt code (pat b L) x y = pat b' L' x y) :
    nxt code (pat b L) = pat b' L' := by
  funext x y
  by_cases h : (-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)
  · exact hbox x (mem_seven x h.1.1 h.1.2) y (mem_seven y h.2.1 h.2.2)
  · rw [pat_far b' L' hL' x y (by omega)]
    unfold nxt
    rw [pat_far b L hL x y (by omega), pat_far b L hL (x + 1) y (by omega),
      pat_far b L hL (x - 1) y (by omega), pat_far b L hL x (y + 1) (by omega),
      pat_far b L hL x (y - 1) (by omega)]
    exact hr

lemma count_single (t : ℕ) (p : ℤ × ℤ)
    (h : -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) = 1 := by
  obtain ⟨p1, p2⟩ := p
  simp only at h
  have e1 : (((p1 + t).toNat : ℕ) : ℤ) = p1 + t := Int.toNat_of_nonneg (by omega)
  have e2 : (((p2 + t).toNat : ℕ) : ℤ) = p2 + t := Int.toNat_of_nonneg (by omega)
  rw [Finset.sum_eq_single (p1 + t).toNat]
  · rw [Finset.sum_eq_single (p2 + t).toNat]
    · rw [if_pos]
      rw [e1, e2]
      simp
    · intro j _ hj
      rw [if_neg]
      intro heq
      apply hj
      have h2 := (Prod.mk.injEq _ _ _ _ |>.mp heq).2
      omega
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      omega
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro heq
    apply hi
    have h1 := (Prod.mk.injEq _ _ _ _ |>.mp heq).1
    omega
  · intro hn
    exfalso
    apply hn
    rw [Finset.mem_range]
    omega

lemma count_mem (t : ℕ) (L : List (ℤ × ℤ)) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) = L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : p ∉ L := (List.nodup_cons.mp hn).1
    have hn' : L.Nodup := (List.nodup_cons.mp hn).2
    have e : ∀ i j : ℕ, (if (((i : ℤ) - t, (j : ℤ) - t) ∈ p :: L) then 1 else 0) =
        (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) +
        (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) := by
      intro i j
      by_cases h1 : ((i : ℤ) - t, (j : ℤ) - t) = p
      · have h2 : ((i : ℤ) - t, (j : ℤ) - t) ∉ L := by rw [h1]; exact hp
        rw [if_pos (by rw [h1]; exact List.mem_cons_self), if_pos h1, if_neg h2]
      · by_cases h3 : ((i : ℤ) - t, (j : ℤ) - t) ∈ L
        · rw [if_pos (List.mem_cons_of_mem _ h3), if_neg h1, if_pos h3]
        · rw [if_neg (by
            intro hm
            rcases List.mem_cons.mp hm with h4 | h4
            · exact h1 h4
            · exact h3 h4), if_neg h1, if_neg h3]
    simp only [e, Finset.sum_add_distrib]
    rw [count_single t p (hb p List.mem_cons_self),
      ih hn' (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    simp [add_comm]

lemma onCount_false (code t : ℕ) (L : List (ℤ × ℤ)) (c : ℕ) (hc : L.length = c) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t)
    (h : cell code t = pat false L) : onCount code t = c := by
  unfold onCount
  rw [h, ← hc, ← count_mem t L hn hb]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold pat
  by_cases hm : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [hm]

lemma onCount_true (code t : ℕ) (L : List (ℤ × ℤ)) (c : ℕ) (hc : L.length = c) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t)
    (h : cell code t = pat true L) : onCount code t + c = (2 * t + 1) ^ 2 := by
  unfold onCount
  rw [h, ← hc, ← count_mem t L hn hb, ← Finset.sum_add_distrib]
  have e : ∀ i ∈ Finset.range (2 * t + 1),
      (∑ j ∈ Finset.range (2 * t + 1), (if pat true L ((i : ℤ) - t) ((j : ℤ) - t) = true then 1 else 0)
        + ∑ j ∈ Finset.range (2 * t + 1), (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0))
      = 2 * t + 1 := by
    intro i _
    rw [← Finset.sum_add_distrib]
    have e2 : ∀ j ∈ Finset.range (2 * t + 1),
        ((if pat true L ((i : ℤ) - t) ((j : ℤ) - t) = true then 1 else 0)
          + (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) : ℕ) = 1 := by
      intro j _
      unfold pat
      by_cases hm : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [hm]
    rw [Finset.sum_congr rfl e2]
    simp
  rw [Finset.sum_congr rfl e]
  simp
  ring

def L1 : List (ℤ × ℤ) := [(0, 0)]
def L4 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 1), (1, 0)]
def L5 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
def L9 : List (ℤ × ℤ) := [(-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
def L13 : List (ℤ × ℤ) :=
  [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2),
   (1, -1), (1, 0), (1, 1), (2, 0)]

lemma inBox_L1 : inBox L1 := by unfold inBox L1; decide
lemma inBox_L4 : inBox L4 := by unfold inBox L4; decide
lemma inBox_L5 : inBox L5 := by unfold inBox L5; decide
lemma inBox_L9 : inBox L9 := by unfold inBox L9; decide
lemma inBox_L13 : inBox L13 := by unfold inBox L13; decide

/-! ### Rule 221 evolution -/

lemma r221_0 : cell 221 0 = pat false L1 := cell_zero 221

lemma r221_1 : cell 221 1 = pat true L1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, r221_0]
  exact step_pat 221 false true L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)

lemma r221_2 : cell 221 2 = pat false L4 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, r221_1]
  exact step_pat 221 true false L1 L4 inBox_L1 inBox_L4 (by decide) (by decide)

lemma r221_3 : cell 221 3 = pat true L5 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, r221_2]
  exact step_pat 221 false true L4 L5 inBox_L4 inBox_L5 (by decide) (by decide)

lemma r221_step34 : nxt 221 (pat true L5) = pat false L9 :=
  step_pat 221 true false L5 L9 inBox_L5 inBox_L9 (by decide) (by decide)

lemma r221_step43 : nxt 221 (pat false L9) = pat true L5 :=
  step_pat 221 false true L9 L5 inBox_L9 inBox_L5 (by decide) (by decide)

lemma r221_per (m : ℕ) : cell 221 (3 + 2 * m) = pat true L5 ∧ cell 221 (3 + 2 * m + 1) = pat false L9 := by
  induction m with
  | zero =>
    refine ⟨r221_3, ?_⟩
    rw [show 3 + 2 * 0 + 1 = 3 + 1 from rfl, cell_succ, r221_3]
    exact r221_step34
  | succ k ih =>
    have h1 : cell 221 (3 + 2 * (k + 1)) = pat true L5 := by
      rw [show 3 + 2 * (k + 1) = (3 + 2 * k + 1) + 1 by ring, cell_succ, ih.2]
      exact r221_step43
    refine ⟨h1, ?_⟩
    rw [cell_succ, h1]
    exact r221_step34

/-! ### Rule 253 evolution -/

lemma r253_0 : cell 253 0 = pat false L1 := cell_zero 253

lemma r253_1 : cell 253 1 = pat true L1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, r253_0]
  exact step_pat 253 false true L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)

lemma r253_2 : cell 253 2 = pat false L4 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, r253_1]
  exact step_pat 253 true false L1 L4 inBox_L1 inBox_L4 (by decide) (by decide)

lemma r253_3 : cell 253 3 = pat true L5 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, r253_2]
  exact step_pat 253 false true L4 L5 inBox_L4 inBox_L5 (by decide) (by decide)

lemma r253_step34 : nxt 253 (pat true L5) = pat false L13 :=
  step_pat 253 true false L5 L13 inBox_L5 inBox_L13 (by decide) (by decide)

lemma r253_step43 : nxt 253 (pat false L13) = pat true L5 :=
  step_pat 253 false true L13 L5 inBox_L13 inBox_L5 (by decide) (by decide)

lemma r253_per (m : ℕ) : cell 253 (3 + 2 * m) = pat true L5 ∧ cell 253 (3 + 2 * m + 1) = pat false L13 := by
  induction m with
  | zero =>
    refine ⟨r253_3, ?_⟩
    rw [show 3 + 2 * 0 + 1 = 3 + 1 from rfl, cell_succ, r253_3]
    exact r253_step34
  | succ k ih =>
    have h1 : cell 253 (3 + 2 * (k + 1)) = pat true L5 := by
      rw [show 3 + 2 * (k + 1) = (3 + 2 * k + 1) + 1 by ring, cell_succ, ih.2]
      exact r253_step43
    refine ⟨h1, ?_⟩
    rw [cell_succ, h1]
    exact r253_step34

/-! ### Rule 1 (A269907) evolution -/

lemma r1_0 : cell 1 0 = pat false L1 := cell_zero 1

lemma r1_step01 : nxt 1 (pat false L1) = pat true L5 :=
  step_pat 1 false true L1 L5 inBox_L1 inBox_L5 (by decide) (by decide)

lemma r1_step10 : nxt 1 (pat true L5) = pat false L1 :=
  step_pat 1 true false L5 L1 inBox_L5 inBox_L1 (by decide) (by decide)

lemma r1_per (m : ℕ) : cell 1 (2 * m) = pat false L1 ∧ cell 1 (2 * m + 1) = pat true L5 := by
  induction m with
  | zero =>
    refine ⟨r1_0, ?_⟩
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, cell_succ, r1_0]
    exact r1_step01
  | succ k ih =>
    have h1 : cell 1 (2 * (k + 1)) = pat false L1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, cell_succ, ih.2]
      exact r1_step10
    refine ⟨h1, ?_⟩
    rw [cell_succ, h1]
    exact r1_step01

/-! ### Stage 2^n - 1 helper and exact formulas -/

lemma stage_odd_ge3 (n : ℕ) (hn : 1 < n) : ∃ m : ℕ, 2 ^ n - 1 = 3 + 2 * m := by
  have h1 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ^ n % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    omega
  exact ⟨(2 ^ n - 4) / 2, by omega⟩

lemma a_eq_253 (n : ℕ) : aOf 253 n = a n := by
  unfold a aOf onCount
  rcases n with _ | _ | k
  · simp [r253_0, r221_0]
  · simp [r253_1, r221_1]
  · obtain ⟨m, hm⟩ := stage_odd_ge3 (k + 2) (by omega)
    rw [hm, (r253_per m).1, (r221_per m).1]

lemma a_eq_1 (n : ℕ) (hn : 1 < n) : a n = aOf 1 n := by
  unfold a aOf onCount
  obtain ⟨m, hm⟩ := stage_odd_ge3 n hn
  have h1 : cell 1 (3 + 2 * m) = pat true L5 := by
    rw [show 3 + 2 * m = 2 * (m + 1) + 1 by ring]
    exact (r1_per (m + 1)).2
  rw [hm, (r221_per m).1, h1]

lemma a_closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 4 := by
  obtain ⟨m, hm⟩ := stage_odd_ge3 n hn
  have hcell : cell 221 (2 ^ n - 1) = pat true L5 := by
    rw [hm]
    exact (r221_per m).1
  have hge : 1 ≤ 2 ^ n - 1 := by omega
  have hcnt := onCount_true 221 (2 ^ n - 1) L5 5 rfl (by decide)
    (fun p hp => by have hb := inBox_L5 p hp; omega) hcell
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hcast : ((a n : ℕ) : ℤ) + 5 = (2 * ((2 ^ n - 1 : ℕ) : ℤ) + 1) ^ 2 := by
    unfold a aOf
    exact_mod_cast hcnt
  have hsub : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  rw [hsub] at hcast
  have h4 : (4 : ℤ) ^ n = ((2 : ℤ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4]
  linarith

lemma a0_val : a 0 = 1 :=
  onCount_false 221 0 L1 1 rfl (by decide) (by decide) r221_0

lemma a1_val : a 1 = 8 := by
  have h := onCount_true 221 1 L1 1 rfl (by decide) (by decide) r221_1
  unfold a aOf
  simpa using (by omega : onCount 221 1 = 8)

lemma a_rec (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) + 8 * (a (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega]
  rw [a_closed (m + 5) (by omega), a_closed (m + 4) (by omega),
      a_closed (m + 3) (by omega), a_closed (m + 2) (by omega)]
  simp only [pow_add]
  ring

/-! ### Controls: all 16 listed OEIS data terms of A270935 and initial terms of A269907 -/

lemma a_val_of_eq (n k : ℕ) (hn : 1 < n) (hk : (4 * 4 ^ n - 4 * 2 ^ n - 4 : ℤ) = (k : ℤ)) : a n = k := by
  have h := a_closed n hn
  omega

lemma a_val_2 : a 2 = 44 := a_val_of_eq 2 44 (by omega) (by norm_num)
lemma a_val_3 : a 3 = 220 := a_val_of_eq 3 220 (by omega) (by norm_num)
lemma a_val_4 : a 4 = 956 := a_val_of_eq 4 956 (by omega) (by norm_num)
/-! ### Generating function -/

open PowerSeries in
lemma a_gf :
    A = (1 + X + 2 * X ^ 2 + 16 * X ^ 3 - 32 * X ^ 4) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  have hden : constantCoeff (((1 - X) * (1 - 2 * X) * (1 - 4 * X)) : ℚ⟦X⟧) ≠ 0 := by simp
  have eQ : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      C (1 : ℚ) * A + C (-7 : ℚ) * (A * X ^ 1) + C (14 : ℚ) * (A * X ^ 2) + C (-8 : ℚ) * (A * X ^ 3) := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have eP : (1 + X + 2 * X ^ 2 + 16 * X ^ 3 - 32 * X ^ 4 : ℚ⟦X⟧) =
      C (1 : ℚ) + C (1 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (16 : ℚ) * X ^ 3 + C (-32 : ℚ) * X ^ 4 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have key : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) = 1 + X + 2 * X ^ 2 + 16 * X ^ 3 - 32 * X ^ 4 := by
    rw [eQ, eP]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num [a0_val, a1_val, a_val_2, a_val_3, a_val_4]
    · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
        show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
        show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, ↓reduceIte]
      have hr : (a n : ℚ) = 7 * (a (n - 1) : ℚ) - 14 * (a (n - 2) : ℚ) + 8 * (a (n - 3) : ℚ) := by
        exact_mod_cast a_rec n hn
      linarith
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

end CAOEISA270935Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a270935.main :=
  ⟨CAOEISA270935Aux.a_eq_253, CAOEISA270935Aux.a_closed, CAOEISA270935Aux.a_eq_1,
   CAOEISA270935Aux.a_rec, CAOEISA270935Aux.a_gf⟩
