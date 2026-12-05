import OMAStatements.S_oeis_a273335
import Mathlib
-- oeis-a273335: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace CAOEISA273335Aux

open OMA.S_oeis_a273335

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
def L5 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
def L8 : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

lemma inBox_L1 : inBox L1 := by unfold inBox L1; decide
lemma inBox_L5 : inBox L5 := by unfold inBox L5; decide
lemma inBox_L8 : inBox L8 := by unfold inBox L8; decide

/-! ### Uniform evolution for Rules 657 and 665 -/

lemma fam_step01 (code : ℕ) (hc : code = 657 ∨ code = 665) :
    nxt code (pat false L1) = pat true L5 := by
  rcases hc with rfl | rfl <;>
    exact step_pat _ false true L1 L5 inBox_L1 inBox_L5 (by decide) (by decide)

lemma fam_step12 (code : ℕ) (hc : code = 657 ∨ code = 665) :
    nxt code (pat true L5) = pat true L8 := by
  rcases hc with rfl | rfl <;>
    exact step_pat _ true true L5 L8 inBox_L5 inBox_L8 (by decide) (by decide)

lemma fam_step23 (code : ℕ) (hc : code = 657 ∨ code = 665) :
    nxt code (pat true L8) = pat true L1 := by
  rcases hc with rfl | rfl <;>
    exact step_pat _ true true L8 L1 inBox_L8 inBox_L1 (by decide) (by decide)

lemma fam_step33 (code : ℕ) (hc : code = 657 ∨ code = 665) :
    nxt code (pat true L1) = pat true L1 := by
  rcases hc with rfl | rfl <;>
    exact step_pat _ true true L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)

lemma fam_0 (code : ℕ) : cell code 0 = pat false L1 := cell_zero code

lemma fam_1 (code : ℕ) (hc : code = 657 ∨ code = 665) : cell code 1 = pat true L5 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, fam_0]
  exact fam_step01 code hc

lemma fam_2 (code : ℕ) (hc : code = 657 ∨ code = 665) : cell code 2 = pat true L8 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, fam_1 code hc]
  exact fam_step12 code hc

lemma fam_3 (code : ℕ) (hc : code = 657 ∨ code = 665) : cell code 3 = pat true L1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, fam_2 code hc]
  exact fam_step23 code hc

lemma fam_ge3 (code : ℕ) (hc : code = 657 ∨ code = 665) (t : ℕ) (ht : 3 ≤ t) :
    cell code t = pat true L1 := by
  induction t, ht using Nat.le_induction with
  | base => exact fam_3 code hc
  | succ k _ ih =>
    rw [cell_succ, ih]
    exact fam_step33 code hc

lemma fam_cell_eq (t : ℕ) : cell 665 t = cell 657 t := by
  rcases Nat.lt_or_ge t 3 with hlt | hge
  · interval_cases t
    · rw [fam_0, fam_0]
    · rw [fam_1 665 (Or.inr rfl), fam_1 657 (Or.inl rfl)]
    · rw [fam_2 665 (Or.inr rfl), fam_2 657 (Or.inl rfl)]
  · rw [fam_ge3 665 (Or.inr rfl) t hge, fam_ge3 657 (Or.inl rfl) t hge]

lemma a_eq_665 (n : ℕ) : aOf 665 n = a n := by
  unfold a aOf onCount
  rw [fam_cell_eq]

/-! ### Rule 261 (A271061) evolution and comparison -/

lemma r261_0 : cell 261 0 = pat false L1 := cell_zero 261

lemma r261_step01 : nxt 261 (pat false L1) = pat true L1 :=
  step_pat 261 false true L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)

lemma r261_step10 : nxt 261 (pat true L1) = pat false L1 :=
  step_pat 261 true false L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)

lemma r261_per (m : ℕ) : cell 261 (2 * m) = pat false L1 ∧ cell 261 (2 * m + 1) = pat true L1 := by
  induction m with
  | zero =>
    refine ⟨r261_0, ?_⟩
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, cell_succ, r261_0]
    exact r261_step01
  | succ k ih =>
    have h1 : cell 261 (2 * (k + 1)) = pat false L1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, cell_succ, ih.2]
      exact r261_step10
    refine ⟨h1, ?_⟩
    rw [cell_succ, h1]
    exact r261_step01

lemma stage_odd_ge1 (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, 2 ^ n - 1 = 2 * m + 1 := by
  have h1 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ^ n % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    omega
  exact ⟨(2 ^ n - 2) / 2, by omega⟩

/-! ### Exact formulas -/

lemma a_closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 2 ^ (n + 2) * (2 ^ n - 1) := by
  have hge4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hge3 : 3 ≤ 2 ^ n - 1 := by omega
  have hcell : cell 657 (2 ^ n - 1) = pat true L1 := fam_ge3 657 (Or.inl rfl) (2 ^ n - 1) hge3
  have hcnt := onCount_true 657 (2 ^ n - 1) L1 1 rfl (by decide)
    (fun p hp => by have hb := inBox_L1 p hp; omega) hcell
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hcast : ((a n : ℕ) : ℤ) + 1 = (2 * ((2 ^ n - 1 : ℕ) : ℤ) + 1) ^ 2 := by
    unfold a aOf
    exact_mod_cast hcnt
  have hsub : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  rw [hsub] at hcast
  rw [pow_add]
  norm_num
  linarith

lemma a0_val : a 0 = 1 :=
  onCount_false 657 0 L1 1 rfl (by decide) (by decide) (fam_0 657)

lemma a1_val : a 1 = 4 := by
  have h := onCount_true 657 1 L5 5 rfl (by decide) (by decide) (fam_1 657 (Or.inl rfl))
  unfold a aOf
  simpa using (by omega : onCount 657 1 = 4)

lemma a261_0_val : aOf 261 0 = 1 :=
  onCount_false 261 0 L1 1 rfl (by decide) (by decide) r261_0

lemma a261_1_val : aOf 261 1 = 8 := by
  have h := onCount_true 261 1 L1 1 rfl (by decide) (by decide) (r261_per 0).2
  unfold aOf
  simpa using (by omega : onCount 261 1 = 8)

lemma a_diff_261 (n : ℕ) : a n ≠ aOf 261 n ↔ n = 1 := by
  rcases n with _ | _ | k
  · simp [a0_val, a261_0_val]
  · simp [a1_val, a261_1_val]
  · obtain ⟨m, hm⟩ := stage_odd_ge1 (k + 2) (by omega)
    have hge4 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcell657 : cell 657 (2 ^ (k + 2) - 1) = pat true L1 :=
      fam_ge3 657 (Or.inl rfl) (2 ^ (k + 2) - 1) (by omega)
    have hcell261 : cell 261 (2 ^ (k + 2) - 1) = pat true L1 := by
      rw [hm]
      exact (r261_per m).2
    have heq : a (k + 2) = aOf 261 (k + 2) := by
      unfold a aOf onCount
      rw [hcell657, hcell261]
    simp [heq]

lemma a_rec (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 8 * (a (n - 2) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
  rw [a_closed (m + 4) (by omega), a_closed (m + 3) (by omega), a_closed (m + 2) (by omega)]
  simp only [pow_add]
  ring

/-! ### Controls: all 16 listed OEIS data terms of A273335 -/

lemma a_val_of_eq (n k : ℕ) (hn : 1 < n) (hk : (2 ^ (n + 2) * (2 ^ n - 1) : ℤ) = (k : ℤ)) : a n = k := by
  have h := a_closed n hn
  omega

lemma a_val_2 : a 2 = 48 := a_val_of_eq 2 48 (by omega) (by norm_num)
lemma a_val_3 : a 3 = 224 := a_val_of_eq 3 224 (by omega) (by norm_num)
/-! ### Generating function -/

open PowerSeries in
lemma a_gf :
    A = (1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3) * ((1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  have hden : constantCoeff (((1 - 2 * X) * (1 - 4 * X)) : ℚ⟦X⟧) ≠ 0 := by simp
  have eQ : A * ((1 - 2 * X) * (1 - 4 * X)) =
      C (1 : ℚ) * A + C (-6 : ℚ) * (A * X ^ 1) + C (8 : ℚ) * (A * X ^ 2) := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have eP : (1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3 : ℚ⟦X⟧) =
      C (1 : ℚ) + C (-2 : ℚ) * X ^ 1 + C (32 : ℚ) * X ^ 2 + C (-32 : ℚ) * X ^ 3 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have key : A * ((1 - 2 * X) * (1 - 4 * X)) = 1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3 := by
    rw [eQ, eP]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [a0_val, a1_val, a_val_2, a_val_3]
    · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
        show n - 3 ≠ 0 by omega, ↓reduceIte]
      have hr : (a n : ℚ) = 6 * (a (n - 1) : ℚ) - 8 * (a (n - 2) : ℚ) := by
        exact_mod_cast a_rec n hn
      linarith
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

end CAOEISA273335Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a273335.main :=
  ⟨CAOEISA273335Aux.a_eq_665, CAOEISA273335Aux.a_diff_261, CAOEISA273335Aux.a_closed,
   CAOEISA273335Aux.a_rec, CAOEISA273335Aux.a_gf⟩
