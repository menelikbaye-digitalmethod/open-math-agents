import OMAStatements.S_oeis_a273310
import Mathlib
-- oeis-a273310: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace CAOEISA273310Aux

open OMA.S_oeis_a273310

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
def L8 : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]
def L9 : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
def L9c : List (ℤ × ℤ) := [(-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]

lemma inBox_L1 : inBox L1 := by unfold inBox L1; decide
lemma inBox_L4 : inBox L4 := by unfold inBox L4; decide
lemma inBox_L5 : inBox L5 := by unfold inBox L5; decide
lemma inBox_L8 : inBox L8 := by unfold inBox L8; decide
lemma inBox_L9 : inBox L9 := by unfold inBox L9; decide
lemma inBox_L9c : inBox L9c := by unfold inBox L9c; decide

/-! ### Uniform evolution for Rules 641, 649, 897, 905 -/

lemma fam_step01 (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    nxt code (pat false L1) = pat true L5 := by
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact step_pat _ false true L1 L5 inBox_L1 inBox_L5 (by decide) (by decide)

lemma fam_step12 (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    nxt code (pat true L5) = pat true L8 := by
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact step_pat _ true true L5 L8 inBox_L5 inBox_L8 (by decide) (by decide)

lemma fam_step23 (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    nxt code (pat true L8) = pat true L9 := by
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact step_pat _ true true L8 L9 inBox_L8 inBox_L9 (by decide) (by decide)

lemma fam_step32 (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    nxt code (pat true L9) = pat true L8 := by
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact step_pat _ true true L9 L8 inBox_L9 inBox_L8 (by decide) (by decide)

lemma fam_0 (code : ℕ) : cell code 0 = pat false L1 := cell_zero code

lemma fam_1 (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    cell code 1 = pat true L5 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, fam_0]
  exact fam_step01 code hc

lemma fam_2 (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    cell code 2 = pat true L8 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, fam_1 code hc]
  exact fam_step12 code hc

lemma fam_per (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) (m : ℕ) :
    cell code (2 + 2 * m) = pat true L8 ∧ cell code (2 + 2 * m + 1) = pat true L9 := by
  induction m with
  | zero =>
    refine ⟨fam_2 code hc, ?_⟩
    rw [show 2 + 2 * 0 + 1 = 2 + 1 from rfl, cell_succ, fam_2 code hc]
    exact fam_step23 code hc
  | succ k ih =>
    have h1 : cell code (2 + 2 * (k + 1)) = pat true L8 := by
      rw [show 2 + 2 * (k + 1) = (2 + 2 * k + 1) + 1 by ring, cell_succ, ih.2]
      exact fam_step32 code hc
    refine ⟨h1, ?_⟩
    rw [cell_succ, h1]
    exact fam_step23 code hc

lemma fam_cell_eq (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) (t : ℕ) :
    cell code t = cell 641 t := by
  have h641 : (641 : ℕ) = 641 ∨ (641 : ℕ) = 649 ∨ (641 : ℕ) = 897 ∨ (641 : ℕ) = 905 := Or.inl rfl
  rcases t with _ | _ | t'
  · rw [fam_0, fam_0]
  · rw [fam_1 code hc, fam_1 641 h641]
  · rcases Nat.even_or_odd t' with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ht : t' + 2 = 2 + 2 * m := by omega
      rw [ht, (fam_per code hc m).1, (fam_per 641 h641 m).1]
    · have ht : t' + 2 = 2 + 2 * m + 1 := by omega
      rw [ht, (fam_per code hc m).2, (fam_per 641 h641 m).2]

lemma aOf_eq (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) (n : ℕ) :
    aOf code n = a n := by
  unfold a aOf onCount
  rw [fam_cell_eq code hc]

lemma a_eq_649 (n : ℕ) : aOf 649 n = a n := aOf_eq 649 (Or.inr (Or.inl rfl)) n
lemma a_eq_897 (n : ℕ) : aOf 897 n = a n := aOf_eq 897 (Or.inr (Or.inr (Or.inl rfl))) n
lemma a_eq_905 (n : ℕ) : aOf 905 n = a n := aOf_eq 905 (Or.inr (Or.inr (Or.inr rfl))) n

/-! ### Rule 275 (A271092) evolution and comparison -/

lemma r275_0 : cell 275 0 = pat false L1 := cell_zero 275

lemma r275_1 : cell 275 1 = pat true L4 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, r275_0]
  exact step_pat 275 false true L1 L4 inBox_L1 inBox_L4 (by decide) (by decide)

lemma r275_2 : cell 275 2 = pat false L5 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, r275_1]
  exact step_pat 275 true false L4 L5 inBox_L4 inBox_L5 (by decide) (by decide)

lemma r275_step23 : nxt 275 (pat false L5) = pat true L9c :=
  step_pat 275 false true L5 L9c inBox_L5 inBox_L9c (by decide) (by decide)

lemma r275_step32 : nxt 275 (pat true L9c) = pat false L5 :=
  step_pat 275 true false L9c L5 inBox_L9c inBox_L5 (by decide) (by decide)

lemma r275_per (m : ℕ) : cell 275 (2 + 2 * m) = pat false L5 ∧ cell 275 (2 + 2 * m + 1) = pat true L9c := by
  induction m with
  | zero =>
    refine ⟨r275_2, ?_⟩
    rw [show 2 + 2 * 0 + 1 = 2 + 1 from rfl, cell_succ, r275_2]
    exact r275_step23
  | succ k ih =>
    have h1 : cell 275 (2 + 2 * (k + 1)) = pat false L5 := by
      rw [show 2 + 2 * (k + 1) = (2 + 2 * k + 1) + 1 by ring, cell_succ, ih.2]
      exact r275_step32
    refine ⟨h1, ?_⟩
    rw [cell_succ, h1]
    exact r275_step23

/-! ### Stage 2^n - 1 helper and exact formulas -/

lemma stage_odd_ge3 (n : ℕ) (hn : 1 < n) : ∃ m : ℕ, 2 ^ n - 1 = 2 + 2 * m + 1 := by
  have h1 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ^ n % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    omega
  exact ⟨(2 ^ n - 4) / 2, by omega⟩

lemma a_closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := by
  obtain ⟨m, hm⟩ := stage_odd_ge3 n hn
  have h641 : (641 : ℕ) = 641 ∨ (641 : ℕ) = 649 ∨ (641 : ℕ) = 897 ∨ (641 : ℕ) = 905 := Or.inl rfl
  have hcell : cell 641 (2 ^ n - 1) = pat true L9 := by
    rw [hm]
    exact (fam_per 641 h641 m).2
  have hcnt := onCount_true 641 (2 ^ n - 1) L9 9 rfl (by decide)
    (fun p hp => by have hb := inBox_L9 p hp; omega) hcell
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hcast : ((a n : ℕ) : ℤ) + 9 = (2 * ((2 ^ n - 1 : ℕ) : ℤ) + 1) ^ 2 := by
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
  onCount_false 641 0 L1 1 rfl (by decide) (by decide) (fam_0 641)

lemma a1_val : a 1 = 4 := by
  have h641 : (641 : ℕ) = 641 ∨ (641 : ℕ) = 649 ∨ (641 : ℕ) = 897 ∨ (641 : ℕ) = 905 := Or.inl rfl
  have h := onCount_true 641 1 L5 5 rfl (by decide) (by decide) (fam_1 641 h641)
  unfold a aOf
  simpa using (by omega : onCount 641 1 = 4)

lemma a275_0_val : aOf 275 0 = 1 :=
  onCount_false 275 0 L1 1 rfl (by decide) (by decide) r275_0

lemma a275_1_val : aOf 275 1 = 5 := by
  have h := onCount_true 275 1 L4 4 rfl (by decide) (by decide) r275_1
  unfold aOf
  simpa using (by omega : onCount 275 1 = 5)

lemma a275_closed (n : ℕ) (hn : 1 < n) : (aOf 275 n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := by
  obtain ⟨m, hm⟩ := stage_odd_ge3 n hn
  have hcell : cell 275 (2 ^ n - 1) = pat true L9c := by
    rw [hm]
    exact (r275_per m).2
  have hcnt := onCount_true 275 (2 ^ n - 1) L9c 9 rfl (by decide)
    (fun p hp => by have hb := inBox_L9c p hp; omega) hcell
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hcast : ((aOf 275 n : ℕ) : ℤ) + 9 = (2 * ((2 ^ n - 1 : ℕ) : ℤ) + 1) ^ 2 := by
    unfold aOf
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

lemma a_diff_275 (n : ℕ) : a n ≠ aOf 275 n ↔ n = 1 := by
  rcases n with _ | _ | k
  · simp [a0_val, a275_0_val]
  · simp [a1_val, a275_1_val]
  · have h1 := a_closed (k + 2) (by omega)
    have h2 := a275_closed (k + 2) (by omega)
    have heq : a (k + 2) = aOf 275 (k + 2) := by exact_mod_cast (h1.trans h2.symm)
    simp [heq]

lemma a_rec (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) + 8 * (a (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega]
  rw [a_closed (m + 5) (by omega), a_closed (m + 4) (by omega),
      a_closed (m + 3) (by omega), a_closed (m + 2) (by omega)]
  simp only [pow_add]
  ring

/-! ### Controls: all 16 listed OEIS data terms of A273310 -/

lemma a_val_of_eq (n k : ℕ) (hn : 1 < n) (hk : (4 * 4 ^ n - 4 * 2 ^ n - 8 : ℤ) = (k : ℤ)) : a n = k := by
  have h := a_closed n hn
  omega

lemma a_val_2 : a 2 = 40 := a_val_of_eq 2 40 (by omega) (by norm_num)
lemma a_val_3 : a 3 = 216 := a_val_of_eq 3 216 (by omega) (by norm_num)
lemma a_val_4 : a 4 = 952 := a_val_of_eq 4 952 (by omega) (by norm_num)
/-! ### Generating function -/

open PowerSeries in
lemma a_gf :
    A = (1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  have hden : constantCoeff (((1 - X) * (1 - 2 * X) * (1 - 4 * X)) : ℚ⟦X⟧) ≠ 0 := by simp
  have eQ : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      C (1 : ℚ) * A + C (-7 : ℚ) * (A * X ^ 1) + C (14 : ℚ) * (A * X ^ 2) + C (-8 : ℚ) * (A * X ^ 3) := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have eP : (1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4 : ℚ⟦X⟧) =
      C (1 : ℚ) + C (-3 : ℚ) * X ^ 1 + C (26 : ℚ) * X ^ 2 + C (-16 : ℚ) * X ^ 3 + C (-32 : ℚ) * X ^ 4 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have key : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) = 1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4 := by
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

end CAOEISA273310Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a273310.main :=
  ⟨CAOEISA273310Aux.a_eq_649, CAOEISA273310Aux.a_eq_897, CAOEISA273310Aux.a_eq_905,
   CAOEISA273310Aux.a_diff_275, CAOEISA273310Aux.a_closed, CAOEISA273310Aux.a_rec,
   CAOEISA273310Aux.a_gf⟩
