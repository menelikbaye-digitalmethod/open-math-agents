import OMAReductions.R_oeis_a206198_R1

namespace Proof_oeis_a206198_R1_H1

open OMA.S_oeis_a206198
open scoped Classical

abbrev Col := ZMod 4
abbrev Grid (n : ℕ) := Fin (n + 1) → Fin (n + 1) → Col
abbrev HEdge (n : ℕ) := Fin (n + 1) → Fin n → Col
abbrev VEdge (n : ℕ) := Fin n → Fin (n + 1) → Col

def myAcross {n : ℕ} (u : Grid n) : HEdge n := fun i j => u i j.castSucc - u i j.succ
def myDown {n : ℕ} (u : Grid n) : VEdge n := fun i j => u i.castSucc j - u i.succ j

def myEdgeSum {n : ℕ} (f : Fin n → Col) (i : Fin (n + 1)) : Col :=
  ∑ j ∈ Finset.range i.val, if hj : j < n then f ⟨j, hj⟩ else 0

def myLift {n : ℕ} (a : Col) (h : HEdge n) (v : VEdge n) : Grid n :=
  fun i j => a - myEdgeSum (fun k => v k 0) i - myEdgeSum (h i) j

/-!
## Part 1: Natural-indexed access, face perimeters, and local pair constraints
-/

def uAt {n : ℕ} (u : Grid n) (r c : ℕ) : Col :=
  if h : r < n + 1 ∧ c < n + 1 then u ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

lemma uAt_of_lt {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n + 1) (hc : c < n + 1) :
    uAt u r c = u ⟨r, hr⟩ ⟨c, hc⟩ := by
  simp [uAt, hr, hc]

def perim4 (a b c d : Col) : ℕ :=
  (a - b).val + (b - c).val + (c - d).val + (d - a).val

def facePerim {n : ℕ} (u : Grid n) (r c : ℕ) : ℕ :=
  perim4 (uAt u r c) (uAt u r (c + 1)) (uAt u (r + 1) (c + 1)) (uAt u (r + 1) c)

def isOne {n : ℕ} (u : Grid n) (r c : ℕ) : Bool :=
  !decide (uAt u r c = uAt u r (c + 1) ∧
    uAt u r c = uAt u (r + 1) c ∧
    uAt u r c = uAt u (r + 1) (c + 1))

def six (a b c d e f : Col) : ℕ → ℕ
  | 0 => a.val
  | 1 => b.val
  | 2 => c.val
  | 3 => d.val
  | 4 => e.val
  | _ => f.val

lemma zmod4_sub_val (x y : Col) :
    (x - y).val + y.val = x.val + if x.val < y.val then 4 else 0 := by
  revert x y; decide

lemma sub_val_add_symm (x y : Col) :
    (x - y).val + (y - x).val = if x = y then 0 else 4 := by
  revert x y; decide

lemma sub_val_eq_zero_iff (x y : Col) : (x - y).val = 0 ↔ x = y := by
  revert x y; decide

lemma sub_val_pos_of_ne {x y : Col} (h : x ≠ y) : 1 ≤ (x - y).val := by
  have := (sub_val_eq_zero_iff x y).not.mpr h
  omega

lemma perim4_mod4 (a b c d : Col) : perim4 a b c d % 4 = 0 := by
  unfold perim4
  have h1 := zmod4_sub_val a b
  have h2 := zmod4_sub_val b c
  have h3 := zmod4_sub_val c d
  have h4 := zmod4_sub_val d a
  split_ifs at h1 h2 h3 h4 <;> omega

lemma perim4_eq_zero_iff (a b c d : Col) :
    perim4 a b c d = 0 ↔ a = b ∧ a = d ∧ a = c := by
  unfold perim4
  constructor
  · intro h
    have h1 : a = b := (sub_val_eq_zero_iff a b).mp (by omega)
    have h2 : b = c := (sub_val_eq_zero_iff b c).mp (by omega)
    have h3 : c = d := (sub_val_eq_zero_iff c d).mp (by omega)
    exact ⟨h1, h1.trans (h2.trans h3), h1.trans h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

lemma ups_six_eq (a b c d e f : Col) :
    (a - b).val + (b - c).val + (c - d).val + (d - e).val + (e - f).val + (f - a).val =
      4 * ups (six a b c d e f) := by
  have h1 := zmod4_sub_val a b
  have h2 := zmod4_sub_val b c
  have h3 := zmod4_sub_val c d
  have h4 := zmod4_sub_val d e
  have h5 := zmod4_sub_val e f
  have h6 := zmod4_sub_val f a
  have hups : ups (six a b c d e f) =
      (if a.val < b.val then 1 else 0) + (if b.val < c.val then 1 else 0) +
      (if c.val < d.val then 1 else 0) + (if d.val < e.val then 1 else 0) +
      (if e.val < f.val then 1 else 0) + (if f.val < a.val then 1 else 0) := by
    unfold ups
    rw [Finset.card_filter]
    simp [Finset.sum_range_succ, six]
  rw [hups]
  split_ifs at h1 h2 h3 h4 h5 h6 ⊢ <;> omega

lemma ups_six_iff (a b c d e f : Col) :
    ups (six a b c d e f) = 1 ↔
      (a - b).val + (b - c).val + (c - d).val + (d - e).val + (e - f).val + (f - a).val = 4 := by
  have h := ups_six_eq a b c d e f
  omega

lemma good_iff_six {n : ℕ} (u : Grid n) :
    Good u ↔
      (∀ i j : ℕ, i + 1 ≤ n → j + 2 ≤ n →
        (uAt u i j - uAt u i (j + 1)).val + (uAt u i (j + 1) - uAt u i (j + 2)).val +
        (uAt u i (j + 2) - uAt u (i + 1) (j + 2)).val +
        (uAt u (i + 1) (j + 2) - uAt u (i + 1) (j + 1)).val +
        (uAt u (i + 1) (j + 1) - uAt u (i + 1) j).val +
        (uAt u (i + 1) j - uAt u i j).val = 4) ∧
      (∀ i j : ℕ, i + 2 ≤ n → j + 1 ≤ n →
        (uAt u i j - uAt u i (j + 1)).val + (uAt u i (j + 1) - uAt u (i + 1) (j + 1)).val +
        (uAt u (i + 1) (j + 1) - uAt u (i + 2) (j + 1)).val +
        (uAt u (i + 2) (j + 1) - uAt u (i + 2) j).val +
        (uAt u (i + 2) j - uAt u (i + 1) j).val +
        (uAt u (i + 1) j - uAt u i j).val = 4) := by
  have h23 : ∀ i j (hi : i + 1 ≤ n) (hj : j + 2 ≤ n),
      ups (cyc23 (ent u) i j) = 1 ↔
        (uAt u i j - uAt u i (j + 1)).val + (uAt u i (j + 1) - uAt u i (j + 2)).val +
        (uAt u i (j + 2) - uAt u (i + 1) (j + 2)).val +
        (uAt u (i + 1) (j + 2) - uAt u (i + 1) (j + 1)).val +
        (uAt u (i + 1) (j + 1) - uAt u (i + 1) j).val +
        (uAt u (i + 1) j - uAt u i j).val = 4 := by
    intro i j hi hj
    have hw : cyc23 (ent u) i j = six
        (uAt u i j) (uAt u i (j + 1)) (uAt u i (j + 2))
        (uAt u (i + 1) (j + 2)) (uAt u (i + 1) (j + 1)) (uAt u (i + 1) j) := by
      funext k
      rcases k with _ | _ | _ | _ | _ | k <;>
        simp [cyc23, six, ent, uAt, show i < n + 1 by omega, show i + 1 < n + 1 by omega,
          show j < n + 1 by omega, show j + 1 < n + 1 by omega, show j + 2 < n + 1 by omega] <;> rfl
    rw [hw, ups_six_iff]
  have h32 : ∀ i j (hi : i + 2 ≤ n) (hj : j + 1 ≤ n),
      ups (cyc32 (ent u) i j) = 1 ↔
        (uAt u i j - uAt u i (j + 1)).val + (uAt u i (j + 1) - uAt u (i + 1) (j + 1)).val +
        (uAt u (i + 1) (j + 1) - uAt u (i + 2) (j + 1)).val +
        (uAt u (i + 2) (j + 1) - uAt u (i + 2) j).val +
        (uAt u (i + 2) j - uAt u (i + 1) j).val +
        (uAt u (i + 1) j - uAt u i j).val = 4 := by
    intro i j hi hj
    have hw : cyc32 (ent u) i j = six
        (uAt u i j) (uAt u i (j + 1)) (uAt u (i + 1) (j + 1))
        (uAt u (i + 2) (j + 1)) (uAt u (i + 2) j) (uAt u (i + 1) j) := by
      funext k
      rcases k with _ | _ | _ | _ | _ | k <;>
        simp [cyc32, six, ent, uAt, show i < n + 1 by omega, show i + 1 < n + 1 by omega,
          show i + 2 < n + 1 by omega, show j < n + 1 by omega, show j + 1 < n + 1 by omega] <;> rfl
    rw [hw, ups_six_iff]
  constructor
  · intro hg
    exact ⟨fun i j hi hj => (h23 i j hi hj).mp ((hg i (by omega) j (by omega)).1 hi hj),
      fun i j hi hj => (h32 i j hi hj).mp ((hg i (by omega) j (by omega)).2 hi hj)⟩
  · rintro ⟨h1, h2⟩ i _ j _
    exact ⟨fun hi hj => (h23 i j hi hj).mpr (h1 i j hi hj),
      fun hi hj => (h32 i j hi hj).mpr (h2 i j hi hj)⟩

lemma facePerim_eq_zero_iff {n : ℕ} (u : Grid n) (r c : ℕ) :
    facePerim u r c = 0 ↔ isOne u r c = false := by
  unfold facePerim isOne
  rw [perim4_eq_zero_iff]
  simp only [Bool.not_eq_false', decide_eq_true_eq]

lemma isOne_false_iff {n : ℕ} (u : Grid n) (r c : ℕ) :
    isOne u r c = false ↔
      uAt u r c = uAt u r (c + 1) ∧
      uAt u r c = uAt u (r + 1) c ∧
      uAt u r c = uAt u (r + 1) (c + 1) := by
  unfold isOne
  simp

lemma pair_decomp_h {n : ℕ} {u : Grid n} (hg : Good u) (i j : ℕ) (hi : i < n) (hj : j + 1 < n) :
    facePerim u i j + facePerim u i (j + 1) =
      4 + if uAt u i (j + 1) = uAt u (i + 1) (j + 1) then 0 else 4 := by
  have h6 := (good_iff_six u).mp hg |>.1 i j (by omega) (by omega)
  have hsym := sub_val_add_symm (uAt u i (j + 1)) (uAt u (i + 1) (j + 1))
  simp only [facePerim, perim4, Nat.add_assoc, show 1 + 1 = 2 from rfl] at *
  omega

lemma pair_decomp_v {n : ℕ} {u : Grid n} (hg : Good u) (i j : ℕ) (hi : i + 1 < n) (hj : j < n) :
    facePerim u i j + facePerim u (i + 1) j =
      4 + if uAt u (i + 1) (j + 1) = uAt u (i + 1) j then 0 else 4 := by
  have h6 := (good_iff_six u).mp hg |>.2 i j (by omega) (by omega)
  have hsym := sub_val_add_symm (uAt u (i + 1) (j + 1)) (uAt u (i + 1) j)
  simp only [facePerim, perim4, Nat.add_assoc, show 1 + 1 = 2 from rfl] at *
  omega

lemma facePerim_of_good {n : ℕ} (hn : 2 ≤ n) {u : Grid n} (hg : Good u) (i j : ℕ)
    (hi : i < n) (hj : j < n) :
    facePerim u i j = if isOne u i j then 4 else 0 := by
  have hm : facePerim u i j % 4 = 0 := perim4_mod4 _ _ _ _
  have hle : facePerim u i j ≤ 4 := by
    by_cases hj1 : j + 1 < n
    · have hp := pair_decomp_h hg i j hi hj1
      have hm2 : facePerim u i (j + 1) % 4 = 0 := perim4_mod4 _ _ _ _
      by_cases heq : uAt u i (j + 1) = uAt u (i + 1) (j + 1)
      · simp only [heq, ↓reduceIte] at hp; omega
      · simp only [heq, ↓reduceIte] at hp
        have hpos : facePerim u i (j + 1) ≠ 0 := by
          intro hz
          have := (isOne_false_iff u i (j + 1)).mp ((facePerim_eq_zero_iff u i (j + 1)).mp hz)
          exact heq this.2.1
        omega
    · have hj0 : 0 < j := by omega
      have hp := pair_decomp_h hg i (j - 1) hi (by omega)
      have hm1 : facePerim u i (j - 1) % 4 = 0 := perim4_mod4 _ _ _ _
      have hj_eq : j - 1 + 1 = j := by omega
      rw [hj_eq] at hp
      by_cases heq : uAt u i j = uAt u (i + 1) j
      · simp only [heq, ↓reduceIte] at hp; omega
      · simp only [heq, ↓reduceIte] at hp
        have hpos : facePerim u i (j - 1) ≠ 0 := by
          intro hz
          have := (isOne_false_iff u i (j - 1)).mp ((facePerim_eq_zero_iff u i (j - 1)).mp hz)
          rw [hj_eq] at this
          exact heq (this.1.symm.trans this.2.2)
        omega
  have hiff := facePerim_eq_zero_iff u i j
  cases h : isOne u i j
  · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_true] at hiff ⊢; exact hiff
  · simp only [h, Bool.true_eq_false, ↓reduceIte, iff_false] at hiff ⊢; omega

lemma no_adj_zero_h {n : ℕ} {u : Grid n} (hg : Good u) (i j : ℕ) (hi : i < n) (hj : j + 1 < n) :
    ¬ (isOne u i j = false ∧ isOne u i (j + 1) = false) := by
  rintro ⟨h1, h2⟩
  have hp := pair_decomp_h hg i j hi hj
  rw [(facePerim_eq_zero_iff _ _ _).mpr h1, (facePerim_eq_zero_iff _ _ _).mpr h2] at hp
  split_ifs at hp <;> omega

lemma no_adj_zero_v {n : ℕ} {u : Grid n} (hg : Good u) (i j : ℕ) (hi : i + 1 < n) (hj : j < n) :
    ¬ (isOne u i j = false ∧ isOne u (i + 1) j = false) := by
  rintro ⟨h1, h2⟩
  have hp := pair_decomp_v hg i j hi hj
  rw [(facePerim_eq_zero_iff _ _ _).mpr h1, (facePerim_eq_zero_iff _ _ _).mpr h2] at hp
  split_ifs at hp <;> omega

lemma shared_edge_ne_h {n : ℕ} (hn : 2 ≤ n) {u : Grid n} (hg : Good u)
    (i j : ℕ) (hi : i < n) (hj : j + 1 < n)
    (h1 : isOne u i j = true) (h2 : isOne u i (j + 1) = true) :
    uAt u i (j + 1) ≠ uAt u (i + 1) (j + 1) := by
  have hp := pair_decomp_h hg i j hi hj
  rw [facePerim_of_good hn hg i j hi (by omega), facePerim_of_good hn hg i (j + 1) hi hj, h1, h2] at hp
  intro heq
  simp [heq] at hp

lemma shared_edge_ne_v {n : ℕ} (hn : 2 ≤ n) {u : Grid n} (hg : Good u)
    (i j : ℕ) (hi : i + 1 < n) (hj : j < n)
    (h1 : isOne u i j = true) (h2 : isOne u (i + 1) j = true) :
    uAt u (i + 1) (j + 1) ≠ uAt u (i + 1) j := by
  have hp := pair_decomp_v hg i j hi hj
  rw [facePerim_of_good hn hg i j (by omega) hj, facePerim_of_good hn hg (i + 1) j hi hj, h1, h2] at hp
  intro heq
  simp [heq] at hp

/-!
## Part 2: Dihedral D4 symmetries and shift invariance
-/

def shiftConst {n : ℕ} (k : Col) (u : Grid n) : Grid n := fun r c => u r c + k

lemma uAt_shiftConst {n : ℕ} (k : Col) (u : Grid n) {r c : ℕ} (hr : r < n + 1) (hc : c < n + 1) :
    uAt (shiftConst k u) r c = uAt u r c + k := by
  simp [uAt, shiftConst, hr, hc]

lemma good_shiftConst {n : ℕ} (k : Col) {u : Grid n} (hg : Good u) : Good (shiftConst k u) := by
  rw [good_iff_six] at hg ⊢
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · have h := hg.1 i j hi hj
    rw [uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega),
      uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega),
      uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega)]
    simp only [add_sub_add_right_eq_sub]
    exact h
  · have h := hg.2 i j hi hj
    rw [uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega),
      uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega),
      uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega)]
    simp only [add_sub_add_right_eq_sub]
    exact h

lemma isOne_shiftConst {n : ℕ} (k : Col) (u : Grid n) {r c : ℕ} (hr : r < n) (hc : c < n) :
    isOne (shiftConst k u) r c = isOne u r c := by
  unfold isOne
  rw [uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega),
    uAt_shiftConst k u (by omega) (by omega), uAt_shiftConst k u (by omega) (by omega)]
  simp

def rot90 {n : ℕ} (u : Grid n) : Grid n := fun r c => u c (Fin.rev r)

lemma uAt_rot90 {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n + 1) (hc : c < n + 1) :
    uAt (rot90 u) r c = uAt u c (n - r) := by
  simp only [uAt, rot90, hr, hc, and_self, ↓reduceDIte, show n - r < n + 1 by omega]
  congr 1
  ext; simp [Fin.rev]

lemma good_rot90 {n : ℕ} {u : Grid n} (hg : Good u) : Good (rot90 u) := by
  rw [good_iff_six] at hg ⊢
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · have h := hg.2 j (n - 1 - i) (by omega) (by omega)
    rw [uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega),
      uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega),
      uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega)]
    have e1 : n - i = n - 1 - i + 1 := by omega
    have e2 : n - (i + 1) = n - 1 - i := by omega
    rw [e1, e2]; omega
  · have h := hg.1 j (n - 2 - i) (by omega) (by omega)
    rw [uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega),
      uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega),
      uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega)]
    have e1 : n - i = n - 2 - i + 2 := by omega
    have e2 : n - (i + 1) = n - 2 - i + 1 := by omega
    have e3 : n - (i + 2) = n - 2 - i := by omega
    rw [e1, e2, e3]; omega

lemma isOne_rot90 {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n) (hc : c < n) :
    isOne (rot90 u) r c = isOne u c (n - 1 - r) := by
  unfold isOne
  rw [uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega),
    uAt_rot90 u (by omega) (by omega), uAt_rot90 u (by omega) (by omega)]
  have e1 : n - r = n - 1 - r + 1 := by omega
  have e2 : n - (r + 1) = n - 1 - r := by omega
  rw [e1, e2]
  congr 1
  rw [decide_eq_decide]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2.symm, h2.symm.trans h3, h2.symm.trans h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.symm.trans h3, h1.symm, h1.symm.trans h2⟩

def flipH {n : ℕ} (u : Grid n) : Grid n := fun r c => -(u r (Fin.rev c))

lemma uAt_flipH {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n + 1) (hc : c < n + 1) :
    uAt (flipH u) r c = -(uAt u r (n - c)) := by
  simp only [uAt, flipH, hr, hc, and_self, ↓reduceDIte, show n - c < n + 1 by omega]
  congr 2
  ext; simp [Fin.rev]

lemma good_flipH {n : ℕ} {u : Grid n} (hg : Good u) : Good (flipH u) := by
  rw [good_iff_six] at hg ⊢
  have hneg : ∀ x y : Col, (-x - -y).val = (y - x).val := fun x y => by
    have : -x - -y = y - x := by abel
    rw [this]
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · have h := hg.1 i (n - 2 - j) hi (by omega)
    rw [uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega),
      uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega),
      uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega)]
    simp only [hneg]
    have e0 : n - j = n - 2 - j + 2 := by omega
    have e1 : n - (j + 1) = n - 2 - j + 1 := by omega
    have e2 : n - (j + 2) = n - 2 - j := by omega
    rw [e0, e1, e2]; omega
  · have h := hg.2 i (n - 1 - j) hi (by omega)
    rw [uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega),
      uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega),
      uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega)]
    simp only [hneg]
    have e0 : n - j = n - 1 - j + 1 := by omega
    have e1 : n - (j + 1) = n - 1 - j := by omega
    rw [e0, e1]; omega

lemma isOne_flipH {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n) (hc : c < n) :
    isOne (flipH u) r c = isOne u r (n - 1 - c) := by
  unfold isOne
  rw [uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega),
    uAt_flipH u (by omega) (by omega), uAt_flipH u (by omega) (by omega)]
  simp only [neg_inj]
  have e1 : n - c = n - 1 - c + 1 := by omega
  have e2 : n - (c + 1) = n - 1 - c := by omega
  rw [e1, e2]
  congr 1
  rw [decide_eq_decide]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h1.symm.trans h3, h1.symm.trans h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h1.symm.trans h3, h1.symm.trans h2⟩

def flipV {n : ℕ} (u : Grid n) : Grid n := fun r c => -(u (Fin.rev r) c)

lemma uAt_flipV {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n + 1) (hc : c < n + 1) :
    uAt (flipV u) r c = -(uAt u (n - r) c) := by
  simp only [uAt, flipV, hr, hc, and_self, ↓reduceDIte, show n - r < n + 1 by omega]
  congr 2
  ext; simp [Fin.rev]

lemma good_flipV {n : ℕ} {u : Grid n} (hg : Good u) : Good (flipV u) := by
  have heq : flipV u = rot90 (rot90 (flipH u)) := by
    funext r c; simp [flipV, rot90, flipH]
  rw [heq]; exact good_rot90 (good_rot90 (good_flipH hg))

lemma isOne_flipV {n : ℕ} (u : Grid n) {r c : ℕ} (hr : r < n) (hc : c < n) :
    isOne (flipV u) r c = isOne u (n - 1 - r) c := by
  have heq : flipV u = rot90 (rot90 (flipH u)) := by
    funext r c; simp [flipV, rot90, flipH]
  rw [heq, isOne_rot90 _ hr hc, isOne_rot90 _ hc (by omega), isOne_flipH _ (by omega) (by omega)]
  congr 1; omega

/-!
## Part 3: Local forbidden zero-face patterns (B), (C), (D1)-(D4)
-/

lemma no_2x2_ones {n : ℕ} (hn : 3 ≤ n) {u : Grid n} (hg : Good u)
    (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    ¬ (isOne u i j = true ∧ isOne u i (j + 1) = true ∧
       isOne u (i + 1) j = true ∧ isOne u (i + 1) (j + 1) = true) := by
  rintro ⟨h00, h01, h10, h11⟩
  have hn2 : 2 ≤ n := by omega
  have p00 : facePerim u i j = 4 := by rw [facePerim_of_good hn2 hg i j (by omega) (by omega), h00]; rfl
  have p01 : facePerim u i (j + 1) = 4 := by rw [facePerim_of_good hn2 hg i (j + 1) (by omega) hj, h01]; rfl
  have p10 : facePerim u (i + 1) j = 4 := by rw [facePerim_of_good hn2 hg (i + 1) j hi (by omega), h10]; rfl
  have p11 : facePerim u (i + 1) (j + 1) = 4 := by rw [facePerim_of_good hn2 hg (i + 1) (j + 1) hi hj, h11]; rfl
  have eN := shared_edge_ne_h hn2 hg i j (by omega) hj h00 h01
  have eS := shared_edge_ne_h hn2 hg (i + 1) j hi hj h10 h11
  have eW := shared_edge_ne_v hn2 hg i j hi (by omega) h00 h10
  have eE := shared_edge_ne_v hn2 hg i (j + 1) hi hj h01 h11
  have sN := sub_val_add_symm (uAt u i (j + 1)) (uAt u (i + 1) (j + 1))
  have sS := sub_val_add_symm (uAt u (i + 1) (j + 1)) (uAt u (i + 2) (j + 1))
  have sW := sub_val_add_symm (uAt u (i + 1) (j + 1)) (uAt u (i + 1) j)
  have sE := sub_val_add_symm (uAt u (i + 1) (j + 2)) (uAt u (i + 1) (j + 1))
  simp only [eN, eS, eW, eE, ↓reduceIte] at sN sS sW sE
  simp only [facePerim, perim4, Nat.add_assoc, show 1 + 1 = 2 from rfl] at p00 p01 p10 p11 sN sS sW sE
  have htop0 : uAt u i j = uAt u i (j + 1) := (sub_val_eq_zero_iff _ _).mp (by omega)
  have htop1 : uAt u i (j + 1) = uAt u i (j + 2) := (sub_val_eq_zero_iff _ _).mp (by omega)
  have hbot0 : uAt u (i + 2) (j + 1) = uAt u (i + 2) j := (sub_val_eq_zero_iff _ _).mp (by omega)
  have hbot1 : uAt u (i + 2) (j + 2) = uAt u (i + 2) (j + 1) := (sub_val_eq_zero_iff _ _).mp (by omega)
  by_cases hi0 : 0 < i
  · have hi_eq : i - 1 + 1 = i := by omega
    have hA : isOne u (i - 1) j = false := by
      cases h : isOne u (i - 1) j
      · rfl
      · exfalso
        have hne := shared_edge_ne_v hn2 hg (i - 1) j (by omega) (by omega) h (by rwa [hi_eq])
        rw [hi_eq] at hne
        exact hne htop0.symm
    have hB : isOne u (i - 1) (j + 1) = false := by
      cases h : isOne u (i - 1) (j + 1)
      · rfl
      · exfalso
        have hne := shared_edge_ne_v hn2 hg (i - 1) (j + 1) (by omega) hj h (by rwa [hi_eq])
        rw [hi_eq] at hne
        exact hne htop1.symm
    exact no_adj_zero_h hg (i - 1) j (by omega) hj ⟨hA, hB⟩
  · have hi2 : i + 2 < n := by omega
    have hA : isOne u (i + 2) j = false := by
      cases h : isOne u (i + 2) j
      · rfl
      · exfalso
        exact shared_edge_ne_v hn2 hg (i + 1) j hi2 (by omega) h10 h hbot0
    have hB : isOne u (i + 2) (j + 1) = false := by
      cases h : isOne u (i + 2) (j + 1)
      · rfl
      · exfalso
        exact shared_edge_ne_v hn2 hg (i + 1) (j + 1) hi2 hj h11 h hbot1
    exact no_adj_zero_h hg (i + 2) j hi2 hj ⟨hA, hB⟩

lemma no_V_zeros {n : ℕ} {u : Grid n} (hg : Good u)
    (i j : ℕ) (hi : i + 1 < n) (hj : j + 2 < n) :
    ¬ (isOne u i j = false ∧ isOne u i (j + 2) = false ∧ isOne u (i + 1) (j + 1) = false) := by
  rintro ⟨hL, hR, hB⟩
  have hL' := (isOne_false_iff u i j).mp hL
  have hR' := (isOne_false_iff u i (j + 2)).mp hR
  have hB' := (isOne_false_iff u (i + 1) (j + 1)).mp hB
  have hmid : isOne u i (j + 1) = false := by
    rw [isOne_false_iff]
    have e1 : uAt u i (j + 1) = uAt u (i + 1) (j + 1) := hL'.1.symm.trans hL'.2.2
    have e2 : uAt u (i + 1) (j + 1) = uAt u (i + 1) (j + 2) := hB'.1
    have e3 : uAt u (i + 1) (j + 2) = uAt u i (j + 2) := hR'.2.1.symm
    exact ⟨e1.trans (e2.trans e3), e1, e1.trans e2⟩
  exact no_adj_zero_h hg i j (by omega) (by omega) ⟨hL, hmid⟩

lemma perim4_all_ne {a b c d : Col} (hp : perim4 a b c d = 4)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    (a - b).val = 1 ∧ (b - c).val = 1 ∧ (c - d).val = 1 ∧ (d - a).val = 1 := by
  have p1 := sub_val_pos_of_ne h1
  have p2 := sub_val_pos_of_ne h2
  have p3 := sub_val_pos_of_ne h3
  have p4 := sub_val_pos_of_ne h4
  unfold perim4 at hp
  omega

lemma val_symm_eq_three {x y : Col} (h : (x - y).val = 1) : (y - x).val = 3 := by
  have hs := sub_val_add_symm x y
  have hne : x ≠ y := fun heq => by subst heq; simp at h
  simp only [hne, ↓reduceIte] at hs
  omega

lemma val_both_le_two {x y : Col} (hne : x ≠ y) (h1 : (x - y).val ≤ 2) (h2 : (y - x).val ≤ 2) :
    (x - y).val = 2 ∧ (y - x).val = 2 := by
  have hs := sub_val_add_symm x y
  simp only [hne, ↓reduceIte] at hs
  omega

lemma perim4_edge3_left {a b c d : Col} (hp : perim4 a b c d = 4) (h3 : (d - a).val = 3) :
    (b ≠ c → a = b ∧ c = d) ∧ (c ≠ d → a = b ∧ b = c) ∧ ¬ (a ≠ b ∧ c ≠ d) := by
  unfold perim4 at hp
  refine ⟨fun hbc => ?_, fun hcd => ?_, ?_⟩
  · have := sub_val_pos_of_ne hbc
    exact ⟨(sub_val_eq_zero_iff a b).mp (by omega), (sub_val_eq_zero_iff c d).mp (by omega)⟩
  · have := sub_val_pos_of_ne hcd
    exact ⟨(sub_val_eq_zero_iff a b).mp (by omega), (sub_val_eq_zero_iff b c).mp (by omega)⟩
  · rintro ⟨hab, hcd⟩
    have := sub_val_pos_of_ne hab; have := sub_val_pos_of_ne hcd; omega

lemma perim4_edge3_top {a b c d : Col} (hp : perim4 a b c d = 4) (h3 : (a - b).val = 3) :
    (c ≠ d → b = c ∧ d = a) ∧ (d ≠ a → b = c ∧ c = d) ∧ ¬ (b ≠ c ∧ d ≠ a) := by
  unfold perim4 at hp
  refine ⟨fun hcd => ?_, fun hda => ?_, ?_⟩
  · have := sub_val_pos_of_ne hcd
    exact ⟨(sub_val_eq_zero_iff b c).mp (by omega), (sub_val_eq_zero_iff d a).mp (by omega)⟩
  · have := sub_val_pos_of_ne hda
    exact ⟨(sub_val_eq_zero_iff b c).mp (by omega), (sub_val_eq_zero_iff c d).mp (by omega)⟩
  · rintro ⟨hbc, hda⟩
    have := sub_val_pos_of_ne hbc; have := sub_val_pos_of_ne hda; omega

lemma perim4_edge3_right {a b c d : Col} (hp : perim4 a b c d = 4) (h3 : (b - c).val = 3) :
    (d ≠ a → c = d ∧ a = b) ∧ (a ≠ b → c = d ∧ d = a) ∧ ¬ (c ≠ d ∧ a ≠ b) := by
  unfold perim4 at hp
  refine ⟨fun hda => ?_, fun hab => ?_, ?_⟩
  · have := sub_val_pos_of_ne hda
    exact ⟨(sub_val_eq_zero_iff c d).mp (by omega), (sub_val_eq_zero_iff a b).mp (by omega)⟩
  · have := sub_val_pos_of_ne hab
    exact ⟨(sub_val_eq_zero_iff c d).mp (by omega), (sub_val_eq_zero_iff d a).mp (by omega)⟩
  · rintro ⟨hcd, hab⟩
    have := sub_val_pos_of_ne hcd; have := sub_val_pos_of_ne hab; omega

lemma perim4_edge3_bot {a b c d : Col} (hp : perim4 a b c d = 4) (h3 : (c - d).val = 3) :
    (a ≠ b → d = a ∧ b = c) ∧ (b ≠ c → d = a ∧ a = b) ∧ ¬ (d ≠ a ∧ b ≠ c) := by
  unfold perim4 at hp
  refine ⟨fun hab => ?_, fun hbc => ?_, ?_⟩
  · have := sub_val_pos_of_ne hab
    exact ⟨(sub_val_eq_zero_iff d a).mp (by omega), (sub_val_eq_zero_iff b c).mp (by omega)⟩
  · have := sub_val_pos_of_ne hbc
    exact ⟨(sub_val_eq_zero_iff d a).mp (by omega), (sub_val_eq_zero_iff a b).mp (by omega)⟩
  · rintro ⟨hda, hbc⟩
    have := sub_val_pos_of_ne hda; have := sub_val_pos_of_ne hbc; omega

lemma perim4_tri_bot {a b c : Col} (hp : perim4 a b c c = 4) (h1 : a ≠ b) (_h2 : b ≠ c) (h3 : c ≠ a) :
    (b - c).val ≤ 2 := by
  unfold perim4 at hp
  have := sub_val_pos_of_ne h1
  have := sub_val_pos_of_ne h3
  have hz : (c - c).val = 0 := by simp
  omega

lemma perim4_tri_right {a b d : Col} (hp : perim4 a b b d = 4) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : d ≠ a) :
    (b - a).val = 3 ∨ (d - b).val = 3 := by
  unfold perim4 at hp
  have p1 := sub_val_pos_of_ne h1
  have p2 := sub_val_pos_of_ne h2
  have p3 := sub_val_pos_of_ne h3
  have hz : (b - b).val = 0 := by simp
  by_cases h : (a - b).val = 1
  · exact Or.inl (val_symm_eq_three h)
  · exact Or.inr (val_symm_eq_three (by omega))

lemma perim4_two_ne_top {a b c d : Col} (hp : perim4 a b c d = 4) (hR : b ≠ c) (hL : d ≠ a) :
    (a - b).val ≤ 2 := by
  unfold perim4 at hp
  have := sub_val_pos_of_ne hR; have := sub_val_pos_of_ne hL; omega

lemma perim4_two_ne_bot {a b c d : Col} (hp : perim4 a b c d = 4) (hR : b ≠ c) (hL : d ≠ a) :
    (c - d).val ≤ 2 := by
  unfold perim4 at hp
  have := sub_val_pos_of_ne hR; have := sub_val_pos_of_ne hL; omega

/-- D1: `0 1 0 1 / 1 1 1 1 / 0 1 0 1` cannot appear. -/
lemma no_D1 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 2 < n) (hc : c + 3 < n) :
    ¬ (isOne u r c = false ∧ isOne u r (c + 1) = true ∧
       isOne u r (c + 2) = false ∧ isOne u r (c + 3) = true ∧
       isOne u (r + 1) c = true ∧ isOne u (r + 1) (c + 1) = true ∧
       isOne u (r + 1) (c + 2) = true ∧ isOne u (r + 1) (c + 3) = true ∧
       isOne u (r + 2) c = false ∧ isOne u (r + 2) (c + 1) = true ∧
       isOne u (r + 2) (c + 2) = false ∧ isOne u (r + 2) (c + 3) = true) := by
  rintro ⟨_, h01, h02, h03, h10, h11, h12, h13, _, h21, h22, h23⟩
  have hn2 : 2 ≤ n := by omega
  have p11 : facePerim u (r + 1) (c + 1) = 4 := by
    rw [facePerim_of_good hn2 hg (r + 1) (c + 1) (by omega) (by omega), h11]; rfl
  have eT := shared_edge_ne_v hn2 hg r (c + 1) (by omega) (by omega) h01 h11
  have eB := shared_edge_ne_v hn2 hg (r + 1) (c + 1) hr (by omega) h11 h21
  have eL := shared_edge_ne_h hn2 hg (r + 1) c (by omega) (by omega) h10 h11
  have eR := shared_edge_ne_h hn2 hg (r + 1) (c + 1) (by omega) (by omega) h11 h12
  have h11_all := perim4_all_ne p11 eT.symm eR eB eL.symm
  have h3 : (uAt u (r + 2) (c + 2) - uAt u (r + 1) (c + 2)).val = 3 :=
    val_symm_eq_three h11_all.2.1
  rw [isOne_false_iff] at h02 h22
  have htop_eq : uAt u (r + 1) (c + 2) = uAt u (r + 1) (c + 3) := h02.2.1.symm.trans h02.2.2
  have hbot_eq : uAt u (r + 2) (c + 2) = uAt u (r + 2) (c + 3) := h22.1
  rw [htop_eq, hbot_eq] at h3
  have p13 : facePerim u (r + 1) (c + 3) = 4 := by
    rw [facePerim_of_good hn2 hg (r + 1) (c + 3) (by omega) hc, h13]; rfl
  have e13T := shared_edge_ne_v hn2 hg r (c + 3) (by omega) hc h03 h13
  have e13B := shared_edge_ne_v hn2 hg (r + 1) (c + 3) hr hc h13 h23
  exact (perim4_edge3_left p13 h3).2.2 ⟨e13T.symm, e13B⟩

/-- D2: `1 1 1 1 / 0 1 0 1 / 1 1 1 1` cannot appear. -/
lemma no_D2 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 2 < n) (hc : c + 3 < n) :
    ¬ (isOne u r c = true ∧ isOne u r (c + 1) = true ∧
       isOne u r (c + 2) = true ∧ isOne u r (c + 3) = true ∧
       isOne u (r + 1) c = false ∧ isOne u (r + 1) (c + 1) = true ∧
       isOne u (r + 1) (c + 2) = false ∧ isOne u (r + 1) (c + 3) = true ∧
       isOne u (r + 2) c = true ∧ isOne u (r + 2) (c + 1) = true ∧
       isOne u (r + 2) (c + 2) = true ∧ isOne u (r + 2) (c + 3) = true) := by
  rintro ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23⟩
  have hn2 : 2 ≤ n := by omega
  set A := uAt u (r + 1) (c + 1)
  set B := uAt u (r + 1) (c + 2)
  rw [isOne_false_iff] at h10 h12
  have hA2 : uAt u (r + 2) (c + 1) = A := h10.2.2.symm.trans h10.1
  have hB1 : uAt u (r + 1) (c + 3) = B := h12.1.symm
  have hB2 : uAt u (r + 2) (c + 2) = B := h12.2.1.symm
  have hB3 : uAt u (r + 2) (c + 3) = B := h12.2.2.symm
  have p01 : facePerim u r (c + 1) = 4 := by rw [facePerim_of_good hn2 hg r (c + 1) (by omega) (by omega), h01]; rfl
  have p21 : facePerim u (r + 2) (c + 1) = 4 := by rw [facePerim_of_good hn2 hg (r + 2) (c + 1) hr (by omega), h21]; rfl
  have hBA_ne : B ≠ A := shared_edge_ne_v hn2 hg r (c + 1) (by omega) (by omega) h01 h11
  have h01L := shared_edge_ne_h hn2 hg r c (by omega) (by omega) h00 h01
  have h01R := shared_edge_ne_h hn2 hg r (c + 1) (by omega) (by omega) h01 h02
  have h21L := shared_edge_ne_h hn2 hg (r + 2) c hr (by omega) h20 h21
  have h21R := shared_edge_ne_h hn2 hg (r + 2) (c + 1) hr (by omega) h21 h22
  have hBA_le : (B - A).val ≤ 2 := perim4_two_ne_bot p01 h01R h01L.symm
  have hAB_le : (A - B).val ≤ 2 := by
    have := perim4_two_ne_top p21 h21R h21L.symm
    rwa [hA2, hB2] at this
  have h2eq := val_both_le_two hBA_ne.symm hAB_le hBA_le
  set y := uAt u r (c + 2)
  have hyB1 : (y - B).val = 1 := by
    have p1 := sub_val_pos_of_ne h01R
    have p2 := sub_val_pos_of_ne h01L.symm
    simp only [facePerim, perim4, Nat.add_assoc, show 1 + 1 = 2 from rfl] at p01 p1 p2
    dsimp only [A, B, y] at h2eq p1 p2 ⊢
    omega
  have hBy3 : (B - y).val = 3 := val_symm_eq_three hyB1
  have p02 : facePerim u r (c + 2) = 4 := by rw [facePerim_of_good hn2 hg r (c + 2) (by omega) (by omega), h02]; rfl
  have h02R := shared_edge_ne_h hn2 hg r (c + 2) (by omega) hc h02 h03
  have e_03 : y = uAt u r (c + 3) := (perim4_edge3_left p02 hBy3).1 h02R |>.1
  have p03 : facePerim u r (c + 3) = 4 := by rw [facePerim_of_good hn2 hg r (c + 3) (by omega) hc, h03]; rfl
  have h03B := shared_edge_ne_v hn2 hg r (c + 3) (by omega) hc h03 h13
  have h03_left : (uAt u (r + 1) (c + 3) - uAt u r (c + 3)).val = 3 := by rw [hB1, ← e_03]; exact hBy3
  have e_14 : uAt u (r + 1) (c + 4) = y := by
    have h := (perim4_edge3_left p03 h03_left).2.1 h03B
    exact h.2.symm.trans (h.1.symm.trans e_03.symm)
  have p13 : facePerim u (r + 1) (c + 3) = 4 := by rw [facePerim_of_good hn2 hg (r + 1) (c + 3) (by omega) hc, h13]; rfl
  have h13B := shared_edge_ne_v hn2 hg (r + 1) (c + 3) hr hc h13 h23
  have h13_top : (uAt u (r + 1) (c + 3) - uAt u (r + 1) (c + 4)).val = 3 := by rw [hB1, e_14]; exact hBy3
  have e_24 : uAt u (r + 2) (c + 4) = y := by
    have h := (perim4_edge3_top p13 h13_top).1 h13B
    exact h.1.symm.trans e_14
  have p23 : facePerim u (r + 2) (c + 3) = 4 := by rw [facePerim_of_good hn2 hg (r + 2) (c + 3) hr hc, h23]; rfl
  have h23L := shared_edge_ne_h hn2 hg (r + 2) (c + 2) hr hc h22 h23
  have h23_top : (uAt u (r + 2) (c + 3) - uAt u (r + 2) (c + 4)).val = 3 := by rw [hB3, e_24]; exact hBy3
  have e_33 : uAt u (r + 3) (c + 3) = y := by
    have h := (perim4_edge3_top p23 h23_top).2.1 h23L.symm
    exact h.2.symm.trans (h.1.symm.trans e_24)
  have p22 : facePerim u (r + 2) (c + 2) = 4 := by rw [facePerim_of_good hn2 hg (r + 2) (c + 2) hr (by omega), h22]; rfl
  have h22_right : (uAt u (r + 2) (c + 3) - uAt u (r + 3) (c + 3)).val = 3 := by rw [hB3, e_33]; exact hBy3
  have e_32 : uAt u (r + 3) (c + 2) = y := by
    have h := (perim4_edge3_right p22 h22_right).1 h21R.symm
    exact h.1.symm.trans e_33
  dsimp only [facePerim, perim4] at p21
  rw [hA2, hB2, e_32] at p21
  omega

/-- D3: `0 1 1 1 / 1 1 0 1 / 0 1 1 1` cannot appear. -/
lemma no_D3_case {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 2 < n) (hc : c + 3 < n)
    (h00 : isOne u r c = false) (h01 : isOne u r (c + 1) = true)
    (h02 : isOne u r (c + 2) = true) (h03 : isOne u r (c + 3) = true)
    (h10 : isOne u (r + 1) c = true) (h11 : isOne u (r + 1) (c + 1) = true)
    (h12 : isOne u (r + 1) (c + 2) = false) (h13 : isOne u (r + 1) (c + 3) = true)
    (h20 : isOne u (r + 2) c = false) (h21 : isOne u (r + 2) (c + 1) = true)
    (h22 : isOne u (r + 2) (c + 2) = true) (h23 : isOne u (r + 2) (c + 3) = true)
    (hBA3 : (uAt u (r + 1) (c + 2) - uAt u (r + 1) (c + 1)).val = 3) : False := by
  have hn2 : 2 ≤ n := by omega
  set A := uAt u (r + 1) (c + 1)
  set B := uAt u (r + 1) (c + 2)
  set D := uAt u (r + 2) (c + 1)
  rw [isOne_false_iff] at h00 h12 h20
  have hA0 : uAt u r (c + 1) = A := h00.1.symm.trans h00.2.2
  have hB1 : uAt u (r + 1) (c + 3) = B := h12.1.symm
  have hB2 : uAt u (r + 2) (c + 2) = B := h12.2.1.symm
  have hB3 : uAt u (r + 2) (c + 3) = B := h12.2.2.symm
  have hD3 : uAt u (r + 3) (c + 1) = D := h20.2.2.symm.trans h20.1
  have p01 : facePerim u r (c + 1) = 4 := by rw [facePerim_of_good hn2 hg r (c + 1) (by omega) (by omega), h01]; rfl
  have h01R := shared_edge_ne_h hn2 hg r (c + 1) (by omega) (by omega) h01 h02
  have e_02 : uAt u r (c + 2) = A := by
    have h := (perim4_edge3_bot p01 hBA3).2.1 h01R
    exact h.2.symm.trans hA0
  have p02 : facePerim u r (c + 2) = 4 := by rw [facePerim_of_good hn2 hg r (c + 2) (by omega) (by omega), h02]; rfl
  have h02R := shared_edge_ne_h hn2 hg r (c + 2) (by omega) hc h02 h03
  have h02_left : (uAt u (r + 1) (c + 2) - uAt u r (c + 2)).val = 3 := by rw [e_02]; exact hBA3
  have e_03 : uAt u r (c + 3) = A := by
    have h := (perim4_edge3_left p02 h02_left).1 h02R
    exact h.1.symm.trans e_02
  have p03 : facePerim u r (c + 3) = 4 := by rw [facePerim_of_good hn2 hg r (c + 3) (by omega) hc, h03]; rfl
  have h03B := shared_edge_ne_v hn2 hg r (c + 3) (by omega) hc h03 h13
  have h03_left : (uAt u (r + 1) (c + 3) - uAt u r (c + 3)).val = 3 := by rw [hB1, e_03]; exact hBA3
  have e_14 : uAt u (r + 1) (c + 4) = A := by
    have h := (perim4_edge3_left p03 h03_left).2.1 h03B
    exact h.2.symm.trans (h.1.symm.trans e_03)
  have p13 : facePerim u (r + 1) (c + 3) = 4 := by rw [facePerim_of_good hn2 hg (r + 1) (c + 3) (by omega) hc, h13]; rfl
  have h13B := shared_edge_ne_v hn2 hg (r + 1) (c + 3) hr hc h13 h23
  have h13_top : (uAt u (r + 1) (c + 3) - uAt u (r + 1) (c + 4)).val = 3 := by rw [hB1, e_14]; exact hBA3
  have e_24 : uAt u (r + 2) (c + 4) = A := by
    have h := (perim4_edge3_top p13 h13_top).1 h13B
    exact h.1.symm.trans e_14
  have p23 : facePerim u (r + 2) (c + 3) = 4 := by rw [facePerim_of_good hn2 hg (r + 2) (c + 3) hr hc, h23]; rfl
  have h23L := shared_edge_ne_h hn2 hg (r + 2) (c + 2) hr hc h22 h23
  have h23_top : (uAt u (r + 2) (c + 3) - uAt u (r + 2) (c + 4)).val = 3 := by rw [hB3, e_24]; exact hBA3
  have e_33 : uAt u (r + 3) (c + 3) = A := by
    have h := (perim4_edge3_top p23 h23_top).2.1 h23L.symm
    exact h.2.symm.trans (h.1.symm.trans e_24)
  have p22 : facePerim u (r + 2) (c + 2) = 4 := by rw [facePerim_of_good hn2 hg (r + 2) (c + 2) hr (by omega), h22]; rfl
  have h22L := shared_edge_ne_h hn2 hg (r + 2) (c + 1) hr (by omega) h21 h22
  have h22_right : (uAt u (r + 2) (c + 3) - uAt u (r + 3) (c + 3)).val = 3 := by rw [hB3, e_33]; exact hBA3
  have e_32 : uAt u (r + 3) (c + 2) = A := by
    have h := (perim4_edge3_right p22 h22_right).1 h22L.symm
    exact h.1.symm.trans e_33
  have p21 : facePerim u (r + 2) (c + 1) = 4 := by rw [facePerim_of_good hn2 hg (r + 2) (c + 1) hr (by omega), h21]; rfl
  have hDB_ne : B ≠ D := by
    have h := shared_edge_ne_v hn2 hg (r + 1) (c + 1) hr (by omega) h11 h21
    rwa [hB2] at h
  have hAD_ne : A ≠ D := shared_edge_ne_h hn2 hg (r + 1) c (by omega) (by omega) h10 h11
  have p1 := sub_val_pos_of_ne hDB_ne.symm
  have p2 := sub_val_pos_of_ne hAD_ne
  simp only [facePerim, perim4, Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at p21
  rw [hB2, e_32, hD3] at p21
  dsimp only [A, B, D] at p1 p2 p21 hBA3
  omega

lemma no_D3 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 2 < n) (hc : c + 3 < n) :
    ¬ (isOne u r c = false ∧ isOne u r (c + 1) = true ∧
       isOne u r (c + 2) = true ∧ isOne u r (c + 3) = true ∧
       isOne u (r + 1) c = true ∧ isOne u (r + 1) (c + 1) = true ∧
       isOne u (r + 1) (c + 2) = false ∧ isOne u (r + 1) (c + 3) = true ∧
       isOne u (r + 2) c = false ∧ isOne u (r + 2) (c + 1) = true ∧
       isOne u (r + 2) (c + 2) = true ∧ isOne u (r + 2) (c + 3) = true) := by
  rintro ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23⟩
  have hn2 : 2 ≤ n := by omega
  have p11 : facePerim u (r + 1) (c + 1) = 4 := by rw [facePerim_of_good hn2 hg (r + 1) (c + 1) (by omega) (by omega), h11]; rfl
  have h12' := (isOne_false_iff u (r + 1) (c + 2)).mp h12
  have hB2 : uAt u (r + 2) (c + 2) = uAt u (r + 1) (c + 2) := h12'.2.1.symm
  dsimp only [facePerim] at p11
  rw [hB2] at p11
  have eT := shared_edge_ne_v hn2 hg r (c + 1) (by omega) (by omega) h01 h11
  have eB := shared_edge_ne_v hn2 hg (r + 1) (c + 1) hr (by omega) h11 h21
  rw [hB2] at eB
  have eL := shared_edge_ne_h hn2 hg (r + 1) c (by omega) (by omega) h10 h11
  rcases perim4_tri_right p11 eT.symm eB eL.symm with h3 | h3
  · exact no_D3_case hn hg r c hr hc h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h3
  · let r' := n - 3 - r
    have hr' : r' + 2 < n := by omega
    have hv := good_flipV hg
    have hflip : ∀ (k d : ℕ), k ≤ 2 → d ≤ 3 →
        isOne (flipV u) (r' + k) (c + d) = isOne u (r + (2 - k)) (c + d) := by
      intro k d hk hd
      rw [isOne_flipV u (by omega) (by omega)]
      congr 1; omega
    have h3' : (uAt (flipV u) (r' + 1) (c + 2) - uAt (flipV u) (r' + 1) (c + 1)).val = 3 := by
      rw [uAt_flipV u (by omega) (by omega), uAt_flipV u (by omega) (by omega)]
      have er : n - (r' + 1) = r + 2 := by omega
      rw [er]
      have : -(uAt u (r + 2) (c + 2)) - -(uAt u (r + 2) (c + 1)) =
          uAt u (r + 2) (c + 1) - uAt u (r + 1) (c + 2) := by
        rw [hB2]; abel
      rw [this]; exact h3
    exact no_D3_case hn hv r' c hr' hc
      (by have := hflip 0 0 (by omega) (by omega); simpa using this.trans h20)
      (by have := hflip 0 1 (by omega) (by omega); simpa using this.trans h21)
      (by have := hflip 0 2 (by omega) (by omega); simpa using this.trans h22)
      (by have := hflip 0 3 (by omega) (by omega); simpa using this.trans h23)
      (by have := hflip 1 0 (by omega) (by omega); simpa using this.trans h10)
      (by have := hflip 1 1 (by omega) (by omega); simpa using this.trans h11)
      (by have := hflip 1 2 (by omega) (by omega); simpa using this.trans h12)
      (by have := hflip 1 3 (by omega) (by omega); simpa using this.trans h13)
      (by have := hflip 2 0 (by omega) (by omega); simpa using this.trans h00)
      (by have := hflip 2 1 (by omega) (by omega); simpa using this.trans h01)
      (by have := hflip 2 2 (by omega) (by omega); simpa using this.trans h02)
      (by have := hflip 2 3 (by omega) (by omega); simpa using this.trans h03) h3'

/-- D4: `0 1 0 1 / 1 1 1 1 / 1 0 1 0 / 0 1 1 1` cannot appear. -/
lemma no_D4 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 3 < n) (hc : c + 3 < n) :
    ¬ (isOne u r c = false ∧ isOne u r (c + 1) = true ∧ isOne u r (c + 2) = false ∧
       isOne u (r + 1) c = true ∧ isOne u (r + 1) (c + 1) = true ∧
       isOne u (r + 1) (c + 2) = true ∧ isOne u (r + 1) (c + 3) = true ∧
       isOne u (r + 2) (c + 1) = false ∧ isOne u (r + 2) (c + 2) = true ∧
       isOne u (r + 2) (c + 3) = false ∧
       isOne u (r + 3) (c + 1) = true ∧ isOne u (r + 3) (c + 2) = true ∧
       isOne u (r + 3) (c + 3) = true) := by
  rintro ⟨_, h01, h02, h10, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  have hn2 : 2 ≤ n := by omega
  set A := uAt u (r + 1) (c + 1)
  set B := uAt u (r + 1) (c + 2)
  set C := uAt u (r + 2) (c + 2)
  set D := uAt u (r + 2) (c + 3)
  rw [isOne_false_iff] at h02 h21 h23
  have hB3 : uAt u (r + 1) (c + 3) = B := h02.2.2.symm.trans h02.2.1
  have hC1 : uAt u (r + 2) (c + 1) = C := h21.1
  have hC3 : uAt u (r + 3) (c + 2) = C := h21.2.2.symm.trans h21.1
  have hD3 : uAt u (r + 3) (c + 3) = D := h23.2.1.symm
  have p11 : facePerim u (r + 1) (c + 1) = 4 := by rw [facePerim_of_good hn2 hg (r + 1) (c + 1) (by omega) (by omega), h11]; rfl
  have p12 : facePerim u (r + 1) (c + 2) = 4 := by rw [facePerim_of_good hn2 hg (r + 1) (c + 2) (by omega) (by omega), h12]; rfl
  have p32 : facePerim u (r + 3) (c + 2) = 4 := by rw [facePerim_of_good hn2 hg (r + 3) (c + 2) hr (by omega), h32]; rfl
  have eAB := shared_edge_ne_v hn2 hg r (c + 1) (by omega) (by omega) h01 h11
  have eBC := shared_edge_ne_h hn2 hg (r + 1) (c + 1) (by omega) (by omega) h11 h12
  have eCA := shared_edge_ne_h hn2 hg (r + 1) c (by omega) (by omega) h10 h11
  rw [hC1] at eCA
  have eBD := shared_edge_ne_h hn2 hg (r + 1) (c + 2) (by omega) hc h12 h13
  rw [hB3] at eBD
  have eDC := shared_edge_ne_v hn2 hg (r + 1) (c + 2) (by omega) (by omega) h12 h22
  simp only [facePerim, Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at p11 p12 p32 eAB eBC eCA eBD eDC
  rw [hC1] at p11
  rw [hB3] at p12
  have hBC_le : (B - C).val ≤ 2 := perim4_tri_bot p11 eAB.symm eBC eCA.symm
  have hCB_le : (C - B).val ≤ 2 := by
    have p1 := sub_val_pos_of_ne eBD
    have p2 := sub_val_pos_of_ne eDC
    unfold perim4 at p12
    have hz : (B - B).val = 0 := by simp
    dsimp only [B, C, D] at p1 p2 p12 hz ⊢
    omega
  have h2eq := val_both_le_two eBC hBC_le hCB_le
  have hDC1 : (D - C).val = 1 := by
    have p1 := sub_val_pos_of_ne eBD
    have p2 := sub_val_pos_of_ne eDC
    unfold perim4 at p12
    have hz : (B - B).val = 0 := by simp
    dsimp only [B, C, D] at p1 p2 p12 hz h2eq ⊢
    omega
  have hCD3 : (C - D).val = 3 := val_symm_eq_three hDC1
  have e32L := shared_edge_ne_h hn2 hg (r + 3) (c + 1) hr (by omega) h31 h32
  have e32R := shared_edge_ne_h hn2 hg (r + 3) (c + 2) hr hc h32 h33
  simp only [Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at e32L e32R
  rw [hC3] at e32L
  rw [hD3] at e32R
  rw [hC3, hD3] at p32
  exact (perim4_edge3_top p32 hCD3).2.2 ⟨e32R, e32L.symm⟩



lemma rot90_iter4 {n : ℕ} (u : Grid n) : rot90 (rot90 (rot90 (rot90 u))) = u := by
  funext r c; simp [rot90, Fin.rev_rev]

lemma flipH_invol {n : ℕ} (u : Grid n) : flipH (flipH u) = u := by
  funext r c; simp [flipH, Fin.rev_rev]

def restrictGrid {m n : ℕ} (u : Grid m) (r0 c0 : ℕ) (hr : r0 + n ≤ m) (hc : c0 + n ≤ m) : Grid n :=
  fun r c => u ⟨r0 + r.val, by omega⟩ ⟨c0 + c.val, by omega⟩

lemma uAt_restrictGrid {m n : ℕ} (u : Grid m) (r0 c0 : ℕ) (hr : r0 + n ≤ m) (hc : c0 + n ≤ m)
    {r c : ℕ} (hr' : r < n + 1) (hc' : c < n + 1) :
    uAt (restrictGrid u r0 c0 hr hc) r c = uAt u (r0 + r) (c0 + c) := by
  simp [uAt, restrictGrid, hr', hc', show r0 + r < m + 1 by omega, show c0 + c < m + 1 by omega]

lemma good_restrictGrid {m n : ℕ} {u : Grid m} (hg : Good u) (r0 c0 : ℕ)
    (hr : r0 + n ≤ m) (hc : c0 + n ≤ m) : Good (restrictGrid u r0 c0 hr hc) := by
  rw [good_iff_six] at hg ⊢
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · have h := hg.1 (r0 + i) (c0 + j) (by omega) (by omega)
    rw [uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega)]
    simpa only [add_assoc] using h
  · have h := hg.2 (r0 + i) (c0 + j) (by omega) (by omega)
    rw [uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
      uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega)]
    simpa only [add_assoc] using h

lemma isOne_restrictGrid {m n : ℕ} (u : Grid m) (r0 c0 : ℕ) (hr : r0 + n ≤ m) (hc : c0 + n ≤ m)
    {r c : ℕ} (hr' : r < n) (hc' : c < n) :
    isOne (restrictGrid u r0 c0 hr hc) r c = isOne u (r0 + r) (c0 + c) := by
  unfold isOne
  rw [uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
    uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
    uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega),
    uAt_restrictGrid u r0 c0 hr hc (by omega) (by omega)]
  simp only [add_assoc]

/-!
## Part 4: Bitmask subgrids and F4..F88 closure
-/

def bitAt (x c : ℕ) : Bool := Nat.beq ((x / (2 ^ c)) % 2) 1

def getN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getN xs k

def getN2 (m : List (List ℕ)) (r c : ℕ) : ℕ := getN (m.getD r []) c

def cellAt (g : List ℕ) (r c : ℕ) : Bool := bitAt (getN g r) c

lemma getN_eq_getD : ∀ (l : List ℕ) (k : ℕ), getN l k = l.getD k 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => by simpa [getN] using getN_eq_getD xs k

lemma nat_beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
lemma nat_ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
lemma nat_blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp only [Nat.blt, Nat.ble_eq]; omega

lemma nat_blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · symm; rw [decide_eq_false_iff_not]; intro hlt; rw [(nat_blt_iff a b).mpr hlt] at h; cases h
  · symm; rw [decide_eq_true_eq]; exact (nat_blt_iff a b).mp h

def diagBit (sgn : Bool) (c0 r c : ℕ) : Bool :=
  ((if sgn then r + c else r + 2 * c) % 3) != (c0 % 3)

lemma bne_eq_bne_iff {a b c d : ℕ} : (a != b) = (c != d) ↔ (a = b ↔ c = d) := by
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [bne, h1, h2]

def compatH (C : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x / 2 == y % (2 ^ (C - 1))) && compatH C xs ys
  | _, _ => false

def mergeH (C : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + ((y / (2 ^ (C - 1))) * (2 ^ C))) :: mergeH C xs ys

def compatV : List ℕ → List ℕ → Bool
  | _ :: xs, ys => xs == ys.take xs.length
  | [], _ => true

def mergeV (a b : List ℕ) : List ℕ := a ++ [b.getLastD 0]

def checkJoinH (C : ℕ) (src dst : List (List ℕ)) : Bool :=
  src.all fun a => src.all fun b => !(compatH C a b) || dst.contains (mergeH C a b)

def checkJoinV (src dst : List (List ℕ)) : Bool :=
  src.all fun a => src.all fun b => !(compatV a b) || dst.contains (mergeV a b)

def validRow4 : List ℕ := [5, 6, 7, 10, 11, 13, 14, 15]
def bad34List : List (List ℕ) :=
  [[5, 15, 5], [7, 13, 7], [10, 15, 10], [14, 11, 14], [15, 5, 15], [15, 10, 15]]
def bad43List : List (List ℕ) :=
  [[2, 7, 2, 7], [2, 7, 5, 7], [5, 7, 5, 7], [7, 2, 7, 2], [7, 5, 7, 2], [7, 5, 7, 5]]
def bad44List : List (List ℕ) :=
  [[5, 15, 10, 7], [6, 11, 14, 11], [6, 13, 7, 13], [7, 10, 15, 5],
   [10, 15, 5, 14], [11, 14, 11, 6], [13, 7, 13, 6], [14, 5, 15, 10]]

def okBasic4 (r0 r1 r2 r3 : ℕ) : Bool :=
  let g := [r0, r1, r2, r3]
  ((r0 ||| r1) == 15) && ((r1 ||| r2) == 15) && ((r2 ||| r3) == 15) &&
  let m01 := r0 &&& r1; let m12 := r1 &&& r2; let m23 := r2 &&& r3
  ((m01 &&& (m01 / 2)) == 0) && ((m12 &&& (m12 / 2)) == 0) && ((m23 &&& (m23 / 2)) == 0) &&
  ([0, 1, 2, 3].all fun r => [0, 1, 2, 3].all fun c =>
    if cellAt g r c then
      let okH := if c == 1 || c == 2 then
        if !cellAt g r (c - 1) && !cellAt g r (c + 1) then
          (r == 0 || cellAt g (r - 1) c) && (r == 3 || cellAt g (r + 1) c)
        else true
      else true
      let okV := if r == 1 || r == 2 then
        if !cellAt g (r - 1) c && !cellAt g (r + 1) c then
          (c == 0 || cellAt g r (c - 1)) && (c == 3 || cellAt g r (c + 1))
        else true
      else true
      okH && okV
    else true) &&
  !(bad34List.contains [r0, r1, r2]) &&
  !(bad34List.contains [r1, r2, r3]) &&
  !(bad43List.contains [r0 % 8, r1 % 8, r2 % 8, r3 % 8]) &&
  !(bad43List.contains [r0 / 2, r1 / 2, r2 / 2, r3 / 2]) &&
  !(bad44List.contains g)

def F4 : List (List ℕ) := [[10,7,13,6], [10,7,13,11], [6,13,11,6], [6,13,11,14], [6,13,7,10], [6,11,14,5], [6,11,13,6], [6,11,13,7], [14,11,6,13], [14,11,13,6], [14,11,13,7], [5,14,11,6], [5,14,11,13], [13,6,11,14], [13,6,11,13], [13,11,6,13], [13,11,14,5], [13,11,14,11], [13,7,10,15], [13,7,13,11], [11,6,13,11], [11,6,13,7], [11,14,5,15], [11,14,11,13], [11,13,6,11], [11,13,7,10], [11,13,7,13], [7,13,6,11], [7,13,11,6], [7,13,11,14], [15,10,7,13], [15,5,14,11]]
def F45 : List (List ℕ) := [[26,23,13,27], [26,23,29,22], [26,23,29,11], [22,13,27,22], [22,13,27,14], [22,29,11,30], [22,29,23,26], [22,27,14,21], [22,27,13,22], [22,27,13,23], [14,27,22,13], [14,27,22,29], [14,27,13,22], [14,27,13,23], [30,11,29,22], [30,11,29,23], [21,14,27,22], [21,14,27,13], [13,22,27,14], [13,22,27,13], [13,27,22,13], [13,27,22,29], [13,27,14,21], [13,23,26,15], [13,23,29,11], [29,22,27,14], [29,22,27,13], [29,23,26,15], [29,23,13,27], [11,29,22,27], [11,29,23,26], [11,29,23,13], [27,22,13,27], [27,22,29,11], [27,22,29,23], [27,14,21,31], [27,13,22,27], [27,13,23,26], [27,13,23,29], [23,13,27,22], [23,13,27,14], [23,29,22,27], [23,29,11,30], [15,26,23,13], [15,26,23,29], [31,21,14,27]]
def F55 : List (List ℕ) := [[26,23,13,27,22], [26,23,13,27,14], [26,23,29,22,27], [26,23,29,11,30], [22,13,27,22,13], [22,13,27,22,29], [22,13,27,14,21], [22,29,23,26,15], [22,27,14,21,31], [22,27,13,22,27], [22,27,13,23,26], [22,27,13,23,29], [14,27,22,13,27], [14,27,22,29,11], [14,27,22,29,23], [14,27,13,22,27], [14,27,13,23,26], [14,27,13,23,29], [30,11,29,22,27], [30,11,29,23,26], [30,11,29,23,13], [21,14,27,22,13], [21,14,27,22,29], [21,14,27,13,22], [21,14,27,13,23], [13,22,27,14,21], [13,22,27,13,22], [13,22,27,13,23], [13,27,22,13,27], [13,27,22,29,11], [13,27,22,29,23], [13,27,14,21,31], [13,23,29,11,30], [29,22,27,14,21], [29,22,27,13,22], [29,22,27,13,23], [29,23,13,27,22], [29,23,13,27,14], [11,29,22,27,14], [11,29,22,27,13], [11,29,23,26,15], [11,29,23,13,27], [27,22,13,27,22], [27,22,13,27,14], [27,22,29,11,30], [27,22,29,23,26], [27,13,22,27,14], [27,13,22,27,13], [27,13,23,26,15], [27,13,23,29,11], [23,13,27,22,13], [23,13,27,22,29], [23,13,27,14,21], [23,29,22,27,14], [23,29,22,27,13], [15,26,23,13,27], [15,26,23,29,22], [15,26,23,29,11], [31,21,14,27,22], [31,21,14,27,13]]
def F56 : List (List ℕ) := [[26,55,45,27,54], [26,55,45,59,22], [26,55,45,59,46], [26,55,29,43,62], [22,59,46,53,31], [22,59,45,54,27], [22,59,45,55,26], [22,59,45,55,29], [54,45,27,54,45], [54,45,27,54,29], [54,45,59,22,61], [54,45,59,46,53], [54,27,46,53,31], [54,27,45,54,27], [54,27,45,55,26], [54,27,45,55,29], [46,27,54,45,27], [46,27,54,45,59], [46,27,54,29,43], [46,59,45,54,27], [46,59,45,55,26], [46,59,45,55,29], [62,43,29,54,27], [62,43,29,55,26], [62,43,29,55,45], [53,46,27,54,45], [53,46,27,54,29], [53,46,59,22,61], [53,46,59,45,54], [53,46,59,45,55], [45,54,27,46,53], [45,54,27,45,54], [45,54,27,45,55], [45,27,54,45,27], [45,27,54,45,59], [45,27,54,29,43], [45,59,46,53,31], [45,55,29,43,62], [29,54,27,46,53], [29,54,27,45,54], [29,54,27,45,55], [29,55,45,27,54], [29,55,45,59,22], [29,55,45,59,46], [61,22,59,46,53], [61,22,59,45,54], [61,22,59,45,55], [43,29,54,27,46], [43,29,54,27,45], [43,29,55,26,47], [43,29,55,45,27], [43,29,55,45,59], [27,54,45,27,54], [27,54,45,59,22], [27,54,45,59,46], [27,54,29,43,62], [27,45,54,27,46], [27,45,54,27,45], [27,45,55,26,47], [27,45,55,29,43], [59,45,54,27,46], [59,45,54,27,45], [59,45,55,26,47], [59,45,55,29,43], [55,45,27,54,45], [55,45,27,54,29], [55,45,59,22,61], [55,45,59,46,53], [47,26,55,45,27], [47,26,55,45,59], [47,26,55,29,43], [31,53,46,27,54], [31,53,46,59,22], [31,53,46,59,45]]
def F66 : List (List ℕ) := [[26,55,45,27,54,45], [26,55,45,27,54,29], [26,55,45,59,22,61], [26,55,45,59,46,53], [22,59,45,54,27,46], [22,59,45,54,27,45], [22,59,45,55,26,47], [22,59,45,55,29,43], [54,45,27,54,45,27], [54,45,27,54,45,59], [54,45,27,54,29,43], [54,45,59,46,53,31], [54,27,45,54,27,46], [54,27,45,54,27,45], [54,27,45,55,26,47], [54,27,45,55,29,43], [46,27,54,45,27,54], [46,27,54,45,59,22], [46,27,54,45,59,46], [46,27,54,29,43,62], [46,59,45,54,27,46], [46,59,45,54,27,45], [46,59,45,55,26,47], [46,59,45,55,29,43], [62,43,29,54,27,46], [62,43,29,54,27,45], [62,43,29,55,26,47], [62,43,29,55,45,27], [62,43,29,55,45,59], [53,46,27,54,45,27], [53,46,27,54,45,59], [53,46,27,54,29,43], [53,46,59,45,54,27], [53,46,59,45,55,26], [53,46,59,45,55,29], [45,54,27,46,53,31], [45,54,27,45,54,27], [45,54,27,45,55,26], [45,54,27,45,55,29], [45,27,54,45,27,54], [45,27,54,45,59,22], [45,27,54,45,59,46], [45,27,54,29,43,62], [29,54,27,46,53,31], [29,54,27,45,54,27], [29,54,27,45,55,26], [29,54,27,45,55,29], [29,55,45,27,54,45], [29,55,45,27,54,29], [29,55,45,59,22,61], [29,55,45,59,46,53], [61,22,59,46,53,31], [61,22,59,45,54,27], [61,22,59,45,55,26], [61,22,59,45,55,29], [43,29,54,27,46,53], [43,29,54,27,45,54], [43,29,54,27,45,55], [43,29,55,45,27,54], [43,29,55,45,59,22], [43,29,55,45,59,46], [27,54,45,27,54,45], [27,54,45,27,54,29], [27,54,45,59,22,61], [27,54,45,59,46,53], [27,45,54,27,46,53], [27,45,54,27,45,54], [27,45,54,27,45,55], [27,45,55,29,43,62], [59,45,54,27,46,53], [59,45,54,27,45,54], [59,45,54,27,45,55], [59,45,55,29,43,62], [55,45,27,54,45,27], [55,45,27,54,45,59], [55,45,27,54,29,43], [55,45,59,46,53,31], [47,26,55,45,27,54], [47,26,55,45,59,22], [47,26,55,45,59,46], [47,26,55,29,43,62], [31,53,46,27,54,45], [31,53,46,27,54,29], [31,53,46,59,22,61], [31,53,46,59,45,54], [31,53,46,59,45,55]]
def F67 : List (List ℕ) := [[90,55,109,91,54,109], [90,55,109,91,118,45], [90,55,109,91,118,93], [90,55,109,59,86,125], [86,59,109,54,91,110], [86,59,109,54,91,109], [86,59,109,55,90,111], [86,59,109,55,93,107], [54,109,91,54,109,91], [54,109,91,54,109,59], [54,109,91,118,45,123], [54,109,91,118,93,107], [54,91,109,54,91,110], [54,91,109,54,91,109], [54,91,109,55,90,111], [54,91,109,55,93,107], [118,91,109,54,91,110], [118,91,109,54,91,109], [118,91,109,55,90,111], [118,91,109,55,93,107], [110,91,54,109,91,54], [110,91,54,109,91,118], [110,91,54,109,59,86], [110,91,118,93,107,62], [62,107,93,118,91,110], [62,107,93,118,91,109], [62,107,93,55,109,91], [62,107,93,55,109,59], [62,107,93,119,90,111], [62,107,93,119,45,123], [53,110,91,54,109,91], [53,110,91,54,109,59], [53,110,91,118,45,123], [53,110,91,118,93,107], [45,118,91,110,53,95], [45,118,91,109,54,91], [45,118,91,109,55,90], [45,118,91,109,55,93], [109,54,91,110,53,95], [109,54,91,109,54,91], [109,54,91,109,55,90], [109,54,91,109,55,93], [109,91,54,109,91,54], [109,91,54,109,91,118], [109,91,54,109,59,86], [109,91,118,93,107,62], [93,118,91,110,53,95], [93,118,91,109,54,91], [93,118,91,109,55,90], [93,118,91,109,55,93], [93,55,109,91,54,109], [93,55,109,91,118,45], [93,55,109,91,118,93], [93,55,109,59,86,125], [125,86,59,110,53,95], [125,86,59,109,54,91], [125,86,59,109,55,90], [125,86,59,109,55,93], [107,93,118,91,110,53], [107,93,118,91,109,54], [107,93,118,91,109,55], [107,93,55,109,91,54], [107,93,55,109,91,118], [107,93,55,109,59,86], [91,54,109,91,54,109], [91,54,109,91,118,45], [91,54,109,91,118,93], [91,54,109,59,86,125], [91,109,54,91,110,53], [91,109,54,91,109,54], [91,109,54,91,109,55], [91,109,55,93,107,62], [59,109,54,91,110,53], [59,109,54,91,109,54], [59,109,54,91,109,55], [59,109,55,93,107,62], [123,45,118,91,110,53], [123,45,118,91,109,54], [123,45,118,91,109,55], [123,45,119,93,107,62], [55,109,91,54,109,91], [55,109,91,54,109,59], [55,109,91,118,45,123], [55,109,91,118,93,107], [111,90,55,109,91,54], [111,90,55,109,91,118], [111,90,55,109,59,86], [111,90,119,93,107,62], [95,53,110,91,54,109], [95,53,110,91,118,45], [95,53,110,91,118,93], [95,53,110,59,86,125]]
def F77 : List (List ℕ) := [[90,55,109,91,54,109,91], [90,55,109,91,54,109,59], [90,55,109,91,118,45,123], [90,55,109,91,118,93,107], [86,59,109,54,91,110,53], [86,59,109,54,91,109,54], [86,59,109,54,91,109,55], [86,59,109,55,93,107,62], [54,109,91,54,109,91,54], [54,109,91,54,109,91,118], [54,109,91,54,109,59,86], [54,109,91,118,93,107,62], [54,91,109,54,91,110,53], [54,91,109,54,91,109,54], [54,91,109,54,91,109,55], [54,91,109,55,93,107,62], [118,91,109,54,91,110,53], [118,91,109,54,91,109,54], [118,91,109,54,91,109,55], [118,91,109,55,93,107,62], [110,91,54,109,91,54,109], [110,91,54,109,91,118,45], [110,91,54,109,91,118,93], [110,91,54,109,59,86,125], [62,107,93,118,91,110,53], [62,107,93,118,91,109,54], [62,107,93,118,91,109,55], [62,107,93,55,109,91,54], [62,107,93,55,109,91,118], [62,107,93,55,109,59,86], [53,110,91,54,109,91,54], [53,110,91,54,109,91,118], [53,110,91,54,109,59,86], [53,110,91,118,93,107,62], [45,118,91,109,54,91,110], [45,118,91,109,54,91,109], [45,118,91,109,55,90,111], [45,118,91,109,55,93,107], [109,54,91,109,54,91,110], [109,54,91,109,54,91,109], [109,54,91,109,55,90,111], [109,54,91,109,55,93,107], [109,91,54,109,91,54,109], [109,91,54,109,91,118,45], [109,91,54,109,91,118,93], [109,91,54,109,59,86,125], [93,118,91,109,54,91,110], [93,118,91,109,54,91,109], [93,118,91,109,55,90,111], [93,118,91,109,55,93,107], [93,55,109,91,54,109,91], [93,55,109,91,54,109,59], [93,55,109,91,118,45,123], [93,55,109,91,118,93,107], [125,86,59,109,54,91,110], [125,86,59,109,54,91,109], [125,86,59,109,55,90,111], [125,86,59,109,55,93,107], [107,93,118,91,110,53,95], [107,93,118,91,109,54,91], [107,93,118,91,109,55,90], [107,93,118,91,109,55,93], [107,93,55,109,91,54,109], [107,93,55,109,91,118,45], [107,93,55,109,91,118,93], [107,93,55,109,59,86,125], [91,54,109,91,54,109,91], [91,54,109,91,54,109,59], [91,54,109,91,118,45,123], [91,54,109,91,118,93,107], [91,109,54,91,110,53,95], [91,109,54,91,109,54,91], [91,109,54,91,109,55,90], [91,109,54,91,109,55,93], [59,109,54,91,110,53,95], [59,109,54,91,109,54,91], [59,109,54,91,109,55,90], [59,109,54,91,109,55,93], [123,45,118,91,110,53,95], [123,45,118,91,109,54,91], [123,45,118,91,109,55,90], [123,45,118,91,109,55,93], [55,109,91,54,109,91,54], [55,109,91,54,109,91,118], [55,109,91,54,109,59,86], [55,109,91,118,93,107,62], [111,90,55,109,91,54,109], [111,90,55,109,91,118,45], [111,90,55,109,91,118,93], [111,90,55,109,59,86,125], [95,53,110,91,54,109,91], [95,53,110,91,54,109,59], [95,53,110,91,118,45,123], [95,53,110,91,118,93,107]]
def F78 : List (List ℕ) := [[218,183,109,219,182,109,219], [218,183,109,219,182,237,91], [218,183,109,219,182,237,187], [218,183,109,219,118,173,251], [214,187,237,182,219,110,181], [214,187,237,182,219,109,182], [214,187,237,182,219,109,183], [214,187,237,183,221,107,190], [182,109,219,182,109,219,182], [182,109,219,182,109,219,118], [182,109,219,182,237,91,246], [182,109,219,182,237,187,214], [182,219,109,182,219,110,181], [182,219,109,182,219,109,182], [182,219,109,182,219,109,183], [182,219,109,183,221,107,190], [118,219,109,182,219,110,181], [118,219,109,182,219,109,182], [118,219,109,182,219,109,183], [118,219,109,183,221,107,190], [246,91,237,182,219,110,181], [246,91,237,182,219,109,182], [246,91,237,182,219,109,183], [246,91,237,183,221,107,190], [110,219,182,109,219,182,109], [110,219,182,109,219,182,237], [110,219,182,109,219,118,173], [110,219,182,237,187,214,125], [190,107,221,183,109,219,182], [190,107,221,183,109,219,118], [190,107,221,183,237,91,246], [190,107,221,183,237,187,214], [181,110,219,182,109,219,182], [181,110,219,182,109,219,118], [181,110,219,182,237,91,246], [181,110,219,182,237,187,214], [173,118,219,109,182,219,110], [173,118,219,109,182,219,109], [173,118,219,109,183,218,111], [173,118,219,109,183,221,107], [109,182,219,109,182,219,110], [109,182,219,109,182,219,109], [109,182,219,109,183,218,111], [109,182,219,109,183,221,107], [109,219,182,109,219,182,109], [109,219,182,109,219,182,237], [109,219,182,109,219,118,173], [109,219,182,237,187,214,125], [237,182,219,109,182,219,110], [237,182,219,109,182,219,109], [237,182,219,109,183,218,111], [237,182,219,109,183,221,107], [221,183,109,219,182,109,219], [221,183,109,219,182,237,91], [221,183,109,219,182,237,187], [221,183,109,219,118,173,251], [125,214,187,237,182,219,110], [125,214,187,237,182,219,109], [125,214,187,237,183,218,111], [125,214,187,237,183,221,107], [107,221,183,109,219,182,109], [107,221,183,109,219,182,237], [107,221,183,109,219,118,173], [107,221,183,237,187,214,125], [91,237,182,219,110,181,223], [91,237,182,219,109,182,219], [91,237,182,219,109,183,218], [91,237,182,219,109,183,221], [219,182,109,219,182,109,219], [219,182,109,219,182,237,91], [219,182,109,219,182,237,187], [219,182,109,219,118,173,251], [219,109,182,219,110,181,223], [219,109,182,219,109,182,219], [219,109,182,219,109,183,218], [219,109,182,219,109,183,221], [187,237,182,219,110,181,223], [187,237,182,219,109,182,219], [187,237,182,219,109,183,218], [187,237,182,219,109,183,221], [251,173,118,219,110,181,223], [251,173,118,219,109,182,219], [251,173,118,219,109,183,218], [251,173,118,219,109,183,221], [183,109,219,182,109,219,182], [183,109,219,182,109,219,118], [183,109,219,182,237,91,246], [183,109,219,182,237,187,214], [111,218,183,109,219,182,109], [111,218,183,109,219,182,237], [111,218,183,109,219,118,173], [111,218,183,237,187,214,125], [223,181,110,219,182,109,219], [223,181,110,219,182,237,91], [223,181,110,219,182,237,187], [223,181,110,219,118,173,251]]
def F88 : List (List ℕ) := [[218,183,109,219,182,109,219,182], [218,183,109,219,182,109,219,118], [218,183,109,219,182,237,91,246], [218,183,109,219,182,237,187,214], [214,187,237,182,219,110,181,223], [214,187,237,182,219,109,182,219], [214,187,237,182,219,109,183,218], [214,187,237,182,219,109,183,221], [182,109,219,182,109,219,182,109], [182,109,219,182,109,219,182,237], [182,109,219,182,109,219,118,173], [182,109,219,182,237,187,214,125], [182,219,109,182,219,110,181,223], [182,219,109,182,219,109,182,219], [182,219,109,182,219,109,183,218], [182,219,109,182,219,109,183,221], [118,219,109,182,219,110,181,223], [118,219,109,182,219,109,182,219], [118,219,109,182,219,109,183,218], [118,219,109,182,219,109,183,221], [246,91,237,182,219,110,181,223], [246,91,237,182,219,109,182,219], [246,91,237,182,219,109,183,218], [246,91,237,182,219,109,183,221], [110,219,182,109,219,182,109,219], [110,219,182,109,219,182,237,91], [110,219,182,109,219,182,237,187], [110,219,182,109,219,118,173,251], [190,107,221,183,109,219,182,109], [190,107,221,183,109,219,182,237], [190,107,221,183,109,219,118,173], [190,107,221,183,237,187,214,125], [181,110,219,182,109,219,182,109], [181,110,219,182,109,219,182,237], [181,110,219,182,109,219,118,173], [181,110,219,182,237,187,214,125], [173,118,219,109,182,219,110,181], [173,118,219,109,182,219,109,182], [173,118,219,109,182,219,109,183], [173,118,219,109,183,221,107,190], [109,182,219,109,182,219,110,181], [109,182,219,109,182,219,109,182], [109,182,219,109,182,219,109,183], [109,182,219,109,183,221,107,190], [109,219,182,109,219,182,109,219], [109,219,182,109,219,182,237,91], [109,219,182,109,219,182,237,187], [109,219,182,109,219,118,173,251], [237,182,219,109,182,219,110,181], [237,182,219,109,182,219,109,182], [237,182,219,109,182,219,109,183], [237,182,219,109,183,221,107,190], [221,183,109,219,182,109,219,182], [221,183,109,219,182,109,219,118], [221,183,109,219,182,237,91,246], [221,183,109,219,182,237,187,214], [125,214,187,237,182,219,110,181], [125,214,187,237,182,219,109,182], [125,214,187,237,182,219,109,183], [125,214,187,237,183,221,107,190], [107,221,183,109,219,182,109,219], [107,221,183,109,219,182,237,91], [107,221,183,109,219,182,237,187], [107,221,183,109,219,118,173,251], [91,237,182,219,109,182,219,110], [91,237,182,219,109,182,219,109], [91,237,182,219,109,183,218,111], [91,237,182,219,109,183,221,107], [219,182,109,219,182,109,219,182], [219,182,109,219,182,109,219,118], [219,182,109,219,182,237,91,246], [219,182,109,219,182,237,187,214], [219,109,182,219,109,182,219,110], [219,109,182,219,109,182,219,109], [219,109,182,219,109,183,218,111], [219,109,182,219,109,183,221,107], [187,237,182,219,109,182,219,110], [187,237,182,219,109,182,219,109], [187,237,182,219,109,183,218,111], [187,237,182,219,109,183,221,107], [251,173,118,219,109,182,219,110], [251,173,118,219,109,182,219,109], [251,173,118,219,109,183,218,111], [251,173,118,219,109,183,221,107], [183,109,219,182,109,219,182,109], [183,109,219,182,109,219,182,237], [183,109,219,182,109,219,118,173], [183,109,219,182,237,187,214,125], [111,218,183,109,219,182,109,219], [111,218,183,109,219,182,237,91], [111,218,183,109,219,182,237,187], [111,218,183,109,219,118,173,251], [223,181,110,219,182,109,219,182], [223,181,110,219,182,109,219,118], [223,181,110,219,182,237,91,246], [223,181,110,219,182,237,187,214]]

def checkF4Complete : Bool :=
  validRow4.all fun r0 => validRow4.all fun r1 =>
    validRow4.all fun r2 => validRow4.all fun r3 =>
      !(okBasic4 r0 r1 r2 r3) || F4.contains [r0, r1, r2, r3]

lemma j45 : checkJoinH 4 F4 F45 = true := by decide
lemma j55 : checkJoinV F45 F55 = true := by decide
lemma j56 : checkJoinH 5 F55 F56 = true := by decide
lemma j66 : checkJoinV F56 F66 = true := by decide
lemma j67 : checkJoinH 6 F66 F67 = true := by decide
lemma j77 : checkJoinV F67 F77 = true := by decide
lemma j78 : checkJoinH 7 F77 F78 = true := by decide
lemma j88 : checkJoinV F78 F88 = true := by decide
lemma h_f4_complete : checkF4Complete = true := by decide

def rowMask {n : ℕ} (u : Grid n) (r c : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => rowMask u r c w + if isOne u r (c + w) then 2 ^ w else 0

def subgrid {n : ℕ} (u : Grid n) (r c h w : ℕ) : List ℕ :=
  (List.range h).map fun dr => rowMask u (r + dr) c w

lemma rowMask_lt {n : ℕ} (u : Grid n) (r c : ℕ) : ∀ w, rowMask u r c w < 2 ^ w
  | 0 => by simp [rowMask]
  | w + 1 => by
    have ih := rowMask_lt u r c w
    simp only [rowMask, pow_succ]
    split_ifs <;> omega

lemma bitAt_rowMask {n : ℕ} (u : Grid n) (r c : ℕ) :
    ∀ w k, k < w → bitAt (rowMask u r c w) k = isOne u r (c + k)
  | 0, _, hk => by omega
  | w + 1, k, hk => by
    simp only [rowMask, bitAt]
    by_cases hkw : k = w
    · subst hkw
      have hlt := rowMask_lt u r c k
      cases hb : isOne u r (c + k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlt]; rfl
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]; rfl
    · have hk' : k < w := by omega
      have ih := bitAt_rowMask u r c w k hk'
      simp only [bitAt] at ih
      have hpow : 2 ^ w = 2 ^ k * (2 * 2 ^ (w - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      cases hb : isOne u r (c + w)
      · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using ih
      · simp only [↓reduceIte]
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
        have : (rowMask u r c w / 2 ^ k + 2 * 2 ^ (w - k - 1)) % 2 = (rowMask u r c w / 2 ^ k) % 2 := by
          omega
        simpa [this] using ih

lemma cellAt_subgrid {n : ℕ} (u : Grid n) (r c h w dr dc : ℕ) (hdr : dr < h) (hdc : dc < w) :
    cellAt (subgrid u r c h w) dr dc = isOne u (r + dr) (c + dc) := by
  unfold cellAt subgrid
  rw [getN_eq_getD]
  have hlen : dr < ((List.range h).map fun dr => rowMask u (r + dr) c w).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]
  exact bitAt_rowMask u (r + dr) c w dc hdc

lemma rowMask_div2 {n : ℕ} (u : Grid n) (r c : ℕ) :
    ∀ w, rowMask u r c (w + 1) / 2 = rowMask u r (c + 1) w
  | 0 => by
    simp only [rowMask, zero_add, pow_zero]
    split_ifs <;> rfl
  | w + 1 => by
    have ih := rowMask_div2 u r c w
    simp only [rowMask] at ih ⊢
    have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ']
    have hc : c + (w + 1) = c + 1 + w := by omega
    rw [hc, hpow]
    cases isOne u r (c + 1 + w)
    · simpa using ih
    · simp only [↓reduceIte]
      rw [Nat.add_mul_div_left _ _ (by omega), ih]

lemma rowMask_mod {n : ℕ} (u : Grid n) (r c w : ℕ) :
    rowMask u r c (w + 1) % 2 ^ w = rowMask u r c w := by
  have hlt := rowMask_lt u r c w
  simp only [rowMask]
  cases isOne u r (c + w)
  · simp [Nat.mod_eq_of_lt hlt]
  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

lemma rowMask_top_div {n : ℕ} (u : Grid n) (r c w : ℕ) :
    rowMask u r c (w + 1) / 2 ^ w = if isOne u r (c + w) then 1 else 0 := by
  have hlt := rowMask_lt u r c w
  simp only [rowMask]
  cases isOne u r (c + w)
  · simp [Nat.div_eq_of_lt hlt]
  · simp [Nat.add_div_right _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt]

lemma compatH_subgrid {n : ℕ} (u : Grid n) (r c h w : ℕ) (hw : 1 ≤ w) :
    compatH w (subgrid u r c h w) (subgrid u r (c + 1) h w) = true := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  unfold subgrid
  have haux : ∀ l : List ℕ,
      compatH (w' + 1) (l.map fun dr => rowMask u (r + dr) c (w' + 1))
        (l.map fun dr => rowMask u (r + dr) (c + 1) (w' + 1)) = true := by
    intro l
    induction l with
    | nil => rfl
    | cons dr rest ih =>
      simp only [List.map_cons, compatH, Nat.add_sub_cancel, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by rw [rowMask_div2, rowMask_mod], ih⟩
  exact haux (List.range h)

lemma mergeH_subgrid {n : ℕ} (u : Grid n) (r c h w : ℕ) (hw : 1 ≤ w) :
    mergeH w (subgrid u r c h w) (subgrid u r (c + 1) h w) = subgrid u r c h (w + 1) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  unfold subgrid
  have haux : ∀ l : List ℕ,
      mergeH (w' + 1) (l.map fun dr => rowMask u (r + dr) c (w' + 1))
        (l.map fun dr => rowMask u (r + dr) (c + 1) (w' + 1)) =
      l.map fun dr => rowMask u (r + dr) c (w' + 2) := by
    intro l
    induction l with
    | nil => rfl
    | cons dr rest ih =>
      simp only [List.map_cons, mergeH, Nat.add_sub_cancel, ih]
      congr 1
      rw [rowMask_top_div]
      simp only [rowMask]
      have hc : c + 1 + w' = c + (w' + 1) := by omega
      rw [hc]
      cases isOne u (r + dr) (c + (w' + 1)) <;> simp
  exact haux (List.range h)

lemma getLastD_append_singleton (l : List ℕ) (x d : ℕ) : (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simpa using ih

lemma compatV_subgrid {n : ℕ} (u : Grid n) (r c h w : ℕ) (hh : 1 ≤ h) :
    compatV (subgrid u r c h w) (subgrid u (r + 1) c h w) = true := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  unfold subgrid
  have htake : ((List.range (h' + 1)).map fun dr => rowMask u (r + 1 + dr) c w).take h' =
      (List.range h').map fun dr => rowMask u (r + 1 + dr) c w := by
    rw [List.range_succ, List.map_append, List.take_left' (by simp)]
  conv_lhs => arg 1; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [compatV, beq_iff_eq, List.length_map, List.length_range]
  rw [htake]
  apply List.map_congr_left
  intro dr _
  simp only [Function.comp_apply]
  congr 1; omega

lemma mergeV_subgrid {n : ℕ} (u : Grid n) (r c h w : ℕ) (hh : 1 ≤ h) :
    mergeV (subgrid u r c h w) (subgrid u (r + 1) c h w) = subgrid u r c (h + 1) w := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  unfold mergeV subgrid
  rw [List.range_succ (n := h' + 1), List.map_append]
  congr 1
  rw [List.range_succ (n := h'), List.map_append, List.map_singleton, List.map_singleton,
    getLastD_append_singleton]
  congr 2; omega

lemma subgrid_joinH {n h w : ℕ} (hw : 1 ≤ w) {u : Grid n} {src dst : List (List ℕ)}
    (hj : checkJoinH w src dst = true)
    (hsrc : ∀ r c, r + h ≤ n → c + w ≤ n → subgrid u r c h w ∈ src) :
    ∀ r c, r + h ≤ n → c + (w + 1) ≤ n → subgrid u r c h (w + 1) ∈ dst := by
  intro r c hr hc
  have ha := hsrc r c hr (by omega)
  have hb := hsrc r (c + 1) hr (by omega)
  simp only [checkJoinH, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_true_eq] at hj
  have h1 := hj _ ha _ hb
  rw [compatH_subgrid u r c h w hw] at h1
  simp only [Bool.true_eq_false, false_or] at h1
  rwa [mergeH_subgrid u r c h w hw] at h1

lemma subgrid_joinV {n h w : ℕ} (hh : 1 ≤ h) {u : Grid n} {src dst : List (List ℕ)}
    (hj : checkJoinV src dst = true)
    (hsrc : ∀ r c, r + h ≤ n → c + w ≤ n → subgrid u r c h w ∈ src) :
    ∀ r c, r + (h + 1) ≤ n → c + w ≤ n → subgrid u r c (h + 1) w ∈ dst := by
  intro r c hr hc
  have ha := hsrc r c (by omega) hc
  have hb := hsrc (r + 1) c (by omega) hc
  simp only [checkJoinV, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_true_eq] at hj
  have h1 := hj _ ha _ hb
  rw [compatV_subgrid u r c h w hh] at h1
  simp only [Bool.true_eq_false, false_or] at h1
  rwa [mergeV_subgrid u r c h w hh] at h1

lemma rowMask_4_mem_validRow4 {n : ℕ} {u : Grid n} (hg : Good u) (r c : ℕ)
    (hr : r < n) (hc : c + 4 ≤ n) : rowMask u r c 4 ∈ validRow4 := by
  have hlt : rowMask u r c 4 < 16 := rowMask_lt u r c 4
  have h0 := no_adj_zero_h hg r c hr (by omega)
  have h1 := no_adj_zero_h hg r (c + 1) hr (by omega)
  have h2 := no_adj_zero_h hg r (c + 2) hr (by omega)
  have b0 := bitAt_rowMask u r c 4 0 (by omega)
  have b1 := bitAt_rowMask u r c 4 1 (by omega)
  have b2 := bitAt_rowMask u r c 4 2 (by omega)
  have b3 := bitAt_rowMask u r c 4 3 (by omega)
  simp only [add_zero, Nat.add_assoc, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at b0 b1 b2 b3 h0 h1 h2
  have haux : ∀ x : ℕ, x < 16 →
      ¬ (bitAt x 0 = false ∧ bitAt x 1 = false) →
      ¬ (bitAt x 1 = false ∧ bitAt x 2 = false) →
      ¬ (bitAt x 2 = false ∧ bitAt x 3 = false) →
      x ∈ validRow4 := by
    intro x hx; interval_cases x <;> decide
  exact haux (rowMask u r c 4) hlt (by rw [b0, b1]; exact h0)
    (by rw [b1, b2]; exact h1) (by rw [b2, b3]; exact h2)

lemma no_bad34_subgrid {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 3 ≤ n) (hc : c + 4 ≤ n) :
    subgrid u r c 3 4 ∉ bad34List := by
  intro hmem
  have hget : ∀ dr dc, dr < 3 → dc < 4 → isOne u (r + dr) (c + dc) = cellAt (subgrid u r c 3 4) dr dc :=
    fun dr dc hdr hdc => (cellAt_subgrid u r c 3 4 dr dc hdr hdc).symm
  have hflip := good_flipH hg
  have hf_isOne : ∀ dr dc, dr < 3 → dc < 4 →
      isOne (flipH u) (r + dr) ((n - 4 - c) + dc) = cellAt (subgrid u r c 3 4) dr (3 - dc) := by
    intro dr dc hdr hdc
    rw [isOne_flipH u (by omega) (by omega)]
    have e : n - 1 - (n - 4 - c + dc) = c + (3 - dc) := by omega
    rw [e, hget dr (3 - dc) hdr (by omega)]
  have g00 := hget 0 0 (by omega) (by omega); simp only [add_zero] at g00
  have g01 := hget 0 1 (by omega) (by omega); simp only [add_zero] at g01
  have g02 := hget 0 2 (by omega) (by omega); simp only [add_zero] at g02
  have g03 := hget 0 3 (by omega) (by omega); simp only [add_zero] at g03
  have g10 := hget 1 0 (by omega) (by omega); simp only [add_zero] at g10
  have g11 := hget 1 1 (by omega) (by omega)
  have g12 := hget 1 2 (by omega) (by omega)
  have g13 := hget 1 3 (by omega) (by omega)
  have g20 := hget 2 0 (by omega) (by omega); simp only [add_zero] at g20
  have g21 := hget 2 1 (by omega) (by omega)
  have g22 := hget 2 2 (by omega) (by omega)
  have g23 := hget 2 3 (by omega) (by omega)
  have f00 := hf_isOne 0 0 (by omega) (by omega); simp only [add_zero] at f00
  have f01 := hf_isOne 0 1 (by omega) (by omega); simp only [add_zero] at f01
  have f02 := hf_isOne 0 2 (by omega) (by omega); simp only [add_zero] at f02
  have f03 := hf_isOne 0 3 (by omega) (by omega); simp only [add_zero] at f03
  have f10 := hf_isOne 1 0 (by omega) (by omega); simp only [add_zero] at f10
  have f11 := hf_isOne 1 1 (by omega) (by omega)
  have f12 := hf_isOne 1 2 (by omega) (by omega)
  have f13 := hf_isOne 1 3 (by omega) (by omega)
  have f20 := hf_isOne 2 0 (by omega) (by omega); simp only [add_zero] at f20
  have f21 := hf_isOne 2 1 (by omega) (by omega)
  have f22 := hf_isOne 2 2 (by omega) (by omega)
  have f23 := hf_isOne 2 3 (by omega) (by omega)
  simp only [bad34List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · apply no_D1 hn hflip r (n - 4 - c) (by omega) (by omega)
    rw [f00, f01, f02, f03, f10, f11, f12, f13, f20, f21, f22, f23, h]; decide
  · apply no_D3 hn hflip r (n - 4 - c) (by omega) (by omega)
    rw [f00, f01, f02, f03, f10, f11, f12, f13, f20, f21, f22, f23, h]; decide
  · apply no_D1 hn hg r c (by omega) (by omega)
    rw [g00, g01, g02, g03, g10, g11, g12, g13, g20, g21, g22, g23, h]; decide
  · apply no_D3 hn hg r c (by omega) (by omega)
    rw [g00, g01, g02, g03, g10, g11, g12, g13, g20, g21, g22, g23, h]; decide
  · apply no_D2 hn hflip r (n - 4 - c) (by omega) (by omega)
    rw [f00, f01, f02, f03, f10, f11, f12, f13, f20, f21, f22, f23, h]; decide
  · apply no_D2 hn hg r c (by omega) (by omega)
    rw [g00, g01, g02, g03, g10, g11, g12, g13, g20, g21, g22, g23, h]; decide

lemma no_bad43_subgrid {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 4 ≤ n) (hc : c + 3 ≤ n) :
    subgrid u r c 4 3 ∉ bad43List := by
  intro hmem
  have hrot := good_rot90 hg
  have hsub : subgrid (rot90 u) (n - 3 - c) r 3 4 ∈ bad34List := by
    have hcell : ∀ dr dc, dr < 3 → dc < 4 →
        isOne (rot90 u) ((n - 3 - c) + dr) (r + dc) = cellAt (subgrid u r c 4 3) dc (2 - dr) := by
      intro dr dc hdr hdc
      rw [isOne_rot90 u (by omega) (by omega), cellAt_subgrid u r c 4 3 dc (2 - dr) hdc (by omega)]
      congr 1; omega
    have hrow : ∀ dr, dr < 3 → rowMask (rot90 u) ((n - 3 - c) + dr) r 4 =
        (if cellAt (subgrid u r c 4 3) 0 (2 - dr) then 1 else 0) +
        (if cellAt (subgrid u r c 4 3) 1 (2 - dr) then 2 else 0) +
        (if cellAt (subgrid u r c 4 3) 2 (2 - dr) then 4 else 0) +
        (if cellAt (subgrid u r c 4 3) 3 (2 - dr) then 8 else 0) := by
      intro dr hdr
      simp only [rowMask, zero_add, pow_zero, pow_one]
      rw [show r + 0 = r from add_zero r]
      have c0 := hcell dr 0 hdr (by omega)
      have c1 := hcell dr 1 hdr (by omega)
      have c2 := hcell dr 2 hdr (by omega)
      have c3 := hcell dr 3 hdr (by omega)
      simp only [add_zero] at c0
      rw [c0, c1, c2, c3]
      norm_num
    have hsg : subgrid (rot90 u) (n - 3 - c) r 3 4 =
        [rowMask (rot90 u) ((n - 3 - c) + 0) r 4,
         rowMask (rot90 u) ((n - 3 - c) + 1) r 4,
         rowMask (rot90 u) ((n - 3 - c) + 2) r 4] := rfl
    rw [hsg, hrow 0 (by omega), hrow 1 (by omega), hrow 2 (by omega)]
    simp only [bad43List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> decide
  exact no_bad34_subgrid hn hrot (n - 3 - c) r (by omega) (by omega) hsub

lemma no_bad44_subgrid {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) :
    subgrid u r c 4 4 ∉ bad44List := by
  intro hmem
  have hD4_eq : ∀ {w : Grid n} (hw : Good w) (r0 c0 : ℕ) (hr0 : r0 + 4 ≤ n) (hc0 : c0 + 4 ≤ n),
      subgrid w r0 c0 4 4 = [10, 15, 5, 14] → False := by
    intro w hw r0 c0 hr0 hc0 heq
    have hget : ∀ dr dc, dr < 4 → dc < 4 → isOne w (r0 + dr) (c0 + dc) = cellAt [10, 15, 5, 14] dr dc := by
      intro dr dc hdr hdc; rw [← heq, cellAt_subgrid w r0 c0 4 4 dr dc hdr hdc]
    have g00 := hget 0 0 (by omega) (by omega); simp only [add_zero] at g00
    have g01 := hget 0 1 (by omega) (by omega); simp only [add_zero] at g01
    have g02 := hget 0 2 (by omega) (by omega); simp only [add_zero] at g02
    have g10 := hget 1 0 (by omega) (by omega); simp only [add_zero] at g10
    have g11 := hget 1 1 (by omega) (by omega)
    have g12 := hget 1 2 (by omega) (by omega)
    have g13 := hget 1 3 (by omega) (by omega)
    have g21 := hget 2 1 (by omega) (by omega)
    have g22 := hget 2 2 (by omega) (by omega)
    have g23 := hget 2 3 (by omega) (by omega)
    have g31 := hget 3 1 (by omega) (by omega)
    have g32 := hget 3 2 (by omega) (by omega)
    have g33 := hget 3 3 (by omega) (by omega)
    apply no_D4 hn hw r0 c0 (by omega) (by omega)
    rw [g00, g01, g02, g10, g11, g12, g13, g21, g22, g23, g31, g32, g33]; decide
  -- Helper: compute subgrid 4 4 of rot90 w and flipH w from subgrid 4 4 of w!
  let rot4 (g : List ℕ) : List ℕ :=
    (List.range 4).map fun dr =>
      (if cellAt g 0 (3 - dr) then 1 else 0) + (if cellAt g 1 (3 - dr) then 2 else 0) +
      (if cellAt g 2 (3 - dr) then 4 else 0) + (if cellAt g 3 (3 - dr) then 8 else 0)
  let flip4 (g : List ℕ) : List ℕ :=
    (List.range 4).map fun dr =>
      (if cellAt g dr 3 then 1 else 0) + (if cellAt g dr 2 then 2 else 0) +
      (if cellAt g dr 1 then 4 else 0) + (if cellAt g dr 0 then 8 else 0)
  have hrot4 : ∀ (w : Grid n) (r0 c0 : ℕ), r0 + 4 ≤ n → c0 + 4 ≤ n →
      subgrid (rot90 w) (n - 4 - c0) r0 4 4 = rot4 (subgrid w r0 c0 4 4) := by
    intro w r0 c0 hr0 hc0
    conv_lhs => unfold subgrid
    unfold rot4
    apply List.map_congr_left
    intro dr hdr
    simp only [List.mem_range] at hdr
    simp only [rowMask, zero_add, add_zero, pow_zero, pow_one]
    have hc : ∀ dc, dc < 4 → isOne (rot90 w) (n - 4 - c0 + dr) (r0 + dc) = cellAt (subgrid w r0 c0 4 4) dc (3 - dr) := by
      intro dc hdc
      rw [isOne_rot90 w (by omega) (by omega), cellAt_subgrid w r0 c0 4 4 dc (3 - dr) hdc (by omega)]
      congr 1; omega
    have h0 := hc 0 (by omega); simp only [add_zero] at h0
    rw [h0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
    norm_num
  have hflip4 : ∀ (w : Grid n) (r0 c0 : ℕ), r0 + 4 ≤ n → c0 + 4 ≤ n →
      subgrid (flipH w) r0 (n - 4 - c0) 4 4 = flip4 (subgrid w r0 c0 4 4) := by
    intro w r0 c0 hr0 hc0
    conv_lhs => unfold subgrid
    unfold flip4
    apply List.map_congr_left
    intro dr hdr
    simp only [List.mem_range] at hdr
    simp only [rowMask, zero_add, add_zero, pow_zero, pow_one]
    have hc : ∀ dc, dc < 4 → isOne (flipH w) (r0 + dr) (n - 4 - c0 + dc) = cellAt (subgrid w r0 c0 4 4) dr (3 - dc) := by
      intro dc hdc
      rw [isOne_flipH w (by omega) (by omega), cellAt_subgrid w r0 c0 4 4 dr (3 - dc) hdr (by omega)]
      congr 1; omega
    have h0 := hc 0 (by omega); simp only [add_zero] at h0
    rw [h0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
    norm_num
  simp only [bad44List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · -- [5, 15, 10, 7] -> flipH
    apply hD4_eq (good_flipH hg) r (n - 4 - c) hr (by omega)
    rw [hflip4 u r c hr hc, h]; decide
  · -- [6, 11, 14, 11] -> rot90 (flipH u)
    apply hD4_eq (good_rot90 (good_flipH hg)) c r hc hr
    have e : n - 4 - (n - 4 - c) = c := by omega
    rw [← e, hrot4 (flipH u) r (n - 4 - c) hr (by omega), hflip4 u r c hr hc, h]; decide
  · -- [6, 13, 7, 13] -> rot90 u
    apply hD4_eq (good_rot90 hg) (n - 4 - c) r (by omega) hr
    rw [hrot4 u r c hr hc, h]; decide
  · -- [7, 10, 15, 5] -> rot90 (rot90 u)
    apply hD4_eq (good_rot90 (good_rot90 hg)) (n - 4 - r) (n - 4 - c) (by omega) (by omega)
    rw [hrot4 (rot90 u) (n - 4 - c) r (by omega) hr, hrot4 u r c hr hc, h]; decide
  · -- [10, 15, 5, 14] -> id
    exact hD4_eq hg r c hr hc h
  · -- [11, 14, 11, 6] -> rot90 (rot90 (rot90 u))
    apply hD4_eq (good_rot90 (good_rot90 (good_rot90 hg))) c (n - 4 - r) hc (by omega)
    have e : n - 4 - (n - 4 - c) = c := by omega
    rw [← e, hrot4 (rot90 (rot90 u)) (n - 4 - r) (n - 4 - c) (by omega) (by omega),
      hrot4 (rot90 u) (n - 4 - c) r (by omega) hr, hrot4 u r c hr hc, h]; decide
  · -- [13, 7, 13, 6] -> rot90 (rot90 (rot90 (flipH u)))
    apply hD4_eq (good_rot90 (good_rot90 (good_rot90 (good_flipH hg)))) (n - 4 - c) (n - 4 - r) (by omega) (by omega)
    have e : n - 4 - (n - 4 - c) = c := by omega
    rw [hrot4 (rot90 (rot90 (flipH u))) (n - 4 - r) c (by omega) hc,
      hrot4 (rot90 (flipH u)) c r hc hr, ← e, hrot4 (flipH u) r (n - 4 - c) hr (by omega),
      hflip4 u r c hr hc, h]; decide
  · -- [14, 5, 15, 10] -> rot90 (rot90 (flipH u))
    apply hD4_eq (good_rot90 (good_rot90 (good_flipH hg))) (n - 4 - r) c (by omega) hc
    have e : n - 4 - (n - 4 - c) = c := by omega
    rw [hrot4 (rot90 (flipH u)) c r hc hr, ← e, hrot4 (flipH u) r (n - 4 - c) hr (by omega),
      hflip4 u r c hr hc, h]; decide

lemma subgrid_4x4_mem_F4 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u)
    (r c : ℕ) (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) :
    subgrid u r c 4 4 ∈ F4 := by
  set r0 := rowMask u r c 4
  set r1 := rowMask u (r + 1) c 4
  set r2 := rowMask u (r + 2) c 4
  set r3 := rowMask u (r + 3) c 4
  have hsg : subgrid u r c 4 4 = [r0, r1, r2, r3] := rfl
  have hm0 : r0 ∈ validRow4 := rowMask_4_mem_validRow4 hg r c (by omega) hc
  have hm1 : r1 ∈ validRow4 := rowMask_4_mem_validRow4 hg (r + 1) c (by omega) hc
  have hm2 : r2 ∈ validRow4 := rowMask_4_mem_validRow4 hg (r + 2) c (by omega) hc
  have hm3 : r3 ∈ validRow4 := rowMask_4_mem_validRow4 hg (r + 3) c (by omega) hc
  have hor : ∀ x y : ℕ, x < 16 → y < 16 →
      (∀ k < 4, ¬ (bitAt x k = false ∧ bitAt y k = false)) → (x ||| y) = 15 := by
    intro x y hx hy; interval_cases x <;> interval_cases y <;> decide
  have hand : ∀ x y : ℕ, x < 16 → y < 16 →
      (∀ k < 3, ¬ (bitAt x k = true ∧ bitAt x (k + 1) = true ∧ bitAt y k = true ∧ bitAt y (k + 1) = true)) →
      ((x &&& y) &&& ((x &&& y) / 2)) = 0 := by
    intro x y hx hy; interval_cases x <;> interval_cases y <;> decide
  have hrow_or : ∀ dr, dr < 3 → (rowMask u (r + dr) c 4 ||| rowMask u (r + dr + 1) c 4) = 15 := by
    intro dr hdr
    apply hor _ _ (rowMask_lt u _ c 4) (rowMask_lt u _ c 4)
    intro k hk
    rw [bitAt_rowMask u _ c 4 k hk, bitAt_rowMask u _ c 4 k hk]
    exact no_adj_zero_v hg (r + dr) (c + k) (by omega) (by omega)
  have hrow_22 : ∀ dr, dr < 3 →
      ((rowMask u (r + dr) c 4 &&& rowMask u (r + dr + 1) c 4) &&&
       ((rowMask u (r + dr) c 4 &&& rowMask u (r + dr + 1) c 4) / 2)) = 0 := by
    intro dr hdr
    apply hand _ _ (rowMask_lt u _ c 4) (rowMask_lt u _ c 4)
    intro k hk
    rw [bitAt_rowMask u _ c 4 k (by omega), bitAt_rowMask u _ c 4 (k + 1) (by omega),
      bitAt_rowMask u _ c 4 k (by omega), bitAt_rowMask u _ c 4 (k + 1) (by omega)]
    simp only [Nat.add_assoc]
    exact no_2x2_ones (by omega) hg (r + dr) (c + k) (by omega) (by omega)
  have hV_all : ∀ dr dc, dr < 4 → dc < 4 →
      isOne u (r + dr) (c + dc) = true →
      (∀ (hdc1 : dc = 1 ∨ dc = 2),
        isOne u (r + dr) (c + (dc - 1)) = false → isOne u (r + dr) (c + (dc + 1)) = false →
        (dr = 0 ∨ isOne u (r + (dr - 1)) (c + dc) = true) ∧
        (dr = 3 ∨ isOne u (r + (dr + 1)) (c + dc) = true)) ∧
      (∀ (hdr1 : dr = 1 ∨ dr = 2),
        isOne u (r + (dr - 1)) (c + dc) = false → isOne u (r + (dr + 1)) (c + dc) = false →
        (dc = 0 ∨ isOne u (r + dr) (c + (dc - 1)) = true) ∧
        (dc = 3 ∨ isOne u (r + dr) (c + (dc + 1)) = true)) := by
    intro dr dc hdr hdc _
    constructor
    · intro hdc1 hL hR
      constructor
      · by_cases h0 : dr = 0
        · exact Or.inl h0
        · right
          cases htop : isOne u (r + (dr - 1)) (c + dc)
          · exfalso
            have hv := good_flipV hg
            apply no_V_zeros hv (n - 1 - (r + dr)) (c + dc - 1) (by omega) (by omega)
            refine ⟨?_, ?_, ?_⟩
            · rw [isOne_flipV u (by omega) (by omega)]
              have e1 : n - 1 - (n - 1 - (r + dr)) = r + dr := by omega
              have e2 : c + dc - 1 = c + (dc - 1) := by omega
              rw [e1, e2]; exact hL
            · rw [isOne_flipV u (by omega) (by omega)]
              have e1 : n - 1 - (n - 1 - (r + dr)) = r + dr := by omega
              have e2 : c + dc - 1 + 2 = c + (dc + 1) := by omega
              rw [e1, e2]; exact hR
            · rw [isOne_flipV u (by omega) (by omega)]
              have e1 : n - 1 - (n - 1 - (r + dr) + 1) = r + (dr - 1) := by omega
              have e2 : c + dc - 1 + 1 = c + dc := by omega
              rw [e1, e2]; exact htop
          · rfl
      · by_cases h3 : dr = 3
        · exact Or.inl h3
        · right
          cases hbot : isOne u (r + (dr + 1)) (c + dc)
          · exfalso
            apply no_V_zeros hg (r + dr) (c + dc - 1) (by omega) (by omega)
            refine ⟨?_, ?_, ?_⟩
            · have e : c + dc - 1 = c + (dc - 1) := by omega
              rw [e]; exact hL
            · have e : c + dc - 1 + 2 = c + (dc + 1) := by omega
              rw [e]; exact hR
            · have e1 : r + dr + 1 = r + (dr + 1) := by omega
              have e2 : c + dc - 1 + 1 = c + dc := by omega
              rw [e1, e2]; exact hbot
          · rfl
    · intro hdr1 hT hB
      constructor
      · by_cases h0 : dc = 0
        · exact Or.inl h0
        · right
          cases hleft : isOne u (r + dr) (c + (dc - 1))
          · exfalso
            have hrot := good_rot90 hg
            apply no_V_zeros hrot (n - 1 - (c + dc)) (r + dr - 1) (by omega) (by omega)
            refine ⟨?_, ?_, ?_⟩
            · rw [isOne_rot90 u (by omega) (by omega)]
              have e1 : r + dr - 1 = r + (dr - 1) := by omega
              have e2 : n - 1 - (n - 1 - (c + dc)) = c + dc := by omega
              rw [e1, e2]; exact hT
            · rw [isOne_rot90 u (by omega) (by omega)]
              have e1 : r + dr - 1 + 2 = r + (dr + 1) := by omega
              have e2 : n - 1 - (n - 1 - (c + dc)) = c + dc := by omega
              rw [e1, e2]; exact hB
            · rw [isOne_rot90 u (by omega) (by omega)]
              have e1 : r + dr - 1 + 1 = r + dr := by omega
              have e2 : n - 1 - (n - 1 - (c + dc) + 1) = c + (dc - 1) := by omega
              rw [e1, e2]; exact hleft
          · rfl
      · by_cases h3 : dc = 3
        · exact Or.inl h3
        · right
          cases hright : isOne u (r + dr) (c + (dc + 1))
          · exfalso
            have hrot := good_flipV (good_rot90 hg)
            apply no_V_zeros hrot (c + dc) (r + dr - 1) (by omega) (by omega)
            refine ⟨?_, ?_, ?_⟩
            · rw [isOne_flipV _ (by omega) (by omega), isOne_rot90 u (by omega) (by omega)]
              have e1 : r + dr - 1 = r + (dr - 1) := by omega
              have e2 : n - 1 - (n - 1 - (c + dc)) = c + dc := by omega
              rw [e1, e2]; exact hT
            · rw [isOne_flipV _ (by omega) (by omega), isOne_rot90 u (by omega) (by omega)]
              have e1 : r + dr - 1 + 2 = r + (dr + 1) := by omega
              have e2 : n - 1 - (n - 1 - (c + dc)) = c + dc := by omega
              rw [e1, e2]; exact hB
            · rw [isOne_flipV _ (by omega) (by omega), isOne_rot90 u (by omega) (by omega)]
              have e1 : r + dr - 1 + 1 = r + dr := by omega
              have e2 : n - 1 - (n - 1 - (c + dc + 1)) = c + (dc + 1) := by omega
              rw [e1, e2]; exact hright
          · rfl
  have hb34_0 : [r0, r1, r2] ∉ bad34List := no_bad34_subgrid hn hg r c (by omega) hc
  have hb34_1 : [r1, r2, r3] ∉ bad34List := by
    have := no_bad34_subgrid hn hg (r + 1) c (by omega) hc
    have hm : subgrid u (r + 1) c 3 4 = [r1, r2, r3] := rfl
    rwa [hm] at this
  have hb43_0 : [r0 % 8, r1 % 8, r2 % 8, r3 % 8] ∉ bad43List := by
    have := no_bad43_subgrid hn hg r c hr (by omega)
    have hm : subgrid u r c 4 3 = [r0 % 8, r1 % 8, r2 % 8, r3 % 8] := by
      change [rowMask u r c 3, rowMask u (r + 1) c 3, rowMask u (r + 2) c 3, rowMask u (r + 3) c 3] =
        [r0 % 2 ^ 3, r1 % 2 ^ 3, r2 % 2 ^ 3, r3 % 2 ^ 3]
      rw [← rowMask_mod u r c 3, ← rowMask_mod u (r + 1) c 3,
        ← rowMask_mod u (r + 2) c 3, ← rowMask_mod u (r + 3) c 3]
    rwa [hm] at this
  have hb43_1 : [r0 / 2, r1 / 2, r2 / 2, r3 / 2] ∉ bad43List := by
    have := no_bad43_subgrid hn hg r (c + 1) hr (by omega)
    have hm : subgrid u r (c + 1) 4 3 = [r0 / 2, r1 / 2, r2 / 2, r3 / 2] := by
      change [rowMask u r (c + 1) 3, rowMask u (r + 1) (c + 1) 3,
        rowMask u (r + 2) (c + 1) 3, rowMask u (r + 3) (c + 1) 3] = _
      rw [← rowMask_div2 u r c 3, ← rowMask_div2 u (r + 1) c 3,
        ← rowMask_div2 u (r + 2) c 3, ← rowMask_div2 u (r + 3) c 3]
    rwa [hm] at this
  have hb44 : [r0, r1, r2, r3] ∉ bad44List := no_bad44_subgrid hn hg r c hr hc
  have hall : ([0, 1, 2, 3].all fun dr => [0, 1, 2, 3].all fun dc =>
      if cellAt [r0, r1, r2, r3] dr dc then
        (if dc == 1 || dc == 2 then
          if !cellAt [r0, r1, r2, r3] dr (dc - 1) && !cellAt [r0, r1, r2, r3] dr (dc + 1) then
            (dr == 0 || cellAt [r0, r1, r2, r3] (dr - 1) dc) && (dr == 3 || cellAt [r0, r1, r2, r3] (dr + 1) dc)
          else true
        else true) &&
        (if dr == 1 || dr == 2 then
          if !cellAt [r0, r1, r2, r3] (dr - 1) dc && !cellAt [r0, r1, r2, r3] (dr + 1) dc then
            (dc == 0 || cellAt [r0, r1, r2, r3] dr (dc - 1)) && (dc == 3 || cellAt [r0, r1, r2, r3] dr (dc + 1))
          else true
        else true)
      else true) = true := by
    simp only [List.all_eq_true]
    intro dr hdr dc hdc
    have hdr' : dr < 4 := by simp at hdr; omega
    have hdc' : dc < 4 := by simp at hdc; omega
    have hcell : ∀ a b, a < 4 → b < 4 → cellAt [r0, r1, r2, r3] a b = isOne u (r + a) (c + b) :=
      fun a b ha hb => by rw [← hsg]; exact cellAt_subgrid u r c 4 4 a b ha hb
    rw [hcell dr dc hdr' hdc']
    cases hval : isOne u (r + dr) (c + dc)
    · rfl
    · simp only [↓reduceIte, Bool.and_eq_true]
      have hV := hV_all dr dc hdr' hdc' hval
      constructor
      · split_ifs with hc12 hLR
        · simp only [Bool.or_eq_true, beq_iff_eq] at hc12
          simp only [Bool.not_eq_true'] at hLR
          rw [hcell dr (dc - 1) hdr' (by omega), hcell dr (dc + 1) hdr' (by omega)] at hLR
          have ⟨h1, h2⟩ := hV.1 hc12 hLR.1 hLR.2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          refine ⟨?_, ?_⟩
          · rcases h1 with rfl | h1
            · exact Or.inl rfl
            · right; rw [hcell (dr - 1) dc (by omega) hdc']; exact h1
          · by_cases h3 : dr = 3
            · exact Or.inl h3
            · rcases h2 with h3' | h2
              · exact absurd h3' h3
              · right; rw [hcell (dr + 1) dc (by omega) hdc']; exact h2
        · rfl
        · rfl
      · split_ifs with hr12 hTB
        · simp only [Bool.or_eq_true, beq_iff_eq] at hr12
          simp only [Bool.not_eq_true'] at hTB
          rw [hcell (dr - 1) dc (by omega) hdc', hcell (dr + 1) dc (by omega) hdc'] at hTB
          have ⟨h1, h2⟩ := hV.2 hr12 hTB.1 hTB.2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          refine ⟨?_, ?_⟩
          · rcases h1 with rfl | h1
            · exact Or.inl rfl
            · right; rw [hcell dr (dc - 1) hdr' (by omega)]; exact h1
          · by_cases h3 : dc = 3
            · exact Or.inl h3
            · rcases h2 with h3' | h2
              · exact absurd h3' h3
              · right; rw [hcell dr (dc + 1) hdr' (by omega)]; exact h2
        · rfl
        · rfl
  have hok : okBasic4 r0 r1 r2 r3 = true := by
    dsimp only [okBasic4]
    rw [hall]
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_eq_mem,
      decide_eq_false_iff_not, and_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hb34_0⟩, hb34_1⟩, hb43_0⟩, hb43_1⟩, hb44⟩⟩
    · simpa [r0, r1] using hrow_or 0 (by omega)
    · simpa [r1, r2] using hrow_or 1 (by omega)
    · simpa [r2, r3] using hrow_or 2 (by omega)
    · simpa [r0, r1] using hrow_22 0 (by omega)
    · simpa [r1, r2] using hrow_22 1 (by omega)
    · simpa [r2, r3] using hrow_22 2 (by omega)
  have hcomp := h_f4_complete
  simp only [checkF4Complete, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_true_eq] at hcomp
  have := hcomp r0 hm0 r1 hm1 r2 hm2 r3 hm3
  rw [hok] at this
  simp only [Bool.true_eq_false, false_or] at this
  exact this


lemma nat_eq_of_bitAt : ∀ (w x y : ℕ), x < 2 ^ w → y < 2 ^ w →
    (∀ k < w, bitAt x k = bitAt y k) → x = y
  | 0, x, y, hx, hy, _ => by omega
  | w + 1, x, y, hx, hy, hb => by
    have h0 : x % 2 = y % 2 := by
      have h := hb 0 (by omega)
      simp only [bitAt, pow_zero, Nat.div_one] at h
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> simp [h1, h2] at h ⊢
    have hdiv : x / 2 = y / 2 := by
      apply nat_eq_of_bitAt w (x / 2) (y / 2) (by rw [pow_succ'] at hx; omega) (by rw [pow_succ'] at hy; omega)
      intro k hk
      have h1 := hb (k + 1) (by omega)
      simpa only [bitAt, pow_succ', Nat.div_div_eq_div_mul] using h1
    omega

lemma subgrid_eq_iff {n : ℕ} (u : Grid n) (g : List ℕ)
    (hlen : g.length = n) (hlt : ∀ r < n, getN g r < 2 ^ n) :
    subgrid u 0 0 n n = g ↔ ∀ r < n, ∀ c < n, isOne u r c = cellAt g r c := by
  constructor
  · intro heq r hr c hc
    rw [← heq, cellAt_subgrid u 0 0 n n r c hr hc]; simp
  · intro hcell
    apply List.ext_getElem
    · simp [subgrid, hlen]
    · intro r hr1 hr2
      have hr : r < n := by simpa [subgrid] using hr1
      simp only [subgrid, List.getElem_map, List.getElem_range, zero_add]
      have hgr : g[r] = getN g r := by rw [getN_eq_getD]; simp [List.getD_eq_getElem?_getD, hr2]
      rw [hgr]
      apply nat_eq_of_bitAt n _ _ (rowMask_lt u r 0 n) (hlt r hr)
      intro c hc
      rw [bitAt_rowMask u r 0 n c hc, zero_add]
      exact hcell r hr c hc

lemma subgrid_shiftConst {n : ℕ} (k : Col) (u : Grid n) :
    subgrid (shiftConst k u) 0 0 n n = subgrid u 0 0 n n := by
  apply List.ext_getElem (by simp [subgrid])
  intro r hr1 _
  have hr : r < n := by simpa [subgrid] using hr1
  simp only [subgrid, List.getElem_map, List.getElem_range, zero_add]
  apply nat_eq_of_bitAt n _ _ (rowMask_lt _ _ _ _) (rowMask_lt _ _ _ _)
  intro c hc
  rw [bitAt_rowMask _ r 0 n c hc, bitAt_rowMask _ r 0 n c hc, zero_add]
  exact isOne_shiftConst k u hr hc

lemma subgrid_restrictGrid {m n : ℕ} (u : Grid m) (r0 c0 : ℕ) (hr : r0 + n ≤ m) (hc : c0 + n ≤ m) :
    subgrid (restrictGrid u r0 c0 hr hc) 0 0 n n = subgrid u r0 c0 n n := by
  apply List.ext_getElem (by simp [subgrid])
  intro r hr1 _
  have hr' : r < n := by simpa [subgrid] using hr1
  simp only [subgrid, List.getElem_map, List.getElem_range, zero_add]
  apply nat_eq_of_bitAt n _ _ (rowMask_lt _ _ _ _) (rowMask_lt _ _ _ _)
  intro c hc'
  rw [bitAt_rowMask _ r 0 n c hc', bitAt_rowMask _ (r0 + r) c0 n c hc', zero_add]
  exact isOne_restrictGrid u r0 c0 hr hc hr' hc'

lemma subgrid_5x5_mem_F55 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 5 ≤ n → c + 5 ≤ n → subgrid u r c 5 5 ∈ F55 :=
  subgrid_joinV (by omega) j55 (subgrid_joinH (by omega) j45 (subgrid_4x4_mem_F4 hn hg))

lemma subgrid_6x6_mem_F66 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 6 ≤ n → c + 6 ≤ n → subgrid u r c 6 6 ∈ F66 :=
  subgrid_joinV (by omega) j66 (subgrid_joinH (by omega) j56 (subgrid_5x5_mem_F55 hn hg))

lemma subgrid_7x7_mem_F77 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 7 ≤ n → c + 7 ≤ n → subgrid u r c 7 7 ∈ F77 :=
  subgrid_joinV (by omega) j77 (subgrid_joinH (by omega) j67 (subgrid_6x6_mem_F66 hn hg))

lemma subgrid_8x8_mem_F88 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 8 ≤ n → c + 8 ≤ n → subgrid u r c 8 8 ∈ F88 :=
  subgrid_joinV (by omega) j88 (subgrid_joinH (by omega) j78 (subgrid_7x7_mem_F77 hn hg))

/-!
## Part 5: C4 / S5 / Trie4 DP engine, Bucket3 + checkCidDist verifier, and D4 orbit sum
-/

inductive C4 where | c0 | c1 | c2 | c3
deriving DecidableEq

instance : Fintype C4 where
  elems := {.c0, .c1, .c2, .c3}
  complete := fun x => by cases x <;> simp

def toC4 (x : Col) : C4 :=
  match x.val with
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | _ => .c3

def fromC4 : C4 → Col
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

lemma toC4_fromC4 (c : C4) : toC4 (fromC4 c) = c := by cases c <;> rfl
lemma fromC4_toC4 (x : Col) : fromC4 (toC4 x) = x := by revert x; decide

inductive S5 where | s0 | s1 | s2 | s3 | s4 | s5
deriving DecidableEq

def valS5 : S5 → ℕ
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4 | .s5 => 5

def addS5 : S5 → C4 → C4 → S5
  | .s5, _, _ => .s5
  | .s0, .c0, .c0 | .s0, .c1, .c1 | .s0, .c2, .c2 | .s0, .c3, .c3 => .s0
  | .s0, .c1, .c0 | .s0, .c2, .c1 | .s0, .c3, .c2 | .s0, .c0, .c3 => .s1
  | .s0, .c2, .c0 | .s0, .c3, .c1 | .s0, .c0, .c2 | .s0, .c1, .c3 => .s2
  | .s0, _, _ => .s3
  | .s1, .c0, .c0 | .s1, .c1, .c1 | .s1, .c2, .c2 | .s1, .c3, .c3 => .s1
  | .s1, .c1, .c0 | .s1, .c2, .c1 | .s1, .c3, .c2 | .s1, .c0, .c3 => .s2
  | .s1, .c2, .c0 | .s1, .c3, .c1 | .s1, .c0, .c2 | .s1, .c1, .c3 => .s3
  | .s1, _, _ => .s4
  | .s2, .c0, .c0 | .s2, .c1, .c1 | .s2, .c2, .c2 | .s2, .c3, .c3 => .s2
  | .s2, .c1, .c0 | .s2, .c2, .c1 | .s2, .c3, .c2 | .s2, .c0, .c3 => .s3
  | .s2, .c2, .c0 | .s2, .c3, .c1 | .s2, .c0, .c2 | .s2, .c1, .c3 => .s4
  | .s2, _, _ => .s5
  | .s3, .c0, .c0 | .s3, .c1, .c1 | .s3, .c2, .c2 | .s3, .c3, .c3 => .s3
  | .s3, .c1, .c0 | .s3, .c2, .c1 | .s3, .c3, .c2 | .s3, .c0, .c3 => .s4
  | .s3, _, _ => .s5
  | .s4, .c0, .c0 | .s4, .c1, .c1 | .s4, .c2, .c2 | .s4, .c3, .c3 => .s4
  | .s4, _, _ => .s5

def isS4 : S5 → Bool | .s4 => true | _ => false
def ok4C (a b c d : C4) : Bool :=
  isS4 (addS5 (addS5 (addS5 (addS5 .s0 a b) b c) c d) d a)
def ok6C (a b c d e f : C4) : Bool :=
  isS4 (addS5 (addS5 (addS5 (addS5 (addS5 (addS5 .s0 a b) b c) c d) d e) e f) f a)
def neC : C4 → C4 → Bool
  | .c0, .c0 => false | .c1, .c1 => false | .c2, .c2 => false | .c3, .c3 => false
  | _, _ => true

lemma valS5_addS5 (s : S5) (a b : C4) :
    valS5 (addS5 s a b) = min 5 (valS5 s + (fromC4 a - fromC4 b).val) := by
  cases s <;> cases a <;> cases b <;> rfl

lemma isS4_iff (s : S5) : isS4 s = true ↔ valS5 s = 4 := by
  cases s <;> simp [isS4, valS5]

lemma neC_iff (a b : C4) : neC a b = true ↔ fromC4 a ≠ fromC4 b := by
  cases a <;> cases b <;> decide

lemma ok4C_iff (a b c d : C4) :
    ok4C a b c d = true ↔ perim4 (fromC4 a) (fromC4 b) (fromC4 c) (fromC4 d) = 4 := by
  unfold ok4C perim4
  rw [isS4_iff, valS5_addS5, valS5_addS5, valS5_addS5, valS5_addS5]
  simp only [valS5, zero_add]; omega

lemma ok6C_iff (a b c d e f : C4) :
    ok6C a b c d e f = true ↔
      (fromC4 a - fromC4 b).val + (fromC4 b - fromC4 c).val + (fromC4 c - fromC4 d).val +
      (fromC4 d - fromC4 e).val + (fromC4 e - fromC4 f).val + (fromC4 f - fromC4 a).val = 4 := by
  unfold ok6C
  rw [isS4_iff, valS5_addS5, valS5_addS5, valS5_addS5, valS5_addS5, valS5_addS5, valS5_addS5]
  simp only [valS5, zero_add]; omega

def getC : List C4 → ℕ → C4 → C4
  | [], _, v => v
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, v => getC xs n v

lemma getC_eq_getElem {l : List C4} {i : ℕ} (hi : i < l.length) (v : C4) :
    getC l i v = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

lemma getC_of_ge {l : List C4} {i : ℕ} (hi : l.length ≤ i) (v : C4) :
    getC l i v = v := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (by simpa using hi)

def allNe (st : List C4) (v : C4) : List (ℕ × ℕ) → Bool
  | [] => true
  | (a, b) :: t => if neC (getC st a v) (getC st b v) then allNe st v t else false

def allF (st : List C4) (v : C4) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a, b, c, d) :: t =>
    if ok4C (getC st a v) (getC st b v) (getC st c v) (getC st d v) then allF st v t else false

def allW (st : List C4) (v : C4) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a, b, c, d, e, f) :: t =>
    if ok6C (getC st a v) (getC st b v) (getC st c v) (getC st d v) (getC st e v) (getC st f v)
    then allW st v t else false

def mapGet (st : List C4) (v : C4) : List ℕ → List C4
  | [] => []
  | i :: t => getC st i v :: mapGet st v t

lemma allNe_iff (st : List C4) (v : C4) (l : List (ℕ × ℕ)) :
    allNe st v l = true ↔ ∀ p ∈ l, neC (getC st p.1 v) (getC st p.2 v) = true := by
  induction l with
  | nil => simp [allNe]
  | cons p t ih =>
    simp only [allNe, List.mem_cons, forall_eq_or_imp]
    cases neC (getC st p.1 v) (getC st p.2 v) <;> simp [ih]

lemma allF_iff (st : List C4) (v : C4) (l : List (ℕ × ℕ × ℕ × ℕ)) :
    allF st v l = true ↔
      ∀ q ∈ l, ok4C (getC st q.1 v) (getC st q.2.1 v) (getC st q.2.2.1 v) (getC st q.2.2.2 v) = true := by
  induction l with
  | nil => simp [allF]
  | cons q t ih =>
    simp only [allF, List.mem_cons, forall_eq_or_imp]
    cases ok4C (getC st q.1 v) (getC st q.2.1 v) (getC st q.2.2.1 v) (getC st q.2.2.2 v) <;> simp [ih]

lemma allW_iff (st : List C4) (v : C4) (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    allW st v l = true ↔
      ∀ w ∈ l, ok6C (getC st w.1 v) (getC st w.2.1 v) (getC st w.2.2.1 v)
        (getC st w.2.2.2.1 v) (getC st w.2.2.2.2.1 v) (getC st w.2.2.2.2.2 v) = true := by
  induction l with
  | nil => simp [allW]
  | cons w t ih =>
    simp only [allW, List.mem_cons, forall_eq_or_imp]
    cases ok6C (getC st w.1 v) (getC st w.2.1 v) (getC st w.2.2.1 v)
      (getC st w.2.2.2.1 v) (getC st w.2.2.2.2.1 v) (getC st w.2.2.2.2.2 v) <;> simp [ih]

lemma mapGet_eq_map (st : List C4) (v : C4) (l : List ℕ) :
    mapGet st v l = l.map (fun i => getC st i v) := by
  induction l with
  | nil => rfl
  | cons i t ih => simp [mapGet, ih]

inductive Trie4 where
  | empty : Trie4
  | leaf (c : ℕ) : Trie4
  | node (t0 t1 t2 t3 : Trie4) : Trie4

def triePut : List C4 → ℕ → Trie4
  | [], c => .leaf c
  | .c0 :: rest, c => .node (triePut rest c) .empty .empty .empty
  | .c1 :: rest, c => .node .empty (triePut rest c) .empty .empty
  | .c2 :: rest, c => .node .empty .empty (triePut rest c) .empty
  | .c3 :: rest, c => .node .empty .empty .empty (triePut rest c)

def trieMerge : Trie4 → Trie4 → Trie4
  | .empty, t => t
  | t, .empty => t
  | .leaf c1, .leaf c2 =>
    match c1 + c2 with
    | 0 => .leaf 0
    | s + 1 => .leaf (s + 1)
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    .node (trieMerge a0 b0) (trieMerge a1 b1) (trieMerge a2 b2) (trieMerge a3 b3)
  | t, _ => t

def trieSum : Trie4 → ℕ
  | .empty => 0
  | .leaf c => c
  | .node t0 t1 t2 t3 =>
    match trieSum t0 + trieSum t1 + trieSum t2 + trieSum t3 with
    | 0 => 0
    | s + 1 => s + 1

def wfTrie : Trie4 → ℕ → Prop
  | .empty, _ => True
  | .leaf _, d => d = 0
  | .node t0 t1 t2 t3, d => ∃ d', d = d' + 1 ∧ wfTrie t0 d' ∧ wfTrie t1 d' ∧ wfTrie t2 d' ∧ wfTrie t3 d'

def trieGet : Trie4 → List C4 → ℕ
  | .empty, _ => 0
  | .leaf c, [] => c
  | .node t0 _ _ _, .c0 :: xs => trieGet t0 xs
  | .node _ t1 _ _, .c1 :: xs => trieGet t1 xs
  | .node _ _ t2 _, .c2 :: xs => trieGet t2 xs
  | .node _ _ _ t3, .c3 :: xs => trieGet t3 xs
  | _, _ => 0

lemma wfTrie_triePut (ks : List C4) (c : ℕ) : wfTrie (triePut ks c) ks.length := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    cases k <;> exact ⟨rest.length, rfl, by first | exact ih | trivial,
      by first | exact ih | trivial, by first | exact ih | trivial, by first | exact ih | trivial⟩

lemma trieGet_triePut (ks : List C4) (c : ℕ) :
    ∀ qs : List C4, qs.length = ks.length →
      trieGet (triePut ks c) qs = if qs = ks then c else 0 := by
  induction ks with
  | nil =>
    intro qs hlen
    cases qs with
    | nil => simp [triePut, trieGet]
    | cons _ _ => simp at hlen
  | cons k rest ih =>
    intro qs hlen
    cases qs with
    | nil => simp at hlen
    | cons q qrest =>
      have hlen' : qrest.length = rest.length := by simpa using hlen
      cases k <;> cases q <;> simp [triePut, trieGet, ih qrest hlen']

lemma wfTrie_trieMerge : ∀ {t1 t2 : Trie4} {d : ℕ}, wfTrie t1 d → wfTrie t2 d → wfTrie (trieMerge t1 t2) d
  | .empty, _, _, _, h2 => by simpa [trieMerge] using h2
  | .leaf _, .empty, _, h1, _ => by simpa [trieMerge] using h1
  | .node _ _ _ _, .empty, _, h1, _ => by simpa [trieMerge] using h1
  | .leaf c1, .leaf c2, _, h1, _ => by
    subst h1; simp only [trieMerge]; split <;> rfl
  | .leaf _, .node _ _ _ _, _, h1, ⟨_, hd, _⟩ => by rw [h1] at hd; omega
  | .node _ _ _ _, .leaf _, _, ⟨_, hd, _⟩, h2 => by rw [h2] at hd; omega
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3, _, ⟨d1, hd1, ha0, ha1, ha2, ha3⟩, ⟨d2, hd2, hb0, hb1, hb2, hb3⟩ => by
    have hdeq : d1 = d2 := by omega
    subst hdeq
    exact ⟨d1, hd1, wfTrie_trieMerge ha0 hb0, wfTrie_trieMerge ha1 hb1,
      wfTrie_trieMerge ha2 hb2, wfTrie_trieMerge ha3 hb3⟩

lemma trieGet_trieMerge : ∀ {t1 t2 : Trie4} {d : ℕ}, wfTrie t1 d → wfTrie t2 d →
    ∀ qs : List C4, qs.length = d →
      trieGet (trieMerge t1 t2) qs = trieGet t1 qs + trieGet t2 qs
  | .empty, _, _, _, _, qs, _ => by simp [trieMerge, trieGet]
  | .leaf _, .empty, _, _, _, qs, _ => by simp [trieMerge, trieGet]
  | .node _ _ _ _, .empty, _, _, _, qs, _ => by simp [trieMerge, trieGet]
  | .leaf c1, .leaf c2, _, h1, _, qs, hlen => by
    subst h1
    cases qs with
    | nil => simp only [trieMerge]; split <;> simp [trieGet] <;> omega
    | cons _ _ => simp at hlen
  | .leaf _, .node _ _ _ _, _, h1, ⟨_, hd, _⟩, _, _ => by rw [h1] at hd; omega
  | .node _ _ _ _, .leaf _, _, ⟨_, hd, _⟩, h2, _, _ => by rw [h2] at hd; omega
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3, _, ⟨d1, hd1, ha0, ha1, ha2, ha3⟩,
      ⟨d2, hd2, hb0, hb1, hb2, hb3⟩, qs, hlen => by
    have hdeq : d1 = d2 := by omega
    subst hdeq
    cases qs with
    | nil => simp at hlen; omega
    | cons q qrest =>
      have hlen' : qrest.length = d1 := by simp at hlen; omega
      cases q
      · exact trieGet_trieMerge ha0 hb0 qrest hlen'
      · exact trieGet_trieMerge ha1 hb1 qrest hlen'
      · exact trieGet_trieMerge ha2 hb2 qrest hlen'
      · exact trieGet_trieMerge ha3 hb3 qrest hlen'

lemma sum_fin_cons {d : ℕ} (F : (Fin (d + 1) → C4) → ℕ) :
    (∑ st : Fin (d + 1) → C4, F st) =
      ∑ c : C4, ∑ st' : Fin d → C4, F (Fin.cons c st') := by
  rw [← Fintype.sum_prod_type']
  symm
  let e : C4 × (Fin d → C4) ≃ (Fin (d + 1) → C4) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, fun i => f i.succ)
      left_inv := fun ⟨c, st'⟩ => Prod.ext (by simp [Fin.cons]) (funext fun i => by simp [Fin.cons])
      right_inv := fun f => by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma sum_c4 (F : C4 → ℕ) : (∑ v : C4, F v) = F .c0 + F .c1 + F .c2 + F .c3 := by
  have h : (Finset.univ : Finset C4) = {.c0, .c1, .c2, .c3} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

lemma trieSum_eq_sum : ∀ {t : Trie4} {d : ℕ}, wfTrie t d →
    trieSum t = ∑ st : Fin d → C4, trieGet t (List.ofFn st)
  | .empty, _, _ => by simp [trieSum, trieGet]
  | .leaf c, _, hd => by
    subst hd
    rw [Fintype.sum_unique (f := fun st : Fin 0 → C4 => trieGet (.leaf c) (List.ofFn st))]
    rfl
  | .node t0 t1 t2 t3, _, ⟨d', hd, h0, h1, h2, h3⟩ => by
    subst hd
    rw [sum_fin_cons, sum_c4]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, trieGet]
    rw [← trieSum_eq_sum h0, ← trieSum_eq_sum h1, ← trieSum_eq_sum h2, ← trieSum_eq_sum h3]
    simp only [trieSum]
    split <;> omega

structure StepSpec where
  nes : List (ℕ × ℕ)
  fs : List (ℕ × ℕ × ℕ × ℕ)
  ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  keep : List ℕ

def checkStep (s : StepSpec) (st : List C4) (v : C4) : Bool :=
  if allNe st v s.nes then
    if allF st v s.fs then allW st v s.ws else false
  else false

lemma checkStep_iff (s : StepSpec) (st : List C4) (v : C4) :
    checkStep s st v = true ↔ allNe st v s.nes = true ∧ allF st v s.fs = true ∧ allW st v s.ws = true := by
  unfold checkStep
  cases allNe st v s.nes <;> cases allF st v s.fs <;> cases allW st v s.ws <;> simp

def expandOne (s : StepSpec) (st : List C4) (cnt : ℕ) : Trie4 :=
  let t0 := if checkStep s st .c0 then triePut (mapGet st .c0 s.keep) cnt else .empty
  let t1 := if checkStep s st .c1 then triePut (mapGet st .c1 s.keep) cnt else .empty
  let t2 := if checkStep s st .c2 then triePut (mapGet st .c2 s.keep) cnt else .empty
  let t3 := if checkStep s st .c3 then triePut (mapGet st .c3 s.keep) cnt else .empty
  trieMerge (trieMerge t0 t1) (trieMerge t2 t3)

def runStepAux (s : StepSpec) (revSt : List C4) : Trie4 → Trie4
  | .empty => .empty
  | .leaf cnt => expandOne s revSt cnt
  | .node t0 t1 t2 t3 =>
    trieMerge (trieMerge (runStepAux s (.c0 :: revSt) t0) (runStepAux s (.c1 :: revSt) t1))
              (trieMerge (runStepAux s (.c2 :: revSt) t2) (runStepAux s (.c3 :: revSt) t3))

def runPlan : List StepSpec → Trie4 → ℕ
  | [], dp => trieSum dp
  | s :: ss, dp => runPlan ss (runStepAux s [] dp)

lemma wfTrie_expandOne (s : StepSpec) (st : List C4) (cnt : ℕ) :
    wfTrie (expandOne s st cnt) s.keep.length := by
  have h1 : ∀ v : C4, wfTrie
      (if checkStep s st v then triePut (mapGet st v s.keep) cnt else .empty) s.keep.length := by
    intro v; split_ifs
    · have hlen : (mapGet st v s.keep).length = s.keep.length := by rw [mapGet_eq_map, List.length_map]
      rw [← hlen]; exact wfTrie_triePut _ _
    · trivial
  exact wfTrie_trieMerge (wfTrie_trieMerge (h1 .c0) (h1 .c1)) (wfTrie_trieMerge (h1 .c2) (h1 .c3))

lemma trieGet_expandOne (s : StepSpec) (st : List C4) (cnt : ℕ)
    (qs : List C4) (hqs : qs.length = s.keep.length) :
    trieGet (expandOne s st cnt) qs =
      cnt * ∑ v : C4, if checkStep s st v = true ∧ mapGet st v s.keep = qs then 1 else 0 := by
  have h1 : ∀ v : C4, wfTrie
      (if checkStep s st v then triePut (mapGet st v s.keep) cnt else .empty) s.keep.length := by
    intro v; split_ifs
    · have hlen : (mapGet st v s.keep).length = s.keep.length := by rw [mapGet_eq_map, List.length_map]
      rw [← hlen]; exact wfTrie_triePut _ _
    · trivial
  have hg : ∀ v : C4,
      trieGet (if checkStep s st v then triePut (mapGet st v s.keep) cnt else .empty) qs =
      if checkStep s st v = true ∧ mapGet st v s.keep = qs then cnt else 0 := by
    intro v
    by_cases hc : checkStep s st v = true
    · simp only [hc, ↓reduceIte, true_and]
      have hlen : qs.length = (mapGet st v s.keep).length := by rw [mapGet_eq_map, List.length_map, hqs]
      rw [trieGet_triePut _ _ qs hlen]
      by_cases heq : qs = mapGet st v s.keep
      · simp [heq]
      · simp [heq, Ne.symm heq]
    · simp [hc, trieGet]
  unfold expandOne
  rw [trieGet_trieMerge (wfTrie_trieMerge (h1 .c0) (h1 .c1)) (wfTrie_trieMerge (h1 .c2) (h1 .c3)) qs hqs]
  rw [trieGet_trieMerge (h1 .c0) (h1 .c1) qs hqs, trieGet_trieMerge (h1 .c2) (h1 .c3) qs hqs]
  rw [hg .c0, hg .c1, hg .c2, hg .c3, sum_c4]
  split_ifs <;> ring

lemma wfTrie_runStepAux (s : StepSpec) :
    ∀ {t : Trie4} {d : ℕ}, wfTrie t d → ∀ revSt : List C4, wfTrie (runStepAux s revSt t) s.keep.length
  | .empty, _, _, _ => trivial
  | .leaf cnt, _, hd, revSt => by subst hd; exact wfTrie_expandOne s revSt cnt
  | .node t0 t1 t2 t3, _, ⟨_, _, h0, h1, h2, h3⟩, revSt =>
    wfTrie_trieMerge
      (wfTrie_trieMerge (wfTrie_runStepAux s h0 _) (wfTrie_runStepAux s h1 _))
      (wfTrie_trieMerge (wfTrie_runStepAux s h2 _) (wfTrie_runStepAux s h3 _))

lemma trieGet_runStepAux (s : StepSpec) :
    ∀ {t : Trie4} {d : ℕ}, wfTrie t d → ∀ (revSt qs : List C4), qs.length = s.keep.length →
      trieGet (runStepAux s revSt t) qs =
        ∑ st : Fin d → C4,
          trieGet t (List.ofFn st) *
            ∑ v : C4, if checkStep s ((List.ofFn st).reverse ++ revSt) v = true ∧
              mapGet ((List.ofFn st).reverse ++ revSt) v s.keep = qs then 1 else 0
  | .empty, _, _, _, _, _ => by simp [runStepAux, trieGet]
  | .leaf cnt, _, hd, revSt, qs, hqs => by
    subst hd
    simp only [runStepAux]
    rw [trieGet_expandOne s revSt cnt qs hqs]
    rw [Fintype.sum_unique (f := fun st : Fin 0 → C4 =>
      trieGet (.leaf cnt) (List.ofFn st) *
        ∑ v : C4, if checkStep s ((List.ofFn st).reverse ++ revSt) v = true ∧
          mapGet ((List.ofFn st).reverse ++ revSt) v s.keep = qs then 1 else 0)]
    simp [trieGet]
  | .node t0 t1 t2 t3, _, ⟨d', hd, h0, h1, h2, h3⟩, revSt, qs, hqs => by
    subst hd
    simp only [runStepAux]
    have w0 := wfTrie_runStepAux s h0 (.c0 :: revSt)
    have w1 := wfTrie_runStepAux s h1 (.c1 :: revSt)
    have w2 := wfTrie_runStepAux s h2 (.c2 :: revSt)
    have w3 := wfTrie_runStepAux s h3 (.c3 :: revSt)
    rw [trieGet_trieMerge (wfTrie_trieMerge w0 w1) (wfTrie_trieMerge w2 w3) qs hqs]
    rw [trieGet_trieMerge w0 w1 qs hqs, trieGet_trieMerge w2 w3 qs hqs]
    rw [trieGet_runStepAux s h0 _ qs hqs, trieGet_runStepAux s h1 _ qs hqs,
        trieGet_runStepAux s h2 _ qs hqs, trieGet_runStepAux s h3 _ qs hqs]
    rw [sum_fin_cons, sum_c4]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.reverse_cons, List.append_assoc, List.singleton_append, trieGet]
    ring

def decPos (prevRev : List ℕ) (k pos : ℕ) : ℕ :=
  if Nat.blt pos prevRev.length then getN prevRev pos else k

def collectDecoded (k : ℕ) (act : List ℕ) : List StepSpec →
    List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => ([], [], [])
  | s :: ss =>
    let prevRev := act.reverse
    let d := decPos prevRev k
    let nes1 := s.nes.map fun p => (d p.1, d p.2)
    let fs1 := s.fs.map fun q => (d q.1, d q.2.1, d q.2.2.1, d q.2.2.2)
    let ws1 := s.ws.map fun w => (d w.1, d w.2.1, d w.2.2.1, d w.2.2.2.1, d w.2.2.2.2.1, d w.2.2.2.2.2)
    let act' := s.keep.map d
    let (nesR, fsR, wsR) := collectDecoded (k + 1) act' ss
    (nes1 ++ nesR, fs1 ++ fsR, ws1 ++ wsR)

def evalAt {m : ℕ} (f : Fin m → C4) (i : ℕ) : C4 :=
  if h : i < m then f ⟨i, h⟩ else C4.c0

lemma evalAt_snoc_lt {k : ℕ} (f : Fin k → C4) (v : C4) {i : ℕ} (hi : i < k) :
    evalAt (Fin.snoc f v) i = evalAt f i := by
  simp [evalAt, hi, show i < k + 1 by omega, Fin.snoc]

lemma evalAt_snoc_eq {k : ℕ} (f : Fin k → C4) (v : C4) :
    evalAt (Fin.snoc f v) k = v := by
  simp [evalAt, Fin.snoc]

lemma getC_act_eq {k : ℕ} (act : List ℕ) (hact : ∀ x ∈ act, x < k)
    (f : Fin k → C4) (v : C4) (pos : ℕ) :
    getC (act.map (evalAt f)).reverse pos v = evalAt (Fin.snoc f v) (decPos act.reverse k pos) := by
  unfold decPos
  rw [nat_blt_eq_decide, getN_eq_getD, ← List.map_reverse]
  by_cases hp : pos < act.reverse.length
  · simp only [hp, decide_true, ↓reduceIte]
    have hp' : pos < (act.reverse.map (evalAt f)).length := by simp only [List.length_map]; exact hp
    rw [getC_eq_getElem hp' v, List.getElem_map]
    have hxmem : act.reverse[pos] ∈ act := List.mem_reverse.mp (List.getElem_mem hp)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact (evalAt_snoc_lt f v (hact _ hxmem)).symm
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hp' : (act.reverse.map (evalAt f)).length ≤ pos := by simp only [List.length_map]; omega
    rw [getC_of_ge hp' v, evalAt_snoc_eq]

def Passes {m : ℕ} (nes : List (ℕ × ℕ)) (fs : List (ℕ × ℕ × ℕ × ℕ))
    (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (f : Fin m → C4) : Prop :=
  (∀ p ∈ nes, neC (evalAt f p.1) (evalAt f p.2) = true) ∧
  (∀ q ∈ fs, ok4C (evalAt f q.1) (evalAt f q.2.1) (evalAt f q.2.2.1) (evalAt f q.2.2.2) = true) ∧
  (∀ w ∈ ws, ok6C (evalAt f w.1) (evalAt f w.2.1) (evalAt f w.2.2.1)
    (evalAt f w.2.2.2.1) (evalAt f w.2.2.2.2.1) (evalAt f w.2.2.2.2.2) = true)

lemma decPos_lt {k : ℕ} {act : List ℕ} (hact : ∀ x ∈ act, x < k) (pos : ℕ) :
    decPos act.reverse k pos < k + 1 := by
  unfold decPos
  rw [nat_blt_eq_decide, getN_eq_getD]
  by_cases hp : pos < act.reverse.length
  · simp only [hp, decide_true, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    have := hact _ (List.mem_reverse.mp (List.getElem_mem hp)); omega
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

lemma passes_snoc {k : ℕ} {nes : List (ℕ × ℕ)} {fs : List (ℕ × ℕ × ℕ × ℕ)}
    {ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hnes : ∀ p ∈ nes, p.1 < k ∧ p.2 < k)
    (hfs : ∀ q ∈ fs, q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k)
    (hws : ∀ w ∈ ws, w.1 < k ∧ w.2.1 < k ∧ w.2.2.1 < k ∧ w.2.2.2.1 < k ∧ w.2.2.2.2.1 < k ∧ w.2.2.2.2.2 < k)
    (f : Fin k → C4) (v : C4) :
    Passes nes fs ws (Fin.snoc f v) ↔ Passes nes fs ws f := by
  refine ⟨fun ⟨hn, hf, hw0⟩ => ⟨?_, ?_, ?_⟩, fun ⟨hn, hf, hw0⟩ => ⟨?_, ?_, ?_⟩⟩
  · intro p hp; have ⟨h1, h2⟩ := hnes p hp; have := hn p hp
    rwa [evalAt_snoc_lt f v h1, evalAt_snoc_lt f v h2] at this
  · intro q hq; have ⟨h1, h2, h3, h4⟩ := hfs q hq; have := hf q hq
    rwa [evalAt_snoc_lt f v h1, evalAt_snoc_lt f v h2, evalAt_snoc_lt f v h3, evalAt_snoc_lt f v h4] at this
  · intro w hwm; have ⟨h1, h2, h3, h4, h5, h6⟩ := hws w hwm; have := hw0 w hwm
    rwa [evalAt_snoc_lt f v h1, evalAt_snoc_lt f v h2, evalAt_snoc_lt f v h3,
      evalAt_snoc_lt f v h4, evalAt_snoc_lt f v h5, evalAt_snoc_lt f v h6] at this
  · intro p hp; have ⟨h1, h2⟩ := hnes p hp
    rw [evalAt_snoc_lt f v h1, evalAt_snoc_lt f v h2]; exact hn p hp
  · intro q hq; have ⟨h1, h2, h3, h4⟩ := hfs q hq
    rw [evalAt_snoc_lt f v h1, evalAt_snoc_lt f v h2, evalAt_snoc_lt f v h3, evalAt_snoc_lt f v h4]
    exact hf q hq
  · intro w hwm; have ⟨h1, h2, h3, h4, h5, h6⟩ := hws w hwm
    rw [evalAt_snoc_lt f v h1, evalAt_snoc_lt f v h2, evalAt_snoc_lt f v h3,
      evalAt_snoc_lt f v h4, evalAt_snoc_lt f v h5, evalAt_snoc_lt f v h6]
    exact hw0 w hwm

lemma sum_fin_snoc {k : ℕ} (F : (Fin (k + 1) → C4) → ℕ) :
    (∑ f : Fin (k + 1) → C4, F f) = ∑ f : Fin k → C4, ∑ v : C4, F (Fin.snoc f v) := by
  rw [← Fintype.sum_prod_type']
  symm
  let e : (Fin k → C4) × C4 ≃ (Fin (k + 1) → C4) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun f => (Fin.init f, f (Fin.last k))
      left_inv := fun ⟨f, v⟩ => Prod.ext (funext fun i => by simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])
      right_inv := fun f => by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init, Fin.snoc] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma runPlan_ind :
    ∀ (steps : List StepSpec) (k : ℕ) (_hk : 1 ≤ k) (act : List ℕ) (_hact : ∀ x ∈ act, x < k)
      (dp : Trie4) (_hwf : wfTrie dp act.length)
      (nes0 : List (ℕ × ℕ)) (fs0 : List (ℕ × ℕ × ℕ × ℕ)) (ws0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
      (_hnes0 : ∀ p ∈ nes0, p.1 < k ∧ p.2 < k)
      (_hfs0 : ∀ q ∈ fs0, q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k)
      (_hws0 : ∀ w ∈ ws0, w.1 < k ∧ w.2.1 < k ∧ w.2.2.1 < k ∧ w.2.2.2.1 < k ∧ w.2.2.2.2.1 < k ∧ w.2.2.2.2.2 < k)
      (_hinv : ∀ qs : List C4, qs.length = act.length →
        trieGet dp qs = (Finset.univ.filter fun f : Fin k → C4 =>
          evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧ act.map (evalAt f) = qs).card),
      let dec := collectDecoded k act steps
      runPlan steps dp = (Finset.univ.filter fun f : Fin (k + steps.length) → C4 =>
        evalAt f 0 = C4.c0 ∧ Passes (nes0 ++ dec.1) (fs0 ++ dec.2.1) (ws0 ++ dec.2.2) f).card
  | [], k, hk, act, _, dp, hwf, nes0, fs0, ws0, _, _, _, hinv => by
    dsimp only [runPlan, collectDecoded]
    simp only [List.length_nil, List.append_nil]
    rw [trieSum_eq_sum hwf]
    have hsum : (∑ st : Fin act.length → C4, trieGet dp (List.ofFn st)) =
        ∑ st : Fin act.length → C4, (Finset.univ.filter fun f : Fin k → C4 =>
          evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧ act.map (evalAt f) = List.ofFn st).card := by
      refine Finset.sum_congr rfl fun st _ => hinv (List.ofFn st) (List.length_ofFn)
    rw [hsum]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hp : evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f
    · simp only [hp, true_and, ↓reduceIte]
      have hlen : (act.map (evalAt f)).length = act.length := List.length_map _
      let st0 : Fin act.length → C4 := fun i => (act.map (evalAt f))[i.val]'(by omega)
      have hst0 : List.ofFn st0 = act.map (evalAt f) := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 _; simp [st0]
      have huniq : ∀ st : Fin act.length → C4, act.map (evalAt f) = List.ofFn st ↔ st = st0 := by
        intro st
        constructor
        · intro heq; funext i
          have h1 := congrArg (fun l => l[i.val]?) heq
          simp only [List.getElem?_eq_getElem (show i.val < (act.map (evalAt f)).length by omega),
            List.getElem?_eq_getElem (show i.val < (List.ofFn st).length by simp),
            List.getElem_ofFn, Option.some.injEq] at h1
          exact h1.symm
        · intro heq; subst heq; exact hst0.symm
      simp [huniq]
    · have hnot : ∀ x : Fin act.length → C4,
          ¬(evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧ act.map (evalAt f) = List.ofFn x) :=
        fun x h => hp ⟨h.1, h.2.1⟩
      simp [hp, hnot]
  | s :: ss, k, hk, act, hact, dp, hwf, nes0, fs0, ws0, hnes0, hfs0, hws0, hinv => by
    dsimp only [runPlan, collectDecoded]
    let d := decPos act.reverse k
    let nes1 := s.nes.map fun p => (d p.1, d p.2)
    let fs1 := s.fs.map fun q => (d q.1, d q.2.1, d q.2.2.1, d q.2.2.2)
    let ws1 := s.ws.map fun w => (d w.1, d w.2.1, d w.2.2.1, d w.2.2.2.1, d w.2.2.2.2.1, d w.2.2.2.2.2)
    let act' := s.keep.map d
    have hact' : ∀ x ∈ act', x < k + 1 := by
      intro x hx; simp only [act', List.mem_map] at hx; rcases hx with ⟨pos, _, rfl⟩; exact decPos_lt hact pos
    have hwf' : wfTrie (runStepAux s [] dp) act'.length := by
      have hlen : act'.length = s.keep.length := List.length_map _
      rw [hlen]; exact wfTrie_runStepAux s hwf []
    have hnes01 : ∀ p ∈ nes0 ++ nes1, p.1 < k + 1 ∧ p.2 < k + 1 := by
      intro p hp; rcases List.mem_append.mp hp with hp | hp
      · have := hnes0 p hp; omega
      · simp only [nes1, List.mem_map] at hp; rcases hp with ⟨q, _, rfl⟩
        exact ⟨decPos_lt hact q.1, decPos_lt hact q.2⟩
    have hfs01 : ∀ q ∈ fs0 ++ fs1, q.1 < k + 1 ∧ q.2.1 < k + 1 ∧ q.2.2.1 < k + 1 ∧ q.2.2.2 < k + 1 := by
      intro q hq; rcases List.mem_append.mp hq with hq | hq
      · have := hfs0 q hq; omega
      · simp only [fs1, List.mem_map] at hq; rcases hq with ⟨r, _, rfl⟩
        exact ⟨decPos_lt hact r.1, decPos_lt hact r.2.1, decPos_lt hact r.2.2.1, decPos_lt hact r.2.2.2⟩
    have hws01 : ∀ w ∈ ws0 ++ ws1,
        w.1 < k + 1 ∧ w.2.1 < k + 1 ∧ w.2.2.1 < k + 1 ∧ w.2.2.2.1 < k + 1 ∧ w.2.2.2.2.1 < k + 1 ∧ w.2.2.2.2.2 < k + 1 := by
      intro w hw; rcases List.mem_append.mp hw with hw | hw
      · have := hws0 w hw; omega
      · simp only [ws1, List.mem_map] at hw; rcases hw with ⟨r, _, rfl⟩
        exact ⟨decPos_lt hact r.1, decPos_lt hact r.2.1, decPos_lt hact r.2.2.1,
          decPos_lt hact r.2.2.2.1, decPos_lt hact r.2.2.2.2.1, decPos_lt hact r.2.2.2.2.2⟩
    have hinv' : ∀ qs : List C4, qs.length = act'.length →
        trieGet (runStepAux s [] dp) qs = (Finset.univ.filter fun f : Fin (k + 1) → C4 =>
          evalAt f 0 = C4.c0 ∧ Passes (nes0 ++ nes1) (fs0 ++ fs1) (ws0 ++ ws1) f ∧ act'.map (evalAt f) = qs).card := by
      intro qs hqs
      have hqs' : qs.length = s.keep.length := by rwa [List.length_map] at hqs
      rw [trieGet_runStepAux s hwf [] qs hqs']
      simp only [List.append_nil]
      have hstep : ∀ st : Fin act.length → C4,
          trieGet dp (List.ofFn st) *
            (∑ v : C4, if checkStep s (List.ofFn st).reverse v = true ∧
              mapGet (List.ofFn st).reverse v s.keep = qs then 1 else 0) =
          ∑ f : Fin k → C4, ∑ v : C4,
            if (evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧ act.map (evalAt f) = List.ofFn st) ∧
               (checkStep s (act.map (evalAt f)).reverse v = true ∧
                mapGet (act.map (evalAt f)).reverse v s.keep = qs)
            then 1 else 0 := by
        intro st
        rw [hinv (List.ofFn st) List.length_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧ act.map (evalAt f) = List.ofFn st
        · simp only [hf, true_and, ↓reduceIte, one_mul]
        · simp [hf]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [sum_fin_snoc]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hchk : checkStep s (act.map (evalAt f)).reverse v = true ↔
          Passes nes1 fs1 ws1 (Fin.snoc f v) := by
        rw [checkStep_iff, allNe_iff, allF_iff, allW_iff]
        unfold Passes
        constructor
        · rintro ⟨hn, hf, hw⟩
          refine ⟨?_, ?_, ?_⟩
          · intro p hp; simp only [nes1, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
            dsimp only [d]; simpa only [← getC_act_eq act hact f v] using hn q hq
          · intro q hq; simp only [fs1, List.mem_map] at hq; rcases hq with ⟨r, hr, rfl⟩
            dsimp only [d]; simpa only [← getC_act_eq act hact f v] using hf r hr
          · intro w hw'; simp only [ws1, List.mem_map] at hw'; rcases hw' with ⟨r, hr, rfl⟩
            dsimp only [d]; simpa only [← getC_act_eq act hact f v] using hw r hr
        · rintro ⟨hn, hf, hw⟩
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            simpa only [getC_act_eq act hact f v] using hn _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          · intro q hq
            simpa only [getC_act_eq act hact f v] using hf _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
          · intro w hw'
            simpa only [getC_act_eq act hact f v] using hw _ (List.mem_map.mpr ⟨w, hw', rfl⟩)
      have hmap : mapGet (act.map (evalAt f)).reverse v s.keep = act'.map (evalAt (Fin.snoc f v)) := by
        rw [mapGet_eq_map, List.map_map]
        refine List.map_congr_left fun pos _ => getC_act_eq act hact f v pos
      have hzero : evalAt (Fin.snoc f v) 0 = evalAt f 0 := evalAt_snoc_lt f v (by omega)
      have hpass : Passes (nes0 ++ nes1) (fs0 ++ fs1) (ws0 ++ ws1) (Fin.snoc f v) ↔
          Passes nes0 fs0 ws0 f ∧ Passes nes1 fs1 ws1 (Fin.snoc f v) := by
        rw [← passes_snoc hnes0 hfs0 hws0 f v]
        unfold Passes
        simp only [List.mem_append, or_imp, forall_and]
        tauto
      simp_rw [hchk, hmap, hzero, hpass]
      by_cases hall : evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧
          Passes nes1 fs1 ws1 (Fin.snoc f v) ∧ act'.map (evalAt (Fin.snoc f v)) = qs
      · have hlen : (act.map (evalAt f)).length = act.length := List.length_map _
        let st0 : Fin act.length → C4 := fun i => (act.map (evalAt f))[i.val]'(by omega)
        have hst0 : List.ofFn st0 = act.map (evalAt f) := by
          apply List.ext_getElem (by simp [hlen]); intro i _ _; simp [st0]
        have huniq : ∀ st : Fin act.length → C4, act.map (evalAt f) = List.ofFn st ↔ st = st0 := by
          intro st; constructor
          · intro heq; funext i
            have h1 := congrArg (fun l => l[i.val]?) heq
            simp only [List.getElem?_eq_getElem (show i.val < (act.map (evalAt f)).length by omega),
              List.getElem?_eq_getElem (show i.val < (List.ofFn st).length by simp),
              List.getElem_ofFn, Option.some.injEq] at h1
            exact h1.symm
          · intro heq; subst heq; exact hst0.symm
        simp only [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, true_and, and_true, huniq, ↓reduceIte,
          Finset.sum_ite_eq', Finset.mem_univ]
      · have hL : ∀ st : Fin act.length → C4,
            ¬((evalAt f 0 = C4.c0 ∧ Passes nes0 fs0 ws0 f ∧ act.map (evalAt f) = List.ofFn st) ∧
              (Passes nes1 fs1 ws1 (Fin.snoc f v) ∧ act'.map (evalAt (Fin.snoc f v)) = qs)) := by
          intro st h; exact hall ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
        have hR : ¬(evalAt f 0 = C4.c0 ∧ (Passes nes0 fs0 ws0 f ∧ Passes nes1 fs1 ws1 (Fin.snoc f v)) ∧
            act'.map (evalAt (Fin.snoc f v)) = qs) := by
          intro h; exact hall ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩
        simp [hL, hR]
    have ih := runPlan_ind ss (k + 1) (by omega) act' hact' (runStepAux s [] dp) hwf'
      (nes0 ++ nes1) (fs0 ++ fs1) (ws0 ++ ws1) hnes01 hfs01 hws01 hinv'
    have hlen_eq : k + 1 + ss.length = k + (s :: ss).length := by simp; omega
    have hcard_eq : (Finset.univ.filter fun f : Fin (k + 1 + ss.length) → C4 =>
        evalAt f 0 = C4.c0 ∧
        Passes ((nes0 ++ nes1) ++ (collectDecoded (k + 1) act' ss).1)
               ((fs0 ++ fs1) ++ (collectDecoded (k + 1) act' ss).2.1)
               ((ws0 ++ ws1) ++ (collectDecoded (k + 1) act' ss).2.2) f).card =
      (Finset.univ.filter fun f : Fin (k + (s :: ss).length) → C4 =>
        evalAt f 0 = C4.c0 ∧
        Passes (nes0 ++ (nes1 ++ (collectDecoded (k + 1) act' ss).1))
               (fs0 ++ (fs1 ++ (collectDecoded (k + 1) act' ss).2.1))
               (ws0 ++ (ws1 ++ (collectDecoded (k + 1) act' ss).2.2)) f).card := by
      simp only [List.append_assoc]
      refine Finset.card_bij (fun f _ i => f ⟨i.val, by omega⟩) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have hev : ∀ j, evalAt (fun i : Fin (k + (s :: ss).length) => f ⟨i.val, by omega⟩) j = evalAt f j := by
          intro j; unfold evalAt; split_ifs <;> first | rfl | (simp only [List.length_cons] at *; omega)
        simpa only [Passes, hev] using hf
      · intro f1 _ f2 _ heq; funext i; exact congrFun heq ⟨i.val, by omega⟩
      · intro g hg
        refine ⟨fun i => g ⟨i.val, by omega⟩, ?_, funext fun i => rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have hev : ∀ j, evalAt (fun i : Fin (k + 1 + ss.length) => g ⟨i.val, by omega⟩) j = evalAt g j := by
          intro j; unfold evalAt
          by_cases hj1 : j < k + 1 + ss.length
          · have hj2 : j < k + (s :: ss).length := by simp only [List.length_cons]; omega
            simp only [hj1, hj2, ↓reduceDIte]
          · have hj2 : ¬(j < k + (s :: ss).length) := by simp only [List.length_cons]; omega
            simp only [hj1, hj2, ↓reduceDIte]
        simpa only [Passes, hev] using hg
    exact ih.trans hcard_eq

theorem runPlan_eq_card (steps : List StepSpec) :
    let dec := collectDecoded 1 [0] steps
    runPlan steps (triePut [.c0] 1) =
      (Finset.univ.filter fun f : Fin (1 + steps.length) → C4 =>
        evalAt f 0 = C4.c0 ∧ Passes dec.1 dec.2.1 dec.2.2 f).card := by
  have h := runPlan_ind steps 1 (by omega) [0] (by simp) (triePut [.c0] 1)
    (wfTrie_triePut [.c0] 1) [] [] [] (by simp) (by simp) (by simp) (fun qs hqs => by
      rw [trieGet_triePut [.c0] 1 qs hqs]
      cases qs with
      | nil => simp at hqs
      | cons q rest =>
        cases rest with
        | cons _ _ => simp at hqs
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          by_cases hq : q = C4.c0
          · subst hq
            have h1 : (Finset.univ.filter fun f : Fin 1 → C4 =>
                evalAt f 0 = C4.c0 ∧ Passes [] [] [] f ∧ evalAt f 0 = C4.c0) = {fun _ => C4.c0} := by
              ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Passes, List.not_mem_nil, false_implies, forall_const, and_self]
              constructor
              · intro hf; funext i; fin_cases i; simpa [evalAt] using hf
              · intro hf; subst hf; rfl
            rw [h1, Finset.card_singleton]; rfl
          · have h0 : (Finset.univ.filter fun f : Fin 1 → C4 =>
                evalAt f 0 = C4.c0 ∧ Passes [] [] [] f ∧ evalAt f 0 = q) = ∅ := by
              ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro h1 _ h2; exact hq (h2.symm.trans h1)
            rw [h0, Finset.card_empty]; simp [hq])
  simpa using h

/-!
### Bucket3, checkCidDist, D4 Orbits, and Master Certificate Theorems
-/

inductive OrbKind where
  | imposs
  | soundZero (steps : List StepSpec)
  | exact (steps : List StepSpec)

structure OrbCert where
  sz : ℕ
  g : List ℕ
  order : List ℕ
  cid : List (List ℕ)
  dist : List (List ℕ)
  kind : OrbKind

inductive Bucket3 (α : Type) where
  | empty : Bucket3 α
  | leaf (xs : List α) : Bucket3 α
  | node (t0 t1 t2 t3 : Bucket3 α) : Bucket3 α

def b3InsAux {α : Type} : ℕ → ℕ → α → Bucket3 α → Bucket3 α
  | 0, _, x, .empty => .leaf [x]
  | 0, _, x, .leaf xs => .leaf (x :: xs)
  | 0, _, _, t => t
  | d + 1, k, x, .empty =>
    match k % 4 with
    | 0 => .node (b3InsAux d (k / 4) x .empty) .empty .empty .empty
    | 1 => .node .empty (b3InsAux d (k / 4) x .empty) .empty .empty
    | 2 => .node .empty .empty (b3InsAux d (k / 4) x .empty) .empty
    | _ => .node .empty .empty .empty (b3InsAux d (k / 4) x .empty)
  | d + 1, k, x, .node t0 t1 t2 t3 =>
    match k % 4 with
    | 0 => .node (b3InsAux d (k / 4) x t0) t1 t2 t3
    | 1 => .node t0 (b3InsAux d (k / 4) x t1) t2 t3
    | 2 => .node t0 t1 (b3InsAux d (k / 4) x t2) t3
    | _ => .node t0 t1 t2 (b3InsAux d (k / 4) x t3)
  | _ + 1, _, _, t => t

def b3GetAux {α : Type} : ℕ → ℕ → Bucket3 α → List α
  | 0, _, .leaf xs => xs
  | d + 1, k, .node t0 t1 t2 t3 =>
    match k % 4 with
    | 0 => b3GetAux d (k / 4) t0
    | 1 => b3GetAux d (k / 4) t1
    | 2 => b3GetAux d (k / 4) t2
    | _ => b3GetAux d (k / 4) t3
  | _, _, _ => []

def b3OfList {α : Type} (key : α → ℕ) : List α → Bucket3 α
  | [] => .empty
  | x :: xs => b3InsAux 3 (key x) x (b3OfList key xs)

lemma mem_b3GetAux_empty {α : Type} (d k : ℕ) (x : α) :
    x ∉ b3GetAux d k (.empty : Bucket3 α) := by
  cases d <;> simp [b3GetAux]

lemma mem_b3GetAux_ins {α : Type} :
    ∀ (d k k' : ℕ) (y : α) (t : Bucket3 α) (x : α),
      x ∈ b3GetAux d k (b3InsAux d k' y t) → x = y ∨ x ∈ b3GetAux d k t
  | 0, _, _, y, .empty, x, hx => by simpa [b3InsAux, b3GetAux] using hx
  | 0, _, _, y, .leaf xs, x, hx => by simpa [b3InsAux, b3GetAux] using hx
  | 0, _, _, _, .node _ _ _ _, _, hx => Or.inr hx
  | d + 1, k, k', y, .empty, x, hx => by
    have hc1 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hc2 : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
    rcases hc2 with h2 | h2 | h2 | h2 <;> rcases hc1 with h1 | h1 | h1 | h1 <;>
      simp only [b3InsAux, b3GetAux, h1, h2] at hx <;>
      first
      | simp at hx
      | exact (mem_b3GetAux_empty d _ x hx).elim
      | exact (mem_b3GetAux_ins d (k / 4) (k' / 4) y .empty x hx).elim Or.inl
          (fun h' => (mem_b3GetAux_empty d _ x h').elim)
  | d + 1, _, _, _, .leaf _, _, hx => Or.inr hx
  | d + 1, k, k', y, .node t0 t1 t2 t3, x, hx => by
    have hc1 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hc2 : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
    rcases hc2 with h2 | h2 | h2 | h2 <;> rcases hc1 with h1 | h1 | h1 | h1 <;>
      simp only [b3InsAux, b3GetAux, h1, h2] at hx ⊢ <;>
      first
      | exact Or.inr hx
      | exact mem_b3GetAux_ins d (k / 4) (k' / 4) y _ x hx

lemma mem_of_mem_b3OfList {α : Type} (key : α → ℕ) (k : ℕ) :
    ∀ (l : List α) (x : α), x ∈ b3GetAux 3 k (b3OfList key l) → x ∈ l
  | [], x, hx => (mem_b3GetAux_empty 3 k x hx).elim
  | y :: ys, x, hx => by
    rcases mem_b3GetAux_ins 3 k (key y) y (b3OfList key ys) x hx with rfl | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_b3OfList key k ys x h')

def mem2 (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: t => if Nat.beq p.1 a && Nat.beq p.2 b then true else mem2 p t

def mem4 (q : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (a, b, c, d) :: t =>
    if Nat.beq q.1 a && Nat.beq q.2.1 b && Nat.beq q.2.2.1 c && Nat.beq q.2.2.2 d then true else mem4 q t

def mem6 (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (a, b, c, d, e, f) :: t =>
    if Nat.beq w.1 a && Nat.beq w.2.1 b && Nat.beq w.2.2.1 c &&
       Nat.beq w.2.2.2.1 d && Nat.beq w.2.2.2.2.1 e && Nat.beq w.2.2.2.2.2 f then true else mem6 w t

lemma mem2_imp_mem (p : ℕ × ℕ) : ∀ l, mem2 p l = true → p ∈ l
  | [], h => by simp [mem2] at h
  | (a, b) :: t, h => by
    simp only [mem2] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, nat_beq_iff] at hc
      rcases p with ⟨p1, p2⟩; rcases hc with ⟨rfl, rfl⟩; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem2_imp_mem p t h)

lemma mem4_imp_mem (q : ℕ × ℕ × ℕ × ℕ) : ∀ l, mem4 q l = true → q ∈ l
  | [], h => by simp [mem4] at h
  | (a, b, c, d) :: t, h => by
    simp only [mem4] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, nat_beq_iff] at hc
      rcases q with ⟨q1, q2, q3, q4⟩; rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem4_imp_mem q t h)

lemma mem6_imp_mem (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ∀ l, mem6 w l = true → w ∈ l
  | [], h => by simp [mem6] at h
  | (a, b, c, d, e, f) :: t, h => by
    simp only [mem6] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, nat_beq_iff] at hc
      rcases w with ⟨w1, w2, w3, w4, w5, w6⟩
      rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem6_imp_mem w t h)

def sub2 (l1 l2 : List (ℕ × ℕ)) : Bool :=
  let b := b3OfList (fun p => p.1) l2
  l1.all (fun p => mem2 p (b3GetAux 3 p.1 b))

def sub4 (l1 l2 : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let b := b3OfList (fun q => q.1) l2
  l1.all (fun q => mem4 q (b3GetAux 3 q.1 b))

def sub6 (l1 l2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let b := b3OfList (fun w => w.1) l2
  l1.all (fun w => mem6 w (b3GetAux 3 w.1 b))

lemma sub2_sound {l1 l2} (h : sub2 l1 l2 = true) : ∀ p ∈ l1, p ∈ l2 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  exact mem_of_mem_b3OfList (fun p => p.1) p.1 l2 p (mem2_imp_mem p _ h1)

lemma sub4_sound {l1 l2} (h : sub4 l1 l2 = true) : ∀ q ∈ l1, q ∈ l2 := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  exact mem_of_mem_b3OfList (fun q => q.1) q.1 l2 q (mem4_imp_mem q _ h1)

lemma sub6_sound {l1 l2} (h : sub6 l1 l2 = true) : ∀ w ∈ l1, w ∈ l2 := by
  intro w hw
  have h1 := List.all_eq_true.mp h w hw
  exact mem_of_mem_b3OfList (fun w => w.1) w.1 l2 w (mem6_imp_mem w _ h1)

def allRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => if f k then allRange f k else false

lemma allRange_iff (f : ℕ → Bool) : ∀ n, allRange f n = true ↔ ∀ k < n, f k = true
  | 0 => by simp [allRange]
  | k + 1 => by
    simp only [allRange]
    cases hf : f k
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨k, by omega, by simp [hf]⟩
    · simp only [↓reduceIte, allRange_iff f k]
      constructor
      · intro h i hi
        by_cases hik : i = k
        · subst hik; exact hf
        · exact h i (by omega)
      · intro h i hi; exact h i (by omega)

def rawNes (n : ℕ) (g : List ℕ) (cid : List (List ℕ)) : List (ℕ × ℕ) :=
  let h := (List.range n).flatMap fun r =>
    (List.range (n - 1)).filterMap fun c =>
      if cellAt g r c && cellAt g r (c + 1) then some (getN2 cid r (c + 1), getN2 cid (r + 1) (c + 1)) else none
  let v := (List.range (n - 1)).flatMap fun r =>
    (List.range n).filterMap fun c =>
      if cellAt g r c && cellAt g (r + 1) c then some (getN2 cid (r + 1) c, getN2 cid (r + 1) (c + 1)) else none
  h ++ v

def rawFs (n : ℕ) (g : List ℕ) (cid : List (List ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun r =>
    (List.range n).filterMap fun c =>
      if cellAt g r c then some (getN2 cid r c, getN2 cid r (c + 1), getN2 cid (r + 1) (c + 1), getN2 cid (r + 1) c) else none

def rawWs (n : ℕ) (cid : List (List ℕ)) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let w12 := (List.range n).flatMap fun i =>
    (List.range (n - 1)).map fun j =>
      (getN2 cid i j, getN2 cid i (j + 1), getN2 cid i (j + 2),
       getN2 cid (i + 1) (j + 2), getN2 cid (i + 1) (j + 1), getN2 cid (i + 1) j)
  let w21 := (List.range (n - 1)).flatMap fun i =>
    (List.range n).map fun j =>
      (getN2 cid i j, getN2 cid i (j + 1), getN2 cid (i + 1) (j + 1),
       getN2 cid (i + 2) (j + 1), getN2 cid (i + 2) j, getN2 cid (i + 1) j)
  w12 ++ w21

def faceHasPred (g : List ℕ) (cid dist : List (List ℕ)) (n rf cf targetCid prevD : ℕ) : Bool :=
  if Nat.blt rf n && Nat.blt cf n && !(cellAt g rf cf) then
    (Nat.beq (getN2 cid rf cf) targetCid && Nat.beq (getN2 dist rf cf) prevD) ||
    (Nat.beq (getN2 cid rf (cf + 1)) targetCid && Nat.beq (getN2 dist rf (cf + 1)) prevD) ||
    (Nat.beq (getN2 cid (rf + 1) cf) targetCid && Nat.beq (getN2 dist (rf + 1) cf) prevD) ||
    (Nat.beq (getN2 cid (rf + 1) (cf + 1)) targetCid && Nat.beq (getN2 dist (rf + 1) (cf + 1)) prevD)
  else false

def hasZeroPred (g : List ℕ) (cid dist : List (List ℕ)) (n r c targetCid prevD : ℕ) : Bool :=
  faceHasPred g cid dist n r c targetCid prevD ||
  (if Nat.blt 0 c then faceHasPred g cid dist n r (c - 1) targetCid prevD else false) ||
  (if Nat.blt 0 r then faceHasPred g cid dist n (r - 1) c targetCid prevD else false) ||
  (if Nat.blt 0 r && Nat.blt 0 c then faceHasPred g cid dist n (r - 1) (c - 1) targetCid prevD else false)

def checkCidDist (n : ℕ) (g order : List ℕ) (cid dist : List (List ℕ)) : Bool :=
  let K := order.length
  let N := (n + 1) * (n + 1)
  Nat.beq g.length n && (g.all fun x => Nat.blt x (2 ^ n)) && Nat.blt 0 K &&
  allRange (fun k =>
    let r := getN order k
    Nat.blt r N && Nat.beq (getN2 cid (r / (n + 1)) (r % (n + 1))) k) K &&
  allRange (fun r => allRange (fun c =>
    let id := getN2 cid r c
    let d := getN2 dist r c
    Nat.blt id K &&
    match d with
    | 0 => Nat.beq (r * (n + 1) + c) (getN order id)
    | d' + 1 => hasZeroPred g cid dist n r c id d') (n + 1)) (n + 1) &&
  allRange (fun r => allRange (fun c =>
    cellAt g r c ||
      (Nat.beq (getN2 cid r c) (getN2 cid r (c + 1)) &&
       Nat.beq (getN2 cid r c) (getN2 cid (r + 1) c) &&
       Nat.beq (getN2 cid r c) (getN2 cid (r + 1) (c + 1)))) n) n

def uV {n : ℕ} (u : Grid n) (v : ℕ) : Col := uAt u (v / (n + 1)) (v % (n + 1))

lemma uV_rc {n : ℕ} (u : Grid n) {r c : ℕ} (hc : c < n + 1) :
    uV u (r * (n + 1) + c) = uAt u r c := by
  unfold uV
  have h1 : (r * (n + 1) + c) / (n + 1) = r := by
    rw [mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  have h2 : (r * (n + 1) + c) % (n + 1) = c := by
    rw [mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [h1, h2]

lemma faceHasPred_sound {n : ℕ} {u : Grid n} {g : List ℕ} {cid dist : List (List ℕ)}
    (hmatch : ∀ r < n, ∀ c < n, isOne u r c = cellAt g r c)
    {rf cf targetCid prevD : ℕ}
    (hf : faceHasPred g cid dist n rf cf targetCid prevD = true) :
    rf < n ∧ cf < n ∧
    (uAt u rf cf = uAt u rf (cf + 1) ∧ uAt u rf cf = uAt u (rf + 1) cf ∧ uAt u rf cf = uAt u (rf + 1) (cf + 1)) ∧
    ∃ r' c', r' < n + 1 ∧ c' < n + 1 ∧
      uAt u r' c' = uAt u rf cf ∧ getN2 cid r' c' = targetCid ∧ getN2 dist r' c' = prevD := by
  unfold faceHasPred at hf
  split_ifs at hf with hcond
  simp only [Bool.and_eq_true, nat_blt_iff, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨hrf, hcf⟩, hcell⟩
  have hz := (isOne_false_iff u rf cf).mp (by rw [hmatch rf hrf cf hcf, hcell])
  refine ⟨hrf, hcf, hz, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_iff] at hf
  rcases hf with ((⟨hc, hd⟩ | ⟨hc, hd⟩) | ⟨hc, hd⟩) | ⟨hc, hd⟩
  · exact ⟨rf, cf, by omega, by omega, rfl, hc, hd⟩
  · exact ⟨rf, cf + 1, by omega, by omega, hz.1.symm, hc, hd⟩
  · exact ⟨rf + 1, cf, by omega, by omega, hz.2.1.symm, hc, hd⟩
  · exact ⟨rf + 1, cf + 1, by omega, by omega, hz.2.2.symm, hc, hd⟩

lemma hasZeroPred_sound {n : ℕ} {u : Grid n} {g : List ℕ} {cid dist : List (List ℕ)}
    (hmatch : ∀ r < n, ∀ c < n, isOne u r c = cellAt g r c)
    {r c targetCid prevD : ℕ}
    (hzp : hasZeroPred g cid dist n r c targetCid prevD = true) :
    ∃ r' c', r' < n + 1 ∧ c' < n + 1 ∧
      uAt u r c = uAt u r' c' ∧ getN2 cid r' c' = targetCid ∧ getN2 dist r' c' = prevD := by
  unfold hasZeroPred at hzp
  simp only [Bool.or_eq_true] at hzp
  rcases hzp with ((h | h) | h) | h
  · obtain ⟨_, _, _, r', c', hr', hc', hu, hcid, hdist⟩ := faceHasPred_sound hmatch h
    exact ⟨r', c', hr', hc', hu.symm, hcid, hdist⟩
  · split_ifs at h with hc0
    rw [nat_blt_iff] at hc0
    obtain ⟨_, _, hz, r', c', hr', hc', hu, hcid, hdist⟩ := faceHasPred_sound hmatch h
    have hrc : uAt u r c = uAt u r (c - 1) := by
      have h1 := hz.1.symm; rwa [show c - 1 + 1 = c by omega] at h1
    exact ⟨r', c', hr', hc', hrc.trans hu.symm, hcid, hdist⟩
  · split_ifs at h with hr0
    rw [nat_blt_iff] at hr0
    obtain ⟨_, _, hz, r', c', hr', hc', hu, hcid, hdist⟩ := faceHasPred_sound hmatch h
    have hrc : uAt u r c = uAt u (r - 1) c := by
      have h1 := hz.2.1.symm; rwa [show r - 1 + 1 = r by omega] at h1
    exact ⟨r', c', hr', hc', hrc.trans hu.symm, hcid, hdist⟩
  · split_ifs at h with hrc0
    simp only [Bool.and_eq_true, nat_blt_iff] at hrc0
    obtain ⟨_, _, hz, r', c', hr', hc', hu, hcid, hdist⟩ := faceHasPred_sound hmatch h
    have hrc : uAt u r c = uAt u (r - 1) (c - 1) := by
      have h1 := hz.2.2.symm
      rwa [show r - 1 + 1 = r by omega, show c - 1 + 1 = c by omega] at h1
    exact ⟨r', c', hr', hc', hrc.trans hu.symm, hcid, hdist⟩

lemma checkCidDist_props {n : ℕ} {g order : List ℕ} {cid dist : List (List ℕ)}
    (h : checkCidDist n g order cid dist = true) :
    g.length = n ∧
    (∀ r < n, getN g r < 2 ^ n) ∧
    0 < order.length ∧
    (∀ k < order.length,
      let r := getN order k
      r < (n + 1) * (n + 1) ∧ getN2 cid (r / (n + 1)) (r % (n + 1)) = k) ∧
    (∀ r < n + 1, ∀ c < n + 1,
      getN2 cid r c < order.length ∧
      match getN2 dist r c with
      | 0 => r * (n + 1) + c = getN order (getN2 cid r c)
      | d' + 1 => hasZeroPred g cid dist n r c (getN2 cid r c) d' = true) ∧
    (∀ r < n, ∀ c < n, cellAt g r c = false →
      getN2 cid r c = getN2 cid r (c + 1) ∧
      getN2 cid r c = getN2 cid (r + 1) c ∧
      getN2 cid r c = getN2 cid (r + 1) (c + 1)) := by
  unfold checkCidDist at h
  simp only [Bool.and_eq_true, nat_beq_iff, nat_blt_iff, List.all_eq_true, allRange_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hlen, hlt⟩, hpos⟩, hord⟩, hcd⟩, hz⟩
  refine ⟨hlen, fun r hr => ?_, hpos, fun k hk => hord k hk, fun r hr c hc => ?_, fun r hr c hc h0 => ?_⟩
  · have hmem : getN g r ∈ g := by
      have hr' : r < g.length := by omega
      rw [getN_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
      exact List.getElem_mem hr'
    exact hlt _ hmem
  · have h1 := hcd r hr c hc
    refine ⟨h1.1, ?_⟩
    cases hd : getN2 dist r c
    · have h2 := h1.2; rw [hd] at h2; exact (nat_beq_iff _ _).mp h2
    · have h2 := h1.2; rw [hd] at h2; exact h2
  · have hrc := hz r hr c hc
    rw [h0] at hrc
    simp only [Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true, nat_beq_iff] at hrc
    exact ⟨hrc.1.1, hrc.1.2, hrc.2⟩

lemma cidDist_eq_u {n : ℕ} {u : Grid n} {g order : List ℕ} {cid dist : List (List ℕ)}
    (hcd : checkCidDist n g order cid dist = true)
    (hsub : subgrid u 0 0 n n = g) :
    ∀ r < n + 1, ∀ c < n + 1, uAt u r c = uV u (getN order (getN2 cid r c)) := by
  have ⟨hlen, hlt, _, _, hdist_prop, _⟩ := checkCidDist_props hcd
  have hmatch := (subgrid_eq_iff u g hlen hlt).mp hsub
  suffices h : ∀ d r c, r < n + 1 → c < n + 1 → getN2 dist r c = d →
      uAt u r c = uV u (getN order (getN2 cid r c)) by
    intro r hr c hc; exact h (getN2 dist r c) r c hr hc rfl
  intro d
  induction d with
  | zero =>
    intro r c hr hc hd0
    have h1 := (hdist_prop r hr c hc).2
    rw [hd0] at h1
    rw [← h1, uV_rc u hc]
  | succ d' ih =>
    intro r c hr hc hd'
    have h1 := (hdist_prop r hr c hc).2
    rw [hd'] at h1
    obtain ⟨r', c', hr', hc', hu_eq, hcid_eq, hdist_eq⟩ := hasZeroPred_sound hmatch h1
    rw [hu_eq, ih r' c' hr' hc' hdist_eq, hcid_eq]

lemma grid_to_comp_passes {n : ℕ} (hn : 2 ≤ n) {g order : List ℕ} {cid dist : List (List ℕ)}
    (hcd : checkCidDist n g order cid dist = true) {u : Grid n}
    (hg : Good u) (hsub : subgrid u 0 0 n n = g) :
    let K := order.length
    let f : Fin K → C4 := fun k => toC4 (uV u (getN order k.val))
    (∀ r < n + 1, ∀ c < n + 1, fromC4 (evalAt f (getN2 cid r c)) = uAt u r c) ∧
    Passes (rawNes n g cid) (rawFs n g cid) (rawWs n cid) f := by
  have ⟨hlen, hlt, _, _, hdist_prop, _⟩ := checkCidDist_props hcd
  have hmatch := (subgrid_eq_iff u g hlen hlt).mp hsub
  have hu_cid := cidDist_eq_u hcd hsub
  dsimp only
  let K := order.length
  let f : Fin K → C4 := fun k => toC4 (uV u (getN order k.val))
  have heval : ∀ r < n + 1, ∀ c < n + 1, fromC4 (evalAt f (getN2 cid r c)) = uAt u r c := by
    intro r hr c hc
    have hlt_c : getN2 cid r c < K := (hdist_prop r hr c hc).1
    simp only [evalAt, hlt_c, ↓reduceDIte, f, fromC4_toC4]
    exact (hu_cid r hr c hc).symm
  refine ⟨heval, ?_, ?_, ?_⟩
  · intro p hp
    simp only [rawNes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filterMap,
      Bool.and_eq_true, Option.ite_none_right_eq_some, Option.some.injEq] at hp
    rcases hp with ⟨r, hr, c, hc, ⟨h1, h2⟩, rfl⟩ | ⟨r, hr, c, hc, ⟨h1, h2⟩, rfl⟩
    · rw [neC_iff, heval r (by omega) (c + 1) (by omega), heval (r + 1) (by omega) (c + 1) (by omega)]
      exact shared_edge_ne_h hn hg r c hr (by omega)
        (by rw [hmatch r hr c (by omega), h1]) (by rw [hmatch r hr (c + 1) (by omega), h2])
    · rw [neC_iff, heval (r + 1) (by omega) c (by omega), heval (r + 1) (by omega) (c + 1) (by omega)]
      exact (shared_edge_ne_v hn hg r c (by omega) hc
        (by rw [hmatch r (by omega) c hc, h1]) (by rw [hmatch (r + 1) (by omega) c hc, h2])).symm
  · intro q hq
    simp only [rawFs, List.mem_flatMap, List.mem_range, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq] at hq
    rcases hq with ⟨r, hr, c, hc, h1, rfl⟩
    rw [ok4C_iff, heval r (by omega) c (by omega), heval r (by omega) (c + 1) (by omega),
      heval (r + 1) (by omega) (c + 1) (by omega), heval (r + 1) (by omega) c (by omega)]
    have hfp := facePerim_of_good hn hg r c hr hc
    rw [hmatch r hr c hc, h1] at hfp
    simpa [facePerim] using hfp
  · intro w hw
    simp only [rawWs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    rcases hw with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · rw [ok6C_iff, heval i (by omega) j (by omega), heval i (by omega) (j + 1) (by omega),
        heval i (by omega) (j + 2) (by omega), heval (i + 1) (by omega) (j + 2) (by omega),
        heval (i + 1) (by omega) (j + 1) (by omega), heval (i + 1) (by omega) j (by omega)]
      exact (good_iff_six u).mp hg |>.1 i j (by omega) (by omega)
    · rw [ok6C_iff, heval i (by omega) j (by omega), heval i (by omega) (j + 1) (by omega),
        heval (i + 1) (by omega) (j + 1) (by omega), heval (i + 2) (by omega) (j + 1) (by omega),
        heval (i + 2) (by omega) j (by omega), heval (i + 1) (by omega) j (by omega)]
      exact (good_iff_six u).mp hg |>.2 i j (by omega) (by omega)

def countPattern (n : ℕ) (g : List ℕ) : ℕ :=
  (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n = g).card

lemma countPattern_anchor {n : ℕ} (g : List ℕ) (r0 c0 : Fin (n + 1)) :
    countPattern n g =
      (Finset.univ.filter fun u : Grid n => u r0 c0 = 0 ∧ Good u ∧ subgrid u 0 0 n n = g).card := by
  unfold countPattern
  refine Finset.card_bij (fun u _ => shiftConst (-u r0 c0) u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [shiftConst], good_shiftConst _ hu.2.1, by rw [subgrid_shiftConst, hu.2.2]⟩
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    have h0 : shiftConst (-u1 r0 c0) u1 0 0 = shiftConst (-u2 r0 c0) u2 0 0 := congrFun (congrFun heq 0) 0
    simp only [shiftConst, hu1.1, hu2.1, zero_add] at h0
    funext r c
    have hrc := congrFun (congrFun heq r) c
    simp only [shiftConst, h0] at hrc
    exact add_right_cancel hrc
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨shiftConst (-v 0 0) v, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [shiftConst], good_shiftConst _ hv.2.1, by rw [subgrid_shiftConst, hv.2.2]⟩
    · funext r c
      simp only [shiftConst, hv.1, zero_add, neg_neg]
      abel

def rowMaskFn (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w + 1 => rowMaskFn f w + if f w then 2 ^ w else 0

lemma rowMaskFn_lt (f : ℕ → Bool) : ∀ w, rowMaskFn f w < 2 ^ w
  | 0 => by simp [rowMaskFn]
  | w + 1 => by
    have ih := rowMaskFn_lt f w; simp only [rowMaskFn, pow_succ]; split_ifs <;> omega

lemma bitAt_rowMaskFn (f : ℕ → Bool) : ∀ w k, k < w → bitAt (rowMaskFn f w) k = f k
  | 0, _, hk => by omega
  | w + 1, k, hk => by
    simp only [rowMaskFn, bitAt]
    by_cases hkw : k = w
    · subst hkw
      have hlt := rowMaskFn_lt f k
      cases f k
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; rw [Nat.div_eq_of_lt hlt]; rfl
      · simp only [↓reduceIte]; rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]; rfl
    · have ih := bitAt_rowMaskFn f w k (by omega)
      simp only [bitAt] at ih
      have hpow : 2 ^ w = 2 ^ k * (2 * 2 ^ (w - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      cases f w
      · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using ih
      · simp only [↓reduceIte]
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
        have : (rowMaskFn f w / 2 ^ k + 2 * 2 ^ (w - k - 1)) % 2 = (rowMaskFn f w / 2 ^ k) % 2 := by omega
        simpa [this] using ih

def rot90G (n : ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).map fun r => rowMaskFn (fun c => cellAt g c (n - 1 - r)) n

def flipHG (n : ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).map fun r => rowMaskFn (fun c => cellAt g r (n - 1 - c)) n

lemma rot90G_wf (n : ℕ) (g : List ℕ) :
    (rot90G n g).length = n ∧ (∀ r < n, getN (rot90G n g) r < 2 ^ n) ∧
    (∀ r < n, ∀ c < n, cellAt (rot90G n g) r c = cellAt g c (n - 1 - r)) := by
  refine ⟨by simp [rot90G], fun r hr => ?_, fun r hr c hc => ?_⟩
  · rw [getN_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [rot90G, hr]), Option.getD_some]
    simp only [rot90G, List.getElem_map, List.getElem_range]
    exact rowMaskFn_lt _ n
  · unfold cellAt
    rw [getN_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [rot90G, hr]), Option.getD_some]
    simp only [rot90G, List.getElem_map, List.getElem_range]
    exact bitAt_rowMaskFn _ n c hc

lemma flipHG_wf (n : ℕ) (g : List ℕ) :
    (flipHG n g).length = n ∧ (∀ r < n, getN (flipHG n g) r < 2 ^ n) ∧
    (∀ r < n, ∀ c < n, cellAt (flipHG n g) r c = cellAt g r (n - 1 - c)) := by
  refine ⟨by simp [flipHG], fun r hr => ?_, fun r hr c hc => ?_⟩
  · rw [getN_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [flipHG, hr]), Option.getD_some]
    simp only [flipHG, List.getElem_map, List.getElem_range]
    exact rowMaskFn_lt _ n
  · unfold cellAt
    rw [getN_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [flipHG, hr]), Option.getD_some]
    simp only [flipHG, List.getElem_map, List.getElem_range]
    exact bitAt_rowMaskFn _ n c hc

lemma subgrid_rot90 {n : ℕ} (u : Grid n) :
    subgrid (rot90 u) 0 0 n n = rot90G n (subgrid u 0 0 n n) := by
  have ⟨hl, hlt, hcell⟩ := rot90G_wf n (subgrid u 0 0 n n)
  rw [subgrid_eq_iff _ _ hl hlt]
  intro r hr c hc
  rw [isOne_rot90 u hr hc, hcell r hr c hc, cellAt_subgrid u 0 0 n n c (n - 1 - r) hc (by omega)]
  simp

lemma subgrid_flipH {n : ℕ} (u : Grid n) :
    subgrid (flipH u) 0 0 n n = flipHG n (subgrid u 0 0 n n) := by
  have ⟨hl, hlt, hcell⟩ := flipHG_wf n (subgrid u 0 0 n n)
  rw [subgrid_eq_iff _ _ hl hlt]
  intro r hr c hc
  rw [isOne_flipH u hr hc, hcell r hr c hc, cellAt_subgrid u 0 0 n n r (n - 1 - c) hr (by omega)]
  simp

lemma rot90G_iter4 {n : ℕ} {g : List ℕ} (hl : g.length = n) (hlt : ∀ r < n, getN g r < 2 ^ n) :
    rot90G n (rot90G n (rot90G n (rot90G n g))) = g := by
  have h1 := rot90G_wf n g
  have h2 := rot90G_wf n (rot90G n g)
  have h3 := rot90G_wf n (rot90G n (rot90G n g))
  have h4 := rot90G_wf n (rot90G n (rot90G n (rot90G n g)))
  apply List.ext_getElem (by omega)
  intro r hr1 hr2
  have hr : r < n := by omega
  have ha : (rot90G n (rot90G n (rot90G n (rot90G n g))))[r] = getN (rot90G n (rot90G n (rot90G n (rot90G n g)))) r := by
    rw [getN_eq_getD]; simp [List.getD_eq_getElem?_getD, hr1]
  have hb : g[r] = getN g r := by
    rw [getN_eq_getD]; simp [List.getD_eq_getElem?_getD, hr2]
  rw [ha, hb]
  apply nat_eq_of_bitAt n _ _ (h4.2.1 r hr) (hlt r hr)
  intro c hc
  change cellAt (rot90G n (rot90G n (rot90G n (rot90G n g)))) r c = cellAt g r c
  rw [h4.2.2 r hr c hc, h3.2.2 c hc (n - 1 - r) (by omega),
    h2.2.2 (n - 1 - r) (by omega) (n - 1 - c) (by omega),
    h1.2.2 (n - 1 - c) (by omega) (n - 1 - (n - 1 - r)) (by omega)]
  rw [show n - 1 - (n - 1 - r) = r by omega, show n - 1 - (n - 1 - c) = c by omega]

lemma flipHG_invol {n : ℕ} {g : List ℕ} (hl : g.length = n) (hlt : ∀ r < n, getN g r < 2 ^ n) :
    flipHG n (flipHG n g) = g := by
  have h1 := flipHG_wf n g
  have h2 := flipHG_wf n (flipHG n g)
  apply List.ext_getElem (by omega)
  intro r hr1 hr2
  have hr : r < n := by omega
  have ha : (flipHG n (flipHG n g))[r] = getN (flipHG n (flipHG n g)) r := by
    rw [getN_eq_getD]; simp [List.getD_eq_getElem?_getD, hr1]
  have hb : g[r] = getN g r := by
    rw [getN_eq_getD]; simp [List.getD_eq_getElem?_getD, hr2]
  rw [ha, hb]
  apply nat_eq_of_bitAt n _ _ (h2.2.1 r hr) (hlt r hr)
  intro c hc
  change cellAt (flipHG n (flipHG n g)) r c = cellAt g r c
  rw [h2.2.2 r hr c hc, h1.2.2 r hr (n - 1 - c) (by omega), show n - 1 - (n - 1 - c) = c by omega]

lemma countPattern_rot90G {n : ℕ} {g : List ℕ}
    (hl : g.length = n) (hlt : ∀ r < n, getN g r < 2 ^ n) :
    countPattern n (rot90G n g) = countPattern n g := by
  rw [countPattern_anchor g 0 (Fin.last n)]
  unfold countPattern
  symm
  refine Finset.card_bij (fun u _ => rot90 u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨?_, good_rot90 hu.2.1, by rw [subgrid_rot90, hu.2.2]⟩
    simpa [rot90, Fin.rev_zero] using hu.1
  · intro u1 _ u2 _ heq
    have := congrArg (fun v => rot90 (rot90 (rot90 v))) heq
    simp only [rot90_iter4] at this
    exact this
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨rot90 (rot90 (rot90 v)), ?_, rot90_iter4 v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, good_rot90 (good_rot90 (good_rot90 hv.2.1)), ?_⟩
    · have h0 : rot90 (rot90 (rot90 (rot90 v))) 0 0 = v 0 0 := congrFun (congrFun (rot90_iter4 v) 0) 0
      simp only [rot90, Fin.rev_zero, hv.1] at h0
      exact h0
    · rw [subgrid_rot90, subgrid_rot90, subgrid_rot90, hv.2.2, rot90G_iter4 hl hlt]

lemma countPattern_flipHG {n : ℕ} {g : List ℕ}
    (hl : g.length = n) (hlt : ∀ r < n, getN g r < 2 ^ n) :
    countPattern n (flipHG n g) = countPattern n g := by
  rw [countPattern_anchor g 0 (Fin.last n)]
  unfold countPattern
  symm
  refine Finset.card_bij (fun u _ => flipH u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨?_, good_flipH hu.2.1, by rw [subgrid_flipH, hu.2.2]⟩
    simp [flipH, Fin.rev_zero, hu.1]
  · intro u1 _ u2 _ heq
    have := congrArg flipH heq
    simp only [flipH_invol] at this
    exact this
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨flipH v, ?_, flipH_invol v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, good_flipH hv.2.1, ?_⟩
    · simp [flipH, Fin.rev_last, hv.1]
    · rw [subgrid_flipH, hv.2.2, flipHG_invol hl hlt]

def eqListNat : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => if Nat.beq x y then eqListNat xs ys else false
  | _, _ => false

def memG (x : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | y :: ys => if eqListNat x y then true else memG x ys

def dedupG : List (List ℕ) → List (List ℕ)
  | [] => []
  | x :: xs => let t := dedupG xs; if memG x t then t else x :: t

def d4OrbitList (n : ℕ) (g : List ℕ) : List (List ℕ) :=
  let g1 := rot90G n g; let g2 := rot90G n g1; let g3 := rot90G n g2
  dedupG [g, g1, g2, g3, flipHG n g, flipHG n g1, flipHG n g2, flipHG n g3]

def nodupG : List (List ℕ) → Bool
  | [] => true
  | x :: xs => if memG x xs then false else nodupG xs

lemma eqListNat_iff : ∀ l1 l2 : List ℕ, eqListNat l1 l2 = true ↔ l1 = l2
  | [], [] => by simp [eqListNat]
  | [], _ :: _ => by simp [eqListNat]
  | _ :: _, [] => by simp [eqListNat]
  | x :: xs, y :: ys => by
    simp only [eqListNat]
    cases hxy : Nat.beq x y
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, List.cons.injEq, not_and]
      intro h; rw [h, (nat_beq_iff y y).mpr rfl] at hxy; cases hxy
    · have heq : x = y := (nat_beq_iff x y).mp hxy
      subst heq; simp [eqListNat_iff xs ys]

lemma memG_iff (x : List ℕ) : ∀ l : List (List ℕ), memG x l = true ↔ x ∈ l
  | [] => by simp [memG]
  | y :: ys => by
    simp only [memG, List.mem_cons]
    cases hxy : eqListNat x y
    · simp only [Bool.false_eq_true, ↓reduceIte, memG_iff x ys]
      have hne : x ≠ y := fun h => by rw [(eqListNat_iff x y).mpr h] at hxy; cases hxy
      simp [hne]
    · simp [(eqListNat_iff x y).mp hxy]

lemma nodupG_imp_nodup : ∀ l : List (List ℕ), nodupG l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupG] at h
    cases hm : memG x xs
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodupG_imp_nodup xs h⟩
      rw [(memG_iff x xs).mpr hmem] at hm; cases hm
    · simp [hm] at h

lemma mem_dedupG (x : List ℕ) : ∀ l : List (List ℕ), x ∈ dedupG l ↔ x ∈ l
  | [] => by simp [dedupG]
  | y :: ys => by
    simp only [dedupG, List.mem_cons]
    cases hm : memG y (dedupG ys)
    · simp [mem_dedupG x ys]
    · have hym : y ∈ ys := (mem_dedupG y ys).mp ((memG_iff y _).mp hm)
      simp only [↓reduceIte, mem_dedupG x ys]
      exact ⟨Or.inr, fun h => h.elim (fun hxy => hxy ▸ hym) id⟩

lemma countPattern_d4Orbit {n : ℕ} {g : List ℕ}
    (hl : g.length = n) (hlt : ∀ r < n, getN g r < 2 ^ n) :
    ∀ g' ∈ d4OrbitList n g, countPattern n g' = countPattern n g := by
  intro g' hg'
  unfold d4OrbitList at hg'
  rw [mem_dedupG] at hg'
  have w1 := rot90G_wf n g
  have w2 := rot90G_wf n (rot90G n g)
  have w3 := rot90G_wf n (rot90G n (rot90G n g))
  have e1 : countPattern n (rot90G n g) = countPattern n g := countPattern_rot90G hl hlt
  have e2 : countPattern n (rot90G n (rot90G n g)) = countPattern n g :=
    (countPattern_rot90G w1.1 w1.2.1).trans e1
  have e3 : countPattern n (rot90G n (rot90G n (rot90G n g))) = countPattern n g :=
    (countPattern_rot90G w2.1 w2.2.1).trans e2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact e1
  · exact e2
  · exact e3
  · exact countPattern_flipHG hl hlt
  · exact (countPattern_flipHG w1.1 w1.2.1).trans e1
  · exact (countPattern_flipHG w2.1 w2.2.1).trans e2
  · exact (countPattern_flipHG w3.1 w3.2.1).trans e3

def checkOrbCert (n : ℕ) (c : OrbCert) : Bool :=
  if Nat.beq (d4OrbitList n c.g).length c.sz then
    if checkCidDist n c.g c.order c.cid c.dist then
      let rnes := rawNes n c.g c.cid
      let rfs := rawFs n c.g c.cid
      let rws := rawWs n c.cid
      match c.kind with
      | .imposs =>
        rnes.any (fun p => Nat.beq p.1 p.2) ||
        rfs.any (fun q => Nat.beq q.1 q.2.1 && Nat.beq q.1 q.2.2.1 && Nat.beq q.1 q.2.2.2) ||
        rws.any (fun w => Nat.beq w.1 w.2.1 && Nat.beq w.1 w.2.2.1 && Nat.beq w.1 w.2.2.2.1 &&
          Nat.beq w.1 w.2.2.2.2.1 && Nat.beq w.1 w.2.2.2.2.2)
      | .soundZero s =>
        let dec := collectDecoded 1 [0] s
        Nat.ble (1 + s.length) c.order.length &&
        sub2 dec.1 rnes && sub4 dec.2.1 rfs && sub6 dec.2.2 rws
      | .exact s =>
        let dec := collectDecoded 1 [0] s
        Nat.beq (1 + s.length) c.order.length &&
        sub2 dec.1 rnes && sub4 dec.2.1 rfs && sub6 dec.2.2 rws &&
        sub4 rfs dec.2.1 && sub6 rws dec.2.2
    else false
  else false

def checkCerts (n : ℕ) (F : List (List ℕ)) (certs : List OrbCert) : Bool :=
  let allOrbs := certs.flatMap (fun c => d4OrbitList n c.g)
  certs.all (checkOrbCert n) && nodupG allOrbs && F.all (fun g => memG g allOrbs)

def checkZeroRuns : List OrbCert → Bool
  | [] => true
  | c :: cs =>
    match c.kind with
    | .soundZero s => Nat.beq (runPlan s (triePut [.c0] 1)) 0 && checkZeroRuns cs
    | _ => checkZeroRuns cs

def evalExactCerts : List OrbCert → ℕ
  | [] => 0
  | c :: cs =>
    match c.kind with
    | .exact s => c.sz * runPlan s (triePut [.c0] 1) + evalExactCerts cs
    | _ => evalExactCerts cs

def checkRealFilter (n : ℕ) (F F_real : List (List ℕ)) (certs : List OrbCert) : Bool :=
  let zeroOrbs := certs.flatMap fun c =>
    match c.kind with
    | .exact _ => []
    | _ => d4OrbitList n c.g
  F.all fun g => memG g F_real || memG g zeroOrbs

lemma checkOrbCert_base {n : ℕ} {c : OrbCert} (h : checkOrbCert n c = true) :
    (d4OrbitList n c.g).length = c.sz ∧ checkCidDist n c.g c.order c.cid c.dist = true := by
  unfold checkOrbCert at h
  split_ifs at h with h1 h2
  exact ⟨(nat_beq_iff _ _).mp h1, h2⟩

lemma collectDecoded_lt : ∀ (ss : List StepSpec) (k : ℕ) (act : List ℕ), (∀ x ∈ act, x < k) →
    let dec := collectDecoded k act ss
    (∀ p ∈ dec.1, p.1 < k + ss.length ∧ p.2 < k + ss.length) ∧
    (∀ q ∈ dec.2.1, q.1 < k + ss.length ∧ q.2.1 < k + ss.length ∧ q.2.2.1 < k + ss.length ∧ q.2.2.2 < k + ss.length) ∧
    (∀ w ∈ dec.2.2, w.1 < k + ss.length ∧ w.2.1 < k + ss.length ∧ w.2.2.1 < k + ss.length ∧
      w.2.2.2.1 < k + ss.length ∧ w.2.2.2.2.1 < k + ss.length ∧ w.2.2.2.2.2 < k + ss.length)
  | [], _, _, _ => by simp [collectDecoded]
  | s :: ss, k, act, hact => by
    dsimp only [collectDecoded]
    have hact' : ∀ x ∈ s.keep.map (decPos act.reverse k), x < k + 1 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨pos, _, rfl⟩; exact decPos_lt hact pos
    have ⟨h1, h2, h3⟩ := collectDecoded_lt ss (k + 1) _ hact'
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
        exact ⟨by have := decPos_lt hact q.1; simp; omega, by have := decPos_lt hact q.2; simp; omega⟩
      · have := h1 p hp; simp; omega
    · intro q hq; rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
        have a1 := decPos_lt hact r.1; have a2 := decPos_lt hact r.2.1
        have a3 := decPos_lt hact r.2.2.1; have a4 := decPos_lt hact r.2.2.2
        simp; omega
      · have := h2 q hq; simp; omega
    · intro w hw; rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_map.mp hw with ⟨r, _, rfl⟩
        have a1 := decPos_lt hact r.1; have a2 := decPos_lt hact r.2.1
        have a3 := decPos_lt hact r.2.2.1; have a4 := decPos_lt hact r.2.2.2.1
        have a5 := decPos_lt hact r.2.2.2.2.1; have a6 := decPos_lt hact r.2.2.2.2.2
        simp; omega
      · have := h3 w hw; simp; omega

lemma checkOrbCert_imposs {n : ℕ} (hn : 2 ≤ n) {c : OrbCert}
    (hc : checkOrbCert n c = true) (hk : c.kind = .imposs) :
    countPattern n c.g = 0 := by
  have ⟨_, hcd⟩ := checkOrbCert_base hc
  unfold checkOrbCert at hc
  rw [if_pos ((nat_beq_iff _ _).mpr (checkOrbCert_base hc).1), if_pos hcd, hk] at hc
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, nat_beq_iff] at hc
  unfold countPattern
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ ⟨_, hg, hsub⟩
  have ⟨_, hpass⟩ := grid_to_comp_passes hn hcd hg hsub
  rcases hc with (⟨p, hp, heq⟩ | ⟨q, hq, ⟨h1, h2⟩, h3⟩) | ⟨w, hw, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
  · have := hpass.1 p hp; rw [heq] at this; revert this; generalize evalAt _ p.2 = x; cases x <;> decide
  · have := hpass.2.1 q hq; rw [← h1, ← h2, ← h3] at this; revert this; generalize evalAt _ q.1 = x; cases x <;> decide
  · have := hpass.2.2 w hw; rw [← h1, ← h2, ← h3, ← h4, ← h5] at this
    revert this; generalize evalAt _ w.1 = x; cases x <;> decide

lemma checkOrbCert_soundZero {n : ℕ} (hn : 2 ≤ n) {c : OrbCert} {steps : List StepSpec}
    (hc : checkOrbCert n c = true) (hk : c.kind = .soundZero steps)
    (h0 : runPlan steps (triePut [.c0] 1) = 0) :
    countPattern n c.g = 0 := by
  have ⟨hsz, hcd⟩ := checkOrbCert_base hc
  unfold checkOrbCert at hc
  rw [if_pos ((nat_beq_iff _ _).mpr hsz), if_pos hcd, hk] at hc
  simp only [Bool.and_eq_true, nat_ble_iff] at hc
  rcases hc with ⟨⟨⟨hle, hnes_b⟩, hfs_b⟩, hws_b⟩
  have hnes := sub2_sound hnes_b
  have hfs := sub4_sound hfs_b
  have hws := sub6_sound hws_b
  have ⟨_, _, hpos, hord_k, _, _⟩ := checkCidDist_props hcd
  have hr0_lt : getN c.order 0 < (n + 1) * (n + 1) := (hord_k 0 hpos).1
  let r0 : Fin (n + 1) := ⟨getN c.order 0 / (n + 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
  let c0 : Fin (n + 1) := ⟨getN c.order 0 % (n + 1), Nat.mod_lt _ (by omega)⟩
  rw [countPattern_anchor c.g r0 c0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ ⟨hu0, hg, hsub⟩
  have ⟨_, hpass⟩ := grid_to_comp_passes hn hcd hg hsub
  have hdp := runPlan_eq_card steps
  rw [h0] at hdp
  have hemp := Finset.card_eq_zero.mp hdp.symm
  let f : Fin (1 + steps.length) → C4 := fun k => toC4 (uV u (getN c.order k.val))
  have ⟨hd1, hd2, hd3⟩ := collectDecoded_lt steps 1 [0] (by simp)
  have heval_eq : ∀ i, i < 1 + steps.length →
      evalAt f i = evalAt (fun k : Fin c.order.length => toC4 (uV u (getN c.order k.val))) i := by
    intro i hi; simp [evalAt, f, hi, show i < c.order.length by omega]
  have hf_mem : f ∈ Finset.univ.filter fun f : Fin (1 + steps.length) → C4 =>
      evalAt f 0 = C4.c0 ∧ Passes (collectDecoded 1 [0] steps).1 (collectDecoded 1 [0] steps).2.1
        (collectDecoded 1 [0] steps).2.2 f := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [evalAt, show 0 < 1 + steps.length by omega, ↓reduceDIte, f, uV]
      rw [uAt_of_lt u r0.isLt c0.isLt]
      change toC4 (u r0 c0) = C4.c0; rw [hu0]; rfl
    · intro p hp; have ⟨h1, h2⟩ := hd1 p hp
      rw [heval_eq p.1 h1, heval_eq p.2 h2]; exact hpass.1 p (hnes p hp)
    · intro q hq; have ⟨h1, h2, h3, h4⟩ := hd2 q hq
      rw [heval_eq q.1 h1, heval_eq q.2.1 h2, heval_eq q.2.2.1 h3, heval_eq q.2.2.2 h4]
      exact hpass.2.1 q (hfs q hq)
    · intro w hw; have ⟨h1, h2, h3, h4, h5, h6⟩ := hd3 w hw
      rw [heval_eq w.1 h1, heval_eq w.2.1 h2, heval_eq w.2.2.1 h3,
        heval_eq w.2.2.2.1 h4, heval_eq w.2.2.2.2.1 h5, heval_eq w.2.2.2.2.2 h6]
      exact hpass.2.2 w (hws w hw)
  rw [hemp] at hf_mem; exact Finset.notMem_empty _ hf_mem

lemma checkOrbCert_exact {n : ℕ} (hn : 2 ≤ n) {c : OrbCert} {steps : List StepSpec}
    (hc : checkOrbCert n c = true) (hk : c.kind = .exact steps) :
    countPattern n c.g = runPlan steps (triePut [.c0] 1) := by
  have ⟨hsz, hcd⟩ := checkOrbCert_base hc
  unfold checkOrbCert at hc
  rw [if_pos ((nat_beq_iff _ _).mpr hsz), if_pos hcd, hk] at hc
  simp only [Bool.and_eq_true, nat_beq_iff] at hc
  rcases hc with ⟨⟨⟨⟨⟨hKeq, hnes_b⟩, hfs_sub_b⟩, hws_sub_b⟩, hfs_sup_b⟩, hws_sup_b⟩
  have hnes_sub := sub2_sound hnes_b
  have hfs_sub := sub4_sound hfs_sub_b
  have hws_sub := sub6_sound hws_sub_b
  have hfs_sup := sub4_sound hfs_sup_b
  have hws_sup := sub6_sound hws_sup_b
  have ⟨hlen, hlt, hpos, hord_k, hdist_prop, hz0⟩ := checkCidDist_props hcd
  have hr0_lt : getN c.order 0 < (n + 1) * (n + 1) := (hord_k 0 hpos).1
  let r0 : Fin (n + 1) := ⟨getN c.order 0 / (n + 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
  let c0 : Fin (n + 1) := ⟨getN c.order 0 % (n + 1), Nat.mod_lt _ (by omega)⟩
  rw [countPattern_anchor c.g r0 c0, runPlan_eq_card steps]
  refine Finset.card_bij
    (fun u _ => fun k : Fin (1 + steps.length) => toC4 (uV u (getN c.order k.val))) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have ⟨_, hpass⟩ := grid_to_comp_passes hn hcd hu.2.1 hu.2.2
    have hev : ∀ i, evalAt (fun k : Fin (1 + steps.length) => toC4 (uV u (getN c.order k.val))) i =
        evalAt (fun k : Fin c.order.length => toC4 (uV u (getN c.order k.val))) i := by
      intro i; simp [evalAt, hKeq]
    refine ⟨?_, fun p hp => ?_, fun q hq => ?_, fun w hw => ?_⟩
    · simp only [evalAt, show 0 < 1 + steps.length by omega, ↓reduceDIte, uV]
      rw [uAt_of_lt u r0.isLt c0.isLt]
      change toC4 (u r0 c0) = C4.c0; rw [hu.1]; rfl
    · rw [hev, hev]; exact hpass.1 p (hnes_sub p hp)
    · rw [hev, hev, hev, hev]; exact hpass.2.1 q (hfs_sub q hq)
    · rw [hev, hev, hev, hev, hev, hev]; exact hpass.2.2 w (hws_sub w hw)
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    have ⟨he1, _⟩ := grid_to_comp_passes hn hcd hu1.2.1 hu1.2.2
    have ⟨he2, _⟩ := grid_to_comp_passes hn hcd hu2.2.1 hu2.2.2
    funext r c'
    rw [← uAt_of_lt u1 r.isLt c'.isLt, ← uAt_of_lt u2 r.isLt c'.isLt,
      ← he1 r.val r.isLt c'.val c'.isLt, ← he2 r.val r.isLt c'.val c'.isLt]
    have hlt_c : getN2 c.cid r.val c'.val < c.order.length := (hdist_prop r.val r.isLt c'.val c'.isLt).1
    simp only [evalAt, hlt_c, ↓reduceDIte]
    have hk' := congrFun heq ⟨getN2 c.cid r.val c'.val, by omega⟩
    exact congrArg fromC4 hk'
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let u : Grid n := fun r c' => fromC4 (evalAt f (getN2 c.cid r.val c'.val))
    have huAt : ∀ r < n + 1, ∀ c' < n + 1, uAt u r c' = fromC4 (evalAt f (getN2 c.cid r c')) := by
      intro r hr c' hc'; simp [uAt, u, hr, hc']
    have hgood : Good u := by
      rw [good_iff_six]
      constructor
      · intro i j hi hj
        have hmem : (getN2 c.cid i j, getN2 c.cid i (j + 1), getN2 c.cid i (j + 2),
            getN2 c.cid (i + 1) (j + 2), getN2 c.cid (i + 1) (j + 1), getN2 c.cid (i + 1) j) ∈ rawWs n c.cid := by
          simp only [rawWs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
          exact Or.inl ⟨i, by omega, j, by omega, rfl⟩
        have hok := hf.2.2.2 _ (hws_sup _ hmem)
        rw [ok6C_iff] at hok
        simpa only [huAt i (by omega) j (by omega), huAt i (by omega) (j + 1) (by omega),
          huAt i (by omega) (j + 2) (by omega), huAt (i + 1) (by omega) (j + 2) (by omega),
          huAt (i + 1) (by omega) (j + 1) (by omega), huAt (i + 1) (by omega) j (by omega)] using hok
      · intro i j hi hj
        have hmem : (getN2 c.cid i j, getN2 c.cid i (j + 1), getN2 c.cid (i + 1) (j + 1),
            getN2 c.cid (i + 2) (j + 1), getN2 c.cid (i + 2) j, getN2 c.cid (i + 1) j) ∈ rawWs n c.cid := by
          simp only [rawWs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
          exact Or.inr ⟨i, by omega, j, by omega, rfl⟩
        have hok := hf.2.2.2 _ (hws_sup _ hmem)
        rw [ok6C_iff] at hok
        simpa only [huAt i (by omega) j (by omega), huAt i (by omega) (j + 1) (by omega),
          huAt (i + 1) (by omega) (j + 1) (by omega), huAt (i + 2) (by omega) (j + 1) (by omega),
          huAt (i + 2) (by omega) j (by omega), huAt (i + 1) (by omega) j (by omega)] using hok
    have hsub : subgrid u 0 0 n n = c.g := by
      rw [subgrid_eq_iff u c.g hlen hlt]
      intro r hr c' hc'
      cases hcell : cellAt c.g r c'
      · rw [isOne_false_iff]
        have ⟨h1, h2, h3⟩ := hz0 r hr c' hc' hcell
        rw [huAt r (by omega) c' (by omega), huAt r (by omega) (c' + 1) (by omega),
          huAt (r + 1) (by omega) c' (by omega), huAt (r + 1) (by omega) (c' + 1) (by omega),
          ← h1, ← h2, ← h3]
        exact ⟨rfl, rfl, rfl⟩
      · have hmem : (getN2 c.cid r c', getN2 c.cid r (c' + 1), getN2 c.cid (r + 1) (c' + 1),
            getN2 c.cid (r + 1) c') ∈ rawFs n c.g c.cid := by
          simp only [rawFs, List.mem_flatMap, List.mem_range, List.mem_filterMap,
            Option.ite_none_right_eq_some, Option.some.injEq]
          exact ⟨r, hr, c', hc', hcell, rfl⟩
        have hok := hf.2.2.1 _ (hfs_sup _ hmem)
        rw [ok4C_iff] at hok
        have hfp : facePerim u r c' = 4 := by
          unfold facePerim
          simpa only [huAt r (by omega) c' (by omega), huAt r (by omega) (c' + 1) (by omega),
            huAt (r + 1) (by omega) (c' + 1) (by omega), huAt (r + 1) (by omega) c' (by omega)] using hok
        by_contra hne
        have hfalse : isOne u r c' = false := by cases h1 : isOne u r c' <;> simp_all
        have := (facePerim_eq_zero_iff u r c').mpr hfalse
        omega
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hgood, hsub⟩
      change fromC4 (evalAt f (getN2 c.cid (getN c.order 0 / (n + 1)) (getN c.order 0 % (n + 1)))) = 0
      rw [(hord_k 0 hpos).2, hf.1]; rfl
    · funext k
      have hk' : k.val < c.order.length := by omega
      have ⟨hlt_r, hcid_eq⟩ := hord_k k.val hk'
      have hr : getN c.order k.val / (n + 1) < n + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
      have hc' : getN c.order k.val % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
      simp only [uV, huAt _ hr _ hc', hcid_eq, toC4_fromC4, evalAt, k.isLt, ↓reduceDIte]

def countFlows (n : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u).card

lemma checkZeroRuns_mem : ∀ {certs : List OrbCert}, checkZeroRuns certs = true →
    ∀ c ∈ certs, ∀ s, c.kind = .soundZero s → runPlan s (triePut [.c0] 1) = 0
  | [], _, _, hc => by simp at hc
  | c :: cs, h, c', hc' => by
    simp only [List.mem_cons] at hc'
    simp only [checkZeroRuns] at h
    rcases hc' with rfl | hmem
    · intro s hk; rw [hk] at h
      simp only [Bool.and_eq_true, nat_beq_iff] at h; exact h.1
    · cases hk : c.kind with
      | imposs => rw [hk] at h; exact checkZeroRuns_mem h c' hmem
      | exact _ => rw [hk] at h; exact checkZeroRuns_mem h c' hmem
      | soundZero s0 =>
        rw [hk] at h; simp only [Bool.and_eq_true] at h
        exact checkZeroRuns_mem h.2 c' hmem

lemma sum_countPattern_eq_eval {n : ℕ} (hn : 2 ≤ n) :
    ∀ certs : List OrbCert,
      (∀ c ∈ certs, checkOrbCert n c = true) →
      checkZeroRuns certs = true →
      ((certs.flatMap fun c => d4OrbitList n c.g).map (countPattern n)).sum = evalExactCerts certs
  | [], _, _ => rfl
  | c :: cs, hall, hzr => by
    have hc := hall c (List.mem_cons_self ..)
    have hcs : ∀ c' ∈ cs, checkOrbCert n c' = true := fun c' h => hall c' (List.mem_cons_of_mem _ h)
    have ⟨hsz, hcd⟩ := checkOrbCert_base hc
    have ⟨hlen, hlt, _, _, _, _⟩ := checkCidDist_props hcd
    have horb : ∀ g' ∈ d4OrbitList n c.g, countPattern n g' = countPattern n c.g :=
      countPattern_d4Orbit hlen hlt
    have hsum_orb : ((d4OrbitList n c.g).map (countPattern n)).sum = c.sz * countPattern n c.g := by
      have hmap : (d4OrbitList n c.g).map (countPattern n) =
          List.replicate (d4OrbitList n c.g).length (countPattern n c.g) := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp only [List.getElem_map, List.getElem_replicate]
        exact horb _ (List.getElem_mem (by simpa using hi1))
      rw [hmap, List.sum_replicate, smul_eq_mul, hsz]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, hsum_orb, evalExactCerts]
    cases hk : c.kind with
    | imposs =>
      have h0 : countPattern n c.g = 0 := checkOrbCert_imposs hn hc hk
      have hzr' : checkZeroRuns cs = true := by simpa [checkZeroRuns, hk] using hzr
      rw [h0, mul_zero, zero_add, sum_countPattern_eq_eval hn cs hcs hzr']
    | soundZero s =>
      have hrun : runPlan s (triePut [.c0] 1) = 0 :=
        checkZeroRuns_mem hzr c (List.mem_cons_self ..) s hk
      have h0 : countPattern n c.g = 0 := checkOrbCert_soundZero hn hc hk hrun
      have hzr' : checkZeroRuns cs = true := by
        simp only [checkZeroRuns, hk, Bool.and_eq_true] at hzr; exact hzr.2
      rw [h0, mul_zero, zero_add, sum_countPattern_eq_eval hn cs hcs hzr']
    | exact s =>
      have heq : countPattern n c.g = runPlan s (triePut [.c0] 1) := checkOrbCert_exact hn hc hk
      have hzr' : checkZeroRuns cs = true := by simpa [checkZeroRuns, hk] using hzr
      rw [heq, sum_countPattern_eq_eval hn cs hcs hzr']

theorem countFlows_eq_of_certs {n : ℕ} (hn : 2 ≤ n) (F : List (List ℕ)) (certs : List OrbCert)
    (hF : ∀ u : Grid n, Good u → subgrid u 0 0 n n ∈ F)
    (hchk : checkCerts n F certs = true)
    (hzr : checkZeroRuns certs = true) :
    countFlows n = evalExactCerts certs := by
  unfold checkCerts at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, memG_iff] at hchk
  rcases hchk with ⟨⟨hall, hnodup_b⟩, hcov⟩
  set allOrbs := certs.flatMap (fun c => d4OrbitList n c.g)
  have hnodup : allOrbs.Nodup := nodupG_imp_nodup allOrbs hnodup_b
  have hsum : countFlows n = (allOrbs.map (countPattern n)).sum := by
    unfold countFlows countPattern
    have hmem_all : ∀ u : Grid n, u 0 0 = 0 ∧ Good u → subgrid u 0 0 n n ∈ allOrbs :=
      fun u hu => hcov _ (hF u hu.2)
    have hcard_eq : ∀ (L : List (List ℕ)), L.Nodup →
        (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n ∈ L).card =
        (L.map fun g => (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n = g).card).sum := by
      intro L
      induction L with
      | nil => simp
      | cons g gs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rw [← ih hnd.2]
        have hunion :
            (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n ∈ g :: gs) =
            (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n = g) ∪
            (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n ∈ gs) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
          tauto
        have hdisj : Disjoint
            (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n = g)
            (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n ∈ gs) := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hnd.1 (h1.2.2 ▸ h2.2.2)
        rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hfilt : (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u) =
        (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ subgrid u 0 0 n n ∈ allOrbs) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h.2, hmem_all u h⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [hfilt, hcard_eq allOrbs hnodup]
  rw [hsum, sum_countPattern_eq_eval hn certs hall hzr]

theorem subgrid_mem_real_of_certs {n : ℕ} (hn : 2 ≤ n) (F F_real : List (List ℕ)) (certs : List OrbCert)
    (hF : ∀ {m : ℕ} {u : Grid m}, Good u → ∀ r c, r + n ≤ m → c + n ≤ m → subgrid u r c n n ∈ F)
    (hchk : checkCerts n F certs = true)
    (hzr : checkZeroRuns certs = true)
    (hfilt : checkRealFilter n F F_real certs = true) :
    ∀ {m : ℕ} {u : Grid m}, Good u → ∀ r c, r + n ≤ m → c + n ≤ m → subgrid u r c n n ∈ F_real := by
  unfold checkCerts at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hall := hchk.1.1
  unfold checkRealFilter at hfilt
  simp only [List.all_eq_true, Bool.or_eq_true, memG_iff] at hfilt
  intro m u hg r c hr hc
  have hgF := hF hg r c hr hc
  rcases hfilt _ hgF with hreal | hzero
  · exact hreal
  · exfalso
    rw [List.mem_flatMap] at hzero
    obtain ⟨cert, hcert_mem, hg_orb⟩ := hzero
    have hcert_ok := hall cert hcert_mem
    have ⟨_, hcd⟩ := checkOrbCert_base hcert_ok
    have ⟨hlen, hlt, _, _, _, _⟩ := checkCidDist_props hcd
    have hcnt0 : countPattern n (subgrid u r c n n) = 0 := by
      cases hk : cert.kind with
      | exact _ => rw [hk] at hg_orb; simp at hg_orb
      | imposs =>
        rw [hk] at hg_orb
        rw [countPattern_d4Orbit hlen hlt _ hg_orb]
        exact checkOrbCert_imposs hn hcert_ok hk
      | soundZero s =>
        rw [hk] at hg_orb
        rw [countPattern_d4Orbit hlen hlt _ hg_orb]
        exact checkOrbCert_soundZero hn hcert_ok hk (checkZeroRuns_mem hzr cert hcert_mem s hk)
    let u0 : Grid n := shiftConst (-(restrictGrid u r c hr hc 0 0)) (restrictGrid u r c hr hc)
    have hu0_mem : u0 ∈ Finset.univ.filter fun v : Grid n =>
        v 0 0 = 0 ∧ Good v ∧ subgrid v 0 0 n n = subgrid u r c n n := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, u0]
      exact ⟨by simp [shiftConst], good_shiftConst _ (good_restrictGrid hg r c hr hc),
        by rw [subgrid_shiftConst, subgrid_restrictGrid]⟩
    have hpos : 0 < countPattern n (subgrid u r c n n) := Finset.card_pos.mpr ⟨u0, hu0_mem⟩
    omega

/-!
## Part 6: Verified base-case certificates for n = 2..10 and F88_real extraction
-/

def F22 : List (List ℕ) := [[1,2],[1,3],[2,1],[2,3],[3,1],[3,2],[3,3]]

def F33 : List (List ℕ) := [[2,5,2],[2,5,3],[2,5,6],[2,5,7],[2,7,2],[2,7,3],[2,7,5],[2,7,6],[2,7,7],[3,5,2],[3,5,3],[3,5,6],[3,5,7],[3,6,3],[3,6,5],[3,6,7],[3,7,2],[3,7,3],[3,7,5],[3,7,6],[3,7,7],[5,2,5],[5,2,7],[5,3,5],[5,3,6],[5,3,7],[5,6,3],[5,6,5],[5,6,7],[5,7,2],[5,7,3],[5,7,5],[5,7,6],[5,7,7],[6,3,5],[6,3,6],[6,3,7],[6,5,2],[6,5,3],[6,5,6],[6,5,7],[6,7,2],[6,7,3],[6,7,5],[6,7,6],[6,7,7],[7,2,5],[7,2,7],[7,3,5],[7,3,6],[7,3,7],[7,5,2],[7,5,3],[7,5,6],[7,5,7],[7,6,3],[7,6,5],[7,6,7],[7,7,2],[7,7,3],[7,7,5],[7,7,6],[7,7,7]]

def F88_real : List (List ℕ) := [[218,183,109,219,182,109,219,182],[182,109,219,182,109,219,182,109],[182,109,219,182,109,219,182,237],[182,109,219,182,109,219,118,173],[182,219,109,182,219,109,182,219],[182,219,109,182,219,109,183,218],[182,219,109,182,219,109,183,221],[118,219,109,182,219,109,182,219],[246,91,237,182,219,109,182,219],[110,219,182,109,219,182,109,219],[181,110,219,182,109,219,182,109],[173,118,219,109,182,219,109,182],[109,182,219,109,182,219,110,181],[109,182,219,109,182,219,109,182],[109,182,219,109,182,219,109,183],[109,219,182,109,219,182,109,219],[109,219,182,109,219,182,237,91],[109,219,182,109,219,182,237,187],[237,182,219,109,182,219,109,182],[237,182,219,109,182,219,109,183],[221,183,109,219,182,109,219,182],[91,237,182,219,109,182,219,109],[219,182,109,219,182,109,219,182],[219,182,109,219,182,109,219,118],[219,182,109,219,182,237,91,246],[219,109,182,219,109,182,219,110],[219,109,182,219,109,182,219,109],[219,109,182,219,109,183,218,111],[187,237,182,219,109,182,219,109],[183,109,219,182,109,219,182,109],[183,109,219,182,109,219,182,237],[111,218,183,109,219,182,109,219]]

def F89_real : List (List ℕ) := [[182,475,365,438,219,365,438,219],[182,475,365,438,219,365,439,218],[218,439,365,219,438,365,219,438],[218,439,365,219,438,365,475,182],[219,365,438,219,365,438,219,365],[219,365,438,219,365,438,219,366],[219,365,438,219,365,439,218,367],[219,438,365,219,438,365,219,438],[219,438,365,219,438,365,475,182],[219,438,365,219,438,365,475,374],[221,439,365,219,438,365,219,438],[237,438,219,365,438,219,365,438],[237,438,219,365,438,219,365,439],[347,237,438,219,365,438,219,365],[365,219,438,365,219,438,237,347],[365,219,438,365,219,438,365,219],[365,219,438,365,219,438,365,475],[365,438,219,365,438,219,365,438],[365,438,219,365,438,219,365,439],[365,438,219,365,438,219,366,437],[366,219,438,365,219,438,365,219],[366,219,438,365,219,438,365,475],[367,218,439,365,219,438,365,219],[367,218,439,365,219,438,365,475],[374,475,365,438,219,365,438,219],[437,366,219,438,365,219,438,365],[438,219,365,438,219,365,438,219],[438,219,365,438,219,365,439,218],[438,219,365,438,219,365,439,221],[438,365,219,438,365,219,438,237],[438,365,219,438,365,219,438,365],[438,365,219,438,365,475,182,493],[439,365,219,438,365,219,438,237],[439,365,219,438,365,219,438,365],[439,365,219,438,365,475,182,493],[475,365,438,219,365,438,219,365],[475,365,438,219,365,438,219,366],[475,365,438,219,365,439,218,367],[493,182,475,365,438,219,365,438],[493,182,475,365,438,219,365,439]]

def F99_real : List (List ℕ) := [[182,475,365,438,219,365,438,219,365],[182,475,365,438,219,365,438,219,366],[182,475,365,438,219,365,439,218,367],[218,439,365,219,438,365,219,438,237],[218,439,365,219,438,365,219,438,365],[218,439,365,219,438,365,475,182,493],[219,365,438,219,365,438,219,365,438],[219,365,438,219,365,438,219,365,439],[219,365,438,219,365,438,219,366,437],[219,438,365,219,438,365,219,438,237],[219,438,365,219,438,365,219,438,365],[219,438,365,219,438,365,475,182,493],[221,439,365,219,438,365,219,438,237],[221,439,365,219,438,365,219,438,365],[237,438,219,365,438,219,365,438,219],[237,438,219,365,438,219,365,439,218],[237,438,219,365,438,219,365,439,221],[347,237,438,219,365,438,219,365,438],[347,237,438,219,365,438,219,365,439],[365,219,438,365,219,438,365,219,438],[365,219,438,365,219,438,365,475,182],[365,219,438,365,219,438,365,475,374],[365,438,219,365,438,219,365,438,219],[365,438,219,365,438,219,365,439,218],[365,438,219,365,438,219,365,439,221],[366,219,438,365,219,438,365,219,438],[366,219,438,365,219,438,365,475,182],[366,219,438,365,219,438,365,475,374],[367,218,439,365,219,438,365,219,438],[367,218,439,365,219,438,365,475,182],[374,475,365,438,219,365,438,219,365],[374,475,365,438,219,365,438,219,366],[437,366,219,438,365,219,438,365,219],[437,366,219,438,365,219,438,365,475],[438,219,365,438,219,365,438,219,365],[438,219,365,438,219,365,438,219,366],[438,219,365,438,219,365,439,218,367],[438,365,219,438,365,219,438,237,347],[438,365,219,438,365,219,438,365,219],[438,365,219,438,365,219,438,365,475],[439,365,219,438,365,219,438,237,347],[439,365,219,438,365,219,438,365,219],[439,365,219,438,365,219,438,365,475],[475,365,438,219,365,438,219,365,438],[475,365,438,219,365,438,219,365,439],[475,365,438,219,365,438,219,366,437],[493,182,475,365,438,219,365,438,219],[493,182,475,365,438,219,365,439,218]]

def F910_real : List (List ℕ) := [[365,950,731,877,438,731,877,438,731],[365,950,731,877,438,731,877,439,730],[365,950,731,877,438,731,877,439,733],[437,878,731,438,877,731,438,877,475],[437,878,731,438,877,731,438,877,731],[437,878,731,438,877,731,950,365,987],[438,731,877,438,731,877,438,731,877],[438,731,877,438,731,877,438,731,878],[438,731,877,438,731,877,439,730,879],[438,877,731,438,877,731,438,877,475],[438,877,731,438,877,731,438,877,731],[438,877,731,438,877,731,950,365,987],[439,877,731,438,877,731,438,877,475],[439,877,731,438,877,731,438,877,731],[439,877,731,438,877,731,950,365,987],[475,877,438,731,877,438,731,877,438],[475,877,438,731,877,438,731,877,439],[475,877,438,731,877,438,731,878,437],[694,475,877,438,731,877,438,731,877],[694,475,877,438,731,877,438,731,878],[694,475,877,438,731,877,439,730,879],[730,439,877,731,438,877,731,438,877],[730,439,877,731,438,877,731,950,365],[730,439,877,731,438,877,731,950,749],[731,438,877,731,438,877,731,438,877],[731,438,877,731,438,877,731,950,365],[731,438,877,731,438,877,731,950,749],[731,877,438,731,877,438,731,877,438],[731,877,438,731,877,438,731,877,439],[731,877,438,731,877,438,731,878,437],[733,439,877,731,438,877,731,438,877],[733,439,877,731,438,877,731,950,365],[733,439,877,731,438,877,731,950,749],[749,950,731,877,438,731,877,438,731],[749,950,731,877,438,731,877,439,730],[749,950,731,877,438,731,877,439,733],[877,438,731,877,438,731,877,438,731],[877,438,731,877,438,731,877,439,730],[877,438,731,877,438,731,877,439,733],[877,731,438,877,731,438,877,475,694],[877,731,438,877,731,438,877,731,438],[877,731,438,877,731,438,877,731,950],[878,731,438,877,731,438,877,475,694],[878,731,438,877,731,438,877,731,438],[878,731,438,877,731,438,877,731,950],[879,730,439,877,731,438,877,475,694],[879,730,439,877,731,438,877,731,438],[879,730,439,877,731,438,877,731,950],[950,731,877,438,731,877,438,731,877],[950,731,877,438,731,877,438,731,878],[950,731,877,438,731,877,439,730,879],[987,365,950,731,877,438,731,877,438],[987,365,950,731,877,438,731,877,439],[987,365,950,731,877,438,731,878,437]]

def F1010_real : List (List ℕ) := [[365,950,731,877,438,731,877,438,731,877],[365,950,731,877,438,731,877,438,731,878],[365,950,731,877,438,731,877,439,730,879],[437,878,731,438,877,731,438,877,475,694],[437,878,731,438,877,731,438,877,731,438],[437,878,731,438,877,731,438,877,731,950],[438,731,877,438,731,877,438,731,877,438],[438,731,877,438,731,877,438,731,877,439],[438,731,877,438,731,877,438,731,878,437],[438,877,731,438,877,731,438,877,475,694],[438,877,731,438,877,731,438,877,731,438],[438,877,731,438,877,731,438,877,731,950],[439,877,731,438,877,731,438,877,475,694],[439,877,731,438,877,731,438,877,731,438],[439,877,731,438,877,731,438,877,731,950],[475,877,438,731,877,438,731,877,438,731],[475,877,438,731,877,438,731,877,439,730],[475,877,438,731,877,438,731,877,439,733],[694,475,877,438,731,877,438,731,877,438],[694,475,877,438,731,877,438,731,877,439],[694,475,877,438,731,877,438,731,878,437],[730,439,877,731,438,877,731,438,877,475],[730,439,877,731,438,877,731,438,877,731],[730,439,877,731,438,877,731,950,365,987],[731,438,877,731,438,877,731,438,877,475],[731,438,877,731,438,877,731,438,877,731],[731,438,877,731,438,877,731,950,365,987],[731,877,438,731,877,438,731,877,438,731],[731,877,438,731,877,438,731,877,439,730],[731,877,438,731,877,438,731,877,439,733],[733,439,877,731,438,877,731,438,877,475],[733,439,877,731,438,877,731,438,877,731],[733,439,877,731,438,877,731,950,365,987],[749,950,731,877,438,731,877,438,731,877],[749,950,731,877,438,731,877,438,731,878],[749,950,731,877,438,731,877,439,730,879],[877,438,731,877,438,731,877,438,731,877],[877,438,731,877,438,731,877,438,731,878],[877,438,731,877,438,731,877,439,730,879],[877,731,438,877,731,438,877,731,438,877],[877,731,438,877,731,438,877,731,950,365],[877,731,438,877,731,438,877,731,950,749],[878,731,438,877,731,438,877,731,438,877],[878,731,438,877,731,438,877,731,950,365],[878,731,438,877,731,438,877,731,950,749],[879,730,439,877,731,438,877,731,438,877],[879,730,439,877,731,438,877,731,950,365],[879,730,439,877,731,438,877,731,950,749],[950,731,877,438,731,877,438,731,877,438],[950,731,877,438,731,877,438,731,877,439],[950,731,877,438,731,877,438,731,878,437],[987,365,950,731,877,438,731,877,438,731],[987,365,950,731,877,438,731,877,439,730],[987,365,950,731,877,438,731,877,439,733]]

def certs2 : List OrbCert := [
  ⟨2,[1,2],[1,0,8],[[1,0,0],[0,0,0],[0,0,2]],[[0,0,1],[2,1,1],[2,2,0]],.exact [⟨[],[(1,0,0,0)],[(1,0,0,0,0,0)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[1,3],[7,0,1,3,6,8],[[1,2,2],[3,2,2],[4,0,5]],[[0,0,1],[0,1,1],[0,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,0)],[(1,0,0,3)],[(1,0,0,0,0,3)],[2,1,0,3]⟩,⟨[],[(0,1,3,4)],[(2,1,1,3,4,0)],[3,1,0,4]⟩,⟨[],[(2,2,4,3)],[(2,2,2,4,3,2),(1,2,2,4,3,0)],[]⟩]⟩,
  ⟨1,[3,3],[4,0,2,1,3,5,7,6,8],[[1,3,2],[4,0,5],[7,6,8]],[[0,0,0],[0,0,0],[0,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,2)],[],[],[2,1,0,3]⟩,⟨[(4,3)],[(2,0,3,4)],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(1,2,5,4)],[(3,1,2,5,4,0)],[4,3,2,1,0,5]⟩,⟨[(5,6)],[],[],[5,4,3,2,1,0,6]⟩,⟨[],[(2,6,0,7)],[(5,3,6,0,7,2)],[6,4,3,2,1,0,7]⟩,⟨[],[(6,2,7,1)],[(4,5,2,7,1,6),(3,6,2,7,1,0)],[]⟩]⟩
]

def certs3 : List OrbCert := [
  ⟨1,[2,5,2],[0],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,1,3,3],[1,1,2,3],[3,2,2,3],[3,3,3,3]],.imposs⟩,
  ⟨4,[2,5,3],[0,8,12,13],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[2,3,0,0]],[[0,1,3,3],[1,1,2,3],[0,2,2,3],[0,0,3,3]],.imposs⟩,
  ⟨4,[2,5,7],[0,8,12,13,14,11,15],[[0,0,0,0],[0,0,0,0],[1,0,0,5],[2,3,4,6]],[[0,1,3,3],[1,1,2,3],[0,2,2,0],[0,0,0,0]],.imposs⟩,
  ⟨1,[2,7,2],[0,2,8,10],[[0,0,1,1],[0,0,1,1],[2,2,3,3],[2,2,3,3]],[[0,1,0,1],[1,1,1,1],[0,1,0,1],[1,1,1,1]],.exact [⟨[(0,1)],[(0,1,1,0)],[(0,0,1,1,0,0),(0,1,1,1,1,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,2)],[(1,1,1,2,2,1),(1,1,2,2,2,2)],[1,0,2]⟩,⟨[(1,3),(0,3)],[(2,1,3,0),(1,1,3,3),(0,3,3,0)],[(2,2,1,3,0,0),(2,1,1,3,0,2),(2,1,1,3,3,0),(2,1,3,3,0,0),(1,1,1,3,3,1),(1,1,3,3,3,3),(0,0,3,3,0,0),(0,3,3,3,3,0)],[]⟩]⟩,
  ⟨4,[2,7,3],[9,2,0,8,10,13,12],[[2,2,1,1],[2,2,1,1],[3,0,4,4],[6,5,4,4]],[[0,1,0,1],[1,1,1,1],[0,0,0,1],[0,0,1,1]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,0,0,2)],[(2,0,0,0,0,2),(2,2,0,0,2,2)],[1,0,2]⟩,⟨[(3,2)],[(0,0,2,3)],[(0,0,0,2,3,0)],[2,1,0,3]⟩,⟨[(3,4),(2,4)],[(2,2,4,4),(1,2,4,3)],[(2,2,2,4,4,2),(2,2,4,4,4,4),(1,2,2,4,3,1),(1,2,2,4,4,3),(1,1,2,4,3,0)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,0,0,5)],[(4,0,0,0,0,5),(2,3,0,0,5,4)],[4,2,1,0,5]⟩,⟨[],[(2,4,0,5)],[(3,3,4,0,5,2),(2,4,1,1,0,5)],[]⟩]⟩,
  ⟨4,[2,7,5],[9,12,8,0,2,11,15],[[3,3,4,4],[3,3,4,4],[2,0,0,5],[1,0,0,6]],[[0,1,0,1],[1,1,1,1],[0,0,1,0],[0,1,1,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(2,1,1,0)],[(2,1,1,1,1,0)],[1,0,2]⟩,⟨[(3,2)],[(3,3,2,0)],[(3,3,2,2,1,0),(3,3,3,2,0,3)],[2,0,3]⟩,⟨[(0,3),(3,2)],[(0,3,2,2),(0,3,3,0)],[(0,0,3,2,2,1),(0,0,3,3,0,0),(0,3,2,2,2,2),(0,3,3,2,2,0),(0,3,3,3,3,0)],[2,0,3]⟩,⟨[(2,3)],[(0,0,3,2)],[(1,0,0,3,2,2),(0,0,0,3,2,0)],[2,0,3]⟩,⟨[],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[]⟩]⟩,
  ⟨4,[2,7,7],[13,12,8,0,9,10,14,2,11,15],[[3,3,7,7],[3,3,7,7],[2,4,5,8],[1,0,6,9]],[[0,1,0,1],[1,1,1,1],[0,0,0,0],[0,0,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(1,4),(0,4),(4,3)],[(1,4,3,2),(0,0,4,1)],[(0,0,0,4,1,0),(0,0,4,3,2,1)],[3,2,1,0,4]⟩,⟨[(0,5)],[],[],[4,3,2,1,0,5]⟩,⟨[(0,6)],[(1,0,6,5)],[(3,1,0,6,5,4)],[5,3,2,1,0,6]⟩,⟨[(3,6),(6,1)],[(3,6,1,2),(3,6,6,3)],[(3,3,6,1,2,4),(3,3,6,6,3,3),(3,6,1,0,5,2),(3,6,6,1,2,3),(3,6,6,6,6,3)],[]⟩]⟩,
  ⟨2,[3,5,6],[2,0,1,4,11,14,15],[[1,2,0,0],[3,0,0,0],[0,0,0,4],[0,0,5,6]],[[0,0,0,1],[0,2,1,1],[3,2,2,0],[3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(2,1,1,1)],[(2,1,1,1,1,1)],[1,0,2]⟩,⟨[(3,2)],[(1,0,2,3),(3,2,2,2)],[(1,0,2,2,2,3),(3,2,2,2,2,2)],[2]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[3,5,7],[2,0,1,4,8,12,13,14,11,15],[[1,2,0,0],[3,0,0,0],[4,0,0,8],[5,6,7,9]],[[0,0,0,1],[0,2,1,1],[0,2,2,0],[0,0,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(2,1,1,1)],[(2,1,1,1,1,1)],[1,0,2]⟩,⟨[(3,2)],[(1,0,2,3)],[(1,0,2,2,2,3)],[2,1,0,3]⟩,⟨[(4,3)],[(0,3,3,4)],[(2,1,3,3,4,0),(0,3,3,3,3,4)],[3,0,4]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,0)],[(3,3,3,4,0,3),(2,3,3,4,0,1)],[3,0,4]⟩,⟨[(2,3)],[(2,2,3,2)],[(2,2,2,3,2,2)],[2,1,0,3]⟩,⟨[],[(3,0,4,1)],[(3,3,0,4,1,3),(3,3,0,4,1,2)],[]⟩]⟩,
  ⟨4,[3,6,5],[4,12,0,1,2,11,15],[[2,3,4,4],[0,0,4,4],[0,0,0,5],[1,0,0,6]],[[0,0,0,1],[0,1,1,1],[1,1,2,0],[0,2,2,0]],.exact [⟨[],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0]⟩,⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,2,1,1)],[(0,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(1,0,3,3,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2)],[2,3]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[]⟩]⟩,
  ⟨8,[3,6,7],[4,0,1,2,10,11,15,13,14,12],[[1,2,3,3],[0,0,3,3],[0,0,4,5],[9,7,8,6]],[[0,0,0,1],[0,1,1,1],[1,1,0,0],[0,0,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,2,1,1)],[(0,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3)],[(0,3,3,2)],[(1,0,3,3,2,2),(0,3,3,3,3,2)],[2,0,3]⟩,⟨[(2,3),(0,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,0,0,3,2,2)],[2,0,3]⟩,⟨[(0,3)],[(1,1,3,0)],[(2,1,1,3,0,2),(1,1,1,3,0,1)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[],[],[4,3,2,1,0,5]⟩,⟨[(3,6)],[(5,3,6,0),(3,2,1,6)],[(5,4,3,6,0,5),(5,3,2,1,6,0),(4,4,2,1,6,3)],[]⟩]⟩,
  ⟨2,[3,7,6],[5,0,1,4,2,8,10,11,14,15],[[1,2,4,4],[3,0,4,4],[5,5,6,7],[5,5,8,9]],[[0,0,0,1],[0,0,1,1],[0,1,0,0],[1,1,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,2)],[(1,0,2,3)],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,4,4,3)],[(2,1,4,4,3,0),(1,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(4,5)],[(1,4,5,5)],[(3,2,4,5,5,1),(1,4,5,5,5,5)],[4,2,1,0,5]⟩,⟨[(1,5),(0,5)],[(4,1,5,0)],[(3,1,1,5,0,4),(2,4,1,5,0,0)],[]⟩]⟩,
  ⟨4,[3,7,7],[5,0,1,4,8,2,9,10,13,12,14,11,15],[[1,2,5,5],[3,0,5,5],[4,6,7,11],[9,8,10,12]],[[0,0,0,1],[0,0,1,1],[0,0,0,0],[0,0,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,2)],[(1,0,2,3)],[],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(2,5,5,4)],[(3,2,5,5,4,1),(2,5,5,5,5,4)],[4,3,2,1,0,5]⟩,⟨[(5,6),(1,6)],[(2,5,6,1)],[(4,3,5,6,1,2)],[5,3,2,1,0,6]⟩,⟨[(1,6),(0,6)],[(5,1,6,0)],[(4,1,1,6,0,5),(3,5,1,6,0,2)],[]⟩]⟩,
  ⟨1,[5,2,5],[0,1,3,12,15],[[0,1,1,2],[1,1,1,1],[1,1,1,1],[3,1,1,4]],[[0,0,1,0],[2,1,1,2],[2,2,2,2],[0,3,3,0]],.imposs⟩,
  ⟨4,[5,2,7],[0,1,3,12,13,14,15],[[0,1,1,2],[1,1,1,1],[1,1,1,1],[3,4,5,6]],[[0,0,1,0],[2,1,1,2],[2,2,2,2],[0,0,0,0]],.imposs⟩,
  ⟨4,[5,3,7],[1,3,0,4,8,9,12,13,14,15],[[2,0,0,1],[3,0,0,0],[4,5,0,0],[6,7,8,9]],[[0,0,1,0],[0,1,1,2],[0,0,2,2],[0,0,0,0]],.soundZero [⟨[],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0]⟩,⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(0,4),(4,3)],[(3,3,3,4),(1,3,4,0)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(2,3,3,4,0,1),(1,3,3,3,4,0)],[3,1,0,4]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(1,5)],[(2,1,5,0)],[(3,4,1,5,0,2)],[4,2,1,0,5]⟩,⟨[(4,5)],[(2,4,5,0)],[(4,4,4,5,0,2),(3,2,4,5,0,1)],[]⟩]⟩,
  ⟨2,[5,7,5],[1,0,4,8,9,12,3,7,11,15],[[1,0,0,6],[2,0,0,7],[3,4,4,8],[5,4,4,9]],[[0,0,1,0],[0,1,1,0],[0,0,1,0],[0,1,1,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(0,4)],[(3,3,4,4),(1,3,4,0)],[(3,3,3,4,4,3),(3,3,4,4,4,4),(2,3,3,4,0,1),(1,3,3,4,4,0)],[3,1,0,4]⟩,⟨[],[(1,0,0,4)],[(2,3,0,0,4,1),(1,0,0,0,0,4)],[3,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2)],[2,1,0,3]⟩,⟨[(2,4)],[(3,0,4,2)],[(3,3,0,4,2,2),(3,1,0,4,2,3)],[3,2,0,4]⟩,⟨[],[(2,0,4,2)],[(3,1,0,4,2,2),(2,2,0,4,2,2)],[]⟩]⟩,
  ⟨4,[5,7,7],[1,0,4,8,9,12,13,10,14,15,11,7,3],[[1,0,0,12],[2,0,0,11],[3,4,7,10],[5,6,8,9]],[[0,0,1,0],[0,1,1,0],[0,0,0,0],[0,0,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(0,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(1,5)],[(2,1,5,0)],[(3,4,1,5,0,2)],[4,3,2,1,0,5]⟩,⟨[(5,6),(2,6)],[(5,5,6,2)],[(5,5,5,6,2,5),(4,5,5,6,2,3)],[5,3,2,1,0,6]⟩,⟨[(0,6)],[(3,0,6,1)],[(5,5,0,6,1,3),(4,3,0,6,1,2)],[]⟩]⟩,
  ⟨1,[7,5,7],[5,0,1,2,4,8,3,7,11,13,14,12,15],[[1,2,3,6],[4,0,0,7],[5,0,0,8],[11,9,10,12]],[[0,0,0,0],[0,0,1,0],[0,1,1,0],[0,0,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,2)],[(0,3,2,2)],[(0,3,2,2,2,2)],[2,1,0,3]⟩,⟨[(4,3)],[(2,1,3,4)],[(2,1,0,3,3,4)],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,4,4,5)],[(3,2,4,4,5,0),(0,4,4,4,4,5)],[4,2,1,0,5]⟩,⟨[],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(3,0,6,5)],[(4,3,0,6,5,5)],[5,3,2,1,0,6]⟩,⟨[(5,6)],[(5,0,6,5)],[(5,5,0,6,5,5),(4,1,0,6,5,5)],[5,3,2,0,6]⟩,⟨[(4,5)],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(5,5,6,0)],[(5,5,5,6,0,5)],[5,4,3,2,1,0,6]⟩,⟨[],[(4,6,1,7)],[(5,6,6,1,7,4),(4,6,6,0,1,7)],[6,3,2,1,0]⟩,⟨[],[(4,2,5,0)],[(4,4,2,5,0,1),(4,3,2,5,0,4)],[]⟩]⟩,
  ⟨1,[7,7,7],[5,0,1,2,4,6,9,8,10,7,3,11,13,14,12,15],[[1,2,3,10],[4,0,5,9],[7,6,8,11],[14,12,13,15]],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(4,3)],[(2,1,3,4)],[],[3,2,1,0,4]⟩,⟨[(4,5),(1,5)],[(2,1,5,4)],[(3,2,1,5,4,0)],[4,3,2,1,0,5]⟩,⟨[(5,6)],[],[],[5,4,3,2,1,0,6]⟩,⟨[(7,0)],[(2,6,0,7)],[(5,4,6,0,7,2)],[6,4,3,2,1,0,7]⟩,⟨[(2,7),(1,7)],[(6,2,7,1)],[(5,4,2,7,1,6),(3,6,2,7,1,0)],[]⟩]⟩
]

def certs4 : List OrbCert := [
  ⟨4,[5,14,11,6],[12,3,14,1,15,22,0],[[6,3,3,1,1],[3,3,3,1,1],[3,3,0,0,2],[4,4,0,0,0],[4,4,5,0,0]],[[0,0,1,0,1],[2,1,1,1,1],[2,2,0,1,0],[0,1,1,1,2],[1,1,0,2,2]],.exact [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0,2]⟩,⟨[(3,2),(3,1)],[(3,1,2,2),(3,1,1,3),(3,3,2,3)],[(3,1,2,2,2,2),(3,1,1,2,2,3),(3,1,1,1,1,3),(3,1,1,0,2,2),(3,3,1,2,2,3),(3,3,1,1,3,3),(3,3,3,2,3,3)],[2,3]⟩,⟨[(0,2),(2,1)],[(0,1,1,2),(0,0,2,2)],[(0,1,1,1,1,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2)],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(0,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(1,2,2,3,0,0),(0,2,2,2,3,0),(0,0,2,3,0,0)],[1]⟩,⟨[],[(1,0,0,0)],[(1,0,0,0,0,0)],[]⟩]⟩,
  ⟨8,[5,14,11,13],[12,15,20,1,3,14,19,23,24,0],[[9,3,3,4,4],[3,3,3,4,4],[3,3,0,0,5],[1,0,0,0,6],[2,0,0,7,8]],[[0,0,1,0,1],[2,1,1,1,1],[2,2,0,1,0],[0,2,1,1,0],[0,2,2,0,0]],.exact [⟨[(1,0)],[],[],[0,1]⟩,⟨[],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[(3,2)],[(3,2,2,2),(3,3,2,1),(3,3,2,3)],[(3,2,2,2,2,2),(3,3,2,2,2,1),(3,3,2,2,2,3),(3,3,2,2,0,1),(3,3,3,2,1,3),(3,3,3,2,3,3)],[2,3]⟩,⟨[(0,2),(2,1)],[(0,2,1,1),(0,2,2,0)],[(0,0,2,1,1,0),(0,0,2,2,0,0),(0,2,1,1,1,1),(0,2,2,1,1,0),(0,2,2,2,2,0)],[1,0,2]⟩,⟨[(2,3)],[(0,0,3,2)],[(1,0,0,3,2,2),(0,0,0,3,2,0)],[2,1,0,3]⟩,⟨[(3,4)],[(3,0,4,3)],[(3,3,0,4,3,3),(1,1,0,4,3,3)],[3,2,0,4]⟩,⟨[(3,4)],[(3,3,4,3)],[(3,3,3,4,3,3)],[3,2,1,0,4]⟩,⟨[],[(4,1,5,0)],[(4,4,1,5,0,4),(4,2,1,5,0,4)],[3]⟩,⟨[],[(1,0,0,0)],[(1,0,0,0,0,0)],[]⟩]⟩,
  ⟨2,[6,11,13,6],[3,2,0,10,14,18,22],[[2,2,1,0,0],[2,2,0,0,0],[3,0,0,0,4],[0,0,0,5,5],[0,0,6,5,5]],[[0,1,0,0,1],[1,1,2,1,1],[0,3,2,2,0],[4,3,3,0,1],[4,4,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,0,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨4,[6,11,13,7],[3,2,0,10,15,20,21,22,18,14],[[2,2,1,0,0],[2,2,0,0,0],[3,0,0,0,9],[4,0,0,8,8],[5,6,7,8,8]],[[0,1,0,0,1],[1,1,2,1,1],[0,3,2,2,0],[0,3,3,0,1],[0,0,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2)],[(0,0,1,1,1,2),(0,0,0,1,2,0)],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(1,1,2,2,3,0),(0,2,2,2,2,3)],[2,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,0)],[(3,3,3,4,0,3),(2,3,3,4,0,1)],[3,0,4]⟩,⟨[(2,3)],[(2,2,3,2),(2,3,3,0)],[(2,2,2,3,2,2),(2,2,3,3,0,2),(2,2,3,3,0,1),(2,3,3,3,3,0)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,2,0,0)],[(1,1,1,2,1,1),(1,1,2,0,0,1),(1,2,0,0,0,0)],[]⟩]⟩,
  ⟨2,[7,13,11,14],[6,0,2,1,5,10,3,15,14,19,23,22,24],[[1,3,2,6,6],[4,0,0,6,6],[5,0,0,0,8],[7,7,0,0,9],[7,7,11,10,12]],[[0,0,0,0,1],[0,0,1,1,1],[0,1,1,2,0],[0,1,2,2,0],[1,1,0,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,2)],[(3,0,2,2)],[(3,0,2,2,2,2)],[2,1,0,3]⟩,⟨[(4,3)],[(2,0,3,4)],[(2,0,1,3,3,4)],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,4,4,5)],[(3,1,4,4,5,0),(0,4,4,4,4,5)],[4,2,1,0,5]⟩,⟨[(4,5),(5,4)],[(4,5,4,4),(3,5,5,4)],[(4,4,5,4,4,4),(4,5,4,4,4,4),(3,5,5,4,4,4),(3,5,5,5,5,4),(2,3,5,5,4,4)],[4,1,0,5]⟩,⟨[(3,4),(4,3)],[(3,3,3,4),(1,3,4,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(2,3,3,4,4,1),(1,3,3,3,4,4),(1,3,4,4,4,4)],[3,0,4]⟩,⟨[(2,3)],[(1,1,3,2)],[(2,1,1,3,2,2),(1,1,1,3,2,1)],[2,1,0,3]⟩,⟨[(3,4)],[(3,0,4,3)],[(3,3,0,4,3,3),(2,2,0,4,3,3)],[3,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(3,4,5,3)],[(4,4,4,0,5,4),(4,4,4,5,3,3),(3,4,4,0,5,3),(3,3,4,5,3,3)],[4,2,1,0,5]⟩,⟨[],[(4,2,5,1)],[(4,4,2,5,1,0),(4,3,2,5,1,4)],[]⟩]⟩,
  ⟨4,[11,6,13,11],[5,0,1,2,19,24,4,15,20,21],[[1,2,3,3,6],[0,0,3,3,3],[0,0,0,3,3],[7,0,0,0,4],[8,9,0,0,5]],[[0,0,0,1,0],[0,1,1,1,2],[1,1,2,2,2],[0,2,2,3,0],[0,0,3,3,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,2,1,1)],[(0,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2),(3,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(2,3,3,3,2,2),(1,0,3,3,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2),(3,3,3,2,2,2),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,3]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,1]⟩,⟨[],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨8,[11,13,7,13],[2,4,9,13,23,16,24,20,15,10,5,0,1],[[11,12,0,0,1],[10,0,0,0,2],[9,0,0,3,3],[8,5,5,3,3],[7,5,5,4,6]],[[0,0,0,1,0],[0,2,1,1,0],[0,2,2,0,1],[0,0,1,1,1],[0,1,1,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(1,2)],[(1,0,2,1)],[(1,1,0,2,1,1)],[1,0,2]⟩,⟨[(2,3)],[(2,2,3,2),(2,0,3,3)],[(2,2,2,3,2,2),(2,2,0,3,3,2),(2,1,0,3,3,2),(2,0,3,3,3,3)],[2,3]⟩,⟨[(0,2)],[],[],[1,0,2]⟩,⟨[(2,3),(3,1)],[(2,2,3,3),(2,1,1,3),(3,1,0,3)],[(2,2,2,3,3,2),(2,2,1,1,3,2),(2,2,1,1,3,3),(2,2,3,3,3,3),(2,1,1,1,1,3),(2,1,1,0,3,3),(3,3,1,0,3,3)],[2,1,0,3]⟩,⟨[],[(2,2,4,1)],[(2,2,2,4,1,2),(0,2,2,4,1,0)],[3,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,0)],[(3,1,1,1,1,0)],[2,1,0,3]⟩,⟨[(4,3)],[(4,3,2,0)],[(4,3,3,2,2,0),(4,3,2,2,1,0)],[3,2,0,4]⟩,⟨[(4,3)],[(4,3,3,0)],[(4,3,3,3,3,0),(4,3,3,2,1,0)],[3,0,4]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(4,3)],[(0,4,3,1),(4,3,3,3)],[(0,4,3,3,3,1),(0,4,3,3,2,1),(4,3,3,3,3,3)],[]⟩]⟩
]

def certs5 : List OrbCert := [
  ⟨8,[11,29,22,27,13],[2,0,1,6,24,30,15,4,17,23,28,33],[[1,2,0,0,7,7],[3,0,0,0,7,7],[0,0,0,6,6,8],[0,0,6,6,6,9],[4,6,6,6,10,10],[5,6,6,11,10,10]],[[0,0,0,1,0,1],[0,2,1,1,1,1],[3,2,2,0,1,0],[3,3,2,1,1,0],[0,3,2,2,0,1],[0,3,3,0,1,1]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(2,1,1,1)],[(2,1,1,1,1,1)],[1,0,2]⟩,⟨[(3,2)],[(1,0,2,3),(3,2,2,2)],[(1,0,2,2,2,3),(3,2,2,2,2,2)],[2]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,2,3,2),(2,2,3,1),(2,3,3,3),(1,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,1,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,2,3,3,3,1),(2,3,3,3,3,3),(1,3,3,3,3,0)],[2,3]⟩,⟨[(1,2),(2,0)],[(1,2,0,0),(1,2,2,1)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,2,1)],[1,0,2]⟩,⟨[(1,3)],[(0,0,3,1)],[(2,0,0,3,1,1),(0,0,0,3,1,0)],[1,0,3]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[(2,3)],[(2,2,3,2),(2,0,3,3)],[(2,2,2,3,2,2),(2,2,0,3,3,2),(2,1,0,3,3,2),(2,0,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨4,[11,29,22,27,14],[15,4,23,17,28,2,32,24,33,0,1,6],[[9,10,5,5,1,1],[11,5,5,5,1,1],[5,5,5,0,0,3],[5,5,0,0,0,2],[7,7,0,0,4,4],[7,7,6,8,4,4]],[[0,0,0,1,0,1],[0,2,1,1,1,1],[3,2,2,0,1,0],[3,3,2,1,1,0],[0,1,2,2,0,1],[1,1,0,0,1,1]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,1,4,4)],[(3,3,3,4,3,3),(3,3,1,4,4,3),(3,1,4,4,4,4),(3,0,1,4,4,3)],[3,2,0,4]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,1,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,0,4]⟩,⟨[(2,3)],[],[],[2,1,0,3]⟩,⟨[(1,4),(4,3)],[(1,3,3,4),(1,1,4,4),(4,3,0,4)],[(1,3,3,3,3,4),(1,3,3,0,4,4),(1,1,3,3,4,1),(1,1,3,3,4,4),(1,1,1,4,4,1),(1,1,4,4,4,4),(4,4,3,0,4,4)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,1),(4,3,3,5)],[(4,4,4,5,1,4),(4,4,3,3,5,4),(4,4,3,3,5,1),(4,3,3,3,3,5),(0,4,4,5,1,0)],[]⟩]⟩,
  ⟨8,[11,29,23,13,27],[15,4,17,2,19,34,35,6,12,18,24,0,1,30,31],[[11,12,3,3,1,1],[7,3,3,3,1,1],[8,3,3,0,0,2],[9,4,4,0,0,0],[10,4,4,4,0,0],[13,14,4,4,5,6]],[[0,0,0,1,0,1],[0,2,1,1,1,1],[0,2,2,0,1,0],[0,0,1,1,1,2],[0,1,1,2,2,2],[0,0,2,2,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0,2]⟩,⟨[(3,2),(3,1)],[(3,1,2,2),(3,1,1,3),(3,3,2,3)],[(3,1,2,2,2,2),(3,1,1,2,2,3),(3,1,1,1,1,3),(3,1,1,0,2,2),(3,3,1,2,2,3),(3,3,1,1,3,3),(3,3,3,2,3,3)],[2,3]⟩,⟨[(1,2),(0,2),(2,1)],[(1,1,1,2),(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(2,3)],[(0,2,3,0)],[(2,2,2,3,0,0),(0,0,2,3,0,0)],[2,1,0,3]⟩,⟨[],[(3,3,4,0)],[(3,3,3,4,0,3),(1,3,3,4,0,1)],[2,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(0,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(4,2)],[(0,3,2,4)],[(1,3,3,2,4,0),(0,3,3,2,2,4)],[]⟩]⟩,
  ⟨8,[11,29,23,26,15],[15,4,23,17,28,2,33,32,18,31,30,12,6,0,1],[[13,14,5,5,1,1],[12,5,5,5,1,1],[11,5,5,0,0,3],[8,8,0,0,0,2],[8,8,0,0,4,4],[10,9,7,6,4,4]],[[0,0,0,1,0,1],[0,2,1,1,1,1],[0,2,2,0,1,0],[0,1,2,1,1,0],[1,1,2,2,0,1],[0,0,0,0,1,1]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,1,4,4)],[(3,3,3,4,3,3),(3,3,1,4,4,3),(3,1,4,4,4,4),(3,0,1,4,4,3)],[3,2,0,4]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,1,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,0,4]⟩,⟨[(2,3)],[(2,1,1,3)],[(2,2,1,1,3,2),(2,1,1,1,1,3)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,0,4)],[(3,3,3,0,4,3),(3,3,2,2,0,4)],[3,1,0,4]⟩,⟨[(2,4),(4,3)],[(2,2,3,4),(4,3,3,4)],[(2,2,3,3,3,4),(2,2,3,3,4,4),(2,2,2,3,4,2),(4,3,3,3,3,4),(4,4,3,3,4,4)],[3,2,1,0,4]⟩,⟨[(0,5)],[(0,4,1,5)],[(0,4,4,2,1,5),(0,4,4,1,5,0)],[]⟩]⟩,
  ⟨2,[13,22,27,13,22],[4,3,1,18,0,17,22,32,35],[[4,2,2,1,0,0],[2,2,2,0,0,0],[2,2,0,0,0,5],[3,0,0,0,6,6],[0,0,0,6,6,6],[0,0,7,6,6,8]],[[0,0,1,0,0,1],[2,1,1,2,1,1],[2,2,3,2,2,0],[0,4,3,3,0,1],[5,4,4,2,1,1],[5,5,0,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[],[(2,0,0,0)],[(2,0,0,0,0,0)],[1]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[13,22,27,13,23],[1,0,3,4,18,24,30,31,32,22,17,35],[[1,0,0,2,3,3],[0,0,0,3,3,3],[0,0,3,3,3,10],[4,3,3,3,9,9],[5,3,3,9,9,9],[6,7,8,9,9,11]],[[0,0,1,0,0,1],[2,1,1,2,1,1],[2,2,3,2,2,0],[0,4,3,3,0,1],[0,4,4,2,1,1],[0,0,0,2,2,0]],.exact [⟨[],[(1,0,0,0)],[(1,0,0,0,0,0)],[0]⟩,⟨[],[],[],[0,1]⟩,⟨[(1,2),(0,2)],[(1,1,2,1),(1,0,2,1),(1,2,2,2),(0,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,1,1),(1,1,2,2,2,1),(1,0,2,2,2,1),(1,2,2,2,2,2),(0,2,2,2,2,2)],[1,2]⟩,⟨[(2,0)],[(1,1,0,2)],[(1,1,1,0,2,1),(1,1,0,0,0,2)],[1,0,2]⟩,⟨[(3,1)],[(0,1,1,3)],[(2,2,1,1,3,0),(0,1,1,1,1,3)],[1,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,0)],[(3,3,3,4,0,3),(2,3,3,4,0,1)],[3,0,4]⟩,⟨[(2,3)],[(2,2,3,2),(2,3,3,0),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,3,3,0,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,3,3,3,3,0),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,2,0,0)],[(1,1,1,2,1,1),(1,1,2,0,0,1),(1,2,0,0,0,0)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[13,22,27,14,21],[4,3,1,18,22,17,0,30,35],[[6,2,2,1,0,0],[2,2,2,0,0,0],[2,2,0,0,0,5],[3,3,0,0,4,4],[3,3,3,4,4,4],[7,3,3,4,4,8]],[[0,0,1,0,0,1],[2,1,1,2,1,1],[2,2,3,2,2,0],[0,1,3,3,0,1],[1,1,2,2,1,1],[0,2,2,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(1,2),(0,2),(2,1)],[(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3)],[(2,2,3,2),(2,2,3,0),(2,3,3,3),(0,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,0,2),(2,2,3,3,0,0),(2,2,3,3,3,2),(2,2,3,3,3,0),(2,3,3,3,3,3),(0,2,2,3,0,0),(0,0,3,3,0,0),(0,3,3,3,3,0)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,4,0,0)],[(3,3,3,4,3,3),(3,3,4,0,0,3),(3,4,0,0,0,0)],[2,1,0]⟩,⟨[],[(3,2,2,2)],[(3,2,2,2,2,2)],[1,0]⟩,⟨[],[(1,1,1,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[13,23,29,11,30],[4,3,1,13,17,22,0,6,12,18,24,32,33,34,35],[[6,2,2,1,0,0],[7,2,2,0,0,0],[8,3,3,0,0,4],[9,3,3,3,5,5],[10,10,3,3,5,5],[10,10,11,12,13,14]],[[0,0,1,0,0,1],[0,1,1,2,1,1],[0,0,1,2,2,0],[0,1,1,2,0,1],[0,1,2,2,1,1],[1,1,0,0,0,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,0,1,2)],[(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(0,2,2,3),(0,0,3,3),(3,2,3,3)],[(0,2,2,2,2,3),(0,2,2,3,3,3),(0,1,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,0,3]⟩,⟨[(2,3)],[(2,2,3,2)],[(2,2,2,3,2,2)],[2,1,0,3]⟩,⟨[(3,4),(1,4)],[(3,3,4,1),(3,0,4,4),(1,4,4,1)],[(3,3,3,4,1,3),(3,3,0,4,4,3),(3,3,0,4,4,1),(3,3,4,4,1,1),(3,0,4,4,4,4),(1,3,3,4,1,1),(1,1,4,4,1,1),(1,4,4,4,4,1)],[2,1,4]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(4,3)],[(0,3,3,4)],[(0,3,3,3,3,4)],[3,2,1,0,4]⟩,⟨[(5,3)],[(0,4,3,5)],[(1,4,4,3,5,0),(0,4,4,3,3,5)],[]⟩]⟩,
  ⟨4,[13,27,22,13,27],[12,0,6,1,34,35,3,4,17,24,30,31],[[1,3,3,6,7,7],[2,3,3,3,7,7],[0,0,3,3,3,8],[0,0,0,3,3,3],[9,0,0,0,3,3],[10,11,0,0,4,5]],[[0,0,1,0,0,1],[0,1,1,2,1,1],[0,1,2,2,3,0],[1,1,2,3,3,4],[0,2,2,3,4,4],[0,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(2,3,2,2),(1,3,3,0),(0,3,2,2),(3,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(2,3,3,3,2,2),(1,3,3,2,2,0),(1,3,3,3,3,0),(0,3,2,2,2,2),(0,3,3,3,2,2),(3,3,3,2,2,2),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,3]⟩,⟨[(0,2)],[(1,0,2,1)],[(1,1,0,2,1,1),(0,0,0,2,1,1)],[1,0,2]⟩,⟨[],[(1,1,3,0)],[(2,1,1,3,0,2),(1,1,1,3,0,1)],[2,1]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨8,[13,27,22,29,23],[1,3,4,17,23,29,27,35,32,12,31,24,30,0,6],[[13,0,0,1,2,2],[14,0,0,0,2,2],[9,9,0,0,0,3],[9,9,9,0,0,4],[11,9,9,6,6,5],[12,10,8,6,6,7]],[[0,0,1,0,0,1],[0,1,1,2,1,1],[0,1,2,2,3,0],[1,1,2,3,3,0],[0,2,2,0,1,0],[0,0,0,1,1,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,0)],[(3,3,4,4),(3,1,0,4)],[(3,3,3,4,4,3),(3,3,1,0,4,4),(3,3,4,4,4,4),(3,2,1,0,4,3)],[3,1,0,4]⟩,⟨[],[(0,1,4,0)],[(3,2,1,4,0,0),(0,0,1,4,0,0)],[3,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(3,2),(3,1),(3,0)],[(2,2,2,3),(3,2,1,3),(3,2,3,3),(3,1,1,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,1,3,3),(2,2,2,3,3,3),(3,2,2,2,3,3),(3,2,2,1,1,3),(3,2,1,1,0,3),(3,2,3,3,3,3),(3,1,1,1,1,0),(3,3,2,1,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[(0,4)],[(0,0,1,4)],[(0,0,2,2,1,4),(0,0,0,1,4,0)],[3,1,0,4]⟩,⟨[(4,1)],[(1,1,1,4)],[(1,1,1,1,1,4),(1,1,1,1,4,1)],[3,2,1,0,4]⟩,⟨[],[(0,2,1,5)],[(2,2,2,1,5,0),(0,2,2,3,1,5)],[4,2]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3),(3,2,1,1)],[(0,2,2,2,2,3),(0,2,2,1,1,3),(3,2,2,2,1,1),(3,2,1,1,1,1)],[]⟩]⟩,
  ⟨4,[21,14,27,13,23],[22,35,3,14,1,18,24,31,30,32,0,5],[[10,4,4,2,2,11],[4,4,4,2,2,2],[4,4,3,3,2,2],[5,3,3,3,0,0],[6,3,3,0,0,0],[8,7,9,0,0,1]],[[0,0,1,0,1,0],[2,1,1,1,1,2],[2,2,0,1,2,2],[0,2,1,1,0,1],[0,2,2,2,1,1],[0,0,0,2,2,0]],.soundZero [⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[0]⟩,⟨[(1,0)],[(1,1,0,0)],[(1,1,0,0,0,0),(1,1,1,0,0,1)],[0,1]⟩,⟨[(0,2),(2,1),(2,0)],[(0,0,0,2),(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(0,0,0,1,2,2),(0,0,0,0,0,2),(0,0,0,0,2,0),(2,1,1,1,1,1),(2,0,1,1,1,2),(2,0,0,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(3,1),(3,0)],[(3,1,1,3),(3,1,0,0),(3,0,0,0),(3,3,0,3)],[(3,1,1,1,1,3),(3,1,1,1,0,0),(3,1,1,0,0,3),(3,1,0,0,0,0),(3,0,0,0,0,0),(3,3,1,1,3,3),(3,3,1,0,0,3),(3,3,0,0,0,3),(3,3,3,0,3,3)],[2,1,0,3]⟩,⟨[(4,1)],[(0,0,1,4)],[(0,0,1,1,1,4),(0,0,0,1,4,0)],[3,2,1,0,4]⟩,⟨[(5,2)],[(0,2,2,5)],[(1,1,2,2,5,0),(0,2,2,2,2,5)],[4,3,2,1,0,5]⟩,⟨[(3,6)],[],[],[5,4,3,2,1,0,6]⟩,⟨[],[(1,4,0,7)],[(2,4,4,0,7,1)],[6,5,4,3,1,0,7]⟩,⟨[(4,7)],[(4,6,6,7),(4,4,7,1)],[(4,6,6,6,6,7),(4,4,6,6,7,4),(4,4,6,6,7,1),(4,4,4,7,1,4),(2,4,4,7,1,0)],[]⟩]⟩,
  ⟨2,[23,13,27,22,29],[7,0,2,1,6,12,3,18,23,29,34,33,35,5,30],[[1,3,2,6,6,13],[4,0,0,6,6,6],[5,0,0,0,6,6],[7,7,0,0,0,8],[7,7,7,0,0,9],[14,7,7,11,10,12]],[[0,0,0,0,1,0],[0,0,1,1,1,2],[0,1,1,2,2,2],[0,1,2,2,3,0],[1,1,2,3,3,0],[0,2,2,0,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[],[],[1,0,2]⟩,⟨[(3,2)],[(3,0,2,2)],[(3,0,2,2,2,2)],[2,1,0,3]⟩,⟨[(4,3)],[(2,0,3,4)],[(2,0,1,3,3,4)],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,4,4,5)],[(3,1,4,4,5,0),(0,4,4,4,4,5)],[4,2,1,0,5]⟩,⟨[(4,5),(5,4)],[(4,5,4,4),(3,5,5,4),(5,5,5,4)],[(4,4,5,4,4,4),(4,5,4,4,4,4),(4,5,5,5,4,4),(3,5,5,4,4,4),(3,5,5,5,5,4),(2,3,5,5,4,4),(5,5,5,4,4,4),(5,5,5,5,4,5),(5,5,5,5,5,4)],[4,1,0,5]⟩,⟨[(3,4),(4,3)],[(3,3,3,4),(1,3,4,4),(4,3,4,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,4,4,4),(2,3,3,4,4,1),(1,3,3,3,4,4),(1,3,4,4,4,4),(4,3,3,3,4,4),(4,3,4,4,4,4),(4,4,3,4,4,4)],[3,0,4]⟩,⟨[(2,3)],[(1,1,3,2)],[(2,1,1,3,2,2),(1,1,1,3,2,1)],[2,1,0,3]⟩,⟨[(3,4)],[(3,0,4,3)],[(3,3,0,4,3,3),(2,2,0,4,3,3)],[3,2,1,0,4]⟩,⟨[(4,5)],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(5,5,0,6),(3,5,6,3)],[(5,5,5,0,6,5),(5,5,5,6,3,3),(3,5,5,0,6,3),(3,3,5,6,3,3)],[5,4,3,2,1,0,6]⟩,⟨[],[(6,2,7,1)],[(6,6,2,7,1,0),(6,3,2,7,1,6)],[5,4]⟩,⟨[],[(1,2,1,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1)],[0]⟩,⟨[],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[]⟩]⟩
]

def certs6 : List OrbCert := [
  ⟨8,[22,59,45,54,27,45],[3,2,0,14,35,42,18,5,20,27,33,45,48],[[2,2,1,0,0,7,7],[2,2,0,0,0,7,7],[3,0,0,0,6,6,8],[0,0,0,6,6,6,9],[0,0,6,6,6,10,10],[4,6,6,6,10,10,10],[5,6,6,11,10,10,12]],[[0,1,0,0,1,0,1],[1,1,2,1,1,1,1],[0,3,2,2,0,1,0],[4,3,3,2,1,1,0],[4,4,3,2,2,0,1],[0,4,3,3,2,1,1],[0,4,4,0,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,2,3,2),(2,2,3,1),(2,3,3,3),(1,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,1,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,2,3,3,3,1),(2,3,3,3,3,3),(1,3,3,3,3,0)],[2,3]⟩,⟨[(1,2),(2,0)],[(1,2,0,0),(1,2,2,1)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,2,1)],[1,0,2]⟩,⟨[(1,3)],[(0,0,3,1)],[(2,0,0,3,1,1),(0,0,0,3,1,0)],[1,0,3]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[(2,3)],[(2,2,3,2),(2,0,3,3),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,0,3,3,2),(2,2,3,3,3,2),(2,1,0,3,3,2),(2,0,3,3,3,3),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[22,59,45,54,27,46],[3,2,0,14,5,20,18,27,33,44,35,45,48],[[2,2,1,0,0,4,4],[2,2,0,0,0,4,4],[3,0,0,0,6,6,5],[0,0,0,6,6,6,7],[0,0,6,6,6,8,8],[10,10,6,6,8,8,8],[10,10,9,11,8,8,12]],[[0,1,0,0,1,0,1],[1,1,2,1,1,1,1],[0,3,2,2,0,1,0],[4,3,3,2,1,1,0],[4,4,3,2,2,0,1],[0,1,3,3,2,1,1],[1,1,0,0,2,2,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1]⟩,⟨[(0,1)],[(0,1,1,0)],[(0,0,1,1,0,0),(0,1,1,1,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3),(3,0)],[(2,2,3,2),(2,1,3,3),(2,3,3,3),(1,1,0,3)],[(2,2,2,3,2,2),(2,2,1,3,3,2),(2,2,3,3,3,2),(2,1,1,0,3,3),(2,1,1,3,3,2),(2,1,3,3,3,3),(2,3,3,3,3,3),(1,1,1,0,3,1)],[2,1,0,3]⟩,⟨[(0,4)],[(0,1,4,0)],[(2,2,1,4,0,0),(0,0,1,4,0,0)],[3,1,0,4]⟩,⟨[(1,4)],[(1,1,4,1),(1,0,4,4),(1,4,4,4)],[(1,2,0,4,4,1),(1,1,1,4,1,1),(1,1,0,4,4,1),(1,1,4,4,4,1),(1,0,4,4,4,4),(1,4,4,4,4,4)],[3,1,4]⟩,⟨[(1,3)],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,2)],[(3,3,4,4),(3,2,2,4),(4,2,0,4)],[(3,3,3,4,4,3),(3,3,2,2,4,3),(3,3,2,2,4,4),(3,3,4,4,4,4),(3,2,2,2,2,4),(3,2,2,0,4,4),(4,4,2,0,4,4)],[2,1,0,4]⟩,⟨[(3,4)],[(3,3,4,1),(3,2,2,4)],[(3,3,3,4,1,3),(3,3,2,2,4,3),(3,3,2,2,4,1),(3,2,2,2,2,4),(0,3,3,4,1,0)],[]⟩]⟩,
  ⟨8,[22,59,45,55,26,47],[3,2,0,14,21,28,18,5,20,27,33,45,44,43,42,48],[[2,2,1,0,0,7,7],[2,2,0,0,0,7,7],[3,0,0,0,6,6,8],[4,0,0,6,6,6,9],[5,5,6,6,6,10,10],[5,5,6,6,10,10,10],[14,13,12,11,10,10,15]],[[0,1,0,0,1,0,1],[1,1,2,1,1,1,1],[0,3,2,2,0,1,0],[0,3,3,2,1,1,0],[0,1,3,2,2,0,1],[1,1,3,3,2,1,1],[0,0,0,0,2,2,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2)],[(0,0,1,1,1,2),(0,0,0,1,2,0)],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(1,1,2,2,3,0),(0,2,2,2,2,3)],[2,0,3]⟩,⟨[(2,3)],[(0,2,3,3)],[(1,2,2,3,3,0),(0,2,3,3,3,3)],[2,0,3]⟩,⟨[(2,3),(0,3)],[(2,2,3,2),(2,2,3,0),(2,3,3,3),(0,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,0,2),(2,2,3,3,0,0),(2,2,3,3,3,2),(2,2,3,3,3,0),(2,3,3,3,3,3),(1,2,2,3,0,0),(0,0,3,3,0,0),(0,3,3,3,3,0)],[2,0,3]⟩,⟨[(2,3),(3,0)],[(2,3,0,0),(2,3,3,2)],[(2,2,3,0,0,2),(2,2,3,3,2,2),(2,3,0,0,0,0),(2,3,3,0,0,2),(2,3,3,3,3,2)],[2,1,0,3]⟩,⟨[(1,4)],[(0,0,4,1)],[(3,0,0,4,1,1),(0,0,0,4,1,0)],[2,1,0,4]⟩,⟨[(2,4)],[(2,0,4,2)],[(2,2,0,4,2,2),(1,1,0,4,2,2)],[3,2,0,4]⟩,⟨[(2,4)],[(2,2,4,2),(2,0,4,4),(2,4,4,4)],[(2,2,2,4,2,2),(2,2,0,4,4,2),(2,2,4,4,4,2),(2,1,0,4,4,2),(2,0,4,4,4,4),(2,4,4,4,4,4)],[3,2,4]⟩,⟨[(1,3)],[(1,0,0,3)],[(1,1,0,0,3,1),(1,0,0,0,0,3)],[2,1,0,3]⟩,⟨[(2,4)],[(2,2,0,4)],[(2,2,2,0,4,2),(2,2,1,1,0,4)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,3,0,5)],[(4,3,3,1,0,5),(4,3,3,0,5,4)],[]⟩]⟩,
  ⟨8,[22,59,45,55,29,43],[18,5,27,20,33,3,29,14,21,28,35,0,42,43,2,48],[[11,11,14,5,5,1,1],[11,11,5,5,5,1,1],[7,5,5,5,0,0,3],[8,5,5,0,0,0,2],[9,6,6,0,0,4,4],[10,6,6,6,4,4,4],[12,13,6,6,4,4,15]],[[0,1,0,0,1,0,1],[1,1,2,1,1,1,1],[0,3,2,2,0,1,0],[0,3,3,2,1,1,0],[0,0,1,2,2,0,1],[0,1,1,2,2,1,1],[0,0,2,2,2,2,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,1,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,1,4,4,3),(3,3,4,4,4,3),(3,1,4,4,4,4),(3,0,1,4,4,3),(3,4,4,4,4,4)],[3,2,0,4]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,1,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,0,4]⟩,⟨[(2,3),(0,3),(3,2),(3,1)],[(2,2,1,3),(0,2,2,3),(0,0,3,3),(3,2,3,3),(3,1,1,3)],[(2,2,2,1,3,2),(2,2,1,1,1,3),(2,2,1,1,3,3),(0,2,2,2,2,3),(0,2,2,3,3,3),(0,0,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,2,1,3,3),(3,2,3,3,3,3),(3,1,1,1,1,3),(3,3,2,3,3,3),(3,3,1,1,3,3)],[]⟩]⟩,
  ⟨2,[27,45,54,27,45,54],[26,20,5,44,4,2,28,0,1,7,41,47,48],[[7,8,5,5,4,2,2],[9,5,5,5,2,2,2],[5,5,5,2,2,2,1],[5,5,2,2,2,0,0],[6,2,2,2,0,0,0],[2,2,2,0,0,0,10],[2,2,3,0,0,11,12]],[[0,0,0,1,0,0,1],[0,2,1,1,2,1,1],[3,2,2,3,2,2,0],[3,3,4,3,3,0,1],[0,5,4,4,2,1,1],[6,5,5,3,2,2,0],[6,6,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,2,1,2),(2,2,0,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,2,1,2,2),(2,2,2,0,2,2)],[1,2]⟩,⟨[(0,2)],[(0,1,1,2),(0,0,2,0)],[(0,1,1,1,1,2),(0,0,1,1,2,0),(0,0,0,2,0,0)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1)],[(3,1,1,1,1,1)],[2,1,0,3]⟩,⟨[(4,2)],[(1,0,2,4),(4,2,2,2)],[(1,0,2,2,2,4),(4,2,2,2,2,2)],[3]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[27,45,54,27,45,55],[26,20,5,44,43,42,35,28,2,4,0,1,7,41,47,48],[[10,11,8,8,9,2,2],[12,8,8,8,2,2,2],[8,8,8,2,2,2,1],[8,8,2,2,2,0,0],[7,2,2,2,0,0,0],[6,2,2,0,0,0,13],[5,4,3,0,0,14,15]],[[0,0,0,1,0,0,1],[0,2,1,1,2,1,1],[3,2,2,3,2,2,0],[3,3,4,3,3,0,1],[0,5,4,4,2,1,1],[0,5,5,3,2,2,0],[0,0,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,2,1,2),(2,2,0,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,2,1,2,2),(2,2,2,0,2,2)],[1,2]⟩,⟨[(0,2)],[(0,1,1,2)],[(0,1,1,1,1,2),(0,0,1,1,2,0)],[1,0,2]⟩,⟨[(1,3)],[(1,1,0,3)],[(1,1,2,2,0,3),(1,1,1,0,3,1)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,3)],[(5,3,1,0)],[(5,3,3,2,1,0)],[4,3,1,0,5]⟩,⟨[(5,3)],[(5,3,3,0)],[(5,3,3,3,3,0),(5,3,3,2,1,0)],[4,3,0,5]⟩,⟨[(4,2)],[(4,2,2,2),(4,4,2,0),(4,4,2,4)],[(4,2,2,2,2,2),(4,4,2,2,2,0),(4,4,2,2,2,4),(4,4,2,2,1,0),(4,4,4,2,0,4),(4,4,4,2,4,4)],[3,2,4]⟩,⟨[(3,1)],[(0,3,1,0),(3,1,1,1)],[(0,0,3,1,0,0),(0,3,1,1,1,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1)],[(3,1,1,1,1,1)],[2,1,0,3]⟩,⟨[(4,2)],[(1,0,2,4),(4,2,2,2)],[(1,0,2,2,2,4),(4,2,2,2,2,2)],[3]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[27,45,54,27,46,53],[5,4,2,28,26,20,42,0,1,7,41,47,48],[[7,8,2,2,1,0,0],[9,2,2,2,0,0,0],[2,2,2,0,0,0,5],[2,2,0,0,0,4,4],[3,3,0,0,4,4,4],[3,3,3,4,4,4,10],[6,3,3,4,4,11,12]],[[0,0,0,1,0,0,1],[0,2,1,1,2,1,1],[3,2,2,3,2,2,0],[3,3,4,3,3,0,1],[0,1,4,4,2,1,1],[1,1,2,3,2,2,0],[0,2,2,3,3,0,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(1,2),(0,2),(2,1)],[(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3)],[(2,2,3,2),(2,2,3,0),(2,3,3,3),(0,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,0,2),(2,2,3,3,0,0),(2,2,3,3,3,2),(2,2,3,3,3,0),(2,3,3,3,3,3),(0,2,2,3,0,0),(0,0,3,3,0,0),(0,3,3,3,3,0)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,4,0,0)],[(3,3,3,4,3,3),(3,3,4,0,0,3),(3,4,0,0,0,0)],[2,1,0]⟩,⟨[],[(1,1,1,3)],[(1,1,1,1,1,3),(1,1,1,1,3,1)],[2,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,2)],[(3,2,2,2)],[(3,2,2,2,2,2)],[2,1,0,3]⟩,⟨[(4,3)],[(1,0,3,4),(4,3,3,3)],[(1,0,3,3,3,4),(4,3,3,3,3,3)],[2]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[27,45,55,29,43,62],[5,4,2,22,28,21,14,7,0,1,35,44,45,26,46,47,41,48,20],[[8,9,2,2,1,0,0],[7,2,2,2,0,0,0],[6,2,2,0,0,0,18],[5,3,3,0,0,13,13],[4,3,3,3,13,13,13],[10,10,3,3,13,13,16],[10,10,11,12,14,15,17]],[[0,0,0,1,0,0,1],[0,2,1,1,2,1,1],[0,2,2,3,2,2,0],[0,0,1,3,3,0,1],[0,1,1,2,2,1,1],[0,1,2,2,2,2,0],[1,1,0,0,0,0,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(1,2),(0,2),(2,1)],[(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(3,0)],[],[],[2,1,0,3]⟩,⟨[(4,1)],[(4,1,1,0)],[(4,1,1,1,1,0)],[3,2,1,0,4]⟩,⟨[(5,3)],[(5,3,2,0)],[(5,3,3,2,2,0),(5,3,2,2,1,0)],[4,3,2,1,0,5]⟩,⟨[(6,4)],[(6,4,4,0)],[(6,4,4,4,4,0),(6,4,4,3,1,0)],[5,4,3,2,1,0,6]⟩,⟨[],[],[],[6,5,4,3,2,1,0,7]⟩,⟨[(8,6)],[(0,8,6,1),(8,6,6,6)],[(0,8,6,6,6,1),(0,8,6,6,2,1),(8,6,6,6,6,6)],[7,5,4,3]⟩,⟨[(2,4),(4,2)],[(2,2,2,4),(1,2,4,4)],[(2,2,2,2,2,4),(2,2,2,2,4,2),(1,2,2,2,4,4),(1,2,4,4,4,4),(0,2,2,4,4,1)],[3,2,4]⟩,⟨[(1,3)],[(0,1,3,0)],[(1,1,1,3,0,0),(0,0,1,3,0,0)],[2,1,0,3]⟩,⟨[(2,4)],[(2,2,4,0)],[(2,2,2,4,0,2),(1,2,2,4,0,1)],[3,2,0,4]⟩,⟨[(3,4),(2,4)],[(3,3,4,3),(3,3,4,2),(3,4,4,4),(2,4,4,2)],[(3,3,3,4,3,3),(3,3,3,4,2,3),(3,3,4,4,2,2),(3,3,4,4,4,3),(3,3,4,4,4,2),(3,4,4,4,4,4),(2,3,3,4,2,2),(2,2,4,4,2,2),(2,4,4,4,4,2)],[]⟩]⟩,
  ⟨4,[27,54,45,27,54,45],[7,21,28,45,42,0,1,2,41,48,4,5,20],[[5,6,7,7,10,11,11],[0,0,7,7,7,11,11],[0,0,0,7,7,7,12],[1,0,0,0,7,7,7],[2,2,0,0,0,7,7],[2,2,2,0,0,0,8],[4,2,2,3,0,0,9]],[[0,0,0,1,0,0,1],[0,1,1,1,2,1,1],[1,1,2,2,2,3,0],[0,2,2,3,3,3,4],[0,1,3,3,4,4,4],[1,1,2,4,4,5,0],[0,2,2,0,5,5,0]],.exact [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[1,0]⟩,⟨[],[(0,0,0,2)],[(0,0,0,0,0,2),(0,0,0,0,2,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,2,1,1)],[(0,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2),(3,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(2,3,3,3,2,2),(1,0,3,3,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2),(3,3,3,2,2,2),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,3]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[1]⟩,⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[]⟩]⟩,
  ⟨8,[27,54,45,59,22,61],[2,4,5,20,27,33,7,0,1,48,47,46,45,28,21,42],[[7,8,0,0,1,2,2],[6,6,0,0,0,2,2],[6,6,6,0,0,0,3],[14,6,6,6,0,0,4],[13,13,6,6,6,5,5],[13,13,13,6,6,5,5],[15,13,13,12,11,10,9]],[[0,0,0,1,0,0,1],[0,1,1,1,2,1,1],[1,1,2,2,2,3,0],[0,2,2,3,3,3,0],[0,1,3,3,4,0,1],[1,1,2,4,4,1,1],[0,2,2,0,0,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[(2,3)],[(2,0,3,3)],[(2,1,0,3,3,2),(2,0,3,3,3,3)],[2,0,3]⟩,⟨[(2,3),(3,2),(3,0)],[(2,2,2,3),(2,2,0,3),(3,2,3,3),(3,0,0,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,0,3,2),(2,2,2,3,3,3),(2,2,1,0,0,3),(2,2,0,0,3,3),(3,2,2,2,3,3),(3,2,2,0,3,3),(3,2,3,3,3,3),(3,0,0,0,0,3),(3,3,2,3,3,3),(3,3,0,0,3,3)],[2,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(4,1)],[(0,4,1,1),(4,3,3,1)],[(0,4,3,3,1,1),(0,4,1,1,1,1),(4,3,3,3,3,1),(4,3,3,1,1,1)],[2,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,0,3)],[(2,2,2,0,3,2)],[2,1,0,3]⟩,⟨[(2,4)],[(2,3,0,4)],[(2,3,3,1,0,4),(2,3,3,0,4,2)],[3,2,0,4]⟩,⟨[(2,4)],[(2,2,0,4)],[(2,2,3,1,0,4),(2,2,2,0,4,2)],[2,0,4]⟩,⟨[(2,3),(3,2)],[(2,2,2,3),(3,2,0,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,0,3,3),(2,2,2,3,3,3),(3,2,2,2,3,3),(3,2,2,1,0,3),(3,2,3,3,3,3),(3,3,2,0,3,3),(3,3,2,3,3,3)],[2,3]⟩,⟨[(2,1)],[(1,1,1,2),(2,1,0,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,0,0,2),(2,1,1,1,0,0),(2,1,0,0,0,0)],[0]⟩,⟨[],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[]⟩]⟩,
  ⟨8,[27,54,45,59,46,53],[7,21,28,32,2,0,1,20,27,34,41,5,47,48,4,42],[[5,6,4,4,14,11,11],[0,0,4,4,4,11,11],[0,0,0,4,4,4,7],[1,0,0,0,4,4,8],[2,2,0,0,3,3,9],[2,2,2,3,3,3,10],[15,2,2,3,3,12,13]],[[0,0,0,1,0,0,1],[0,1,1,1,2,1,1],[1,1,2,2,2,3,0],[0,2,2,3,3,3,0],[0,1,3,3,0,1,0],[1,1,2,2,1,1,0],[0,2,2,2,2,0,0]],.soundZero [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2),(0,2)],[(1,1,2,0),(1,2,2,2),(0,2,2,0)],[(1,1,1,2,0,1),(1,1,2,2,0,0),(1,1,2,2,2,0),(1,2,2,2,2,2),(0,1,1,2,0,0),(0,0,2,2,0,0),(0,2,2,2,2,0)],[1,0,2]⟩,⟨[(2,3),(3,2),(3,0)],[(2,3,2,2),(2,3,0,2),(3,3,0,0),(3,3,3,2)],[(2,2,3,2,2,2),(2,2,3,0,2,2),(2,3,2,2,2,2),(2,3,0,0,0,2),(2,3,3,0,0,2),(2,3,3,3,2,2),(3,3,0,0,0,0),(3,3,3,2,2,2),(3,3,3,0,2,2),(3,3,3,0,0,3),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,5,4,4),(5,1,1,4)],[(0,5,4,4,4,4),(0,5,1,1,4,4),(5,1,1,4,4,4),(5,1,1,1,1,4)],[3,2,1]⟩,⟨[(0,3)],[],[],[2,1,0,3]⟩,⟨[(1,4)],[(1,0,4,1)],[(1,1,0,4,1,1)],[3,2,1,0,4]⟩,⟨[(3,5)],[(2,0,5,3)],[(2,2,0,5,3,3),(2,1,0,5,3,2)],[]⟩]⟩,
  ⟨4,[29,55,45,59,22,61],[10,4,3,5,1,15,27,20,33,0,7,14,21,28,45,46,47,48,42],[[9,4,4,2,1,3,3],[10,4,4,0,0,3,3],[11,5,5,0,0,0,7],[12,5,5,5,0,0,6],[13,13,5,5,5,8,8],[13,13,13,5,5,8,8],[18,13,13,14,15,16,17]],[[0,0,1,0,0,0,1],[0,1,1,0,1,1,1],[0,0,1,1,1,2,0],[0,1,1,2,2,2,0],[0,1,2,2,3,0,1],[1,1,2,3,3,1,1],[0,2,2,0,0,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(2,1)],[(2,0,1,1)],[(2,0,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(1,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(1,3,3,2,2,2),(1,3,3,3,3,2),(0,1,3,3,2,2)],[2,1,0,3]⟩,⟨[(4,3)],[(4,1,3,4)],[(4,1,2,3,3,4),(4,4,1,3,4,4)],[3,1,0,4]⟩,⟨[(3,4),(0,4),(4,3)],[(3,3,3,4),(0,3,3,4),(0,0,4,4),(4,3,4,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,4,4,4),(0,3,3,3,3,4),(0,3,3,4,4,4),(0,2,3,3,4,0),(0,0,3,3,4,4),(0,0,0,4,4,0),(0,0,4,4,4,4),(4,3,3,3,4,4),(4,3,4,4,4,4),(4,4,3,4,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,5,0,4),(3,3,5,4)],[(4,4,5,0,4,4),(4,3,3,5,4,4),(3,3,3,5,4,3),(3,3,5,0,4,4)],[4,2,1,0,5]⟩,⟨[(4,5),(2,5)],[(4,4,5,2),(4,1,5,5),(2,5,5,2)],[(4,4,4,5,2,4),(4,4,1,5,5,2),(4,4,5,5,2,2),(4,1,5,5,5,5),(4,0,1,5,5,4),(2,4,4,5,2,2),(2,2,5,5,2,2),(2,5,5,5,5,2)],[]⟩]⟩,
  ⟨8,[29,55,45,59,46,53],[1,0,7,14,15,21,28,3,10,4,5,32,20,27,34,41,47,48,42],[[1,0,0,7,9,10,10],[2,0,0,8,8,10,10],[3,4,4,8,8,8,12],[5,4,4,4,8,8,13],[6,6,4,4,11,11,14],[6,6,6,11,11,11,15],[18,6,6,11,11,16,17]],[[0,0,1,0,0,0,1],[0,1,1,0,1,1,1],[0,0,1,1,1,2,0],[0,1,1,2,2,2,0],[0,1,2,2,0,1,0],[1,1,2,2,1,1,0],[0,2,2,2,2,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(0,4)],[(3,3,4,4),(1,3,4,0)],[(3,3,3,4,4,3),(3,3,4,4,4,4),(2,3,3,4,0,1),(1,3,3,4,4,0)],[3,1,0,4]⟩,⟨[(4,0)],[(1,0,0,4)],[(2,3,0,0,4,1),(1,0,0,0,0,4)],[3,1,0,4]⟩,⟨[(1,4),(4,1)],[(1,1,1,4),(0,1,4,4),(4,1,4,4)],[(2,1,1,4,4,0),(1,1,1,1,1,4),(1,1,1,1,4,1),(1,1,1,4,4,4),(0,1,1,1,4,4),(0,1,4,4,4,4),(4,1,4,4,4,4),(4,4,1,4,4,4)],[3,1,4]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(2,4),(0,4),(4,2)],[(3,0,4,3),(3,4,4,2),(2,4,2,2),(4,4,4,2)],[(3,3,0,4,3,3),(3,3,4,4,2,2),(3,0,4,4,2,3),(3,4,4,2,2,2),(3,4,4,4,4,2),(2,2,4,2,2,2),(2,4,2,2,2,2),(2,4,4,4,2,2),(4,4,4,4,2,4),(4,4,4,4,4,2)],[3,2,1,0,4]⟩,⟨[(5,0)],[(1,5,0,0)],[(4,1,5,0,0,4),(1,5,0,0,0,0)],[3,2,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,5,1,1),(0,5,5,1)],[(2,0,5,5,1,1),(1,1,5,1,1,1),(1,5,1,1,1,1),(0,5,5,1,1,1),(0,5,5,5,5,1)],[4,3,1,5]⟩,⟨[(3,4),(2,4),(1,4)],[(3,3,4,2),(3,1,4,3),(3,4,4,4),(2,4,4,2),(1,1,4,4)],[(3,3,3,4,2,3),(3,3,1,4,3,3),(3,3,4,4,2,2),(3,3,4,4,4,2),(3,1,1,4,4,3),(3,1,4,4,4,3),(3,4,4,4,4,4),(2,3,3,4,2,2),(2,2,4,4,2,2),(2,4,4,4,4,2),(1,1,1,4,3,3),(1,1,1,4,4,1),(1,1,4,4,4,4)],[]⟩]⟩,
  ⟨4,[31,53,46,59,45,55],[23,28,42,35,43,44,8,32,10,4,3,2,1,0,7,5,20,27,34,41,47,48],[[13,12,11,10,9,15,15],[14,6,6,8,8,15,15],[6,6,6,8,8,8,16],[6,6,0,0,8,8,17],[1,0,0,0,7,7,18],[3,0,0,7,7,7,19],[2,4,5,7,7,20,21]],[[0,0,0,0,0,0,1],[0,0,1,0,1,1,1],[2,1,1,1,1,2,0],[2,2,0,1,2,2,0],[0,2,1,1,0,1,0],[0,2,2,2,1,1,0],[0,0,0,2,2,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,2)],[(1,2,2,3)],[(1,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,1)],[(2,3,3,4,1,0)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,0)],[(4,4,4,5,0,4),(1,4,4,5,0,2)],[4,3,1,0,5]⟩,⟨[(5,4)],[(5,4,4,4),(5,5,4,3),(5,5,4,5)],[(5,4,4,4,4,4),(5,5,4,4,4,3),(5,5,4,4,4,5),(5,5,4,4,2,3),(5,5,5,4,3,5),(5,5,5,4,5,5)],[4,1,0,5]⟩,⟨[(3,4)],[(3,3,4,3),(3,4,4,1),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,4,4,1,3),(3,3,4,4,1,2),(3,3,4,4,4,3),(3,4,4,4,4,1),(3,4,4,4,4,4)],[3,0,4]⟩,⟨[(2,3),(1,3),(3,2),(3,0)],[(2,3,0,2),(1,3,2,2),(1,3,3,1),(3,3,0,0),(3,3,3,2)],[(2,2,3,0,2,2),(2,3,0,0,0,2),(2,3,3,0,0,2),(1,1,3,2,2,1),(1,1,3,3,1,1),(1,3,2,2,2,2),(1,3,3,2,2,1),(1,3,3,3,2,2),(1,3,3,3,3,1),(3,3,0,0,0,0),(3,3,3,0,2,2),(3,3,3,0,0,3),(3,3,3,3,2,3),(3,3,3,3,3,2)],[]⟩]⟩,
  ⟨4,[43,29,54,27,45,55],[17,4,2,28,35,42,43,44,26,6,0,1,7,41,47,48],[[10,11,2,2,1,1,9],[12,2,2,2,1,1,1],[2,2,2,0,0,1,1],[2,2,0,0,0,8,8],[3,0,0,0,8,8,8],[4,0,0,8,8,8,13],[5,6,7,8,8,14,15]],[[0,0,0,1,0,1,0],[0,2,1,1,1,1,2],[3,2,2,0,1,2,2],[3,3,2,1,1,0,1],[0,3,2,2,2,1,1],[0,3,3,3,2,2,0],[0,0,0,3,3,0,0]],.soundZero [⟨[(0,1),(1,0)],[(1,1,1,0)],[(1,1,1,1,0,1),(1,1,1,1,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(3,2)],[(0,0,2,3)],[(0,0,2,2,2,3),(0,0,0,2,3,0)],[2,1,0,3]⟩,⟨[(4,3)],[(0,3,3,4)],[(1,1,3,3,4,0),(0,3,3,3,3,4)],[3,2,1,0,4]⟩,⟨[],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(1,5,6,0)],[(2,5,5,6,0,1)],[5,4,3,1,0,6]⟩,⟨[(5,6)],[(5,5,6,0)],[(5,5,5,6,0,5),(2,5,5,6,0,1)],[5,4,3,0,6]⟩,⟨[(4,5),(3,5)],[(4,4,5,4),(4,3,5,4),(4,5,5,0),(4,5,5,5),(3,3,5,5)],[(4,4,4,5,4,4),(4,4,3,5,4,4),(4,4,5,5,0,4),(4,4,5,5,0,1),(4,4,5,5,5,4),(4,3,3,5,5,4),(4,3,5,5,5,4),(4,5,5,5,5,0),(4,5,5,5,5,5),(3,3,3,5,4,4),(3,3,3,5,5,3),(3,3,5,5,5,5)],[]⟩]⟩,
  ⟨2,[43,29,54,27,46,53],[17,4,2,28,26,6,42,0,1,7,41,47,48],[[7,8,2,2,1,1,5],[9,2,2,2,1,1,1],[2,2,2,0,0,1,1],[2,2,0,0,0,4,4],[3,3,0,0,4,4,4],[3,3,3,4,4,4,10],[6,3,3,4,4,11,12]],[[0,0,0,1,0,1,0],[0,2,1,1,1,1,2],[3,2,2,0,1,2,2],[3,3,2,1,1,0,1],[0,1,2,2,2,1,1],[1,1,2,3,2,2,0],[0,2,2,3,3,0,0]],.soundZero [⟨[(0,1),(1,0)],[(1,1,1,0)],[(1,1,1,1,0,1),(1,1,1,1,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(0,2,2,3),(0,0,3,3),(3,2,3,3)],[(0,2,2,2,2,3),(0,2,2,3,3,3),(0,0,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(2,4),(0,4)],[(3,3,4,3),(3,3,4,0),(3,2,4,3),(3,4,4,4),(2,2,4,4),(0,4,4,0)],[(3,3,3,4,3,3),(3,3,3,4,0,3),(3,3,2,4,3,3),(3,3,4,4,0,0),(3,3,4,4,4,3),(3,3,4,4,4,0),(3,2,2,4,4,3),(3,2,4,4,4,3),(3,4,4,4,4,4),(2,2,2,4,3,3),(2,2,2,4,4,2),(2,2,4,4,4,4),(0,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[]⟩]⟩,
  ⟨2,[55,45,27,54,45,59],[3,5,6,13,2,1,8,0,7,14,21,34,41,47,46,48,35,42,43],[[7,5,4,0,0,1,2],[8,6,6,0,0,0,3],[9,6,6,6,0,0,0],[10,10,6,6,6,0,0],[10,10,10,6,6,6,11],[16,10,10,10,6,6,12],[17,18,10,10,14,13,15]],[[0,0,0,0,1,0,0],[0,0,1,1,1,2,0],[0,1,1,2,2,2,3],[0,1,2,2,3,3,3],[1,1,2,3,3,4,0],[0,2,2,3,4,4,0],[0,0,3,3,0,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,2,2),(1,0,3,2)],[(2,2,3,2,2,2),(2,1,0,3,2,2),(2,3,2,2,2,2),(1,0,3,2,2,2)],[2]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3),(0,3),(3,2)],[(2,2,2,3),(1,2,2,3),(0,1,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,2,2,3),(1,2,2,3,3,3),(0,1,2,2,3,3),(0,1,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,1)],[(0,2,1,5)],[(0,2,3,1,1,5)],[4,2,1,0,5]⟩,⟨[(5,2)],[(0,2,2,5)],[(1,3,2,2,5,0),(0,2,2,2,2,5)],[4,2,0,5]⟩,⟨[(2,4),(4,2)],[(2,2,2,4),(0,2,4,4),(4,2,4,4)],[(2,2,2,2,2,4),(2,2,2,2,4,2),(2,2,2,4,4,4),(1,2,2,4,4,0),(0,2,2,2,4,4),(0,2,4,4,4,4),(4,2,2,2,4,4),(4,2,4,4,4,4),(4,4,2,4,4,4)],[3,2,4]⟩,⟨[(1,3)],[(2,2,3,1)],[(2,2,2,3,1,2),(1,2,2,3,1,1)],[2,1,0,3]⟩,⟨[(2,4)],[(2,0,4,2)],[(3,3,0,4,2,2),(2,2,0,4,2,2)],[2,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(3,4,5,3)],[(4,4,4,0,5,4),(4,4,4,5,3,3),(3,4,4,0,5,3),(3,3,4,5,3,3)],[4,3,2,1,0,5]⟩,⟨[],[(5,2,6,1)],[(5,5,2,6,1,0),(5,3,2,6,1,5)],[4]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩
]

def certs7 : List OrbCert := [
  ⟨8,[45,118,91,109,54,91,109],[38,59,21,31,23,6,4,48,56,3,1,24,0,55,62,63],[[12,10,10,9,6,6,5,5],[10,10,10,6,6,6,5,5],[10,10,6,6,6,2,2,4],[11,6,6,6,2,2,2,3],[6,6,6,2,2,2,0,0],[6,6,2,2,2,0,0,0],[7,2,2,2,0,0,0,13],[8,2,2,1,0,0,14,15]],[[0,0,1,0,0,1,0,1],[2,1,1,2,1,1,1,1],[2,2,3,2,2,0,1,0],[0,4,3,3,2,1,1,0],[5,4,4,3,2,2,0,1],[5,5,4,3,3,2,1,1],[0,5,4,4,3,2,2,0],[0,5,5,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,1,1,0),(2,2,1,2),(2,2,0,2)],[(2,1,1,1,1,1),(2,1,1,1,1,0),(2,2,1,1,1,2),(2,2,1,1,0,2),(2,2,2,1,2,2),(2,2,2,0,2,2)],[1,2]⟩,⟨[(0,2)],[(0,2,1,1)],[(0,0,2,1,1,0),(0,2,1,1,1,1)],[1,0,2]⟩,⟨[(1,3)],[(1,3,0,1)],[(1,1,3,0,1,1),(1,3,0,2,2,1)],[2,1,0,3]⟩,⟨[(4,2)],[(4,4,0,2)],[(4,4,0,1,2,2),(4,4,4,0,2,4)],[3,2,0,4]⟩,⟨[(4,2),(4,0)],[(4,2,2,2),(4,0,2,2),(4,0,0,4),(4,4,2,4)],[(4,2,2,2,2,2),(4,0,2,2,2,2),(4,0,0,2,2,4),(4,0,0,1,2,2),(4,0,0,0,0,4),(4,4,2,2,2,4),(4,4,0,2,2,4),(4,4,0,0,4,4),(4,4,4,2,4,4)],[3,2,4]⟩,⟨[(3,1)],[(0,0,1,3)],[(0,0,1,1,1,3),(0,0,0,1,3,0)],[2,1,0,3]⟩,⟨[],[(0,2,2,4)],[(1,1,2,2,4,0),(0,2,2,2,2,4)],[3,1]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[(2,0,0,0)],[(2,0,0,0,0,0)],[1]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[45,118,91,109,54,91,110],[21,6,31,23,4,38,58,48,59,3,1,24,0,55,62,63],[[12,10,10,9,4,4,1,1],[10,10,10,4,4,4,1,1],[10,10,4,4,4,0,0,3],[11,4,4,4,0,0,0,2],[4,4,4,0,0,0,5,5],[4,4,0,0,0,5,5,5],[7,7,0,0,5,5,5,13],[7,7,6,8,5,5,14,15]],[[0,0,1,0,0,1,0,1],[2,1,1,2,1,1,1,1],[2,2,3,2,2,0,1,0],[0,4,3,3,2,1,1,0],[5,4,4,3,2,2,0,1],[5,5,4,3,3,2,1,1],[0,1,4,4,3,2,2,0],[1,1,0,0,3,3,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,0,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,3),(3,2,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,2,4,4,3),(3,3,4,4,4,3),(3,2,4,4,4,4),(3,1,2,4,4,3),(3,4,4,4,4,4)],[3,0,4]⟩,⟨[(2,3)],[],[],[2,1,0,3]⟩,⟨[(2,4),(4,3)],[(2,3,3,4),(2,2,4,4),(4,3,0,4)],[(2,3,3,3,3,4),(2,3,3,0,4,4),(2,2,3,3,4,2),(2,2,3,3,4,4),(2,2,2,4,4,2),(2,2,4,4,4,4),(4,4,3,0,4,4)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,1),(4,2,2,5)],[(4,4,4,5,1,4),(4,4,2,2,5,4),(4,4,2,2,5,1),(4,2,2,2,2,5),(0,4,4,5,1,0)],[]⟩]⟩,
  ⟨8,[45,118,91,109,55,90,111],[4,3,1,24,32,40,21,6,23,31,38,59,58,57,56,0,55,62,63],[[15,2,2,1,0,0,7,7],[2,2,2,0,0,0,7,7],[2,2,0,0,0,6,6,8],[3,0,0,0,6,6,6,9],[4,0,0,6,6,6,10,10],[5,5,6,6,6,10,10,10],[5,5,6,6,10,10,10,16],[14,13,12,11,10,10,17,18]],[[0,0,1,0,0,1,0,1],[2,1,1,2,1,1,1,1],[2,2,3,2,2,0,1,0],[0,4,3,3,2,1,1,0],[0,4,4,3,2,2,0,1],[0,1,4,3,3,2,1,1],[1,1,4,4,3,2,2,0],[0,0,0,0,3,3,0,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2)],[(0,0,1,1,1,2),(0,0,0,1,2,0)],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(1,1,2,2,3,0),(0,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,4)],[(1,3,3,4,4,0),(0,3,4,4,4,4)],[3,2,0,4]⟩,⟨[(3,4),(0,4)],[(3,3,4,3),(3,3,4,0),(3,4,4,4),(0,4,4,0)],[(3,3,3,4,3,3),(3,3,3,4,0,3),(3,3,4,4,0,0),(3,3,4,4,4,3),(3,3,4,4,4,0),(3,4,4,4,4,4),(1,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[3,2,0,4]⟩,⟨[(3,4),(4,0)],[(3,4,0,0),(3,4,4,3)],[(3,3,4,0,0,3),(3,3,4,4,3,3),(3,4,0,0,0,0),(3,4,4,0,0,3),(3,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(1,5)],[(0,0,5,1)],[(4,0,0,5,1,1),(0,0,0,5,1,0)],[3,2,1,0,5]⟩,⟨[(2,5)],[(2,0,5,2)],[(2,2,0,5,2,2),(1,1,0,5,2,2)],[4,3,2,0,5]⟩,⟨[(2,5)],[(2,2,5,2),(2,0,5,5),(2,5,5,5)],[(2,2,2,5,2,2),(2,2,0,5,5,2),(2,2,5,5,5,2),(2,1,0,5,5,2),(2,0,5,5,5,5),(2,5,5,5,5,5)],[4,3,2,5]⟩,⟨[(1,4)],[(1,0,0,4)],[(1,1,0,0,4,1),(1,0,0,0,0,4)],[3,2,1,0,4]⟩,⟨[(2,5)],[(2,2,0,5)],[(2,2,2,0,5,2),(2,2,1,1,0,5)],[4,3,2,1,0,5]⟩,⟨[(4,6)],[(4,3,0,6)],[(4,3,3,1,0,6),(4,3,3,0,6,4)],[]⟩]⟩,
  ⟨8,[45,118,91,109,55,93,107],[21,6,31,23,38,4,41,24,32,40,48,56,57,1,3,0,55,62,63],[[15,13,13,14,5,5,1,1],[13,13,13,5,5,5,1,1],[13,13,5,5,5,0,0,3],[7,5,5,5,0,0,0,2],[8,5,5,0,0,0,4,4],[9,6,6,0,0,4,4,4],[10,6,6,6,4,4,4,16],[11,12,6,6,4,4,17,18]],[[0,0,1,0,0,1,0,1],[2,1,1,2,1,1,1,1],[2,2,3,2,2,0,1,0],[0,4,3,3,2,1,1,0],[0,4,4,3,2,2,0,1],[0,0,1,3,3,2,1,1],[0,1,1,2,3,2,2,0],[0,0,2,2,3,3,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,1,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,1,4,4,3),(3,3,4,4,4,3),(3,1,4,4,4,4),(3,0,1,4,4,3),(3,4,4,4,4,4)],[3,2,0,4]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,1,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,0,4]⟩,⟨[(2,3),(0,3),(3,2),(3,1)],[(2,2,1,3),(0,2,2,3),(0,0,3,3),(3,2,3,3),(3,1,1,3)],[(2,2,2,1,3,2),(2,2,1,1,1,3),(2,2,1,1,3,3),(0,2,2,2,2,3),(0,2,2,3,3,3),(0,0,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,2,1,3,3),(3,2,3,3,3,3),(3,1,1,1,1,3),(3,3,2,3,3,3),(3,3,1,1,3,3)],[]⟩]⟩,
  ⟨2,[53,110,91,54,109,59,86],[18,1,3,46,24,0,63,5,6,23,40,48,58],[[5,1,1,2,2,7,8,8],[1,1,1,2,2,2,8,8],[1,1,0,0,2,2,2,9],[4,4,0,0,0,2,2,2],[4,4,4,0,0,0,2,2],[10,4,4,4,0,0,3,3],[11,11,4,4,4,3,3,3],[11,11,12,4,4,3,3,6]],[[0,0,1,0,1,0,0,1],[2,1,1,1,1,2,1,1],[2,2,0,1,2,2,3,0],[0,1,1,1,2,3,3,4],[1,1,2,2,2,3,4,4],[0,2,2,3,3,3,0,1],[0,1,3,3,4,2,1,1],[1,1,0,4,4,2,2,0]],.soundZero [⟨[(1,0)],[(1,1,0,1)],[(1,1,1,0,1,1)],[0,1]⟩,⟨[(1,2),(0,2),(2,1)],[(1,2,1,1),(0,2,1,1),(0,2,2,0),(2,2,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,0,2,1,1,0),(0,0,2,2,0,0),(0,2,1,1,1,1),(0,2,2,1,1,0),(0,2,2,2,1,1),(0,2,2,2,2,0),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,0,2]⟩,⟨[(2,3),(0,3)],[(2,0,3,2),(2,3,3,3),(0,0,3,3)],[(2,2,0,3,2,2),(2,0,0,3,3,2),(2,0,3,3,3,2),(2,3,3,3,3,3),(0,0,0,3,2,2),(0,0,0,3,3,0),(0,0,3,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(2,4),(4,3),(4,0)],[(3,3,3,4),(3,3,0,4),(2,3,3,4),(2,2,4,4),(4,3,4,4),(4,0,0,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,0,4,3),(3,3,3,4,4,4),(3,3,0,0,0,4),(3,3,0,0,4,4),(2,3,3,3,3,4),(2,3,3,4,4,4),(2,2,3,3,4,2),(2,2,3,3,4,4),(2,2,2,4,4,2),(2,2,4,4,4,4),(4,3,3,3,4,4),(4,3,3,0,4,4),(4,3,4,4,4,4),(4,0,0,0,0,4),(4,4,3,4,4,4),(4,4,0,0,4,4)],[]⟩]⟩,
  ⟨4,[53,110,91,54,109,91,54],[1,0,18,3,47,24,61,5,6,23,40,48,58],[[1,0,0,3,3,7,8,8],[0,0,0,3,3,3,8,8],[0,0,2,2,3,3,3,9],[5,5,2,2,2,3,3,3],[5,5,5,2,2,2,3,3],[10,5,5,5,2,2,2,4],[11,11,5,5,5,2,2,2],[11,11,12,5,5,6,2,2]],[[0,0,1,0,1,0,0,1],[2,1,1,1,1,2,1,1],[2,2,0,1,2,2,3,0],[0,1,1,1,2,3,3,4],[1,1,2,2,2,3,4,4],[0,2,2,3,3,3,4,0],[0,1,3,3,4,4,4,5],[1,1,0,4,4,0,5,5]],.exact [⟨[],[(1,0,0,0)],[(1,0,0,0,0,0)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2),(0,2),(2,0)],[(1,2,0,0),(1,2,2,1),(0,2,0,0),(2,2,2,0)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,0,0),(1,2,2,2,2,1),(0,0,2,0,0,0),(0,2,0,0,0,0),(0,2,2,2,0,0),(2,2,2,0,0,0),(2,2,2,2,0,2),(2,2,2,2,2,0)],[1,0,2]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2,1,0]⟩,⟨[(2,3),(1,3),(3,1)],[(2,2,3,3),(2,1,1,3),(1,1,1,3),(3,1,3,3)],[(2,2,2,3,3,2),(2,2,1,1,3,2),(2,2,1,1,3,3),(2,2,3,3,3,3),(2,1,1,1,1,3),(2,1,1,3,3,3),(1,1,1,1,1,3),(1,1,1,1,3,1),(1,1,1,3,3,3),(3,1,1,1,3,3),(3,1,3,3,3,3),(3,3,1,3,3,3)],[1,0,3]⟩,⟨[(2,3)],[(2,2,2,3),(0,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,0),(0,2,2,2,3,0),(0,0,2,3,0,0)],[1,0]⟩,⟨[(2,1)],[(1,2,1,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2)],[(2,2,3,2,2,2),(2,0,3,3,2,2),(2,3,2,2,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2)],[2,1,3]⟩,⟨[(2,3)],[(2,3,2,2),(0,0,3,2)],[(2,2,3,2,2,2),(2,0,0,3,2,2),(2,3,2,2,2,2),(0,0,0,3,2,0),(0,0,3,2,2,2)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(0,1,1,1,2,2),(0,1,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[]⟩]⟩,
  ⟨4,[53,110,91,54,109,91,118],[18,1,3,47,55,63,62,61,24,0,5,6,23,40,48,58],[[9,1,1,2,2,10,11,11],[1,1,1,2,2,2,11,11],[1,1,0,0,2,2,2,12],[8,8,0,0,0,2,2,2],[8,8,8,0,0,0,2,2],[13,8,8,8,0,0,0,3],[14,14,8,8,8,0,0,4],[14,14,15,8,8,7,6,5]],[[0,0,1,0,1,0,0,1],[2,1,1,1,1,2,1,1],[2,2,0,1,2,2,3,0],[0,1,1,1,2,3,3,4],[1,1,2,2,2,3,4,4],[0,2,2,3,3,3,4,0],[0,1,3,3,4,4,4,0],[1,1,0,4,4,0,0,0]],.soundZero [⟨[(1,0)],[(1,1,0,1)],[(1,1,1,0,1,1)],[0,1]⟩,⟨[(1,2),(0,2),(2,1)],[(1,2,1,1),(0,2,1,1),(0,2,2,0),(2,2,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,0,2,1,1,0),(0,0,2,2,0,0),(0,2,1,1,1,1),(0,2,2,1,1,0),(0,2,2,2,1,1),(0,2,2,2,2,0),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,0,2]⟩,⟨[(2,3)],[(0,0,3,2)],[(2,0,0,3,2,2),(0,0,0,3,2,0)],[2,1,0,3]⟩,⟨[(3,4)],[(3,0,4,3)],[(3,3,0,4,3,3),(1,1,0,4,3,3)],[3,2,1,0,4]⟩,⟨[],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(5,1,0,6)],[(5,2,1,0,6,5)],[5,4,3,1,0,6]⟩,⟨[(5,6)],[(5,5,0,6)],[(5,5,5,0,6,5),(5,5,2,1,0,6)],[5,4,3,0,6]⟩,⟨[(4,5),(3,5),(5,4)],[(4,4,4,5),(3,4,4,5),(3,3,5,5),(5,4,0,5),(5,4,5,5)],[(4,4,4,4,4,5),(4,4,4,4,5,4),(4,4,4,0,5,5),(4,4,4,5,5,5),(3,4,4,4,4,5),(3,4,4,5,5,5),(3,3,4,4,5,3),(3,3,4,4,5,5),(3,3,3,5,5,3),(3,3,5,5,5,5),(5,4,4,4,5,5),(5,4,4,1,0,5),(5,4,5,5,5,5),(5,5,4,0,5,5),(5,5,4,5,5,5)],[]⟩]⟩,
  ⟨4,[53,110,91,118,93,107,62],[18,1,3,24,37,23,31,39,47,6,54,61,60,59,58,48,5,40,0],[[18,1,1,2,2,16,9,9],[1,1,1,2,2,2,9,9],[1,1,0,0,2,2,2,5],[3,3,0,0,0,2,2,6],[3,3,3,0,0,4,4,7],[17,3,3,3,4,4,4,8],[15,15,3,3,4,4,10,10],[15,15,14,13,12,11,10,10]],[[0,0,1,0,1,0,0,1],[2,1,1,1,1,2,1,1],[2,2,0,1,2,2,3,0],[0,1,1,1,2,3,3,0],[1,1,2,2,2,0,1,0],[0,2,2,3,2,1,1,0],[0,1,3,3,2,2,0,1],[1,1,0,0,0,0,1,1]],.soundZero [⟨[(1,0)],[(1,1,0,1)],[(1,1,1,0,1,1)],[0,1]⟩,⟨[(1,2),(0,2),(2,1)],[(1,2,1,1),(0,2,1,1),(0,2,2,0),(2,2,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,0,2,1,1,0),(0,0,2,2,0,0),(0,2,1,1,1,1),(0,2,2,1,1,0),(0,2,2,2,1,1),(0,2,2,2,2,0),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,0,2]⟩,⟨[(2,3),(1,3),(3,2)],[(2,2,2,3),(1,2,2,3),(1,1,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,2,2,3),(1,2,2,3,3,3),(1,1,2,2,3,1),(1,1,2,2,3,3),(1,1,1,3,3,1),(1,1,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(1,4),(0,4)],[(3,3,4,0),(3,1,4,3),(3,4,4,4),(1,1,4,4),(0,4,4,0)],[(3,3,3,4,0,3),(3,3,1,4,3,3),(3,3,4,4,0,0),(3,3,4,4,4,0),(3,1,1,4,4,3),(3,1,4,4,4,3),(3,4,4,4,4,4),(1,1,1,4,3,3),(1,1,1,4,4,1),(1,1,4,4,4,4),(0,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[]⟩]⟩,
  ⟨2,[54,91,109,54,91,109,54],[6,5,3,40,2,0,16,23,30,58,47,54,61],[[5,5,4,2,2,1,0,0],[5,5,2,2,2,0,0,0],[6,2,2,2,0,0,0,7],[2,2,2,0,0,0,8,8],[2,2,0,0,0,8,8,8],[3,0,0,0,8,8,8,10],[0,0,0,8,8,8,11,11],[0,0,9,8,8,12,11,11]],[[0,1,0,0,1,0,0,1],[1,1,2,1,1,2,1,1],[0,3,2,2,3,2,2,0],[4,3,3,4,3,3,0,1],[4,4,5,4,4,2,1,1],[0,6,5,5,3,2,2,0],[7,6,6,4,3,3,0,1],[7,7,0,4,4,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,0,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,0,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨4,[54,91,109,54,91,109,55],[3,2,0,16,5,6,40,48,56,57,58,30,23,47,54,61],[[2,2,1,0,0,4,5,5],[2,2,0,0,0,5,5,5],[3,0,0,0,5,5,5,12],[0,0,0,5,5,5,11,11],[0,0,5,5,5,11,11,11],[6,5,5,5,11,11,11,13],[7,5,5,11,11,11,14,14],[8,9,10,11,11,15,14,14]],[[0,1,0,0,1,0,0,1],[1,1,2,1,1,2,1,1],[0,3,2,2,3,2,2,0],[4,3,3,4,3,3,0,1],[4,4,5,4,4,2,1,1],[0,6,5,5,3,2,2,0],[0,6,6,4,3,3,0,1],[0,0,0,4,4,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,0,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[(1,2),(0,2)],[(1,1,2,1),(1,0,2,1),(1,2,2,2),(0,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,1,1),(1,1,2,2,2,1),(1,0,2,2,2,1),(1,2,2,2,2,2),(0,2,2,2,2,2)],[1,2]⟩,⟨[(2,0)],[(1,1,0,2)],[(1,1,1,0,2,1),(1,1,0,0,0,2)],[1,0,2]⟩,⟨[(3,1)],[(0,1,1,3)],[(2,2,1,1,3,0),(0,1,1,1,1,3)],[1,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,0)],[(3,3,3,4,0,3),(2,3,3,4,0,1)],[3,0,4]⟩,⟨[(2,3)],[(2,2,3,2),(2,3,3,0),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,3,3,0,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,3,3,3,3,0),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,2,0,0)],[(1,1,1,2,1,1),(1,1,2,0,0,1),(1,2,0,0,0,0)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,0,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨4,[54,91,109,55,93,107,62],[6,5,3,33,16,24,32,40,0,48,2,58,59,30,60,61,54,23,47],[[8,8,10,2,2,1,0,0],[8,8,2,2,2,0,0,0],[4,2,2,2,0,0,0,17],[5,2,2,0,0,0,13,13],[6,3,3,0,0,13,13,13],[7,3,3,3,13,13,13,18],[9,9,3,3,13,13,16,16],[9,9,11,12,14,15,16,16]],[[0,1,0,0,1,0,0,1],[1,1,2,1,1,2,1,1],[0,3,2,2,3,2,2,0],[0,3,3,4,3,3,0,1],[0,0,1,4,4,2,1,1],[0,1,1,2,3,2,2,0],[0,1,2,2,3,3,0,1],[1,1,0,0,0,0,1,1]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(1,2),(0,2),(2,1)],[(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(3,1)],[],[],[2,1,0,3]⟩,⟨[(4,2)],[(0,2,2,4)],[(0,2,2,2,2,4)],[3,2,1,0,4]⟩,⟨[(5,2)],[(0,3,2,5)],[(1,3,3,2,5,0),(0,3,3,2,2,5)],[4,3,2,1,0,5]⟩,⟨[(6,3)],[(0,3,3,6)],[(1,4,3,3,6,0),(0,3,3,3,3,6)],[5,4,3,2,1,0,6]⟩,⟨[(7,5)],[(7,5,5,5),(7,7,5,3)],[(7,5,5,5,5,5),(7,7,5,5,5,3),(7,7,5,5,2,3),(7,7,7,5,3,7)],[6,5,4,1,0,7]⟩,⟨[(3,6),(6,3)],[(3,3,3,6),(1,3,6,6)],[(3,3,3,3,3,6),(3,3,3,3,6,3),(2,3,3,6,6,1),(1,3,3,3,6,6),(1,3,6,6,6,6)],[5,4,3,0,6]⟩,⟨[(5,3)],[(1,5,3,1),(5,3,3,3)],[(1,1,5,3,1,1),(1,5,3,3,3,1),(5,3,3,3,3,3)],[4,2,0]⟩,⟨[(1,3)],[(0,1,3,0)],[(1,1,1,3,0,0),(0,0,1,3,0,0)],[2,1,0,3]⟩,⟨[(2,4)],[(2,2,4,0)],[(2,2,2,4,0,2),(1,2,2,4,0,1)],[3,2,0,4]⟩,⟨[(3,4),(2,4)],[(3,3,4,3),(3,3,4,2),(3,4,4,4),(2,4,4,2)],[(3,3,3,4,3,3),(3,3,3,4,2,3),(3,3,4,4,2,2),(3,3,4,4,4,3),(3,3,4,4,4,2),(3,4,4,4,4,4),(2,3,3,4,2,2),(2,2,4,4,2,2),(2,4,4,4,4,2)],[]⟩]⟩,
  ⟨2,[55,109,91,54,109,91,118],[3,5,6,23,2,1,9,0,8,16,24,47,55,62,61,63,40,48,58],[[7,5,4,0,0,1,2,2],[8,6,6,0,0,0,2,2],[9,6,6,6,0,0,0,3],[10,10,6,6,6,0,0,0],[10,10,10,6,6,6,0,0],[16,10,10,10,6,6,6,11],[17,17,10,10,10,6,6,12],[17,17,18,10,10,14,13,15]],[[0,0,0,0,1,0,0,1],[0,0,1,1,1,2,1,1],[0,1,1,2,2,2,3,0],[0,1,2,2,3,3,3,4],[1,1,2,3,3,4,4,4],[0,2,2,3,4,4,5,0],[0,1,3,3,4,5,5,0],[1,1,0,4,4,0,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3),(0,3),(3,2)],[(2,2,2,3),(1,2,2,3),(0,1,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,2,2,3),(1,2,2,3,3,3),(0,1,2,2,3,3),(0,1,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,1)],[(0,2,1,5)],[(0,2,3,1,1,5)],[4,2,1,0,5]⟩,⟨[(5,2)],[(0,2,2,5)],[(1,3,2,2,5,0),(0,2,2,2,2,5)],[4,2,0,5]⟩,⟨[(2,4),(4,2)],[(2,2,2,4),(0,2,4,4),(4,2,4,4)],[(2,2,2,2,2,4),(2,2,2,2,4,2),(2,2,2,4,4,4),(1,2,2,4,4,0),(0,2,2,2,4,4),(0,2,4,4,4,4),(4,2,2,2,4,4),(4,2,4,4,4,4),(4,4,2,4,4,4)],[3,2,4]⟩,⟨[(1,3)],[(2,2,3,1)],[(2,2,2,3,1,2),(1,2,2,3,1,1)],[2,1,0,3]⟩,⟨[(2,4)],[(2,0,4,2)],[(3,3,0,4,2,2),(2,2,0,4,2,2)],[2,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(3,4,5,3)],[(4,4,4,0,5,4),(4,4,4,5,3,3),(3,4,4,0,5,3),(3,3,4,5,3,3)],[4,3,2,1,0,5]⟩,⟨[],[(5,2,6,1)],[(5,5,2,6,1,0),(5,3,2,6,1,5)],[4]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(0,1,1,1,2,2),(0,1,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[]⟩]⟩,
  ⟨4,[55,109,91,118,93,107,62],[3,5,6,23,31,39,37,47,54,61,60,59,24,58,48,9,40,2,1,8,0,16],[[20,18,17,0,0,1,2,2],[19,15,15,0,0,0,2,2],[21,15,15,15,0,0,0,3],[12,12,15,15,15,0,0,4],[12,12,12,15,15,6,6,5],[16,12,12,12,6,6,6,7],[14,14,12,12,6,6,8,8],[14,14,13,11,10,9,8,8]],[[0,0,0,0,1,0,0,1],[0,0,1,1,1,2,1,1],[0,1,1,2,2,2,3,0],[0,1,2,2,3,3,3,0],[1,1,2,3,3,0,1,0],[0,2,2,3,2,1,1,0],[0,1,3,3,2,2,0,1],[1,1,0,0,0,0,1,1]],.soundZero [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,0)],[(3,3,4,4),(3,1,0,4)],[(3,3,3,4,4,3),(3,3,1,0,4,4),(3,3,4,4,4,4),(3,2,1,0,4,3)],[3,1,0,4]⟩,⟨[(0,4)],[(0,1,4,0)],[(3,2,1,4,0,0),(0,0,1,4,0,0)],[3,1,0,4]⟩,⟨[(1,4)],[(1,1,4,1),(1,0,4,4)],[(1,2,0,4,4,1),(1,1,1,4,1,1),(1,1,0,4,4,1),(1,0,4,4,4,4)],[3,1,4]⟩,⟨[(1,3)],[(1,0,0,3)],[(1,1,0,0,3,1),(1,0,0,0,0,3)],[2,1,0,3]⟩,⟨[(2,4)],[(2,2,0,4)],[(2,2,2,0,4,2),(2,2,1,1,0,4)],[3,2,0,4]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,3),(5,0)],[(5,3,3,5),(5,3,1,0)],[(5,3,3,3,3,5),(5,3,3,2,1,0),(5,3,3,1,0,5),(5,5,3,3,5,5)],[4,3,1,0,5]⟩,⟨[(0,5)],[(0,0,1,5)],[(0,0,3,2,1,5),(0,0,0,1,5,0)],[4,3,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,1,1,5),(5,1,0,5)],[(1,1,1,1,1,5),(1,1,1,1,5,1),(1,1,1,0,5,5),(5,1,1,2,0,5),(5,5,1,0,5,5)],[4,3,1,5]⟩,⟨[(3,4),(1,4),(4,3),(4,2),(4,1)],[(3,3,3,4),(1,4,1,1),(4,3,2,4),(4,3,4,4),(4,2,2,2),(4,4,2,1),(4,4,4,1)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,2,4,4),(3,3,3,4,4,4),(1,1,4,1,1,1),(1,4,1,1,1,1),(1,4,4,2,1,1),(1,4,4,4,1,1),(4,3,3,3,4,4),(4,3,3,2,2,4),(4,3,2,2,2,4),(4,3,4,4,4,4),(4,2,2,2,2,2),(4,4,3,2,4,4),(4,4,3,4,4,4),(4,4,2,2,2,1),(4,4,2,2,1,1),(4,4,4,2,1,4),(4,4,4,1,1,1),(4,4,4,4,1,4),(4,4,4,4,4,1)],[]⟩]⟩,
  ⟨4,[91,54,109,91,54,109,91],[2,4,5,31,7,0,1,8,55,63,24,32,60,48,56,57],[[5,6,0,0,1,2,2,4],[7,7,0,0,0,2,2,2],[7,7,7,0,0,0,2,2],[10,7,7,7,0,0,0,3],[11,11,7,7,7,0,0,0],[11,11,11,7,7,7,0,0],[13,11,11,11,7,7,7,8],[14,15,11,11,12,7,7,9]],[[0,0,0,1,0,0,1,0],[0,1,1,1,2,1,1,2],[1,1,2,2,2,3,2,2],[0,2,2,3,3,3,4,0],[0,1,3,3,4,4,4,5],[1,1,2,4,4,5,5,5],[0,2,2,3,5,5,6,0],[0,0,3,3,0,6,6,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0]⟩,⟨[],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(2,2,2,3),(1,0,3,3),(0,2,2,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,0,2,2,3,3),(1,0,3,3,3,3),(0,2,2,2,2,3),(0,2,2,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,3]⟩,⟨[(0,2)],[(1,1,2,0)],[(1,1,1,2,0,1),(0,1,1,2,0,0)],[1,0,2]⟩,⟨[],[(1,0,3,1)],[(2,2,0,3,1,1),(1,1,0,3,1,1)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨8,[91,54,109,91,118,45,123],[8,24,32,60,61,62,46,63,39,2,31,5,4,0,1,7,48,56,57],[[13,14,9,9,12,11,11,15],[0,0,9,9,9,11,11,11],[0,0,0,9,9,9,11,11],[1,0,0,0,9,9,9,10],[2,2,0,0,0,9,9,8],[2,2,2,0,0,0,6,6],[16,2,2,2,0,0,6,6],[17,18,2,2,3,4,5,7]],[[0,0,0,1,0,0,1,0],[0,1,1,1,2,1,1,2],[1,1,2,2,2,3,2,2],[0,2,2,3,3,3,4,0],[0,1,3,3,4,4,4,0],[1,1,2,4,4,5,0,1],[0,2,2,3,5,5,1,1],[0,0,3,3,0,0,0,0]],.exact [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(0,1,2,0)],[(1,1,1,2,0,0),(0,0,1,2,0,0)],[1,0,2]⟩,⟨[(2,3)],[(2,2,3,0)],[(2,2,2,3,0,2),(1,2,2,3,0,1)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(4,5),(5,0)],[(4,5,0,1),(4,5,5,4)],[(4,4,5,0,1,2),(4,4,5,5,4,4),(4,5,5,0,1,4),(4,5,5,5,5,4)],[4,3,1,0,5]⟩,⟨[],[(0,0,5,1)],[(4,0,0,5,1,2),(0,0,0,5,1,0)],[4,3,0]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,3),(4,1),(4,0)],[(3,4,3,3),(4,0,1,1),(4,4,1,3),(4,4,4,3)],[(3,3,4,3,3,3),(3,4,3,3,3,3),(3,4,4,1,3,3),(3,4,4,4,3,3),(4,0,1,1,1,1),(4,4,1,1,3,3),(4,4,0,1,1,3),(4,4,4,3,3,3),(4,4,4,1,3,4),(4,4,4,4,3,4),(4,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(0,5)],[(0,5,1,0)],[(0,0,5,1,0,0),(0,5,1,2,2,0)],[4,3,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,5,1,1),(5,5,0,1),(5,5,5,1)],[(1,1,5,1,1,1),(1,5,1,1,1,1),(1,5,5,0,1,1),(1,5,5,5,1,1),(5,5,0,2,1,1),(5,5,5,1,1,1),(5,5,5,0,1,5),(5,5,5,5,1,5),(5,5,5,5,5,1)],[4,3,1,5]⟩,⟨[(4,1)],[(1,4,1,1),(4,0,0,1)],[(1,1,4,1,1,1),(1,4,1,1,1,1),(1,4,0,0,1,1),(4,0,0,1,1,1),(4,0,0,0,0,1)],[3,2,1,0]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,5,4,4),(5,2,2,4)],[(0,5,4,4,4,4),(0,5,2,2,4,4),(5,2,2,4,4,4),(5,2,2,2,2,4)],[3,1]⟩,⟨[],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨8,[91,54,109,91,118,93,107],[8,24,32,45,2,0,1,31,39,47,55,62,63,5,4,7,48,56,57],[[5,6,4,4,14,13,13,15],[0,0,4,4,4,13,13,13],[0,0,0,4,4,4,13,13],[1,0,0,0,4,4,4,7],[2,2,0,0,0,4,4,8],[2,2,2,0,0,3,3,9],[16,2,2,2,3,3,3,10],[17,18,2,2,3,3,11,12]],[[0,0,0,1,0,0,1,0],[0,1,1,1,2,1,1,2],[1,1,2,2,2,3,2,2],[0,2,2,3,3,3,4,0],[0,1,3,3,4,4,4,0],[1,1,2,4,4,0,1,0],[0,2,2,3,2,1,1,0],[0,0,3,3,2,2,0,0]],.soundZero [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2),(0,2)],[(1,1,2,0),(1,2,2,2),(0,2,2,0)],[(1,1,1,2,0,1),(1,1,2,2,0,0),(1,1,2,2,2,0),(1,2,2,2,2,2),(0,1,1,2,0,0),(0,0,2,2,0,0),(0,2,2,2,2,0)],[1,0,2]⟩,⟨[(2,3),(3,2),(3,0)],[(2,3,2,2),(2,3,0,2),(3,3,0,0),(3,3,3,2)],[(2,2,3,2,2,2),(2,2,3,0,2,2),(2,3,2,2,2,2),(2,3,0,0,0,2),(2,3,3,0,0,2),(2,3,3,3,2,2),(3,3,0,0,0,0),(3,3,3,2,2,2),(3,3,3,0,2,2),(3,3,3,0,0,3),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,5,4,4),(5,1,1,4)],[(0,5,4,4,4,4),(0,5,1,1,4,4),(5,1,1,4,4,4),(5,1,1,1,1,4)],[3,2,1]⟩,⟨[(0,3)],[],[],[2,1,0,3]⟩,⟨[(1,4)],[(1,0,4,1)],[(1,1,0,4,1,1)],[3,2,1,0,4]⟩,⟨[(3,5)],[(2,0,5,3)],[(2,2,0,5,3,3),(2,1,0,5,3,2)],[]⟩]⟩,
  ⟨4,[93,55,109,91,118,45,123],[11,4,3,5,1,17,39,31,46,0,8,16,24,32,60,61,62,63,7,48,56,57],[[9,4,4,2,1,3,3,18],[10,4,4,0,0,3,3,3],[11,5,5,0,0,0,3,3],[12,5,5,5,0,0,0,7],[13,13,5,5,5,0,0,6],[13,13,13,5,5,5,8,8],[19,13,13,13,5,5,8,8],[20,21,13,13,14,15,16,17]],[[0,0,1,0,0,0,1,0],[0,1,1,0,1,1,1,2],[0,0,1,1,1,2,2,2],[0,1,1,2,2,2,3,0],[0,1,2,2,3,3,3,0],[1,1,2,3,3,4,0,1],[0,2,2,3,4,4,1,1],[0,0,3,3,0,0,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(2,1)],[(2,0,1,1)],[(2,0,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(1,3,3,2),(3,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(2,3,3,3,2,2),(1,3,3,2,2,2),(1,3,3,3,3,2),(0,1,3,3,2,2),(3,3,3,2,2,2),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,1,0,3]⟩,⟨[(4,3)],[(4,1,3,4)],[(4,1,2,3,3,4),(4,4,1,3,4,4)],[3,1,0,4]⟩,⟨[(3,4),(0,4),(4,3)],[(3,3,3,4),(0,3,3,4),(0,0,4,4),(4,3,4,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,4,4,4),(0,3,3,3,3,4),(0,3,3,4,4,4),(0,2,3,3,4,0),(0,0,3,3,4,4),(0,0,0,4,4,0),(0,0,4,4,4,4),(4,3,3,3,4,4),(4,3,4,4,4,4),(4,4,3,4,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,5,0,4),(3,3,5,4)],[(4,4,5,0,4,4),(4,3,3,5,4,4),(3,3,3,5,4,3),(3,3,5,0,4,4)],[4,3,2,1,0,5]⟩,⟨[(5,6),(2,6)],[(5,5,6,2),(5,1,6,6),(2,6,6,2)],[(5,5,5,6,2,5),(5,5,1,6,6,2),(5,5,6,6,2,2),(5,1,6,6,6,6),(5,0,1,6,6,5),(2,5,5,6,2,2),(2,2,6,6,2,2),(2,6,6,6,6,2)],[]⟩]⟩,
  ⟨8,[93,55,109,91,118,93,107],[1,0,8,16,17,24,32,3,11,4,5,45,31,39,47,55,62,63,7,48,56,57],[[1,0,0,7,9,10,10,18],[2,0,0,8,8,10,10,10],[3,4,4,8,8,8,10,10],[5,4,4,4,8,8,8,12],[6,6,4,4,4,8,8,13],[6,6,6,4,4,11,11,14],[19,6,6,6,11,11,11,15],[20,21,6,6,11,11,16,17]],[[0,0,1,0,0,0,1,0],[0,1,1,0,1,1,1,2],[0,0,1,1,1,2,2,2],[0,1,1,2,2,2,3,0],[0,1,2,2,3,3,3,0],[1,1,2,3,3,0,1,0],[0,2,2,3,2,1,1,0],[0,0,3,3,2,2,0,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(0,4)],[(3,3,4,4),(1,3,4,0)],[(3,3,3,4,4,3),(3,3,4,4,4,4),(2,3,3,4,0,1),(1,3,3,4,4,0)],[3,1,0,4]⟩,⟨[(4,0)],[(1,0,0,4)],[(2,3,0,0,4,1),(1,0,0,0,0,4)],[3,1,0,4]⟩,⟨[(1,4),(4,1)],[(1,1,1,4),(0,1,4,4),(4,1,4,4)],[(2,1,1,4,4,0),(1,1,1,1,1,4),(1,1,1,1,4,1),(1,1,1,4,4,4),(0,1,1,1,4,4),(0,1,4,4,4,4),(4,1,1,1,4,4),(4,1,4,4,4,4),(4,4,1,4,4,4)],[3,1,4]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(2,4),(0,4),(4,2)],[(3,0,4,3),(3,4,4,2),(2,4,2,2),(4,4,4,2)],[(3,3,0,4,3,3),(3,3,4,4,2,2),(3,0,4,4,2,3),(3,4,4,2,2,2),(3,4,4,4,4,2),(2,2,4,2,2,2),(2,4,2,2,2,2),(2,4,4,4,2,2),(4,4,4,2,2,2),(4,4,4,4,2,4),(4,4,4,4,4,2)],[3,2,1,0,4]⟩,⟨[(5,0)],[(1,5,0,0)],[(4,1,5,0,0,4),(1,5,0,0,0,0)],[3,2,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,5,1,1),(0,5,5,1),(5,5,5,1)],[(2,0,5,5,1,1),(1,1,5,1,1,1),(1,5,1,1,1,1),(1,5,5,5,1,1),(0,5,5,1,1,1),(0,5,5,5,5,1),(5,5,5,1,1,1),(5,5,5,5,1,5),(5,5,5,5,5,1)],[4,3,1,5]⟩,⟨[(3,4),(2,4),(1,4)],[(3,3,4,2),(3,1,4,3),(3,4,4,4),(2,4,4,2),(1,1,4,4)],[(3,3,3,4,2,3),(3,3,1,4,3,3),(3,3,4,4,2,2),(3,3,4,4,4,2),(3,1,1,4,4,3),(3,1,4,4,4,3),(3,4,4,4,4,4),(2,3,3,4,2,2),(2,2,4,4,2,2),(2,4,4,4,4,2),(1,1,1,4,3,3),(1,1,1,4,4,1),(1,1,4,4,4,4)],[]⟩]⟩,
  ⟨4,[95,53,110,91,118,93,107],[26,32,9,45,11,4,3,2,1,0,8,5,31,39,47,55,62,63,7,48,56,57],[[9,8,7,6,5,11,11,18],[10,2,2,4,4,11,11,11],[2,2,2,4,4,4,11,11],[2,2,0,0,4,4,4,12],[1,1,0,0,0,4,4,13],[1,1,1,0,0,3,3,14],[19,1,1,1,3,3,3,15],[20,21,1,1,3,3,16,17]],[[0,0,0,0,0,0,1,0],[0,0,1,0,1,1,1,2],[2,1,1,1,1,2,2,2],[2,2,0,1,2,2,3,0],[0,1,1,1,2,3,3,0],[1,1,2,2,2,0,1,0],[0,2,2,3,2,1,1,0],[0,0,3,3,2,2,0,0]],.soundZero [⟨[(0,1),(1,0)],[(0,0,0,1),(1,0,1,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0),(0,0,0,1,1,1),(1,0,0,0,1,1),(1,0,1,1,1,1),(1,1,0,1,1,1)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,0),(2,2,1,2),(2,2,0,0)],[(2,1,1,1,1,0),(2,1,1,0,0,0),(2,2,1,1,0,0),(2,2,1,1,0,2),(2,2,0,0,0,0),(2,2,2,1,2,2),(2,2,2,0,0,2)],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,2,3,1),(2,3,3,3),(1,3,3,1)],[(2,2,2,3,1,2),(2,2,3,3,1,1),(2,2,3,3,3,1),(2,3,3,3,3,3),(1,2,2,3,1,1),(1,1,3,3,1,1),(1,3,3,3,3,1)],[2,1,0,3]⟩,⟨[(3,4),(1,4),(4,3),(4,0)],[(3,4,3,3),(3,4,0,3),(1,4,3,3),(1,4,4,1),(4,4,0,0),(4,4,4,3)],[(3,3,4,3,3,3),(3,3,4,0,3,3),(3,4,3,3,3,3),(3,4,0,0,0,3),(3,4,4,0,0,3),(3,4,4,4,3,3),(1,1,4,3,3,1),(1,1,4,4,1,1),(1,4,3,3,3,3),(1,4,4,3,3,1),(1,4,4,4,3,3),(1,4,4,4,4,1),(4,4,0,0,0,0),(4,4,4,3,3,3),(4,4,4,0,3,3),(4,4,4,0,0,4),(4,4,4,4,3,4),(4,4,4,4,4,3)],[]⟩]⟩
]

def certs8 : List OrbCert := [
  ⟨8,[91,237,182,219,109,182,219,109],[5,4,2,36,0,1,9,63,72,24,7,26,35,43,75,62,70,78],[[4,5,2,2,1,0,0,10,10],[6,2,2,2,0,0,0,10,10],[2,2,2,0,0,0,9,9,11],[2,2,0,0,0,9,9,9,12],[3,0,0,0,9,9,9,13,13],[0,0,0,9,9,9,13,13,13],[0,0,9,9,9,13,13,13,15],[7,9,9,9,13,13,13,16,16],[8,9,9,14,13,13,17,16,16]],[[0,0,0,1,0,0,1,0,1],[0,2,1,1,2,1,1,1,1],[3,2,2,3,2,2,0,1,0],[3,3,4,3,3,2,1,1,0],[0,5,4,4,3,2,2,0,1],[6,5,5,4,3,3,2,1,1],[6,6,5,4,4,3,2,2,0],[0,6,5,5,4,3,3,0,1],[0,6,6,0,4,4,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1)],[(3,1,1,1,1,1)],[2,1,0,3]⟩,⟨[(4,2)],[(1,0,2,4),(4,2,2,2)],[(1,0,2,2,2,4),(4,2,2,2,2,2)],[3]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,2,3,2),(2,2,3,1),(2,3,3,3),(1,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,1,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,2,3,3,3,1),(2,3,3,3,3,3),(1,3,3,3,3,0)],[2,3]⟩,⟨[(1,2),(2,0)],[(1,2,0,0),(1,2,2,1)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,2,1)],[1,0,2]⟩,⟨[(1,3)],[(0,0,3,1)],[(2,0,0,3,1,1),(0,0,0,3,1,0)],[1,0,3]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[(2,3)],[(2,2,3,2),(2,0,3,3),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,0,3,3,2),(2,2,3,3,3,2),(2,1,0,3,3,2),(2,0,3,3,3,3),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,0,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨4,[91,237,182,219,109,182,219,110],[24,7,35,26,5,43,74,63,75,4,2,36,62,70,78,0,1,9],[[15,16,10,10,9,4,4,1,1],[17,10,10,10,4,4,4,1,1],[10,10,10,4,4,4,0,0,3],[10,10,4,4,4,0,0,0,2],[11,4,4,4,0,0,0,5,5],[4,4,4,0,0,0,5,5,5],[4,4,0,0,0,5,5,5,12],[7,7,0,0,5,5,5,13,13],[7,7,6,8,5,5,14,13,13]],[[0,0,0,1,0,0,1,0,1],[0,2,1,1,2,1,1,1,1],[3,2,2,3,2,2,0,1,0],[3,3,4,3,3,2,1,1,0],[0,5,4,4,3,2,2,0,1],[6,5,5,4,3,3,2,1,1],[6,6,5,4,4,3,2,2,0],[0,1,5,5,4,3,3,0,1],[1,1,0,0,4,4,0,1,1]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,0,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,3),(3,2,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,2,4,4,3),(3,3,4,4,4,3),(3,2,4,4,4,4),(3,1,2,4,4,3),(3,4,4,4,4,4)],[3,0,4]⟩,⟨[(2,3)],[],[],[2,1,0,3]⟩,⟨[(2,4),(4,3)],[(2,3,3,4),(2,2,4,4),(4,3,0,4)],[(2,3,3,3,3,4),(2,3,3,0,4,4),(2,2,3,3,4,2),(2,2,3,3,4,4),(2,2,2,4,4,2),(2,2,4,4,4,4),(4,4,3,0,4,4)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,1),(4,2,2,5)],[(4,4,4,5,1,4),(4,4,2,2,5,4),(4,4,2,2,5,1),(4,2,2,2,2,5),(0,4,4,5,1,0)],[]⟩]⟩,
  ⟨8,[91,237,182,219,109,183,218,111],[5,4,2,36,45,54,24,7,26,35,43,75,74,73,72,62,70,78,0,1,9],[[18,19,2,2,1,0,0,7,7],[20,2,2,2,0,0,0,7,7],[2,2,2,0,0,0,6,6,8],[2,2,0,0,0,6,6,6,9],[3,0,0,0,6,6,6,10,10],[4,0,0,6,6,6,10,10,10],[5,5,6,6,6,10,10,10,15],[5,5,6,6,10,10,10,16,16],[14,13,12,11,10,10,17,16,16]],[[0,0,0,1,0,0,1,0,1],[0,2,1,1,2,1,1,1,1],[3,2,2,3,2,2,0,1,0],[3,3,4,3,3,2,1,1,0],[0,5,4,4,3,2,2,0,1],[0,5,5,4,3,3,2,1,1],[0,1,5,4,4,3,2,2,0],[1,1,5,5,4,3,3,0,1],[0,0,0,0,4,4,0,1,1]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2)],[(0,0,1,1,1,2),(0,0,0,1,2,0)],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(1,1,2,2,3,0),(0,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,4)],[(1,3,3,4,4,0),(0,3,4,4,4,4)],[3,2,0,4]⟩,⟨[(3,4),(0,4)],[(3,3,4,3),(3,3,4,0),(3,4,4,4),(0,4,4,0)],[(3,3,3,4,3,3),(3,3,3,4,0,3),(3,3,4,4,0,0),(3,3,4,4,4,3),(3,3,4,4,4,0),(3,4,4,4,4,4),(1,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[3,2,0,4]⟩,⟨[(3,4),(4,0)],[(3,4,0,0),(3,4,4,3)],[(3,3,4,0,0,3),(3,3,4,4,3,3),(3,4,0,0,0,0),(3,4,4,0,0,3),(3,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(1,5)],[(0,0,5,1)],[(4,0,0,5,1,1),(0,0,0,5,1,0)],[3,2,1,0,5]⟩,⟨[(2,5)],[(2,0,5,2)],[(2,2,0,5,2,2),(1,1,0,5,2,2)],[4,3,2,0,5]⟩,⟨[(2,5)],[(2,2,5,2),(2,0,5,5),(2,5,5,5)],[(2,2,2,5,2,2),(2,2,0,5,5,2),(2,2,5,5,5,2),(2,1,0,5,5,2),(2,0,5,5,5,5),(2,5,5,5,5,5)],[4,3,2,5]⟩,⟨[(1,4)],[(1,0,0,4)],[(1,1,0,0,4,1),(1,0,0,0,0,4)],[3,2,1,0,4]⟩,⟨[(2,5)],[(2,2,0,5)],[(2,2,2,0,5,2),(2,2,1,1,0,5)],[4,3,2,1,0,5]⟩,⟨[(4,6)],[(4,3,0,6)],[(4,3,3,1,0,6),(4,3,3,0,6,4)],[]⟩]⟩,
  ⟨8,[91,237,182,219,109,183,221,107],[24,7,35,26,43,5,55,36,45,54,63,72,73,2,4,62,70,78,0,1,9],[[18,19,13,13,14,5,5,1,1],[20,13,13,13,5,5,5,1,1],[13,13,13,5,5,5,0,0,3],[13,13,5,5,5,0,0,0,2],[7,5,5,5,0,0,0,4,4],[8,5,5,0,0,0,4,4,4],[9,6,6,0,0,4,4,4,15],[10,6,6,6,4,4,4,16,16],[11,12,6,6,4,4,17,16,16]],[[0,0,0,1,0,0,1,0,1],[0,2,1,1,2,1,1,1,1],[3,2,2,3,2,2,0,1,0],[3,3,4,3,3,2,1,1,0],[0,5,4,4,3,2,2,0,1],[0,5,5,4,3,3,2,1,1],[0,0,1,4,4,3,2,2,0],[0,1,1,2,4,3,3,0,1],[0,0,2,2,4,4,0,1,1]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,1,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,1,4,4,3),(3,3,4,4,4,3),(3,1,4,4,4,4),(3,0,1,4,4,3),(3,4,4,4,4,4)],[3,2,0,4]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,1,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,0,4]⟩,⟨[(2,3),(0,3),(3,2),(3,1)],[(2,2,1,3),(0,2,2,3),(0,0,3,3),(3,2,3,3),(3,1,1,3)],[(2,2,2,1,3,2),(2,2,1,1,1,3),(2,2,1,1,3,3),(0,2,2,2,2,3),(0,2,2,3,3,3),(0,0,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,2,1,3,3),(3,2,3,3,3,3),(3,1,1,1,1,3),(3,3,2,3,3,3),(3,3,1,1,3,3)],[]⟩]⟩,
  ⟨4,[107,221,183,109,219,118,173,251],[21,4,2,52,28,36,27,18,9,0,1,45,76,77,78,79,71,80,6,7,26,63,72,73],[[9,10,2,2,1,1,18,19,19],[8,2,2,2,1,1,1,19,19],[7,2,2,0,0,1,1,1,20],[6,4,4,0,0,0,1,1,1],[5,4,4,4,0,0,0,1,1],[11,11,4,4,4,0,0,3,3],[11,11,11,4,4,4,3,3,3],[21,11,11,11,4,4,3,3,16],[22,23,11,11,12,13,14,15,17]],[[0,0,0,1,0,1,0,0,1],[0,2,1,1,1,1,2,1,1],[0,2,2,0,1,2,2,3,0],[0,0,1,1,1,2,3,3,4],[0,1,1,2,2,2,3,4,4],[0,1,2,2,3,3,3,0,1],[1,1,2,3,3,4,2,1,1],[0,2,2,3,4,4,2,2,0],[0,0,3,3,0,0,0,0,0]],.soundZero [⟨[(0,1),(1,0)],[(0,1,0,0),(1,1,1,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0),(0,1,1,1,0,0),(1,1,1,0,0,0),(1,1,1,1,0,1),(1,1,1,1,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,1,3,2),(2,3,3,3),(1,1,3,3)],[(2,2,1,3,2,2),(2,1,1,3,3,2),(2,1,3,3,3,2),(2,3,3,3,3,3),(1,1,1,3,2,2),(1,1,1,3,3,1),(1,1,3,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(1,4),(4,3),(4,0)],[(3,3,3,4),(3,3,0,4),(1,3,3,4),(1,1,4,4),(4,3,4,4),(4,0,0,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,0,4,3),(3,3,3,4,4,4),(3,3,0,0,0,4),(3,3,0,0,4,4),(1,3,3,3,3,4),(1,3,3,4,4,4),(1,1,3,3,4,1),(1,1,3,3,4,4),(1,1,1,4,4,1),(1,1,4,4,4,4),(4,3,3,3,4,4),(4,3,3,0,4,4),(4,3,4,4,4,4),(4,0,0,0,0,4),(4,4,3,4,4,4),(4,4,0,0,4,4)],[]⟩]⟩,
  ⟨8,[107,221,183,109,219,182,109,219],[21,53,4,2,28,79,80,36,27,18,9,0,1,45,76,6,7,26,63,72,73],[[11,12,3,3,2,2,15,16,16],[10,3,3,3,2,2,2,16,16],[9,3,3,0,0,2,2,2,17],[8,4,4,0,0,0,2,2,2],[7,4,4,4,0,0,0,2,2],[13,13,4,4,4,0,0,0,1],[13,13,13,4,4,4,0,0,0],[18,13,13,13,4,4,4,0,0],[19,20,13,13,14,4,4,5,6]],[[0,0,0,1,0,1,0,0,1],[0,2,1,1,1,1,2,1,1],[0,2,2,0,1,2,2,3,0],[0,0,1,1,1,2,3,3,4],[0,1,1,2,2,2,3,4,4],[0,1,2,2,3,3,3,4,0],[1,1,2,3,3,4,4,4,5],[0,2,2,3,4,4,5,5,5],[0,0,3,3,0,5,5,0,0]],.soundZero [⟨[(0,1)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(2,2,0,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(1,2,2,0,1,1),(1,2,2,2,1,1),(2,2,0,1,1,1),(2,2,2,1,1,1),(2,2,2,0,1,2),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(2,1),(2,0)],[(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(2,2,2,3),(0,2,2,3),(0,0,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(0,2,2,2,2,3),(0,2,2,3,3,3),(0,0,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,0)],[(3,3,3,4,0,0),(0,0,3,4,0,0)],[3,2,1,0,4]⟩,⟨[],[(4,4,5,0)],[(4,4,4,5,0,4),(1,4,4,5,0,1)],[3,2,1]⟩,⟨[(3,0)],[],[],[2,1,0,3]⟩,⟨[(4,1)],[(4,1,1,0)],[(4,1,1,1,1,0)],[3,2,1,0,4]⟩,⟨[(5,3)],[(5,3,2,0)],[(5,3,3,2,2,0),(5,3,2,2,1,0)],[]⟩]⟩,
  ⟨8,[107,221,183,109,219,182,237,187],[2,0,1,9,18,27,28,36,45,76,77,69,21,80,71,62,53,4,6,7,26,63,72,73],[[1,2,0,0,17,17,18,19,19],[3,0,0,0,17,17,17,19,19],[4,0,0,12,12,17,17,17,20],[5,6,6,12,12,12,17,17,17],[7,6,6,6,12,12,12,17,17],[8,8,6,6,6,12,12,12,16],[8,8,8,6,6,6,12,12,15],[21,8,8,8,6,6,11,11,14],[22,23,8,8,9,10,11,11,13]],[[0,0,0,1,0,1,0,0,1],[0,2,1,1,1,1,2,1,1],[0,2,2,0,1,2,2,3,0],[0,0,1,1,1,2,3,3,4],[0,1,1,2,2,2,3,4,4],[0,1,2,2,3,3,3,4,0],[1,1,2,3,3,4,4,4,0],[0,2,2,3,4,4,0,1,0],[0,0,3,3,0,0,1,1,0]],.soundZero [⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(2,1,1,1)],[(2,1,1,1,1,1)],[1,0,2]⟩,⟨[(3,2)],[(1,0,2,3)],[(1,0,2,2,2,3)],[2,1,0,3]⟩,⟨[(4,3)],[(0,3,3,4)],[(2,1,3,3,4,0),(0,3,3,3,3,4)],[3,0,4]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(0,4)],[(3,3,4,4),(1,3,4,0)],[(3,3,3,4,4,3),(3,3,4,4,4,4),(2,3,3,4,0,1),(1,3,3,4,4,0)],[3,1,0,4]⟩,⟨[(4,0)],[(1,0,0,4)],[(2,3,0,0,4,1),(1,0,0,0,0,4)],[3,1,0,4]⟩,⟨[(1,4),(4,1)],[(1,1,1,4),(0,1,4,4),(4,1,4,4)],[(2,1,1,4,4,0),(1,1,1,1,1,4),(1,1,1,1,4,1),(1,1,1,4,4,4),(0,1,1,1,4,4),(0,1,4,4,4,4),(4,1,1,1,4,4),(4,1,4,4,4,4),(4,4,1,4,4,4)],[3,1,4]⟩,⟨[(1,3)],[(0,1,3,0)],[(1,1,1,3,0,0),(0,0,1,3,0,0)],[2,1,0,3]⟩,⟨[(2,4)],[(2,2,4,0)],[(2,2,2,4,0,2),(1,2,2,4,0,1)],[3,2,1,0,4]⟩,⟨[(3,5)],[(3,5,5,0)],[(3,3,5,5,0,1),(3,5,5,5,5,0)],[4,3,2,0,5]⟩,⟨[(4,5),(3,5),(5,3),(5,0)],[(4,4,5,4),(4,5,5,3),(3,5,3,3),(3,5,0,3),(5,5,0,0),(5,5,5,3)],[(4,4,4,5,4,4),(4,4,5,5,3,4),(4,4,5,5,3,3),(4,5,5,3,3,3),(4,5,5,5,5,3),(3,3,5,3,3,3),(3,3,5,0,3,3),(3,5,3,3,3,3),(3,5,0,0,1,3),(3,5,5,0,0,3),(3,5,5,5,3,3),(5,5,0,0,0,0),(5,5,5,3,3,3),(5,5,5,0,3,3),(5,5,5,0,0,5),(5,5,5,5,3,5),(5,5,5,5,5,3)],[]⟩]⟩,
  ⟨2,[109,182,219,109,182,219,109,182],[7,6,4,54,3,1,27,0,26,34,74,53,61,77,80],[[7,5,5,4,2,2,1,0,0],[5,5,5,2,2,2,0,0,0],[5,5,2,2,2,0,0,0,8],[6,2,2,2,0,0,0,9,9],[2,2,2,0,0,0,9,9,9],[2,2,0,0,0,9,9,9,11],[3,0,0,0,9,9,9,12,12],[0,0,0,9,9,9,12,12,12],[0,0,10,9,9,13,12,12,14]],[[0,0,1,0,0,1,0,0,1],[2,1,1,2,1,1,2,1,1],[2,2,3,2,2,3,2,2,0],[0,4,3,3,4,3,3,0,1],[5,4,4,5,4,4,2,1,1],[5,5,6,5,5,3,2,2,0],[0,7,6,6,4,3,3,0,1],[8,7,7,5,4,4,2,1,1],[8,8,0,5,5,0,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[(2,0,0,0)],[(2,0,0,0,0,0)],[1]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[109,182,219,109,182,219,109,183],[4,3,1,27,0,6,7,54,63,72,73,74,34,26,53,61,77,80],[[4,2,2,1,0,0,5,6,6],[2,2,2,0,0,0,6,6,6],[2,2,0,0,0,6,6,6,13],[3,0,0,0,6,6,6,12,12],[0,0,0,6,6,6,12,12,12],[0,0,6,6,6,12,12,12,14],[7,6,6,6,12,12,12,15,15],[8,6,6,12,12,12,15,15,15],[9,10,11,12,12,16,15,15,17]],[[0,0,1,0,0,1,0,0,1],[2,1,1,2,1,1,2,1,1],[2,2,3,2,2,3,2,2,0],[0,4,3,3,4,3,3,0,1],[5,4,4,5,4,4,2,1,1],[5,5,6,5,5,3,2,2,0],[0,7,6,6,4,3,3,0,1],[0,7,7,5,4,4,2,1,1],[0,0,0,5,5,0,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[],[(2,0,0,0)],[(2,0,0,0,0,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[(1,2),(0,2)],[(1,1,2,1),(1,0,2,1),(1,2,2,2),(0,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,1,1),(1,1,2,2,2,1),(1,0,2,2,2,1),(1,2,2,2,2,2),(0,2,2,2,2,2)],[1,2]⟩,⟨[(2,0)],[(1,1,0,2)],[(1,1,1,0,2,1),(1,1,0,0,0,2)],[1,0,2]⟩,⟨[(3,1)],[(0,1,1,3)],[(2,2,1,1,3,0),(0,1,1,1,1,3)],[1,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,0)],[(3,3,3,4,0,3),(2,3,3,4,0,1)],[3,0,4]⟩,⟨[(2,3)],[(2,2,3,2),(2,3,3,0),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,3,3,0,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,3,3,3,3,0),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,2,0,0)],[(1,1,1,2,1,1),(1,1,2,0,0,1),(1,2,0,0,0,0)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[109,182,219,109,182,219,110,181],[7,6,4,54,34,26,72,3,1,27,0,53,61,77,80],[[10,8,8,7,2,2,1,0,0],[8,8,8,2,2,2,0,0,0],[8,8,2,2,2,0,0,0,5],[9,2,2,2,0,0,0,4,4],[2,2,2,0,0,0,4,4,4],[2,2,0,0,0,4,4,4,11],[3,3,0,0,4,4,4,12,12],[3,3,3,4,4,4,12,12,12],[6,3,3,4,4,13,12,12,14]],[[0,0,1,0,0,1,0,0,1],[2,1,1,2,1,1,2,1,1],[2,2,3,2,2,3,2,2,0],[0,4,3,3,4,3,3,0,1],[5,4,4,5,4,4,2,1,1],[5,5,6,5,5,3,2,2,0],[0,1,6,6,4,3,3,0,1],[1,1,2,5,4,4,2,1,1],[0,2,2,5,5,0,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(1,2),(0,2),(2,1)],[(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3)],[(2,2,3,2),(2,2,3,0),(2,3,3,3),(0,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,0,2),(2,2,3,3,0,0),(2,2,3,3,3,2),(2,2,3,3,3,0),(2,3,3,3,3,3),(0,2,2,3,0,0),(0,0,3,3,0,0),(0,3,3,3,3,0)],[2,1,0,3]⟩,⟨[(3,4)],[(3,3,4,3),(3,4,0,0)],[(3,3,3,4,3,3),(3,3,4,0,0,3),(3,4,0,0,0,0)],[2,1,0]⟩,⟨[],[(1,1,1,3)],[(1,1,1,1,1,3),(1,1,1,1,3,1)],[2,0]⟩,⟨[(2,1)],[(2,1,1,1)],[(2,1,1,1,1,1)],[1,0,2]⟩,⟨[(3,2)],[(3,2,2,2),(3,0,2,3),(3,3,2,3)],[(3,2,2,2,2,2),(3,0,2,2,2,3),(3,3,2,2,2,3),(3,3,0,2,3,3),(3,3,3,2,3,3)],[2,1,3]⟩,⟨[(3,2)],[(0,0,2,3),(3,2,2,2)],[(0,0,2,2,2,3),(0,0,0,2,3,0),(3,2,2,2,2,2)],[1,0]⟩,⟨[],[(2,0,0,0)],[(2,0,0,0,0,0)],[1]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[109,182,219,109,183,221,107,190],[7,6,4,46,27,36,45,54,1,63,3,74,75,34,76,77,61,26,53,0,80],[[19,8,8,10,2,2,1,0,0],[8,8,8,2,2,2,0,0,0],[8,8,2,2,2,0,0,0,17],[4,2,2,2,0,0,0,13,13],[5,2,2,0,0,0,13,13,13],[6,3,3,0,0,13,13,13,18],[7,3,3,3,13,13,13,16,16],[9,9,3,3,13,13,16,16,16],[9,9,11,12,14,15,16,16,20]],[[0,0,1,0,0,1,0,0,1],[2,1,1,2,1,1,2,1,1],[2,2,3,2,2,3,2,2,0],[0,4,3,3,4,3,3,0,1],[0,4,4,5,4,4,2,1,1],[0,0,1,5,5,3,2,2,0],[0,1,1,2,4,3,3,0,1],[0,1,2,2,4,4,2,1,1],[1,1,0,0,0,0,2,2,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(1,2),(0,2),(2,1)],[(0,1,1,2),(0,0,2,2),(2,1,2,2)],[(0,1,1,1,1,2),(0,1,1,2,2,2),(0,0,1,1,2,0),(0,0,1,1,2,2),(0,0,0,2,2,0),(0,0,2,2,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,0,2]⟩,⟨[(3,1)],[],[],[2,1,0,3]⟩,⟨[(4,2)],[(0,2,2,4)],[(0,2,2,2,2,4)],[3,2,1,0,4]⟩,⟨[(5,2)],[(0,3,2,5)],[(1,3,3,2,5,0),(0,3,3,2,2,5)],[4,3,2,1,0,5]⟩,⟨[(6,3)],[(0,3,3,6)],[(1,4,3,3,6,0),(0,3,3,3,3,6)],[5,4,3,2,1,0,6]⟩,⟨[(7,5)],[(7,5,5,5),(7,7,5,3),(7,7,5,7)],[(7,5,5,5,5,5),(7,7,5,5,5,3),(7,7,5,5,5,7),(7,7,5,5,2,3),(7,7,7,5,3,7),(7,7,7,5,7,7)],[6,5,4,1,0,7]⟩,⟨[(3,6),(6,3)],[(3,3,3,6),(1,3,6,6)],[(3,3,3,3,3,6),(3,3,3,3,6,3),(2,3,3,6,6,1),(1,3,3,3,6,6),(1,3,6,6,6,6)],[5,4,3,0,6]⟩,⟨[(5,3)],[(1,5,3,1),(5,3,3,3)],[(1,1,5,3,1,1),(1,5,3,3,3,1),(5,3,3,3,3,3)],[4,2,1,0]⟩,⟨[(2,4)],[(0,2,4,0)],[(2,2,2,4,0,0),(0,0,2,4,0,0)],[3,2,1,0,4]⟩,⟨[(3,5)],[(3,3,5,0)],[(3,3,3,5,0,3),(1,3,3,5,0,1)],[4,3,2,0,5]⟩,⟨[(4,5),(3,5)],[(4,4,5,4),(4,4,5,3),(4,5,5,5),(3,5,5,3)],[(4,4,4,5,4,4),(4,4,4,5,3,4),(4,4,5,5,3,3),(4,4,5,5,5,4),(4,4,5,5,5,3),(4,5,5,5,5,5),(3,4,4,5,3,3),(3,3,5,5,3,3),(3,5,5,5,5,3)],[]⟩]⟩,
  ⟨4,[109,219,182,109,219,182,109,219],[1,3,4,53,6,7,26,0,9,18,79,80,36,45,76,63,72,73],[[7,0,0,1,2,2,4,5,5],[8,0,0,0,2,2,2,5,5],[9,9,0,0,0,2,2,2,6],[9,9,9,0,0,0,2,2,2],[12,9,9,9,0,0,0,2,2],[13,13,9,9,9,0,0,0,3],[13,13,13,9,9,9,0,0,0],[15,13,13,13,9,9,9,0,0],[16,17,13,13,14,9,9,10,11]],[[0,0,1,0,0,1,0,0,1],[0,1,1,2,1,1,2,1,1],[0,1,2,2,3,2,2,3,0],[1,1,2,3,3,4,3,3,4],[0,2,2,3,4,4,5,4,4],[0,1,3,3,4,5,5,6,0],[1,1,2,4,4,5,6,6,7],[0,2,2,3,5,5,6,7,7],[0,0,3,3,0,6,6,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2]⟩,⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,1,1,2)],[(0,1,1,1,1,2)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,2,2,3),(0,2,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,3,3,0),(0,2,2,2,3,3),(0,2,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,3]⟩,⟨[(1,2)],[(0,1,2,0)],[(1,1,1,2,0,0),(0,0,1,2,0,0)],[1,0,2]⟩,⟨[],[(2,2,3,0)],[(2,2,2,3,0,2),(1,2,2,3,0,1)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨8,[109,219,182,109,219,182,237,187],[1,3,4,53,62,71,69,80,77,18,76,45,36,0,9,6,7,26,63,72,73],[[13,0,0,1,2,2,15,16,16],[14,0,0,0,2,2,2,16,16],[9,9,0,0,0,2,2,2,17],[9,9,9,0,0,0,2,2,2],[12,9,9,9,0,0,0,2,2],[11,11,9,9,9,0,0,0,3],[11,11,11,9,9,9,0,0,4],[18,11,11,11,9,9,6,6,5],[19,20,11,11,10,8,6,6,7]],[[0,0,1,0,0,1,0,0,1],[0,1,1,2,1,1,2,1,1],[0,1,2,2,3,2,2,3,0],[1,1,2,3,3,4,3,3,4],[0,2,2,3,4,4,5,4,4],[0,1,3,3,4,5,5,6,0],[1,1,2,4,4,5,6,6,0],[0,2,2,3,5,5,0,1,0],[0,0,3,3,0,0,1,1,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(4,5),(5,0)],[(4,4,5,5),(4,1,0,5)],[(4,4,4,5,5,4),(4,4,1,0,5,5),(4,4,5,5,5,5),(4,2,1,0,5,4)],[4,3,1,0,5]⟩,⟨[],[(0,1,5,0)],[(4,2,1,5,0,0),(0,0,1,5,0,0)],[4,3,0]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,3),(4,1),(4,0)],[(3,3,3,4),(4,3,1,4),(4,3,4,4),(4,1,1,0)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,1,4,4),(3,3,3,4,4,4),(4,3,3,3,4,4),(4,3,3,1,1,4),(4,3,1,1,0,4),(4,3,4,4,4,4),(4,1,1,1,1,0),(4,4,3,1,4,4),(4,4,3,4,4,4)],[3,2,1,0,4]⟩,⟨[(0,5)],[(0,0,1,5)],[(0,0,2,2,1,5),(0,0,0,1,5,0)],[4,3,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,1,1,5),(5,1,0,5),(5,1,5,5)],[(1,1,1,1,1,5),(1,1,1,1,5,1),(1,1,1,0,5,5),(1,1,1,5,5,5),(5,1,1,2,0,5),(5,1,1,1,5,5),(5,1,5,5,5,5),(5,5,1,0,5,5),(5,5,1,5,5,5)],[4,3,1,5]⟩,⟨[(4,1)],[(1,1,1,4),(4,1,0,0)],[(1,1,1,1,1,4),(1,1,1,1,4,1),(1,1,1,0,0,4),(4,1,1,1,0,0),(4,1,0,0,0,0)],[3,2,1,0]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,4,4,5),(5,4,2,2)],[(0,4,4,4,4,5),(0,4,4,2,2,5),(5,4,4,4,2,2),(5,4,2,2,2,2)],[3,1]⟩,⟨[(2,1)],[(1,2,1,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2)],[(2,2,3,2,2,2),(2,0,3,3,2,2),(2,3,2,2,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2)],[2,1,3]⟩,⟨[(2,3)],[(2,3,2,2),(0,0,3,2)],[(2,2,3,2,2,2),(2,0,0,3,2,2),(2,3,2,2,2,2),(0,0,0,3,2,0),(0,0,3,2,2,2)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨4,[111,218,183,109,219,182,237,187],[28,36,27,9,45,11,77,76,69,0,1,2,3,4,53,62,71,80,6,7,26,63,72,73],[[9,10,11,12,13,13,18,19,19],[3,3,5,5,13,13,13,19,19],[3,3,5,5,5,13,13,13,20],[2,0,0,5,5,5,13,13,13],[1,0,0,0,5,5,5,13,13],[4,4,0,0,0,5,5,5,14],[4,4,4,0,0,0,5,5,15],[21,4,4,4,0,0,8,8,16],[22,23,4,4,7,6,8,8,17]],[[0,0,0,0,0,1,0,0,1],[0,1,0,1,1,1,2,1,1],[1,1,1,1,2,2,2,3,0],[0,0,1,2,2,3,3,3,4],[0,1,1,2,3,3,4,4,4],[0,1,2,2,3,4,4,5,0],[1,1,2,3,3,4,5,5,0],[0,2,2,3,4,4,0,1,0],[0,0,3,3,0,0,1,1,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(2,1)],[(2,1,1,0)],[(2,1,1,1,1,0)],[1,0,2]⟩,⟨[(3,2)],[(3,3,2,0)],[(3,3,2,2,1,0),(3,3,3,2,0,3)],[2,1,0,3]⟩,⟨[(3,4),(4,3)],[(3,3,3,4),(2,3,4,4),(4,3,4,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,4,4,4),(2,3,3,3,4,4),(2,3,4,4,4,4),(1,3,3,4,4,2),(4,3,3,3,4,4),(4,3,4,4,4,4),(4,4,3,4,4,4)],[3,1,0,4]⟩,⟨[(3,4),(1,4),(4,3)],[(3,4,3,3),(1,4,3,3),(1,4,4,1),(4,4,4,3)],[(3,3,4,3,3,3),(3,4,3,3,3,3),(3,4,4,4,3,3),(1,1,4,3,3,2),(1,1,4,4,1,1),(1,4,3,3,3,3),(1,4,4,3,3,1),(1,4,4,4,3,3),(1,4,4,4,4,1),(4,4,4,3,3,3),(4,4,4,4,3,4),(4,4,4,4,4,3)],[3,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(2,4,5,2)],[(4,4,4,0,5,4),(4,4,4,5,2,2),(2,4,4,0,5,2),(2,2,4,5,2,2)],[4,3,2,1,0,5]⟩,⟨[(5,6),(2,6)],[(5,2,6,5),(5,6,6,1),(2,2,6,6)],[(5,5,2,6,5,5),(5,5,6,6,1,0),(5,2,2,6,6,5),(5,2,6,6,1,5),(5,6,6,6,6,1),(2,2,2,6,5,5),(2,2,2,6,6,2),(2,2,6,6,6,6)],[]⟩]⟩,
  ⟨4,[125,214,187,237,182,219,109,183],[31,54,72,63,73,74,12,42,14,3,4,5,6,1,7,26,35,44,53,61,27,77,0,80],[[22,13,13,9,10,11,12,14,14],[13,13,13,6,6,8,8,14,14],[13,13,6,6,6,8,8,8,15],[20,6,6,6,0,0,8,8,16],[6,6,6,0,0,0,7,7,17],[6,6,0,0,0,7,7,7,18],[1,0,0,0,7,7,7,19,19],[3,0,0,7,7,7,19,19,19],[2,4,5,7,7,21,19,19,23]],[[0,0,1,0,0,0,0,0,1],[2,1,1,0,1,0,1,1,1],[2,2,2,1,1,1,1,2,0],[0,3,2,2,0,1,2,2,0],[4,3,3,2,1,1,0,1,0],[4,4,3,2,2,2,1,1,0],[0,4,3,3,3,2,2,0,1],[0,4,4,4,3,3,2,1,1],[0,0,0,4,4,0,2,2,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,2)],[(1,2,2,3)],[(1,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,1)],[(2,3,3,4,1,0)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,0)],[(4,4,4,5,0,4),(1,4,4,5,0,2)],[4,3,1,0,5]⟩,⟨[(5,4)],[(5,4,4,4),(5,5,4,3),(5,5,4,5)],[(5,4,4,4,4,4),(5,5,4,4,4,3),(5,5,4,4,4,5),(5,5,4,4,2,3),(5,5,5,4,3,5),(5,5,5,4,5,5)],[4,1,0,5]⟩,⟨[(3,4)],[(3,3,4,3),(3,4,4,1),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,4,4,1,3),(3,3,4,4,1,2),(3,3,4,4,4,3),(3,4,4,4,4,1),(3,4,4,4,4,4)],[3,0,4]⟩,⟨[(2,3),(1,3),(3,2),(3,0)],[(2,3,0,2),(1,3,2,2),(1,3,3,1),(3,3,0,0),(3,3,3,2)],[(2,2,3,0,2,2),(2,3,0,0,0,2),(2,3,3,0,0,2),(1,1,3,2,2,1),(1,1,3,3,1,1),(1,3,2,2,2,2),(1,3,3,2,2,1),(1,3,3,3,2,2),(1,3,3,3,3,1),(3,3,0,0,0,0),(3,3,3,0,2,2),(3,3,3,0,0,3),(3,3,3,3,2,3),(3,3,3,3,3,2)],[]⟩]⟩,
  ⟨4,[125,214,187,237,182,219,110,181],[14,31,12,54,42,3,4,5,6,1,7,26,35,44,53,61,27,77,0,72,80],[[18,9,9,5,6,7,8,10,10],[9,9,9,2,2,0,0,10,10],[9,9,2,2,2,0,0,0,11],[16,2,2,2,1,1,0,0,12],[2,2,2,1,1,1,4,4,13],[2,2,1,1,1,4,4,4,14],[3,3,1,1,4,4,4,15,15],[3,3,3,4,4,4,15,15,15],[19,3,3,4,4,17,15,15,20]],[[0,0,1,0,0,0,0,0,1],[2,1,1,0,1,0,1,1,1],[2,2,2,1,1,1,1,2,0],[0,3,2,2,0,1,2,2,0],[4,3,3,2,1,1,0,1,0],[4,4,3,2,2,2,1,1,0],[0,1,3,3,3,2,2,0,1],[1,1,2,4,3,3,2,1,1],[0,2,2,4,4,0,2,2,0]],.soundZero [⟨[(0,1),(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,2),(2,1,0,0),(2,0,0,0),(2,2,0,2)],[(2,1,1,1,1,2),(2,1,1,1,0,0),(2,1,1,0,0,2),(2,1,0,0,0,0),(2,0,0,0,0,0),(2,2,1,1,2,2),(2,2,1,0,0,2),(2,2,0,0,0,2),(2,2,2,0,2,2)],[1,0,2]⟩,⟨[(1,3),(0,3),(3,1)],[(0,1,1,3),(0,0,3,3),(3,1,3,3)],[(0,1,1,1,1,3),(0,1,1,3,3,3),(0,0,1,1,3,0),(0,0,1,1,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,1,3,3,3,3),(3,3,1,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(2,4),(0,4)],[(3,3,4,4),(2,3,4,2),(2,2,4,2),(2,2,4,0),(2,4,4,4),(0,4,4,0)],[(3,3,3,4,2,2),(3,3,3,4,4,3),(3,3,4,4,4,4),(2,3,3,4,4,2),(2,3,4,4,4,2),(2,2,3,4,2,2),(2,2,2,4,2,2),(2,2,2,4,0,2),(2,2,4,4,0,0),(2,2,4,4,4,2),(2,2,4,4,4,0),(2,4,4,4,4,4),(0,2,2,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[]⟩]⟩,
  ⟨2,[125,214,187,237,183,221,107,190],[12,31,14,3,4,5,6,7,1,26,35,42,44,53,61,46,27,36,45,54,63,74,75,76,77,0,80],[[25,8,8,3,4,5,6,7,7],[8,8,8,0,0,2,2,7,7],[8,8,0,0,0,2,2,2,9],[16,0,0,0,1,1,2,2,10],[17,0,0,1,1,1,11,11,12],[18,15,15,1,1,11,11,11,13],[19,15,15,15,11,11,11,14,14],[20,20,15,15,11,11,14,14,14],[20,20,21,22,23,24,14,14,26]],[[0,0,1,0,0,0,0,0,1],[2,1,1,0,1,0,1,1,1],[2,2,2,1,1,1,1,2,0],[0,3,2,2,0,1,2,2,0],[0,3,3,2,1,1,0,1,0],[0,0,1,2,2,2,1,1,0],[0,1,1,2,3,2,2,0,1],[0,1,2,2,3,3,2,1,1],[1,1,0,0,0,0,2,2,0]],.soundZero [⟨[(0,1)],[(0,0,1,0),(0,1,1,1)],[(0,0,0,1,0,0),(0,0,1,1,1,0),(0,1,1,1,1,1)],[0,1]⟩,⟨[(1,2),(0,2),(2,0)],[(1,2,0,0),(1,2,2,1),(2,2,2,0)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,0,0),(1,2,2,2,2,1),(2,2,2,2,0,2),(2,2,2,2,2,0)],[1,0,2]⟩,⟨[(3,2)],[],[],[2,1,0,3]⟩,⟨[(4,3)],[(0,4,3,3)],[(0,4,3,3,3,3)],[3,2,1,0,4]⟩,⟨[(5,2)],[(0,5,2,4)],[(1,0,5,2,4,4),(0,5,2,2,4,4)],[4,3,2,1,0,5]⟩,⟨[(6,3)],[(0,6,3,3)],[(1,0,6,3,3,5),(0,6,3,3,3,3)],[5,4,3,2,1,0,6]⟩,⟨[(4,7),(7,4)],[(4,7,4,4),(0,7,7,4)],[(4,4,7,4,4,4),(4,7,4,4,4,4),(1,0,7,7,4,4),(0,7,7,4,4,4),(0,7,7,7,7,4)],[6,5,4,3,2,7]⟩,⟨[(6,5)],[(6,5,5,5),(6,2,5,6),(6,6,5,6)],[(6,5,5,5,5,5),(6,2,5,5,5,6),(6,2,1,5,5,6),(6,6,5,5,5,6),(6,6,2,5,6,6),(6,6,6,5,6,6)],[5,4,3,0,6]⟩,⟨[(2,5)],[(1,1,5,2)],[(2,1,1,5,2,2),(1,1,1,5,2,1)],[4,3,2,1,0,5]⟩,⟨[(3,6)],[(3,0,6,3)],[(3,3,0,6,3,3),(2,2,0,6,3,3)],[5,4,3,1,0,6]⟩,⟨[(4,6),(3,6)],[(4,4,6,4),(4,3,6,4),(4,6,6,6),(3,3,6,6)],[(4,4,4,6,4,4),(4,4,3,6,4,4),(4,4,6,6,6,4),(4,3,3,6,6,4),(4,3,6,6,6,4),(4,6,6,6,6,6),(3,3,3,6,4,4),(3,3,3,6,6,3),(3,3,6,6,6,6)],[]⟩]⟩,
  ⟨4,[173,118,219,109,182,219,109,183],[23,6,4,54,63,72,73,74,34,8,3,1,27,0,53,61,77,80],[[13,11,11,10,2,2,1,1,9],[11,11,11,2,2,2,1,1,1],[11,11,2,2,2,0,0,1,1],[12,2,2,2,0,0,0,8,8],[2,2,2,0,0,0,8,8,8],[2,2,0,0,0,8,8,8,14],[3,0,0,0,8,8,8,15,15],[4,0,0,8,8,8,15,15,15],[5,6,7,8,8,16,15,15,17]],[[0,0,1,0,0,1,0,1,0],[2,1,1,2,1,1,1,1,2],[2,2,3,2,2,0,1,2,2],[0,4,3,3,2,1,1,0,1],[5,4,4,3,2,2,2,1,1],[5,5,4,3,3,3,2,2,0],[0,5,4,4,4,3,3,0,1],[0,5,5,5,4,4,2,1,1],[0,0,0,5,5,0,2,2,0]],.soundZero [⟨[(0,1),(1,0)],[(1,1,1,0)],[(1,1,1,1,0,1),(1,1,1,1,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(3,2)],[(0,0,2,3)],[(0,0,2,2,2,3),(0,0,0,2,3,0)],[2,1,0,3]⟩,⟨[(4,3)],[(0,3,3,4)],[(1,1,3,3,4,0),(0,3,3,3,3,4)],[3,2,1,0,4]⟩,⟨[],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(1,5,6,0)],[(2,5,5,6,0,1)],[5,4,3,1,0,6]⟩,⟨[(5,6)],[(5,5,6,0)],[(5,5,5,6,0,5),(2,5,5,6,0,1)],[5,4,3,0,6]⟩,⟨[(4,5),(3,5)],[(4,4,5,4),(4,3,5,4),(4,5,5,0),(4,5,5,5),(3,3,5,5)],[(4,4,4,5,4,4),(4,4,3,5,4,4),(4,4,5,5,0,4),(4,4,5,5,0,1),(4,4,5,5,5,4),(4,3,3,5,5,4),(4,3,5,5,5,4),(4,5,5,5,5,0),(4,5,5,5,5,5),(3,3,3,5,4,4),(3,3,3,5,5,3),(3,3,5,5,5,5)],[]⟩]⟩,
  ⟨2,[173,118,219,109,182,219,110,181],[23,6,4,54,34,8,72,3,1,27,0,53,61,77,80],[[10,8,8,7,2,2,1,1,5],[8,8,8,2,2,2,1,1,1],[8,8,2,2,2,0,0,1,1],[9,2,2,2,0,0,0,4,4],[2,2,2,0,0,0,4,4,4],[2,2,0,0,0,4,4,4,11],[3,3,0,0,4,4,4,12,12],[3,3,3,4,4,4,12,12,12],[6,3,3,4,4,13,12,12,14]],[[0,0,1,0,0,1,0,1,0],[2,1,1,2,1,1,1,1,2],[2,2,3,2,2,0,1,2,2],[0,4,3,3,2,1,1,0,1],[5,4,4,3,2,2,2,1,1],[5,5,4,3,3,3,2,2,0],[0,1,4,4,4,3,3,0,1],[1,1,2,5,4,4,2,1,1],[0,2,2,5,5,0,2,2,0]],.soundZero [⟨[(0,1),(1,0)],[(1,1,1,0)],[(1,1,1,1,0,1),(1,1,1,1,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(0,2,2,3),(0,0,3,3),(3,2,3,3)],[(0,2,2,2,2,3),(0,2,2,3,3,3),(0,0,2,2,3,0),(0,0,2,2,3,3),(0,0,0,3,3,0),(0,0,3,3,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(2,4),(0,4)],[(3,3,4,3),(3,3,4,0),(3,2,4,3),(3,4,4,4),(2,2,4,4),(0,4,4,0)],[(3,3,3,4,3,3),(3,3,3,4,0,3),(3,3,2,4,3,3),(3,3,4,4,0,0),(3,3,4,4,4,3),(3,3,4,4,4,0),(3,2,2,4,4,3),(3,2,4,4,4,3),(3,4,4,4,4,4),(2,2,2,4,3,3),(2,2,2,4,4,2),(2,2,4,4,4,4),(0,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[]⟩]⟩,
  ⟨2,[183,109,219,182,109,219,182,237],[3,5,6,35,8,2,1,10,0,9,18,27,62,71,79,78,80,45,54,75,72],[[8,6,5,0,0,1,2,2,4],[9,7,7,0,0,0,2,2,2],[10,7,7,7,0,0,0,2,2],[11,11,7,7,7,0,0,0,3],[11,11,11,7,7,7,0,0,0],[17,11,11,11,7,7,7,0,0],[18,18,11,11,11,7,7,7,12],[18,18,18,11,11,11,7,7,13],[20,18,18,19,11,11,15,14,16]],[[0,0,0,0,1,0,0,1,0],[0,0,1,1,1,2,1,1,2],[0,1,1,2,2,2,3,2,2],[0,1,2,2,3,3,3,4,0],[1,1,2,3,3,4,4,4,5],[0,2,2,3,4,4,5,5,5],[0,1,3,3,4,5,5,6,0],[1,1,2,4,4,5,6,6,0],[0,2,2,0,5,5,0,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0]⟩,⟨[],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3),(0,3),(3,2)],[(2,2,2,3),(1,2,2,3),(0,1,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,2,2,3),(1,2,2,3,3,3),(0,1,2,2,3,3),(0,1,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,1)],[(0,2,1,5)],[(0,2,3,1,1,5)],[4,2,1,0,5]⟩,⟨[(5,2)],[(0,2,2,5)],[(1,3,2,2,5,0),(0,2,2,2,2,5)],[4,2,0,5]⟩,⟨[(2,4),(4,2)],[(2,2,2,4),(0,2,4,4),(4,2,4,4)],[(2,2,2,2,2,4),(2,2,2,2,4,2),(2,2,2,4,4,4),(1,2,2,4,4,0),(0,2,2,2,4,4),(0,2,4,4,4,4),(4,2,2,2,4,4),(4,2,4,4,4,4),(4,4,2,4,4,4)],[3,2,4]⟩,⟨[(1,3)],[(2,2,3,1)],[(2,2,2,3,1,2),(1,2,2,3,1,1)],[2,1,0,3]⟩,⟨[(2,4)],[(2,0,4,2)],[(3,3,0,4,2,2),(2,2,0,4,2,2)],[2,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(3,4,5,3)],[(4,4,4,0,5,4),(4,4,4,5,3,3),(3,4,4,0,5,3),(3,3,4,5,3,3)],[4,3,2,1,0,5]⟩,⟨[],[(5,2,6,1)],[(5,5,2,6,1,0),(5,3,2,6,1,5)],[4]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[]⟩]⟩
]

def certs9 : List OrbCert := [
  ⟨8,[182,475,365,438,219,365,438,219,365],[6,5,3,50,2,0,20,80,90,27,8,29,39,48,93,69,78,96,99],[[5,5,4,2,2,1,0,0,10,10],[5,5,2,2,2,0,0,0,10,10],[6,2,2,2,0,0,0,9,9,11],[2,2,2,0,0,0,9,9,9,12],[2,2,0,0,0,9,9,9,13,13],[3,0,0,0,9,9,9,13,13,13],[0,0,0,9,9,9,13,13,13,15],[0,0,9,9,9,13,13,13,16,16],[7,9,9,9,13,13,13,16,16,16],[8,9,9,14,13,13,17,16,16,18]],[[0,1,0,0,1,0,0,1,0,1],[1,1,2,1,1,2,1,1,1,1],[0,3,2,2,3,2,2,0,1,0],[4,3,3,4,3,3,2,1,1,0],[4,4,5,4,4,3,2,2,0,1],[0,6,5,5,4,3,3,2,1,1],[7,6,6,5,4,4,3,2,2,0],[7,7,6,5,5,4,3,3,0,1],[0,7,6,6,5,4,4,2,1,1],[0,7,7,0,5,5,0,2,2,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,0,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,2,3,2),(2,2,3,1),(2,3,3,3),(1,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,1,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,2,3,3,3,1),(2,3,3,3,3,3),(1,3,3,3,3,0)],[2,3]⟩,⟨[(1,2),(2,0)],[(1,2,0,0),(1,2,2,1)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,2,1)],[1,0,2]⟩,⟨[(1,3)],[(0,0,3,1)],[(2,0,0,3,1,1),(0,0,0,3,1,0)],[1,0,3]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[(2,3)],[(2,2,3,2),(2,0,3,3),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,0,3,3,2),(2,2,3,3,3,2),(2,1,0,3,3,2),(2,0,3,3,3,3),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[],[(0,0,1,0)],[(0,0,0,1,0,0)],[]⟩]⟩,
  ⟨4,[182,475,365,438,219,365,438,219,366],[27,8,39,29,6,48,92,80,93,5,3,50,2,0,20,69,78,96,99],[[13,13,12,10,10,9,4,4,1,1],[13,13,10,10,10,4,4,4,1,1],[14,10,10,10,4,4,4,0,0,3],[10,10,10,4,4,4,0,0,0,2],[10,10,4,4,4,0,0,0,5,5],[11,4,4,4,0,0,0,5,5,5],[4,4,4,0,0,0,5,5,5,15],[4,4,0,0,0,5,5,5,16,16],[7,7,0,0,5,5,5,16,16,16],[7,7,6,8,5,5,17,16,16,18]],[[0,1,0,0,1,0,0,1,0,1],[1,1,2,1,1,2,1,1,1,1],[0,3,2,2,3,2,2,0,1,0],[4,3,3,4,3,3,2,1,1,0],[4,4,5,4,4,3,2,2,0,1],[0,6,5,5,4,3,3,2,1,1],[7,6,6,5,4,4,3,2,2,0],[7,7,6,5,5,4,3,3,0,1],[0,1,6,6,5,4,4,2,1,1],[1,1,0,0,5,5,0,2,2,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,0,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,3),(3,2,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,2,4,4,3),(3,3,4,4,4,3),(3,2,4,4,4,4),(3,1,2,4,4,3),(3,4,4,4,4,4)],[3,0,4]⟩,⟨[(2,3)],[],[],[2,1,0,3]⟩,⟨[(2,4),(4,3)],[(2,3,3,4),(2,2,4,4),(4,3,0,4)],[(2,3,3,3,3,4),(2,3,3,0,4,4),(2,2,3,3,4,2),(2,2,3,3,4,4),(2,2,2,4,4,2),(2,2,4,4,4,4),(4,4,3,0,4,4)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,1),(4,2,2,5)],[(4,4,4,5,1,4),(4,4,2,2,5,4),(4,4,2,2,5,1),(4,2,2,2,2,5),(0,4,4,5,1,0)],[]⟩]⟩,
  ⟨8,[182,475,365,438,219,365,439,218,367],[6,5,3,50,60,70,27,8,29,39,48,93,92,91,90,2,0,20,69,78,96,99],[[16,16,15,2,2,1,0,0,7,7],[16,16,2,2,2,0,0,0,7,7],[17,2,2,2,0,0,0,6,6,8],[2,2,2,0,0,0,6,6,6,9],[2,2,0,0,0,6,6,6,10,10],[3,0,0,0,6,6,6,10,10,10],[4,0,0,6,6,6,10,10,10,18],[5,5,6,6,6,10,10,10,19,19],[5,5,6,6,10,10,10,19,19,19],[14,13,12,11,10,10,20,19,19,21]],[[0,1,0,0,1,0,0,1,0,1],[1,1,2,1,1,2,1,1,1,1],[0,3,2,2,3,2,2,0,1,0],[4,3,3,4,3,3,2,1,1,0],[4,4,5,4,4,3,2,2,0,1],[0,6,5,5,4,3,3,2,1,1],[0,6,6,5,4,4,3,2,2,0],[0,1,6,5,5,4,3,3,0,1],[1,1,6,6,5,4,4,2,1,1],[0,0,0,0,5,5,0,2,2,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2)],[(0,0,1,1,1,2),(0,0,0,1,2,0)],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(1,1,2,2,3,0),(0,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,4)],[(1,3,3,4,4,0),(0,3,4,4,4,4)],[3,2,0,4]⟩,⟨[(3,4),(0,4)],[(3,3,4,3),(3,3,4,0),(3,4,4,4),(0,4,4,0)],[(3,3,3,4,3,3),(3,3,3,4,0,3),(3,3,4,4,0,0),(3,3,4,4,4,3),(3,3,4,4,4,0),(3,4,4,4,4,4),(1,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[3,2,0,4]⟩,⟨[(3,4),(4,0)],[(3,4,0,0),(3,4,4,3)],[(3,3,4,0,0,3),(3,3,4,4,3,3),(3,4,0,0,0,0),(3,4,4,0,0,3),(3,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(1,5)],[(0,0,5,1)],[(4,0,0,5,1,1),(0,0,0,5,1,0)],[3,2,1,0,5]⟩,⟨[(2,5)],[(2,0,5,2)],[(2,2,0,5,2,2),(1,1,0,5,2,2)],[4,3,2,0,5]⟩,⟨[(2,5)],[(2,2,5,2),(2,0,5,5),(2,5,5,5)],[(2,2,2,5,2,2),(2,2,0,5,5,2),(2,2,5,5,5,2),(2,1,0,5,5,2),(2,0,5,5,5,5),(2,5,5,5,5,5)],[4,3,2,5]⟩,⟨[(1,4)],[(1,0,0,4)],[(1,1,0,0,4,1),(1,0,0,0,0,4)],[3,2,1,0,4]⟩,⟨[(2,5)],[(2,2,0,5)],[(2,2,2,0,5,2),(2,2,1,1,0,5)],[4,3,2,1,0,5]⟩,⟨[(4,6)],[(4,3,0,6)],[(4,3,3,1,0,6),(4,3,3,0,6,4)],[]⟩]⟩,
  ⟨2,[219,365,438,219,365,438,219,365,438],[68,59,38,95,29,8,92,7,5,70,4,2,40,0,1,10,89,98,99],[[13,14,11,11,10,8,8,7,5,5],[15,11,11,11,8,8,8,5,5,5],[11,11,11,8,8,8,5,5,5,4],[11,11,8,8,8,5,5,5,2,2],[12,8,8,8,5,5,5,2,2,2],[8,8,8,5,5,5,2,2,2,1],[8,8,5,5,5,2,2,2,0,0],[9,5,5,5,2,2,2,0,0,0],[5,5,5,2,2,2,0,0,0,16],[5,5,6,2,2,3,0,0,17,18]],[[0,0,0,1,0,0,1,0,0,1],[0,2,1,1,2,1,1,2,1,1],[3,2,2,3,2,2,3,2,2,0],[3,3,4,3,3,4,3,3,0,1],[0,5,4,4,5,4,4,2,1,1],[6,5,5,6,5,5,3,2,2,0],[6,6,7,6,6,4,3,3,0,1],[0,8,7,7,5,4,4,2,1,1],[9,8,8,6,5,5,3,2,2,0],[9,9,0,6,6,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,2,1,2),(2,2,0,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,2,1,2,2),(2,2,2,0,2,2)],[1,2]⟩,⟨[(0,2)],[(0,1,1,2),(0,0,2,0)],[(0,1,1,1,1,2),(0,0,1,1,2,0),(0,0,0,2,0,0)],[1,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1),(3,0)],[(3,1,1,1),(3,0,1,1),(3,3,1,3),(3,3,0,3)],[(3,1,1,1,1,1),(3,0,1,1,1,1),(3,3,1,1,1,3),(3,3,0,1,1,3),(3,3,3,1,3,3),(3,3,3,0,3,3)],[2,1,3]⟩,⟨[(0,3)],[(0,1,1,3),(0,0,3,0)],[(0,1,1,1,1,3),(0,0,1,1,3,0),(0,0,0,3,0,0)],[2,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1)],[(3,1,1,1,1,1)],[2,1,0,3]⟩,⟨[(4,2)],[(1,0,2,4),(4,2,2,2)],[(1,0,2,2,2,4),(4,2,2,2,2,2)],[3]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[219,365,438,219,365,438,219,365,439],[68,59,38,95,29,8,92,91,90,80,70,5,7,4,2,40,0,1,10,89,98,99],[[16,17,14,14,13,11,11,12,5,5],[18,14,14,14,11,11,11,5,5,5],[14,14,14,11,11,11,5,5,5,4],[14,14,11,11,11,5,5,5,2,2],[15,11,11,11,5,5,5,2,2,2],[11,11,11,5,5,5,2,2,2,1],[11,11,5,5,5,2,2,2,0,0],[10,5,5,5,2,2,2,0,0,0],[9,5,5,2,2,2,0,0,0,19],[8,7,6,2,2,3,0,0,20,21]],[[0,0,0,1,0,0,1,0,0,1],[0,2,1,1,2,1,1,2,1,1],[3,2,2,3,2,2,3,2,2,0],[3,3,4,3,3,4,3,3,0,1],[0,5,4,4,5,4,4,2,1,1],[6,5,5,6,5,5,3,2,2,0],[6,6,7,6,6,4,3,3,0,1],[0,8,7,7,5,4,4,2,1,1],[0,8,8,6,5,5,3,2,2,0],[0,0,0,6,6,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,2,1,2),(2,2,0,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,2,1,2,2),(2,2,2,0,2,2)],[1,2]⟩,⟨[(0,2)],[(0,1,1,2),(0,0,2,0)],[(0,1,1,1,1,2),(0,0,1,1,2,0),(0,0,0,2,0,0)],[1,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1),(3,0)],[(3,1,1,1),(3,0,1,1),(3,3,1,3),(3,3,0,3)],[(3,1,1,1,1,1),(3,0,1,1,1,1),(3,3,1,1,1,3),(3,3,0,1,1,3),(3,3,3,1,3,3),(3,3,3,0,3,3)],[2,1,3]⟩,⟨[(0,3)],[(0,1,1,3)],[(0,1,1,1,1,3),(0,0,1,1,3,0)],[2,1,0,3]⟩,⟨[(1,4)],[(1,1,0,4)],[(1,1,2,2,0,4),(1,1,1,0,4,1)],[3,1,0,4]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,3)],[(5,3,1,0)],[(5,3,3,2,1,0)],[4,3,1,0,5]⟩,⟨[(5,3)],[(5,3,3,0)],[(5,3,3,3,3,0),(5,3,3,2,1,0)],[4,3,0,5]⟩,⟨[(4,2)],[(4,2,2,2),(4,4,2,0),(4,4,2,4)],[(4,2,2,2,2,2),(4,4,2,2,2,0),(4,4,2,2,2,4),(4,4,2,2,1,0),(4,4,4,2,0,4),(4,4,4,2,4,4)],[3,2,4]⟩,⟨[(3,1)],[(0,3,1,0),(3,1,1,1)],[(0,0,3,1,0,0),(0,3,1,1,1,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1)],[(3,1,1,1,1,1)],[2,1,0,3]⟩,⟨[(4,2)],[(1,0,2,4),(4,2,2,2)],[(1,0,2,2,2,4),(4,2,2,2,2,2)],[3]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[219,365,438,219,365,438,219,366,437],[68,59,38,95,29,8,70,5,7,90,4,2,40,0,1,10,89,98,99],[[13,14,11,11,10,7,7,8,5,5],[15,11,11,11,7,7,7,5,5,5],[11,11,11,7,7,7,5,5,5,4],[11,11,7,7,7,5,5,5,2,2],[12,7,7,7,5,5,5,2,2,2],[7,7,7,5,5,5,2,2,2,1],[7,7,5,5,5,2,2,2,0,0],[6,6,5,5,2,2,2,0,0,0],[6,6,6,2,2,2,0,0,0,16],[9,6,6,2,2,3,0,0,17,18]],[[0,0,0,1,0,0,1,0,0,1],[0,2,1,1,2,1,1,2,1,1],[3,2,2,3,2,2,3,2,2,0],[3,3,4,3,3,4,3,3,0,1],[0,5,4,4,5,4,4,2,1,1],[6,5,5,6,5,5,3,2,2,0],[6,6,7,6,6,4,3,3,0,1],[0,1,7,7,5,4,4,2,1,1],[1,1,2,6,5,5,3,2,2,0],[0,2,2,6,6,0,3,3,0,0]],.exact [⟨[],[],[],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,2,1,2),(2,2,0,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,2,1,2,2),(2,2,2,0,2,2)],[1,2]⟩,⟨[(0,2)],[(0,1,1,2),(0,0,2,0)],[(0,1,1,1,1,2),(0,0,1,1,2,0),(0,0,0,2,0,0)],[1,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1),(3,0)],[(3,1,1,1),(3,0,1,1),(3,3,1,3),(3,3,0,3)],[(3,1,1,1,1,1),(3,0,1,1,1,1),(3,3,1,1,1,3),(3,3,0,1,1,3),(3,3,3,1,3,3),(3,3,3,0,3,3)],[2,1,3]⟩,⟨[(0,3),(3,1),(3,0)],[(0,0,1,3),(3,1,1,3),(3,0,3,3)],[(0,0,1,1,1,3),(0,0,1,1,3,3),(0,0,0,1,3,0),(3,1,1,1,1,3),(3,0,0,1,3,3),(3,0,3,3,3,3),(3,3,1,1,3,3),(3,3,0,3,3,3)],[2,0,3]⟩,⟨[(3,1),(3,0)],[(3,1,1,1),(3,1,1,0),(3,3,1,3),(3,3,0,0)],[(3,1,1,1,1,1),(3,1,1,1,1,0),(3,1,1,0,0,0),(3,3,1,1,1,3),(3,3,1,1,0,0),(3,3,1,1,0,3),(3,3,0,0,0,0),(3,3,3,1,3,3),(3,3,3,0,0,3)],[2,1,0,3]⟩,⟨[(4,2)],[(0,4,2,0),(4,2,2,2)],[(0,0,4,2,0,0),(0,4,2,2,2,0),(4,2,2,2,2,2)],[3,1,0]⟩,⟨[],[(1,1,1,3)],[(1,1,1,1,1,3),(1,1,1,1,3,1)],[2,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1)],[(3,1,1,1,1,1)],[2,1,0,3]⟩,⟨[(4,2)],[(1,0,2,4),(4,2,2,2)],[(1,0,2,2,2,4),(4,2,2,2,2,2)],[3]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[219,438,365,219,438,365,219,438,365],[10,30,40,96,60,70,93,90,0,1,2,89,99,4,5,59,7,8,29],[[8,9,10,10,13,14,14,16,17,17],[0,0,10,10,10,14,14,14,17,17],[0,0,0,10,10,10,14,14,14,18],[1,0,0,0,10,10,10,14,14,14],[2,2,0,0,0,10,10,10,14,14],[2,2,2,0,0,0,10,10,10,15],[4,2,2,2,0,0,0,10,10,10],[5,5,2,2,2,0,0,0,10,10],[5,5,5,2,2,2,0,0,0,11],[7,5,5,6,2,2,3,0,0,12]],[[0,0,0,1,0,0,1,0,0,1],[0,1,1,1,2,1,1,2,1,1],[1,1,2,2,2,3,2,2,3,0],[0,2,2,3,3,3,4,3,3,4],[0,1,3,3,4,4,4,5,4,4],[1,1,2,4,4,5,5,5,6,0],[0,2,2,3,5,5,6,6,6,7],[0,1,3,3,4,6,6,7,7,7],[1,1,2,4,4,5,7,7,8,0],[0,2,2,0,5,5,0,8,8,0]],.exact [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[1,0]⟩,⟨[(2,0)],[(0,0,0,2)],[(0,0,0,0,0,2),(0,0,0,0,2,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,1,1,3),(0,1,3,3),(3,1,3,3)],[(1,1,1,1,1,3),(1,1,1,1,3,1),(1,1,1,3,3,0),(1,1,1,3,3,3),(0,1,1,1,3,3),(0,1,3,3,3,3),(3,1,1,1,3,3),(3,1,3,3,3,3),(3,3,1,3,3,3)],[2,1,3]⟩,⟨[(1,3)],[(1,1,1,3),(0,1,3,0)],[(1,1,1,1,1,3),(1,1,1,1,3,1),(1,1,1,3,0,0),(0,1,1,1,3,0),(0,0,1,3,0,0)],[2,0]⟩,⟨[],[(0,0,0,2)],[(0,0,0,0,0,2),(0,0,0,0,2,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[(2,1)],[(0,2,1,1)],[(0,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2),(3,3,3,2)],[(2,2,3,2,2,2),(2,3,2,2,2,2),(2,3,3,3,2,2),(1,0,3,3,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2),(3,3,3,2,2,2),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,3]⟩,⟨[(1,2)],[(0,0,2,1)],[(1,0,0,2,1,1),(0,0,0,2,1,0)],[1,0,2]⟩,⟨[],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[1]⟩,⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[0]⟩,⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[]⟩]⟩,
  ⟨8,[219,438,365,219,438,365,475,182,493],[10,30,40,96,97,98,78,99,69,2,59,5,4,0,1,7,8,29,60,70,93,90],[[13,14,9,9,12,11,11,15,16,16],[0,0,9,9,9,11,11,11,16,16],[0,0,0,9,9,9,11,11,11,17],[1,0,0,0,9,9,9,11,11,11],[2,2,0,0,0,9,9,9,11,11],[2,2,2,0,0,0,9,9,9,10],[18,2,2,2,0,0,0,9,9,8],[19,19,2,2,2,0,0,0,6,6],[19,19,19,2,2,2,0,0,6,6],[21,19,19,20,2,2,3,4,5,7]],[[0,0,0,1,0,0,1,0,0,1],[0,1,1,1,2,1,1,2,1,1],[1,1,2,2,2,3,2,2,3,0],[0,2,2,3,3,3,4,3,3,4],[0,1,3,3,4,4,4,5,4,4],[1,1,2,4,4,5,5,5,6,0],[0,2,2,3,5,5,6,6,6,0],[0,1,3,3,4,6,6,7,0,1],[1,1,2,4,4,5,7,7,1,1],[0,2,2,0,5,5,0,0,0,0]],.exact [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(0,1,2,0)],[(1,1,1,2,0,0),(0,0,1,2,0,0)],[1,0,2]⟩,⟨[(2,3)],[(2,2,3,0)],[(2,2,2,3,0,2),(1,2,2,3,0,1)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(4,5),(5,0)],[(4,5,0,1),(4,5,5,4)],[(4,4,5,0,1,2),(4,4,5,5,4,4),(4,5,5,0,1,4),(4,5,5,5,5,4)],[4,3,1,0,5]⟩,⟨[],[(0,0,5,1)],[(4,0,0,5,1,2),(0,0,0,5,1,0)],[4,3,0]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,3),(4,1),(4,0)],[(3,4,3,3),(4,0,1,1),(4,4,1,3),(4,4,4,3)],[(3,3,4,3,3,3),(3,4,3,3,3,3),(3,4,4,1,3,3),(3,4,4,4,3,3),(4,0,1,1,1,1),(4,4,1,1,3,3),(4,4,0,1,1,3),(4,4,4,3,3,3),(4,4,4,1,3,4),(4,4,4,4,3,4),(4,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(0,5)],[(0,5,1,0)],[(0,0,5,1,0,0),(0,5,1,2,2,0)],[4,3,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,5,1,1),(5,5,0,1),(5,5,5,1)],[(1,1,5,1,1,1),(1,5,1,1,1,1),(1,5,5,0,1,1),(1,5,5,5,1,1),(5,5,0,2,1,1),(5,5,5,1,1,1),(5,5,5,0,1,5),(5,5,5,5,1,5),(5,5,5,5,5,1)],[4,3,1,5]⟩,⟨[(4,1)],[(1,4,1,1),(4,0,0,1)],[(1,1,4,1,1,1),(1,4,1,1,1,1),(1,4,0,0,1,1),(4,0,0,1,1,1),(4,0,0,0,0,1)],[3,2,1,0]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,5,4,4),(5,2,2,4)],[(0,5,4,4,4,4),(0,5,2,2,4,4),(5,2,2,4,4,4),(5,2,2,2,2,4)],[3,1]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[]⟩]⟩,
  ⟨4,[347,237,438,219,365,438,219,365,439],[26,7,5,70,80,90,91,92,38,9,4,2,40,59,68,95,0,1,10,89,98,99],[[16,17,11,11,10,2,2,1,1,9],[18,11,11,11,2,2,2,1,1,1],[11,11,11,2,2,2,0,0,1,1],[11,11,2,2,2,0,0,0,8,8],[12,2,2,2,0,0,0,8,8,8],[2,2,2,0,0,0,8,8,8,13],[2,2,0,0,0,8,8,8,14,14],[3,0,0,0,8,8,8,14,14,14],[4,0,0,8,8,8,14,14,14,19],[5,6,7,8,8,15,14,14,20,21]],[[0,0,0,1,0,0,1,0,1,0],[0,2,1,1,2,1,1,1,1,2],[3,2,2,3,2,2,0,1,2,2],[3,3,4,3,3,2,1,1,0,1],[0,5,4,4,3,2,2,2,1,1],[6,5,5,4,3,3,3,2,2,0],[6,6,5,4,4,4,3,3,0,1],[0,6,5,5,5,4,4,2,1,1],[0,6,6,6,5,5,3,2,2,0],[0,0,0,6,6,0,3,3,0,0]],.soundZero [⟨[(0,1),(1,0)],[(1,1,1,0)],[(1,1,1,1,0,1),(1,1,1,1,1,0)],[0,1]⟩,⟨[(2,1),(2,0)],[(2,1,1,1),(2,0,1,1),(2,0,0,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,1),(2,0,0,1,1,2),(2,0,0,0,1,1),(2,0,0,0,0,2),(2,2,1,1,1,2),(2,2,0,1,1,2),(2,2,0,0,2,2),(2,2,2,1,2,2)],[1,0,2]⟩,⟨[(3,2)],[(0,0,2,3)],[(0,0,2,2,2,3),(0,0,0,2,3,0)],[2,1,0,3]⟩,⟨[(4,3)],[(0,3,3,4)],[(1,1,3,3,4,0),(0,3,3,3,3,4)],[3,2,1,0,4]⟩,⟨[],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(1,5,6,0)],[(2,5,5,6,0,1)],[5,4,3,1,0,6]⟩,⟨[(5,6)],[(5,5,6,0)],[(5,5,5,6,0,5),(2,5,5,6,0,1)],[5,4,3,0,6]⟩,⟨[(4,5),(3,5)],[(4,4,5,4),(4,3,5,4),(4,5,5,0),(4,5,5,5),(3,3,5,5)],[(4,4,4,5,4,4),(4,4,3,5,4,4),(4,4,5,5,0,4),(4,4,5,5,0,1),(4,4,5,5,5,4),(4,3,3,5,5,4),(4,3,5,5,5,4),(4,5,5,5,5,0),(4,5,5,5,5,5),(3,3,3,5,4,4),(3,3,3,5,5,3),(3,3,5,5,5,5)],[]⟩]⟩,
  ⟨2,[439,365,219,438,365,219,438,365,475],[3,5,6,49,8,9,19,2,1,11,0,10,20,30,79,89,98,97,99,50,60,94,80,90,91],[[10,8,7,0,0,1,2,2,4,5],[11,9,9,0,0,0,2,2,2,6],[12,9,9,9,0,0,0,2,2,2],[13,13,9,9,9,0,0,0,2,2],[13,13,13,9,9,9,0,0,0,3],[19,13,13,13,9,9,9,0,0,0],[20,20,13,13,13,9,9,9,0,0],[20,20,20,13,13,13,9,9,9,14],[22,20,20,20,13,13,13,9,9,15],[23,24,20,20,21,13,13,17,16,18]],[[0,0,0,0,1,0,0,1,0,0],[0,0,1,1,1,2,1,1,2,0],[0,1,1,2,2,2,3,2,2,3],[0,1,2,2,3,3,3,4,3,3],[1,1,2,3,3,4,4,4,5,0],[0,2,2,3,4,4,5,5,5,6],[0,1,3,3,4,5,5,6,6,6],[1,1,2,4,4,5,6,6,7,0],[0,2,2,3,5,5,6,7,7,0],[0,0,3,3,0,6,6,0,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(2,4)],[(2,4,2,2),(1,0,4,2)],[(2,2,4,2,2,2),(2,1,0,4,2,2),(2,4,2,2,2,2),(1,0,4,2,2,2)],[3]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3),(0,3),(3,2)],[(2,2,2,3),(1,2,2,3),(0,1,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,2,2,3),(1,2,2,3,3,3),(0,1,2,2,3,3),(0,1,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,1)],[(0,2,1,5)],[(0,2,3,1,1,5)],[4,2,1,0,5]⟩,⟨[(5,2)],[(0,2,2,5)],[(1,3,2,2,5,0),(0,2,2,2,2,5)],[4,2,0,5]⟩,⟨[(2,4),(4,2)],[(2,2,2,4),(0,2,4,4),(4,2,4,4)],[(2,2,2,2,2,4),(2,2,2,2,4,2),(2,2,2,4,4,4),(1,2,2,4,4,0),(0,2,2,2,4,4),(0,2,4,4,4,4),(4,2,2,2,4,4),(4,2,4,4,4,4),(4,4,2,4,4,4)],[3,2,4]⟩,⟨[(1,3)],[(2,2,3,1)],[(2,2,2,3,1,2),(1,2,2,3,1,1)],[2,1,0,3]⟩,⟨[(2,4)],[(2,0,4,2)],[(3,3,0,4,2,2),(2,2,0,4,2,2)],[2,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(3,4,5,3)],[(4,4,4,0,5,4),(4,4,4,5,3,3),(3,4,4,0,5,3),(3,3,4,5,3,3)],[4,3,2,1,0,5]⟩,⟨[],[(5,2,6,1)],[(5,5,2,6,1,0),(5,3,2,6,1,5)],[4]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩
]

def certs10 : List OrbCert := [
  ⟨8,[365,950,731,877,438,731,877,438,731,877],[7,6,4,66,3,1,33,0,99,110,30,9,32,43,53,113,76,86,116,109,119,120],[[7,5,5,4,2,2,1,0,0,11,11],[5,5,5,2,2,2,0,0,0,11,11],[5,5,2,2,2,0,0,0,10,10,12],[6,2,2,2,0,0,0,10,10,10,13],[2,2,2,0,0,0,10,10,10,14,14],[2,2,0,0,0,10,10,10,14,14,14],[3,0,0,0,10,10,10,14,14,14,16],[0,0,0,10,10,10,14,14,14,17,17],[0,0,10,10,10,14,14,14,17,17,17],[8,10,10,10,14,14,14,17,17,17,19],[9,10,10,15,14,14,18,17,17,20,21]],[[0,0,1,0,0,1,0,0,1,0,1],[2,1,1,2,1,1,2,1,1,1,1],[2,2,3,2,2,3,2,2,0,1,0],[0,4,3,3,4,3,3,2,1,1,0],[5,4,4,5,4,4,3,2,2,0,1],[5,5,6,5,5,4,3,3,2,1,1],[0,7,6,6,5,4,4,3,2,2,0],[8,7,7,6,5,5,4,3,3,0,1],[8,8,7,6,6,5,4,4,2,1,1],[0,8,7,7,6,5,5,3,2,2,0],[0,8,8,0,6,6,0,3,3,0,0]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[],[(2,0,0,0)],[(2,0,0,0,0,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3)],[(2,2,3,2),(2,2,3,1),(2,3,3,3),(1,3,3,0)],[(2,2,2,3,2,2),(2,2,2,3,1,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,2,3,3,3,1),(2,3,3,3,3,3),(1,3,3,3,3,0)],[2,3]⟩,⟨[(1,2),(2,0)],[(1,2,0,0),(1,2,2,1)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,2,1)],[1,0,2]⟩,⟨[(1,3)],[(0,0,3,1)],[(2,0,0,3,1,1),(0,0,0,3,1,0)],[1,0,3]⟩,⟨[(2,3)],[(2,0,3,2)],[(2,2,0,3,2,2),(1,1,0,3,2,2)],[2,0,3]⟩,⟨[(2,3)],[(2,2,3,2),(2,0,3,3),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,0,3,3,2),(2,2,3,3,3,2),(2,1,0,3,3,2),(2,0,3,3,3,3),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1)],[(1,1,1,2,1,1)],[1,0,2]⟩,⟨[],[(2,1,3,0)],[(2,2,1,3,0,2)],[]⟩]⟩,
  ⟨4,[365,950,731,877,438,731,877,438,731,878],[30,9,43,32,7,53,112,99,113,6,4,66,3,1,33,0,76,86,116,109,119,120],[[15,13,13,12,10,10,9,4,4,1,1],[13,13,13,10,10,10,4,4,4,1,1],[13,13,10,10,10,4,4,4,0,0,3],[14,10,10,10,4,4,4,0,0,0,2],[10,10,10,4,4,4,0,0,0,5,5],[10,10,4,4,4,0,0,0,5,5,5],[11,4,4,4,0,0,0,5,5,5,16],[4,4,4,0,0,0,5,5,5,17,17],[4,4,0,0,0,5,5,5,17,17,17],[7,7,0,0,5,5,5,17,17,17,19],[7,7,6,8,5,5,18,17,17,20,21]],[[0,0,1,0,0,1,0,0,1,0,1],[2,1,1,2,1,1,2,1,1,1,1],[2,2,3,2,2,3,2,2,0,1,0],[0,4,3,3,4,3,3,2,1,1,0],[5,4,4,5,4,4,3,2,2,0,1],[5,5,6,5,5,4,3,3,2,1,1],[0,7,6,6,5,4,4,3,2,2,0],[8,7,7,6,5,5,4,3,3,0,1],[8,8,7,6,6,5,4,4,2,1,1],[0,1,7,7,6,5,5,3,2,2,0],[1,1,0,0,6,6,0,3,3,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(1,2)],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,3,0,2),(1,1,3,2)],[(2,2,3,0,2,2),(1,1,1,3,2,1),(1,1,3,0,2,2)],[2,1,0,3]⟩,⟨[(4,3),(4,2)],[(4,3,3,3),(4,2,3,3),(4,2,2,4),(4,4,3,4)],[(4,3,3,3,3,3),(4,2,3,3,3,3),(4,2,2,3,3,4),(4,2,2,2,2,4),(4,2,2,0,3,3),(4,4,3,3,3,4),(4,4,2,3,3,4),(4,4,2,2,4,4),(4,4,4,3,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,3),(3,2,4,4),(3,4,4,4)],[(3,3,3,4,3,3),(3,3,2,4,4,3),(3,3,4,4,4,3),(3,2,4,4,4,4),(3,1,2,4,4,3),(3,4,4,4,4,4)],[3,0,4]⟩,⟨[(2,3)],[],[],[2,1,0,3]⟩,⟨[(2,4),(4,3)],[(2,3,3,4),(2,2,4,4),(4,3,0,4)],[(2,3,3,3,3,4),(2,3,3,0,4,4),(2,2,3,3,4,2),(2,2,3,3,4,4),(2,2,2,4,4,2),(2,2,4,4,4,4),(4,4,3,0,4,4)],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,5,1),(4,2,2,5)],[(4,4,4,5,1,4),(4,4,2,2,5,4),(4,4,2,2,5,1),(4,2,2,2,2,5),(0,4,4,5,1,0)],[]⟩]⟩,
  ⟨8,[365,950,731,877,438,731,877,439,730,879],[7,6,4,66,77,88,30,9,32,43,53,113,112,111,110,3,1,33,0,76,86,116,109,119,120],[[18,16,16,15,2,2,1,0,0,7,7],[16,16,16,2,2,2,0,0,0,7,7],[16,16,2,2,2,0,0,0,6,6,8],[17,2,2,2,0,0,0,6,6,6,9],[2,2,2,0,0,0,6,6,6,10,10],[2,2,0,0,0,6,6,6,10,10,10],[3,0,0,0,6,6,6,10,10,10,19],[4,0,0,6,6,6,10,10,10,20,20],[5,5,6,6,6,10,10,10,20,20,20],[5,5,6,6,10,10,10,20,20,20,22],[14,13,12,11,10,10,21,20,20,23,24]],[[0,0,1,0,0,1,0,0,1,0,1],[2,1,1,2,1,1,2,1,1,1,1],[2,2,3,2,2,3,2,2,0,1,0],[0,4,3,3,4,3,3,2,1,1,0],[5,4,4,5,4,4,3,2,2,0,1],[5,5,6,5,5,4,3,3,2,1,1],[0,7,6,6,5,4,4,3,2,2,0],[0,7,7,6,5,5,4,3,3,0,1],[0,1,7,6,6,5,4,4,2,1,1],[1,1,7,7,6,5,5,3,2,2,0],[0,0,0,0,6,6,0,3,3,0,0]],.soundZero [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2)],[(0,0,1,1,1,2),(0,0,0,1,2,0)],[1,0,2]⟩,⟨[(3,2)],[(0,2,2,3)],[(1,1,2,2,3,0),(0,2,2,2,2,3)],[2,1,0,3]⟩,⟨[(3,4)],[(0,3,4,4)],[(1,3,3,4,4,0),(0,3,4,4,4,4)],[3,2,0,4]⟩,⟨[(3,4),(0,4)],[(3,3,4,3),(3,3,4,0),(3,4,4,4),(0,4,4,0)],[(3,3,3,4,3,3),(3,3,3,4,0,3),(3,3,4,4,0,0),(3,3,4,4,4,3),(3,3,4,4,4,0),(3,4,4,4,4,4),(1,3,3,4,0,0),(0,0,4,4,0,0),(0,4,4,4,4,0)],[3,2,0,4]⟩,⟨[(3,4),(4,0)],[(3,4,0,0),(3,4,4,3)],[(3,3,4,0,0,3),(3,3,4,4,3,3),(3,4,0,0,0,0),(3,4,4,0,0,3),(3,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(1,5)],[(0,0,5,1)],[(4,0,0,5,1,1),(0,0,0,5,1,0)],[3,2,1,0,5]⟩,⟨[(2,5)],[(2,0,5,2)],[(2,2,0,5,2,2),(1,1,0,5,2,2)],[4,3,2,0,5]⟩,⟨[(2,5)],[(2,2,5,2),(2,0,5,5),(2,5,5,5)],[(2,2,2,5,2,2),(2,2,0,5,5,2),(2,2,5,5,5,2),(2,1,0,5,5,2),(2,0,5,5,5,5),(2,5,5,5,5,5)],[4,3,2,5]⟩,⟨[(1,4)],[(1,0,0,4)],[(1,1,0,0,4,1),(1,0,0,0,0,4)],[3,2,1,0,4]⟩,⟨[(2,5)],[(2,2,0,5)],[(2,2,2,0,5,2),(2,2,1,1,0,5)],[4,3,2,1,0,5]⟩,⟨[(4,6)],[(4,3,0,6)],[(4,3,3,1,0,6),(4,3,3,0,6,4)],[]⟩]⟩,
  ⟨2,[437,878,731,438,877,731,438,877,475,694],[24,1,3,97,33,0,120,5,6,65,8,9,32,55,66,115,88,99,112],[[5,1,1,2,2,7,8,8,10,11,11],[1,1,1,2,2,2,8,8,8,11,11],[1,1,0,0,2,2,2,8,8,8,12],[4,4,0,0,0,2,2,2,8,8,8],[4,4,4,0,0,0,2,2,2,8,8],[13,4,4,4,0,0,0,2,2,2,9],[14,14,4,4,4,0,0,0,2,2,2],[14,14,14,4,4,4,0,0,0,2,2],[16,14,14,14,4,4,4,0,0,3,3],[17,17,14,14,14,4,4,4,3,3,3],[17,17,18,14,14,15,4,4,3,3,6]],[[0,0,1,0,1,0,0,1,0,0,1],[2,1,1,1,1,2,1,1,2,1,1],[2,2,0,1,2,2,3,2,2,3,0],[0,1,1,1,2,3,3,4,3,3,4],[1,1,2,2,2,3,4,4,5,4,4],[0,2,2,3,3,3,4,5,5,6,0],[0,1,3,3,4,4,4,5,6,6,7],[1,1,2,4,4,5,5,5,6,7,7],[0,2,2,3,5,5,6,6,6,0,1],[0,1,3,3,4,6,6,7,2,1,1],[1,1,0,4,4,0,7,7,2,2,0]],.soundZero [⟨[(1,0)],[(1,1,0,1)],[(1,1,1,0,1,1)],[0,1]⟩,⟨[(1,2),(0,2),(2,1)],[(1,2,1,1),(0,2,1,1),(0,2,2,0),(2,2,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,0,2,1,1,0),(0,0,2,2,0,0),(0,2,1,1,1,1),(0,2,2,1,1,0),(0,2,2,2,1,1),(0,2,2,2,2,0),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,0,2]⟩,⟨[(2,3),(0,3)],[(2,0,3,2),(2,3,3,3),(0,0,3,3)],[(2,2,0,3,2,2),(2,0,0,3,3,2),(2,0,3,3,3,2),(2,3,3,3,3,3),(0,0,0,3,2,2),(0,0,0,3,3,0),(0,0,3,3,3,3)],[2,1,0,3]⟩,⟨[(3,4),(2,4),(4,3),(4,0)],[(3,3,3,4),(3,3,0,4),(2,3,3,4),(2,2,4,4),(4,3,4,4),(4,0,0,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,0,4,3),(3,3,3,4,4,4),(3,3,0,0,0,4),(3,3,0,0,4,4),(2,3,3,3,3,4),(2,3,3,4,4,4),(2,2,3,3,4,2),(2,2,3,3,4,4),(2,2,2,4,4,2),(2,2,4,4,4,4),(4,3,3,3,4,4),(4,3,3,0,4,4),(4,3,4,4,4,4),(4,0,0,0,0,4),(4,4,3,4,4,4),(4,4,0,0,4,4)],[]⟩]⟩,
  ⟨4,[437,878,731,438,877,731,438,877,731,438],[1,0,24,3,98,33,118,5,6,65,8,9,32,55,66,115,88,99,112],[[1,0,0,3,3,7,8,8,10,11,11],[0,0,0,3,3,3,8,8,8,11,11],[0,0,2,2,3,3,3,8,8,8,12],[5,5,2,2,2,3,3,3,8,8,8],[5,5,5,2,2,2,3,3,3,8,8],[13,5,5,5,2,2,2,3,3,3,9],[14,14,5,5,5,2,2,2,3,3,3],[14,14,14,5,5,5,2,2,2,3,3],[16,14,14,14,5,5,5,2,2,2,4],[17,17,14,14,14,5,5,5,2,2,2],[17,17,18,14,14,15,5,5,6,2,2]],[[0,0,1,0,1,0,0,1,0,0,1],[2,1,1,1,1,2,1,1,2,1,1],[2,2,0,1,2,2,3,2,2,3,0],[0,1,1,1,2,3,3,4,3,3,4],[1,1,2,2,2,3,4,4,5,4,4],[0,2,2,3,3,3,4,5,5,6,0],[0,1,3,3,4,4,4,5,6,6,7],[1,1,2,4,4,5,5,5,6,7,7],[0,2,2,3,5,5,6,6,6,7,0],[0,1,3,3,4,6,6,7,7,7,8],[1,1,0,4,4,0,7,7,0,8,8]],.exact [⟨[],[(1,0,0,0)],[(1,0,0,0,0,0)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2),(0,2),(2,0)],[(1,2,0,0),(1,2,2,1),(0,2,0,0),(2,2,2,0)],[(1,1,2,0,0,1),(1,1,2,2,1,1),(1,2,0,0,0,0),(1,2,2,0,0,1),(1,2,2,2,0,0),(1,2,2,2,2,1),(0,0,2,0,0,0),(0,2,0,0,0,0),(0,2,2,2,0,0),(2,2,2,0,0,0),(2,2,2,2,0,2),(2,2,2,2,2,0)],[1,0,2]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2,1,0]⟩,⟨[(2,3),(1,3),(3,1)],[(2,2,3,3),(2,1,1,3),(1,1,1,3),(3,1,3,3)],[(2,2,2,3,3,2),(2,2,1,1,3,2),(2,2,1,1,3,3),(2,2,3,3,3,3),(2,1,1,1,1,3),(2,1,1,3,3,3),(1,1,1,1,1,3),(1,1,1,1,3,1),(1,1,1,3,3,3),(3,1,1,1,3,3),(3,1,3,3,3,3),(3,3,1,3,3,3)],[1,0,3]⟩,⟨[(2,3)],[(2,2,2,3),(0,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,0),(0,2,2,2,3,0),(0,0,2,3,0,0)],[1,0]⟩,⟨[(2,1)],[(1,2,1,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1)],[1,0,2]⟩,⟨[(2,3),(3,2)],[(2,3,2,2),(0,3,3,2),(3,3,3,2)],[(2,2,3,2,2,2),(2,0,3,3,2,2),(2,3,2,2,2,2),(2,3,3,3,2,2),(0,3,3,2,2,2),(0,3,3,3,3,2),(3,3,3,2,2,2),(3,3,3,3,2,3),(3,3,3,3,3,2)],[2,1,3]⟩,⟨[(2,3)],[(2,3,2,2),(0,0,3,2)],[(2,2,3,2,2,2),(2,0,0,3,2,2),(2,3,2,2,2,2),(0,0,0,3,2,0),(0,0,3,2,2,2)],[1,0]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(0,1,1,1,2,2),(0,1,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[]⟩]⟩,
  ⟨4,[437,878,731,438,877,731,438,877,731,950],[24,1,3,98,109,120,119,118,33,0,5,6,65,8,9,32,55,66,115,88,99,112],[[9,1,1,2,2,10,11,11,13,14,14],[1,1,1,2,2,2,11,11,11,14,14],[1,1,0,0,2,2,2,11,11,11,15],[8,8,0,0,0,2,2,2,11,11,11],[8,8,8,0,0,0,2,2,2,11,11],[16,8,8,8,0,0,0,2,2,2,12],[17,17,8,8,8,0,0,0,2,2,2],[17,17,17,8,8,8,0,0,0,2,2],[19,17,17,17,8,8,8,0,0,0,3],[20,20,17,17,17,8,8,8,0,0,4],[20,20,21,17,17,18,8,8,7,6,5]],[[0,0,1,0,1,0,0,1,0,0,1],[2,1,1,1,1,2,1,1,2,1,1],[2,2,0,1,2,2,3,2,2,3,0],[0,1,1,1,2,3,3,4,3,3,4],[1,1,2,2,2,3,4,4,5,4,4],[0,2,2,3,3,3,4,5,5,6,0],[0,1,3,3,4,4,4,5,6,6,7],[1,1,2,4,4,5,5,5,6,7,7],[0,2,2,3,5,5,6,6,6,7,0],[0,1,3,3,4,6,6,7,7,7,0],[1,1,0,4,4,0,7,7,0,0,0]],.soundZero [⟨[(1,0)],[(1,1,0,1)],[(1,1,1,0,1,1)],[0,1]⟩,⟨[(1,2),(0,2),(2,1)],[(1,2,1,1),(0,2,1,1),(0,2,2,0),(2,2,2,1)],[(1,1,2,1,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,0,2,1,1,0),(0,0,2,2,0,0),(0,2,1,1,1,1),(0,2,2,1,1,0),(0,2,2,2,1,1),(0,2,2,2,2,0),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,0,2]⟩,⟨[(2,3)],[(0,0,3,2)],[(2,0,0,3,2,2),(0,0,0,3,2,0)],[2,1,0,3]⟩,⟨[(3,4)],[(3,0,4,3)],[(3,3,0,4,3,3),(1,1,0,4,3,3)],[3,2,1,0,4]⟩,⟨[],[],[],[4,3,2,1,0,5]⟩,⟨[(5,6)],[(5,1,0,6)],[(5,2,1,0,6,5)],[5,4,3,1,0,6]⟩,⟨[(5,6)],[(5,5,0,6)],[(5,5,5,0,6,5),(5,5,2,1,0,6)],[5,4,3,0,6]⟩,⟨[(4,5),(3,5),(5,4)],[(4,4,4,5),(3,4,4,5),(3,3,5,5),(5,4,0,5),(5,4,5,5)],[(4,4,4,4,4,5),(4,4,4,4,5,4),(4,4,4,0,5,5),(4,4,4,5,5,5),(3,4,4,4,4,5),(3,4,4,5,5,5),(3,3,4,4,5,3),(3,3,4,4,5,5),(3,3,3,5,5,3),(3,3,5,5,5,5),(5,4,4,4,5,5),(5,4,4,1,0,5),(5,4,5,5,5,5),(5,5,4,0,5,5),(5,5,4,5,5,5)],[]⟩]⟩,
  ⟨2,[438,731,877,438,731,877,438,731,877,438],[9,8,6,88,5,3,55,2,0,22,32,42,112,65,75,115,98,108,118],[[8,8,7,5,5,4,2,2,1,0,0],[8,8,5,5,5,2,2,2,0,0,0],[9,5,5,5,2,2,2,0,0,0,10],[5,5,5,2,2,2,0,0,0,11,11],[5,5,2,2,2,0,0,0,11,11,11],[6,2,2,2,0,0,0,11,11,11,13],[2,2,2,0,0,0,11,11,11,14,14],[2,2,0,0,0,11,11,11,14,14,14],[3,0,0,0,11,11,11,14,14,14,16],[0,0,0,11,11,11,14,14,14,17,17],[0,0,12,11,11,15,14,14,18,17,17]],[[0,1,0,0,1,0,0,1,0,0,1],[1,1,2,1,1,2,1,1,2,1,1],[0,3,2,2,3,2,2,3,2,2,0],[4,3,3,4,3,3,4,3,3,0,1],[4,4,5,4,4,5,4,4,2,1,1],[0,6,5,5,6,5,5,3,2,2,0],[7,6,6,7,6,6,4,3,3,0,1],[7,7,8,7,7,5,4,4,2,1,1],[0,9,8,8,6,5,5,3,2,2,0],[10,9,9,7,6,6,4,3,3,0,1],[10,10,0,7,7,0,4,4,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3),(3,3,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,1,1,1,3),(3,3,0,1,3,3),(3,3,3,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,0,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,0,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨4,[438,731,877,438,731,877,438,731,877,439],[6,5,3,55,2,0,22,8,9,88,99,110,111,112,42,32,65,75,115,98,108,118],[[5,5,4,2,2,1,0,0,7,8,8],[5,5,2,2,2,0,0,0,8,8,8],[6,2,2,2,0,0,0,8,8,8,15],[2,2,2,0,0,0,8,8,8,14,14],[2,2,0,0,0,8,8,8,14,14,14],[3,0,0,0,8,8,8,14,14,14,16],[0,0,0,8,8,8,14,14,14,17,17],[0,0,8,8,8,14,14,14,17,17,17],[9,8,8,8,14,14,14,17,17,17,19],[10,8,8,14,14,14,17,17,17,20,20],[11,12,13,14,14,18,17,17,21,20,20]],[[0,1,0,0,1,0,0,1,0,0,1],[1,1,2,1,1,2,1,1,2,1,1],[0,3,2,2,3,2,2,3,2,2,0],[4,3,3,4,3,3,4,3,3,0,1],[4,4,5,4,4,5,4,4,2,1,1],[0,6,5,5,6,5,5,3,2,2,0],[7,6,6,7,6,6,4,3,3,0,1],[7,7,8,7,7,5,4,4,2,1,1],[0,9,8,8,6,5,5,3,2,2,0],[0,9,9,7,6,6,4,3,3,0,1],[0,0,0,7,7,0,4,4,0,1,1]],.exact [⟨[(1,0)],[(1,0,0,0)],[(1,0,0,0,0,0)],[0,1]⟩,⟨[(2,1)],[(2,1,1,1),(2,0,1,2),(2,2,1,2)],[(2,1,1,1,1,1),(2,0,1,1,1,2),(2,2,1,1,1,2),(2,2,0,1,2,2),(2,2,2,1,2,2)],[1,2]⟩,⟨[(2,1)],[(0,0,1,2),(2,1,1,1)],[(0,0,1,1,1,2),(0,0,0,1,2,0),(2,1,1,1,1,1)],[1,0]⟩,⟨[(2,0)],[(2,0,0,0)],[(2,0,0,0,0,0)],[1,0,2]⟩,⟨[(3,1)],[(3,1,1,1),(3,0,1,3)],[(3,1,1,1,1,1),(3,0,1,1,1,3),(3,3,0,1,3,3)],[2,1,3]⟩,⟨[(3,1)],[(0,0,1,3),(3,1,1,1)],[(0,0,1,1,1,3),(0,0,0,1,3,0),(3,1,1,1,1,1)],[2]⟩,⟨[],[],[],[0,1]⟩,⟨[(1,2),(0,2)],[(1,1,2,1),(1,0,2,1),(1,2,2,2),(0,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,1,1),(1,1,2,2,2,1),(1,0,2,2,2,1),(1,2,2,2,2,2),(0,2,2,2,2,2)],[1,2]⟩,⟨[(2,0)],[(1,1,0,2)],[(1,1,1,0,2,1),(1,1,0,0,0,2)],[1,0,2]⟩,⟨[(3,1)],[(0,1,1,3)],[(2,2,1,1,3,0),(0,1,1,1,1,3)],[1,0,3]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4)],[(1,3,4,0)],[(2,3,3,4,0,1)],[3,1,0,4]⟩,⟨[(3,4)],[(3,3,4,0)],[(3,3,3,4,0,3),(2,3,3,4,0,1)],[3,0,4]⟩,⟨[(2,3)],[(2,2,3,2),(2,3,3,0),(2,3,3,3)],[(2,2,2,3,2,2),(2,2,3,3,0,2),(2,2,3,3,0,1),(2,2,3,3,3,2),(2,3,3,3,3,0),(2,3,3,3,3,3)],[2,3]⟩,⟨[(1,2)],[(1,1,2,1),(1,2,0,0)],[(1,1,1,2,1,1),(1,1,2,0,0,1),(1,2,0,0,0,0)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2),(1,2,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,1,2,2,2,1),(1,0,2,2,2,2),(1,2,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[0]⟩,⟨[(0,1)],[(0,0,1,0)],[(0,0,0,1,0,0)],[0,1]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,2,2)],[(1,1,1,2,1,1),(1,1,0,2,2,1),(1,0,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,2,1),(1,0,0,2)],[(1,1,1,2,1,1),(1,1,0,0,2,1),(1,0,0,0,0,2)],[]⟩]⟩,
  ⟨2,[439,877,731,438,877,731,438,877,731,950],[3,5,6,65,8,9,32,2,1,12,0,11,22,33,98,109,119,118,120,55,66,115,88,99,112],[[10,8,7,0,0,1,2,2,4,5,5],[11,9,9,0,0,0,2,2,2,5,5],[12,9,9,9,0,0,0,2,2,2,6],[13,13,9,9,9,0,0,0,2,2,2],[13,13,13,9,9,9,0,0,0,2,2],[19,13,13,13,9,9,9,0,0,0,3],[20,20,13,13,13,9,9,9,0,0,0],[20,20,20,13,13,13,9,9,9,0,0],[22,20,20,20,13,13,13,9,9,9,14],[23,23,20,20,20,13,13,13,9,9,15],[23,23,24,20,20,21,13,13,17,16,18]],[[0,0,0,0,1,0,0,1,0,0,1],[0,0,1,1,1,2,1,1,2,1,1],[0,1,1,2,2,2,3,2,2,3,0],[0,1,2,2,3,3,3,4,3,3,4],[1,1,2,3,3,4,4,4,5,4,4],[0,2,2,3,4,4,5,5,5,6,0],[0,1,3,3,4,5,5,6,6,6,7],[1,1,2,4,4,5,6,6,7,7,7],[0,2,2,3,5,5,6,7,7,8,0],[0,1,3,3,4,6,6,7,8,8,0],[1,1,0,4,4,0,7,7,0,0,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(1,3),(0,3),(3,2)],[(2,2,2,3),(1,2,2,3),(0,1,3,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,2,2,2,2,3),(1,2,2,3,3,3),(0,1,2,2,3,3),(0,1,3,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,1)],[(0,2,1,5)],[(0,2,3,1,1,5)],[4,2,1,0,5]⟩,⟨[(5,2)],[(0,2,2,5)],[(1,3,2,2,5,0),(0,2,2,2,2,5)],[4,2,0,5]⟩,⟨[(2,4),(4,2)],[(2,2,2,4),(0,2,4,4),(4,2,4,4)],[(2,2,2,2,2,4),(2,2,2,2,4,2),(2,2,2,4,4,4),(1,2,2,4,4,0),(0,2,2,2,4,4),(0,2,4,4,4,4),(4,2,2,2,4,4),(4,2,4,4,4,4),(4,4,2,4,4,4)],[3,2,4]⟩,⟨[(1,3)],[(2,2,3,1)],[(2,2,2,3,1,2),(1,2,2,3,1,1)],[2,1,0,3]⟩,⟨[(2,4)],[(2,0,4,2)],[(3,3,0,4,2,2),(2,2,0,4,2,2)],[2,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,4,0,5),(3,4,5,3)],[(4,4,4,0,5,4),(4,4,4,5,3,3),(3,4,4,0,5,3),(3,3,4,5,3,3)],[4,3,2,1,0,5]⟩,⟨[],[(5,2,6,1)],[(5,5,2,6,1,0),(5,3,2,6,1,5)],[4]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(0,1,1,1,2,2),(0,1,2,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[]⟩]⟩,
  ⟨4,[731,438,877,731,438,877,731,438,877,731],[2,4,5,76,7,8,43,10,0,1,11,109,120,33,44,117,66,77,114,99,110,111],[[8,9,0,0,1,2,2,4,5,5,7],[10,10,0,0,0,2,2,2,5,5,5],[10,10,10,0,0,0,2,2,2,5,5],[13,10,10,10,0,0,0,2,2,2,6],[14,14,10,10,10,0,0,0,2,2,2],[14,14,14,10,10,10,0,0,0,2,2],[16,14,14,14,10,10,10,0,0,0,3],[17,17,14,14,14,10,10,10,0,0,0],[17,17,17,14,14,14,10,10,10,0,0],[19,17,17,17,14,14,14,10,10,10,11],[20,21,17,17,18,14,14,15,10,10,12]],[[0,0,0,1,0,0,1,0,0,1,0],[0,1,1,1,2,1,1,2,1,1,2],[1,1,2,2,2,3,2,2,3,2,2],[0,2,2,3,3,3,4,3,3,4,0],[0,1,3,3,4,4,4,5,4,4,5],[1,1,2,4,4,5,5,5,6,5,5],[0,2,2,3,5,5,6,6,6,7,0],[0,1,3,3,4,6,6,7,7,7,8],[1,1,2,4,4,5,7,7,8,8,8],[0,2,2,3,5,5,6,8,8,9,0],[0,0,3,3,0,6,6,0,9,9,0]],.exact [⟨[(1,0)],[(0,1,0,0)],[(0,0,1,0,0,0),(0,1,0,0,0,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,2,1,1),(0,2,2,1),(2,2,2,1)],[(1,1,2,1,1,1),(1,0,2,2,1,1),(1,2,1,1,1,1),(1,2,2,2,1,1),(0,2,2,1,1,1),(0,2,2,2,2,1),(2,2,2,1,1,1),(2,2,2,2,1,2),(2,2,2,2,2,1)],[1,2]⟩,⟨[(1,2)],[(1,2,1,1),(0,0,2,1)],[(1,1,2,1,1,1),(1,0,0,2,1,1),(1,2,1,1,1,1),(0,0,0,2,1,0),(0,0,2,1,1,1)],[1,0]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1),(3,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(1,3,3,3,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1),(3,3,3,1,1,1),(3,3,3,3,1,3),(3,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2,0]⟩,⟨[],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1]⟩,⟨[],[],[],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3),(0,3),(3,2)],[(2,2,2,3),(1,0,3,3),(0,2,2,3),(3,2,3,3)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,3,3),(1,0,2,2,3,3),(1,0,3,3,3,3),(0,2,2,2,2,3),(0,2,2,3,3,3),(3,2,2,2,3,3),(3,2,3,3,3,3),(3,3,2,3,3,3)],[2,3]⟩,⟨[(0,2)],[(1,1,2,0)],[(1,1,1,2,0,1),(0,1,1,2,0,0)],[1,0,2]⟩,⟨[],[(1,0,3,1)],[(2,2,0,3,1,1),(1,1,0,3,1,1)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨8,[731,438,877,731,438,877,731,950,365,987],[11,33,44,117,118,119,97,120,87,2,76,5,4,0,1,7,8,43,10,66,77,114,99,110,111],[[13,14,9,9,12,11,11,15,16,16,18],[0,0,9,9,9,11,11,11,16,16,16],[0,0,0,9,9,9,11,11,11,16,16],[1,0,0,0,9,9,9,11,11,11,17],[2,2,0,0,0,9,9,9,11,11,11],[2,2,2,0,0,0,9,9,9,11,11],[19,2,2,2,0,0,0,9,9,9,10],[20,20,2,2,2,0,0,0,9,9,8],[20,20,20,2,2,2,0,0,0,6,6],[22,20,20,20,2,2,2,0,0,6,6],[23,24,20,20,21,2,2,3,4,5,7]],[[0,0,0,1,0,0,1,0,0,1,0],[0,1,1,1,2,1,1,2,1,1,2],[1,1,2,2,2,3,2,2,3,2,2],[0,2,2,3,3,3,4,3,3,4,0],[0,1,3,3,4,4,4,5,4,4,5],[1,1,2,4,4,5,5,5,6,5,5],[0,2,2,3,5,5,6,6,6,7,0],[0,1,3,3,4,6,6,7,7,7,0],[1,1,2,4,4,5,7,7,8,0,1],[0,2,2,3,5,5,6,8,8,1,1],[0,0,3,3,0,6,6,0,0,0,0]],.exact [⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(0,1,2,0)],[(1,1,1,2,0,0),(0,0,1,2,0,0)],[1,0,2]⟩,⟨[(2,3)],[(2,2,3,0)],[(2,2,2,3,0,2),(1,2,2,3,0,1)],[2,1,0,3]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(4,5),(5,0)],[(4,5,0,1),(4,5,5,4)],[(4,4,5,0,1,2),(4,4,5,5,4,4),(4,5,5,0,1,4),(4,5,5,5,5,4)],[4,3,1,0,5]⟩,⟨[],[(0,0,5,1)],[(4,0,0,5,1,2),(0,0,0,5,1,0)],[4,3,0]⟩,⟨[],[],[],[2,1,0,3]⟩,⟨[(3,4),(4,3),(4,1),(4,0)],[(3,4,3,3),(4,0,1,1),(4,4,1,3),(4,4,4,3)],[(3,3,4,3,3,3),(3,4,3,3,3,3),(3,4,4,1,3,3),(3,4,4,4,3,3),(4,0,1,1,1,1),(4,4,1,1,3,3),(4,4,0,1,1,3),(4,4,4,3,3,3),(4,4,4,1,3,4),(4,4,4,4,3,4),(4,4,4,4,4,3)],[3,2,1,0,4]⟩,⟨[(0,5)],[(0,5,1,0)],[(0,0,5,1,0,0),(0,5,1,2,2,0)],[4,3,1,0,5]⟩,⟨[(1,5),(5,1)],[(1,5,1,1),(5,5,0,1),(5,5,5,1)],[(1,1,5,1,1,1),(1,5,1,1,1,1),(1,5,5,0,1,1),(1,5,5,5,1,1),(5,5,0,2,1,1),(5,5,5,1,1,1),(5,5,5,0,1,5),(5,5,5,5,1,5),(5,5,5,5,5,1)],[4,3,1,5]⟩,⟨[(4,1)],[(1,4,1,1),(4,0,0,1)],[(1,1,4,1,1,1),(1,4,1,1,1,1),(1,4,0,0,1,1),(4,0,0,1,1,1),(4,0,0,0,0,1)],[3,2,1,0]⟩,⟨[],[],[],[3,2,1,0,4]⟩,⟨[(5,4)],[(0,5,4,4),(5,2,2,4)],[(0,5,4,4,4,4),(0,5,2,2,4,4),(5,2,2,4,4,4),(5,2,2,2,2,4)],[3,1]⟩,⟨[(2,0)],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1,0,2]⟩,⟨[(1,3),(3,1)],[(1,3,1,1),(0,3,3,1),(3,3,3,1)],[(1,1,3,1,1,1),(1,0,3,3,1,1),(1,3,1,1,1,1),(1,3,3,3,1,1),(0,3,3,1,1,1),(0,3,3,3,3,1),(3,3,3,1,1,1),(3,3,3,3,1,3),(3,3,3,3,3,1)],[2,1,3]⟩,⟨[(1,3)],[(1,3,1,1),(0,0,3,1)],[(1,1,3,1,1,1),(1,0,0,3,1,1),(1,3,1,1,1,1),(0,0,0,3,1,0),(0,0,3,1,1,1)],[2,0]⟩,⟨[],[(0,2,0,0)],[(0,0,2,0,0,0),(0,2,0,0,0,0)],[1]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[(1,2),(2,1)],[(1,1,1,2),(0,1,2,2),(2,1,2,2)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,2,0),(1,1,1,2,2,2),(0,1,1,1,2,2),(0,1,2,2,2,2),(2,1,1,1,2,2),(2,1,2,2,2,2),(2,2,1,2,2,2)],[1,2]⟩,⟨[(1,2)],[(1,1,1,2),(0,1,2,0)],[(1,1,1,1,1,2),(1,1,1,1,2,1),(1,1,1,2,0,0),(0,1,1,1,2,0),(0,0,1,2,0,0)],[0]⟩,⟨[(1,0)],[(0,0,0,1)],[(0,0,0,0,0,1),(0,0,0,0,1,0)],[0,1]⟩,⟨[],[],[],[1,0,2]⟩,⟨[(2,3)],[(2,2,2,3),(1,2,3,0)],[(2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,3,0,1),(1,2,2,2,3,0)],[]⟩]⟩,
  ⟨4,[733,439,877,731,438,877,731,950,365,987],[14,4,3,1,5,23,87,76,97,0,11,22,33,44,117,118,119,120,7,8,43,10,66,77,114,99,110,111],[[9,3,3,2,1,4,4,18,19,19,21],[10,3,3,0,0,4,4,4,19,19,19],[11,5,5,0,0,0,4,4,4,19,19],[12,5,5,5,0,0,0,4,4,4,20],[13,13,5,5,5,0,0,0,4,4,4],[13,13,13,5,5,5,0,0,0,4,4],[22,13,13,13,5,5,5,0,0,0,7],[23,23,13,13,13,5,5,5,0,0,6],[23,23,23,13,13,13,5,5,5,8,8],[25,23,23,23,13,13,13,5,5,8,8],[26,27,23,23,24,13,13,14,15,16,17]],[[0,0,1,0,0,0,1,0,0,1,0],[0,1,1,0,1,1,1,2,1,1,2],[0,0,1,1,1,2,2,2,3,2,2],[0,1,1,2,2,2,3,3,3,4,0],[0,1,2,2,3,3,3,4,4,4,5],[1,1,2,3,3,4,4,4,5,5,5],[0,2,2,3,4,4,5,5,5,6,0],[0,1,3,3,4,5,5,6,6,6,0],[1,1,2,4,4,5,6,6,7,0,1],[0,2,2,3,5,5,6,7,7,1,1],[0,0,3,3,0,6,6,0,0,0,0]],.soundZero [⟨[(1,0)],[],[],[0,1]⟩,⟨[(2,1)],[(2,0,1,1)],[(2,0,1,1,1,1)],[1,0,2]⟩,⟨[(3,2)],[(3,0,2,3)],[(3,0,1,2,2,3),(3,3,0,2,3,3)],[2,1,0,3]⟩,⟨[(3,4),(4,3)],[(3,4,3,3),(2,4,4,3),(4,4,4,3)],[(3,3,4,3,3,3),(3,4,3,3,3,3),(3,4,4,4,3,3),(2,4,4,3,3,3),(2,4,4,4,4,3),(1,2,4,4,3,3),(4,4,4,3,3,3),(4,4,4,4,3,4),(4,4,4,4,4,3)],[3,1,0,4]⟩,⟨[(3,4),(1,4),(4,3)],[(3,3,3,4),(1,3,3,4),(1,1,4,4),(4,3,4,4)],[(3,3,3,3,3,4),(3,3,3,3,4,3),(3,3,3,4,4,4),(1,3,3,3,3,4),(1,3,3,4,4,4),(1,2,3,3,4,1),(1,1,3,3,4,4),(1,1,1,4,4,1),(1,1,4,4,4,4),(4,3,3,3,4,4),(4,3,4,4,4,4),(4,4,3,4,4,4)],[3,1,0,4]⟩,⟨[(3,4)],[],[],[3,2,1,0,4]⟩,⟨[(4,5)],[(4,5,0,4),(2,2,5,4)],[(4,4,5,0,4,4),(4,2,2,5,4,4),(2,2,2,5,4,2),(2,2,5,0,4,4)],[4,3,2,1,0,5]⟩,⟨[(5,6),(2,6)],[(5,5,6,2),(5,1,6,6),(2,6,6,2)],[(5,5,5,6,2,5),(5,5,1,6,6,2),(5,5,6,6,2,2),(5,1,6,6,6,6),(5,0,1,6,6,5),(2,5,5,6,2,2),(2,2,6,6,2,2),(2,6,6,6,6,2)],[]⟩]⟩
]

def okNoAdj2 (r0 r1 : ℕ) : Bool :=
  ((r0 ||| r1) == 3) && (r0 != 0) && (r1 != 0)

def okNoAdj3 (r0 r1 r2 : ℕ) : Bool :=
  ([r0, r1, r2].all fun x => x == 2 || x == 3 || x == 5 || x == 6 || x == 7) &&
  ((r0 ||| r1) == 7) && ((r1 ||| r2) == 7)

lemma checkF22Complete :
    (List.range 4).all (fun r0 => (List.range 4).all fun r1 =>
      !(okNoAdj2 r0 r1) || F22.contains [r0, r1]) = true := by decide

lemma checkF33Complete :
    (List.range 8).all (fun r0 => (List.range 8).all fun r1 => (List.range 8).all fun r2 =>
      !(okNoAdj3 r0 r1 r2) || F33.contains [r0, r1, r2]) = true := by decide

lemma subgrid_2x2_mem_F22 (u : Grid 2) (hg : Good u) : subgrid u 0 0 2 2 ∈ F22 := by
  set r0 := rowMask u 0 0 2
  set r1 := rowMask u 1 0 2
  have hsg : subgrid u 0 0 2 2 = [r0, r1] := rfl
  have hr0 : r0 < 4 := rowMask_lt u 0 0 2
  have hr1 : r1 < 4 := rowMask_lt u 1 0 2
  have hnz : ∀ r < 2, rowMask u r 0 2 ≠ 0 := by
    intro r hr h0
    have b0 := bitAt_rowMask u r 0 2 0 (by omega)
    have b1 := bitAt_rowMask u r 0 2 1 (by omega)
    rw [h0] at b0 b1
    exact no_adj_zero_h hg r 0 hr (by omega) ⟨b0.symm, b1.symm⟩
  have hor : ∀ x y : ℕ, x < 4 → y < 4 →
      (∀ k < 2, ¬ (bitAt x k = false ∧ bitAt y k = false)) → (x ||| y) = 3 := by
    intro x y hx hy; interval_cases x <;> interval_cases y <;> decide
  have h01 : (r0 ||| r1) = 3 := by
    apply hor r0 r1 hr0 hr1
    intro k hk
    rw [bitAt_rowMask u 0 0 2 k hk, bitAt_rowMask u 1 0 2 k hk, zero_add]
    exact no_adj_zero_v hg 0 k (by omega) hk
  have hok : okNoAdj2 r0 r1 = true := by
    simp only [okNoAdj2, h01, beq_self_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, true_and]
    exact ⟨hnz 0 (by omega), hnz 1 (by omega)⟩
  have hc := checkF22Complete
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_true_eq] at hc
  have hmem := hc r0 hr0 r1 hr1
  rw [hok] at hmem
  simp only [Bool.true_eq_false, false_or] at hmem
  rwa [hsg]

lemma subgrid_3x3_mem_F33 (u : Grid 3) (hg : Good u) : subgrid u 0 0 3 3 ∈ F33 := by
  set r0 := rowMask u 0 0 3
  set r1 := rowMask u 1 0 3
  set r2 := rowMask u 2 0 3
  have hsg : subgrid u 0 0 3 3 = [r0, r1, r2] := rfl
  have hr0 : r0 < 8 := rowMask_lt u 0 0 3
  have hr1 : r1 < 8 := rowMask_lt u 1 0 3
  have hr2 : r2 < 8 := rowMask_lt u 2 0 3
  have hrow_ok : ∀ r < 3,
      (rowMask u r 0 3 == 2 || rowMask u r 0 3 == 3 || rowMask u r 0 3 == 5 ||
       rowMask u r 0 3 == 6 || rowMask u r 0 3 == 7) = true := by
    intro r hr
    have hlt := rowMask_lt u r 0 3
    have h0 := no_adj_zero_h hg r 0 hr (by omega)
    have h1 := no_adj_zero_h hg r 1 hr (by omega)
    have b0 := bitAt_rowMask u r 0 3 0 (by omega)
    have b1 := bitAt_rowMask u r 0 3 1 (by omega)
    have b2 := bitAt_rowMask u r 0 3 2 (by omega)
    simp only [zero_add] at b0 b1 b2
    have haux : ∀ x : ℕ, x < 8 →
        ¬ (bitAt x 0 = false ∧ bitAt x 1 = false) →
        ¬ (bitAt x 1 = false ∧ bitAt x 2 = false) →
        (x == 2 || x == 3 || x == 5 || x == 6 || x == 7) = true := by
      intro x hx; interval_cases x <;> decide
    exact haux (rowMask u r 0 3) hlt (by rw [b0, b1]; exact h0) (by rw [b1, b2]; exact h1)
  have hor : ∀ x y : ℕ, x < 8 → y < 8 →
      (∀ k < 3, ¬ (bitAt x k = false ∧ bitAt y k = false)) → (x ||| y) = 7 := by
    intro x y hx hy; interval_cases x <;> interval_cases y <;> decide
  have h01 : (r0 ||| r1) = 7 := by
    apply hor r0 r1 hr0 hr1
    intro k hk
    rw [bitAt_rowMask u 0 0 3 k hk, bitAt_rowMask u 1 0 3 k hk, zero_add]
    exact no_adj_zero_v hg 0 k (by omega) hk
  have h12 : (r1 ||| r2) = 7 := by
    apply hor r1 r2 hr1 hr2
    intro k hk
    rw [bitAt_rowMask u 1 0 3 k hk, bitAt_rowMask u 2 0 3 k hk, zero_add]
    exact no_adj_zero_v hg 1 k (by omega) hk
  have hok : okNoAdj3 r0 r1 r2 = true := by
    simp only [okNoAdj3, List.all_cons, List.all_nil, Bool.and_true, h01, h12,
      beq_self_eq_true, Bool.and_eq_true]
    exact ⟨hrow_ok 0 (by omega), hrow_ok 1 (by omega), hrow_ok 2 (by omega)⟩
  have hc := checkF33Complete
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_true_eq] at hc
  have hmem := hc r0 hr0 r1 hr1 r2 hr2
  rw [hok] at hmem
  simp only [Bool.true_eq_false, false_or] at hmem
  rwa [hsg]

theorem chk2 : checkCerts 2 F22 certs2 = true := by decide +kernel
theorem chk3 : checkCerts 3 F33 certs3 = true := by decide +kernel
theorem chk4 : checkCerts 4 F4 certs4 = true := by decide +kernel
theorem chk5 : checkCerts 5 F55 certs5 = true := by decide +kernel
theorem chk6 : checkCerts 6 F66 certs6 = true := by decide +kernel
theorem chk7 : checkCerts 7 F77 certs7 = true := by decide +kernel
theorem chk8 : checkCerts 8 F88 certs8 = true := by decide +kernel
theorem chk9 : checkCerts 9 F99_real certs9 = true := by decide +kernel
theorem chk10 : checkCerts 10 F1010_real certs10 = true := by decide +kernel

theorem ev2 : checkZeroRuns certs2 = true ∧ evalExactCerts certs2 = 265 := by decide +kernel
theorem ev3 : checkZeroRuns certs3 = true ∧ evalExactCerts certs3 = 1284 := by decide +kernel
theorem ev4 : checkZeroRuns certs4 = true ∧ evalExactCerts certs4 = 8230 := by decide +kernel
theorem ev5 : checkZeroRuns certs5 = true ∧ evalExactCerts certs5 = 29734 := by decide +kernel
theorem ev6 : checkZeroRuns certs6 = true ∧ evalExactCerts certs6 = 121176 := by decide +kernel
theorem ev7 : checkZeroRuns certs7 = true ∧ evalExactCerts certs7 = 817560 := by decide +kernel
theorem ev8 : checkZeroRuns certs8 = true ∧ evalExactCerts certs8 = 2973400 := by decide +kernel
theorem ev9 : checkZeroRuns certs9 = true ∧ evalExactCerts certs9 = 12117600 := by decide +kernel
theorem ev10 : checkZeroRuns certs10 = true ∧ evalExactCerts certs10 = 81756000 := by decide +kernel

lemma h_real8_filt : checkRealFilter 8 F88 F88_real certs8 = true := by decide
lemma j89_real : checkJoinH 8 F88_real F89_real = true := by decide
lemma j99_real : checkJoinV F89_real F99_real = true := by decide
lemma j910_real : checkJoinH 9 F99_real F910_real = true := by decide
lemma j1010_real : checkJoinV F910_real F1010_real = true := by decide

lemma subgrid_8x8_mem_F88_real {m : ℕ} {u : Grid m} (hg : Good u) :
    ∀ r c, r + 8 ≤ m → c + 8 ≤ m → subgrid u r c 8 8 ∈ F88_real := by
  intro r c hr hc
  exact subgrid_mem_real_of_certs (n := 8) (by omega) F88 F88_real certs8
    (fun {m'} {v} hgv r' c' hr' hc' => subgrid_8x8_mem_F88 (by omega) hgv r' c' hr' hc')
    chk8 ev8.1 h_real8_filt hg r c hr hc

lemma subgrid_9x9_mem_F99_real {m : ℕ} {u : Grid m} (hg : Good u) :
    ∀ r c, r + 9 ≤ m → c + 9 ≤ m → subgrid u r c 9 9 ∈ F99_real :=
  subgrid_joinV (by omega) j99_real (subgrid_joinH (by omega) j89_real (subgrid_8x8_mem_F88_real hg))

lemma subgrid_10x10_mem_F1010_real {m : ℕ} {u : Grid m} (hg : Good u) :
    ∀ r c, r + 10 ≤ m → c + 10 ≤ m → subgrid u r c 10 10 ∈ F1010_real :=
  subgrid_joinV (by omega) j1010_real (subgrid_joinH (by omega) j910_real (subgrid_9x9_mem_F99_real hg))

lemma countFlows_2 : countFlows 2 = 265 :=
  (countFlows_eq_of_certs (by omega) F22 certs2 subgrid_2x2_mem_F22 chk2 ev2.1).trans ev2.2

lemma countFlows_3 : countFlows 3 = 1284 :=
  (countFlows_eq_of_certs (by omega) F33 certs3 subgrid_3x3_mem_F33 chk3 ev3.1).trans ev3.2

lemma countFlows_4 : countFlows 4 = 8230 :=
  (countFlows_eq_of_certs (by omega) F4 certs4
    (fun u hg => subgrid_4x4_mem_F4 (by omega) hg 0 0 (by omega) (by omega)) chk4 ev4.1).trans ev4.2

lemma countFlows_5 : countFlows 5 = 29734 :=
  (countFlows_eq_of_certs (by omega) F55 certs5
    (fun u hg => subgrid_5x5_mem_F55 (by omega) hg 0 0 (by omega) (by omega)) chk5 ev5.1).trans ev5.2

lemma countFlows_6 : countFlows 6 = 121176 :=
  (countFlows_eq_of_certs (by omega) F66 certs6
    (fun u hg => subgrid_6x6_mem_F66 (by omega) hg 0 0 (by omega) (by omega)) chk6 ev6.1).trans ev6.2

lemma countFlows_7 : countFlows 7 = 817560 :=
  (countFlows_eq_of_certs (by omega) F77 certs7
    (fun u hg => subgrid_7x7_mem_F77 (by omega) hg 0 0 (by omega) (by omega)) chk7 ev7.1).trans ev7.2

lemma countFlows_8 : countFlows 8 = 2973400 :=
  (countFlows_eq_of_certs (by omega) F88 certs8
    (fun u hg => subgrid_8x8_mem_F88 (by omega) hg 0 0 (by omega) (by omega)) chk8 ev8.1).trans ev8.2

lemma countFlows_9 : countFlows 9 = 12117600 :=
  (countFlows_eq_of_certs (by omega) F99_real certs9
    (fun u hg => subgrid_9x9_mem_F99_real hg 0 0 (by omega) (by omega)) chk9 ev9.1).trans ev9.2

lemma countFlows_10 : countFlows 10 = 81756000 :=
  (countFlows_eq_of_certs (by omega) F1010_real certs10
    (fun u hg => subgrid_10x10_mem_F1010_real hg 0 0 (by omega) (by omega)) chk10 ev10.1).trans ev10.2

/-!
## Part 7: Uniform mod-3 rigidity and 100-to-1 scaling for n >= 8
-/

def allPhases : List (Bool × ℕ) :=
  [(true, 0), (true, 1), (true, 2), (false, 0), (false, 1), (false, 2)]

def shiftPhase (sgn : Bool) (ph r c : ℕ) : ℕ :=
  (ph + if sgn then r + c else r + 2 * c) % 3

lemma diagBit_shift (sgn : Bool) (ph r c dr dc : ℕ) :
    diagBit sgn ph dr dc = diagBit sgn (shiftPhase sgn ph r c) (r + dr) (c + dc) := by
  unfold diagBit shiftPhase
  cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [bne_eq_bne_iff] <;> omega

lemma diagBit_unique_2x2 :
    ∀ p1 ∈ allPhases, ∀ p2 ∈ allPhases,
      (∀ r0 c0 : ℕ,
        (∀ dr < 2, ∀ dc < 2, diagBit p1.1 p1.2 (r0 + dr) (c0 + dc) = diagBit p2.1 p2.2 (r0 + dr) (c0 + dc)) →
        p1 = p2) := by
  have h0 : ∀ p1 ∈ allPhases, ∀ p2 ∈ allPhases,
      ∀ r0 < 3, ∀ c0 < 3,
        (∀ dr < 2, ∀ dc < 2, diagBit p1.1 p1.2 (r0 + dr) (c0 + dc) = diagBit p2.1 p2.2 (r0 + dr) (c0 + dc)) →
        p1 = p2 := by decide
  intro p1 hp1 p2 hp2 r0 c0 heq
  apply h0 p1 hp1 p2 hp2 (r0 % 3) (Nat.mod_lt _ (by omega)) (c0 % 3) (Nat.mod_lt _ (by omega))
  intro dr hdr dc hdc
  have h1 := heq dr hdr dc hdc
  have hmod : ∀ s k a b, diagBit s k (a % 3 + dr) (b % 3 + dc) = diagBit s k (a + dr) (b + dc) := by
    intro s k a b; unfold diagBit
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [bne_eq_bne_iff] <;> omega
  rw [hmod, hmod]; exact h1

def inZone8 (n : ℕ) (sgn : Bool) (r c : ℕ) : Prop :=
  if sgn then c + 3 < r + n ∧ r + 3 < c + n
  else 3 ≤ r + c ∧ r + c + 4 < 2 * n

def inZone8B (n : ℕ) (sgn : Bool) (r c : ℕ) : Bool :=
  if sgn then decide (c + 3 < r + n ∧ r + 3 < c + n)
  else decide (3 ≤ r + c ∧ r + c + 4 < 2 * n)

def matchesZone8 (g : List ℕ) (sgn : Bool) (ph : ℕ) : Bool :=
  (List.range 8).all fun r => (List.range 8).all fun c =>
    !(inZone8B 8 sgn r c) || (cellAt g r c == diagBit sgn ph r c)

def checkF88RealZone : Bool :=
  F88_real.all fun g => allPhases.any fun p => matchesZone8 g p.1 p.2

lemma h_f88_real_zone : checkF88RealZone = true := by decide

def globalDiag8 {n : ℕ} (u : Grid n) (sgn : Bool) (ph : ℕ) : Prop :=
  ph < 3 ∧ ∀ r c : ℕ, r < n → c < n → inZone8 n sgn r c → isOne u r c = diagBit sgn ph r c

lemma pick_window8_true {n r c : ℕ} (hn : 8 ≤ n) (hr : r < n) (hc : c < n)
    (hz : c + 3 < r + n ∧ r + 3 < c + n) :
    ∃ r0 c0 : ℕ, r0 + 8 ≤ n ∧ c0 + 8 ≤ n ∧ r0 ≤ r ∧ r < r0 + 8 ∧ c0 ≤ c ∧ c < c0 + 8 ∧
      (c - c0) + 3 < (r - r0) + 8 ∧ (r - r0) + 3 < (c - c0) + 8 := by
  by_cases hrc : c ≤ r
  · by_cases hrn : r + 8 ≤ n
    · exact ⟨r, c, hrn, by omega, le_rfl, by omega, le_rfl, by omega, by omega, by omega⟩
    · by_cases hr4 : r + 4 ≤ n
      · exact ⟨n - 8, min c (n - 8), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases hc1 : c + n - r - 4 ≤ min c (n - 8)
        · exact ⟨n - 8, c + n - r - 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨n - 8, min c (n - 8), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hcn : c + 8 ≤ n
    · exact ⟨r, c, by omega, hcn, le_rfl, by omega, le_rfl, by omega, by omega, by omega⟩
    · by_cases hc4 : c + 4 ≤ n
      · exact ⟨min r (n - 8), n - 8, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases hr1 : r + n - c - 4 ≤ min r (n - 8)
        · exact ⟨r + n - c - 4, n - 8, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨min r (n - 8), n - 8, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma exists_unique_globalDiag8 {n : ℕ} (hn : 8 ≤ n) {u : Grid n}
    (h88 : ∀ r c, r + 8 ≤ n → c + 8 ≤ n → subgrid u r c 8 8 ∈ F88_real) :
    ∃ sgn : Bool, ∃ ph : ℕ, globalDiag8 u sgn ph ∧
      ∀ sgn' ph', globalDiag8 u sgn' ph' → sgn' = sgn ∧ ph' = ph := by
  have hwin : ∀ r c, r + 8 ≤ n → c + 8 ≤ n →
      ∃ p ∈ allPhases, ∀ dr < 8, ∀ dc < 8, inZone8 8 p.1 dr dc →
        isOne u (r + dr) (c + dc) = diagBit p.1 p.2 (r + dr) (c + dc) := by
    intro r c hr hc
    have hm := h88 r c hr hc
    have hz := h_f88_real_zone
    simp only [checkF88RealZone, List.all_eq_true, List.any_eq_true] at hz
    obtain ⟨⟨sgn, ph0⟩, hp0, hmatch⟩ := hz _ hm
    have hph0 : ph0 < 3 := by
      simp only [allPhases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp0
      rcases hp0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    refine ⟨(sgn, shiftPhase sgn ph0 r c), ?_, fun dr hdr dc hdc hzn => ?_⟩
    · have hlt3 : shiftPhase sgn ph0 r c < 3 := Nat.mod_lt _ (by omega)
      cases sgn
      · have : shiftPhase false ph0 r c = 0 ∨ shiftPhase false ph0 r c = 1 ∨ shiftPhase false ph0 r c = 2 := by omega
        rcases this with h | h | h <;> simp [allPhases, h]
      · have : shiftPhase true ph0 r c = 0 ∨ shiftPhase true ph0 r c = 1 ∨ shiftPhase true ph0 r c = 2 := by omega
        rcases this with h | h | h <;> simp [allPhases, h]
    · simp only [matchesZone8, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hmatch
      have h1 := hmatch dr hdr dc hdc
      have hzb : inZone8B 8 sgn dr dc = true := by
        unfold inZone8B; unfold inZone8 at hzn
        cases sgn <;> simpa using hzn
      rw [hzb] at h1
      simp only [Bool.true_eq_false, false_or] at h1
      rw [← cellAt_subgrid u r c 8 8 dr dc hdr hdc, h1]
      exact diagBit_shift sgn ph0 r c dr dc
  obtain ⟨⟨sgn, ph⟩, hp0, h00⟩ := hwin 0 0 (by omega) (by omega)
  have hph : ph < 3 := by
    simp only [allPhases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp0
    rcases hp0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hcore : ∀ s dr dc, 2 ≤ dr → dr ≤ 5 → 2 ≤ dc → dc ≤ 5 → inZone8 8 s dr dc := by
    intro s dr dc ha hb hc hd; unfold inZone8; cases s <;> simp <;> omega
  have hag_c : ∀ r c, r + 8 ≤ n → c + 9 ≤ n →
      ∀ p1 ∈ allPhases, ∀ p2 ∈ allPhases,
        (∀ dr < 8, ∀ dc < 8, inZone8 8 p1.1 dr dc → isOne u (r + dr) (c + dc) = diagBit p1.1 p1.2 (r + dr) (c + dc)) →
        (∀ dr < 8, ∀ dc < 8, inZone8 8 p2.1 dr dc → isOne u (r + dr) (c + 1 + dc) = diagBit p2.1 p2.2 (r + dr) (c + 1 + dc)) →
        p1 = p2 := by
    intro r c hr hc p1 hp1 p2 hp2 hm1 hm2
    apply diagBit_unique_2x2 p1 hp1 p2 hp2 (r + 3) (c + 3)
    intro dr hdr dc hdc
    have e1 := hm1 (3 + dr) (by omega) (3 + dc) (by omega) (hcore p1.1 (3 + dr) (3 + dc) (by omega) (by omega) (by omega) (by omega))
    have e2 := hm2 (3 + dr) (by omega) (2 + dc) (by omega) (hcore p2.1 (3 + dr) (2 + dc) (by omega) (by omega) (by omega) (by omega))
    have e3 : c + 1 + (2 + dc) = c + (3 + dc) := by omega
    rw [e3] at e2
    simpa only [Nat.add_assoc] using e1.symm.trans e2
  have hag_r : ∀ r c, r + 9 ≤ n → c + 8 ≤ n →
      ∀ p1 ∈ allPhases, ∀ p2 ∈ allPhases,
        (∀ dr < 8, ∀ dc < 8, inZone8 8 p1.1 dr dc → isOne u (r + dr) (c + dc) = diagBit p1.1 p1.2 (r + dr) (c + dc)) →
        (∀ dr < 8, ∀ dc < 8, inZone8 8 p2.1 dr dc → isOne u (r + 1 + dr) (c + dc) = diagBit p2.1 p2.2 (r + 1 + dr) (c + dc)) →
        p1 = p2 := by
    intro r c hr hc p1 hp1 p2 hp2 hm1 hm2
    apply diagBit_unique_2x2 p1 hp1 p2 hp2 (r + 3) (c + 3)
    intro dr hdr dc hdc
    have e1 := hm1 (3 + dr) (by omega) (3 + dc) (by omega) (hcore p1.1 (3 + dr) (3 + dc) (by omega) (by omega) (by omega) (by omega))
    have e2 := hm2 (2 + dr) (by omega) (3 + dc) (by omega) (hcore p2.1 (2 + dr) (3 + dc) (by omega) (by omega) (by omega) (by omega))
    have e3 : r + 1 + (2 + dr) = r + (3 + dr) := by omega
    rw [e3] at e2
    simpa only [Nat.add_assoc] using e1.symm.trans e2
  have hall_row0 : ∀ r, r + 8 ≤ n →
      ∀ dr < 8, ∀ dc < 8, inZone8 8 sgn dr dc →
        isOne u (r + dr) dc = diagBit sgn ph (r + dr) dc := by
    intro r
    induction r with
    | zero => intro _ dr hdr dc hdc hz; simpa using h00 dr hdr dc hdc hz
    | succ r ih =>
      intro hr
      obtain ⟨p2, hp2, hm2⟩ := hwin (r + 1) 0 hr (by omega)
      have heq := hag_r r 0 (by omega) (by omega) (sgn, ph) hp0 p2 hp2
        (fun dr hdr dc hdc hz => by simpa using ih (by omega) dr hdr dc hdc hz)
        (fun dr hdr dc hdc hz => by simpa using hm2 dr hdr dc hdc hz)
      subst heq
      intro dr hdr dc hdc hz; simpa using hm2 dr hdr dc hdc hz
  have hall_win : ∀ r c, r + 8 ≤ n → c + 8 ≤ n →
      ∀ dr < 8, ∀ dc < 8, inZone8 8 sgn dr dc →
        isOne u (r + dr) (c + dc) = diagBit sgn ph (r + dr) (c + dc) := by
    intro r c
    induction c with
    | zero => intro hr _ dr hdr dc hdc hz; simpa using hall_row0 r hr dr hdr dc hdc hz
    | succ c ih =>
      intro hr hc
      obtain ⟨p2, hp2, hm2⟩ := hwin r (c + 1) hr hc
      have heq := hag_c r c hr (by omega) (sgn, ph) hp0 p2 hp2 (ih hr (by omega)) hm2
      subst heq
      exact hm2
  have hglobal : globalDiag8 u sgn ph := by
    refine ⟨hph, fun r c hr hc hz => ?_⟩
    cases sgn with
    | true =>
      simp only [inZone8, ↓reduceIte] at hz
      obtain ⟨r0, c0, hr0, hc0, hr1, hr2, hc1, hc2, hz1, hz2⟩ := pick_window8_true hn hr hc hz
      have h1 := hall_win r0 c0 hr0 hc0 (r - r0) (by omega) (c - c0) (by omega)
        (by simp [inZone8, hz1, hz2])
      rwa [show r0 + (r - r0) = r by omega, show c0 + (c - c0) = c by omega] at h1
    | false =>
      simp only [inZone8, Bool.false_eq_true, ↓reduceIte] at hz
      obtain ⟨r0, c0p, hr0, hc0p, hr1, hr2, hcp1, hcp2, hz1, hz2⟩ :=
        pick_window8_true hn hr (c := n - 1 - c) (by omega) ⟨by omega, by omega⟩
      let c0 := (n - 8) - c0p
      have h1 := hall_win r0 c0 hr0 (by omega) (r - r0) (by omega) (c - c0) (by omega)
        (by simp [inZone8]; omega)
      rwa [show r0 + (r - r0) = r by omega, show c0 + (c - c0) = c by omega] at h1
  refine ⟨sgn, ph, hglobal, fun s' ph' hg' => ?_⟩
  have hp' : (s', ph') ∈ allPhases := by
    have : ph' < 3 := hg'.1
    cases s' <;> (have : ph' = 0 ∨ ph' = 1 ∨ ph' = 2 := by omega) <;> rcases this with h | h | h <;> simp [allPhases, h]
  have heq := diagBit_unique_2x2 (s', ph') hp' (sgn, ph) hp0 3 3 (fun dr hdr dc hdc => by
    have h1 := hg'.2 (3 + dr) (3 + dc) (by omega) (by omega) (by unfold inZone8; cases s' <;> simp <;> omega)
    have h2 := hglobal.2 (3 + dr) (3 + dc) (by omega) (by omega) (by unfold inZone8; cases sgn <;> simp <;> omega)
    exact h1.symm.trans h2)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

lemma diag_const_range {n : ℕ} {u : Grid n} {d a b : ℕ}
    (h0 : ∀ r, a ≤ r → r ≤ b → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false) :
    ∀ r, a ≤ r → r ≤ b →
      uAt u r (d - r) = uAt u a (d - a) ∧
      uAt u r (d - r + 1) = uAt u a (d - a) ∧
      uAt u (r + 1) (d - r) = uAt u a (d - a) ∧
      uAt u (r + 1) (d - r + 1) = uAt u a (d - a) := by
  have hbase : ∀ k, a + k ≤ b → uAt u (a + k) (d - (a + k)) = uAt u a (d - a) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hz1 := (isOne_false_iff u (a + k) (d - (a + k))).mp (h0 (a + k) (by omega) (by omega)).2.2.2
      have hz2 := (isOne_false_iff u (a + k + 1) (d - (a + k + 1))).mp (h0 (a + k + 1) (by omega) hk).2.2.2
      have hd : d - (a + k + 1) + 1 = d - (a + k) := by
        have := (h0 (a + k + 1) (by omega) hk).2.1; omega
      have h1 : uAt u (a + k + 1) (d - (a + k)) = uAt u (a + k) (d - (a + k)) := hz1.2.1.symm
      have h2 : uAt u (a + k + 1) (d - (a + k + 1)) = uAt u (a + k + 1) (d - (a + k)) := by
        rw [← hd]; exact hz2.1
      exact h2.trans (h1.trans hprev)
  intro r hra hrb
  have heq : uAt u r (d - r) = uAt u a (d - a) := by
    have := hbase (r - a) (by omega)
    rwa [show a + (r - a) = r by omega] at this
  have hz := (isOne_false_iff u r (d - r)).mp (h0 r hra hrb).2.2.2
  exact ⟨heq, hz.1.symm.trans heq, hz.2.1.symm.trans heq, hz.2.2.symm.trans heq⟩

lemma diag_const_TL8 {n ph d : ℕ} {u : Grid n}
    (hgd : globalDiag8 u true ph) (hd : d + 4 ≤ n) (hdm : d % 3 = ph) :
    ∀ R C : ℕ,
      (R + C = d ∨ R + C = d + 1 ∨ (R + C = d + 2 ∧ 1 ≤ R ∧ 1 ≤ C)) →
      uAt u R C = uAt u 0 d := by
  have h0 : ∀ r, 0 ≤ r → r ≤ d → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false := by
    intro r _ hr
    refine ⟨by omega, hr, by omega, ?_⟩
    rw [hgd.2 r (d - r) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; have hph := hgd.1; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
  have hconst := diag_const_range (u := u) (d := d) (a := 0) (b := d) h0
  simp only [Nat.sub_zero] at hconst
  intro R C hRC
  rcases hRC with h | h | ⟨h, hR, hC⟩
  · have hc := (hconst R (by omega) (by omega)).1; rwa [show d - R = C by omega] at hc
  · by_cases hR : R ≤ d
    · have hc := (hconst R (by omega) hR).2.1; rwa [show d - R + 1 = C by omega] at hc
    · have hc := (hconst d (by omega) le_rfl).2.2.1
      rw [show R = d + 1 by omega, show C = 0 by omega]; simpa using hc
  · have hc := (hconst (R - 1) (by omega) (by omega)).2.2.2
    rw [show R - 1 + 1 = R by omega, show d - (R - 1) + 1 = C by omega] at hc; exact hc

lemma diag_const_BR8 {n ph d : ℕ} {u : Grid n}
    (hgd : globalDiag8 u true ph) (hd1 : n + 2 ≤ d) (hd2 : d + 2 ≤ 2 * n) (hdm : d % 3 = ph) :
    ∀ R C : ℕ, R ≤ n → C ≤ n →
      ((R + C = d ∧ R < n ∧ C < n) ∨ R + C = d + 1 ∨ R + C = d + 2) →
      uAt u R C = uAt u (d - (n - 1)) n := by
  have h0 : ∀ r, d - (n - 1) ≤ r → r ≤ n - 1 → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false := by
    intro r hr1 hr2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hgd.2 r (d - r) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; have hph := hgd.1; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
  have hconst := diag_const_range (u := u) (d := d) (a := d - (n - 1)) (b := n - 1) h0
  have href : uAt u (d - (n - 1)) (d - (d - (n - 1))) = uAt u (d - (n - 1)) n := by
    have hz := (isOne_false_iff u (d - (n - 1)) (d - (d - (n - 1)))).mp (h0 (d - (n - 1)) le_rfl (by omega)).2.2.2
    rw [show d - (d - (n - 1)) + 1 = n by omega] at hz; exact hz.1
  intro R C hRn hCn hRC
  rcases hRC with ⟨h, hR, hC⟩ | h | h
  · have hc := (hconst R (by omega) (by omega)).1; rw [show d - R = C by omega] at hc; exact hc.trans href
  · by_cases hR : R ≤ n - 1
    · have hc := (hconst R (by omega) hR).2.1; rw [show d - R + 1 = C by omega] at hc; exact hc.trans href
    · have hc := (hconst (n - 1) (by omega) le_rfl).2.2.1
      conv_lhs at hc => rw [show n - 1 + 1 = R by omega, show d - (n - 1) = C by omega]
      exact hc.trans href
  · have hc := (hconst (R - 1) (by omega) (by omega)).2.2.2
    rw [show R - 1 + 1 = R by omega, show d - (R - 1) + 1 = C by omega] at hc; exact hc.trans href

lemma diag_step_ne_TL8 {n ph d : ℕ} (hn : 8 ≤ n) {u : Grid n}
    (hgd : globalDiag8 u true ph) (hd : d ≤ 2) (hdm : d % 3 = ph) :
    uAt u 0 d ≠ uAt u 1 (d + 2) := by
  have hTL0 := diag_const_TL8 hgd (by omega : d + 4 ≤ n) hdm
  have h1 : isOne u 1 (d + 1) = true := by
    rw [hgd.2 1 (d + 1) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; have hph := hgd.1; simp only [↓reduceIte, bne_iff_ne]; omega
  have h0c : ∀ r, 1 ≤ r → r ≤ 2 → r < n ∧ r ≤ d + 3 ∧ d + 3 - r < n ∧ isOne u r (d + 3 - r) = false := by
    intro r hr1 hr2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hgd.2 r (d + 3 - r) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; have hph := hgd.1; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
  have hcp := diag_const_range (u := u) (d := d + 3) (a := 1) (b := 2) h0c
  have e01 : uAt u 1 (d + 2) = uAt u 1 (d + 3 - 1) := by rw [show d + 3 - 1 = d + 2 by omega]
  have e10 : uAt u 2 (d + 1) = uAt u 1 (d + 3 - 1) := by
    have hc := (hcp 2 (by omega) le_rfl).1
    conv_lhs at hc => rw [show d + 3 - 2 = d + 1 by omega]
    exact hc
  have e11 : uAt u 2 (d + 2) = uAt u 1 (d + 3 - 1) := by
    have hc := (hcp 1 le_rfl (by omega)).2.2.1
    conv_lhs at hc => rw [show 1 + 1 = 2 by omega, show d + 3 - 1 = d + 2 by omega]
    exact hc
  intro heq
  have h0 : isOne u 1 (d + 1) = false := by
    rw [isOne_false_iff]
    rw [hTL0 1 (d + 1) (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))]
    rw [show 1 + 1 = 2 by rfl, show d + 1 + 1 = d + 2 by omega]
    exact ⟨heq, heq.trans (e01.trans e10.symm), heq.trans (e01.trans e11.symm)⟩
  rw [h0] at h1; cases h1

lemma diag_step_ne_BR8 {n ph d : ℕ} (hn : 8 ≤ n) {u : Grid n}
    (hgd : globalDiag8 u true ph) (hd1 : 2 * n - 5 ≤ d) (hd2 : d ≤ 2 * n - 3) (hdm : d % 3 = ph) :
    uAt u (n - 2) (d - n) ≠ uAt u (d - (n - 1)) n := by
  have hph := hgd.1
  have hBR := diag_const_BR8 hgd (d := d) (by omega) (by omega) hdm
  have h0p : ∀ r, n - 3 ≤ r → r ≤ n - 2 →
      r < n ∧ r ≤ d - 3 ∧ d - 3 - r < n ∧ isOne u r (d - 3 - r) = false := by
    intro r hr1 hr2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hgd.2 r (d - 3 - r) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
  have hcp := diag_const_range (u := u) (d := d - 3) (a := n - 3) (b := n - 2) h0p
  have e00 : uAt u (n - 2) (d - n) = uAt u (n - 3) (d - 3 - (n - 3)) := by
    have hc := (hcp (n - 3) le_rfl (by omega)).2.2.1
    conv_lhs at hc => rw [show n - 3 + 1 = n - 2 by omega, show d - 3 - (n - 3) = d - n by omega]
    exact hc
  have e01 : uAt u (n - 2) (d - n + 1) = uAt u (n - 3) (d - 3 - (n - 3)) := by
    have hc := (hcp (n - 3) le_rfl (by omega)).2.2.2
    conv_lhs at hc => rw [show n - 3 + 1 = n - 2 by omega, show d - 3 - (n - 3) + 1 = d - n + 1 by omega]
    exact hc
  have e10 : uAt u (n - 2 + 1) (d - n) = uAt u (n - 3) (d - 3 - (n - 3)) := by
    have hc := (hcp (n - 2) (by omega) le_rfl).2.2.2
    conv_lhs at hc => rw [show d - 3 - (n - 2) + 1 = d - n by omega]
    exact hc
  have h1 : isOne u (n - 2) (d - n) = true := by
    rw [hgd.2 (n - 2) (d - n) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; simp only [↓reduceIte, bne_iff_ne]; omega
  intro heq
  have h0 : isOne u (n - 2) (d - n) = false := by
    rw [isOne_false_iff]
    rw [hBR (n - 2 + 1) (d - n + 1) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
    exact ⟨e00.trans e01.symm, e00.trans e10.symm, heq⟩
  rw [h0] at h1; cases h1

lemma seam_eq8 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    {R C : ℕ} (hR1 : 3 ≤ R) (hR2 : R ≤ n) (hC1 : 3 ≤ C) (hC2 : C ≤ n)
    (hRC1 : R + 7 ≤ C + n) (hRC2 : C + 7 ≤ R + n)
    (hS1 : 6 ≤ R + C) (_hS2 : R + C ≤ 2 * n - 1)
    (hmod : (R + C - 3) % 3 = ph → R < n ∧ C < n)
    (hmod2 : (R + C - 3) % 3 = (ph + 2) % 3 → 4 ≤ R ∧ 4 ≤ C) :
    uAt u R (C - 3) = uAt u (R - 3) C := by
  have hph := hgd.1
  set Sp := R + C - 3
  set rem := (Sp + 3 - ph) % 3
  set d := Sp - rem
  have hrem_le : rem ≤ 2 := by dsimp only [rem]; omega
  have hd_mod : d % 3 = ph := by dsimp only [d, rem]; omega
  let r1 := if rem = 0 then R else R - 1
  let r2 := if rem = 2 then R - 4 else R - 3
  have hr2_le_r1 : r2 ≤ r1 := by dsimp only [r1, r2]; split_ifs <;> omega
  have hr1_lt : r1 < n := by
    dsimp only [r1]; split_ifs with h0
    · have : Sp % 3 = ph := by dsimp only [rem] at h0; omega
      exact (hmod this).1
    · omega
  have hdr2_lt : d - r2 < n := by
    dsimp only [r2]; split_ifs with h2
    · omega
    · by_cases h0 : rem = 0
      · have : Sp % 3 = ph := by dsimp only [rem] at h0; omega
        have := (hmod this).2; omega
      · omega
  have hr2_ok : rem = 2 → 4 ≤ R := fun h2 => (hmod2 (by dsimp only [rem] at h2; omega)).1
  have hc2_ok : rem = 2 → 4 ≤ C := fun h2 => (hmod2 (by dsimp only [rem] at h2; omega)).2
  have h0 : ∀ r, r2 ≤ r → r ≤ r1 → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false := by
    intro r hr_lo hr_hi
    have hrin : r < n ∧ r ≤ d ∧ d - r < n ∧ (d - r) + 3 < r + n ∧ r + 3 < (d - r) + n := by
      dsimp only [r1, r2] at hr_lo hr_hi hr1_lt hdr2_lt
      by_cases h2 : rem = 2
      · have := hr2_ok h2; have := hc2_ok h2
        simp only [h2, show ¬(2 = 0) by decide, ↓reduceIte] at hr_lo hr_hi hr1_lt hdr2_lt; omega
      · by_cases h0' : rem = 0
        · simp only [h0', show ¬(0 = 2) by decide, ↓reduceIte] at hr_lo hr_hi hr1_lt hdr2_lt; omega
        · simp only [h0', h2, ↓reduceIte] at hr_lo hr_hi hr1_lt hdr2_lt; omega
    refine ⟨hrin.1, hrin.2.1, hrin.2.2.1, ?_⟩
    rw [hgd.2 r (d - r) hrin.1 hrin.2.2.1 (by simp [inZone8, hrin.2.2.2.1, hrin.2.2.2.2])]
    unfold diagBit; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
  have hconst := diag_const_range (u := u) (d := d) (a := r2) (b := r1) h0
  have h_left : uAt u R (C - 3) = uAt u r2 (d - r2) := by
    have hc := hconst r1 hr2_le_r1 le_rfl
    by_cases h0' : rem = 0
    · have hr1_eq : r1 = R := by simp [r1, h0']
      have h1 := hc.1; rw [hr1_eq] at h1
      rwa [show d - R = C - 3 by omega] at h1
    · by_cases h1' : rem = 1
      · have hr1_eq : r1 = R - 1 := by simp [r1, h0']
        have h1 := hc.2.2.1; rw [hr1_eq] at h1
        rwa [show R - 1 + 1 = R by omega, show d - (R - 1) = C - 3 by omega] at h1
      · have hr1_eq : r1 = R - 1 := by simp [r1, h0']
        have h1 := hc.2.2.2; rw [hr1_eq] at h1
        rwa [show R - 1 + 1 = R by omega, show d - (R - 1) + 1 = C - 3 by omega] at h1
  have h_right : uAt u (R - 3) C = uAt u r2 (d - r2) := by
    have hc := hconst r2 le_rfl hr2_le_r1
    by_cases h0' : rem = 0
    · have hr2_eq : r2 = R - 3 := by simp [r2, h0']
      have h1 := hc.1; conv_lhs at h1 => rw [hr2_eq]
      rwa [show d - (R - 3) = C by omega] at h1
    · by_cases h1' : rem = 1
      · have hr2_eq : r2 = R - 3 := by simp [r2, h1']
        have h1 := hc.2.1; conv_lhs at h1 => rw [hr2_eq]
        rwa [show d - (R - 3) + 1 = C by omega] at h1
      · have h2 : rem = 2 := by omega
        have := hr2_ok h2
        have hr2_eq : r2 = R - 4 := by simp [r2, h2]
        have h1 := hc.2.2.2; conv_lhs at h1 => rw [hr2_eq]
        rwa [show R - 4 + 1 = R - 3 by omega, show d - (R - 4) + 1 = C by omega] at h1
  exact h_left.trans h_right.symm

def tlVal (k : ℕ) (isR0 isC0 : Bool) (δ a b : Col) : Col :=
  if k ≤ 1 then 0 else if k = 2 then (if isR0 then a else if isC0 then b else 0) else δ

def brVal (k : ℕ) (isRm isCm : Bool) (δ r2 b2 : Col) : Col :=
  if k ≤ 2 then 0 else if k = 3 then (if isCm then r2 else if isRm then b2 else δ) else δ

def check6 (a b c d e f : Col) : Bool :=
  decide ((a - b).val + (b - c).val + (c - d).val + (d - e).val + (e - f).val + (f - a).val = 4)

def isTLStep (s : Col × Col × Col) : Bool :=
  let (δ, a, b) := s
  [0, 1, 2].all fun k =>
    [(false, false), (true, false), (false, true)].all fun p =>
      let (i0, j0) := p
      check6 (tlVal k i0 j0 δ a b) (tlVal (k + 1) i0 false δ a b) (tlVal (k + 2) i0 false δ a b)
        (tlVal (k + 3) false false δ a b) (tlVal (k + 2) false false δ a b) (tlVal (k + 1) false j0 δ a b) &&
      check6 (tlVal k i0 j0 δ a b) (tlVal (k + 1) i0 false δ a b) (tlVal (k + 2) false false δ a b)
        (tlVal (k + 3) false false δ a b) (tlVal (k + 2) false j0 δ a b) (tlVal (k + 1) false j0 δ a b)

def isBRStep (s : Col × Col × Col) : Bool :=
  let (δ, r2, b2) := s
  [0, 1, 2].all fun k =>
    [(false, false), (true, false), (false, true)].all fun p =>
      let (im, jm) := p
      check6 (brVal k false false δ r2 b2) (brVal (k + 1) false false δ r2 b2) (brVal (k + 2) false jm δ r2 b2)
        (brVal (k + 3) im jm δ r2 b2) (brVal (k + 2) im false δ r2 b2) (brVal (k + 1) im false δ r2 b2) &&
      check6 (brVal k false false δ r2 b2) (brVal (k + 1) false jm δ r2 b2) (brVal (k + 2) false jm δ r2 b2)
        (brVal (k + 3) im jm δ r2 b2) (brVal (k + 2) im false δ r2 b2) (brVal (k + 1) false false δ r2 b2)

def TLSteps : Finset (Col × Col × Col) := Finset.univ.filter fun s => isTLStep s = true
def BRSteps : Finset (Col × Col × Col) := Finset.univ.filter fun s => isBRStep s = true

lemma TLSteps_card : TLSteps.card = 10 := by decide
lemma BRSteps_card : BRSteps.card = 10 := by decide

lemma check6_shift (k a b c d e f : Col) :
    check6 (k + a) (k + b) (k + c) (k + d) (k + e) (k + f) = check6 a b c d e f := by
  unfold check6; simp only [add_sub_add_left_eq_sub]

lemma mem_TLSteps_check {s1 : Col × Col × Col} (hs1 : s1 ∈ TLSteps) :
    ∀ k, k < 3 → ∀ i0 j0 : Bool, (k = 0 ∨ ¬ (i0 = true ∧ j0 = true)) →
      check6 (tlVal k i0 j0 s1.1 s1.2.1 s1.2.2) (tlVal (k + 1) i0 false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 2) i0 false s1.1 s1.2.1 s1.2.2) (tlVal (k + 3) false false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 2) false false s1.1 s1.2.1 s1.2.2) (tlVal (k + 1) false j0 s1.1 s1.2.1 s1.2.2) = true ∧
      check6 (tlVal k i0 j0 s1.1 s1.2.1 s1.2.2) (tlVal (k + 1) i0 false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 2) false false s1.1 s1.2.1 s1.2.2) (tlVal (k + 3) false false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 2) false j0 s1.1 s1.2.1 s1.2.2) (tlVal (k + 1) false j0 s1.1 s1.2.1 s1.2.2) = true := by
  have htl_ok : isTLStep s1 = true := (Finset.mem_filter.mp hs1).2
  unfold isTLStep at htl_ok
  simp only [List.all_eq_true, Bool.and_eq_true] at htl_ok
  intro k hk i0 j0 hnot
  cases i0 <;> cases j0
  · exact htl_ok k (by interval_cases k <;> simp) (false, false) (by simp)
  · exact htl_ok k (by interval_cases k <;> simp) (false, true) (by simp)
  · exact htl_ok k (by interval_cases k <;> simp) (true, false) (by simp)
  · have hk0 : k = 0 := by rcases hnot with rfl | h; rfl; exact absurd ⟨rfl, rfl⟩ h
    subst hk0
    have htf := (htl_ok 0 (by simp) (true, false) (by simp)).1
    have hft := (htl_ok 0 (by simp) (false, true) (by simp)).2
    exact ⟨htf, hft⟩

lemma mem_BRSteps_check {s2 : Col × Col × Col} (hs2 : s2 ∈ BRSteps) :
    ∀ k, k < 3 → ∀ im jm : Bool, ¬ (im = true ∧ jm = true) →
      check6 (brVal k false false s2.1 s2.2.1 s2.2.2) (brVal (k + 1) false false s2.1 s2.2.1 s2.2.2)
        (brVal (k + 2) false jm s2.1 s2.2.1 s2.2.2) (brVal (k + 3) im jm s2.1 s2.2.1 s2.2.2)
        (brVal (k + 2) im false s2.1 s2.2.1 s2.2.2) (brVal (k + 1) im false s2.1 s2.2.1 s2.2.2) = true ∧
      check6 (brVal k false false s2.1 s2.2.1 s2.2.2) (brVal (k + 1) false jm s2.1 s2.2.1 s2.2.2)
        (brVal (k + 2) false jm s2.1 s2.2.1 s2.2.2) (brVal (k + 3) im jm s2.1 s2.2.1 s2.2.2)
        (brVal (k + 2) im false s2.1 s2.2.1 s2.2.2) (brVal (k + 1) false false s2.1 s2.2.1 s2.2.2) = true := by
  have hbr_ok : isBRStep s2 = true := (Finset.mem_filter.mp hs2).2
  unfold isBRStep at hbr_ok
  simp only [List.all_eq_true, Bool.and_eq_true] at hbr_ok
  intro k hk im jm hnot
  cases im <;> cases jm
  · exact hbr_ok k (by interval_cases k <;> simp) (false, false) (by simp)
  · exact hbr_ok k (by interval_cases k <;> simp) (false, true) (by simp)
  · exact hbr_ok k (by interval_cases k <;> simp) (true, false) (by simp)
  · exact absurd ⟨rfl, rfl⟩ hnot

lemma mem_TLSteps_iff (δ a b : Col) :
    (δ, a, b) ∈ TLSteps ↔
      check6 0 δ δ δ δ δ = true ∧
      check6 0 0 a δ 0 0 = true ∧ check6 0 0 0 δ b 0 = true ∧
      check6 0 a δ δ δ 0 = true ∧ check6 0 0 δ δ δ b = true ∧
      check6 a δ δ δ δ δ = true ∧ check6 b δ δ δ δ δ = true := by
  revert δ a b; decide

lemma mem_BRSteps_iff (δ r b : Col) :
    (δ, r, b) ∈ BRSteps ↔
      check6 0 0 0 δ 0 0 = true ∧
      check6 0 0 0 b 0 0 = true ∧ check6 0 0 0 r 0 0 = true ∧
      check6 0 0 r δ δ 0 = true ∧ check6 0 0 δ δ b 0 = true ∧
      check6 0 r δ δ δ δ = true ∧ check6 0 δ δ δ δ b = true := by
  revert δ r b; decide

def cut0_8 (ph : ℕ) : ℕ := ph
def cut1_8 (n ph : ℕ) : ℕ := 2 * n - 5 + (ph + n + 2) % 3

lemma cut0_8_spec {ph : ℕ} (hph : ph < 3) :
    cut0_8 ph ≤ 2 ∧ cut0_8 ph % 3 = ph := by
  unfold cut0_8; omega

lemma cut1_8_spec {n ph : ℕ} (hn : 8 ≤ n) (hph : ph < 3) :
    2 * n - 5 ≤ cut1_8 n ph ∧ cut1_8 n ph ≤ 2 * n - 3 ∧ cut1_8 n ph % 3 = ph := by
  unfold cut1_8; omega

def splicePlus8 (n ph : ℕ) (u : Grid n) (s1 s2 : Col × Col × Col) : Grid (n + 3) :=
  let d0 := cut0_8 ph
  let d1 := cut1_8 n ph
  let (δ1, a1, b1) := s1
  let (δ2, r2, b2) := s2
  let C0 := uAt u 0 d0
  let C1 := uAt u (d1 - (n - 1)) n
  fun R C =>
    let S := R.val + C.val
    if S ≤ d0 + 1 then uAt u R.val C.val
    else if S = d0 + 2 then
      if R.val = 0 then C0 + a1 else if C.val = 0 then C0 + b1 else C0
    else if S ≤ d0 + 4 then C0 + δ1
    else if S = d0 + 5 then
      if R.val = 0 then uAt u 0 (d0 + 2) + δ1 else if C.val = 0 then uAt u (d0 + 2) 0 + δ1 else C0 + δ1
    else if S ≤ d1 + 2 then
      if R.val < C.val then uAt u R.val (C.val - 3) + δ1 else uAt u (R.val - 3) C.val + δ1
    else if S = d1 + 3 then
      if C.val = n + 3 then uAt u R.val n + δ1 else if R.val = n + 3 then uAt u n C.val + δ1 else C1 + δ1
    else if S ≤ d1 + 5 then C1 + δ1
    else if S = d1 + 6 then
      if C.val = n + 3 then C1 + δ1 + r2 else if R.val = n + 3 then C1 + δ1 + b2 else C1 + δ1 + δ2
    else uAt u (R.val - 3) (C.val - 3) + δ1 + δ2

def unsplicePlus8 (n ph : ℕ) (up : Grid (n + 3)) : Grid n × (Col × Col × Col) × (Col × Col × Col) :=
  let m := n + 3
  let d0 := cut0_8 ph
  let d1 := cut1_8 n ph
  let C0 := uAt up 0 d0
  let C0' := uAt up 0 (d0 + 3)
  let δ1 := C0' - C0
  let a1 := uAt up 0 (d0 + 2) - C0
  let b1 := uAt up (d0 + 2) 0 - C0
  let C1' := uAt up (d1 + 3 - (m - 1)) m
  let C1'' := uAt up (d1 + 6 - (m - 1)) m
  let δ2 := C1'' - C1'
  let r2 := uAt up (d1 + 6 - m) m - C1'
  let b2 := uAt up m (d1 + 6 - m) - C1'
  let u : Grid n := fun R C =>
    let S := R.val + C.val
    if S ≤ d0 + 1 then uAt up R.val C.val
    else if S = d0 + 2 then
      if R.val = 0 then uAt up 0 (d0 + 5) - δ1 else if C.val = 0 then uAt up (d0 + 5) 0 - δ1 else C0
    else if S ≤ d1 - 1 then
      if R.val < C.val then uAt up R.val (C.val + 3) - δ1 else uAt up (R.val + 3) C.val - δ1
    else if S = d1 then
      if C.val = n then uAt up R.val m - δ1 else if R.val = n then uAt up m C.val - δ1 else C1' - δ1
    else if S = d1 + 1 then C1' - δ1
    else uAt up (R.val + 3) (C.val + 3) - δ1 - δ2
  (u, (δ1, a1, b1), (δ2, r2, b2))

lemma uAt_splicePlus8 {n ph : ℕ} (u : Grid n) (s1 s2 : Col × Col × Col)
    {R C : ℕ} (hR : R < n + 4) (hC : C < n + 4) :
    uAt (splicePlus8 n ph u s1 s2) R C =
      let d0 := cut0_8 ph
      let d1 := cut1_8 n ph
      let C0 := uAt u 0 d0
      let C1 := uAt u (d1 - (n - 1)) n
      let S := R + C
      if S ≤ d0 + 1 then uAt u R C
      else if S = d0 + 2 then
        if R = 0 then C0 + s1.2.1 else if C = 0 then C0 + s1.2.2 else C0
      else if S ≤ d0 + 4 then C0 + s1.1
      else if S = d0 + 5 then
        if R = 0 then uAt u 0 (d0 + 2) + s1.1 else if C = 0 then uAt u (d0 + 2) 0 + s1.1 else C0 + s1.1
      else if S ≤ d1 + 2 then
        if R < C then uAt u R (C - 3) + s1.1 else uAt u (R - 3) C + s1.1
      else if S = d1 + 3 then
        if C = n + 3 then uAt u R n + s1.1 else if R = n + 3 then uAt u n C + s1.1 else C1 + s1.1
      else if S ≤ d1 + 5 then C1 + s1.1
      else if S = d1 + 6 then
        if C = n + 3 then C1 + s1.1 + s2.2.1 else if R = n + 3 then C1 + s1.1 + s2.2.2 else C1 + s1.1 + s2.1
      else uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
  simp only [uAt, splicePlus8, hR, hC, and_self, ↓reduceDIte]

lemma uAt_unsplicePlus8 {n ph : ℕ} (up : Grid (n + 3))
    {R C : ℕ} (hR : R < n + 1) (hC : C < n + 1) :
    uAt (unsplicePlus8 n ph up).1 R C =
      let m := n + 3
      let d0 := cut0_8 ph
      let d1 := cut1_8 n ph
      let C0 := uAt up 0 d0
      let δ1 := uAt up 0 (d0 + 3) - C0
      let C1' := uAt up (d1 + 3 - (m - 1)) m
      let δ2 := uAt up (d1 + 6 - (m - 1)) m - C1'
      let S := R + C
      if S ≤ d0 + 1 then uAt up R C
      else if S = d0 + 2 then
        if R = 0 then uAt up 0 (d0 + 5) - δ1 else if C = 0 then uAt up (d0 + 5) 0 - δ1 else C0
      else if S ≤ d1 - 1 then
        if R < C then uAt up R (C + 3) - δ1 else uAt up (R + 3) C - δ1
      else if S = d1 then
        if C = n then uAt up R m - δ1 else if R = n then uAt up m C - δ1 else C1' - δ1
      else if S = d1 + 1 then C1' - δ1
      else uAt up (R + 3) (C + 3) - δ1 - δ2 := by
  simp only [uAt, unsplicePlus8, hR, hC, and_self, ↓reduceDIte]

lemma splicePlus8_band1 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR : R < n + 4) (hC : C < n + 4)
    (hS1 : cut0_8 ph ≤ R + C) (hS2 : R + C ≤ cut0_8 ph + 5)
    (hS5 : R + C = cut0_8 ph + 5 → 1 ≤ R ∧ 1 ≤ C) :
    uAt (splicePlus8 n ph u s1 s2) R C =
      uAt u 0 (cut0_8 ph) + tlVal (R + C - cut0_8 ph) (R == 0) (C == 0) s1.1 s1.2.1 s1.2.2 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have hTL := diag_const_TL8 hgd (by omega : cut0_8 ph + 4 ≤ n) hd0m
  rw [uAt_splicePlus8 u s1 s2 hR hC]
  dsimp only [tlVal]
  by_cases h1 : R + C ≤ cut0_8 ph + 1
  · simp only [h1, ↓reduceIte, show R + C - cut0_8 ph ≤ 1 by omega, add_zero]
    exact hTL R C (by omega)
  · by_cases h2 : R + C = cut0_8 ph + 2
    · rw [if_neg h1, if_pos h2, show R + C - cut0_8 ph = 2 by omega]
      simp only [show ¬(2 ≤ 1) by decide, ↓reduceIte]
      by_cases hR0 : R = 0 <;> by_cases hC0 : C = 0 <;> simp [hR0, hC0]
    · by_cases h34 : R + C ≤ cut0_8 ph + 4
      · rw [if_neg h1, if_neg h2, if_pos h34]
        simp only [show ¬(R + C - cut0_8 ph ≤ 1) by omega, show ¬(R + C - cut0_8 ph = 2) by omega, ↓reduceIte]
      · have h5 : R + C = cut0_8 ph + 5 := by omega
        have ⟨hRp, hCp⟩ := hS5 h5
        rw [if_neg h1, if_neg h2, if_neg h34, if_pos h5, if_neg (by omega), if_neg (by omega)]
        simp only [show ¬(R + C - cut0_8 ph ≤ 1) by omega, show ¬(R + C - cut0_8 ph = 2) by omega, ↓reduceIte]

lemma splicePlus8_band2 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR : R < n + 4) (hC : C < n + 4)
    (hS1 : cut1_8 n ph + 3 ≤ R + C) (hS2 : R + C ≤ cut1_8 n ph + 8)
    (hS3 : R + C = cut1_8 n ph + 3 → R < n + 3 ∧ C < n + 3) :
    uAt (splicePlus8 n ph u s1 s2) R C =
      (uAt u (cut1_8 n ph - (n - 1)) n + s1.1) +
        brVal (R + C - (cut1_8 n ph + 3)) (R == n + 3) (C == n + 3) s2.1 s2.2.1 s2.2.2 := by
  have ⟨hd0b, _⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hBR := diag_const_BR8 hgd (by omega : n + 2 ≤ cut1_8 n ph) (by omega) hd1m
  rw [uAt_splicePlus8 u s1 s2 hR hC]
  dsimp only [brVal]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases h3 : R + C = cut1_8 n ph + 3
  · have ⟨hRm, hCm⟩ := hS3 h3
    rw [if_pos h3, if_neg (by omega), if_neg (by omega)]
    simp only [show R + C - (cut1_8 n ph + 3) ≤ 2 by omega, ↓reduceIte, add_zero]
  · by_cases h45 : R + C ≤ cut1_8 n ph + 5
    · rw [if_neg h3, if_pos h45]
      simp only [show R + C - (cut1_8 n ph + 3) ≤ 2 by omega, ↓reduceIte, add_zero]
    · by_cases h6 : R + C = cut1_8 n ph + 6
      · rw [if_neg h3, if_neg h45, if_pos h6, show R + C - (cut1_8 n ph + 3) = 3 by omega]
        simp only [show ¬(3 ≤ 2) by decide, ↓reduceIte]
        by_cases hCm : C = n + 3 <;> by_cases hRm : R = n + 3 <;> simp [hCm, hRm]
      · rw [if_neg h3, if_neg h45, if_neg h6]
        simp only [show ¬(R + C - (cut1_8 n ph + 3) ≤ 2) by omega,
          show ¬(R + C - (cut1_8 n ph + 3) = 3) by omega, ↓reduceIte]
        rw [hBR (R - 3) (C - 3) (by omega) (by omega) (by omega)]

lemma two_col_perim23 {x y : Col} (hne : x ≠ y) :
    (x - x).val + (x - y).val + (y - y).val + (y - y).val + (y - x).val + (x - x).val = 4 ∧
    (x - x).val + (x - x).val + (x - y).val + (y - y).val + (y - x).val + (x - x).val = 4 ∧
    (x - y).val + (y - y).val + (y - y).val + (y - y).val + (y - y).val + (y - x).val = 4 ∧
    (x - x).val + (x - y).val + (y - y).val + (y - y).val + (y - y).val + (y - x).val = 4 ∧
    (x - x).val + (x - x).val + (x - y).val + (y - x).val + (x - x).val + (x - x).val = 4 := by
  have h := sub_val_add_symm x y
  simp only [hne, ↓reduceIte] at h
  simp only [sub_self, ZMod.val_zero]
  omega

lemma splicePlus8_mid_RC {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR : R ≤ n) (hC1 : 3 ≤ C) (hC2 : C ≤ n + 3)
    (hS1 : cut0_8 ph + 3 ≤ R + C) (hS2 : R + C ≤ cut1_8 n ph + 5)
    (hS5 : R + C = cut0_8 ph + 5 → R = 0 ∨ (1 ≤ R ∧ 4 ≤ C))
    (hS3 : R + C = cut1_8 n ph + 3 → C = n + 3 ∨ (R < n ∧ C < n + 3))
    (hlt_or_seam : R < C ∨ (R ≤ C + 1 ∧ 3 ≤ R ∧ C ≤ n)) :
    uAt (splicePlus8 n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL := diag_const_TL8 hgd (by omega : cut0_8 ph + 4 ≤ n) hd0m
  have hBR := diag_const_BR8 hgd (by omega : n + 2 ≤ cut1_8 n ph) (by omega) hd1m
  rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h34 : R + C ≤ cut0_8 ph + 4
  · rw [if_pos h34, hTL R (C - 3) (by omega)]
  · by_cases h5 : R + C = cut0_8 ph + 5
    · rw [if_neg h34, if_pos h5]
      rcases hS5 h5 with hR0 | ⟨hRp, hC4⟩
      · rw [if_pos hR0, show C - 3 = cut0_8 ph + 2 by omega, hR0]
      · rw [if_neg (by omega), if_neg (by omega), hTL R (C - 3) (Or.inr (Or.inr ⟨by omega, hRp, by omega⟩))]
    · by_cases hmid : R + C ≤ cut1_8 n ph + 2
      · rw [if_neg h34, if_neg h5, if_pos hmid]
        by_cases hlt : R < C
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          rcases hlt_or_seam with hlt' | ⟨hRC1, hR3, hCn⟩
          · exact absurd hlt' hlt
          · have hsm := seam_eq8 hn hgd hR3 hR hC1 hCn (by omega) (by omega) (by omega) (by omega)
              (fun hm => by
                have : R + C ≤ 2 * n - 1 := by omega
                by_cases hRn : R = n
                · exfalso; have hCeq : C = n - 1 := by omega
                  have : cut1_8 n ph = 2 * n - 3 := by omega
                  have hph := hgd.1; omega
                · by_cases hCeq : C = n
                  · exfalso; omega
                  · exact ⟨by omega, by omega⟩)
              (fun hm => by
                have hph := hgd.1
                have : cut0_8 ph + 6 ≤ R + C := by omega
                by_cases hR3' : R = 3
                · exfalso; have : C = 3 := by omega
                  have : cut0_8 ph = 0 := by omega
                  omega
                · by_cases hC3' : C = 3
                  · exfalso; have : R = 4 := by omega
                    have : cut0_8 ph ≤ 1 := by omega
                    omega
                  · exact ⟨by omega, by omega⟩)
            rw [hsm]
      · by_cases h3 : R + C = cut1_8 n ph + 3
        · rw [if_neg h34, if_neg h5, if_neg hmid, if_pos h3]
          rcases hS3 h3 with hCm | ⟨hRn, hCm⟩
          · rw [if_pos hCm, show C - 3 = n by omega]
          · rw [if_neg (by omega), if_neg (by omega), hBR R (C - 3) (by omega) (by omega) (Or.inl ⟨by omega, hRn, by omega⟩)]
        · rw [if_neg h34, if_neg h5, if_neg hmid, if_neg h3, if_pos hS2]
          rw [hBR R (C - 3) (by omega) (by omega) (by omega)]

lemma splicePlus8_mid_CR {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR1 : 3 ≤ R) (hR2 : R ≤ n + 3) (hC : C ≤ n)
    (hS1 : cut0_8 ph + 3 ≤ R + C) (hS2 : R + C ≤ cut1_8 n ph + 5)
    (hS5 : R + C = cut0_8 ph + 5 → C = 0 ∨ (4 ≤ R ∧ 1 ≤ C))
    (hS3 : R + C = cut1_8 n ph + 3 → R = n + 3 ∨ (R < n + 3 ∧ C < n))
    (hge_or_seam : C ≤ R ∨ (C ≤ R + 1 ∧ R ≤ n ∧ 3 ≤ C)) :
    uAt (splicePlus8 n ph u s1 s2) R C = uAt u (R - 3) C + s1.1 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL := diag_const_TL8 hgd (by omega : cut0_8 ph + 4 ≤ n) hd0m
  have hBR := diag_const_BR8 hgd (by omega : n + 2 ≤ cut1_8 n ph) (by omega) hd1m
  rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h34 : R + C ≤ cut0_8 ph + 4
  · rw [if_pos h34, hTL (R - 3) C (by omega)]
  · by_cases h5 : R + C = cut0_8 ph + 5
    · rw [if_neg h34, if_pos h5]
      rcases hS5 h5 with hC0 | ⟨hR4, hCp⟩
      · rw [if_neg (by omega), if_pos hC0, show R - 3 = cut0_8 ph + 2 by omega, hC0]
      · rw [if_neg (by omega), if_neg (by omega), hTL (R - 3) C (Or.inr (Or.inr ⟨by omega, by omega, hCp⟩))]
    · by_cases hmid : R + C ≤ cut1_8 n ph + 2
      · rw [if_neg h34, if_neg h5, if_pos hmid]
        by_cases hlt : R < C
        · rw [if_pos hlt]
          rcases hge_or_seam with hge | ⟨hRC2, hRn, hC3⟩
          · omega
          · have hsm := seam_eq8 hn hgd hR1 hRn hC3 hC (by omega) (by omega) (by omega) (by omega)
              (fun hm => by
                by_cases hCeq : C = n
                · exfalso; have : R = n - 1 := by omega
                  have : cut1_8 n ph = 2 * n - 3 := by omega
                  have hph := hgd.1; omega
                · exact ⟨by omega, by omega⟩)
              (fun hm => by
                have hph := hgd.1
                by_cases hR3' : R = 3
                · exfalso; have : C = 4 := by omega
                  have : cut0_8 ph ≤ 1 := by omega
                  omega
                · exact ⟨by omega, by omega⟩)
            rw [hsm]
        · rw [if_neg hlt]
      · by_cases h3 : R + C = cut1_8 n ph + 3
        · rw [if_neg h34, if_neg h5, if_neg hmid, if_pos h3]
          rcases hS3 h3 with hRm | ⟨hRm, hCn⟩
          · rw [if_neg (by omega), if_pos hRm, show R - 3 = n by omega]
          · rw [if_neg (by omega), if_neg (by omega), hBR (R - 3) C (by omega) (by omega) (Or.inl ⟨by omega, by omega, hCn⟩)]
        · rw [if_neg h34, if_neg h5, if_neg hmid, if_neg h3, if_pos hS2]
          rw [hBR (R - 3) C (by omega) (by omega) (by omega)]

lemma splicePlus8_tl_corner {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR2 : R ≤ 5) (hC2 : C ≤ 5)
    (hS1 : cut0_8 ph + 3 ≤ R + C) (hS2 : R + C ≤ cut0_8 ph + 8)
    (hS5 : R + C = cut0_8 ph + 5 → 1 ≤ R ∧ 1 ≤ C)
    (hS8 : R + C = cut0_8 ph + 8 → cut0_8 ph ≤ 1) :
    uAt (splicePlus8 n ph u s1 s2) R C =
      if R + C ≤ cut0_8 ph + 5 then uAt u 0 (cut0_8 ph) + s1.1
      else uAt u 1 (cut0_8 ph + 2) + s1.1 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, _⟩ := cut1_8_spec hn hgd.1
  have hph := hgd.1
  rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h34 : R + C ≤ cut0_8 ph + 4
  · rw [if_pos h34, if_pos (by omega)]
  · by_cases h5 : R + C = cut0_8 ph + 5
    · have ⟨hRp, hCp⟩ := hS5 h5
      rw [if_neg h34, if_pos h5, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg h34, if_neg h5, if_pos (by omega), if_neg (by omega : ¬(R + C ≤ cut0_8 ph + 5))]
      have hval : ∀ r c, r + c = R + C - 3 → r ≤ 4 → c ≤ 4 → (r + c = cut0_8 ph + 5 → 1 ≤ r ∧ 1 ≤ c) →
          (cut0_8 ph = 2 → 1 ≤ r ∧ 1 ≤ c) → uAt u r c = uAt u 1 (cut0_8 ph + 2) := by
        intro r c hrc hr4 hc4 hrc5 h2rc
        by_cases hd01 : cut0_8 ph ≤ 1
        · have hTL3 := diag_const_TL8 hgd (d := cut0_8 ph + 3) (by omega) (by omega)
          have href := hTL3 1 (cut0_8 ph + 2) (Or.inl (by omega))
          rw [href]
          by_cases h5' : r + c = cut0_8 ph + 5
          · have ⟨hrp, hcp⟩ := hrc5 h5'; exact hTL3 r c (Or.inr (Or.inr ⟨by omega, hrp, hcp⟩))
          · exact hTL3 r c (by omega)
        · have hd02 : cut0_8 ph = 2 := by omega
          have ⟨hrp, hcp⟩ := h2rc hd02
          have hrc56 : r + c = 5 ∨ r + c = 6 := by
            have : R + C ≠ cut0_8 ph + 8 := fun h => by have := hS8 h; omega
            omega
          have h0c : ∀ r', 1 ≤ r' → r' ≤ 4 → r' < n ∧ r' ≤ 5 ∧ 5 - r' < n ∧ isOne u r' (5 - r') = false := by
            intro r' hr1 hr2
            refine ⟨by omega, by omega, by omega, ?_⟩
            rw [hgd.2 r' (5 - r') (by omega) (by omega) (by simp [inZone8]; omega)]
            unfold diagBit; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
          have hcp5 := diag_const_range (u := u) (d := 5) (a := 1) (b := 4) h0c
          rw [hd02]
          rcases hrc56 with h5' | h6'
          · have hc := (hcp5 r hrp hr4).1
            conv_lhs at hc => rw [show 5 - r = c by omega]
            exact hc
          · have hc := (hcp5 (r - 1) (by omega) (by omega)).2.2.1
            conv_lhs at hc => rw [show r - 1 + 1 = r by omega, show 5 - (r - 1) = c by omega]
            exact hc
      by_cases hlt : R < C
      · rw [if_pos hlt, hval R (C - 3) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)]
      · rw [if_neg hlt, hval (R - 3) C (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)]

lemma splicePlus8_br_corner {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR1 : n - 2 ≤ R) (hR2 : R ≤ n + 2)
    (hC1 : n - 2 ≤ C) (hC2 : C ≤ n + 2)
    (hS1 : cut1_8 n ph ≤ R + C) (hS2 : R + C ≤ cut1_8 n ph + 5) :
    uAt (splicePlus8 n ph u s1 s2) R C =
      if R + C ≤ cut1_8 n ph + 2 then uAt u (n - 2) (cut1_8 n ph - n) + s1.1
      else uAt u (cut1_8 n ph - (n - 1)) n + s1.1 := by
  have ⟨hd0b, _⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hph := hgd.1
  set d := cut1_8 n ph
  have h0p : ∀ r, n - 5 ≤ r → r ≤ n - 2 →
      r < n ∧ r ≤ d - 3 ∧ d - 3 - r < n ∧ isOne u r (d - 3 - r) = false := by
    intro r hr1 hr2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hgd.2 r (d - 3 - r) (by omega) (by omega) (by simp [inZone8]; omega)]
    unfold diagBit; simp only [↓reduceIte, bne_eq_false_iff_eq]; omega
  have hcp := diag_const_range (u := u) (d := d - 3) (a := n - 5) (b := n - 2) h0p
  have href : uAt u (n - 2) (d - n) = uAt u (n - 5) (d - 3 - (n - 5)) := by
    have hc := (hcp (n - 3) (by omega) (by omega)).2.2.1
    conv_lhs at hc => rw [show n - 3 + 1 = n - 2 by omega, show d - 3 - (n - 3) = d - n by omega]
    exact hc
  have hval_p : ∀ r c, n - 5 ≤ r → r ≤ n - 1 → n - 5 ≤ c → c ≤ n - 1 →
      (r + c = d - 3 → r ≤ n - 2) → (r + c = d - 1 → n - 4 ≤ r) →
      (r + c = d - 3 ∨ r + c = d - 2 ∨ r + c = d - 1) → uAt u r c = uAt u (n - 2) (d - n) := by
    intro r c hr1 hr2 hc1 hc2 hrc3 hrc1 hrc
    rw [href]
    rcases hrc with h | h | h
    · have hrn2 := hrc3 h
      have hc := (hcp r hr1 hrn2).1
      conv_lhs at hc => rw [show d - 3 - r = c by omega]
      exact hc
    · by_cases hrn : r ≤ n - 2
      · have hc := (hcp r (by omega) hrn).2.1
        conv_lhs at hc => rw [show d - 3 - r + 1 = c by omega]
        exact hc
      · have hc := (hcp (n - 2) (by omega) le_rfl).2.2.1
        conv_lhs at hc => rw [show n - 2 + 1 = r by omega, show d - 3 - (n - 2) = c by omega]
        exact hc
    · have hr4 := hrc1 h
      have hc := (hcp (r - 1) (by omega) (by omega)).2.2.2
      conv_lhs at hc => rw [show r - 1 + 1 = r by omega, show d - 3 - (r - 1) + 1 = c by omega]
      exact hc
  rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases hmid : R + C ≤ d + 2
  · rw [if_pos hmid, if_pos hmid]
    by_cases hlt : R < C
    · rw [if_pos hlt, hval_p R (C - 3) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega)]
    · rw [if_neg hlt, hval_p (R - 3) C (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega)]
  · rw [if_neg hmid, if_neg hmid]
    by_cases h3 : R + C = d + 3
    · rw [if_pos h3, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h3, if_pos hS2]

lemma splicePlus8_good_23 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag8 u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    ∀ i j, i + 1 ≤ n + 3 → j + 2 ≤ n + 3 →
      (uAt (splicePlus8 n ph u s1 s2) i j - uAt (splicePlus8 n ph u s1 s2) i (j + 1)).val +
      (uAt (splicePlus8 n ph u s1 s2) i (j + 1) - uAt (splicePlus8 n ph u s1 s2) i (j + 2)).val +
      (uAt (splicePlus8 n ph u s1 s2) i (j + 2) - uAt (splicePlus8 n ph u s1 s2) (i + 1) (j + 2)).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 1) (j + 2) - uAt (splicePlus8 n ph u s1 s2) (i + 1) (j + 1)).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 1) (j + 1) - uAt (splicePlus8 n ph u s1 s2) (i + 1) j).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 1) j - uAt (splicePlus8 n ph u s1 s2) i j).val = 4 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL := diag_const_TL8 hgd (by omega : cut0_8 ph + 4 ≤ n) hd0m
  have hBR := diag_const_BR8 hgd (by omega : n + 2 ≤ cut1_8 n ph) (by omega) hd1m
  have hsix := (good_iff_six u).mp hg
  have hcheck_tl := mem_TLSteps_check hs1
  have hcheck_br := mem_BRSteps_check hs2
  intro i j hi hj
  by_cases h1 : i + j + 3 ≤ cut0_8 ph + 2
  · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
        uAt (splicePlus8 n ph u s1 s2) R C = uAt u R C := by
      intro R C hR1 hR2 hC1 hC2
      rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
      by_cases hle : R + C ≤ cut0_8 ph + 1
      · simp [hle]
      · have heq : R + C = cut0_8 ph + 2 := by omega
        rw [if_neg hle, if_pos heq, if_neg (by omega), if_neg (by omega)]
        exact (hTL R C (Or.inr (Or.inr ⟨heq, by omega, by omega⟩))).symm
    rw [hv i j (by omega) (by omega) (by omega) (by omega),
      hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    exact hsix.1 i j (by omega) (by omega)
  · by_cases h2 : i + j ≤ cut0_8 ph + 2
    · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 1) (hC1 : j ≤ C) (hC2 : C ≤ j + 2) =>
        splicePlus8_band1 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
      rw [hb i j (by omega) (by omega) (by omega) (by omega),
        hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb i (j + 2) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      set k := i + j - cut0_8 ph
      have hk : k < 3 := by omega
      have hnot : k = 0 ∨ ¬((i == 0) = true ∧ (j == 0) = true) := by
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; simp; omega
      have hok := (hcheck_tl k hk (i == 0) (j == 0) hnot).1
      rw [show i + (j + 1) - cut0_8 ph = k + 1 by omega,
        show i + (j + 2) - cut0_8 ph = k + 2 by omega,
        show i + 1 + (j + 2) - cut0_8 ph = k + 3 by omega,
        show i + 1 + (j + 1) - cut0_8 ph = k + 2 by omega,
        show i + 1 + j - cut0_8 ph = k + 1 by omega,
        show (i + 1 == 0) = false by simp,
        show (j + 1 == 0) = false by simp,
        show (j + 2 == 0) = false by simp]
      have hs := check6_shift (uAt u 0 (cut0_8 ph)) (tlVal k (i == 0) (j == 0) s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) (i == 0) false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) (i == 0) false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 3) false false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) false false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) false (j == 0) s1.1 s1.2.1 s1.2.2)
      rw [hok] at hs; exact of_decide_eq_true hs
    · by_cases h3 : i + j + 3 ≤ cut1_8 n ph + 5
      · by_cases htl_c : i + j ≤ cut0_8 ph + 5 ∧ i ≤ 3 ∧ j ≤ 3 ∧
            (i = 0 → j + 2 < cut0_8 ph + 5) ∧ (j = 0 → i + 1 < cut0_8 ph + 5)
        · have hne : uAt u 0 (cut0_8 ph) + s1.1 ≠ uAt u 1 (cut0_8 ph + 2) + s1.1 := by
            intro heq; exact diag_step_ne_TL8 hn hgd hd0b hd0m (add_right_cancel heq)
          have htc := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 1) (hC1 : j ≤ C) (hC2 : C ≤ j + 2) =>
            splicePlus8_tl_corner hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega)
          rw [htc i j (by omega) (by omega) (by omega) (by omega),
            htc i (j + 1) (by omega) (by omega) (by omega) (by omega),
            htc i (j + 2) (by omega) (by omega) (by omega) (by omega),
            htc (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            htc (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            htc (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          have h2c := two_col_perim23 hne
          by_cases hs3 : i + j = cut0_8 ph + 3
          · simp only [show i + j ≤ cut0_8 ph + 5 by omega, show i + (j + 1) ≤ cut0_8 ph + 5 by omega,
              show i + (j + 2) ≤ cut0_8 ph + 5 by omega, show ¬(i + 1 + (j + 2) ≤ cut0_8 ph + 5) by omega,
              show i + 1 + (j + 1) ≤ cut0_8 ph + 5 by omega, show i + 1 + j ≤ cut0_8 ph + 5 by omega, ↓reduceIte]
            exact h2c.2.2.2.2
          · by_cases hs4 : i + j = cut0_8 ph + 4
            · simp only [show i + j ≤ cut0_8 ph + 5 by omega, show i + (j + 1) ≤ cut0_8 ph + 5 by omega,
                show ¬(i + (j + 2) ≤ cut0_8 ph + 5) by omega, show ¬(i + 1 + (j + 2) ≤ cut0_8 ph + 5) by omega,
                show ¬(i + 1 + (j + 1) ≤ cut0_8 ph + 5) by omega, show i + 1 + j ≤ cut0_8 ph + 5 by omega, ↓reduceIte]
              exact h2c.1
            · have hs5 : i + j = cut0_8 ph + 5 := by omega
              simp only [show i + j ≤ cut0_8 ph + 5 by omega, show ¬(i + (j + 1) ≤ cut0_8 ph + 5) by omega,
                show ¬(i + (j + 2) ≤ cut0_8 ph + 5) by omega, show ¬(i + 1 + (j + 2) ≤ cut0_8 ph + 5) by omega,
                show ¬(i + 1 + (j + 1) ≤ cut0_8 ph + 5) by omega, show ¬(i + 1 + j ≤ cut0_8 ph + 5) by omega, ↓reduceIte]
              exact h2c.2.2.1
        · by_cases hbr_c : n - 2 ≤ i ∧ n - 2 ≤ j ∧ i + 1 ≤ n + 2 ∧ j + 2 ≤ n + 2 ∧ cut1_8 n ph ≤ i + j
          · have hne : uAt u (n - 2) (cut1_8 n ph - n) + s1.1 ≠ uAt u (cut1_8 n ph - (n - 1)) n + s1.1 := by
              intro heq; exact diag_step_ne_BR8 hn hgd hd1a hd1b hd1m (add_right_cancel heq)
            have hbc := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 1) (hC1 : j ≤ C) (hC2 : C ≤ j + 2) =>
              splicePlus8_br_corner hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega)
            rw [hbc i j (by omega) (by omega) (by omega) (by omega),
              hbc i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hbc i (j + 2) (by omega) (by omega) (by omega) (by omega),
              hbc (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
              hbc (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hbc (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            have h2c := two_col_perim23 hne
            by_cases hs0 : i + j = cut1_8 n ph
            · simp only [show i + j ≤ cut1_8 n ph + 2 by omega, show i + (j + 1) ≤ cut1_8 n ph + 2 by omega,
                show i + (j + 2) ≤ cut1_8 n ph + 2 by omega, show ¬(i + 1 + (j + 2) ≤ cut1_8 n ph + 2) by omega,
                show i + 1 + (j + 1) ≤ cut1_8 n ph + 2 by omega, show i + 1 + j ≤ cut1_8 n ph + 2 by omega, ↓reduceIte]
              exact h2c.2.2.2.2
            · by_cases hs1 : i + j = cut1_8 n ph + 1
              · simp only [show i + j ≤ cut1_8 n ph + 2 by omega, show i + (j + 1) ≤ cut1_8 n ph + 2 by omega,
                  show ¬(i + (j + 2) ≤ cut1_8 n ph + 2) by omega, show ¬(i + 1 + (j + 2) ≤ cut1_8 n ph + 2) by omega,
                  show ¬(i + 1 + (j + 1) ≤ cut1_8 n ph + 2) by omega, show i + 1 + j ≤ cut1_8 n ph + 2 by omega, ↓reduceIte]
                exact h2c.1
              · have hs2 : i + j = cut1_8 n ph + 2 := by omega
                simp only [show i + j ≤ cut1_8 n ph + 2 by omega, show ¬(i + (j + 1) ≤ cut1_8 n ph + 2) by omega,
                  show ¬(i + (j + 2) ≤ cut1_8 n ph + 2) by omega, show ¬(i + 1 + (j + 2) ≤ cut1_8 n ph + 2) by omega,
                  show ¬(i + 1 + (j + 1) ≤ cut1_8 n ph + 2) by omega, show ¬(i + 1 + j ≤ cut1_8 n ph + 2) by omega, ↓reduceIte]
                exact h2c.2.2.1
          · by_cases hside : i ≤ j
            · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
                  uAt (splicePlus8 n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
                intro R C hR1 hR2 hC1 hC2
                exact splicePlus8_mid_RC hn hgd s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun _ => by by_cases hR0 : R = 0; exact Or.inl hR0; right; omega)
                  (fun _ => by by_cases hCm : C = n + 3; exact Or.inl hCm; right; omega)
                  (by by_cases hlt : R < C; exact Or.inl hlt; right; omega)
              rw [hv i j (by omega) (by omega) (by omega) (by omega),
                hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
              simp only [add_sub_add_right_eq_sub,
                show j + 1 - 3 = (j - 3) + 1 by omega, show j + 2 - 3 = (j - 3) + 2 by omega]
              exact hsix.1 i (j - 3) (by omega) (by omega)
            · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
                  uAt (splicePlus8 n ph u s1 s2) R C = uAt u (R - 3) C + s1.1 := by
                intro R C hR1 hR2 hC1 hC2
                exact splicePlus8_mid_CR hn hgd s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun _ => by by_cases hC0 : C = 0; exact Or.inl hC0; right; omega)
                  (fun _ => by by_cases hRm : R = n + 3; exact Or.inl hRm; right; omega)
                  (by by_cases hge : C ≤ R; exact Or.inl hge; right; omega)
              rw [hv i j (by omega) (by omega) (by omega) (by omega),
                hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
              simp only [add_sub_add_right_eq_sub, show i + 1 - 3 = (i - 3) + 1 by omega]
              exact hsix.1 (i - 3) j (by omega) (by omega)
      · by_cases h4 : i + j ≤ cut1_8 n ph + 5
        · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 1) (hC1 : j ≤ C) (hC2 : C ≤ j + 2) =>
            splicePlus8_band2 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
          rw [hb i j (by omega) (by omega) (by omega) (by omega),
            hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          set k := i + j - (cut1_8 n ph + 3)
          have hk : k < 3 := by omega
          have hnot : ¬((i + 1 == n + 3) = true ∧ (j + 2 == n + 3) = true) := by simp; omega
          have hok := (hcheck_br k hk (i + 1 == n + 3) (j + 2 == n + 3) hnot).1
          rw [show i + (j + 1) - (cut1_8 n ph + 3) = k + 1 by omega,
            show i + (j + 2) - (cut1_8 n ph + 3) = k + 2 by omega,
            show i + 1 + (j + 2) - (cut1_8 n ph + 3) = k + 3 by omega,
            show i + 1 + (j + 1) - (cut1_8 n ph + 3) = k + 2 by omega,
            show i + 1 + j - (cut1_8 n ph + 3) = k + 1 by omega,
            show (i == n + 3) = false by simp; omega,
            show (j == n + 3) = false by simp; omega,
            show (j + 1 == n + 3) = false by simp; omega]
          have hs := check6_shift (uAt u (cut1_8 n ph - (n - 1)) n + s1.1)
            (brVal k false false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) false false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) false (j + 2 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 3) (i + 1 == n + 3) (j + 2 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) (i + 1 == n + 3) false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) (i + 1 == n + 3) false s2.1 s2.2.1 s2.2.2)
          rw [hok] at hs; exact of_decide_eq_true hs
        · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
              uAt (splicePlus8 n ph u s1 s2) R C = uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            by_cases h6 : R + C = cut1_8 n ph + 6
            · rw [if_pos h6, if_neg (by omega), if_neg (by omega)]
              rw [hBR (R - 3) (C - 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
            · rw [if_neg h6]
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [add_sub_add_right_eq_sub, show i + 1 - 3 = (i - 3) + 1 by omega,
            show j + 1 - 3 = (j - 3) + 1 by omega, show j + 2 - 3 = (j - 3) + 2 by omega]
          exact hsix.1 (i - 3) (j - 3) (by omega) (by omega)

lemma splicePlus8_good_32 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag8 u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    ∀ i j, i + 2 ≤ n + 3 → j + 1 ≤ n + 3 →
      (uAt (splicePlus8 n ph u s1 s2) i j - uAt (splicePlus8 n ph u s1 s2) i (j + 1)).val +
      (uAt (splicePlus8 n ph u s1 s2) i (j + 1) - uAt (splicePlus8 n ph u s1 s2) (i + 1) (j + 1)).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 1) (j + 1) - uAt (splicePlus8 n ph u s1 s2) (i + 2) (j + 1)).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 2) (j + 1) - uAt (splicePlus8 n ph u s1 s2) (i + 2) j).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 2) j - uAt (splicePlus8 n ph u s1 s2) (i + 1) j).val +
      (uAt (splicePlus8 n ph u s1 s2) (i + 1) j - uAt (splicePlus8 n ph u s1 s2) i j).val = 4 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL := diag_const_TL8 hgd (by omega : cut0_8 ph + 4 ≤ n) hd0m
  have hBR := diag_const_BR8 hgd (by omega : n + 2 ≤ cut1_8 n ph) (by omega) hd1m
  have hsix := (good_iff_six u).mp hg
  have hcheck_tl := mem_TLSteps_check hs1
  have hcheck_br := mem_BRSteps_check hs2
  intro i j hi hj
  by_cases h1 : i + j + 3 ≤ cut0_8 ph + 2
  · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
        uAt (splicePlus8 n ph u s1 s2) R C = uAt u R C := by
      intro R C hR1 hR2 hC1 hC2
      rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
      by_cases hle : R + C ≤ cut0_8 ph + 1
      · simp [hle]
      · have heq : R + C = cut0_8 ph + 2 := by omega
        rw [if_neg hle, if_pos heq, if_neg (by omega), if_neg (by omega)]
        exact (hTL R C (Or.inr (Or.inr ⟨heq, by omega, by omega⟩))).symm
    rw [hv i j (by omega) (by omega) (by omega) (by omega),
      hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    exact hsix.2 i j (by omega) (by omega)
  · by_cases h2 : i + j ≤ cut0_8 ph + 2
    · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 2) (hC1 : j ≤ C) (hC2 : C ≤ j + 1) =>
        splicePlus8_band1 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
      rw [hb i j (by omega) (by omega) (by omega) (by omega),
        hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 2) j (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      set k := i + j - cut0_8 ph
      have hk : k < 3 := by omega
      have hnot : k = 0 ∨ ¬((i == 0) = true ∧ (j == 0) = true) := by
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right; simp; omega
      have hok := (hcheck_tl k hk (i == 0) (j == 0) hnot).2
      rw [show i + (j + 1) - cut0_8 ph = k + 1 by omega,
        show i + 1 + (j + 1) - cut0_8 ph = k + 2 by omega,
        show i + 2 + (j + 1) - cut0_8 ph = k + 3 by omega,
        show i + 2 + j - cut0_8 ph = k + 2 by omega,
        show i + 1 + j - cut0_8 ph = k + 1 by omega,
        show (i + 1 == 0) = false by simp,
        show (i + 2 == 0) = false by simp,
        show (j + 1 == 0) = false by simp]
      have hs := check6_shift (uAt u 0 (cut0_8 ph)) (tlVal k (i == 0) (j == 0) s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) (i == 0) false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) false false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 3) false false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) false (j == 0) s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) false (j == 0) s1.1 s1.2.1 s1.2.2)
      rw [hok] at hs; exact of_decide_eq_true hs
    · by_cases h3 : i + j + 3 ≤ cut1_8 n ph + 5
      · by_cases htl_c : i + j ≤ cut0_8 ph + 5 ∧ i ≤ 3 ∧ j ≤ 3 ∧
            (i = 0 → j + 1 < cut0_8 ph + 5) ∧ (j = 0 → i + 2 < cut0_8 ph + 5)
        · have hne : uAt u 0 (cut0_8 ph) + s1.1 ≠ uAt u 1 (cut0_8 ph + 2) + s1.1 := by
            intro heq; exact diag_step_ne_TL8 hn hgd hd0b hd0m (add_right_cancel heq)
          have htc := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 2) (hC1 : j ≤ C) (hC2 : C ≤ j + 1) =>
            splicePlus8_tl_corner hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega)
          rw [htc i j (by omega) (by omega) (by omega) (by omega),
            htc i (j + 1) (by omega) (by omega) (by omega) (by omega),
            htc (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            htc (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            htc (i + 2) j (by omega) (by omega) (by omega) (by omega),
            htc (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          have h2c := two_col_perim23 hne
          by_cases hs3 : i + j = cut0_8 ph + 3
          · simp only [show i + j ≤ cut0_8 ph + 5 by omega, show i + (j + 1) ≤ cut0_8 ph + 5 by omega,
              show i + 1 + (j + 1) ≤ cut0_8 ph + 5 by omega, show ¬(i + 2 + (j + 1) ≤ cut0_8 ph + 5) by omega,
              show i + 2 + j ≤ cut0_8 ph + 5 by omega, show i + 1 + j ≤ cut0_8 ph + 5 by omega, ↓reduceIte]
            exact h2c.2.2.2.2
          · by_cases hs4 : i + j = cut0_8 ph + 4
            · simp only [show i + j ≤ cut0_8 ph + 5 by omega, show i + (j + 1) ≤ cut0_8 ph + 5 by omega,
                show ¬(i + 1 + (j + 1) ≤ cut0_8 ph + 5) by omega, show ¬(i + 2 + (j + 1) ≤ cut0_8 ph + 5) by omega,
                show ¬(i + 2 + j ≤ cut0_8 ph + 5) by omega, show i + 1 + j ≤ cut0_8 ph + 5 by omega, ↓reduceIte]
              exact h2c.1
            · have hs5 : i + j = cut0_8 ph + 5 := by omega
              simp only [show i + j ≤ cut0_8 ph + 5 by omega, show ¬(i + (j + 1) ≤ cut0_8 ph + 5) by omega,
                show ¬(i + 1 + (j + 1) ≤ cut0_8 ph + 5) by omega, show ¬(i + 2 + (j + 1) ≤ cut0_8 ph + 5) by omega,
                show ¬(i + 2 + j ≤ cut0_8 ph + 5) by omega, show ¬(i + 1 + j ≤ cut0_8 ph + 5) by omega, ↓reduceIte]
              exact h2c.2.2.1
        · by_cases hbr_c : n - 2 ≤ i ∧ n - 2 ≤ j ∧ i + 2 ≤ n + 2 ∧ j + 1 ≤ n + 2 ∧ cut1_8 n ph ≤ i + j
          · have hne : uAt u (n - 2) (cut1_8 n ph - n) + s1.1 ≠ uAt u (cut1_8 n ph - (n - 1)) n + s1.1 := by
              intro heq; exact diag_step_ne_BR8 hn hgd hd1a hd1b hd1m (add_right_cancel heq)
            have hbc := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 2) (hC1 : j ≤ C) (hC2 : C ≤ j + 1) =>
              splicePlus8_br_corner hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega)
            rw [hbc i j (by omega) (by omega) (by omega) (by omega),
              hbc i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hbc (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hbc (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hbc (i + 2) j (by omega) (by omega) (by omega) (by omega),
              hbc (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            have h2c := two_col_perim23 hne
            by_cases hs0 : i + j = cut1_8 n ph
            · simp only [show i + j ≤ cut1_8 n ph + 2 by omega, show i + (j + 1) ≤ cut1_8 n ph + 2 by omega,
                show i + 1 + (j + 1) ≤ cut1_8 n ph + 2 by omega, show ¬(i + 2 + (j + 1) ≤ cut1_8 n ph + 2) by omega,
                show i + 2 + j ≤ cut1_8 n ph + 2 by omega, show i + 1 + j ≤ cut1_8 n ph + 2 by omega, ↓reduceIte]
              exact h2c.2.2.2.2
            · by_cases hs1 : i + j = cut1_8 n ph + 1
              · simp only [show i + j ≤ cut1_8 n ph + 2 by omega, show i + (j + 1) ≤ cut1_8 n ph + 2 by omega,
                  show ¬(i + 1 + (j + 1) ≤ cut1_8 n ph + 2) by omega, show ¬(i + 2 + (j + 1) ≤ cut1_8 n ph + 2) by omega,
                  show ¬(i + 2 + j ≤ cut1_8 n ph + 2) by omega, show i + 1 + j ≤ cut1_8 n ph + 2 by omega, ↓reduceIte]
                exact h2c.1
              · have hs2 : i + j = cut1_8 n ph + 2 := by omega
                simp only [show i + j ≤ cut1_8 n ph + 2 by omega, show ¬(i + (j + 1) ≤ cut1_8 n ph + 2) by omega,
                  show ¬(i + 1 + (j + 1) ≤ cut1_8 n ph + 2) by omega, show ¬(i + 2 + (j + 1) ≤ cut1_8 n ph + 2) by omega,
                  show ¬(i + 2 + j ≤ cut1_8 n ph + 2) by omega, show ¬(i + 1 + j ≤ cut1_8 n ph + 2) by omega, ↓reduceIte]
                exact h2c.2.2.1
          · by_cases hside : i + 1 ≤ j
            · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
                  uAt (splicePlus8 n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
                intro R C hR1 hR2 hC1 hC2
                exact splicePlus8_mid_RC hn hgd s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun _ => by by_cases hR0 : R = 0; exact Or.inl hR0; right; omega)
                  (fun _ => by by_cases hCm : C = n + 3; exact Or.inl hCm; right; omega)
                  (by by_cases hlt : R < C; exact Or.inl hlt; right; omega)
              rw [hv i j (by omega) (by omega) (by omega) (by omega),
                hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
              simp only [add_sub_add_right_eq_sub, show j + 1 - 3 = (j - 3) + 1 by omega]
              exact hsix.2 i (j - 3) (by omega) (by omega)
            · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
                  uAt (splicePlus8 n ph u s1 s2) R C = uAt u (R - 3) C + s1.1 := by
                intro R C hR1 hR2 hC1 hC2
                exact splicePlus8_mid_CR hn hgd s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun _ => by by_cases hC0 : C = 0; exact Or.inl hC0; right; omega)
                  (fun _ => by by_cases hRm : R = n + 3; exact Or.inl hRm; right; omega)
                  (by by_cases hge : C ≤ R; exact Or.inl hge; right; omega)
              rw [hv i j (by omega) (by omega) (by omega) (by omega),
                hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
                hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
                hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
              simp only [add_sub_add_right_eq_sub,
                show i + 1 - 3 = (i - 3) + 1 by omega, show i + 2 - 3 = (i - 3) + 2 by omega]
              exact hsix.2 (i - 3) j (by omega) (by omega)
      · by_cases h4 : i + j ≤ cut1_8 n ph + 5
        · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 2) (hC1 : j ≤ C) (hC2 : C ≤ j + 1) =>
            splicePlus8_band2 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
          rw [hb i j (by omega) (by omega) (by omega) (by omega),
            hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          set k := i + j - (cut1_8 n ph + 3)
          have hk : k < 3 := by omega
          have hnot : ¬((i + 2 == n + 3) = true ∧ (j + 1 == n + 3) = true) := by simp; omega
          have hok := (hcheck_br k hk (i + 2 == n + 3) (j + 1 == n + 3) hnot).2
          rw [show i + (j + 1) - (cut1_8 n ph + 3) = k + 1 by omega,
            show i + 1 + (j + 1) - (cut1_8 n ph + 3) = k + 2 by omega,
            show i + 2 + (j + 1) - (cut1_8 n ph + 3) = k + 3 by omega,
            show i + 2 + j - (cut1_8 n ph + 3) = k + 2 by omega,
            show i + 1 + j - (cut1_8 n ph + 3) = k + 1 by omega,
            show (i == n + 3) = false by simp; omega,
            show (i + 1 == n + 3) = false by simp; omega,
            show (j == n + 3) = false by simp; omega]
          have hs := check6_shift (uAt u (cut1_8 n ph - (n - 1)) n + s1.1)
            (brVal k false false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) false (j + 1 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) false (j + 1 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 3) (i + 2 == n + 3) (j + 1 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) (i + 2 == n + 3) false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) false false s2.1 s2.2.1 s2.2.2)
          rw [hok] at hs; exact of_decide_eq_true hs
        · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
              uAt (splicePlus8 n ph u s1 s2) R C = uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            by_cases h6 : R + C = cut1_8 n ph + 6
            · rw [if_pos h6, if_neg (by omega), if_neg (by omega)]
              rw [hBR (R - 3) (C - 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
            · rw [if_neg h6]
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [add_sub_add_right_eq_sub, show i + 1 - 3 = (i - 3) + 1 by omega,
            show i + 2 - 3 = (i - 3) + 2 by omega, show j + 1 - 3 = (j - 3) + 1 by omega]
          exact hsix.2 (i - 3) (j - 3) (by omega) (by omega)

lemma splicePlus8_good {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag8 u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    Good (splicePlus8 n ph u s1 s2) :=
  (good_iff_six _).mpr ⟨splicePlus8_good_23 hn hg hgd hs1 hs2, splicePlus8_good_32 hn hg hgd hs1 hs2⟩

lemma unsplicePlus8_mid_RC {n ph : ℕ} (hn : 8 ≤ n) {up : Grid (n + 3)}
    (hgd : globalDiag8 up true ph) {R C : ℕ} (hR : R ≤ n) (hC : C ≤ n)
    (hS1 : cut0_8 ph ≤ R + C) (hS2 : R + C ≤ cut1_8 n ph + 2)
    (hC0 : R + C = cut0_8 ph + 2 → C ≠ 0)
    (hRn : R + C = cut1_8 n ph → R ≠ n)
    (hlt_or_seam : R < C ∨ R ≤ C + 1) :
    uAt (unsplicePlus8 n ph up).1 R C = uAt up R (C + 3) - (uAt up 0 (cut0_8 ph + 3) - uAt up 0 (cut0_8 ph)) := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL0 := diag_const_TL8 hgd (d := cut0_8 ph) (by omega) hd0m
  have hTL3 := diag_const_TL8 hgd (d := cut0_8 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR8 hgd (d := cut1_8 n ph + 3) (by omega) (by omega) (by omega)
  have hBR6 := diag_const_BR8 hgd (d := cut1_8 n ph + 6) (by omega) (by omega) (by omega)
  rw [uAt_unsplicePlus8 up (by omega) (by omega)]
  dsimp only
  by_cases h01 : R + C ≤ cut0_8 ph + 1
  · rw [if_pos h01, hTL0 R C (by omega), hTL3 R (C + 3) (by omega)]; abel
  · by_cases h2 : R + C = cut0_8 ph + 2
    · rw [if_neg h01, if_pos h2]
      by_cases hR0 : R = 0
      · rw [if_pos hR0, hR0, show C + 3 = cut0_8 ph + 5 by omega]
      · rw [if_neg hR0, if_neg (hC0 h2), hTL3 R (C + 3) (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))]; abel
    · by_cases hmid : R + C ≤ cut1_8 n ph - 1
      · rw [if_neg h01, if_neg h2, if_pos hmid]
        by_cases hlt : R < C
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          have hRC1 : R ≤ C + 1 := by rcases hlt_or_seam with h | h; exact absurd h hlt; exact h
          have hsm := seam_eq8 (n := n + 3) (by omega) hgd (R := R + 3) (C := C + 3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
          simp only [show R + 3 - 3 = R by omega, show C + 3 - 3 = C by omega] at hsm
          rw [← hsm]
      · by_cases hd1 : R + C = cut1_8 n ph
        · rw [if_neg h01, if_neg h2, if_neg hmid, if_pos hd1]
          by_cases hCn : C = n
          · rw [if_pos hCn, hCn]
          · rw [if_neg hCn, if_neg (hRn hd1), hBR3 R (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
        · by_cases hd11 : R + C = cut1_8 n ph + 1
          · rw [if_neg h01, if_neg h2, if_neg hmid, if_neg hd1, if_pos hd11]
            rw [hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
          · rw [if_neg h01, if_neg h2, if_neg hmid, if_neg hd1, if_neg hd11]
            rw [hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega))),
              hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
            abel

lemma unsplicePlus8_mid_CR {n ph : ℕ} (hn : 8 ≤ n) {up : Grid (n + 3)}
    (hgd : globalDiag8 up true ph) {R C : ℕ} (hR : R ≤ n) (hC : C ≤ n)
    (hS1 : cut0_8 ph ≤ R + C) (hS2 : R + C ≤ cut1_8 n ph + 2)
    (hR0 : R + C = cut0_8 ph + 2 → R ≠ 0)
    (hCn : R + C = cut1_8 n ph → C ≠ n)
    (hge_or_seam : C ≤ R ∨ C ≤ R + 1) :
    uAt (unsplicePlus8 n ph up).1 R C = uAt up (R + 3) C - (uAt up 0 (cut0_8 ph + 3) - uAt up 0 (cut0_8 ph)) := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL0 := diag_const_TL8 hgd (d := cut0_8 ph) (by omega) hd0m
  have hTL3 := diag_const_TL8 hgd (d := cut0_8 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR8 hgd (d := cut1_8 n ph + 3) (by omega) (by omega) (by omega)
  have hBR6 := diag_const_BR8 hgd (d := cut1_8 n ph + 6) (by omega) (by omega) (by omega)
  rw [uAt_unsplicePlus8 up (by omega) (by omega)]
  dsimp only
  by_cases h01 : R + C ≤ cut0_8 ph + 1
  · rw [if_pos h01, hTL0 R C (by omega), hTL3 (R + 3) C (by omega)]; abel
  · by_cases h2 : R + C = cut0_8 ph + 2
    · rw [if_neg h01, if_pos h2, if_neg (hR0 h2)]
      by_cases hC0 : C = 0
      · rw [if_pos hC0, hC0, show R + 3 = cut0_8 ph + 5 by omega]
      · rw [if_neg hC0, hTL3 (R + 3) C (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))]; abel
    · by_cases hmid : R + C ≤ cut1_8 n ph - 1
      · rw [if_neg h01, if_neg h2, if_pos hmid]
        by_cases hlt : R < C
        · rw [if_pos hlt]
          have hRC2 : C ≤ R + 1 := by rcases hge_or_seam with h | h; omega; exact h
          have hsm := seam_eq8 (n := n + 3) (by omega) hgd (R := R + 3) (C := C + 3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
          simp only [show R + 3 - 3 = R by omega, show C + 3 - 3 = C by omega] at hsm
          rw [hsm]
        · rw [if_neg hlt]
      · by_cases hd1 : R + C = cut1_8 n ph
        · rw [if_neg h01, if_neg h2, if_neg hmid, if_pos hd1, if_neg (hCn hd1)]
          by_cases hRn : R = n
          · rw [if_pos hRn, hRn]
          · rw [if_neg hRn, hBR3 (R + 3) C (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
        · by_cases hd11 : R + C = cut1_8 n ph + 1
          · rw [if_neg h01, if_neg h2, if_neg hmid, if_neg hd1, if_pos hd11]
            rw [hBR3 (R + 3) C (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
          · rw [if_neg h01, if_neg h2, if_neg hmid, if_neg hd1, if_neg hd11]
            rw [hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega))),
              hBR3 (R + 3) C (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
            abel

lemma unsplicePlus8_good {n ph : ℕ} (hn : 8 ≤ n) {up : Grid (n + 3)} (hg : Good up)
    (hgd : globalDiag8 up true ph) :
    Good (unsplicePlus8 n ph up).1 := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL0 := diag_const_TL8 hgd (d := cut0_8 ph) (by omega) hd0m
  have hBR6 := diag_const_BR8 hgd (d := cut1_8 n ph + 6) (by omega) (by omega) (by omega)
  have hsix := (good_iff_six up).mp hg
  set δ1 : Col := uAt up 0 (cut0_8 ph + 3) - uAt up 0 (cut0_8 ph)
  set δ2 : Col := uAt up (cut1_8 n ph + 6 - (n + 3 - 1)) (n + 3) - uAt up (cut1_8 n ph + 3 - (n + 3 - 1)) (n + 3)
  rw [good_iff_six]
  constructor
  · intro i j hi hj
    by_cases h1 : i + j + 3 ≤ cut0_8 ph + 2
    · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
          uAt (unsplicePlus8 n ph up).1 R C = uAt up R C := by
        intro R C hR1 hR2 hC1 hC2
        rw [uAt_unsplicePlus8 up (by omega) (by omega)]; dsimp only
        by_cases hle : R + C ≤ cut0_8 ph + 1
        · rw [if_pos hle]
        · have heq : R + C = cut0_8 ph + 2 := by omega
          rw [if_neg hle, if_pos heq, if_neg (by omega), if_neg (by omega)]
          exact (hTL0 R C (Or.inr (Or.inr ⟨heq, by omega, by omega⟩))).symm
      rw [hv i j (by omega) (by omega) (by omega) (by omega),
        hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      exact hsix.1 i j (by omega) (by omega)
    · by_cases h2 : i + j + 3 ≤ cut1_8 n ph + 2
      · by_cases hside : i ≤ j
        · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
              uAt (unsplicePlus8 n ph up).1 R C = uAt up R (C + 3) - δ1 :=
            fun R C hR1 hR2 hC1 hC2 => unsplicePlus8_mid_RC hn hgd (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega) (by by_cases hlt : R < C; exact Or.inl hlt; right; omega)
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [sub_sub_sub_cancel_right, show j + 1 + 3 = (j + 3) + 1 by omega,
            show j + 2 + 3 = (j + 3) + 2 by omega]
          exact hsix.1 i (j + 3) (by omega) (by omega)
        · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
              uAt (unsplicePlus8 n ph up).1 R C = uAt up (R + 3) C - δ1 :=
            fun R C hR1 hR2 hC1 hC2 => unsplicePlus8_mid_CR hn hgd (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega) (by by_cases hge : C ≤ R; exact Or.inl hge; right; omega)
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega]
          exact hsix.1 (i + 3) j (by omega) (by omega)
      · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
            uAt (unsplicePlus8 n ph up).1 R C = uAt up (R + 3) (C + 3) - δ1 - δ2 := by
          intro R C hR1 hR2 hC1 hC2
          rw [uAt_unsplicePlus8 up (by omega) (by omega)]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          by_cases hd1 : R + C = cut1_8 n ph
          · rw [if_pos hd1, if_neg (by omega), if_neg (by omega),
              hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
            dsimp only [δ1, δ2]; abel
          · by_cases hd11 : R + C = cut1_8 n ph + 1
            · rw [if_neg hd1, if_pos hd11,
                hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
              dsimp only [δ1, δ2]; abel
            · rw [if_neg hd1, if_neg hd11]
        rw [hv i j (by omega) (by omega) (by omega) (by omega),
          hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
        simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega,
          show j + 1 + 3 = (j + 3) + 1 by omega, show j + 2 + 3 = (j + 3) + 2 by omega]
        exact hsix.1 (i + 3) (j + 3) (by omega) (by omega)
  · intro i j hi hj
    by_cases h1 : i + j + 3 ≤ cut0_8 ph + 2
    · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
          uAt (unsplicePlus8 n ph up).1 R C = uAt up R C := by
        intro R C hR1 hR2 hC1 hC2
        rw [uAt_unsplicePlus8 up (by omega) (by omega)]; dsimp only
        by_cases hle : R + C ≤ cut0_8 ph + 1
        · rw [if_pos hle]
        · have heq : R + C = cut0_8 ph + 2 := by omega
          rw [if_neg hle, if_pos heq, if_neg (by omega), if_neg (by omega)]
          exact (hTL0 R C (Or.inr (Or.inr ⟨heq, by omega, by omega⟩))).symm
      rw [hv i j (by omega) (by omega) (by omega) (by omega),
        hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      exact hsix.2 i j (by omega) (by omega)
    · by_cases h2 : i + j + 3 ≤ cut1_8 n ph + 2
      · by_cases hside : i + 1 ≤ j
        · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
              uAt (unsplicePlus8 n ph up).1 R C = uAt up R (C + 3) - δ1 :=
            fun R C hR1 hR2 hC1 hC2 => unsplicePlus8_mid_RC hn hgd (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega) (by by_cases hlt : R < C; exact Or.inl hlt; right; omega)
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [sub_sub_sub_cancel_right, show j + 1 + 3 = (j + 3) + 1 by omega]
          exact hsix.2 i (j + 3) (by omega) (by omega)
        · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
              uAt (unsplicePlus8 n ph up).1 R C = uAt up (R + 3) C - δ1 :=
            fun R C hR1 hR2 hC1 hC2 => unsplicePlus8_mid_CR hn hgd (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega) (by by_cases hge : C ≤ R; exact Or.inl hge; right; omega)
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega,
            show i + 2 + 3 = (i + 3) + 2 by omega]
          exact hsix.2 (i + 3) j (by omega) (by omega)
      · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
            uAt (unsplicePlus8 n ph up).1 R C = uAt up (R + 3) (C + 3) - δ1 - δ2 := by
          intro R C hR1 hR2 hC1 hC2
          rw [uAt_unsplicePlus8 up (by omega) (by omega)]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          by_cases hd1 : R + C = cut1_8 n ph
          · rw [if_pos hd1, if_neg (by omega), if_neg (by omega),
              hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
            dsimp only [δ1, δ2]; abel
          · by_cases hd11 : R + C = cut1_8 n ph + 1
            · rw [if_neg hd1, if_pos hd11,
                hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
              dsimp only [δ1, δ2]; abel
            · rw [if_neg hd1, if_neg hd11]
        rw [hv i j (by omega) (by omega) (by omega) (by omega),
          hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
        simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega,
          show i + 2 + 3 = (i + 3) + 2 by omega, show j + 1 + 3 = (j + 3) + 1 by omega]
        exact hsix.2 (i + 3) (j + 3) (by omega) (by omega)

lemma unsplicePlus8_steps_mem {n ph : ℕ} (hn : 8 ≤ n) {up : Grid (n + 3)} (hg : Good up)
    (hgd : globalDiag8 up true ph) :
    (unsplicePlus8 n ph up).2.1 ∈ TLSteps ∧ (unsplicePlus8 n ph up).2.2 ∈ BRSteps := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL0 := diag_const_TL8 hgd (d := cut0_8 ph) (by omega) hd0m
  have hTL3 := diag_const_TL8 hgd (d := cut0_8 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR8 hgd (d := cut1_8 n ph + 3) (by omega) (by omega) (by omega)
  have hBR6 := diag_const_BR8 hgd (d := cut1_8 n ph + 6) (by omega) (by omega) (by omega)
  have hsix := (good_iff_six up).mp hg
  set d0 := cut0_8 ph
  set d1 := cut1_8 n ph
  set C0 := uAt up 0 d0
  set δ1 := uAt up 0 (d0 + 3) - C0
  set a1 := uAt up 0 (d0 + 2) - C0
  set b1 := uAt up (d0 + 2) 0 - C0
  set C1' := uAt up (d1 + 3 - (n + 3 - 1)) (n + 3)
  set δ2 := uAt up (d1 + 6 - (n + 3 - 1)) (n + 3) - C1'
  set r2 := uAt up (d1 + 6 - (n + 3)) (n + 3) - C1'
  set b2 := uAt up (n + 3) (d1 + 6 - (n + 3)) - C1'
  have hup_tl : ∀ R C, d0 ≤ R + C → R + C ≤ d0 + 5 → (R + C = d0 + 5 → 1 ≤ R ∧ 1 ≤ C) →
      uAt up R C = C0 + tlVal (R + C - d0) (R == 0) (C == 0) δ1 a1 b1 := by
    intro R C h1 h2 h5
    dsimp only [tlVal]
    by_cases hle : R + C ≤ d0 + 1
    · simp only [show R + C - d0 ≤ 1 by omega, ↓reduceIte, add_zero]; exact hTL0 R C (by omega)
    · by_cases he2 : R + C = d0 + 2
      · rw [show R + C - d0 = 2 by omega]; simp only [show ¬(2 ≤ 1) by decide, ↓reduceIte]
        by_cases hR0 : R = 0
        · rw [if_pos (by simp [hR0]), hR0, show C = d0 + 2 by omega]; dsimp only [a1]; abel
        · by_cases hC0 : C = 0
          · rw [if_neg (by simp [hR0]), if_pos (by simp [hC0]), hC0, show R = d0 + 2 by omega]; dsimp only [b1]; abel
          · rw [if_neg (by simp [hR0]), if_neg (by simp [hC0]), add_zero]
            exact hTL0 R C (Or.inr (Or.inr ⟨he2, by omega, by omega⟩))
      · simp only [show ¬(R + C - d0 ≤ 1) by omega, show ¬(R + C - d0 = 2) by omega, ↓reduceIte]
        have h3 : uAt up R C = uAt up 0 (d0 + 3) := by
          apply hTL3 R C
          by_cases h5' : R + C = d0 + 5
          · have ⟨hRp, hCp⟩ := h5 h5'; exact Or.inr (Or.inr ⟨by omega, hRp, hCp⟩)
          · omega
        rw [h3]; dsimp only [δ1]; abel
  have hup_br : ∀ R C, R ≤ n + 3 → C ≤ n + 3 → d1 + 3 ≤ R + C → R + C ≤ d1 + 8 →
      (R + C = d1 + 3 → R < n + 3 ∧ C < n + 3) →
      uAt up R C = C1' + brVal (R + C - (d1 + 3)) (R == n + 3) (C == n + 3) δ2 r2 b2 := by
    intro R C hRm hCm h1 h2 h3
    dsimp only [brVal]
    by_cases hle : R + C ≤ d1 + 5
    · simp only [show R + C - (d1 + 3) ≤ 2 by omega, ↓reduceIte, add_zero]
      apply hBR3 R C hRm hCm
      by_cases h3' : R + C = d1 + 3
      · have ⟨ha, hb⟩ := h3 h3'; exact Or.inl ⟨h3', ha, hb⟩
      · omega
    · by_cases he6 : R + C = d1 + 6
      · rw [show R + C - (d1 + 3) = 3 by omega]; simp only [show ¬(3 ≤ 2) by decide, ↓reduceIte]
        by_cases hCtop : C = n + 3
        · rw [if_pos (by simp [hCtop]), hCtop, show R = d1 + 6 - (n + 3) by omega]; dsimp only [r2]; abel
        · by_cases hRtop : R = n + 3
          · rw [if_neg (by simp [hCtop]), if_pos (by simp [hRtop]), hRtop, show C = d1 + 6 - (n + 3) by omega]
            dsimp only [b2]; abel
          · rw [if_neg (by simp [hCtop]), if_neg (by simp [hRtop])]
            rw [hBR6 R C hRm hCm (Or.inl ⟨he6, by omega, by omega⟩)]; dsimp only [δ2]; abel
      · simp only [show ¬(R + C - (d1 + 3) ≤ 2) by omega, show ¬(R + C - (d1 + 3) = 3) by omega, ↓reduceIte]
        rw [hBR6 R C hRm hCm (by omega)]; dsimp only [δ2]; abel
  have mk23_tl : ∀ i j, i + 1 ≤ n + 3 → j + 2 ≤ n + 3 → d0 ≤ i + j → i + j ≤ d0 + 2 →
      check6 (tlVal (i + j - d0) (i == 0) (j == 0) δ1 a1 b1)
             (tlVal (i + (j + 1) - d0) (i == 0) (j + 1 == 0) δ1 a1 b1)
             (tlVal (i + (j + 2) - d0) (i == 0) (j + 2 == 0) δ1 a1 b1)
             (tlVal (i + 1 + (j + 2) - d0) (i + 1 == 0) (j + 2 == 0) δ1 a1 b1)
             (tlVal (i + 1 + (j + 1) - d0) (i + 1 == 0) (j + 1 == 0) δ1 a1 b1)
             (tlVal (i + 1 + j - d0) (i + 1 == 0) (j == 0) δ1 a1 b1) = true := by
    intro i j hi hj h1 h2
    rw [← check6_shift C0]
    have h := decide_eq_true (hsix.1 i j hi hj)
    rw [hup_tl i j (by omega) (by omega) (fun _ => by omega),
      hup_tl i (j + 1) (by omega) (by omega) (fun _ => by omega),
      hup_tl i (j + 2) (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 1) (j + 2) (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 1) (j + 1) (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 1) j (by omega) (by omega) (fun _ => by omega)] at h
    exact h
  have mk32_tl : ∀ i j, i + 2 ≤ n + 3 → j + 1 ≤ n + 3 → d0 ≤ i + j → i + j ≤ d0 + 2 →
      check6 (tlVal (i + j - d0) (i == 0) (j == 0) δ1 a1 b1)
             (tlVal (i + (j + 1) - d0) (i == 0) (j + 1 == 0) δ1 a1 b1)
             (tlVal (i + 1 + (j + 1) - d0) (i + 1 == 0) (j + 1 == 0) δ1 a1 b1)
             (tlVal (i + 2 + (j + 1) - d0) (i + 2 == 0) (j + 1 == 0) δ1 a1 b1)
             (tlVal (i + 2 + j - d0) (i + 2 == 0) (j == 0) δ1 a1 b1)
             (tlVal (i + 1 + j - d0) (i + 1 == 0) (j == 0) δ1 a1 b1) = true := by
    intro i j hi hj h1 h2
    rw [← check6_shift C0]
    have h := decide_eq_true (hsix.2 i j hi hj)
    rw [hup_tl i j (by omega) (by omega) (fun _ => by omega),
      hup_tl i (j + 1) (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 1) (j + 1) (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 2) (j + 1) (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 2) j (by omega) (by omega) (fun _ => by omega),
      hup_tl (i + 1) j (by omega) (by omega) (fun _ => by omega)] at h
    exact h
  have mk23_br : ∀ i j, i + 1 ≤ n + 3 → j + 2 ≤ n + 3 → d1 + 3 ≤ i + j → i + j ≤ d1 + 5 →
      check6 (brVal (i + j - (d1 + 3)) (i == n + 3) (j == n + 3) δ2 r2 b2)
             (brVal (i + (j + 1) - (d1 + 3)) (i == n + 3) (j + 1 == n + 3) δ2 r2 b2)
             (brVal (i + (j + 2) - (d1 + 3)) (i == n + 3) (j + 2 == n + 3) δ2 r2 b2)
             (brVal (i + 1 + (j + 2) - (d1 + 3)) (i + 1 == n + 3) (j + 2 == n + 3) δ2 r2 b2)
             (brVal (i + 1 + (j + 1) - (d1 + 3)) (i + 1 == n + 3) (j + 1 == n + 3) δ2 r2 b2)
             (brVal (i + 1 + j - (d1 + 3)) (i + 1 == n + 3) (j == n + 3) δ2 r2 b2) = true := by
    intro i j hi hj h1 h2
    rw [← check6_shift C1']
    have h := decide_eq_true (hsix.1 i j hi hj)
    rw [hup_br i j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br i (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br i (j + 2) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 1) j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)] at h
    exact h
  have mk32_br : ∀ i j, i + 2 ≤ n + 3 → j + 1 ≤ n + 3 → d1 + 3 ≤ i + j → i + j ≤ d1 + 5 →
      check6 (brVal (i + j - (d1 + 3)) (i == n + 3) (j == n + 3) δ2 r2 b2)
             (brVal (i + (j + 1) - (d1 + 3)) (i == n + 3) (j + 1 == n + 3) δ2 r2 b2)
             (brVal (i + 1 + (j + 1) - (d1 + 3)) (i + 1 == n + 3) (j + 1 == n + 3) δ2 r2 b2)
             (brVal (i + 2 + (j + 1) - (d1 + 3)) (i + 2 == n + 3) (j + 1 == n + 3) δ2 r2 b2)
             (brVal (i + 2 + j - (d1 + 3)) (i + 2 == n + 3) (j == n + 3) δ2 r2 b2)
             (brVal (i + 1 + j - (d1 + 3)) (i + 1 == n + 3) (j == n + 3) δ2 r2 b2) = true := by
    intro i j hi hj h1 h2
    rw [← check6_shift C1']
    have h := decide_eq_true (hsix.2 i j hi hj)
    rw [hup_br i j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br i (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 2) j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
      hup_br (i + 1) j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)] at h
    exact h
  have hbeq_f : ∀ a b : ℕ, a ≠ b → (a == b) = false := fun _ _ h => beq_false_of_ne h
  have hbeq_t : ∀ a b : ℕ, a = b → (a == b) = true := fun _ _ h => beq_iff_eq.mpr h
  have tl_le1 : ∀ k r0 c0, k ≤ 1 → tlVal k r0 c0 δ1 a1 b1 = 0 := fun k r0 c0 hk => by simp [tlVal, hk]
  have tl_ge3 : ∀ k r0 c0, 3 ≤ k → tlVal k r0 c0 δ1 a1 b1 = δ1 := fun k r0 c0 hk => by
    unfold tlVal; rw [if_neg (by omega), if_neg (by omega)]
  have tl_2 : ∀ k r0 c0, k = 2 → tlVal k r0 c0 δ1 a1 b1 = (if r0 then a1 else if c0 then b1 else 0) :=
    fun k r0 c0 hk => by subst hk; rfl
  have br_le2 : ∀ k rm cm, k ≤ 2 → brVal k rm cm δ2 r2 b2 = 0 := fun k rm cm hk => by simp [brVal, hk]
  have br_ge4 : ∀ k rm cm, 4 ≤ k → brVal k rm cm δ2 r2 b2 = δ2 := fun k rm cm hk => by
    unfold brVal; rw [if_neg (by omega), if_neg (by omega)]
  have br_3 : ∀ k rm cm, k = 3 → brVal k rm cm δ2 r2 b2 = (if cm then r2 else if rm then b2 else δ2) :=
    fun k rm cm hk => by subst hk; rfl
  constructor
  · change (δ1, a1, b1) ∈ TLSteps
    rw [mem_TLSteps_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := mk23_tl 1 (d0 + 1) (by omega) (by omega) (by omega) (by omega)
      rw [tl_2 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        hbeq_f 1 0 (by omega), hbeq_f (d0 + 1) 0 (by omega)] at h
      exact h
    · have h := mk23_tl 0 d0 (by omega) (by omega) (by omega) (by omega)
      rw [tl_le1 _ _ _ (by omega), tl_le1 _ _ _ (by omega), tl_2 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_2 _ _ _ (by omega), tl_le1 _ _ _ (by omega),
        hbeq_t 0 0 rfl, hbeq_f (0 + 1) 0 (by omega), hbeq_f (d0 + 1) 0 (by omega)] at h
      exact h
    · have h := mk32_tl d0 0 (by omega) (by omega) (by omega) (by omega)
      rw [tl_le1 _ _ _ (by omega), tl_le1 _ _ _ (by omega), tl_2 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_2 _ _ _ (by omega), tl_le1 _ _ _ (by omega),
        hbeq_t 0 0 rfl, hbeq_f (d0 + 1) 0 (by omega), hbeq_f (d0 + 2) 0 (by omega),
        hbeq_f (0 + 1) 0 (by omega)] at h
      exact h
    · have h := mk23_tl 0 (d0 + 1) (by omega) (by omega) (by omega) (by omega)
      rw [tl_le1 _ _ _ (by omega), tl_2 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_2 _ _ _ (by omega),
        hbeq_t 0 0 rfl, hbeq_f (0 + 1) 0 (by omega), hbeq_f (d0 + 1) 0 (by omega)] at h
      exact h
    · have h := mk32_tl (d0 + 1) 0 (by omega) (by omega) (by omega) (by omega)
      rw [tl_le1 _ _ _ (by omega), tl_2 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_2 _ _ _ (by omega),
        hbeq_t 0 0 rfl, hbeq_f (d0 + 1) 0 (by omega), hbeq_f (d0 + 1 + 1) 0 (by omega),
        hbeq_f (0 + 1) 0 (by omega)] at h
      exact h
    · have h := mk23_tl 0 (d0 + 2) (by omega) (by omega) (by omega) (by omega)
      rw [tl_2 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        hbeq_t 0 0 rfl] at h
      exact h
    · have h := mk32_tl (d0 + 2) 0 (by omega) (by omega) (by omega) (by omega)
      rw [tl_2 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega), tl_ge3 _ _ _ (by omega),
        hbeq_t 0 0 rfl, hbeq_f (d0 + 2) 0 (by omega)] at h
      exact h
  · change (δ2, r2, b2) ∈ BRSteps
    rw [mem_BRSteps_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := mk23_br n (d1 + 3 - n) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        br_3 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        hbeq_f (n + 1) (n + 3) (by omega), hbeq_f (d1 + 3 - n + 2) (n + 3) (by omega)] at h
      exact h
    · have h := mk32_br (n + 1) (d1 + 3 - (n + 1)) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        br_3 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        hbeq_t (n + 1 + 2) (n + 3) (by omega), hbeq_f (d1 + 3 - (n + 1) + 1) (n + 3) (by omega)] at h
      exact h
    · have h := mk23_br (d1 + 3 - (n + 1)) (n + 1) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        br_3 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        hbeq_t (n + 1 + 2) (n + 3) (by omega)] at h
      exact h
    · have h := mk23_br (d1 + 4 - (n + 1)) (n + 1) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_3 _ _ _ (by omega),
        br_ge4 _ _ _ (by omega), br_3 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        hbeq_t (n + 1 + 2) (n + 3) (by omega), hbeq_f (d1 + 4 - (n + 1) + 1) (n + 3) (by omega),
        hbeq_f (n + 1 + 1) (n + 3) (by omega)] at h
      exact h
    · have h := mk32_br (n + 1) (d1 + 4 - (n + 1)) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_le2 _ _ _ (by omega), br_3 _ _ _ (by omega),
        br_ge4 _ _ _ (by omega), br_3 _ _ _ (by omega), br_le2 _ _ _ (by omega),
        hbeq_t (n + 1 + 2) (n + 3) (by omega), hbeq_f (n + 1 + 1) (n + 3) (by omega),
        hbeq_f (d1 + 4 - (n + 1) + 1) (n + 3) (by omega), hbeq_f (d1 + 4 - (n + 1)) (n + 3) (by omega)] at h
      exact h
    · have h := mk32_br (d1 + 5 - (n + 2)) (n + 2) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_3 _ _ _ (by omega), br_ge4 _ _ _ (by omega),
        br_ge4 _ _ _ (by omega), br_ge4 _ _ _ (by omega), br_3 _ _ _ (by omega),
        hbeq_t (n + 2 + 1) (n + 3) (by omega), hbeq_f (d1 + 5 - (n + 2) + 1) (n + 3) (by omega),
        hbeq_f (n + 2) (n + 3) (by omega)] at h
      exact h
    · have h := mk23_br (n + 2) (d1 + 5 - (n + 2)) (by omega) (by omega) (by omega) (by omega)
      rw [br_le2 _ _ _ (by omega), br_3 _ _ _ (by omega), br_ge4 _ _ _ (by omega),
        br_ge4 _ _ _ (by omega), br_ge4 _ _ _ (by omega), br_3 _ _ _ (by omega),
        hbeq_t (n + 2 + 1) (n + 3) (by omega), hbeq_f (n + 2) (n + 3) (by omega),
        hbeq_f (d1 + 5 - (n + 2) + 1) (n + 3) (by omega), hbeq_f (d1 + 5 - (n + 2)) (n + 3) (by omega)] at h
      exact h

lemma unsplice8_splice8 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph)
    (s1 s2 : Col × Col × Col) :
    unsplicePlus8 n ph (splicePlus8 n ph u s1 s2) = (u, s1, s2) := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL := diag_const_TL8 hgd (d := cut0_8 ph) (by omega) hd0m
  have hBR := diag_const_BR8 hgd (d := cut1_8 n ph) (by omega) (by omega) hd1m
  set up := splicePlus8 n ph u s1 s2
  have hC0 : uAt up 0 (cut0_8 ph) = uAt u 0 (cut0_8 ph) := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_pos (by omega)]
  have hC0' : uAt up 0 (cut0_8 ph + 3) = uAt u 0 (cut0_8 ph) + s1.1 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have ha1 : uAt up 0 (cut0_8 ph + 2) = uAt u 0 (cut0_8 ph) + s1.2.1 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]
  have hb1 : uAt up (cut0_8 ph + 2) 0 = uAt u 0 (cut0_8 ph) + s1.2.2 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]
  have hC1' : uAt up (cut1_8 n ph + 3 - (n + 3 - 1)) (n + 3) = uAt u (cut1_8 n ph - (n - 1)) n + s1.1 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hC1'' : uAt up (cut1_8 n ph + 6 - (n + 3 - 1)) (n + 3) = uAt u (cut1_8 n ph - (n - 1)) n + s1.1 + s2.1 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show cut1_8 n ph + 6 - (n + 3 - 1) - 3 = cut1_8 n ph - (n - 1) by omega, show n + 3 - 3 = n by omega]
  have hr2 : uAt up (cut1_8 n ph + 6 - (n + 3)) (n + 3) = uAt u (cut1_8 n ph - (n - 1)) n + s1.1 + s2.2.1 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_pos rfl]
  have hb2 : uAt up (n + 3) (cut1_8 n ph + 6 - (n + 3)) = uAt u (cut1_8 n ph - (n - 1)) n + s1.1 + s2.2.2 := by
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_neg (by omega), if_pos rfl]
  have hδ1 : uAt up 0 (cut0_8 ph + 3) - uAt up 0 (cut0_8 ph) = s1.1 := by rw [hC0', hC0]; abel
  have hδ2 : uAt up (cut1_8 n ph + 6 - (n + 3 - 1)) (n + 3) - uAt up (cut1_8 n ph + 3 - (n + 3 - 1)) (n + 3) = s2.1 := by
    rw [hC1'', hC1']; abel
  have hs1_eq : (unsplicePlus8 n ph up).2.1 = s1 := by
    rcases s1 with ⟨d, a, b⟩; dsimp only [unsplicePlus8]; simp only [Prod.mk.injEq]
    exact ⟨by rw [hC0', hC0]; abel, by rw [ha1, hC0]; abel, by rw [hb1, hC0]; abel⟩
  have hs2_eq : (unsplicePlus8 n ph up).2.2 = s2 := by
    rcases s2 with ⟨d, r, b⟩; dsimp only [unsplicePlus8]; simp only [Prod.mk.injEq]
    exact ⟨by rw [hC1'', hC1']; abel, by rw [hr2, hC1']; abel, by rw [hb2, hC1']; abel⟩
  have hu_eq : (unsplicePlus8 n ph up).1 = u := by
    funext R C
    have h1 := uAt_unsplicePlus8 (ph := ph) up (R := R.val) (C := C.val) R.isLt C.isLt
    rw [uAt_of_lt _ R.isLt C.isLt] at h1; rw [h1]; dsimp only
    rw [hδ1, hδ2, hC0, hC1']
    rw [← uAt_of_lt u R.isLt C.isLt]
    by_cases h01 : R.val + C.val ≤ cut0_8 ph + 1
    · rw [if_pos h01, uAt_splicePlus8 u s1 s2 (by omega) (by omega), if_pos h01]
    · by_cases h2 : R.val + C.val = cut0_8 ph + 2
      · rw [if_neg h01, if_pos h2]
        by_cases hR0 : R.val = 0
        · rw [if_pos hR0, uAt_splicePlus8 u s1 s2 (by omega) (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl,
            hR0, show C.val = cut0_8 ph + 2 by omega]; abel
        · by_cases hC0' : C.val = 0
          · rw [if_neg hR0, if_pos hC0', uAt_splicePlus8 u s1 s2 (by omega) (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
              if_neg (by omega), if_pos rfl, hC0', show R.val = cut0_8 ph + 2 by omega]; abel
          · rw [if_neg hR0, if_neg hC0']
            exact (hTL R.val C.val (Or.inr (Or.inr ⟨h2, by omega, by omega⟩))).symm
      · by_cases hmid : R.val + C.val ≤ cut1_8 n ph - 1
        · rw [if_neg h01, if_neg h2, if_pos hmid]
          by_cases hlt : R.val < C.val
          · rw [if_pos hlt, uAt_splicePlus8 u s1 s2 (by omega) (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos (by omega), if_pos (by omega), show C.val + 3 - 3 = C.val by omega]; abel
          · rw [if_neg hlt, uAt_splicePlus8 u s1 s2 (by omega) (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos (by omega), if_neg (by omega), show R.val + 3 - 3 = R.val by omega]; abel
        · by_cases hd1 : R.val + C.val = cut1_8 n ph
          · rw [if_neg h01, if_neg h2, if_neg hmid, if_pos hd1]
            by_cases hCn : C.val = n
            · rw [if_pos hCn, uAt_splicePlus8 u s1 s2 (by omega) (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_pos (by omega), if_pos rfl, hCn]; abel
            · by_cases hRn : R.val = n
              · rw [if_neg hCn, if_pos hRn, uAt_splicePlus8 u s1 s2 (by omega) (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl, hRn]; abel
              · rw [if_neg hCn, if_neg hRn, hBR R.val C.val (by omega) (by omega) (Or.inl ⟨hd1, by omega, by omega⟩)]; abel
          · by_cases hd11 : R.val + C.val = cut1_8 n ph + 1
            · rw [if_neg h01, if_neg h2, if_neg hmid, if_neg hd1, if_pos hd11,
                hBR R.val C.val (by omega) (by omega) (Or.inr (Or.inl hd11))]; abel
            · rw [if_neg h01, if_neg h2, if_neg hmid, if_neg hd1, if_neg hd11,
                uAt_splicePlus8 u s1 s2 (by omega) (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                show R.val + 3 - 3 = R.val by omega, show C.val + 3 - 3 = C.val by omega]; abel
  exact Prod.ext hu_eq (Prod.ext hs1_eq hs2_eq)

lemma splice8_unsplice8 {n ph : ℕ} (hn : 8 ≤ n) {up : Grid (n + 3)} (hgd : globalDiag8 up true ph) :
    let res := unsplicePlus8 n ph up
    splicePlus8 n ph res.1 res.2.1 res.2.2 = up := by
  have ⟨hd0b, hd0m⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_8_spec hn hgd.1
  have hTL0 := diag_const_TL8 hgd (d := cut0_8 ph) (by omega) hd0m
  have hTL3 := diag_const_TL8 hgd (d := cut0_8 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR8 hgd (d := cut1_8 n ph + 3) (by omega) (by omega) (by omega)
  have hBR6 := diag_const_BR8 hgd (d := cut1_8 n ph + 6) (by omega) (by omega) (by omega)
  dsimp only
  set u := (unsplicePlus8 n ph up).1
  set s1 := (unsplicePlus8 n ph up).2.1
  set s2 := (unsplicePlus8 n ph up).2.2
  have huC0 : uAt u 0 (cut0_8 ph) = uAt up 0 (cut0_8 ph) := by
    rw [uAt_unsplicePlus8 up (by omega) (by omega), if_pos (by omega)]
  have huC1 : uAt u (cut1_8 n ph - (n - 1)) n =
      uAt up (cut1_8 n ph + 3 - (n + 3 - 1)) (n + 3) - s1.1 := by
    rw [uAt_unsplicePlus8 up (by omega) (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rfl
  funext R C
  have h1 := uAt_splicePlus8 (ph := ph) u s1 s2 (R := R.val) (C := C.val) R.isLt C.isLt
  rw [uAt_of_lt _ R.isLt C.isLt] at h1; rw [h1]; dsimp only
  rw [huC0, huC1, ← uAt_of_lt up R.isLt C.isLt]
  by_cases h01 : R.val + C.val ≤ cut0_8 ph + 1
  · rw [if_pos h01, uAt_unsplicePlus8 up (by omega) (by omega), if_pos h01]
  · by_cases h2 : R.val + C.val = cut0_8 ph + 2
    · rw [if_neg h01, if_pos h2]
      by_cases hR0 : R.val = 0
      · rw [if_pos hR0, hR0, show C.val = cut0_8 ph + 2 by omega]; dsimp only [s1, unsplicePlus8]; abel
      · by_cases hC0 : C.val = 0
        · rw [if_neg hR0, if_pos hC0, hC0, show R.val = cut0_8 ph + 2 by omega]; dsimp only [s1, unsplicePlus8]; abel
        · rw [if_neg hR0, if_neg hC0]
          exact (hTL0 R.val C.val (Or.inr (Or.inr ⟨h2, by omega, by omega⟩))).symm
    · by_cases h34 : R.val + C.val ≤ cut0_8 ph + 4
      · rw [if_neg h01, if_neg h2, if_pos h34, hTL3 R.val C.val (by omega)]; dsimp only [s1, unsplicePlus8]; abel
      · by_cases h5 : R.val + C.val = cut0_8 ph + 5
        · rw [if_neg h01, if_neg h2, if_neg h34, if_pos h5]
          by_cases hR0 : R.val = 0
          · rw [if_pos hR0, uAt_unsplicePlus8 up (by omega) (by omega),
              if_neg (by omega), if_pos (by omega), if_pos rfl, hR0, show C.val = cut0_8 ph + 5 by omega]
            dsimp only [s1, unsplicePlus8]; abel
          · by_cases hC0 : C.val = 0
            · rw [if_neg hR0, if_pos hC0, uAt_unsplicePlus8 up (by omega) (by omega),
                if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl,
                hC0, show R.val = cut0_8 ph + 5 by omega]
              dsimp only [s1, unsplicePlus8]; abel
            · rw [if_neg hR0, if_neg hC0, hTL3 R.val C.val (Or.inr (Or.inr ⟨h5, by omega, by omega⟩))]
              dsimp only [s1, unsplicePlus8]; abel
        · by_cases hmid : R.val + C.val ≤ cut1_8 n ph + 2
          · rw [if_neg h01, if_neg h2, if_neg h34, if_neg h5, if_pos hmid]
            by_cases hlt : R.val < C.val
            · rw [if_pos hlt, uAt_unsplicePlus8 up (by omega) (by omega),
                if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              by_cases hlt2 : R.val < C.val - 3
              · rw [if_pos hlt2, show C.val - 3 + 3 = C.val by omega]
                dsimp only [s1, unsplicePlus8]; abel
              · rw [if_neg hlt2]
                have hsm := seam_eq8 (n := n + 3) (by omega) hgd (R := R.val + 3) (C := C.val)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
                rw [show R.val + 3 - 3 = R.val by omega] at hsm
                rw [hsm]; dsimp only [s1, unsplicePlus8]; abel
            · rw [if_neg hlt, uAt_unsplicePlus8 up (by omega) (by omega),
                if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              by_cases hlt2 : R.val - 3 < C.val
              · rw [if_pos hlt2]
                have hph := hgd.1
                have hsm := seam_eq8 (n := n + 3) (by omega) hgd (R := R.val) (C := C.val + 3)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (fun _ => ⟨by omega, by omega⟩)
                  (fun hm => by
                    by_cases hR3 : R.val = 3
                    · exfalso; have : C.val = 3 := by omega
                      have : cut0_8 ph = 0 := by omega
                      omega
                    · exact ⟨by omega, by omega⟩)
                rw [show C.val + 3 - 3 = C.val by omega] at hsm
                rw [← hsm]; dsimp only [s1, unsplicePlus8]; abel
              · rw [if_neg hlt2, show R.val - 3 + 3 = R.val by omega]
                dsimp only [s1, unsplicePlus8]; abel
          · by_cases h3 : R.val + C.val = cut1_8 n ph + 3
            · rw [if_neg h01, if_neg h2, if_neg h34, if_neg h5, if_neg hmid, if_pos h3]
              by_cases hCm : C.val = n + 3
              · rw [if_pos hCm, uAt_unsplicePlus8 up (by omega) (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl, hCm]
                dsimp only [s1, unsplicePlus8]; abel
              · by_cases hRm : R.val = n + 3
                · rw [if_neg hCm, if_pos hRm, uAt_unsplicePlus8 up (by omega) (by omega),
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    if_neg (by omega), if_pos rfl, hRm]
                  dsimp only [s1, unsplicePlus8]; abel
                · rw [if_neg hCm, if_neg hRm,
                    hBR3 R.val C.val (by omega) (by omega) (Or.inl ⟨h3, by omega, by omega⟩)]
                  abel
            · by_cases h45 : R.val + C.val ≤ cut1_8 n ph + 5
              · rw [if_neg h01, if_neg h2, if_neg h34, if_neg h5, if_neg hmid, if_neg h3, if_pos h45,
                  hBR3 R.val C.val (by omega) (by omega) (by omega)]; abel
              · by_cases h6 : R.val + C.val = cut1_8 n ph + 6
                · rw [if_neg h01, if_neg h2, if_neg h34, if_neg h5, if_neg hmid, if_neg h3, if_neg h45, if_pos h6]
                  by_cases hCm : C.val = n + 3
                  · rw [if_pos hCm, hCm, show R.val = cut1_8 n ph + 6 - (n + 3) by omega]
                    dsimp only [s1, s2, unsplicePlus8]; abel
                  · by_cases hRm : R.val = n + 3
                    · rw [if_neg hCm, if_pos hRm, hRm, show C.val = cut1_8 n ph + 6 - (n + 3) by omega]
                      dsimp only [s1, s2, unsplicePlus8]; abel
                    · rw [if_neg hCm, if_neg hRm,
                        hBR6 R.val C.val (by omega) (by omega) (Or.inl ⟨h6, by omega, by omega⟩)]
                      dsimp only [s1, s2, unsplicePlus8]; abel
                · rw [if_neg h01, if_neg h2, if_neg h34, if_neg h5, if_neg hmid, if_neg h3, if_neg h45, if_neg h6,
                    uAt_unsplicePlus8 up (by omega) (by omega),
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                  by_cases h7 : R.val + C.val = cut1_8 n ph + 7
                  · rw [if_pos (by omega), hBR6 R.val C.val (by omega) (by omega) (Or.inr (Or.inl h7))]
                    dsimp only [s1, s2, unsplicePlus8]; abel
                  · rw [if_neg (by omega),
                      show R.val - 3 + 3 = R.val by omega, show C.val - 3 + 3 = C.val by omega]
                    dsimp only [s1, s2, unsplicePlus8]; abel

lemma splicePlus8_zero {n ph : ℕ} (hph : ph < 3) (u : Grid n) (s1 s2 : Col × Col × Col) :
    splicePlus8 n ph u s1 s2 0 0 = u 0 0 := by
  have ⟨_, _⟩ := cut0_8_spec hph
  have h := uAt_splicePlus8 (ph := ph) u s1 s2 (R := 0) (C := 0) (by omega) (by omega)
  simp only [uAt, zero_add, show 0 < n + 4 by omega, show 0 < n + 1 by omega,
    show 0 ≤ cut0_8 ph + 1 by omega, and_self, ↓reduceDIte, ↓reduceIte] at h
  exact h

lemma unsplicePlus8_zero {n ph : ℕ} (hph : ph < 3) (up : Grid (n + 3)) :
    (unsplicePlus8 n ph up).1 0 0 = up 0 0 := by
  have ⟨_, _⟩ := cut0_8_spec hph
  have h := uAt_unsplicePlus8 (ph := ph) up (R := 0) (C := 0) (by omega) (by omega)
  simp only [uAt, zero_add, show 0 < n + 4 by omega, show 0 < n + 1 by omega,
    show 0 ≤ cut0_8 ph + 1 by omega, and_self, ↓reduceDIte, ↓reduceIte] at h
  exact h

lemma splicePlus8_globalDiag8 {n ph : ℕ} (hn : 8 ≤ n)
    (h88 : ∀ {m : ℕ} {v : Grid m}, Good v → ∀ r c, r + 8 ≤ m → c + 8 ≤ m → subgrid v r c 8 8 ∈ F88_real)
    {u : Grid n} (hg : Good u) (hgd : globalDiag8 u true ph)
    {s1 s2 : Col × Col × Col} (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    globalDiag8 (splicePlus8 n ph u s1 s2) true ph := by
  have hg' := splicePlus8_good hn hg hgd hs1 hs2
  obtain ⟨s', ph', hgd', _⟩ := exists_unique_globalDiag8 (by omega : 8 ≤ n + 3) (h88 hg')
  have ⟨hd0b, _⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, _, _⟩ := cut1_8_spec hn hgd.1
  have hp1 : (s', ph') ∈ allPhases := by
    have : ph' < 3 := hgd'.1; cases s' <;> interval_cases ph' <;> simp [allPhases]
  have hp2 : (true, ph) ∈ allPhases := by
    have : ph < 3 := hgd.1; interval_cases ph <;> simp [allPhases]
  have hv : ∀ R C, 1 ≤ R → R ≤ 3 → 7 ≤ C → C ≤ 9 →
      uAt (splicePlus8 n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
    intro R C hR1 hR2 hC1 hC2
    rw [uAt_splicePlus8 u s1 s2 (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_pos (by omega)]
  have heq := diagBit_unique_2x2 (s', ph') hp1 (true, ph) hp2 1 7 (fun dr hdr dc hdc => by
    have h1 := hgd'.2 (1 + dr) (7 + dc) (by omega) (by omega) (by unfold inZone8; cases s' <;> simp <;> omega)
    have h2 : isOne (splicePlus8 n ph u s1 s2) (1 + dr) (7 + dc) = isOne u (1 + dr) (4 + dc) := by
      unfold isOne
      rw [hv (1 + dr) (7 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (1 + dr) (7 + dc + 1) (by omega) (by omega) (by omega) (by omega),
        hv (1 + dr + 1) (7 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (1 + dr + 1) (7 + dc + 1) (by omega) (by omega) (by omega) (by omega)]
      simp only [show 7 + dc - 3 = 4 + dc by omega, show 7 + dc + 1 - 3 = 4 + dc + 1 by omega]
      congr 1; apply decide_eq_decide.mpr; simp
    have h3 := hgd.2 (1 + dr) (4 + dc) (by omega) (by omega) (by simp [inZone8]; omega)
    have h4 : diagBit true ph (1 + dr) (4 + dc) = diagBit true ph (1 + dr) (7 + dc) := by
      unfold diagBit; simp only [↓reduceIte]; rw [bne_eq_bne_iff]; omega
    exact h1.symm.trans (h2.trans (h3.trans h4)))
  have hs' : s' = true := congrArg Prod.fst heq
  have hph' : ph' = ph := congrArg Prod.snd heq
  rwa [hs', hph'] at hgd'

lemma unsplicePlus8_globalDiag8 {n ph : ℕ} (hn : 8 ≤ n)
    (h88 : ∀ {m : ℕ} {v : Grid m}, Good v → ∀ r c, r + 8 ≤ m → c + 8 ≤ m → subgrid v r c 8 8 ∈ F88_real)
    {up : Grid (n + 3)} (hg : Good up) (hgd : globalDiag8 up true ph) :
    globalDiag8 (unsplicePlus8 n ph up).1 true ph := by
  have hg' := unsplicePlus8_good hn hg hgd
  obtain ⟨s', ph', hgd', _⟩ := exists_unique_globalDiag8 hn (h88 hg')
  have ⟨hd0b, _⟩ := cut0_8_spec hgd.1
  have ⟨hd1a, _, _⟩ := cut1_8_spec hn hgd.1
  set δ1 := uAt up 0 (cut0_8 ph + 3) - uAt up 0 (cut0_8 ph)
  have hp1 : (s', ph') ∈ allPhases := by
    have : ph' < 3 := hgd'.1; cases s' <;> interval_cases ph' <;> simp [allPhases]
  have hp2 : (true, ph) ∈ allPhases := by
    have : ph < 3 := hgd.1; interval_cases ph <;> simp [allPhases]
  have hv : ∀ R C, 1 ≤ R → R ≤ 3 → 4 ≤ C → C ≤ 6 →
      uAt (unsplicePlus8 n ph up).1 R C = uAt up R (C + 3) - δ1 := by
    intro R C hR1 hR2 hC1 hC2
    rw [uAt_unsplicePlus8 up (by omega) (by omega)]; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have heq := diagBit_unique_2x2 (s', ph') hp1 (true, ph) hp2 1 4 (fun dr hdr dc hdc => by
    have h1 := hgd'.2 (1 + dr) (4 + dc) (by omega) (by omega) (by unfold inZone8; cases s' <;> simp <;> omega)
    have h2 : isOne (unsplicePlus8 n ph up).1 (1 + dr) (4 + dc) = isOne up (1 + dr) (7 + dc) := by
      unfold isOne
      rw [hv (1 + dr) (4 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (1 + dr) (4 + dc + 1) (by omega) (by omega) (by omega) (by omega),
        hv (1 + dr + 1) (4 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (1 + dr + 1) (4 + dc + 1) (by omega) (by omega) (by omega) (by omega)]
      simp only [show 4 + dc + 3 = 7 + dc by omega, show 4 + dc + 1 + 3 = 7 + dc + 1 by omega]
      congr 1; apply decide_eq_decide.mpr; simp
    have h3 := hgd.2 (1 + dr) (7 + dc) (by omega) (by omega) (by simp [inZone8]; omega)
    have h4 : diagBit true ph (1 + dr) (7 + dc) = diagBit true ph (1 + dr) (4 + dc) := by
      unfold diagBit; simp only [↓reduceIte]; rw [bne_eq_bne_iff]; omega
    exact h1.symm.trans (h2.trans (h3.trans h4)))
  have hs' : s' = true := congrArg Prod.fst heq
  have hph' : ph' = ph := congrArg Prod.snd heq
  rwa [hs', hph'] at hgd'

def flipHNorm {n : ℕ} (u : Grid n) : Grid n := shiftConst (-(flipH u 0 0)) (flipH u)

lemma flipHNorm_invol {n : ℕ} {u : Grid n} (hu0 : u 0 0 = 0) : flipHNorm (flipHNorm u) = u := by
  funext r c
  simp only [flipHNorm, shiftConst, flipH, Fin.rev_rev, neg_add_rev, neg_neg, hu0]
  abel

lemma flipHNorm_globalDiag8 {n ph : ℕ} (hn : 8 ≤ n) {u : Grid n} (hgd : globalDiag8 u true ph) :
    globalDiag8 (flipHNorm u) false ((ph + 2 * (n - 1)) % 3) := by
  refine ⟨Nat.mod_lt _ (by omega), fun r c hr hc hz => ?_⟩
  simp only [inZone8, Bool.false_eq_true, ↓reduceIte] at hz
  rw [flipHNorm, isOne_shiftConst _ _ hr hc, isOne_flipH _ hr hc]
  rw [hgd.2 r (n - 1 - c) hr (by omega) (by simp [inZone8]; omega)]
  unfold diagBit
  have hph := hgd.1
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [bne_eq_bne_iff]; omega


lemma card_step_ge8 (n : ℕ) (hn : 8 ≤ n)
    (h88 : ∀ {m : ℕ} {v : Grid m}, Good v → ∀ r c, r + 8 ≤ m → c + 8 ≤ m → subgrid v r c 8 8 ∈ F88_real) :
    countFlows (n + 3) = 100 * countFlows n := by
  let S (m : ℕ) (sgn : Bool) (ph : ℕ) : Finset (Grid m) :=
    Finset.univ.filter fun u => u 0 0 = 0 ∧ Good u ∧ globalDiag8 u sgn ph
  have hdecomp : ∀ m, 8 ≤ m →
      countFlows m = 2 * ((S m true 0).card + (S m true 1).card + (S m true 2).card) := by
    intro m hm
    let Spos : Finset (Grid m) := Finset.univ.filter fun u => u 0 0 = 0 ∧ Good u ∧ ∃ ph, globalDiag8 u true ph
    let Sneg : Finset (Grid m) := Finset.univ.filter fun u => u 0 0 = 0 ∧ Good u ∧ ∃ ph, globalDiag8 u false ph
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨ph1, hg1⟩ := h1.2.2
      obtain ⟨ph2, hg2⟩ := h2.2.2
      obtain ⟨s, ph, _, huniq⟩ := exists_unique_globalDiag8 hm (h88 h1.2.1)
      have e1 := (huniq true ph1 hg1).1
      have e2 := (huniq false ph2 hg2).1
      rw [← e1] at e2; cases e2
    have hunion : (Finset.univ.filter fun u : Grid m => u 0 0 = 0 ∧ Good u) = Spos ∪ Sneg := by
      ext u; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu0, hg⟩
        obtain ⟨s, ph, hgd, _⟩ := exists_unique_globalDiag8 hm (h88 hg)
        cases s
        · exact Or.inr ⟨hu0, hg, ph, hgd⟩
        · exact Or.inl ⟨hu0, hg, ph, hgd⟩
      · rintro (⟨hu0, hg, _⟩ | ⟨hu0, hg, _⟩) <;> exact ⟨hu0, hg⟩
    have hflip_eq : Spos.card = Sneg.card := by
      refine Finset.card_bij (fun u _ => flipHNorm u) ?_ ?_ ?_
      · intro u hu
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨ph, hgd⟩ := hu.2.2
        exact ⟨by simp [flipHNorm, shiftConst], good_shiftConst _ (good_flipH hu.2.1),
          (ph + 2 * (m - 1)) % 3, flipHNorm_globalDiag8 hm hgd⟩
      · intro u1 hu1 u2 hu2 heq
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        rw [← flipHNorm_invol hu1.1, ← flipHNorm_invol hu2.1, heq]
      · intro v hv
        simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨ph, hgd⟩ := hv.2.2
        refine ⟨flipHNorm v, ?_, flipHNorm_invol hv.1⟩
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
        have hgn : Good (flipHNorm v) := good_shiftConst _ (good_flipH hv.2.1)
        refine ⟨by simp [flipHNorm, shiftConst], hgn, (ph + (m - 1)) % 3, ?_⟩
        refine ⟨Nat.mod_lt _ (by omega), fun r c hr hc hz => ?_⟩
        simp only [inZone8, ↓reduceIte] at hz
        rw [flipHNorm, isOne_shiftConst _ _ hr hc, isOne_flipH _ hr hc]
        rw [hgd.2 r (m - 1 - c) hr (by omega) (by simp [inZone8]; omega)]
        unfold diagBit; have hph := hgd.1; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bne_eq_bne_iff]; omega
    have hpos_eq : Spos = S m true 0 ∪ S m true 1 ∪ S m true 2 := by
      ext u; simp only [Spos, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu0, hg, ph, hgd⟩
        have hlt : ph < 3 := hgd.1
        interval_cases ph
        · exact Or.inl (Or.inl ⟨hu0, hg, hgd⟩)
        · exact Or.inl (Or.inr ⟨hu0, hg, hgd⟩)
        · exact Or.inr ⟨hu0, hg, hgd⟩
      · rintro ((⟨hu0, hg, hgd⟩ | ⟨hu0, hg, hgd⟩) | ⟨hu0, hg, hgd⟩)
        · exact ⟨hu0, hg, 0, hgd⟩
        · exact ⟨hu0, hg, 1, hgd⟩
        · exact ⟨hu0, hg, 2, hgd⟩
    have hd_ph : ∀ a b, a ≠ b → Disjoint (S m true a) (S m true b) := by
      intro a b hab; rw [Finset.disjoint_left]; intro u h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨s, ph, _, huniq⟩ := exists_unique_globalDiag8 hm (h88 h1.2.1)
      have e1 := (huniq true a h1.2.2).2; have e2 := (huniq true b h2.2.2).2
      exact hab (e1.trans e2.symm)
    have hcard_pos : Spos.card = (S m true 0).card + (S m true 1).card + (S m true 2).card := by
      rw [hpos_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hd_ph 0 1 (by decide))]
      exact Finset.disjoint_union_left.mpr ⟨hd_ph 0 2 (by decide), hd_ph 1 2 (by decide)⟩
    unfold countFlows
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hflip_eq, hcard_pos]; omega
  have hstep_ph : ∀ ph < 3, (S (n + 3) true ph).card = 100 * (S n true ph).card := by
    intro ph hph
    have hprod : (S n true ph ×ˢ (TLSteps ×ˢ BRSteps)).card = 100 * (S n true ph).card := by
      rw [Finset.card_product, Finset.card_product, TLSteps_card, BRSteps_card]; ring
    rw [← hprod]
    symm
    refine Finset.card_bij (fun p _ => splicePlus8 n ph p.1 p.2.1 p.2.2) ?_ ?_ ?_
    · intro ⟨u, s1, s2⟩ hp
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [splicePlus8_zero hph, hp.1.1],
        splicePlus8_good hn hp.1.2.1 hp.1.2.2 hp.2.1 hp.2.2,
        splicePlus8_globalDiag8 hn h88 hp.1.2.1 hp.1.2.2 hp.2.1 hp.2.2⟩
    · intro ⟨u1, a1, b1⟩ h1 ⟨u2, a2, b2⟩ h2 heq
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hu1 := unsplice8_splice8 hn h1.1.2.2 a1 b1
      have hu2 := unsplice8_splice8 hn h2.1.2.2 a2 b2
      rw [heq] at hu1
      have htot := hu1.symm.trans hu2
      have e1 : u1 = u2 := congrArg Prod.fst htot
      have e2 : a1 = a2 := congrArg (fun x => x.2.1) htot
      have e3 : b1 = b2 := congrArg (fun x => x.2.2) htot
      exact Prod.ext e1 (Prod.ext e2 e3)
    · intro up hup
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hup
      set res := unsplicePlus8 n ph up
      refine ⟨(res.1, res.2.1, res.2.2), ?_, splice8_unsplice8 hn hup.2.2⟩
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      have ⟨hs1, hs2⟩ := unsplicePlus8_steps_mem hn hup.2.1 hup.2.2
      exact ⟨⟨by rw [unsplicePlus8_zero hph, hup.1],
        unsplicePlus8_good hn hup.2.1 hup.2.2,
        unsplicePlus8_globalDiag8 hn h88 hup.2.1 hup.2.2⟩, hs1, hs2⟩
  rw [hdecomp (n + 3) (by omega), hdecomp n hn, hstep_ph 0 (by omega), hstep_ph 1 (by omega), hstep_ph 2 (by omega)]
  ring


/-!
## Part 8: Finite range n = 2..42 and bridge to OMA.R_oeis_a206198_R1.H1
-/

lemma countFlows_eq_expected (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 42) :
    countFlows n =
      if n < 5 then [0, 64, 265, 1284, 8230][n]! else
        [29734, 121176, 817560][(n - 5) % 3]! * 100 ^ ((n - 5) / 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h10 : n ≤ 10
    · interval_cases n
      · simpa using countFlows_2
      · simpa using countFlows_3
      · simpa using countFlows_4
      · simpa using countFlows_5
      · simpa using countFlows_6
      · simpa using countFlows_7
      · simpa using countFlows_8
      · simpa using countFlows_9
      · simpa using countFlows_10
    · have hstep := card_step_ge8 (n - 3) (by omega) subgrid_8x8_mem_F88_real
      rw [show n - 3 + 3 = n by omega] at hstep
      rw [hstep, ih (n - 3) (by omega) (by omega) (by omega)]
      simp only [show ¬(n < 5) by omega, show ¬(n - 3 < 5) by omega, ↓reduceIte]
      rw [show (n - 3 - 5) % 3 = (n - 5) % 3 by omega,
        show (n - 5) / 3 = (n - 3 - 5) / 3 + 1 by omega, pow_succ]
      ring

lemma bridge_to_H1 : OMA.R_oeis_a206198_R1.H1 := by
  intro n hlo hhi
  trans countFlows n
  · refine (Finset.card_bij (fun u _ => (myAcross u, myDown u)) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨ClockwiseLift.grad_closed u, (ClockwiseLift.good_gradient u).mp hu.2⟩
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      have h1 : myAcross u1 = myAcross u2 := congrArg Prod.fst heq
      have h2 : myDown u1 = myDown u2 := congrArg Prod.snd heq
      have lg1 := ClockwiseLift.lift_gradient u1
      have lg2 := ClockwiseLift.lift_gradient u2
      rw [← lg1, ← lg2, hu1.1, hu2.1]
      exact congrArg₂ _ h1 h2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨myLift 0 p.1 p.2, ?_, ?_⟩
      · have h0 : myLift 0 p.1 p.2 0 0 = 0 := ClockwiseLift.lift_zero 0 p.1 p.2
        have ha : myAcross (myLift 0 p.1 p.2) = p.1 := ClockwiseLift.lift_across 0 p.1 p.2
        have hd : myDown (myLift 0 p.1 p.2) = p.2 := ClockwiseLift.lift_down 0 p.1 p.2 hp.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h0, (ClockwiseLift.good_gradient _).mpr ?_⟩
        exact Eq.mp (congr (congrArg _ ha.symm) hd.symm) hp.2
      · exact Prod.ext (ClockwiseLift.lift_across 0 p.1 p.2) (ClockwiseLift.lift_down 0 p.1 p.2 hp.1)
  · exact countFlows_eq_expected n hlo hhi

end Proof_oeis_a206198_R1_H1

theorem OMA.solution : OMA.R_oeis_a206198_R1.H1 :=
  Proof_oeis_a206198_R1_H1.bridge_to_H1
