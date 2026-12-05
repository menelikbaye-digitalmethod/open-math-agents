import OMAReductions.R_oeis_a206198_R1

namespace Proof_oeis_a206198_R1_H2

open OMA.S_oeis_a206198

abbrev Col := ZMod 4
abbrev Grid (n : ℕ) := Fin (n + 1) → Fin (n + 1) → Col
abbrev HEdge (n : ℕ) := Fin (n + 1) → Fin n → Col
abbrev VEdge (n : ℕ) := Fin n → Fin (n + 1) → Col

def myAcross {n : ℕ} (u : Grid n) : HEdge n := fun i j => u i j.castSucc - u i j.succ
def myDown {n : ℕ} (u : Grid n) : VEdge n := fun i j => u i.castSucc j - u i.succ j

def myCornerMask {n : ℕ} (u : Grid n) : Bool → Bool → Fin 7 → Fin 7 → Bool :=
  fun bottom right r c =>
    let i := (if bottom then n - 7 else 0) + r.val
    let j := (if right then n - 7 else 0) + c.val
    if h : i < n ∧ j < n then
      let a : Fin n := ⟨i, h.1⟩
      let b : Fin n := ⟨j, h.2⟩
      decide (myAcross u a.castSucc b = 0 ∧ myAcross u a.succ b = 0 ∧
        myDown u a b.castSucc = 0 ∧ myDown u a b.succ = 0)
    else false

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


/-!
## Part 4: Bitmask subgrids, F4..F89 closure, and global mod-3 rigidity
-/

def bitAt (x c : ℕ) : Bool := (x / (2 ^ c)) % 2 == 1
def cellAt (g : List ℕ) (r c : ℕ) : Bool := bitAt (g.getD r 0) c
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
def F46 : List (List ℕ) := [[26,55,45,27], [26,55,45,59], [26,55,29,43], [22,59,46,53], [22,59,45,54], [22,59,45,55], [54,45,27,54], [54,45,59,22], [54,45,59,46], [54,29,43,62], [54,27,46,53], [54,27,45,54], [54,27,45,55], [46,27,54,45], [46,27,54,29], [46,59,22,61], [46,59,45,54], [46,59,45,55], [62,43,29,54], [62,43,29,55], [53,46,27,54], [53,46,59,22], [53,46,59,45], [45,54,27,46], [45,54,27,45], [45,27,54,45], [45,27,54,29], [45,59,22,61], [45,59,46,53], [45,55,26,47], [45,55,29,43], [29,54,27,46], [29,54,27,45], [29,55,26,47], [29,55,45,27], [29,55,45,59], [61,22,59,46], [61,22,59,45], [61,23,58,47], [43,29,54,27], [43,29,55,26], [43,29,55,45], [27,54,45,27], [27,54,45,59], [27,54,29,43], [27,46,53,31], [27,45,54,27], [27,45,55,26], [27,45,55,29], [59,46,53,31], [59,45,54,27], [59,45,55,26], [59,45,55,29], [55,45,27,54], [55,45,59,22], [55,45,59,46], [55,29,43,62], [47,26,55,45], [47,26,55,29], [47,58,23,61], [31,53,46,27], [31,53,46,59]]
def F47 : List (List ℕ) := [[90,55,109,91], [90,55,109,59], [90,119,45,123], [90,119,93,107], [86,59,110,53], [86,59,109,54], [86,59,109,55], [54,109,91,54], [54,109,91,118], [54,109,59,86], [54,93,107,62], [54,91,110,53], [54,91,109,54], [54,91,109,55], [118,93,107,62], [118,91,110,53], [118,91,109,54], [118,91,109,55], [110,91,54,109], [110,91,118,45], [110,91,118,93], [110,59,86,125], [62,107,93,54], [62,107,93,118], [62,107,93,55], [62,107,93,119], [53,110,91,54], [53,110,91,118], [53,110,59,86], [45,118,91,110], [45,118,91,109], [45,119,90,111], [45,119,93,107], [109,54,91,110], [109,54,91,109], [109,91,54,109], [109,91,118,45], [109,91,118,93], [109,59,86,125], [109,55,90,111], [109,55,93,107], [93,118,91,110], [93,118,91,109], [93,55,109,91], [93,55,109,59], [93,119,90,111], [93,119,45,123], [125,86,59,110], [125,86,59,109], [125,87,58,111], [107,93,118,91], [107,93,55,109], [107,93,119,90], [107,93,119,45], [91,54,109,91], [91,54,109,59], [91,118,45,123], [91,118,93,107], [91,110,53,95], [91,109,54,91], [91,109,55,90], [91,109,55,93], [59,110,53,95], [59,109,54,91], [59,109,55,90], [59,109,55,93], [123,46,117,95], [123,45,118,91], [123,45,119,90], [123,45,119,93], [55,109,91,54], [55,109,91,118], [55,109,59,86], [55,93,107,62], [119,93,107,62], [111,90,55,109], [111,90,119,45], [111,90,119,93], [111,58,87,125], [95,53,110,91], [95,53,110,59], [95,117,46,123]]
def F55 : List (List ℕ) := [[26,23,13,27,22], [26,23,13,27,14], [26,23,29,22,27], [26,23,29,11,30], [22,13,27,22,13], [22,13,27,22,29], [22,13,27,14,21], [22,29,23,26,15], [22,27,14,21,31], [22,27,13,22,27], [22,27,13,23,26], [22,27,13,23,29], [14,27,22,13,27], [14,27,22,29,11], [14,27,22,29,23], [14,27,13,22,27], [14,27,13,23,26], [14,27,13,23,29], [30,11,29,22,27], [30,11,29,23,26], [30,11,29,23,13], [21,14,27,22,13], [21,14,27,22,29], [21,14,27,13,22], [21,14,27,13,23], [13,22,27,14,21], [13,22,27,13,22], [13,22,27,13,23], [13,27,22,13,27], [13,27,22,29,11], [13,27,22,29,23], [13,27,14,21,31], [13,23,29,11,30], [29,22,27,14,21], [29,22,27,13,22], [29,22,27,13,23], [29,23,13,27,22], [29,23,13,27,14], [11,29,22,27,14], [11,29,22,27,13], [11,29,23,26,15], [11,29,23,13,27], [27,22,13,27,22], [27,22,13,27,14], [27,22,29,11,30], [27,22,29,23,26], [27,13,22,27,14], [27,13,22,27,13], [27,13,23,26,15], [27,13,23,29,11], [23,13,27,22,13], [23,13,27,22,29], [23,13,27,14,21], [23,29,22,27,14], [23,29,22,27,13], [15,26,23,13,27], [15,26,23,29,22], [15,26,23,29,11], [31,21,14,27,22], [31,21,14,27,13]]
def F56 : List (List ℕ) := [[26,55,45,27,54], [26,55,45,59,22], [26,55,45,59,46], [26,55,29,43,62], [22,59,46,53,31], [22,59,45,54,27], [22,59,45,55,26], [22,59,45,55,29], [54,45,27,54,45], [54,45,27,54,29], [54,45,59,22,61], [54,45,59,46,53], [54,27,46,53,31], [54,27,45,54,27], [54,27,45,55,26], [54,27,45,55,29], [46,27,54,45,27], [46,27,54,45,59], [46,27,54,29,43], [46,59,45,54,27], [46,59,45,55,26], [46,59,45,55,29], [62,43,29,54,27], [62,43,29,55,26], [62,43,29,55,45], [53,46,27,54,45], [53,46,27,54,29], [53,46,59,22,61], [53,46,59,45,54], [53,46,59,45,55], [45,54,27,46,53], [45,54,27,45,54], [45,54,27,45,55], [45,27,54,45,27], [45,27,54,45,59], [45,27,54,29,43], [45,59,46,53,31], [45,55,29,43,62], [29,54,27,46,53], [29,54,27,45,54], [29,54,27,45,55], [29,55,45,27,54], [29,55,45,59,22], [29,55,45,59,46], [61,22,59,46,53], [61,22,59,45,54], [61,22,59,45,55], [43,29,54,27,46], [43,29,54,27,45], [43,29,55,26,47], [43,29,55,45,27], [43,29,55,45,59], [27,54,45,27,54], [27,54,45,59,22], [27,54,45,59,46], [27,54,29,43,62], [27,45,54,27,46], [27,45,54,27,45], [27,45,55,26,47], [27,45,55,29,43], [59,45,54,27,46], [59,45,54,27,45], [59,45,55,26,47], [59,45,55,29,43], [55,45,27,54,45], [55,45,27,54,29], [55,45,59,22,61], [55,45,59,46,53], [47,26,55,45,27], [47,26,55,45,59], [47,26,55,29,43], [31,53,46,27,54], [31,53,46,59,22], [31,53,46,59,45]]
def F66 : List (List ℕ) := [[26,55,45,27,54,45], [26,55,45,27,54,29], [26,55,45,59,22,61], [26,55,45,59,46,53], [22,59,45,54,27,46], [22,59,45,54,27,45], [22,59,45,55,26,47], [22,59,45,55,29,43], [54,45,27,54,45,27], [54,45,27,54,45,59], [54,45,27,54,29,43], [54,45,59,46,53,31], [54,27,45,54,27,46], [54,27,45,54,27,45], [54,27,45,55,26,47], [54,27,45,55,29,43], [46,27,54,45,27,54], [46,27,54,45,59,22], [46,27,54,45,59,46], [46,27,54,29,43,62], [46,59,45,54,27,46], [46,59,45,54,27,45], [46,59,45,55,26,47], [46,59,45,55,29,43], [62,43,29,54,27,46], [62,43,29,54,27,45], [62,43,29,55,26,47], [62,43,29,55,45,27], [62,43,29,55,45,59], [53,46,27,54,45,27], [53,46,27,54,45,59], [53,46,27,54,29,43], [53,46,59,45,54,27], [53,46,59,45,55,26], [53,46,59,45,55,29], [45,54,27,46,53,31], [45,54,27,45,54,27], [45,54,27,45,55,26], [45,54,27,45,55,29], [45,27,54,45,27,54], [45,27,54,45,59,22], [45,27,54,45,59,46], [45,27,54,29,43,62], [29,54,27,46,53,31], [29,54,27,45,54,27], [29,54,27,45,55,26], [29,54,27,45,55,29], [29,55,45,27,54,45], [29,55,45,27,54,29], [29,55,45,59,22,61], [29,55,45,59,46,53], [61,22,59,46,53,31], [61,22,59,45,54,27], [61,22,59,45,55,26], [61,22,59,45,55,29], [43,29,54,27,46,53], [43,29,54,27,45,54], [43,29,54,27,45,55], [43,29,55,45,27,54], [43,29,55,45,59,22], [43,29,55,45,59,46], [27,54,45,27,54,45], [27,54,45,27,54,29], [27,54,45,59,22,61], [27,54,45,59,46,53], [27,45,54,27,46,53], [27,45,54,27,45,54], [27,45,54,27,45,55], [27,45,55,29,43,62], [59,45,54,27,46,53], [59,45,54,27,45,54], [59,45,54,27,45,55], [59,45,55,29,43,62], [55,45,27,54,45,27], [55,45,27,54,45,59], [55,45,27,54,29,43], [55,45,59,46,53,31], [47,26,55,45,27,54], [47,26,55,45,59,22], [47,26,55,45,59,46], [47,26,55,29,43,62], [31,53,46,27,54,45], [31,53,46,27,54,29], [31,53,46,59,22,61], [31,53,46,59,45,54], [31,53,46,59,45,55]]
def F67 : List (List ℕ) := [[90,55,109,91,54,109], [90,55,109,91,118,45], [90,55,109,91,118,93], [90,55,109,59,86,125], [86,59,109,54,91,110], [86,59,109,54,91,109], [86,59,109,55,90,111], [86,59,109,55,93,107], [54,109,91,54,109,91], [54,109,91,54,109,59], [54,109,91,118,45,123], [54,109,91,118,93,107], [54,91,109,54,91,110], [54,91,109,54,91,109], [54,91,109,55,90,111], [54,91,109,55,93,107], [118,91,109,54,91,110], [118,91,109,54,91,109], [118,91,109,55,90,111], [118,91,109,55,93,107], [110,91,54,109,91,54], [110,91,54,109,91,118], [110,91,54,109,59,86], [110,91,118,93,107,62], [62,107,93,118,91,110], [62,107,93,118,91,109], [62,107,93,55,109,91], [62,107,93,55,109,59], [62,107,93,119,90,111], [62,107,93,119,45,123], [53,110,91,54,109,91], [53,110,91,54,109,59], [53,110,91,118,45,123], [53,110,91,118,93,107], [45,118,91,110,53,95], [45,118,91,109,54,91], [45,118,91,109,55,90], [45,118,91,109,55,93], [109,54,91,110,53,95], [109,54,91,109,54,91], [109,54,91,109,55,90], [109,54,91,109,55,93], [109,91,54,109,91,54], [109,91,54,109,91,118], [109,91,54,109,59,86], [109,91,118,93,107,62], [93,118,91,110,53,95], [93,118,91,109,54,91], [93,118,91,109,55,90], [93,118,91,109,55,93], [93,55,109,91,54,109], [93,55,109,91,118,45], [93,55,109,91,118,93], [93,55,109,59,86,125], [125,86,59,110,53,95], [125,86,59,109,54,91], [125,86,59,109,55,90], [125,86,59,109,55,93], [107,93,118,91,110,53], [107,93,118,91,109,54], [107,93,118,91,109,55], [107,93,55,109,91,54], [107,93,55,109,91,118], [107,93,55,109,59,86], [91,54,109,91,54,109], [91,54,109,91,118,45], [91,54,109,91,118,93], [91,54,109,59,86,125], [91,109,54,91,110,53], [91,109,54,91,109,54], [91,109,54,91,109,55], [91,109,55,93,107,62], [59,109,54,91,110,53], [59,109,54,91,109,54], [59,109,54,91,109,55], [59,109,55,93,107,62], [123,45,118,91,110,53], [123,45,118,91,109,54], [123,45,118,91,109,55], [123,45,119,93,107,62], [55,109,91,54,109,91], [55,109,91,54,109,59], [55,109,91,118,45,123], [55,109,91,118,93,107], [111,90,55,109,91,54], [111,90,55,109,91,118], [111,90,55,109,59,86], [111,90,119,93,107,62], [95,53,110,91,54,109], [95,53,110,91,118,45], [95,53,110,91,118,93], [95,53,110,59,86,125]]
def F77 : List (List ℕ) := [[90,55,109,91,54,109,91], [90,55,109,91,54,109,59], [90,55,109,91,118,45,123], [90,55,109,91,118,93,107], [86,59,109,54,91,110,53], [86,59,109,54,91,109,54], [86,59,109,54,91,109,55], [86,59,109,55,93,107,62], [54,109,91,54,109,91,54], [54,109,91,54,109,91,118], [54,109,91,54,109,59,86], [54,109,91,118,93,107,62], [54,91,109,54,91,110,53], [54,91,109,54,91,109,54], [54,91,109,54,91,109,55], [54,91,109,55,93,107,62], [118,91,109,54,91,110,53], [118,91,109,54,91,109,54], [118,91,109,54,91,109,55], [118,91,109,55,93,107,62], [110,91,54,109,91,54,109], [110,91,54,109,91,118,45], [110,91,54,109,91,118,93], [110,91,54,109,59,86,125], [62,107,93,118,91,110,53], [62,107,93,118,91,109,54], [62,107,93,118,91,109,55], [62,107,93,55,109,91,54], [62,107,93,55,109,91,118], [62,107,93,55,109,59,86], [53,110,91,54,109,91,54], [53,110,91,54,109,91,118], [53,110,91,54,109,59,86], [53,110,91,118,93,107,62], [45,118,91,109,54,91,110], [45,118,91,109,54,91,109], [45,118,91,109,55,90,111], [45,118,91,109,55,93,107], [109,54,91,109,54,91,110], [109,54,91,109,54,91,109], [109,54,91,109,55,90,111], [109,54,91,109,55,93,107], [109,91,54,109,91,54,109], [109,91,54,109,91,118,45], [109,91,54,109,91,118,93], [109,91,54,109,59,86,125], [93,118,91,109,54,91,110], [93,118,91,109,54,91,109], [93,118,91,109,55,90,111], [93,118,91,109,55,93,107], [93,55,109,91,54,109,91], [93,55,109,91,54,109,59], [93,55,109,91,118,45,123], [93,55,109,91,118,93,107], [125,86,59,109,54,91,110], [125,86,59,109,54,91,109], [125,86,59,109,55,90,111], [125,86,59,109,55,93,107], [107,93,118,91,110,53,95], [107,93,118,91,109,54,91], [107,93,118,91,109,55,90], [107,93,118,91,109,55,93], [107,93,55,109,91,54,109], [107,93,55,109,91,118,45], [107,93,55,109,91,118,93], [107,93,55,109,59,86,125], [91,54,109,91,54,109,91], [91,54,109,91,54,109,59], [91,54,109,91,118,45,123], [91,54,109,91,118,93,107], [91,109,54,91,110,53,95], [91,109,54,91,109,54,91], [91,109,54,91,109,55,90], [91,109,54,91,109,55,93], [59,109,54,91,110,53,95], [59,109,54,91,109,54,91], [59,109,54,91,109,55,90], [59,109,54,91,109,55,93], [123,45,118,91,110,53,95], [123,45,118,91,109,54,91], [123,45,118,91,109,55,90], [123,45,118,91,109,55,93], [55,109,91,54,109,91,54], [55,109,91,54,109,91,118], [55,109,91,54,109,59,86], [55,109,91,118,93,107,62], [111,90,55,109,91,54,109], [111,90,55,109,91,118,45], [111,90,55,109,91,118,93], [111,90,55,109,59,86,125], [95,53,110,91,54,109,91], [95,53,110,91,54,109,59], [95,53,110,91,118,45,123], [95,53,110,91,118,93,107]]
def F78 : List (List ℕ) := [[218,183,109,219,182,109,219], [218,183,109,219,182,237,91], [218,183,109,219,182,237,187], [218,183,109,219,118,173,251], [214,187,237,182,219,110,181], [214,187,237,182,219,109,182], [214,187,237,182,219,109,183], [214,187,237,183,221,107,190], [182,109,219,182,109,219,182], [182,109,219,182,109,219,118], [182,109,219,182,237,91,246], [182,109,219,182,237,187,214], [182,219,109,182,219,110,181], [182,219,109,182,219,109,182], [182,219,109,182,219,109,183], [182,219,109,183,221,107,190], [118,219,109,182,219,110,181], [118,219,109,182,219,109,182], [118,219,109,182,219,109,183], [118,219,109,183,221,107,190], [246,91,237,182,219,110,181], [246,91,237,182,219,109,182], [246,91,237,182,219,109,183], [246,91,237,183,221,107,190], [110,219,182,109,219,182,109], [110,219,182,109,219,182,237], [110,219,182,109,219,118,173], [110,219,182,237,187,214,125], [190,107,221,183,109,219,182], [190,107,221,183,109,219,118], [190,107,221,183,237,91,246], [190,107,221,183,237,187,214], [181,110,219,182,109,219,182], [181,110,219,182,109,219,118], [181,110,219,182,237,91,246], [181,110,219,182,237,187,214], [173,118,219,109,182,219,110], [173,118,219,109,182,219,109], [173,118,219,109,183,218,111], [173,118,219,109,183,221,107], [109,182,219,109,182,219,110], [109,182,219,109,182,219,109], [109,182,219,109,183,218,111], [109,182,219,109,183,221,107], [109,219,182,109,219,182,109], [109,219,182,109,219,182,237], [109,219,182,109,219,118,173], [109,219,182,237,187,214,125], [237,182,219,109,182,219,110], [237,182,219,109,182,219,109], [237,182,219,109,183,218,111], [237,182,219,109,183,221,107], [221,183,109,219,182,109,219], [221,183,109,219,182,237,91], [221,183,109,219,182,237,187], [221,183,109,219,118,173,251], [125,214,187,237,182,219,110], [125,214,187,237,182,219,109], [125,214,187,237,183,218,111], [125,214,187,237,183,221,107], [107,221,183,109,219,182,109], [107,221,183,109,219,182,237], [107,221,183,109,219,118,173], [107,221,183,237,187,214,125], [91,237,182,219,110,181,223], [91,237,182,219,109,182,219], [91,237,182,219,109,183,218], [91,237,182,219,109,183,221], [219,182,109,219,182,109,219], [219,182,109,219,182,237,91], [219,182,109,219,182,237,187], [219,182,109,219,118,173,251], [219,109,182,219,110,181,223], [219,109,182,219,109,182,219], [219,109,182,219,109,183,218], [219,109,182,219,109,183,221], [187,237,182,219,110,181,223], [187,237,182,219,109,182,219], [187,237,182,219,109,183,218], [187,237,182,219,109,183,221], [251,173,118,219,110,181,223], [251,173,118,219,109,182,219], [251,173,118,219,109,183,218], [251,173,118,219,109,183,221], [183,109,219,182,109,219,182], [183,109,219,182,109,219,118], [183,109,219,182,237,91,246], [183,109,219,182,237,187,214], [111,218,183,109,219,182,109], [111,218,183,109,219,182,237], [111,218,183,109,219,118,173], [111,218,183,237,187,214,125], [223,181,110,219,182,109,219], [223,181,110,219,182,237,91], [223,181,110,219,182,237,187], [223,181,110,219,118,173,251]]
def F88 : List (List ℕ) := [[218,183,109,219,182,109,219,182], [218,183,109,219,182,109,219,118], [218,183,109,219,182,237,91,246], [218,183,109,219,182,237,187,214], [214,187,237,182,219,110,181,223], [214,187,237,182,219,109,182,219], [214,187,237,182,219,109,183,218], [214,187,237,182,219,109,183,221], [182,109,219,182,109,219,182,109], [182,109,219,182,109,219,182,237], [182,109,219,182,109,219,118,173], [182,109,219,182,237,187,214,125], [182,219,109,182,219,110,181,223], [182,219,109,182,219,109,182,219], [182,219,109,182,219,109,183,218], [182,219,109,182,219,109,183,221], [118,219,109,182,219,110,181,223], [118,219,109,182,219,109,182,219], [118,219,109,182,219,109,183,218], [118,219,109,182,219,109,183,221], [246,91,237,182,219,110,181,223], [246,91,237,182,219,109,182,219], [246,91,237,182,219,109,183,218], [246,91,237,182,219,109,183,221], [110,219,182,109,219,182,109,219], [110,219,182,109,219,182,237,91], [110,219,182,109,219,182,237,187], [110,219,182,109,219,118,173,251], [190,107,221,183,109,219,182,109], [190,107,221,183,109,219,182,237], [190,107,221,183,109,219,118,173], [190,107,221,183,237,187,214,125], [181,110,219,182,109,219,182,109], [181,110,219,182,109,219,182,237], [181,110,219,182,109,219,118,173], [181,110,219,182,237,187,214,125], [173,118,219,109,182,219,110,181], [173,118,219,109,182,219,109,182], [173,118,219,109,182,219,109,183], [173,118,219,109,183,221,107,190], [109,182,219,109,182,219,110,181], [109,182,219,109,182,219,109,182], [109,182,219,109,182,219,109,183], [109,182,219,109,183,221,107,190], [109,219,182,109,219,182,109,219], [109,219,182,109,219,182,237,91], [109,219,182,109,219,182,237,187], [109,219,182,109,219,118,173,251], [237,182,219,109,182,219,110,181], [237,182,219,109,182,219,109,182], [237,182,219,109,182,219,109,183], [237,182,219,109,183,221,107,190], [221,183,109,219,182,109,219,182], [221,183,109,219,182,109,219,118], [221,183,109,219,182,237,91,246], [221,183,109,219,182,237,187,214], [125,214,187,237,182,219,110,181], [125,214,187,237,182,219,109,182], [125,214,187,237,182,219,109,183], [125,214,187,237,183,221,107,190], [107,221,183,109,219,182,109,219], [107,221,183,109,219,182,237,91], [107,221,183,109,219,182,237,187], [107,221,183,109,219,118,173,251], [91,237,182,219,109,182,219,110], [91,237,182,219,109,182,219,109], [91,237,182,219,109,183,218,111], [91,237,182,219,109,183,221,107], [219,182,109,219,182,109,219,182], [219,182,109,219,182,109,219,118], [219,182,109,219,182,237,91,246], [219,182,109,219,182,237,187,214], [219,109,182,219,109,182,219,110], [219,109,182,219,109,182,219,109], [219,109,182,219,109,183,218,111], [219,109,182,219,109,183,221,107], [187,237,182,219,109,182,219,110], [187,237,182,219,109,182,219,109], [187,237,182,219,109,183,218,111], [187,237,182,219,109,183,221,107], [251,173,118,219,109,182,219,110], [251,173,118,219,109,182,219,109], [251,173,118,219,109,183,218,111], [251,173,118,219,109,183,221,107], [183,109,219,182,109,219,182,109], [183,109,219,182,109,219,182,237], [183,109,219,182,109,219,118,173], [183,109,219,182,237,187,214,125], [111,218,183,109,219,182,109,219], [111,218,183,109,219,182,237,91], [111,218,183,109,219,182,237,187], [111,218,183,109,219,118,173,251], [223,181,110,219,182,109,219,182], [223,181,110,219,182,109,219,118], [223,181,110,219,182,237,91,246], [223,181,110,219,182,237,187,214]]
def F89 : List (List ℕ) := [[218,439,365,219,438,365,219,438], [218,439,365,219,438,365,475,182], [218,439,365,219,438,365,475,374], [218,439,365,219,438,237,347,502], [182,475,365,438,219,366,437,223], [182,475,365,438,219,365,438,219], [182,475,365,438,219,365,439,218], [182,475,365,438,219,365,439,221], [438,365,219,438,365,219,438,365], [438,365,219,438,365,219,438,237], [438,365,219,438,365,475,182,493], [438,365,219,438,365,475,374,429], [438,219,365,438,219,366,437,223], [438,219,365,438,219,365,438,219], [438,219,365,438,219,365,439,218], [438,219,365,438,219,365,439,221], [374,475,365,438,219,366,437,223], [374,475,365,438,219,365,438,219], [374,475,365,438,219,365,439,218], [374,475,365,438,219,365,439,221], [502,347,237,438,219,366,437,223], [502,347,237,438,219,365,438,219], [502,347,237,438,219,365,439,218], [502,347,237,438,219,365,439,221], [366,219,438,365,219,438,365,219], [366,219,438,365,219,438,365,475], [366,219,438,365,219,438,237,347], [366,219,438,365,475,374,429,251], [446,363,221,439,365,219,438,365], [446,363,221,439,365,219,438,237], [446,363,221,439,365,475,182,493], [446,363,221,439,365,475,374,429], [437,366,219,438,365,219,438,365], [437,366,219,438,365,219,438,237], [437,366,219,438,365,475,182,493], [437,366,219,438,365,475,374,429], [429,374,475,365,438,219,366,437], [429,374,475,365,438,219,365,438], [429,374,475,365,438,219,365,439], [429,374,475,365,439,221,363,446], [365,438,219,365,438,219,366,437], [365,438,219,365,438,219,365,438], [365,438,219,365,438,219,365,439], [365,438,219,365,439,221,363,446], [365,219,438,365,219,438,365,219], [365,219,438,365,219,438,365,475], [365,219,438,365,219,438,237,347], [365,219,438,365,475,374,429,251], [237,438,219,365,438,219,366,437], [237,438,219,365,438,219,365,438], [237,438,219,365,438,219,365,439], [237,438,219,365,439,221,363,446], [493,182,475,365,438,219,366,437], [493,182,475,365,438,219,365,438], [493,182,475,365,438,219,365,439], [493,182,475,365,439,221,363,446], [221,439,365,219,438,365,219,438], [221,439,365,219,438,365,475,182], [221,439,365,219,438,365,475,374], [221,439,365,219,438,237,347,502], [363,221,439,365,219,438,365,219], [363,221,439,365,219,438,365,475], [363,221,439,365,219,438,237,347], [363,221,439,365,475,374,429,251], [347,237,438,219,365,438,219,366], [347,237,438,219,365,438,219,365], [347,237,438,219,365,439,218,367], [347,237,438,219,365,439,221,363], [219,438,365,219,438,365,219,438], [219,438,365,219,438,365,475,182], [219,438,365,219,438,365,475,374], [219,438,365,219,438,237,347,502], [219,365,438,219,365,438,219,366], [219,365,438,219,365,438,219,365], [219,365,438,219,365,439,218,367], [219,365,438,219,365,439,221,363], [475,365,438,219,365,438,219,366], [475,365,438,219,365,438,219,365], [475,365,438,219,365,439,218,367], [475,365,438,219,365,439,221,363], [251,429,374,475,365,438,219,366], [251,429,374,475,365,438,219,365], [251,429,374,475,365,439,218,367], [251,429,374,475,365,439,221,363], [439,365,219,438,365,219,438,365], [439,365,219,438,365,219,438,237], [439,365,219,438,365,475,182,493], [439,365,219,438,365,475,374,429], [367,218,439,365,219,438,365,219], [367,218,439,365,219,438,365,475], [367,218,439,365,219,438,237,347], [367,218,439,365,475,374,429,251], [223,437,366,219,438,365,219,438], [223,437,366,219,438,365,475,182], [223,437,366,219,438,365,475,374], [223,437,366,219,438,237,347,502]]

def checkF4Complete : Bool :=
  validRow4.all fun r0 => validRow4.all fun r1 =>
    validRow4.all fun r2 => validRow4.all fun r3 =>
      !(okBasic4 r0 r1 r2 r3) || F4.contains [r0, r1, r2, r3]

def matches2x2 (g : List ℕ) (r0 c0 : ℕ) (sgn : Bool) (ph : ℕ) : Bool :=
  (cellAt g r0 c0 == diagBit sgn ph r0 c0) &&
  (cellAt g r0 (c0 + 1) == diagBit sgn ph r0 (c0 + 1)) &&
  (cellAt g (r0 + 1) c0 == diagBit sgn ph (r0 + 1) c0) &&
  (cellAt g (r0 + 1) (c0 + 1) == diagBit sgn ph (r0 + 1) (c0 + 1))

def allPhases : List (Bool × ℕ) :=
  [(true, 0), (true, 1), (true, 2), (false, 0), (false, 1), (false, 2)]

def checkF88Unique : Bool :=
  F88.all fun g => (allPhases.filter fun p => matches2x2 g 3 3 p.1 p.2).length == 1

def checkF89Agree : Bool :=
  F89.all fun g =>
    allPhases.all fun p =>
      !(matches2x2 g 3 3 p.1 p.2) || matches2x2 g 3 4 p.1 p.2

def checkF47Boundary : Bool :=
  F47.all fun g =>
    allPhases.all fun p =>
      let rows23 := [0, 1, 2, 3, 4, 5, 6].all fun c =>
        (cellAt g 2 c == diagBit p.1 p.2 2 c) && (cellAt g 3 c == diagBit p.1 p.2 3 c)
      !rows23 || ((cellAt g 0 3 == diagBit p.1 p.2 0 3) && (cellAt g 1 3 == diagBit p.1 p.2 1 3))

lemma j45 : checkJoinH 4 F4 F45 = true := by decide
lemma j46 : checkJoinH 5 F45 F46 = true := by decide
lemma j47 : checkJoinH 6 F46 F47 = true := by decide
lemma j55 : checkJoinV F45 F55 = true := by decide
lemma j56 : checkJoinH 5 F55 F56 = true := by decide
lemma j66 : checkJoinV F56 F66 = true := by decide
lemma j67 : checkJoinH 6 F66 F67 = true := by decide
lemma j77 : checkJoinV F67 F77 = true := by decide
lemma j78 : checkJoinH 7 F77 F78 = true := by decide
lemma j88 : checkJoinV F78 F88 = true := by decide
lemma j89 : checkJoinH 8 F88 F89 = true := by decide
lemma h_f4_complete : checkF4Complete = true := by decide
lemma h_f88_unique : checkF88Unique = true := by decide
lemma h_f89_agree : checkF89Agree = true := by decide
lemma h_f47_boundary : checkF47Boundary = true := by decide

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

lemma subgrid_4x7_mem_F47 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 4 ≤ n → c + 7 ≤ n → subgrid u r c 4 7 ∈ F47 := by
  have h4 := subgrid_4x4_mem_F4 hn hg
  have h45 := subgrid_joinH (by omega) j45 h4
  have h46 := subgrid_joinH (by omega) j46 h45
  exact subgrid_joinH (by omega) j47 h46

lemma subgrid_8x8_mem_F88 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 8 ≤ n → c + 8 ≤ n → subgrid u r c 8 8 ∈ F88 := by
  have h4 := subgrid_4x4_mem_F4 hn hg
  have h45 := subgrid_joinH (by omega) j45 h4
  have h55 := subgrid_joinV (by omega) j55 h45
  have h56 := subgrid_joinH (by omega) j56 h55
  have h66 := subgrid_joinV (by omega) j66 h56
  have h67 := subgrid_joinH (by omega) j67 h66
  have h77 := subgrid_joinV (by omega) j77 h67
  have h78 := subgrid_joinH (by omega) j78 h77
  exact subgrid_joinV (by omega) j88 h78

lemma subgrid_8x9_mem_F89 {n : ℕ} (hn : 4 ≤ n) {u : Grid n} (hg : Good u) :
    ∀ r c, r + 8 ≤ n → c + 9 ≤ n → subgrid u r c 8 9 ∈ F89 :=
  subgrid_joinH (by omega) j89 (subgrid_8x8_mem_F88 hn hg)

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
  rw [hmod, hmod]
  exact h1

def globalDiag {n : ℕ} (u : Grid n) (sgn : Bool) (ph : ℕ) : Prop :=
  ph < 3 ∧
  ∀ r c : ℕ, r < n → c < n →
    ((3 ≤ r ∧ r + 4 ≤ n ∧ 3 ≤ c ∧ c + 4 ≤ n) ∨
     (9 ≤ r ∧ r + 10 ≤ n) ∨ (9 ≤ c ∧ c + 10 ≤ n)) →
    isOne u r c = diagBit sgn ph r c

lemma exists_unique_globalDiag {n : ℕ} (hn : 40 ≤ n) {u : Grid n} (hg : Good u) :
    ∃ sgn : Bool, ∃ ph : ℕ, globalDiag u sgn ph ∧
      ∀ sgn' ph', globalDiag u sgn' ph' → sgn' = sgn ∧ ph' = ph := by
  have hn4 : 4 ≤ n := by omega
  have h88 := subgrid_8x8_mem_F88 hn4 hg
  have h89 := subgrid_8x9_mem_F89 hn4 hg
  -- Step 1: Every 8x8 window (r, c) has a unique phase p ∈ allPhases matching its center 2x2
  have hwin : ∀ r c, r + 8 ≤ n → c + 8 ≤ n →
      ∃ p ∈ allPhases, ∀ dr < 2, ∀ dc < 2,
        isOne u (r + 3 + dr) (c + 3 + dc) = diagBit p.1 p.2 (r + 3 + dr) (c + 3 + dc) := by
    intro r c hr hc
    have hm := h88 r c hr hc
    have hu := h_f88_unique
    simp only [checkF88Unique, List.all_eq_true, beq_iff_eq] at hu
    have hlen := hu _ hm
    have hne : (allPhases.filter fun p => matches2x2 (subgrid u r c 8 8) 3 3 p.1 p.2) ≠ [] := by
      intro h0; rw [h0] at hlen; simp at hlen
    obtain ⟨⟨s, k⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hmem
    refine ⟨(s, shiftPhase s k r c), ?_, ?_⟩
    · have hk : shiftPhase s k r c < 3 := Nat.mod_lt _ (by omega)
      generalize shiftPhase s k r c = sp at hk ⊢
      cases s <;> interval_cases sp <;> simp [allPhases]
    · intro dr hdr dc hdc
      have hm2 := hmem.2
      simp only [matches2x2, Bool.and_eq_true, beq_iff_eq] at hm2
      dsimp only
      rw [show r + 3 + dr = r + (3 + dr) by omega, show c + 3 + dc = c + (3 + dc) by omega]
      rw [← diagBit_shift s k r c (3 + dr) (3 + dc)]
      rw [← cellAt_subgrid u r c 8 8 (3 + dr) (3 + dc) (by omega) (by omega)]
      interval_cases dr <;> interval_cases dc
      · exact hm2.1.1.1
      · exact hm2.1.1.2
      · exact hm2.1.2
      · exact hm2.2
  -- Step 2: Horizontal step agrees (from F89)
  have hstep_h : ∀ r c p, r + 8 ≤ n → c + 9 ≤ n → p ∈ allPhases →
      (∀ dr < 2, ∀ dc < 2, isOne u (r + 3 + dr) (c + 3 + dc) = diagBit p.1 p.2 (r + 3 + dr) (c + 3 + dc)) →
      (∀ dr < 2, ∀ dc < 2, isOne u (r + 3 + dr) (c + 4 + dc) = diagBit p.1 p.2 (r + 3 + dr) (c + 4 + dc)) := by
    intro r c ⟨s, ph⟩ hr hc hp hmatch
    have hm := h89 r c hr hc
    have ha := h_f89_agree
    simp only [checkF89Agree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
    let locPh := (ph + 6 - (if s then r + c else r + 2 * c) % 3) % 3
    have hloc_mem : (s, locPh) ∈ allPhases := by
      have : locPh < 3 := Nat.mod_lt _ (by omega)
      cases s <;> (have : locPh = 0 ∨ locPh = 1 ∨ locPh = 2 := by omega) <;>
        rcases this with h | h | h <;> simp [allPhases, h]
    have hloc_shift : ∀ a b, diagBit s locPh a b = diagBit s ph (r + a) (c + b) := by
      intro a b
      rw [diagBit_shift s locPh r c a b]
      unfold diagBit shiftPhase
      dsimp only [locPh]
      have hph : ph < 3 := by simp [allPhases] at hp; omega
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [bne_eq_bne_iff] <;> omega
    have h33 : matches2x2 (subgrid u r c 8 9) 3 3 s locPh = true := by
      simp only [matches2x2, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [cellAt_subgrid u r c 8 9 3 3 (by omega) (by omega), hloc_shift]; simpa using hmatch 0 (by omega) 0 (by omega)
      · rw [cellAt_subgrid u r c 8 9 3 4 (by omega) (by omega), hloc_shift]; simpa using hmatch 0 (by omega) 1 (by omega)
      · rw [cellAt_subgrid u r c 8 9 4 3 (by omega) (by omega), hloc_shift]; simpa using hmatch 1 (by omega) 0 (by omega)
      · rw [cellAt_subgrid u r c 8 9 4 4 (by omega) (by omega), hloc_shift]; simpa using hmatch 1 (by omega) 1 (by omega)
    have h34 := ha _ hm _ hloc_mem
    rw [h33] at h34
    simp only [Bool.true_eq_false, false_or, matches2x2, Bool.and_eq_true, beq_iff_eq] at h34
    intro dr hdr dc hdc
    dsimp only
    rw [show r + 3 + dr = r + (3 + dr) by omega, show c + 4 + dc = c + (4 + dc) by omega]
    rw [← hloc_shift (3 + dr) (4 + dc)]
    rw [← cellAt_subgrid u r c 8 9 (3 + dr) (4 + dc) (by omega) (by omega)]
    interval_cases dr <;> interval_cases dc
    · exact h34.1.1.1
    · exact h34.1.1.2
    · exact h34.1.2
    · exact h34.2
  -- Step 3: Vertical step agrees (via rot90 + hstep_h!)
  have hstep_v : ∀ r c p, r + 9 ≤ n → c + 8 ≤ n → p ∈ allPhases →
      (∀ dr < 2, ∀ dc < 2, isOne u (r + 3 + dr) (c + 3 + dc) = diagBit p.1 p.2 (r + 3 + dr) (c + 3 + dc)) →
      (∀ dr < 2, ∀ dc < 2, isOne u (r + 4 + dr) (c + 3 + dc) = diagBit p.1 p.2 (r + 4 + dr) (c + 3 + dc)) := by
    intro r c ⟨s, ph⟩ hr hc hp hmatch
    have hrot := good_rot90 hg
    have h89r := subgrid_8x9_mem_F89 hn4 hrot
    have ha := h_f89_agree
    simp only [checkF89Agree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
    let s' := !s
    let locPh := if s then (r + c + 7 + 2 * ph) % 3 else (ph + 2 * r + c + 1) % 3
    have hloc_mem : (s', locPh) ∈ allPhases := by
      have : locPh < 3 := by dsimp only [locPh]; split_ifs <;> exact Nat.mod_lt _ (by omega)
      cases s <;> (have : locPh = 0 ∨ locPh = 1 ∨ locPh = 2 := by omega) <;>
        rcases this with h | h | h <;> simp [s', allPhases, h]
    have hloc_eq : ∀ a b, a < 8 → b < 9 →
        diagBit s' locPh a b = diagBit s ph (r + b) (c + (7 - a)) := by
      intro a b ha' hb'
      unfold diagBit
      dsimp only [s', locPh]
      have hph : ph < 3 := by simp [allPhases] at hp; omega
      cases s
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        rw [bne_eq_bne_iff]; omega
      · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
        rw [bne_eq_bne_iff]; omega
    have h33 : matches2x2 (subgrid (rot90 u) (n - 8 - c) r 8 9) 3 3 s' locPh = true := by
      simp only [matches2x2, Bool.and_eq_true, beq_iff_eq]
      have hcell : ∀ a b, a < 8 → b < 9 →
          cellAt (subgrid (rot90 u) (n - 8 - c) r 8 9) a b = isOne u (r + b) (c + (7 - a)) := by
        intro a b ha' hb'
        rw [cellAt_subgrid (rot90 u) (n - 8 - c) r 8 9 a b ha' hb', isOne_rot90 u (by omega) (by omega)]
        congr 1; omega
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [hcell 3 3 (by omega) (by omega), hloc_eq 3 3 (by omega) (by omega)]; simpa using hmatch 0 (by omega) 1 (by omega)
      · rw [hcell 3 4 (by omega) (by omega), hloc_eq 3 4 (by omega) (by omega)]; simpa using hmatch 1 (by omega) 1 (by omega)
      · rw [hcell 4 3 (by omega) (by omega), hloc_eq 4 3 (by omega) (by omega)]; simpa using hmatch 0 (by omega) 0 (by omega)
      · rw [hcell 4 4 (by omega) (by omega), hloc_eq 4 4 (by omega) (by omega)]; simpa using hmatch 1 (by omega) 0 (by omega)
    have h34 := ha _ (h89r (n - 8 - c) r (by omega) (by omega)) _ hloc_mem
    rw [h33] at h34
    simp only [Bool.true_eq_false, false_or, matches2x2, Bool.and_eq_true, beq_iff_eq] at h34
    have hcell : ∀ a b, a < 8 → b < 9 →
        cellAt (subgrid (rot90 u) (n - 8 - c) r 8 9) a b = isOne u (r + b) (c + (7 - a)) := by
      intro a b ha' hb'
      rw [cellAt_subgrid (rot90 u) (n - 8 - c) r 8 9 a b ha' hb', isOne_rot90 u (by omega) (by omega)]
      congr 1; omega
    intro dr hdr dc hdc
    interval_cases dr <;> interval_cases dc
    · have := h34.1.2; rw [hcell 4 4 (by omega) (by omega), hloc_eq 4 4 (by omega) (by omega)] at this; simpa using this
    · have := h34.1.1.1; rw [hcell 3 4 (by omega) (by omega), hloc_eq 3 4 (by omega) (by omega)] at this; simpa using this
    · have := h34.2; rw [hcell 4 5 (by omega) (by omega), hloc_eq 4 5 (by omega) (by omega)] at this; simpa using this
    · have := h34.1.1.2; rw [hcell 3 5 (by omega) (by omega), hloc_eq 3 5 (by omega) (by omega)] at this; simpa using this
  -- Step 4: Obtain global phase p0 from (0, 0) and propagate to all interior [3 .. n - 4] x [3 .. n - 4]
  obtain ⟨⟨s, ph⟩, hp0, hmatch0⟩ := hwin 0 0 (by omega) (by omega)
  have hcol0 : ∀ c, c + 8 ≤ n → ∀ dr < 2, ∀ dc < 2,
      isOne u (3 + dr) (c + 3 + dc) = diagBit s ph (3 + dr) (c + 3 + dc) := by
    intro c
    induction c with
    | zero => intro _; simpa using hmatch0
    | succ c ih =>
      intro hc
      have hprev := ih (by omega)
      have hnext := hstep_h 0 c (s, ph) (by omega) (by omega) hp0 (by simpa using hprev)
      simpa [Nat.add_assoc] using hnext
  have hint_win : ∀ r c, r + 8 ≤ n → c + 8 ≤ n → ∀ dr < 2, ∀ dc < 2,
      isOne u (r + 3 + dr) (c + 3 + dc) = diagBit s ph (r + 3 + dr) (c + 3 + dc) := by
    intro r
    induction r with
    | zero => intro c _ hc; simpa using hcol0 c hc
    | succ r ih =>
      intro c hr hc
      have hprev := ih c (by omega) hc
      have hnext := hstep_v r c (s, ph) (by omega) hc hp0 hprev
      simpa [Nat.add_assoc] using hnext
  have hint : ∀ r c, 3 ≤ r → r + 4 ≤ n → 3 ≤ c → c + 4 ≤ n →
      isOne u r c = diagBit s ph r c := by
    intro r c hr1 hr2 hc1 hc2
    by_cases hr3 : r + 5 ≤ n
    · by_cases hc3 : c + 5 ≤ n
      · simpa [show r - 3 + 3 = r by omega, show c - 3 + 3 = c by omega] using
          hint_win (r - 3) (c - 3) (by omega) (by omega) 0 (by omega) 0 (by omega)
      · simpa [show r - 3 + 3 = r by omega, show c - 4 + 3 + 1 = c by omega] using
          hint_win (r - 3) (c - 4) (by omega) (by omega) 0 (by omega) 1 (by omega)
    · by_cases hc3 : c + 5 ≤ n
      · simpa [show r - 4 + 3 + 1 = r by omega, show c - 3 + 3 = c by omega] using
          hint_win (r - 4) (c - 3) (by omega) (by omega) 1 (by omega) 0 (by omega)
      · simpa [show r - 4 + 3 + 1 = r by omega, show c - 4 + 3 + 1 = c by omega] using
          hint_win (r - 4) (c - 4) (by omega) (by omega) 1 (by omega) 1 (by omega)
  -- Step 5: Extend to top boundary rows 0, 1, 2 for c in [9 .. n - 10] via F47 (and by rot90 to all 4 edges!)
  have htop_ext : ∀ {w : Grid n} (hw : Good w) {sw : Bool} {phw : ℕ}, (sw, phw) ∈ allPhases →
      (∀ r c, 3 ≤ r → r + 4 ≤ n → 3 ≤ c → c + 4 ≤ n → isOne w r c = diagBit sw phw r c) →
      ∀ r c, r < 3 → 9 ≤ c → c + 10 ≤ n → isOne w r c = diagBit sw phw r c := by
    intro w hw sw phw hpw hintw
    have hf47_step : ∀ r0 c0, r0 + 4 ≤ n → c0 + 7 ≤ n →
        (∀ dr, dr = 2 ∨ dr = 3 → ∀ dc < 7, isOne w (r0 + dr) (c0 + dc) = diagBit sw phw (r0 + dr) (c0 + dc)) →
        isOne w r0 (c0 + 3) = diagBit sw phw r0 (c0 + 3) ∧
        isOne w (r0 + 1) (c0 + 3) = diagBit sw phw (r0 + 1) (c0 + 3) := by
      intro r0 c0 hr0 hc0 h23
      have hm := subgrid_4x7_mem_F47 hn4 hw r0 c0 hr0 hc0
      have hb := h_f47_boundary
      simp only [checkF47Boundary, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
      let locPh := (phw + 6 - (if sw then r0 + c0 else r0 + 2 * c0) % 3) % 3
      have hloc_mem : (sw, locPh) ∈ allPhases := by
        have : locPh < 3 := Nat.mod_lt _ (by omega)
        cases sw <;> (have : locPh = 0 ∨ locPh = 1 ∨ locPh = 2 := by omega) <;>
          rcases this with h | h | h <;> simp [allPhases, h]
      have hloc_shift : ∀ a b, diagBit sw locPh a b = diagBit sw phw (r0 + a) (c0 + b) := by
        intro a b; rw [diagBit_shift sw locPh r0 c0 a b]; unfold diagBit shiftPhase
        dsimp only [locPh]
        have hphw : phw < 3 := by simp [allPhases] at hpw; omega
        cases sw <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [bne_eq_bne_iff] <;> omega
      have hrows23 : ([0, 1, 2, 3, 4, 5, 6].all fun dc =>
          (cellAt (subgrid w r0 c0 4 7) 2 dc == diagBit sw locPh 2 dc) &&
          (cellAt (subgrid w r0 c0 4 7) 3 dc == diagBit sw locPh 3 dc)) = true := by
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
        intro dc hdc
        have hdc' : dc < 7 := by simp at hdc; omega
        rw [cellAt_subgrid w r0 c0 4 7 2 dc (by omega) hdc',
          cellAt_subgrid w r0 c0 4 7 3 dc (by omega) hdc', hloc_shift, hloc_shift]
        exact ⟨h23 2 (Or.inl rfl) dc hdc', h23 3 (Or.inr rfl) dc hdc'⟩
      have hres := hb _ hm _ hloc_mem
      rw [hrows23] at hres
      simp only [Bool.true_eq_false, false_or, Bool.and_eq_true, beq_iff_eq] at hres
      rw [cellAt_subgrid w r0 c0 4 7 0 3 (by omega) (by omega),
        cellAt_subgrid w r0 c0 4 7 1 3 (by omega) (by omega), hloc_shift, hloc_shift] at hres
      simpa using hres
    have h12 : ∀ c, 6 ≤ c → c + 7 ≤ n →
        isOne w 1 c = diagBit sw phw 1 c ∧ isOne w 2 c = diagBit sw phw 2 c := by
      intro c hc1 hc2
      have h := hf47_step 1 (c - 3) (by omega) (by omega) (fun dr hdr dc hdc => by
        rcases hdr with rfl | rfl <;> exact hintw _ _ (by omega) (by omega) (by omega) (by omega))
      simpa [show c - 3 + 3 = c by omega] using h
    have h01 : ∀ c, 9 ≤ c → c + 10 ≤ n →
        isOne w 0 c = diagBit sw phw 0 c ∧ isOne w 1 c = diagBit sw phw 1 c := by
      intro c hc1 hc2
      have h := hf47_step 0 (c - 3) (by omega) (by omega) (fun dr hdr dc hdc => by
        rcases hdr with rfl | rfl
        · exact (h12 (c - 3 + dc) (by omega) (by omega)).2
        · exact hintw 3 (c - 3 + dc) (by omega) (by omega) (by omega) (by omega))
      simpa [show c - 3 + 3 = c by omega] using h
    intro r c hr hc1 hc2
    interval_cases r
    · exact (h01 c hc1 hc2).1
    · exact (h01 c hc1 hc2).2
    · exact (h12 c (by omega) (by omega)).2
  -- Helper: rot90 transforms interior matching
  have hrot_diag : ∀ {w : Grid n} {sw : Bool} {phw : ℕ}, (sw, phw) ∈ allPhases →
      ∃ ph', (!sw, ph') ∈ allPhases ∧
        ∀ r c, r < n → c < n → diagBit (!sw) ph' r c = diagBit sw phw c (n - 1 - r) := by
    intro w sw phw hpw
    have hphw : phw < 3 := by simp [allPhases] at hpw; omega
    refine ⟨if sw then (2 * phw + (n - 1)) % 3 else (phw + (n - 1)) % 3, ?_, ?_⟩
    · cases sw
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        have hm : (phw + (n - 1)) % 3 < 3 := Nat.mod_lt _ (by omega)
        generalize (phw + (n - 1)) % 3 = m at hm ⊢
        interval_cases m <;> simp [allPhases]
      · simp only [Bool.not_true, ↓reduceIte]
        have hm : (2 * phw + (n - 1)) % 3 < 3 := Nat.mod_lt _ (by omega)
        generalize (2 * phw + (n - 1)) % 3 = m at hm ⊢
        interval_cases m <;> simp [allPhases]
    · intro r c hr hc
      unfold diagBit
      cases sw <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
        rw [bne_eq_bne_iff] <;> omega
  -- Apply htop_ext to u, rot90 u, rot90^2 u, rot90^3 u!
  obtain ⟨ph1, hp1, hd1⟩ := hrot_diag (w := u) hp0
  obtain ⟨ph2, hp2, hd2⟩ := hrot_diag (w := rot90 u) hp1
  obtain ⟨ph3, hp3, hd3⟩ := hrot_diag (w := rot90 (rot90 u)) hp2
  have hint1 : ∀ r c, 3 ≤ r → r + 4 ≤ n → 3 ≤ c → c + 4 ≤ n → isOne (rot90 u) r c = diagBit (!s) ph1 r c := by
    intro r c hr1 hr2 hc1 hc2
    rw [isOne_rot90 u (by omega) (by omega), hd1 r c (by omega) (by omega)]
    exact hint c (n - 1 - r) hc1 hc2 (by omega) (by omega)
  have hint2 : ∀ r c, 3 ≤ r → r + 4 ≤ n → 3 ≤ c → c + 4 ≤ n → isOne (rot90 (rot90 u)) r c = diagBit (!!s) ph2 r c := by
    intro r c hr1 hr2 hc1 hc2
    rw [isOne_rot90 (rot90 u) (by omega) (by omega), hd2 r c (by omega) (by omega)]
    exact hint1 c (n - 1 - r) hc1 hc2 (by omega) (by omega)
  have hint3 : ∀ r c, 3 ≤ r → r + 4 ≤ n → 3 ≤ c → c + 4 ≤ n → isOne (rot90 (rot90 (rot90 u))) r c = diagBit (!!!s) ph3 r c := by
    intro r c hr1 hr2 hc1 hc2
    rw [isOne_rot90 (rot90 (rot90 u)) (by omega) (by omega), hd3 r c (by omega) (by omega)]
    exact hint2 c (n - 1 - r) hc1 hc2 (by omega) (by omega)
  have hglobal : globalDiag u s ph := by
    refine ⟨by simp [allPhases] at hp0; omega, ?_⟩
    intro r c hr hc hzone
    rcases hzone with ⟨hr1, hr2, hc1, hc2⟩ | ⟨hr1, hr2⟩ | ⟨hc1, hc2⟩
    · exact hint r c hr1 hr2 hc1 hc2
    · -- 9 ≤ r ∧ r + 10 ≤ n
      by_cases hcL : c < 3
      · -- Left edge: use rot90^3 u at top row!
        have h := htop_ext (good_rot90 (good_rot90 (good_rot90 hg))) hp3 hint3 c (n - 1 - r) hcL (by omega) (by omega)
        rw [isOne_rot90 _ (by omega) (by omega), isOne_rot90 _ (by omega) (by omega),
          isOne_rot90 u (by omega) (by omega), hd3 c (n - 1 - r) (by omega) (by omega),
          hd2 (n - 1 - r) (n - 1 - c) (by omega) (by omega), hd1 (n - 1 - c) (n - 1 - (n - 1 - r)) (by omega) (by omega)] at h
        have er : n - 1 - (n - 1 - r) = r := by omega
        have ec : n - 1 - (n - 1 - c) = c := by omega
        rwa [er, ec] at h
      · by_cases hcR : c + 4 ≤ n
        · exact hint r c (by omega) (by omega) (by omega) hcR
        · -- Right edge: use rot90 u at top row!
          have h := htop_ext (good_rot90 hg) hp1 hint1 (n - 1 - c) r (by omega) hr1 hr2
          rw [isOne_rot90 u (by omega) (by omega), hd1 (n - 1 - c) r (by omega) (by omega)] at h
          have ec : n - 1 - (n - 1 - c) = c := by omega
          rwa [ec] at h
    · -- 9 ≤ c ∧ c + 10 ≤ n
      by_cases hrT : r < 3
      · exact htop_ext hg hp0 hint r c hrT hc1 hc2
      · by_cases hrB : r + 4 ≤ n
        · exact hint r c (by omega) hrB (by omega) (by omega)
        · -- Bottom edge: use rot90^2 u at top row!
          have h := htop_ext (good_rot90 (good_rot90 hg)) hp2 hint2 (n - 1 - r) (n - 1 - c) (by omega) (by omega) (by omega)
          rw [isOne_rot90 _ (by omega) (by omega), isOne_rot90 u (by omega) (by omega),
            hd2 (n - 1 - r) (n - 1 - c) (by omega) (by omega), hd1 (n - 1 - c) (n - 1 - (n - 1 - r)) (by omega) (by omega)] at h
          have er : n - 1 - (n - 1 - r) = r := by omega
          have ec : n - 1 - (n - 1 - c) = c := by omega
          rwa [er, ec] at h
  refine ⟨s, ph, hglobal, ?_⟩
  intro s' ph' hg'
  have hp' : (s', ph') ∈ allPhases := by
    have : ph' < 3 := hg'.1
    cases s' <;> (have : ph' = 0 ∨ ph' = 1 ∨ ph' = 2 := by omega) <;> rcases this with h | h | h <;> simp [allPhases, h]
  have heq := diagBit_unique_2x2 (s', ph') hp' (s, ph) hp0 10 10 (fun dr hdr dc hdc => by
    have h1 := hg'.2 (10 + dr) (10 + dc) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    have h2 := hglobal.2 (10 + dr) (10 + dc) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    exact h1.symm.trans h2)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-!
## Part 5: Diagonal constant-color lemmas and seam invariance
-/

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

lemma diag_const_TL {n ph d : ℕ} {u : Grid n}
    (hgd : globalDiag u true ph) (hd1 : 17 ≤ d) (hd2 : d + 10 ≤ n) (hd3 : d % 3 = ph) :
    ∀ R C : ℕ,
      (R + C = d ∨ R + C = d + 1 ∨ (R + C = d + 2 ∧ 1 ≤ R ∧ 1 ≤ C)) →
      uAt u R C = uAt u 0 d := by
  have h0 : ∀ r, 0 ≤ r → r ≤ d → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false := by
    intro r _ hr
    refine ⟨by omega, hr, by omega, ?_⟩
    have hzone : (9 ≤ r ∧ r + 10 ≤ n) ∨ (9 ≤ d - r ∧ (d - r) + 10 ≤ n) := by omega
    rw [hgd.2 r (d - r) (by omega) (by omega) (Or.inr hzone)]
    unfold diagBit
    have hph := hgd.1
    simp only [↓reduceIte, bne_eq_false_iff_eq]
    omega
  have hconst := diag_const_range (u := u) (d := d) (a := 0) (b := d) h0
  simp only [Nat.sub_zero] at hconst
  intro R C hRC
  rcases hRC with h | h | ⟨h, hR, hC⟩
  · have hc := (hconst R (by omega) (by omega)).1
    rwa [show d - R = C by omega] at hc
  · by_cases hR : R ≤ d
    · have hc := (hconst R (by omega) hR).2.1
      rwa [show d - R + 1 = C by omega] at hc
    · have hc := (hconst d (by omega) le_rfl).2.2.1
      have e1 : R = d + 1 := by omega
      have e2 : C = 0 := by omega
      rw [e1, e2]; simpa using hc
  · have hc := (hconst (R - 1) (by omega) (by omega)).2.2.2
    rw [show R - 1 + 1 = R by omega, show d - (R - 1) + 1 = C by omega] at hc
    exact hc

lemma diag_const_BR {n ph d : ℕ} {u : Grid n}
    (hgd : globalDiag u true ph) (hd1 : n + 8 ≤ d) (hd2 : d + 19 ≤ 2 * n) (hd3 : d % 3 = ph) :
    ∀ R C : ℕ, R ≤ n → C ≤ n →
      ((R + C = d ∧ R < n ∧ C < n) ∨ R + C = d + 1 ∨ R + C = d + 2) →
      uAt u R C = uAt u (d - (n - 1)) n := by
  have h0 : ∀ r, d - (n - 1) ≤ r → r ≤ n - 1 → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false := by
    intro r hr1 hr2
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hzone : (9 ≤ r ∧ r + 10 ≤ n) ∨ (9 ≤ d - r ∧ (d - r) + 10 ≤ n) := by omega
    rw [hgd.2 r (d - r) (by omega) (by omega) (Or.inr hzone)]
    unfold diagBit
    have hph := hgd.1
    simp only [↓reduceIte, bne_eq_false_iff_eq]
    omega
  have hconst := diag_const_range (u := u) (d := d) (a := d - (n - 1)) (b := n - 1) h0
  have href : uAt u (d - (n - 1)) (d - (d - (n - 1))) = uAt u (d - (n - 1)) n := by
    have hz := (isOne_false_iff u (d - (n - 1)) (d - (d - (n - 1)))).mp (h0 (d - (n - 1)) le_rfl (by omega)).2.2.2
    have e : d - (d - (n - 1)) + 1 = n := by omega
    rw [e] at hz
    exact hz.1
  intro R C hRn hCn hRC
  rcases hRC with ⟨h, hR, hC⟩ | h | h
  · have hc := (hconst R (by omega) (by omega)).1
    rw [show d - R = C by omega] at hc
    exact hc.trans href
  · by_cases hR : R ≤ n - 1
    · have hc := (hconst R (by omega) hR).2.1
      rw [show d - R + 1 = C by omega] at hc
      exact hc.trans href
    · have hc := (hconst (n - 1) (by omega) le_rfl).2.2.1
      conv_lhs at hc => rw [show n - 1 + 1 = R by omega, show d - (n - 1) = C by omega]
      exact hc.trans href
  · have hc := (hconst (R - 1) (by omega) (by omega)).2.2.2
    rw [show R - 1 + 1 = R by omega, show d - (R - 1) + 1 = C by omega] at hc
    exact hc.trans href

lemma diag_const_interior {n ph : ℕ} {u : Grid n}
    (hgd : globalDiag u true ph)
    {R1 C1 R2 C2 : ℕ}
    (hR1a : 4 ≤ R1) (hR1b : R1 + 4 ≤ n) (hC1a : 4 ≤ C1) (hC1b : C1 + 4 ≤ n)
    (hR2a : 4 ≤ R2) (hR2b : R2 + 4 ≤ n) (hC2a : 4 ≤ C2) (hC2b : C2 + 4 ≤ n)
    (hsum : R1 + C1 = R2 + C2) :
    uAt u R1 C1 = uAt u R2 C2 := by
  set S := R1 + C1
  have hph := hgd.1
  set rem := (S + 3 - ph) % 3
  set d := S - rem
  have hd_mod : d % 3 = ph := by dsimp only [d, rem]; omega
  have hrem_le : rem ≤ 2 := by dsimp only [rem]; omega
  have hcover : ∀ R C, 4 ≤ R → R + 4 ≤ n → 4 ≤ C → C + 4 ≤ n → R + C = S →
      ∃ r, 3 ≤ r ∧ r + 4 ≤ n ∧ r ≤ d ∧ 3 ≤ d - r ∧ (d - r) + 4 ≤ n ∧
        (r = R ∧ d - r = C ∨ r + 1 = R ∧ d - r = C ∨ r + 1 = R ∧ d - r + 1 = C) := by
    intro R C hRa hRb hCa hCb hRC
    by_cases h0 : rem = 0
    · refine ⟨R, by omega, by omega, by omega, by omega, by omega, Or.inl ⟨rfl, by omega⟩⟩
    · by_cases h1 : rem = 1
      · refine ⟨R - 1, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
      · refine ⟨R - 1, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  obtain ⟨r1, hr1a, hr1b, hr1d, hr1ca, hr1cb, hcov1⟩ := hcover R1 C1 hR1a hR1b hC1a hC1b rfl
  obtain ⟨r2, hr2a, hr2b, hr2d, hr2ca, hr2cb, hcov2⟩ := hcover R2 C2 hR2a hR2b hC2a hC2b hsum.symm
  let lo := min r1 r2
  let hi := max r1 r2
  have h0 : ∀ r, lo ≤ r → r ≤ hi → r < n ∧ r ≤ d ∧ d - r < n ∧ isOne u r (d - r) = false := by
    intro r hlo hhi
    have hra : 3 ≤ r := by omega
    have hrb : r + 4 ≤ n := by omega
    have hca : 3 ≤ d - r := by omega
    have hcb : (d - r) + 4 ≤ n := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hgd.2 r (d - r) (by omega) (by omega) (Or.inl ⟨hra, hrb, hca, hcb⟩)]
    unfold diagBit
    simp only [↓reduceIte, bne_eq_false_iff_eq]
    omega
  have hconst := diag_const_range (u := u) (d := d) (a := lo) (b := hi) h0
  have heval : ∀ R C r, lo ≤ r → r ≤ hi →
      (r = R ∧ d - r = C ∨ r + 1 = R ∧ d - r = C ∨ r + 1 = R ∧ d - r + 1 = C) →
      uAt u R C = uAt u lo (d - lo) := by
    intro R C r hlo hhi hcov
    have hc := hconst r hlo hhi
    rcases hcov with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  exact (heval R1 C1 r1 (min_le_left _ _) (le_max_left _ _) hcov1).trans
    (heval R2 C2 r2 (min_le_right _ _) (le_max_right _ _) hcov2).symm

lemma seam_eq {n ph : ℕ} {u : Grid n} (hgd : globalDiag u true ph)
    {R C : ℕ} (hR1 : 7 ≤ R) (hR2 : R + 4 ≤ n) (hC1 : 7 ≤ C) (hC2 : C + 4 ≤ n) :
    uAt u R (C - 3) = uAt u (R - 3) C :=
  diag_const_interior hgd (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-!
## Part 6: TLStep, BRStep, splicePlus, unsplicePlus, and the 100-to-1 bijection
-/

def tlVal (k : ℕ) (isR0 isC0 : Bool) (δ a b : Col) : Col :=
  if k ≤ 1 then 0
  else if k = 2 then (if isR0 then a else if isC0 then b else 0)
  else δ

def brVal (k : ℕ) (isRm isCm : Bool) (δ r2 b2 : Col) : Col :=
  if k ≤ 2 then 0
  else if k = 3 then (if isCm then r2 else if isRm then b2 else δ)
  else δ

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
  unfold check6
  simp only [add_sub_add_left_eq_sub]

def cut0 (ph : ℕ) : ℕ := 18 + ph
def cut1 (n ph : ℕ) : ℕ := 2 * n - 25 + (ph + n + 1) % 3

lemma cut0_spec {ph : ℕ} (hph : ph < 3) :
    18 ≤ cut0 ph ∧ cut0 ph ≤ 20 ∧ cut0 ph % 3 = ph := by
  unfold cut0; omega

lemma cut1_spec {n ph : ℕ} (hn : 40 ≤ n) (hph : ph < 3) :
    2 * n - 25 ≤ cut1 n ph ∧ cut1 n ph ≤ 2 * n - 23 ∧ cut1 n ph % 3 = ph := by
  unfold cut1; omega

def splicePlus (n ph : ℕ) (u : Grid n) (s1 s2 : Col × Col × Col) : Grid (n + 3) :=
  let d0 := cut0 ph
  let d1 := cut1 n ph
  let (δ1, a1, b1) := s1
  let (δ2, r2, b2) := s2
  let C0 := uAt u 0 d0
  let C1 := uAt u (d1 - (n - 1)) n
  fun R C =>
    let S := R.val + C.val
    if S ≤ d0 + 1 then uAt u R.val C.val
    else if S = d0 + 2 then
      if R.val = 0 then C0 + a1
      else if C.val = 0 then C0 + b1
      else C0
    else if S ≤ d1 + 4 then
      if R.val < C.val then uAt u R.val (C.val - 3) + δ1
      else uAt u (R.val - 3) C.val + δ1
    else if S = d1 + 5 then C1 + δ1
    else if S = d1 + 6 then
      if C.val = n + 3 then C1 + δ1 + r2
      else if R.val = n + 3 then C1 + δ1 + b2
      else C1 + δ1 + δ2
    else uAt u (R.val - 3) (C.val - 3) + δ1 + δ2

def unsplicePlus (n ph : ℕ) (up : Grid (n + 3)) : Grid n × (Col × Col × Col) × (Col × Col × Col) :=
  let m := n + 3
  let d0 := cut0 ph
  let d1 := cut1 n ph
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
    else if S ≤ d1 + 1 then
      if R.val < C.val then uAt up R.val (C.val + 3) - δ1
      else uAt up (R.val + 3) C.val - δ1
    else uAt up (R.val + 3) (C.val + 3) - δ1 - δ2
  (u, (δ1, a1, b1), (δ2, r2, b2))

lemma uAt_splicePlus {n ph : ℕ} (u : Grid n) (s1 s2 : Col × Col × Col)
    {R C : ℕ} (hR : R < n + 4) (hC : C < n + 4) :
    uAt (splicePlus n ph u s1 s2) R C =
      let d0 := cut0 ph
      let d1 := cut1 n ph
      let C0 := uAt u 0 d0
      let C1 := uAt u (d1 - (n - 1)) n
      let S := R + C
      if S ≤ d0 + 1 then uAt u R C
      else if S = d0 + 2 then
        if R = 0 then C0 + s1.2.1
        else if C = 0 then C0 + s1.2.2
        else C0
      else if S ≤ d1 + 4 then
        if R < C then uAt u R (C - 3) + s1.1
        else uAt u (R - 3) C + s1.1
      else if S = d1 + 5 then C1 + s1.1
      else if S = d1 + 6 then
        if C = n + 3 then C1 + s1.1 + s2.2.1
        else if R = n + 3 then C1 + s1.1 + s2.2.2
        else C1 + s1.1 + s2.1
      else uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
  simp only [uAt, splicePlus, hR, hC, and_self, ↓reduceDIte]

lemma uAt_unsplicePlus {n ph : ℕ} (up : Grid (n + 3))
    {R C : ℕ} (hR : R < n + 1) (hC : C < n + 1) :
    uAt (unsplicePlus n ph up).1 R C =
      let m := n + 3
      let d0 := cut0 ph
      let d1 := cut1 n ph
      let δ1 := uAt up 0 (d0 + 3) - uAt up 0 d0
      let δ2 := uAt up (d1 + 6 - (m - 1)) m - uAt up (d1 + 3 - (m - 1)) m
      let S := R + C
      if S ≤ d0 + 1 then uAt up R C
      else if S ≤ d1 + 1 then
        if R < C then uAt up R (C + 3) - δ1
        else uAt up (R + 3) C - δ1
      else uAt up (R + 3) (C + 3) - δ1 - δ2 := by
  simp only [uAt, unsplicePlus, hR, hC, and_self, ↓reduceDIte]

lemma splicePlus_band1 {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hgd : globalDiag u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR : R < n + 4) (hC : C < n + 4)
    (hS1 : cut0 ph ≤ R + C) (hS2 : R + C ≤ cut0 ph + 5)
    (hS5 : R + C = cut0 ph + 5 → 1 ≤ R ∧ 1 ≤ C) :
    uAt (splicePlus n ph u s1 s2) R C =
      uAt u 0 (cut0 ph) + tlVal (R + C - cut0 ph) (R == 0) (C == 0) s1.1 s1.2.1 s1.2.2 := by
  have ⟨hd0a, hd0b, hd0m⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, _⟩ := cut1_spec hn hgd.1
  have hTL := diag_const_TL hgd (by omega : 17 ≤ cut0 ph) (by omega) hd0m
  rw [uAt_splicePlus u s1 s2 hR hC]
  dsimp only [tlVal]
  by_cases h1 : R + C ≤ cut0 ph + 1
  · simp only [h1, ↓reduceIte, show R + C - cut0 ph ≤ 1 by omega, add_zero]
    exact hTL R C (by omega)
  · by_cases h2 : R + C = cut0 ph + 2
    · simp only [h2, ↓reduceIte, show cut0 ph + 2 - cut0 ph = 2 by omega]
      by_cases hR0 : R = 0
      · simp [hR0]
      · by_cases hC0 : C = 0
        · simp [hR0, hC0]
        · simp [hR0, hC0]
    · have h3 : R + C ≤ cut1 n ph + 4 := by omega
      simp only [h1, h2, h3, ↓reduceIte, show ¬ (R + C - cut0 ph ≤ 1) by omega,
        show ¬ (R + C - cut0 ph = 2) by omega]
      by_cases hlt : R < C
      · simp only [hlt, ↓reduceIte]
        have heq : uAt u R (C - 3) = uAt u 0 (cut0 ph) := by
          apply hTL R (C - 3)
          by_cases h5 : R + C = cut0 ph + 5
          · have ⟨hRp, _⟩ := hS5 h5
            exact Or.inr (Or.inr ⟨by omega, hRp, by omega⟩)
          · omega
        rw [heq]
      · simp only [hlt, ↓reduceIte]
        have heq : uAt u (R - 3) C = uAt u 0 (cut0 ph) := by
          apply hTL (R - 3) C
          by_cases h5 : R + C = cut0 ph + 5
          · have ⟨_, hCp⟩ := hS5 h5
            exact Or.inr (Or.inr ⟨by omega, by omega, hCp⟩)
          · omega
        rw [heq]

lemma splicePlus_band2 {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hgd : globalDiag u true ph)
    (s1 s2 : Col × Col × Col) {R C : ℕ} (hR : R < n + 4) (hC : C < n + 4)
    (hS1 : cut1 n ph + 3 ≤ R + C) (hS2 : R + C ≤ cut1 n ph + 8)
    (hS3 : R + C = cut1 n ph + 3 → R < n + 3 ∧ C < n + 3) :
    uAt (splicePlus n ph u s1 s2) R C =
      (uAt u (cut1 n ph - (n - 1)) n + s1.1) +
        brVal (R + C - (cut1 n ph + 3)) (R == n + 3) (C == n + 3) s2.1 s2.2.1 s2.2.2 := by
  have ⟨hd0a, hd0b, _⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_spec hn hgd.1
  have hBR := diag_const_BR hgd (by omega : n + 8 ≤ cut1 n ph) (by omega) hd1m
  rw [uAt_splicePlus u s1 s2 hR hC]
  dsimp only [brVal]
  have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
  have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
  simp only [hn1, hn2, ↓reduceIte]
  by_cases h34 : R + C ≤ cut1 n ph + 4
  · simp only [h34, ↓reduceIte, show R + C - (cut1 n ph + 3) ≤ 2 by omega, add_zero]
    by_cases hlt : R < C
    · simp only [hlt, ↓reduceIte]
      have heq : uAt u R (C - 3) = uAt u (cut1 n ph - (n - 1)) n := by
        apply hBR R (C - 3) (by omega) (by omega)
        by_cases h3 : R + C = cut1 n ph + 3
        · have ⟨hRm, hCm⟩ := hS3 h3
          exact Or.inl ⟨by omega, by omega, by omega⟩
        · exact Or.inr (Or.inl (by omega))
      rw [heq]
    · simp only [hlt, ↓reduceIte]
      have heq : uAt u (R - 3) C = uAt u (cut1 n ph - (n - 1)) n := by
        apply hBR (R - 3) C (by omega) (by omega)
        by_cases h3 : R + C = cut1 n ph + 3
        · have ⟨hRm, hCm⟩ := hS3 h3
          exact Or.inl ⟨by omega, by omega, by omega⟩
        · exact Or.inr (Or.inl (by omega))
      rw [heq]
  · by_cases h5 : R + C = cut1 n ph + 5
    · rw [if_neg h34, if_pos h5, h5]
      simp only [show cut1 n ph + 5 - (cut1 n ph + 3) ≤ 2 by omega, ↓reduceIte, add_zero]
    · by_cases h6 : R + C = cut1 n ph + 6
      · rw [if_neg h34, if_neg h5, if_pos h6, h6]
        simp only [show cut1 n ph + 6 - (cut1 n ph + 3) = 3 by omega, ↓reduceIte]
        by_cases hCm : C = n + 3
        · simp [hCm]
        · by_cases hRm : R = n + 3
          · simp [hCm, hRm]
          · simp [hCm, hRm]
      · simp only [h34, h5, h6, ↓reduceIte, show ¬ (R + C - (cut1 n ph + 3) ≤ 2) by omega,
          show ¬ (R + C - (cut1 n ph + 3) = 3) by omega]
        have heq : uAt u (R - 3) (C - 3) = uAt u (cut1 n ph - (n - 1)) n := by
          apply hBR (R - 3) (C - 3) (by omega) (by omega)
          omega
        rw [heq]

lemma mem_TLSteps_check {s1 : Col × Col × Col} (hs1 : s1 ∈ TLSteps) :
    ∀ k, k < 3 → ∀ i0 j0 : Bool, ¬ (i0 = true ∧ j0 = true) →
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
  have hk' : k ∈ [0, 1, 2] := by interval_cases k <;> simp
  have hp' : (i0, j0) ∈ [(false, false), (true, false), (false, true)] := by
    cases i0 <;> cases j0
    · simp
    · simp
    · simp
    · exact absurd ⟨rfl, rfl⟩ hnot
  exact htl_ok k hk' (i0, j0) hp'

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
  have hk' : k ∈ [0, 1, 2] := by interval_cases k <;> simp
  have hp' : (im, jm) ∈ [(false, false), (true, false), (false, true)] := by
    cases im <;> cases jm
    · simp
    · simp
    · simp
    · exact absurd ⟨rfl, rfl⟩ hnot
  exact hbr_ok k hk' (im, jm) hp'

lemma splicePlus_good_23 {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    ∀ i j, i + 1 ≤ n + 3 → j + 2 ≤ n + 3 →
      (uAt (splicePlus n ph u s1 s2) i j - uAt (splicePlus n ph u s1 s2) i (j + 1)).val +
      (uAt (splicePlus n ph u s1 s2) i (j + 1) - uAt (splicePlus n ph u s1 s2) i (j + 2)).val +
      (uAt (splicePlus n ph u s1 s2) i (j + 2) - uAt (splicePlus n ph u s1 s2) (i + 1) (j + 2)).val +
      (uAt (splicePlus n ph u s1 s2) (i + 1) (j + 2) - uAt (splicePlus n ph u s1 s2) (i + 1) (j + 1)).val +
      (uAt (splicePlus n ph u s1 s2) (i + 1) (j + 1) - uAt (splicePlus n ph u s1 s2) (i + 1) j).val +
      (uAt (splicePlus n ph u s1 s2) (i + 1) j - uAt (splicePlus n ph u s1 s2) i j).val = 4 := by
  have ⟨hd0a, hd0b, hd0m⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_spec hn hgd.1
  have hTL := diag_const_TL hgd (by omega : 17 ≤ cut0 ph) (by omega) hd0m
  have hBR := diag_const_BR hgd (by omega : n + 8 ≤ cut1 n ph) (by omega) hd1m
  have hsix := (good_iff_six u).mp hg
  have hcheck_tl := mem_TLSteps_check hs1
  have hcheck_br := mem_BRSteps_check hs2
  intro i j hi hj
  by_cases h1 : i + j + 3 ≤ cut0 ph + 2
  · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
        uAt (splicePlus n ph u s1 s2) R C = uAt u R C := by
      intro R C hR1 hR2 hC1 hC2
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
      by_cases hle : R + C ≤ cut0 ph + 1
      · simp [hle]
      · have heq : R + C = cut0 ph + 2 := by omega
        have hRpos : R ≠ 0 := by omega
        have hCpos : C ≠ 0 := by omega
        simp only [if_neg hle, if_pos heq, if_neg hRpos, if_neg hCpos]
        exact (hTL R C (Or.inr (Or.inr ⟨heq, by omega, by omega⟩))).symm
    rw [hv i j (by omega) (by omega) (by omega) (by omega),
      hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    exact hsix.1 i j (by omega) (by omega)
  · by_cases h2 : i + j ≤ cut0 ph + 2
    · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 1) (hC1 : j ≤ C) (hC2 : C ≤ j + 2) =>
        splicePlus_band1 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
      rw [hb i j (by omega) (by omega) (by omega) (by omega),
        hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb i (j + 2) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      set k := i + j - cut0 ph
      have hk : k < 3 := by omega
      have hnot : ¬ ((i == 0) = true ∧ (j == 0) = true) := by simp; omega
      have hok := (hcheck_tl k hk (i == 0) (j == 0) hnot).1
      have e0 : i + j - cut0 ph = k := rfl
      have e1 : i + (j + 1) - cut0 ph = k + 1 := by omega
      have e2 : i + (j + 2) - cut0 ph = k + 2 := by omega
      have e3 : i + 1 + (j + 2) - cut0 ph = k + 3 := by omega
      have e4 : i + 1 + (j + 1) - cut0 ph = k + 2 := by omega
      have e5 : i + 1 + j - cut0 ph = k + 1 := by omega
      have f1 : (i + 1 == 0) = false := by simp
      have f2 : (j + 1 == 0) = false := by simp
      have f3 : (j + 2 == 0) = false := by simp
      rw [e1, e2, e3, e4, e5, f1, f2, f3]
      have hs := check6_shift (uAt u 0 (cut0 ph)) (tlVal k (i == 0) (j == 0) s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) (i == 0) false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) (i == 0) false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 3) false false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) false false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) false (j == 0) s1.1 s1.2.1 s1.2.2)
      rw [hok] at hs
      exact of_decide_eq_true hs
    · by_cases h3 : i + j + 3 ≤ cut1 n ph + 5
      · by_cases hside : i + 1 < j
        · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
              uAt (splicePlus n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
            have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
            have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
            simp only [hn1, hn2, ↓reduceIte]
            by_cases hle : R + C ≤ cut1 n ph + 4
            · simp [hle, show R < C by omega]
            · have h5 : R + C = cut1 n ph + 5 := by omega
              rw [if_neg hle, if_pos h5]
              rw [hBR R (C - 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [add_sub_add_right_eq_sub,
            show j + 1 - 3 = (j - 3) + 1 by omega, show j + 2 - 3 = (j - 3) + 2 by omega]
          exact hsix.1 i (j - 3) (by omega) (by omega)
        · by_cases hside2 : j + 2 ≤ i
          · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
                uAt (splicePlus n ph u s1 s2) R C = uAt u (R - 3) C + s1.1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
              have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
              have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
              simp only [hn1, hn2, ↓reduceIte]
              by_cases hle : R + C ≤ cut1 n ph + 4
              · simp [hle, show ¬ (R < C) by omega]
              · have h5 : R + C = cut1 n ph + 5 := by omega
                rw [if_neg hle, if_pos h5]
                rw [hBR (R - 3) C (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [add_sub_add_right_eq_sub, show i + 1 - 3 = (i - 3) + 1 by omega]
            exact hsix.1 (i - 3) j (by omega) (by omega)
          · -- Seam: j <= i + 1 and i < j + 2
            have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
                uAt (splicePlus n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
              have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
              have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
              simp only [hn1, hn2, ↓reduceIte]
              by_cases hle : R + C ≤ cut1 n ph + 4
              · simp only [hle, ↓reduceIte]
                by_cases hlt : R < C
                · simp [hlt]
                · simp only [hlt, ↓reduceIte]
                  rw [seam_eq hgd (by omega) (by omega) (by omega) (by omega)]
              · have h5 : R + C = cut1 n ph + 5 := by omega
                rw [if_neg hle, if_pos h5]
                rw [hBR R (C - 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [add_sub_add_right_eq_sub,
              show j + 1 - 3 = (j - 3) + 1 by omega, show j + 2 - 3 = (j - 3) + 2 by omega]
            exact hsix.1 i (j - 3) (by omega) (by omega)
      · by_cases h4 : i + j ≤ cut1 n ph + 5
        · -- New Band 2: cut1 n ph + 3 <= i + j <= cut1 n ph + 5
          have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 1) (hC1 : j ≤ C) (hC2 : C ≤ j + 2) =>
            splicePlus_band2 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
          rw [hb i j (by omega) (by omega) (by omega) (by omega),
            hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          set k := i + j - (cut1 n ph + 3)
          have hk : k < 3 := by omega
          have hnot : ¬ ((i + 1 == n + 3) = true ∧ (j + 2 == n + 3) = true) := by simp; omega
          have hok := (hcheck_br k hk (i + 1 == n + 3) (j + 2 == n + 3) hnot).1
          have e0 : i + j - (cut1 n ph + 3) = k := rfl
          have e1 : i + (j + 1) - (cut1 n ph + 3) = k + 1 := by omega
          have e2 : i + (j + 2) - (cut1 n ph + 3) = k + 2 := by omega
          have e3 : i + 1 + (j + 2) - (cut1 n ph + 3) = k + 3 := by omega
          have e4 : i + 1 + (j + 1) - (cut1 n ph + 3) = k + 2 := by omega
          have e5 : i + 1 + j - (cut1 n ph + 3) = k + 1 := by omega
          have f1 : (i == n + 3) = false := by simp; omega
          have f2 : (j == n + 3) = false := by simp; omega
          have f3 : (j + 1 == n + 3) = false := by simp; omega
          rw [e1, e2, e3, e4, e5, f1, f2, f3]
          have hs := check6_shift (uAt u (cut1 n ph - (n - 1)) n + s1.1)
            (brVal k false false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) false false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) false (j + 2 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 3) (i + 1 == n + 3) (j + 2 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) (i + 1 == n + 3) false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) (i + 1 == n + 3) false s2.1 s2.2.1 s2.2.2)
          rw [hok] at hs
          exact of_decide_eq_true hs
        · -- BR region: i + j >= cut1 n ph + 6
          have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
              uAt (splicePlus n ph u s1 s2) R C = uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
            have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
            have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
            have hn3 : ¬ (R + C ≤ cut1 n ph + 4) := by omega
            have hn4 : ¬ (R + C = cut1 n ph + 5) := by omega
            simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
            by_cases h6 : R + C = cut1 n ph + 6
            · have hRm : R ≠ n + 3 := by omega
              have hCm : C ≠ n + 3 := by omega
              simp only [h6, hRm, hCm, ↓reduceIte]
              rw [hBR (R - 3) (C - 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
            · simp [h6]
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [add_sub_add_right_eq_sub, show i + 1 - 3 = (i - 3) + 1 by omega,
            show j + 1 - 3 = (j - 3) + 1 by omega, show j + 2 - 3 = (j - 3) + 2 by omega]
          exact hsix.1 (i - 3) (j - 3) (by omega) (by omega)

lemma splicePlus_good_32 {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    ∀ i j, i + 2 ≤ n + 3 → j + 1 ≤ n + 3 →
      (uAt (splicePlus n ph u s1 s2) i j - uAt (splicePlus n ph u s1 s2) i (j + 1)).val +
      (uAt (splicePlus n ph u s1 s2) i (j + 1) - uAt (splicePlus n ph u s1 s2) (i + 1) (j + 1)).val +
      (uAt (splicePlus n ph u s1 s2) (i + 1) (j + 1) - uAt (splicePlus n ph u s1 s2) (i + 2) (j + 1)).val +
      (uAt (splicePlus n ph u s1 s2) (i + 2) (j + 1) - uAt (splicePlus n ph u s1 s2) (i + 2) j).val +
      (uAt (splicePlus n ph u s1 s2) (i + 2) j - uAt (splicePlus n ph u s1 s2) (i + 1) j).val +
      (uAt (splicePlus n ph u s1 s2) (i + 1) j - uAt (splicePlus n ph u s1 s2) i j).val = 4 := by
  have ⟨hd0a, hd0b, hd0m⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_spec hn hgd.1
  have hTL := diag_const_TL hgd (by omega : 17 ≤ cut0 ph) (by omega) hd0m
  have hBR := diag_const_BR hgd (by omega : n + 8 ≤ cut1 n ph) (by omega) hd1m
  have hsix := (good_iff_six u).mp hg
  have hcheck_tl := mem_TLSteps_check hs1
  have hcheck_br := mem_BRSteps_check hs2
  intro i j hi hj
  by_cases h1 : i + j + 3 ≤ cut0 ph + 2
  · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
        uAt (splicePlus n ph u s1 s2) R C = uAt u R C := by
      intro R C hR1 hR2 hC1 hC2
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
      by_cases hle : R + C ≤ cut0 ph + 1
      · simp [hle]
      · have heq : R + C = cut0 ph + 2 := by omega
        have hRpos : R ≠ 0 := by omega
        have hCpos : C ≠ 0 := by omega
        simp only [if_neg hle, if_pos heq, if_neg hRpos, if_neg hCpos]
        exact (hTL R C (Or.inr (Or.inr ⟨heq, by omega, by omega⟩))).symm
    rw [hv i j (by omega) (by omega) (by omega) (by omega),
      hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
      hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
      hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    exact hsix.2 i j (by omega) (by omega)
  · by_cases h2 : i + j ≤ cut0 ph + 2
    · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 2) (hC1 : j ≤ C) (hC2 : C ≤ j + 1) =>
        splicePlus_band1 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
      rw [hb i j (by omega) (by omega) (by omega) (by omega),
        hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hb (i + 2) j (by omega) (by omega) (by omega) (by omega),
        hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      set k := i + j - cut0 ph
      have hk : k < 3 := by omega
      have hnot : ¬ ((i == 0) = true ∧ (j == 0) = true) := by simp; omega
      have hok := (hcheck_tl k hk (i == 0) (j == 0) hnot).2
      have e0 : i + j - cut0 ph = k := rfl
      have e1 : i + (j + 1) - cut0 ph = k + 1 := by omega
      have e2 : i + 1 + (j + 1) - cut0 ph = k + 2 := by omega
      have e3 : i + 2 + (j + 1) - cut0 ph = k + 3 := by omega
      have e4 : i + 2 + j - cut0 ph = k + 2 := by omega
      have e5 : i + 1 + j - cut0 ph = k + 1 := by omega
      have f1 : (i + 1 == 0) = false := by simp
      have f2 : (i + 2 == 0) = false := by simp
      have f3 : (j + 1 == 0) = false := by simp
      rw [e1, e2, e3, e4, e5, f1, f2, f3]
      have hs := check6_shift (uAt u 0 (cut0 ph)) (tlVal k (i == 0) (j == 0) s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) (i == 0) false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) false false s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 3) false false s1.1 s1.2.1 s1.2.2) (tlVal (k + 2) false (j == 0) s1.1 s1.2.1 s1.2.2)
        (tlVal (k + 1) false (j == 0) s1.1 s1.2.1 s1.2.2)
      rw [hok] at hs
      exact of_decide_eq_true hs
    · by_cases h3 : i + j + 3 ≤ cut1 n ph + 5
      · by_cases hside : i + 2 < j
        · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
              uAt (splicePlus n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
            have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
            have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
            simp only [hn1, hn2, ↓reduceIte]
            by_cases hle : R + C ≤ cut1 n ph + 4
            · simp [hle, show R < C by omega]
            · have h5 : R + C = cut1 n ph + 5 := by omega
              rw [if_neg hle, if_pos h5]
              rw [hBR R (C - 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [add_sub_add_right_eq_sub, show j + 1 - 3 = (j - 3) + 1 by omega]
          exact hsix.2 i (j - 3) (by omega) (by omega)
        · by_cases hside2 : j + 1 ≤ i
          · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
                uAt (splicePlus n ph u s1 s2) R C = uAt u (R - 3) C + s1.1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
              have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
              have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
              simp only [hn1, hn2, ↓reduceIte]
              by_cases hle : R + C ≤ cut1 n ph + 4
              · simp [hle, show ¬ (R < C) by omega]
              · have h5 : R + C = cut1 n ph + 5 := by omega
                rw [if_neg hle, if_pos h5]
                rw [hBR (R - 3) C (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [add_sub_add_right_eq_sub,
              show i + 1 - 3 = (i - 3) + 1 by omega, show i + 2 - 3 = (i - 3) + 2 by omega]
            exact hsix.2 (i - 3) j (by omega) (by omega)
          · -- Seam: j <= i + 2 and i < j + 1
            have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
                uAt (splicePlus n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
              have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
              have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
              simp only [hn1, hn2, ↓reduceIte]
              by_cases hle : R + C ≤ cut1 n ph + 4
              · simp only [hle, ↓reduceIte]
                by_cases hlt : R < C
                · simp [hlt]
                · simp only [hlt, ↓reduceIte]
                  rw [seam_eq hgd (by omega) (by omega) (by omega) (by omega)]
              · have h5 : R + C = cut1 n ph + 5 := by omega
                rw [if_neg hle, if_pos h5]
                rw [hBR R (C - 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [add_sub_add_right_eq_sub, show j + 1 - 3 = (j - 3) + 1 by omega]
            exact hsix.2 i (j - 3) (by omega) (by omega)
      · by_cases h4 : i + j ≤ cut1 n ph + 5
        · have hb := fun R C (hR1 : i ≤ R) (hR2 : R ≤ i + 2) (hC1 : j ≤ C) (hC2 : C ≤ j + 1) =>
            splicePlus_band2 hn hgd s1 s2 (R := R) (C := C) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
          rw [hb i j (by omega) (by omega) (by omega) (by omega),
            hb i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hb (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hb (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          set k := i + j - (cut1 n ph + 3)
          have hk : k < 3 := by omega
          have hnot : ¬ ((i + 2 == n + 3) = true ∧ (j + 1 == n + 3) = true) := by simp; omega
          have hok := (hcheck_br k hk (i + 2 == n + 3) (j + 1 == n + 3) hnot).2
          have e0 : i + j - (cut1 n ph + 3) = k := rfl
          have e1 : i + (j + 1) - (cut1 n ph + 3) = k + 1 := by omega
          have e2 : i + 1 + (j + 1) - (cut1 n ph + 3) = k + 2 := by omega
          have e3 : i + 2 + (j + 1) - (cut1 n ph + 3) = k + 3 := by omega
          have e4 : i + 2 + j - (cut1 n ph + 3) = k + 2 := by omega
          have e5 : i + 1 + j - (cut1 n ph + 3) = k + 1 := by omega
          have f1 : (i == n + 3) = false := by simp; omega
          have f2 : (i + 1 == n + 3) = false := by simp; omega
          have f3 : (j == n + 3) = false := by simp; omega
          rw [e1, e2, e3, e4, e5, f1, f2, f3]
          have hs := check6_shift (uAt u (cut1 n ph - (n - 1)) n + s1.1)
            (brVal k false false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) false (j + 1 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) false (j + 1 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 3) (i + 2 == n + 3) (j + 1 == n + 3) s2.1 s2.2.1 s2.2.2)
            (brVal (k + 2) (i + 2 == n + 3) false s2.1 s2.2.1 s2.2.2)
            (brVal (k + 1) false false s2.1 s2.2.1 s2.2.2)
          rw [hok] at hs
          exact of_decide_eq_true hs
        · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
              uAt (splicePlus n ph u s1 s2) R C = uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
            have hn1 : ¬ (R + C ≤ cut0 ph + 1) := by omega
            have hn2 : ¬ (R + C = cut0 ph + 2) := by omega
            have hn3 : ¬ (R + C ≤ cut1 n ph + 4) := by omega
            have hn4 : ¬ (R + C = cut1 n ph + 5) := by omega
            simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
            by_cases h6 : R + C = cut1 n ph + 6
            · have hRm : R ≠ n + 3 := by omega
              have hCm : C ≠ n + 3 := by omega
              simp only [h6, hRm, hCm, ↓reduceIte]
              rw [hBR (R - 3) (C - 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)]
            · simp [h6]
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [add_sub_add_right_eq_sub, show i + 1 - 3 = (i - 3) + 1 by omega,
            show i + 2 - 3 = (i - 3) + 2 by omega, show j + 1 - 3 = (j - 3) + 1 by omega]
          exact hsix.2 (i - 3) (j - 3) (by omega) (by omega)

lemma splicePlus_good {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    Good (splicePlus n ph u s1 s2) :=
  (good_iff_six _).mpr ⟨splicePlus_good_23 hn hg hgd hs1 hs2, splicePlus_good_32 hn hg hgd hs1 hs2⟩

lemma myCornerMask_eq_isOne {n : ℕ} (hn : 7 ≤ n) (u : Grid n) (bottom right : Bool) (r c : Fin 7) :
    myCornerMask u bottom right r c =
      !(isOne u ((if bottom then n - 7 else 0) + r.val) ((if right then n - 7 else 0) + c.val)) := by
  dsimp only [myCornerMask, isOne]
  have hi : (if bottom then n - 7 else 0) + r.val < n := by cases bottom <;> simp <;> omega
  have hj : (if right then n - 7 else 0) + c.val < n := by cases right <;> simp <;> omega
  simp only [hi, hj, and_self, ↓reduceDIte, Bool.not_not, decide_eq_decide]
  simp only [myAcross, myDown, sub_eq_zero, uAt, Fin.castSucc_mk, Fin.succ_mk,
    show (if bottom then n - 7 else 0) + r.val < n + 1 by omega,
    show (if bottom then n - 7 else 0) + r.val + 1 < n + 1 by omega,
    show (if right then n - 7 else 0) + c.val < n + 1 by omega,
    show (if right then n - 7 else 0) + c.val + 1 < n + 1 by omega,
    and_self, ↓reduceDIte]
  constructor
  · rintro ⟨h1, _, h3, h4⟩; exact ⟨h1, h3, h1.trans h4⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.symm.trans h3, h2, h1.symm.trans h3⟩

lemma splicePlus_zero {n ph : ℕ} (hph : ph < 3) (u : Grid n) (s1 s2 : Col × Col × Col) :
    splicePlus n ph u s1 s2 0 0 = u 0 0 := by
  have ⟨hd0a, _, _⟩ := cut0_spec hph
  have h := uAt_splicePlus (ph := ph) u s1 s2 (R := 0) (C := 0) (by omega) (by omega)
  simp only [uAt, zero_add, show 0 < n + 4 by omega, show 0 < n + 1 by omega,
    show 0 ≤ cut0 ph + 1 by omega, and_self, ↓reduceDIte, ↓reduceIte] at h
  exact h

lemma splicePlus_cornerMask {n ph : ℕ} (hn : 40 ≤ n) (hph : ph < 3)
    (u : Grid n) (s1 s2 : Col × Col × Col) :
    myCornerMask (splicePlus n ph u s1 s2) = myCornerMask u := by
  have ⟨hd0a, hd0b, _⟩ := cut0_spec hph
  have ⟨hd1a, hd1b, _⟩ := cut1_spec hn hph
  funext bottom right r c
  rw [myCornerMask_eq_isOne (by omega), myCornerMask_eq_isOne (by omega)]
  congr 1
  cases bottom <;> cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · -- TL
    unfold isOne
    have hv : ∀ R C, R ≤ 7 → C ≤ 7 → uAt (splicePlus n ph u s1 s2) R C = uAt u R C := by
      intro R C hR hC
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
      simp [show R + C ≤ cut0 ph + 1 by omega]
    rw [hv r.val c.val (by omega) (by omega), hv r.val (c.val + 1) (by omega) (by omega),
      hv (r.val + 1) c.val (by omega) (by omega), hv (r.val + 1) (c.val + 1) (by omega) (by omega)]
  · -- TR
    unfold isOne
    have hv : ∀ R C, R ≤ 7 → n - 4 ≤ C → C ≤ n + 3 →
        uAt (splicePlus n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
      intro R C hR hC1 hC2
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
      simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show ¬ (R + C = cut0 ph + 2) by omega,
        show R + C ≤ cut1 n ph + 4 by omega, show R < C by omega]
    rw [hv r.val (n + 3 - 7 + c.val) (by omega) (by omega) (by omega),
      hv r.val (n + 3 - 7 + c.val + 1) (by omega) (by omega) (by omega),
      hv (r.val + 1) (n + 3 - 7 + c.val) (by omega) (by omega) (by omega),
      hv (r.val + 1) (n + 3 - 7 + c.val + 1) (by omega) (by omega) (by omega)]
    have e1 : n + 3 - 7 + c.val - 3 = n - 7 + c.val := by omega
    have e2 : n + 3 - 7 + c.val + 1 - 3 = n - 7 + c.val + 1 := by omega
    rw [e1, e2]; simp
  · -- BL
    unfold isOne
    have hv : ∀ R C, n - 4 ≤ R → R ≤ n + 3 → C ≤ 7 →
        uAt (splicePlus n ph u s1 s2) R C = uAt u (R - 3) C + s1.1 := by
      intro R C hR1 hR2 hC
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
      simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show ¬ (R + C = cut0 ph + 2) by omega,
        show R + C ≤ cut1 n ph + 4 by omega, show ¬ (R < C) by omega]
    rw [hv (n + 3 - 7 + r.val) c.val (by omega) (by omega) (by omega),
      hv (n + 3 - 7 + r.val) (c.val + 1) (by omega) (by omega) (by omega),
      hv (n + 3 - 7 + r.val + 1) c.val (by omega) (by omega) (by omega),
      hv (n + 3 - 7 + r.val + 1) (c.val + 1) (by omega) (by omega) (by omega)]
    have e1 : n + 3 - 7 + r.val - 3 = n - 7 + r.val := by omega
    have e2 : n + 3 - 7 + r.val + 1 - 3 = n - 7 + r.val + 1 := by omega
    rw [e1, e2]; simp
  · -- BR
    unfold isOne
    have hv : ∀ R C, n - 4 ≤ R → R ≤ n + 3 → n - 4 ≤ C → C ≤ n + 3 →
        uAt (splicePlus n ph u s1 s2) R C = uAt u (R - 3) (C - 3) + s1.1 + s2.1 := by
      intro R C hR1 hR2 hC1 hC2
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
      simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show ¬ (R + C = cut0 ph + 2) by omega,
        show ¬ (R + C ≤ cut1 n ph + 4) by omega, show ¬ (R + C = cut1 n ph + 5) by omega,
        show ¬ (R + C = cut1 n ph + 6) by omega]
    rw [hv (n + 3 - 7 + r.val) (n + 3 - 7 + c.val) (by omega) (by omega) (by omega) (by omega),
      hv (n + 3 - 7 + r.val) (n + 3 - 7 + c.val + 1) (by omega) (by omega) (by omega) (by omega),
      hv (n + 3 - 7 + r.val + 1) (n + 3 - 7 + c.val) (by omega) (by omega) (by omega) (by omega),
      hv (n + 3 - 7 + r.val + 1) (n + 3 - 7 + c.val + 1) (by omega) (by omega) (by omega) (by omega)]
    have e1 : n + 3 - 7 + r.val - 3 = n - 7 + r.val := by omega
    have e2 : n + 3 - 7 + r.val + 1 - 3 = n - 7 + r.val + 1 := by omega
    have e3 : n + 3 - 7 + c.val - 3 = n - 7 + c.val := by omega
    have e4 : n + 3 - 7 + c.val + 1 - 3 = n - 7 + c.val + 1 := by omega
    rw [e1, e2, e3, e4]; simp

lemma splicePlus_globalDiag {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hg : Good u)
    (hgd : globalDiag u true ph) {s1 s2 : Col × Col × Col}
    (hs1 : s1 ∈ TLSteps) (hs2 : s2 ∈ BRSteps) :
    globalDiag (splicePlus n ph u s1 s2) true ph := by
  have hg' := splicePlus_good hn hg hgd hs1 hs2
  obtain ⟨s', ph', hgd', _⟩ := exists_unique_globalDiag (by omega : 40 ≤ n + 3) hg'
  have ⟨hd0a, hd0b, _⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, _⟩ := cut1_spec hn hgd.1
  have hp1 : (s', ph') ∈ allPhases := by
    have : ph' < 3 := hgd'.1
    cases s' <;> interval_cases ph' <;> simp [allPhases]
  have hp2 : (true, ph) ∈ allPhases := by
    have : ph < 3 := hgd.1
    interval_cases ph <;> simp [allPhases]
  have hv : ∀ R C, 10 ≤ R → R ≤ 12 → 15 ≤ C → C ≤ 17 →
      uAt (splicePlus n ph u s1 s2) R C = uAt u R (C - 3) + s1.1 := by
    intro R C hR1 hR2 hC1 hC2
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
    simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show ¬ (R + C = cut0 ph + 2) by omega,
      show R + C ≤ cut1 n ph + 4 by omega, show R < C by omega]
  have heq := diagBit_unique_2x2 (s', ph') hp1 (true, ph) hp2 10 15 (fun dr hdr dc hdc => by
    have h1 := hgd'.2 (10 + dr) (15 + dc) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    have h2 : isOne (splicePlus n ph u s1 s2) (10 + dr) (15 + dc) = isOne u (10 + dr) (12 + dc) := by
      unfold isOne
      rw [hv (10 + dr) (15 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (10 + dr) (15 + dc + 1) (by omega) (by omega) (by omega) (by omega),
        hv (10 + dr + 1) (15 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (10 + dr + 1) (15 + dc + 1) (by omega) (by omega) (by omega) (by omega)]
      simp only [show 15 + dc - 3 = 12 + dc by omega, show 15 + dc + 1 - 3 = 12 + dc + 1 by omega,
        add_left_inj]
    have h3 := hgd.2 (10 + dr) (12 + dc) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    have h4 : diagBit true ph (10 + dr) (12 + dc) = diagBit true ph (10 + dr) (15 + dc) := by
      unfold diagBit; simp only [↓reduceIte]; rw [bne_eq_bne_iff]; omega
    exact h1.symm.trans (h2.trans (h3.trans h4)))
  have hs' : s' = true := congrArg Prod.fst heq
  have hph' : ph' = ph := congrArg Prod.snd heq
  rwa [hs', hph'] at hgd'

lemma unsplicePlus_good {n ph : ℕ} (hn : 40 ≤ n) {up : Grid (n + 3)} (hg : Good up)
    (hgd : globalDiag up true ph) :
    Good (unsplicePlus n ph up).1 := by
  have ⟨hd0a, hd0b, hd0m⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_spec hn hgd.1
  have hTL0 := diag_const_TL hgd (by omega : 17 ≤ cut0 ph) (by omega) hd0m
  have hTL3 := diag_const_TL hgd (by omega : 17 ≤ cut0 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR hgd (by omega : (n + 3) + 8 ≤ cut1 n ph + 3) (by omega) (by omega)
  have hBR6 := diag_const_BR hgd (by omega : (n + 3) + 8 ≤ cut1 n ph + 6) (by omega) (by omega)
  have hsix := (good_iff_six up).mp hg
  set δ1 : Col := uAt up 0 (cut0 ph + 3) - uAt up 0 (cut0 ph)
  set δ2 : Col := uAt up (cut1 n ph + 6 - (n + 3 - 1)) (n + 3) - uAt up (cut1 n ph + 3 - (n + 3 - 1)) (n + 3)
  rw [good_iff_six]
  constructor
  · -- All 2x3 windows (i, j) with i + 1 <= n and j + 2 <= n
    intro i j hi hj
    by_cases h1 : i + j + 3 ≤ cut0 ph + 2
    · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
          uAt (unsplicePlus n ph up).1 R C = uAt up R C := by
        intro R C hR1 hR2 hC1 hC2
        rw [uAt_unsplicePlus up (by omega) (by omega)]
        by_cases hle : R + C ≤ cut0 ph + 1
        · simp [hle]
        · have heq : R + C = cut0 ph + 2 := by omega
          have hle1 : R + C ≤ cut1 n ph + 1 := by omega
          simp only [hle, hle1, ↓reduceIte]
          have hRpos : 1 ≤ R := by omega
          have hCpos : 1 ≤ C := by omega
          have hup : uAt up R C = uAt up 0 (cut0 ph) := hTL0 R C (Or.inr (Or.inr ⟨heq, hRpos, hCpos⟩))
          by_cases hlt : R < C
          · simp only [hlt, ↓reduceIte]
            have h3 := hTL3 R (C + 3) (Or.inr (Or.inr ⟨by omega, hRpos, by omega⟩))
            rw [h3, hup]; abel
          · simp only [hlt, ↓reduceIte]
            have h3 := hTL3 (R + 3) C (Or.inr (Or.inr ⟨by omega, by omega, hCpos⟩))
            rw [h3, hup]; abel
      rw [hv i j (by omega) (by omega) (by omega) (by omega),
        hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      exact hsix.1 i j (by omega) (by omega)
    · by_cases h2 : i + j + 3 ≤ cut1 n ph + 2
      · -- Middle region: cut0 ph <= i + j and i + j + 3 <= cut1 n ph + 2
        by_cases hside : i + 1 < j
        · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
              uAt (unsplicePlus n ph up).1 R C = uAt up R (C + 3) - δ1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_unsplicePlus up (by omega) (by omega)]
            by_cases hle0 : R + C ≤ cut0 ph + 1
            · simp only [hle0, ↓reduceIte]
              have h0 := hTL0 R C (by omega)
              have h3 := hTL3 R (C + 3) (by omega)
              rw [h0, h3]; dsimp only [δ1]; abel
            · by_cases hle1 : R + C ≤ cut1 n ph + 1
              · simp [hle0, hle1, show R < C by omega, δ1]
              · simp only [hle0, hle1, ↓reduceIte]
                have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [sub_sub_sub_cancel_right,
            show j + 1 + 3 = (j + 3) + 1 by omega, show j + 2 + 3 = (j + 3) + 2 by omega]
          exact hsix.1 i (j + 3) (by omega) (by omega)
        · by_cases hside2 : j + 2 ≤ i
          · have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
                uAt (unsplicePlus n ph up).1 R C = uAt up (R + 3) C - δ1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_unsplicePlus up (by omega) (by omega)]
              by_cases hle0 : R + C ≤ cut0 ph + 1
              · simp only [hle0, ↓reduceIte]
                have h0 := hTL0 R C (by omega)
                have h3 := hTL3 (R + 3) C (by omega)
                rw [h0, h3]; dsimp only [δ1]; abel
              · by_cases hle1 : R + C ≤ cut1 n ph + 1
                · simp [hle0, hle1, show ¬ (R < C) by omega, δ1]
                · simp only [hle0, hle1, ↓reduceIte]
                  have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  have h3 := hBR3 (R + 3) C (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  rw [h6, h3]; dsimp only [δ1, δ2]; abel
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega]
            exact hsix.1 (i + 3) j (by omega) (by omega)
          · -- Seam: j <= i + 1 and i < j + 2
            have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
                uAt (unsplicePlus n ph up).1 R C = uAt up R (C + 3) - δ1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_unsplicePlus up (by omega) (by omega)]
              by_cases hle0 : R + C ≤ cut0 ph + 1
              · simp only [hle0, ↓reduceIte]
                have h0 := hTL0 R C (by omega)
                have h3 := hTL3 R (C + 3) (by omega)
                rw [h0, h3]; dsimp only [δ1]; abel
              · by_cases hle1 : R + C ≤ cut1 n ph + 1
                · simp only [hle0, hle1, ↓reduceIte]
                  by_cases hlt : R < C
                  · simp [hlt, δ1]
                  · simp only [hlt, ↓reduceIte]
                    have hs := seam_eq hgd (R := R + 3) (C := C + 3) (by omega) (by omega) (by omega) (by omega)
                    simp only [show R + 3 - 3 = R by omega, show C + 3 - 3 = C by omega] at hs
                    rw [← hs]
                · simp only [hle0, hle1, ↓reduceIte]
                  have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  rw [h6, h3]; dsimp only [δ1, δ2]; abel
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [sub_sub_sub_cancel_right,
              show j + 1 + 3 = (j + 3) + 1 by omega, show j + 2 + 3 = (j + 3) + 2 by omega]
            exact hsix.1 i (j + 3) (by omega) (by omega)
      · -- BR region: i + j >= cut1 n ph
        have hv : ∀ R C, i ≤ R → R ≤ i + 1 → j ≤ C → C ≤ j + 2 →
            uAt (unsplicePlus n ph up).1 R C = uAt up (R + 3) (C + 3) - δ1 - δ2 := by
          intro R C hR1 hR2 hC1 hC2
          rw [uAt_unsplicePlus up (by omega) (by omega)]
          have hn0 : ¬ (R + C ≤ cut0 ph + 1) := by omega
          simp only [hn0, ↓reduceIte]
          by_cases hle1 : R + C ≤ cut1 n ph + 1
          · simp only [hle1, ↓reduceIte]
            by_cases h0 : R + C = cut1 n ph
            · have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
              by_cases hlt : R < C
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 (R + 3) C (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
            · have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
              by_cases hlt : R < C
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 (R + 3) C (by omega) (by omega) (Or.inr (Or.inl (by omega)))
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
          · simp [hle1, δ1, δ2]
        rw [hv i j (by omega) (by omega) (by omega) (by omega),
          hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv i (j + 2) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
        simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega,
          show j + 1 + 3 = (j + 3) + 1 by omega, show j + 2 + 3 = (j + 3) + 2 by omega]
        exact hsix.1 (i + 3) (j + 3) (by omega) (by omega)
  · -- All 3x2 windows (i, j) with i + 2 <= n and j + 1 <= n
    intro i j hi hj
    by_cases h1 : i + j + 3 ≤ cut0 ph + 2
    · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
          uAt (unsplicePlus n ph up).1 R C = uAt up R C := by
        intro R C hR1 hR2 hC1 hC2
        rw [uAt_unsplicePlus up (by omega) (by omega)]
        by_cases hle : R + C ≤ cut0 ph + 1
        · simp [hle]
        · have heq : R + C = cut0 ph + 2 := by omega
          have hle1 : R + C ≤ cut1 n ph + 1 := by omega
          simp only [hle, hle1, ↓reduceIte]
          have hRpos : 1 ≤ R := by omega
          have hCpos : 1 ≤ C := by omega
          have hup : uAt up R C = uAt up 0 (cut0 ph) := hTL0 R C (Or.inr (Or.inr ⟨heq, hRpos, hCpos⟩))
          by_cases hlt : R < C
          · simp only [hlt, ↓reduceIte]
            have h3 := hTL3 R (C + 3) (Or.inr (Or.inr ⟨by omega, hRpos, by omega⟩))
            rw [h3, hup]; abel
          · simp only [hlt, ↓reduceIte]
            have h3 := hTL3 (R + 3) C (Or.inr (Or.inr ⟨by omega, by omega, hCpos⟩))
            rw [h3, hup]; abel
      rw [hv i j (by omega) (by omega) (by omega) (by omega),
        hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
        hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
      exact hsix.2 i j (by omega) (by omega)
    · by_cases h2 : i + j + 3 ≤ cut1 n ph + 2
      · by_cases hside : i + 2 < j
        · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
              uAt (unsplicePlus n ph up).1 R C = uAt up R (C + 3) - δ1 := by
            intro R C hR1 hR2 hC1 hC2
            rw [uAt_unsplicePlus up (by omega) (by omega)]
            by_cases hle0 : R + C ≤ cut0 ph + 1
            · simp only [hle0, ↓reduceIte]
              have h0 := hTL0 R C (by omega)
              have h3 := hTL3 R (C + 3) (by omega)
              rw [h0, h3]; dsimp only [δ1]; abel
            · by_cases hle1 : R + C ≤ cut1 n ph + 1
              · simp [hle0, hle1, show R < C by omega, δ1]
              · simp only [hle0, hle1, ↓reduceIte]
                have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
          rw [hv i j (by omega) (by omega) (by omega) (by omega),
            hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
            hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
            hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
          simp only [sub_sub_sub_cancel_right, show j + 1 + 3 = (j + 3) + 1 by omega]
          exact hsix.2 i (j + 3) (by omega) (by omega)
        · by_cases hside2 : j + 1 ≤ i
          · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
                uAt (unsplicePlus n ph up).1 R C = uAt up (R + 3) C - δ1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_unsplicePlus up (by omega) (by omega)]
              by_cases hle0 : R + C ≤ cut0 ph + 1
              · simp only [hle0, ↓reduceIte]
                have h0 := hTL0 R C (by omega)
                have h3 := hTL3 (R + 3) C (by omega)
                rw [h0, h3]; dsimp only [δ1]; abel
              · by_cases hle1 : R + C ≤ cut1 n ph + 1
                · simp [hle0, hle1, show ¬ (R < C) by omega, δ1]
                · simp only [hle0, hle1, ↓reduceIte]
                  have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  have h3 := hBR3 (R + 3) C (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  rw [h6, h3]; dsimp only [δ1, δ2]; abel
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [sub_sub_sub_cancel_right,
              show i + 1 + 3 = (i + 3) + 1 by omega, show i + 2 + 3 = (i + 3) + 2 by omega]
            exact hsix.2 (i + 3) j (by omega) (by omega)
          · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
                uAt (unsplicePlus n ph up).1 R C = uAt up R (C + 3) - δ1 := by
              intro R C hR1 hR2 hC1 hC2
              rw [uAt_unsplicePlus up (by omega) (by omega)]
              by_cases hle0 : R + C ≤ cut0 ph + 1
              · simp only [hle0, ↓reduceIte]
                have h0 := hTL0 R C (by omega)
                have h3 := hTL3 R (C + 3) (by omega)
                rw [h0, h3]; dsimp only [δ1]; abel
              · by_cases hle1 : R + C ≤ cut1 n ph + 1
                · simp only [hle0, hle1, ↓reduceIte]
                  by_cases hlt : R < C
                  · simp [hlt, δ1]
                  · simp only [hlt, ↓reduceIte]
                    have hs := seam_eq hgd (R := R + 3) (C := C + 3) (by omega) (by omega) (by omega) (by omega)
                    simp only [show R + 3 - 3 = R by omega, show C + 3 - 3 = C by omega] at hs
                    rw [← hs]
                · simp only [hle0, hle1, ↓reduceIte]
                  have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
                  rw [h6, h3]; dsimp only [δ1, δ2]; abel
            rw [hv i j (by omega) (by omega) (by omega) (by omega),
              hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
              hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
              hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp only [sub_sub_sub_cancel_right, show j + 1 + 3 = (j + 3) + 1 by omega]
            exact hsix.2 i (j + 3) (by omega) (by omega)
      · have hv : ∀ R C, i ≤ R → R ≤ i + 2 → j ≤ C → C ≤ j + 1 →
            uAt (unsplicePlus n ph up).1 R C = uAt up (R + 3) (C + 3) - δ1 - δ2 := by
          intro R C hR1 hR2 hC1 hC2
          rw [uAt_unsplicePlus up (by omega) (by omega)]
          have hn0 : ¬ (R + C ≤ cut0 ph + 1) := by omega
          simp only [hn0, ↓reduceIte]
          by_cases hle1 : R + C ≤ cut1 n ph + 1
          · simp only [hle1, ↓reduceIte]
            by_cases h0 : R + C = cut1 n ph
            · have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
              by_cases hlt : R < C
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 (R + 3) C (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
            · have h6 := hBR6 (R + 3) (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
              by_cases hlt : R < C
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 R (C + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
              · simp only [hlt, ↓reduceIte]
                have h3 := hBR3 (R + 3) C (by omega) (by omega) (Or.inr (Or.inl (by omega)))
                rw [h6, h3]; dsimp only [δ1, δ2]; abel
          · simp [hle1, δ1, δ2]
        rw [hv i j (by omega) (by omega) (by omega) (by omega),
          hv i (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
          hv (i + 2) j (by omega) (by omega) (by omega) (by omega),
          hv (i + 1) j (by omega) (by omega) (by omega) (by omega)]
        simp only [sub_sub_sub_cancel_right, show i + 1 + 3 = (i + 3) + 1 by omega,
          show i + 2 + 3 = (i + 3) + 2 by omega, show j + 1 + 3 = (j + 3) + 1 by omega]
        exact hsix.2 (i + 3) (j + 3) (by omega) (by omega)

lemma unsplicePlus_zero {n ph : ℕ} (hph : ph < 3) (up : Grid (n + 3)) :
    (unsplicePlus n ph up).1 0 0 = up 0 0 := by
  have ⟨hd0a, _, _⟩ := cut0_spec hph
  have h := uAt_unsplicePlus (ph := ph) up (R := 0) (C := 0) (by omega) (by omega)
  simp only [uAt, zero_add, show 0 < n + 4 by omega, show 0 < n + 1 by omega,
    show 0 ≤ cut0 ph + 1 by omega, and_self, ↓reduceDIte, ↓reduceIte] at h
  exact h

lemma unsplicePlus_cornerMask {n ph : ℕ} (hn : 40 ≤ n) (hph : ph < 3) (up : Grid (n + 3)) :
    myCornerMask (unsplicePlus n ph up).1 = myCornerMask up := by
  have ⟨hd0a, hd0b, _⟩ := cut0_spec hph
  have ⟨hd1a, hd1b, _⟩ := cut1_spec hn hph
  set δ1 : Col := uAt up 0 (cut0 ph + 3) - uAt up 0 (cut0 ph)
  set δ2 : Col := uAt up (cut1 n ph + 6 - (n + 3 - 1)) (n + 3) - uAt up (cut1 n ph + 3 - (n + 3 - 1)) (n + 3)
  funext bottom right r c
  rw [myCornerMask_eq_isOne (by omega), myCornerMask_eq_isOne (by omega)]
  congr 1
  cases bottom <;> cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · unfold isOne
    have hv : ∀ R C, R ≤ 7 → C ≤ 7 → uAt (unsplicePlus n ph up).1 R C = uAt up R C := by
      intro R C hR hC
      rw [uAt_unsplicePlus up (by omega) (by omega)]
      simp [show R + C ≤ cut0 ph + 1 by omega]
    rw [hv r.val c.val (by omega) (by omega), hv r.val (c.val + 1) (by omega) (by omega),
      hv (r.val + 1) c.val (by omega) (by omega), hv (r.val + 1) (c.val + 1) (by omega) (by omega)]
  · unfold isOne
    have hv : ∀ R C, R ≤ 7 → n - 7 ≤ C → C ≤ n →
        uAt (unsplicePlus n ph up).1 R C = uAt up R (C + 3) - δ1 := by
      intro R C hR hC1 hC2
      rw [uAt_unsplicePlus up (by omega) (by omega)]
      simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show R + C ≤ cut1 n ph + 1 by omega,
        show R < C by omega, δ1]
    rw [hv r.val (n - 7 + c.val) (by omega) (by omega) (by omega),
      hv r.val (n - 7 + c.val + 1) (by omega) (by omega) (by omega),
      hv (r.val + 1) (n - 7 + c.val) (by omega) (by omega) (by omega),
      hv (r.val + 1) (n - 7 + c.val + 1) (by omega) (by omega) (by omega)]
    have e1 : n - 7 + c.val + 3 = n + 3 - 7 + c.val := by omega
    have e2 : n - 7 + c.val + 1 + 3 = n + 3 - 7 + c.val + 1 := by omega
    rw [e1, e2]; simp
  · unfold isOne
    have hv : ∀ R C, n - 7 ≤ R → R ≤ n → C ≤ 7 →
        uAt (unsplicePlus n ph up).1 R C = uAt up (R + 3) C - δ1 := by
      intro R C hR1 hR2 hC
      rw [uAt_unsplicePlus up (by omega) (by omega)]
      simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show R + C ≤ cut1 n ph + 1 by omega,
        show ¬ (R < C) by omega, δ1]
    rw [hv (n - 7 + r.val) c.val (by omega) (by omega) (by omega),
      hv (n - 7 + r.val) (c.val + 1) (by omega) (by omega) (by omega),
      hv (n - 7 + r.val + 1) c.val (by omega) (by omega) (by omega),
      hv (n - 7 + r.val + 1) (c.val + 1) (by omega) (by omega) (by omega)]
    have e1 : n - 7 + r.val + 3 = n + 3 - 7 + r.val := by omega
    have e2 : n - 7 + r.val + 1 + 3 = n + 3 - 7 + r.val + 1 := by omega
    rw [e1, e2]; simp
  · unfold isOne
    have hv : ∀ R C, n - 7 ≤ R → R ≤ n → n - 7 ≤ C → C ≤ n →
        uAt (unsplicePlus n ph up).1 R C = uAt up (R + 3) (C + 3) - δ1 - δ2 := by
      intro R C hR1 hR2 hC1 hC2
      rw [uAt_unsplicePlus up (by omega) (by omega)]
      simp [show ¬ (R + C ≤ cut0 ph + 1) by omega, show ¬ (R + C ≤ cut1 n ph + 1) by omega, δ1, δ2]
    rw [hv (n - 7 + r.val) (n - 7 + c.val) (by omega) (by omega) (by omega) (by omega),
      hv (n - 7 + r.val) (n - 7 + c.val + 1) (by omega) (by omega) (by omega) (by omega),
      hv (n - 7 + r.val + 1) (n - 7 + c.val) (by omega) (by omega) (by omega) (by omega),
      hv (n - 7 + r.val + 1) (n - 7 + c.val + 1) (by omega) (by omega) (by omega) (by omega)]
    have e1 : n - 7 + r.val + 3 = n + 3 - 7 + r.val := by omega
    have e2 : n - 7 + r.val + 1 + 3 = n + 3 - 7 + r.val + 1 := by omega
    have e3 : n - 7 + c.val + 3 = n + 3 - 7 + c.val := by omega
    have e4 : n - 7 + c.val + 1 + 3 = n + 3 - 7 + c.val + 1 := by omega
    rw [e1, e2, e3, e4]; simp

lemma unsplicePlus_globalDiag {n ph : ℕ} (hn : 40 ≤ n) {up : Grid (n + 3)} (hg : Good up)
    (hgd : globalDiag up true ph) :
    globalDiag (unsplicePlus n ph up).1 true ph := by
  have hg' := unsplicePlus_good hn hg hgd
  obtain ⟨s', ph', hgd', _⟩ := exists_unique_globalDiag hn hg'
  have ⟨hd0a, hd0b, _⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, _⟩ := cut1_spec hn hgd.1
  set δ1 : Col := uAt up 0 (cut0 ph + 3) - uAt up 0 (cut0 ph)
  have hp1 : (s', ph') ∈ allPhases := by
    have : ph' < 3 := hgd'.1
    cases s' <;> interval_cases ph' <;> simp [allPhases]
  have hp2 : (true, ph) ∈ allPhases := by
    have : ph < 3 := hgd.1
    interval_cases ph <;> simp [allPhases]
  have hv : ∀ R C, 10 ≤ R → R ≤ 12 → 14 ≤ C → C ≤ 16 →
      uAt (unsplicePlus n ph up).1 R C = uAt up R (C + 3) - δ1 := by
    intro R C hR1 hR2 hC1 hC2
    rw [uAt_unsplicePlus up (by omega) (by omega)]
    simp only [show ¬ (R + C ≤ cut0 ph + 1) by omega, show R + C ≤ cut1 n ph + 1 by omega,
      show R < C by omega, ↓reduceIte, δ1]
  have heq := diagBit_unique_2x2 (s', ph') hp1 (true, ph) hp2 10 14 (fun dr hdr dc hdc => by
    have h1 := hgd'.2 (10 + dr) (14 + dc) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    have h2 : isOne (unsplicePlus n ph up).1 (10 + dr) (14 + dc) = isOne up (10 + dr) (17 + dc) := by
      unfold isOne
      rw [hv (10 + dr) (14 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (10 + dr) (14 + dc + 1) (by omega) (by omega) (by omega) (by omega),
        hv (10 + dr + 1) (14 + dc) (by omega) (by omega) (by omega) (by omega),
        hv (10 + dr + 1) (14 + dc + 1) (by omega) (by omega) (by omega) (by omega)]
      simp only [show 14 + dc + 3 = 17 + dc by omega, show 14 + dc + 1 + 3 = 17 + dc + 1 by omega,
        sub_left_inj]
    have h3 := hgd.2 (10 + dr) (17 + dc) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    have h4 : diagBit true ph (10 + dr) (17 + dc) = diagBit true ph (10 + dr) (14 + dc) := by
      unfold diagBit; simp only [↓reduceIte]; rw [bne_eq_bne_iff]; omega
    exact h1.symm.trans (h2.trans (h3.trans h4)))
  have hs' : s' = true := congrArg Prod.fst heq
  have hph' : ph' = ph := congrArg Prod.snd heq
  rwa [hs', hph'] at hgd'

lemma unsplicePlus_steps_mem {n ph : ℕ} (hn : 40 ≤ n) {up : Grid (n + 3)} (hg : Good up)
    (hgd : globalDiag up true ph) :
    (unsplicePlus n ph up).2.1 ∈ TLSteps ∧ (unsplicePlus n ph up).2.2 ∈ BRSteps := by
  have ⟨hd0a, hd0b, hd0m⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_spec hn hgd.1
  have hTL0 := diag_const_TL hgd (by omega : 17 ≤ cut0 ph) (by omega) hd0m
  have hTL3 := diag_const_TL hgd (by omega : 17 ≤ cut0 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR hgd (by omega : (n + 3) + 8 ≤ cut1 n ph + 3) (by omega) (by omega)
  have hBR6 := diag_const_BR hgd (by omega : (n + 3) + 8 ≤ cut1 n ph + 6) (by omega) (by omega)
  have hsix := (good_iff_six up).mp hg
  set C0 := uAt up 0 (cut0 ph)
  set δ1 := uAt up 0 (cut0 ph + 3) - C0
  set a1 := uAt up 0 (cut0 ph + 2) - C0
  set b1 := uAt up (cut0 ph + 2) 0 - C0
  set C1' := uAt up (cut1 n ph + 3 - (n + 3 - 1)) (n + 3)
  set δ2 := uAt up (cut1 n ph + 6 - (n + 3 - 1)) (n + 3) - C1'
  set r2 := uAt up (cut1 n ph + 6 - (n + 3)) (n + 3) - C1'
  set b2 := uAt up (n + 3) (cut1 n ph + 6 - (n + 3)) - C1'
  have hup_tl : ∀ R C, cut0 ph ≤ R + C → R + C ≤ cut0 ph + 5 →
      (R + C = cut0 ph + 5 → 1 ≤ R ∧ 1 ≤ C) →
      uAt up R C = C0 + tlVal (R + C - cut0 ph) (R == 0) (C == 0) δ1 a1 b1 := by
    intro R C h1 h2 h5
    dsimp only [tlVal]
    by_cases hle : R + C ≤ cut0 ph + 1
    · simp only [show R + C - cut0 ph ≤ 1 by omega, ↓reduceIte, add_zero]
      exact hTL0 R C (by omega)
    · by_cases he2 : R + C = cut0 ph + 2
      · rw [show R + C - cut0 ph = 2 by omega]
        simp only [show ¬ (2 ≤ 1) by decide, ↓reduceIte]
        by_cases hR0 : R = 0
        · rw [if_pos (by simp [hR0]), hR0, show C = cut0 ph + 2 by omega]
          dsimp only [a1]; abel
        · by_cases hC0 : C = 0
          · rw [if_neg (by simp [hR0]), if_pos (by simp [hC0]), hC0, show R = cut0 ph + 2 by omega]
            dsimp only [b1]; abel
          · rw [if_neg (by simp [hR0]), if_neg (by simp [hC0]), add_zero]
            exact hTL0 R C (Or.inr (Or.inr ⟨he2, by omega, by omega⟩))
      · simp only [show ¬ (R + C - cut0 ph ≤ 1) by omega, show ¬ (R + C - cut0 ph = 2) by omega, ↓reduceIte]
        have h3 : uAt up R C = uAt up 0 (cut0 ph + 3) := by
          apply hTL3 R C
          by_cases h5' : R + C = cut0 ph + 5
          · have ⟨hRp, hCp⟩ := h5 h5'
            exact Or.inr (Or.inr ⟨by omega, hRp, hCp⟩)
          · omega
        rw [h3]; dsimp only [δ1]; abel
  have hup_br : ∀ R C, R ≤ n + 3 → C ≤ n + 3 → cut1 n ph + 3 ≤ R + C → R + C ≤ cut1 n ph + 8 →
      (R + C = cut1 n ph + 3 → R < n + 3 ∧ C < n + 3) →
      uAt up R C = C1' + brVal (R + C - (cut1 n ph + 3)) (R == n + 3) (C == n + 3) δ2 r2 b2 := by
    intro R C hRm hCm h1 h2 h3
    dsimp only [brVal]
    by_cases hle : R + C ≤ cut1 n ph + 5
    · simp only [show R + C - (cut1 n ph + 3) ≤ 2 by omega, ↓reduceIte, add_zero]
      apply hBR3 R C hRm hCm
      by_cases h3' : R + C = cut1 n ph + 3
      · have ⟨ha, hb⟩ := h3 h3'; exact Or.inl ⟨h3', ha, hb⟩
      · omega
    · by_cases he6 : R + C = cut1 n ph + 6
      · rw [show R + C - (cut1 n ph + 3) = 3 by omega]
        simp only [show ¬ (3 ≤ 2) by decide, ↓reduceIte]
        by_cases hCtop : C = n + 3
        · rw [if_pos (by simp [hCtop]), hCtop, show R = cut1 n ph + 6 - (n + 3) by omega]
          dsimp only [r2]; abel
        · by_cases hRtop : R = n + 3
          · rw [if_neg (by simp [hCtop]), if_pos (by simp [hRtop]), hRtop, show C = cut1 n ph + 6 - (n + 3) by omega]
            dsimp only [b2]; abel
          · rw [if_neg (by simp [hCtop]), if_neg (by simp [hRtop])]
            have h6 := hBR6 R C hRm hCm (Or.inl ⟨he6, by omega, by omega⟩)
            rw [h6]; dsimp only [δ2]; abel
      · simp only [show ¬ (R + C - (cut1 n ph + 3) ≤ 2) by omega,
          show ¬ (R + C - (cut1 n ph + 3) = 3) by omega, ↓reduceIte]
        have h6 := hBR6 R C hRm hCm (by omega)
        rw [h6]; dsimp only [δ2]; abel
  constructor
  · -- TLSteps
    simp only [TLSteps, Finset.mem_filter, Finset.mem_univ, true_and, unsplicePlus, isTLStep,
      List.all_eq_true, Bool.and_eq_true]
    intro k hk ⟨i0, j0⟩ hp
    have hk' : k < 3 := by simp at hk; omega
    have hwin_tl : ∀ i j, i + 2 ≤ n + 3 → j + 2 ≤ n + 3 → i + j = cut0 ph + k →
        (i == 0) = i0 → (j == 0) = j0 →
        check6 (tlVal k i0 j0 δ1 a1 b1) (tlVal (k + 1) i0 false δ1 a1 b1) (tlVal (k + 2) i0 false δ1 a1 b1)
          (tlVal (k + 3) false false δ1 a1 b1) (tlVal (k + 2) false false δ1 a1 b1) (tlVal (k + 1) false j0 δ1 a1 b1) = true ∧
        check6 (tlVal k i0 j0 δ1 a1 b1) (tlVal (k + 1) i0 false δ1 a1 b1) (tlVal (k + 2) false false δ1 a1 b1)
          (tlVal (k + 3) false false δ1 a1 b1) (tlVal (k + 2) false j0 δ1 a1 b1) (tlVal (k + 1) false j0 δ1 a1 b1) = true := by
      intro i j hi hj hij hi0 hj0
      constructor
      · have h23 := hsix.1 i j (by omega) (by omega)
        rw [← check6_shift C0]
        have h23' : check6 (uAt up i j) (uAt up i (j + 1)) (uAt up i (j + 2))
            (uAt up (i + 1) (j + 2)) (uAt up (i + 1) (j + 1)) (uAt up (i + 1) j) = true :=
          decide_eq_true h23
        rw [hup_tl i j (by omega) (by omega) (fun _ => by omega),
          hup_tl i (j + 1) (by omega) (by omega) (fun _ => by omega),
          hup_tl i (j + 2) (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 1) (j + 2) (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 1) (j + 1) (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 1) j (by omega) (by omega) (fun _ => by omega)] at h23'
        simp only [show i + j - cut0 ph = k by omega, show i + (j + 1) - cut0 ph = k + 1 by omega,
          show i + (j + 2) - cut0 ph = k + 2 by omega, show i + 1 + (j + 2) - cut0 ph = k + 3 by omega,
          show i + 1 + (j + 1) - cut0 ph = k + 2 by omega, show i + 1 + j - cut0 ph = k + 1 by omega,
          hi0, hj0, show (i + 1 == 0) = false by simp, show (j + 1 == 0) = false by simp,
          show (j + 2 == 0) = false by simp] at h23'
        exact h23'
      · have h32 := hsix.2 i j (by omega) (by omega)
        rw [← check6_shift C0]
        have h32' : check6 (uAt up i j) (uAt up i (j + 1)) (uAt up (i + 1) (j + 1))
            (uAt up (i + 2) (j + 1)) (uAt up (i + 2) j) (uAt up (i + 1) j) = true :=
          decide_eq_true h32
        rw [hup_tl i j (by omega) (by omega) (fun _ => by omega),
          hup_tl i (j + 1) (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 1) (j + 1) (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 2) (j + 1) (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 2) j (by omega) (by omega) (fun _ => by omega),
          hup_tl (i + 1) j (by omega) (by omega) (fun _ => by omega)] at h32'
        simp only [show i + j - cut0 ph = k by omega, show i + (j + 1) - cut0 ph = k + 1 by omega,
          show i + 1 + (j + 1) - cut0 ph = k + 2 by omega, show i + 2 + (j + 1) - cut0 ph = k + 3 by omega,
          show i + 2 + j - cut0 ph = k + 2 by omega, show i + 1 + j - cut0 ph = k + 1 by omega,
          hi0, hj0, show (i + 1 == 0) = false by simp, show (i + 2 == 0) = false by simp,
          show (j + 1 == 0) = false by simp] at h32'
        exact h32'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwin_tl 2 (cut0 ph + k - 2) (by omega) (by omega) (by omega) (by simp) (by simp; omega)
    · exact hwin_tl 0 (cut0 ph + k) (by omega) (by omega) (by omega) (by simp) (by simp; omega)
    · exact hwin_tl (cut0 ph + k) 0 (by omega) (by omega) (by omega) (by simp; omega) (by simp)
  · -- BRSteps
    simp only [BRSteps, Finset.mem_filter, Finset.mem_univ, true_and, unsplicePlus, isBRStep,
      List.all_eq_true, Bool.and_eq_true]
    intro k hk ⟨im, jm⟩ hp
    have hk' : k < 3 := by simp at hk; omega
    have hwin_br23 : ∀ i j, i + 1 ≤ n + 3 → j + 2 ≤ n + 3 → i + j = cut1 n ph + 3 + k →
        (i + 1 == n + 3) = im → (j + 2 == n + 3) = jm →
        check6 (brVal k false false δ2 r2 b2) (brVal (k + 1) false false δ2 r2 b2) (brVal (k + 2) false jm δ2 r2 b2)
          (brVal (k + 3) im jm δ2 r2 b2) (brVal (k + 2) im false δ2 r2 b2) (brVal (k + 1) im false δ2 r2 b2) = true := by
      intro i j hi hj hij him hjm
      have h23 := hsix.1 i j hi hj
      rw [← check6_shift C1']
      have h23' : check6 (uAt up i j) (uAt up i (j + 1)) (uAt up i (j + 2))
          (uAt up (i + 1) (j + 2)) (uAt up (i + 1) (j + 1)) (uAt up (i + 1) j) = true :=
        decide_eq_true h23
      rw [hup_br i j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br i (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br i (j + 2) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 1) j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)] at h23'
      simp only [show i + j - (cut1 n ph + 3) = k by omega,
        show i + (j + 1) - (cut1 n ph + 3) = k + 1 by omega,
        show i + (j + 2) - (cut1 n ph + 3) = k + 2 by omega,
        show i + 1 + (j + 2) - (cut1 n ph + 3) = k + 3 by omega,
        show i + 1 + (j + 1) - (cut1 n ph + 3) = k + 2 by omega,
        show i + 1 + j - (cut1 n ph + 3) = k + 1 by omega,
        him, hjm, show (i == n + 3) = false by simp; omega,
        show (j == n + 3) = false by simp; omega,
        show (j + 1 == n + 3) = false by simp; omega] at h23'
      exact h23'
    have hwin_br32 : ∀ i j, i + 2 ≤ n + 3 → j + 1 ≤ n + 3 → i + j = cut1 n ph + 3 + k →
        (i + 2 == n + 3) = im → (j + 1 == n + 3) = jm →
        check6 (brVal k false false δ2 r2 b2) (brVal (k + 1) false jm δ2 r2 b2) (brVal (k + 2) false jm δ2 r2 b2)
          (brVal (k + 3) im jm δ2 r2 b2) (brVal (k + 2) im false δ2 r2 b2) (brVal (k + 1) false false δ2 r2 b2) = true := by
      intro i j hi hj hij him hjm
      have h32 := hsix.2 i j hi hj
      rw [← check6_shift C1']
      have h32' : check6 (uAt up i j) (uAt up i (j + 1)) (uAt up (i + 1) (j + 1))
          (uAt up (i + 2) (j + 1)) (uAt up (i + 2) j) (uAt up (i + 1) j) = true :=
        decide_eq_true h32
      rw [hup_br i j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br i (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 2) j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega),
        hup_br (i + 1) j (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)] at h32'
      simp only [show i + j - (cut1 n ph + 3) = k by omega,
        show i + (j + 1) - (cut1 n ph + 3) = k + 1 by omega,
        show i + 1 + (j + 1) - (cut1 n ph + 3) = k + 2 by omega,
        show i + 2 + (j + 1) - (cut1 n ph + 3) = k + 3 by omega,
        show i + 2 + j - (cut1 n ph + 3) = k + 2 by omega,
        show i + 1 + j - (cut1 n ph + 3) = k + 1 by omega,
        him, hjm, show (i == n + 3) = false by simp; omega,
        show (i + 1 == n + 3) = false by simp; omega,
        show (j == n + 3) = false by simp; omega] at h32'
      exact h32'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwin_br23 (cut1 n ph + 3 + k - n) n (by omega) (by omega) (by omega) (by simp; omega) (by simp),
        hwin_br32 (cut1 n ph + 3 + k - n) n (by omega) (by omega) (by omega) (by simp; omega) (by simp)⟩
    · exact ⟨hwin_br23 (n + 2) (cut1 n ph + 3 + k - (n + 2)) (by omega) (by omega) (by omega) (by simp) (by simp; omega),
        hwin_br32 (n + 1) (cut1 n ph + 3 + k - (n + 1)) (by omega) (by omega) (by omega) (by simp) (by simp; omega)⟩
    · exact ⟨hwin_br23 (cut1 n ph + 3 + k - (n + 1)) (n + 1) (by omega) (by omega) (by omega) (by simp; omega) (by simp),
        hwin_br32 (cut1 n ph + 3 + k - (n + 2)) (n + 2) (by omega) (by omega) (by omega) (by simp; omega) (by simp)⟩

lemma unsplice_splice {n ph : ℕ} (hn : 40 ≤ n) {u : Grid n} (hgd : globalDiag u true ph)
    (s1 s2 : Col × Col × Col) :
    unsplicePlus n ph (splicePlus n ph u s1 s2) = (u, s1, s2) := by
  have ⟨hd0a, hd0b, _⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, _⟩ := cut1_spec hn hgd.1
  set up := splicePlus n ph u s1 s2
  have hC0 : uAt up 0 (cut0 ph) = uAt u 0 (cut0 ph) := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_pos (by omega)]
  have hC0' : uAt up 0 (cut0 ph + 3) = uAt u 0 (cut0 ph) + s1.1 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_pos (by omega)]
    rw [show cut0 ph + 3 - 3 = cut0 ph by omega]
  have ha1 : uAt up 0 (cut0 ph + 2) = uAt u 0 (cut0 ph) + s1.2.1 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]
  have hb1 : uAt up (cut0 ph + 2) 0 = uAt u 0 (cut0 ph) + s1.2.2 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_pos rfl]
  have hC1' : uAt up (cut1 n ph + 3 - (n + 3 - 1)) (n + 3) = uAt u (cut1 n ph - (n - 1)) n + s1.1 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), if_pos (by omega)]
    rw [show cut1 n ph + 3 - (n + 3 - 1) = cut1 n ph - (n - 1) by omega, show n + 3 - 3 = n by omega]
  have hC1'' : uAt up (cut1 n ph + 6 - (n + 3 - 1)) (n + 3) = uAt u (cut1 n ph - (n - 1)) n + s1.1 + s2.1 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show cut1 n ph + 6 - (n + 3 - 1) - 3 = cut1 n ph - (n - 1) by omega, show n + 3 - 3 = n by omega]
  have hr2 : uAt up (cut1 n ph + 6 - (n + 3)) (n + 3) = uAt u (cut1 n ph - (n - 1)) n + s1.1 + s2.2.1 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]
  have hb2 : uAt up (n + 3) (cut1 n ph + 6 - (n + 3)) = uAt u (cut1 n ph - (n - 1)) n + s1.1 + s2.2.2 := by
    rw [uAt_splicePlus u s1 s2 (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]
  have hδ1 : uAt up 0 (cut0 ph + 3) - uAt up 0 (cut0 ph) = s1.1 := by rw [hC0', hC0]; abel
  have hδ2 : uAt up (cut1 n ph + 6 - (n + 3 - 1)) (n + 3) - uAt up (cut1 n ph + 3 - (n + 3 - 1)) (n + 3) = s2.1 := by
    rw [hC1'', hC1']; abel
  have hs1_eq : (unsplicePlus n ph up).2.1 = s1 := by
    rcases s1 with ⟨d, a, b⟩
    dsimp only [unsplicePlus]
    simp only [Prod.mk.injEq]
    refine ⟨by rw [hC0', hC0]; abel, by rw [ha1, hC0]; abel, by rw [hb1, hC0]; abel⟩
  have hs2_eq : (unsplicePlus n ph up).2.2 = s2 := by
    rcases s2 with ⟨d, r, b⟩
    dsimp only [unsplicePlus]
    simp only [Prod.mk.injEq]
    refine ⟨by rw [hC1'', hC1']; abel, by rw [hr2, hC1']; abel, by rw [hb2, hC1']; abel⟩
  have hu_eq : (unsplicePlus n ph up).1 = u := by
    funext R C
    have h1 := uAt_unsplicePlus (ph := ph) up (R := R.val) (C := C.val) R.isLt C.isLt
    rw [uAt_of_lt _ R.isLt C.isLt] at h1
    rw [h1]
    dsimp only
    rw [hδ1, hδ2]
    have huRC : u R C = uAt u R.val C.val := (uAt_of_lt u R.isLt C.isLt).symm
    rw [huRC]
    by_cases hle0 : R.val + C.val ≤ cut0 ph + 1
    · simp only [hle0, ↓reduceIte]
      rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]; simp [hle0]
    · by_cases hle1 : R.val + C.val ≤ cut1 n ph + 1
      · simp only [hle0, hle1, ↓reduceIte]
        by_cases hlt : R.val < C.val
        · simp only [hlt, ↓reduceIte]
          rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
          simp [show ¬ (R.val + (C.val + 3) ≤ cut0 ph + 1) by omega,
            show ¬ (R.val + (C.val + 3) = cut0 ph + 2) by omega,
            show R.val + (C.val + 3) ≤ cut1 n ph + 4 by omega, show R.val < C.val + 3 by omega]
        · simp only [hlt, ↓reduceIte]
          rw [uAt_splicePlus u s1 s2 (by omega) (by omega)]
          simp [show ¬ (R.val + 3 + C.val ≤ cut0 ph + 1) by omega,
            show ¬ (R.val + 3 + C.val = cut0 ph + 2) by omega,
            show R.val + 3 + C.val ≤ cut1 n ph + 4 by omega, show ¬ (R.val + 3 < C.val) by omega]
      · simp only [hle0, hle1, ↓reduceIte]
        rw [uAt_splicePlus u s1 s2 (by omega) (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show R.val + 3 - 3 = R.val by omega, show C.val + 3 - 3 = C.val by omega]
        abel
  exact Prod.ext hu_eq (Prod.ext hs1_eq hs2_eq)

lemma splice_unsplice {n ph : ℕ} (hn : 40 ≤ n) {up : Grid (n + 3)} (hgd : globalDiag up true ph) :
    let res := unsplicePlus n ph up
    splicePlus n ph res.1 res.2.1 res.2.2 = up := by
  have ⟨hd0a, hd0b, hd0m⟩ := cut0_spec hgd.1
  have ⟨hd1a, hd1b, hd1m⟩ := cut1_spec hn hgd.1
  have hTL0 := diag_const_TL hgd (by omega : 17 ≤ cut0 ph) (by omega) hd0m
  have hTL3 := diag_const_TL hgd (by omega : 17 ≤ cut0 ph + 3) (by omega) (by omega)
  have hBR3 := diag_const_BR hgd (by omega : (n + 3) + 8 ≤ cut1 n ph + 3) (by omega) (by omega)
  have hBR6 := diag_const_BR hgd (by omega : (n + 3) + 8 ≤ cut1 n ph + 6) (by omega) (by omega)
  dsimp only
  set u := (unsplicePlus n ph up).1
  set s1 := (unsplicePlus n ph up).2.1
  set s2 := (unsplicePlus n ph up).2.2
  set C0 := uAt up 0 (cut0 ph)
  set C0' := uAt up 0 (cut0 ph + 3)
  set δ1 := C0' - C0
  set C1' := uAt up (cut1 n ph + 3 - (n + 3 - 1)) (n + 3)
  set C1'' := uAt up (cut1 n ph + 6 - (n + 3 - 1)) (n + 3)
  set δ2 := C1'' - C1'
  have hC0_u : uAt u 0 (cut0 ph) = C0 := by
    rw [uAt_unsplicePlus up (by omega) (by omega), if_pos (by omega)]
  have hC1_u : uAt u (cut1 n ph - (n - 1)) n = C1' - δ1 := by
    rw [uAt_unsplicePlus up (by omega) (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    rw [show cut1 n ph - (n - 1) = cut1 n ph + 3 - (n + 3 - 1) by omega]
  funext R C
  have hsp := uAt_splicePlus (ph := ph) u s1 s2 (R := R.val) (C := C.val) R.isLt C.isLt
  rw [uAt_of_lt _ R.isLt C.isLt] at hsp
  rw [hsp]
  dsimp only
  rw [hC0_u, hC1_u]
  have hupRC : up R C = uAt up R.val C.val := (uAt_of_lt up R.isLt C.isLt).symm
  rw [hupRC]
  by_cases h1 : R.val + C.val ≤ cut0 ph + 1
  · simp only [h1, ↓reduceIte]
    rw [uAt_unsplicePlus up (by omega) (by omega)]; simp [h1]
  · by_cases h2 : R.val + C.val = cut0 ph + 2
    · rw [if_neg h1, if_pos h2]
      by_cases hR0 : R.val = 0
      · rw [if_pos hR0, hR0, show C.val = cut0 ph + 2 by omega]
        dsimp only [s1, unsplicePlus, C0]; abel
      · by_cases hC0 : C.val = 0
        · rw [if_neg hR0, if_pos hC0, hC0, show R.val = cut0 ph + 2 by omega]
          dsimp only [s1, unsplicePlus, C0]; abel
        · rw [if_neg hR0, if_neg hC0]
          exact (hTL0 R.val C.val (Or.inr (Or.inr ⟨h2, by omega, by omega⟩))).symm
    · by_cases h3 : R.val + C.val ≤ cut1 n ph + 4
      · simp only [h1, h2, h3, ↓reduceIte]
        by_cases hlt : R.val < C.val
        · simp only [hlt, ↓reduceIte]
          rw [uAt_unsplicePlus up (by omega) (by omega)]
          by_cases hlo : R.val + (C.val - 3) ≤ cut0 ph + 1
          · simp only [hlo, ↓reduceIte]
            have h0 := hTL0 R.val (C.val - 3) (by omega)
            have h3' := hTL3 R.val C.val (by omega)
            rw [h0, h3']; dsimp only [s1, unsplicePlus, C0, C0']; abel
          · have hhi : R.val + (C.val - 3) ≤ cut1 n ph + 1 := by omega
            simp only [hlo, hhi, ↓reduceIte]
            by_cases hlt2 : R.val < C.val - 3
            · simp only [hlt2, ↓reduceIte, show C.val - 3 + 3 = C.val by omega]
              dsimp only [s1, unsplicePlus]; abel
            · simp only [hlt2, ↓reduceIte]
              have hmid := diag_const_interior hgd (R1 := R.val + 3) (C1 := C.val - 3) (R2 := R.val) (C2 := C.val)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [hmid]; dsimp only [s1, unsplicePlus]; abel
        · simp only [hlt, ↓reduceIte]
          rw [uAt_unsplicePlus up (by omega) (by omega)]
          by_cases hlo : R.val - 3 + C.val ≤ cut0 ph + 1
          · simp only [hlo, ↓reduceIte]
            have h0 := hTL0 (R.val - 3) C.val (by omega)
            have h3' := hTL3 R.val C.val (by omega)
            rw [h0, h3']; dsimp only [s1, unsplicePlus, C0, C0']; abel
          · have hhi : R.val - 3 + C.val ≤ cut1 n ph + 1 := by omega
            simp only [hlo, hhi, ↓reduceIte]
            by_cases hlt2 : R.val - 3 < C.val
            · simp only [hlt2, ↓reduceIte]
              have hmid := diag_const_interior hgd (R1 := R.val - 3) (C1 := C.val + 3) (R2 := R.val) (C2 := C.val)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [hmid]; dsimp only [s1, unsplicePlus]; abel
            · simp only [hlt2, ↓reduceIte, show R.val - 3 + 3 = R.val by omega]
              dsimp only [s1, unsplicePlus]; abel
      · by_cases h5 : R.val + C.val = cut1 n ph + 5
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h5]
          have h3' := hBR3 R.val C.val (by omega) (by omega) (Or.inr (Or.inr h5))
          rw [h3']; dsimp only [s1, unsplicePlus, C1', δ1]; abel
        · by_cases h6 : R.val + C.val = cut1 n ph + 6
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h5, if_pos h6]
            by_cases hCm : C.val = n + 3
            · rw [if_pos hCm, hCm, show R.val = cut1 n ph + 6 - (n + 3) by omega]
              dsimp only [s1, s2, unsplicePlus, C1', δ1]; abel
            · by_cases hRm : R.val = n + 3
              · rw [if_neg hCm, if_pos hRm, hRm, show C.val = cut1 n ph + 6 - (n + 3) by omega]
                dsimp only [s1, s2, unsplicePlus, C1', δ1]; abel
              · rw [if_neg hCm, if_neg hRm]
                have h6' := hBR6 R.val C.val (by omega) (by omega) (Or.inl ⟨h6, by omega, by omega⟩)
                rw [h6']; dsimp only [s1, s2, unsplicePlus, C1', C1'', δ1]; abel
          · simp only [h1, h2, h3, h5, h6, ↓reduceIte]
            rw [uAt_unsplicePlus up (by omega) (by omega)]
            have hn0 : ¬ (R.val - 3 + (C.val - 3) ≤ cut0 ph + 1) := by omega
            simp only [hn0, ↓reduceIte]
            by_cases hle1 : R.val - 3 + (C.val - 3) ≤ cut1 n ph + 1
            · simp only [hle1, ↓reduceIte]
              have h6' := hBR6 R.val C.val (by omega) (by omega) (Or.inr (Or.inl (by omega)))
              by_cases hlt : R.val - 3 < C.val - 3
              · simp only [hlt, ↓reduceIte]
                have h3' := hBR3 (R.val - 3) (C.val - 3 + 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
                rw [h3', h6']; dsimp only [s1, s2, unsplicePlus, C1', C1'']; abel
              · simp only [hlt, ↓reduceIte]
                have h3' := hBR3 (R.val - 3 + 3) (C.val - 3) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
                rw [h3', h6']; dsimp only [s1, s2, unsplicePlus, C1', C1'']; abel
            · simp only [hle1, ↓reduceIte, show R.val - 3 + 3 = R.val by omega, show C.val - 3 + 3 = C.val by omega]
              dsimp only [s1, s2, unsplicePlus]; abel

/-!
## Part 7: Counting bijection for both diagonal signs and bridge to OMA.R_oeis_a206198_R1.H2
-/

abbrev Mask := Bool → Bool → Fin 7 → Fin 7 → Bool

def flipMask (mask : Mask) : Mask :=
  fun bottom right r c => mask bottom (!right) r ⟨6 - c.val, by omega⟩

def flipHNorm {k : ℕ} (u : Grid k) : Grid k :=
  shiftConst (-(flipH u 0 0)) (flipH u)

lemma flipHNorm_zero {k : ℕ} (u : Grid k) : flipHNorm u 0 0 = 0 := by
  simp [flipHNorm, shiftConst]

lemma flipHNorm_good {k : ℕ} {u : Grid k} (hg : Good u) : Good (flipHNorm u) :=
  good_shiftConst _ (good_flipH hg)

lemma flipHNorm_invol {k : ℕ} {u : Grid k} (h0 : u 0 0 = 0) : flipHNorm (flipHNorm u) = u := by
  funext r c
  simp only [flipHNorm, shiftConst, flipH, Fin.rev_rev, neg_add_rev, neg_neg]
  rw [h0]
  abel

lemma flipHNorm_cornerMask {k : ℕ} (hk : 7 ≤ k) (u : Grid k) :
    myCornerMask (flipHNorm u) = flipMask (myCornerMask u) := by
  funext bottom right r c
  dsimp only [flipMask]
  rw [myCornerMask_eq_isOne hk, myCornerMask_eq_isOne hk]
  congr 1
  simp only [flipHNorm]
  rw [isOne_shiftConst _ _ (by cases bottom <;> simp <;> omega) (by cases right <;> simp <;> omega),
    isOne_flipH _ (by cases bottom <;> simp <;> omega) (by cases right <;> simp <;> omega)]
  congr 1
  cases right <;> simp <;> omega

lemma flipHNorm_globalDiag {k ph : ℕ} {u : Grid k} (hgd : globalDiag u false ph) :
    globalDiag (flipHNorm u) true ((ph + k - 1) % 3) := by
  have hph := hgd.1
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  intro r c hr hc hzone
  simp only [flipHNorm]
  rw [isOne_shiftConst _ _ hr hc, isOne_flipH _ hr hc]
  have hzone' : (3 ≤ r ∧ r + 4 ≤ k ∧ 3 ≤ k - 1 - c ∧ (k - 1 - c) + 4 ≤ k) ∨
      (9 ≤ r ∧ r + 10 ≤ k) ∨ (9 ≤ k - 1 - c ∧ (k - 1 - c) + 10 ≤ k) := by omega
  rw [hgd.2 r (k - 1 - c) hr (by omega) hzone']
  unfold diagBit
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [bne_eq_bne_iff]
  omega

open Classical in
lemma card_plus_phase {n ph : ℕ} (hn : 40 ≤ n) (hph : ph < 3) (mask : Mask) :
    (Finset.univ.filter fun up : Grid (n + 3) =>
      up 0 0 = 0 ∧ Good up ∧ myCornerMask up = mask ∧ globalDiag up true ph).card =
    100 * (Finset.univ.filter fun u : Grid n =>
      u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ globalDiag u true ph).card := by
  set S_n := Finset.univ.filter fun u : Grid n =>
    u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ globalDiag u true ph
  set S_m := Finset.univ.filter fun up : Grid (n + 3) =>
    up 0 0 = 0 ∧ Good up ∧ myCornerMask up = mask ∧ globalDiag up true ph
  have hbij : S_m.card = (S_n ×ˢ (TLSteps ×ˢ BRSteps)).card := by
    refine (Finset.card_bij (fun p _ => splicePlus n ph p.1 p.2.1 p.2.2) ?_ ?_ ?_).symm
    · intro ⟨u, s1, s2⟩ hp
      simp only [Finset.mem_product, S_n, S_m, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨hu0, hug, hum, hugd⟩, hs1, hs2⟩ := hp
      exact ⟨(splicePlus_zero hph u s1 s2).trans hu0, splicePlus_good hn hug hugd hs1 hs2,
        (splicePlus_cornerMask hn hph u s1 s2).trans hum, splicePlus_globalDiag hn hug hugd hs1 hs2⟩
    · intro ⟨u1, s1a, s2a⟩ hp1 ⟨u2, s1b, s2b⟩ hp2 heq
      simp only [Finset.mem_product, S_n, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h1 := unsplice_splice hn hp1.1.2.2.2 s1a s2a
      have h2 := unsplice_splice hn hp2.1.2.2.2 s1b s2b
      rw [heq] at h1
      exact h1.symm.trans h2
    · intro up hup
      simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and] at hup
      obtain ⟨hup0, hupg, hupm, hupgd⟩ := hup
      refine ⟨unsplicePlus n ph up, ?_, splice_unsplice hn hupgd⟩
      simp only [Finset.mem_product, S_n, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsteps := unsplicePlus_steps_mem hn hupg hupgd
      exact ⟨⟨(unsplicePlus_zero hph up).trans hup0, unsplicePlus_good hn hupg hupgd,
        (unsplicePlus_cornerMask hn hph up).trans hupm, unsplicePlus_globalDiag hn hupg hupgd⟩,
        hsteps.1, hsteps.2⟩
  rw [hbij, Finset.card_product, Finset.card_product, TLSteps_card, BRSteps_card]
  ring

open Classical in
lemma card_plus {n : ℕ} (hn : 40 ≤ n) (mask : Mask) :
    (Finset.univ.filter fun up : Grid (n + 3) =>
      up 0 0 = 0 ∧ Good up ∧ myCornerMask up = mask ∧ ∃ ph, globalDiag up true ph).card =
    100 * (Finset.univ.filter fun u : Grid n =>
      u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ ∃ ph, globalDiag u true ph).card := by
  have hsplit : ∀ k : ℕ, 40 ≤ k →
      (Finset.univ.filter fun u : Grid k =>
        u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ ∃ ph, globalDiag u true ph).card =
      ∑ ph ∈ Finset.range 3,
        (Finset.univ.filter fun u : Grid k =>
          u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ globalDiag u true ph).card := by
    intro k hk
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨h0, hg, hm, ph, hgd⟩; exact ⟨ph, hgd.1, h0, hg, hm, hgd⟩
      · rintro ⟨ph, _, h0, hg, hm, hgd⟩; exact ⟨h0, hg, hm, ph, hgd⟩
    · intro ph1 _ ph2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨s, ph, _, huniq⟩ := exists_unique_globalDiag hk h1.2.1
      have e1 := (huniq true ph1 h1.2.2.2).2
      have e2 := (huniq true ph2 h2.2.2.2).2
      exact hne (e1.trans e2.symm)
  rw [hsplit (n + 3) (by omega), hsplit n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ph hph
  exact card_plus_phase hn (Finset.mem_range.mp hph) mask

open Classical in
lemma card_minus_eq_plus {k : ℕ} (hk : 40 ≤ k) (mask : Mask) :
    (Finset.univ.filter fun u : Grid k =>
      u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ ∃ ph, globalDiag u false ph).card =
    (Finset.univ.filter fun u : Grid k =>
      u 0 0 = 0 ∧ Good u ∧ myCornerMask u = flipMask mask ∧ ∃ ph, globalDiag u true ph).card := by
  refine Finset.card_bij (fun u _ => flipHNorm u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨_, hg, hm, ph, hgd⟩ := hu
    exact ⟨flipHNorm_zero u, flipHNorm_good hg, (flipHNorm_cornerMask (by omega) u).trans (by rw [hm]),
      (ph + k - 1) % 3, flipHNorm_globalDiag hgd⟩
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    have h1 := flipHNorm_invol hu1.1
    have h2 := flipHNorm_invol hu2.1
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hv0, hvg, hvm, ph, hvgd⟩ := hv
    refine ⟨flipHNorm v, ?_, flipHNorm_invol hv0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmask : myCornerMask (flipHNorm v) = mask := by
      rw [flipHNorm_cornerMask (by omega) v, hvm]
      funext bottom right r c
      simp [flipMask, show 6 - (6 - c.val) = c.val by omega]
    have hgd_f : ∃ ph', globalDiag (flipHNorm v) false ph' := by
      have hph := hvgd.1
      refine ⟨(ph + 2 * (k - 1)) % 3, Nat.mod_lt _ (by omega), ?_⟩
      intro r c hr hc hzone
      simp only [flipHNorm]
      rw [isOne_shiftConst _ _ hr hc, isOne_flipH _ hr hc]
      have hzone' : (3 ≤ r ∧ r + 4 ≤ k ∧ 3 ≤ k - 1 - c ∧ (k - 1 - c) + 4 ≤ k) ∨
          (9 ≤ r ∧ r + 10 ≤ k) ∨ (9 ≤ k - 1 - c ∧ (k - 1 - c) + 10 ≤ k) := by omega
      rw [hvgd.2 r (k - 1 - c) hr (by omega) hzone']
      unfold diagBit
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [bne_eq_bne_iff]
      omega
    exact ⟨flipHNorm_zero v, flipHNorm_good hvg, hmask, hgd_f⟩

open Classical in
lemma main_card_step (n : ℕ) (hn : 40 ≤ n) (mask : Mask) :
    (Finset.univ.filter fun u : Grid (n + 3) => u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask).card =
      100 * (Finset.univ.filter fun u : Grid n => u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask).card := by
  have hsplit : ∀ k : ℕ, 40 ≤ k →
      (Finset.univ.filter fun u : Grid k => u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask).card =
      (Finset.univ.filter fun u : Grid k =>
        u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ ∃ ph, globalDiag u true ph).card +
      (Finset.univ.filter fun u : Grid k =>
        u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask ∧ ∃ ph, globalDiag u false ph).card := by
    intro k hk
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h0, hg, hm⟩
        obtain ⟨s, ph, hgd, _⟩ := exists_unique_globalDiag hk hg
        cases s
        · exact Or.inr ⟨h0, hg, hm, ph, hgd⟩
        · exact Or.inl ⟨h0, hg, hm, ph, hgd⟩
      · rintro (⟨h0, hg, hm, _⟩ | ⟨h0, hg, hm, _⟩) <;> exact ⟨h0, hg, hm⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨s, ph, _, huniq⟩ := exists_unique_globalDiag hk h1.2.1
      obtain ⟨ph1, hgd1⟩ := h1.2.2.2
      obtain ⟨ph2, hgd2⟩ := h2.2.2.2
      have e1 := (huniq true ph1 hgd1).1
      have e2 := (huniq false ph2 hgd2).1
      exact Bool.noConfusion (e1.trans e2.symm)
  rw [hsplit (n + 3) (by omega), hsplit n hn,
    card_minus_eq_plus (by omega) mask, card_minus_eq_plus hn mask,
    card_plus hn mask, card_plus hn (flipMask mask)]
  ring

open Classical in
lemma bridge_to_H2 : OMA.R_oeis_a206198_R1.H2 := by
  intro n hn mask
  dsimp only
  trans (Finset.univ.filter fun u : Grid (n + 3) => u 0 0 = 0 ∧ Good u ∧ myCornerMask u = mask).card
  · refine (Finset.card_bij (fun u _ => (myAcross u, myDown u)) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨⟨ClockwiseLift.grad_closed u, (ClockwiseLift.good_gradient u).mp hu.2.1⟩, hu.2.2⟩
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
        have hd : myDown (myLift 0 p.1 p.2) = p.2 := ClockwiseLift.lift_down 0 p.1 p.2 hp.1.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h0, (ClockwiseLift.good_gradient _).mpr ?_, ?_⟩
        · exact Eq.mp (congr (congrArg _ ha.symm) hd.symm) hp.1.2
        · refine (?_ : myCornerMask (myLift 0 p.1 p.2) = _).trans hp.2
          funext bottom right r c
          dsimp only [myCornerMask]
          rw [ha, hd]
          rfl
      · exact Prod.ext (ClockwiseLift.lift_across 0 p.1 p.2) (ClockwiseLift.lift_down 0 p.1 p.2 hp.1.1)
  · rw [main_card_step n hn mask]
    congr 1
    refine Finset.card_bij (fun u _ => (myAcross u, myDown u)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨⟨ClockwiseLift.grad_closed u, (ClockwiseLift.good_gradient u).mp hu.2.1⟩, hu.2.2⟩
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
        have hd : myDown (myLift 0 p.1 p.2) = p.2 := ClockwiseLift.lift_down 0 p.1 p.2 hp.1.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h0, (ClockwiseLift.good_gradient _).mpr ?_, ?_⟩
        · exact Eq.mp (congr (congrArg _ ha.symm) hd.symm) hp.1.2
        · refine (?_ : myCornerMask (myLift 0 p.1 p.2) = _).trans hp.2
          funext bottom right r c
          dsimp only [myCornerMask]
          rw [ha, hd]
          rfl
      · exact Prod.ext (ClockwiseLift.lift_across 0 p.1 p.2) (ClockwiseLift.lift_down 0 p.1 p.2 hp.1.1)

end Proof_oeis_a206198_R1_H2

theorem OMA.solution : OMA.R_oeis_a206198_R1.H2 :=
  Proof_oeis_a206198_R1_H2.bridge_to_H2
