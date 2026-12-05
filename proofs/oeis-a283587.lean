import OMAStatements.S_oeis_a283587

/-! Colin Barker's generating function and recurrence for OEIS A283587 (Rule 654, x-axis from the left edge to
the origin, read in base 2). The automaton part (the verified grids, the 16-periodic front, the strip
invariant, `a_origin`, `diffStep` and its 8-periodicity) is copied from the merged proofs/oeis-a283585.lean
(same rule and cells, read in base 10); only the base of the readout changes. -/


-- Problem: A283587: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 654', based on the 5-celled von Neumann neighborhood.
-- Upstream: formal-conjectures statements/oeis-a283587.lean:0 (declaration OMA.S_oeis_a283587.main)
-- Reuses the symmetric half-grid moving-window and single-pass kernel-verification strategy from @yugo19787's Rule 670 and Rule 185 proofs.
-- Credit: @yugo19787
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a283587

namespace Rule654

def update (c e w n s : Bool) : Bool :=
  (654 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem cell_step (t : ℕ) (x y : ℤ) :
    cell 654 (t + 1) x y =
      update (cell 654 t x y) (cell 654 t (x + 1) y) (cell 654 t (x - 1) y)
        (cell 654 t x (y + 1)) (cell 654 t x (y - 1)) := rfl

theorem outside (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) :
    cell 654 t x y = false := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, decide_eq_false_iff_not]
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ t ih =>
    have hx₁ : |x| ≤ |x + 1| + 1 := by
      simpa using (abs_sub (x + 1) (1 : ℤ))
    have hx₂ : |x| ≤ |x - 1| + 1 := by
      simpa using (abs_add_le (x - 1) (1 : ℤ))
    have hy₁ : |y| ≤ |y + 1| + 1 := by
      simpa using (abs_sub (y + 1) (1 : ℤ))
    have hy₂ : |y| ≤ |y - 1| + 1 := by
      simpa using (abs_add_le (y - 1) (1 : ℤ))
    rw [cell_step, ih x y (by omega), ih (x + 1) y (by omega),
      ih (x - 1) y (by omega), ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
    rfl

theorem reflectX (t : ℕ) (x y : ℤ) : cell 654 t (-x) y = cell 654 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    rw [cell_step, cell_step, show -x + 1 = -(x - 1) by omega,
      show -x - 1 = -(x + 1) by omega, ih, ih, ih, ih, ih]
    unfold update
    rw [add_comm (cell 654 t (x - 1) y).toNat (cell 654 t (x + 1) y).toNat]

theorem swapXY (t : ℕ) (x y : ℤ) : cell 654 t x y = cell 654 t y x := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    rw [cell_step, cell_step, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y + 1), ih x (y - 1)]
    unfold update
    ac_rfl

theorem reflectY (t : ℕ) (x y : ℤ) : cell 654 t x (-y) = cell 654 t x y := by
  rw [swapXY t x (-y), reflectX, swapXY t y x]

-- Use distance from the east front as the horizontal coordinate.
def front (t : ℕ) (k y : ℤ) : Bool := cell 654 t ((t : ℤ) - k) y

theorem front_off (t : ℕ) (k y : ℤ) (h : k < |y|) : front t k y = false := by
  apply outside
  have := le_abs_self ((t : ℤ) - k)
  omega

theorem front_abs (t : ℕ) (k y : ℤ) : front t k |y| = front t k y := by
  by_cases h : 0 ≤ y
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (by omega)]
    exact reflectY _ _ _

theorem front_step (t : ℕ) (k y : ℤ) :
    front (t + 1) k y = update (front t (k - 1) y) (front t (k - 2) y) (front t k y)
      (front t (k - 1) (y + 1)) (front t (k - 1) (y - 1)) := by
  unfold front
  rw [cell_step]
  push_cast
  congr 1 <;> congr 1 <;> omega

abbrev Grid := Array (Array Bool)

-- Symmetric half-grid: row k stores y ∈ [0, k] using y.natAbs.
def makeGrid (cap : ℕ) (f : ℤ → ℤ → Bool) : Grid :=
  Array.ofFn fun k : Fin (cap + 1) =>
    Array.ofFn fun j : Fin (k.val + 1) => f (k.val : ℤ) (j.val : ℤ)

def readGrid (cap : ℕ) (g : Grid) (k y : ℤ) : Bool :=
  if 0 ≤ k ∧ k ≤ (cap : ℤ) ∧ |y| ≤ k then
    ((g[k.toNat]?).getD #[])[y.natAbs]?.getD false
  else false

theorem read_make (cap : ℕ) (f : ℤ → ℤ → Bool) (k y : ℤ)
    (hk : k ≤ (cap : ℤ)) (hy : |y| ≤ k) :
    readGrid cap (makeGrid cap f) k y = f k |y| := by
  have h0 : 0 ≤ k := (abs_nonneg y).trans hy
  have hk' : k.toNat < cap + 1 := by omega
  have hc : (y.natAbs : ℤ) = |y| := by simp
  have hy' : y.natAbs < k.toNat + 1 := by omega
  simp [readGrid, makeGrid, h0, hk, hy, hk', hy']

def advance (cap : ℕ) (g : Grid) : Grid :=
  makeGrid cap fun k y =>
    update (readGrid cap g (k - 1) y) (readGrid cap g (k - 2) y) (readGrid cap g k y)
      (readGrid cap g (k - 1) (y + 1)) (readGrid cap g (k - 1) (y - 1))

def grid (cap : ℕ) : ℕ → Grid
  | 0 => makeGrid cap fun k y => decide (k = 0 ∧ y = 0)
  | t + 1 => advance cap (grid cap t)

theorem grid_correct (cap t : ℕ) (k y : ℤ) (hk : k ≤ (cap : ℤ)) :
    readGrid cap (grid cap t) k y = front t k y := by
  induction t generalizing k y with
  | zero =>
    by_cases hy : |y| ≤ k
    · rw [grid, read_make cap _ k y hk hy]
      simp [front, cell]
    · rw [front_off _ _ _ (by omega)]
      simp [readGrid, hy]
  | succ t ih =>
    by_cases hy : |y| ≤ k
    · rw [grid, advance, read_make cap _ k y hk hy, ← front_abs (t + 1) k y,
        front_step, ih (k - 1) |y| (by omega), ih (k - 2) |y| (by omega), ih k |y| hk,
        ih (k - 1) (|y| + 1) (by omega), ih (k - 1) (|y| - 1) (by omega)]
    · rw [front_off _ _ _ (by omega)]
      simp [readGrid, hy]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem cycle7 : grid 7 15 = grid 7 7 := by decide +kernel

theorem grid7_period (t : ℕ) (ht : 7 ≤ t) : grid 7 (t + 8) = grid 7 t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht' : 7 ≤ t
    · change advance 7 (grid 7 (t + 8)) = advance 7 (grid 7 t)
      rw [ih ht']
    · have h : t + 1 = 7 := by omega
      change grid 7 ((t + 1) + 8) = grid 7 (t + 1)
      rw [h]
      exact cycle7

theorem front_eight7 (t k : ℕ) (ht : 7 ≤ t) (hk : k ≤ 7) :
    front (t + 8) k 0 = front t k 0 := by
  rw [← grid_correct 7 (t + 8) k 0 (by exact_mod_cast hk),
    ← grid_correct 7 t k 0 (by exact_mod_cast hk), grid7_period t ht]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem cycle10 : grid 10 26 = grid 10 10 := by decide +kernel

theorem grid10_period (t : ℕ) (ht : 10 ≤ t) : grid 10 (t + 16) = grid 10 t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht' : 10 ≤ t
    · change advance 10 (grid 10 (t + 16)) = advance 10 (grid 10 t)
      rw [ih ht']
    · have h : t + 1 = 10 := by omega
      change grid 10 ((t + 1) + 16) = grid 10 (t + 1)
      rw [h]
      exact cycle10

def phase10 (t : ℕ) : ℕ := 10 + (t - 10) % 16

theorem grid10_phase (t : ℕ) (ht : 10 ≤ t) : grid 10 t = grid 10 (phase10 t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < 26
    · have he : phase10 t = t := by unfold phase10; omega
      rw [he]
    · have hp := grid10_period (t - 16) (by omega)
      have hsum : t - 16 + 16 = t := by omega
      have hph : phase10 (t - 16) = phase10 t := by unfold phase10; omega
      rw [hsum] at hp
      rw [hp, ih (t - 16) (by omega) (by omega), hph]

theorem front_phase10 (t : ℕ) (ht : 10 ≤ t) (k y : ℤ) (hk : k ≤ 10) :
    front t k y = front (phase10 t) k y := by
  rw [← grid_correct 10 t k y hk, ← grid_correct 10 (phase10 t) k y hk, grid10_phase t ht]

-- Interior spatial period 8 in rows y = 0..3.
def band (x y : ℤ) : Bool :=
  let bits : ℕ := if y = 0 then 171 else if y = 1 then 85 else if y = 2 then 186 else 85
  bits.testBit (x % 8).toNat

theorem band_congr (x z y : ℤ) (h : x % 8 = z % 8) : band x y = band z y := by
  simp [band, h]

def inMask (x y : ℤ) : Bool :=
  decide (0 ≤ y ∧ y ≤ 2) || (decide (y = 3) && decide (x % 8 ≠ 4))

theorem inMask_congr (x z y : ℤ) (h : x % 8 = z % 8) : inMask x y = inMask z y := by
  simp [inMask, h]

def left (x : ℤ) : ℤ := if x = 0 then 1 else x - 1

theorem band_one_seven : ∀ y : Fin 4, band 1 (y.val : ℤ) = band 7 (y.val : ℤ) := by decide

theorem band_left (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y ∧ y ≤ 3) :
    band (left x) y = band (x - 1) y := by
  by_cases h0 : x = 0
  · subst x
    simp only [left, ↓reduceIte]
    let yi : Fin 4 := ⟨y.toNat, by omega⟩
    have hyi : (yi.val : ℤ) = y := by dsimp [yi]; omega
    rw [← hyi, band_one_seven yi]
    apply band_congr
    omega
  · simp [left, h0]

theorem inMask_left (x y : ℤ) :
    inMask (left x) y = inMask (x - 1) y := by
  by_cases h0 : x = 0
  · rw [h0]
    simp [left, inMask]
  · simp [left, h0]

def bandLocalOk (xm : Fin 8) (y : Fin 4) (be bw bu : Bool) : Bool :=
  if inMask (xm.val : ℤ) (y.val : ℤ) then
    let cen := band xm.val y.val
    let east := if inMask ((xm.val : ℤ) + 1) y.val then band (xm.val + 1) y.val else be
    let west := if inMask ((xm.val : ℤ) - 1) y.val then band (xm.val - 1) y.val else bw
    let down := band xm.val (if y.val = 0 then 1 else (y.val : ℤ) - 1)
    let up := if inMask xm.val ((y.val : ℤ) + 1) then band xm.val ((y.val : ℤ) + 1) else bu
    update cen east west up down == cen
  else true

theorem localTable : ∀ (xm : Fin 8) (y : Fin 4) (be bw bu : Bool),
    bandLocalOk xm y be bw bu = true := by decide

theorem band_local (x y : ℤ) (hx : 0 ≤ x) (hm : inMask x y = true) (east west up : Bool)
    (heast : inMask (x + 1) y = true → east = band (x + 1) y)
    (hwest : inMask (left x) y = true → west = band (left x) y)
    (hup : inMask x (y + 1) = true → up = band x (y + 1)) :
    update (band x y) east west up
      (band x (if y = 0 then 1 else y - 1)) = band x y := by
  have hy : 0 ≤ y ∧ y ≤ 3 := by
    simp only [inMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    omega
  let xi : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  let yi : Fin 4 := ⟨y.toNat, by omega⟩
  have hxi : (xi.val : ℤ) = x % 8 := by dsimp [xi]; omega
  have hyi : (yi.val : ℤ) = y := by dsimp [yi]; omega
  have hloc := localTable xi yi east west up
  have hmx : inMask (xi.val : ℤ) (yi.val : ℤ) = true := by
    rw [hxi, hyi, inMask_congr (x % 8) x y (by omega)]
    exact hm
  simp only [bandLocalOk, hmx, ↓reduceIte] at hloc
  have hbeq := beq_iff_eq.mp hloc
  rw [hxi, hyi] at hbeq
  have hc : band (x % 8) y = band x y := band_congr _ _ _ (by omega)
  have he : (if inMask (x % 8 + 1) y = true then band (x % 8 + 1) y else east) = east := by
    rw [inMask_congr (x % 8 + 1) (x + 1) y (by omega)]
    by_cases hme : inMask (x + 1) y = true
    · simp only [hme, ↓reduceIte]
      rw [heast hme]
      exact band_congr _ _ _ (by omega)
    · simp [hme]
  have hw : (if inMask (x % 8 - 1) y = true then band (x % 8 - 1) y else west) = west := by
    rw [inMask_congr (x % 8 - 1) (x - 1) y (by omega), ← inMask_left x y]
    by_cases hmw : inMask (left x) y = true
    · simp only [hmw, ↓reduceIte]
      rw [hwest hmw, band_left x y hx hy]
      exact band_congr _ _ _ (by omega)
    · simp [hmw]
  have hd : band (x % 8) (if y = 0 then 1 else y - 1) =
      band x (if y = 0 then 1 else y - 1) := band_congr _ _ _ (by omega)
  have hup' : (if inMask (x % 8) (y + 1) = true then band (x % 8) (y + 1) else up) = up := by
    rw [inMask_congr (x % 8) x (y + 1) (by omega)]
    by_cases hmu : inMask x (y + 1) = true
    · simp only [hmu, ↓reduceIte]
      rw [hup hmu]
      exact band_congr _ _ _ (by omega)
    · simp [hmu]
  have hy0 : ((yi.val = 0) ↔ (y = 0)) := by dsimp [yi]; omega
  simp only [hy0] at hbeq
  rw [hc, he, hw, hd, hup'] at hbeq
  exact hbeq

def checkAt10 (t : ℕ) (g : Grid) : Bool :=
  (readGrid 10 g 8 0 == band ((t : ℤ) - 8) 0) &&
  (readGrid 10 g 9 0 == band ((t : ℤ) - 9) 0) &&
  (if t = 10 then (List.range 4).all fun y => readGrid 10 g 9 (y : ℤ) == band 1 (y : ℤ) else true) &&
  (List.range 4).all fun y =>
    let yi : ℤ := (y : ℤ)
    let x : ℤ := (t : ℤ) - 10
    if inMask x yi then
      (readGrid 10 g 10 yi == band x yi) &&
      ([false, true].all fun bw =>
        [false, true].all fun bu =>
          let cen := band x yi
          let east := readGrid 10 g 9 yi
          let west := if inMask (x - 1) yi then band (x - 1) yi else bw
          let down := band x (if y = 0 then 1 else yi - 1)
          let up := if inMask x (yi + 1) then band x (yi + 1) else bu
          update cen east west up down == cen)
    else true

def checkLoop10 : ℕ → ℕ → Grid → Bool
  | 0, _, _ => true
  | fuel + 1, t, g => checkAt10 t g && checkLoop10 fuel (t + 1) (advance 10 g)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem loop10_verified : checkLoop10 16 10 (grid 10 10) = true := by decide +kernel

theorem loop10_at (fuel start t : ℕ) (ht : start ≤ t) (hl : t < start + fuel)
    (h : checkLoop10 fuel start (grid 10 start) = true) :
    checkAt10 t (grid 10 t) = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have hs := Bool.and_eq_true_iff.mp h
    by_cases he : t = start
    · subst t; exact hs.1
    · exact ih (start + 1) (by omega) (by omega) hs.2

theorem front8_eq (t : ℕ) (ht : 10 ≤ t) : front t 8 0 = band ((t : ℤ) - 8) 0 := by
  have hp : 10 ≤ phase10 t ∧ phase10 t < 26 := by unfold phase10; omega
  have h1 := loop10_at 16 10 (phase10 t) hp.1 hp.2 loop10_verified
  simp only [checkAt10, Bool.and_eq_true_iff] at h1
  have h2 := beq_iff_eq.mp h1.1.1.1
  rw [grid_correct 10 (phase10 t) 8 0 (by norm_num), ← front_phase10 t ht 8 0 (by norm_num)] at h2
  rw [h2]
  apply band_congr
  have hm : t = phase10 t + 16 * ((t - 10) / 16) := by
    have := Nat.mod_add_div (t - 10) 16
    unfold phase10; omega
  omega

theorem front9_eq (t : ℕ) (ht : 10 ≤ t) : front t 9 0 = band ((t : ℤ) - 9) 0 := by
  have hp : 10 ≤ phase10 t ∧ phase10 t < 26 := by unfold phase10; omega
  have h1 := loop10_at 16 10 (phase10 t) hp.1 hp.2 loop10_verified
  simp only [checkAt10, Bool.and_eq_true_iff] at h1
  have h2 := beq_iff_eq.mp h1.1.1.2
  rw [grid_correct 10 (phase10 t) 9 0 (by norm_num), ← front_phase10 t ht 9 0 (by norm_num)] at h2
  rw [h2]
  apply band_congr
  have hm : t = phase10 t + 16 * ((t - 10) / 16) := by
    have := Nat.mod_add_div (t - 10) 16
    unfold phase10; omega
  omega

theorem front10_9_eq (y : ℤ) (hy : 0 ≤ y ∧ y ≤ 3) : front 10 9 y = band 1 y := by
  have h1 := loop10_at 16 10 10 (by omega) (by omega) loop10_verified
  simp only [checkAt10, Bool.and_eq_true_iff, ↓reduceIte] at h1
  have hy' := List.all_eq_true.mp h1.1.2 y.toNat (List.mem_range.mpr (by omega))
  have hy_eq : ((y.toNat : ℕ) : ℤ) = y := by omega
  have hb := beq_iff_eq.mp hy'
  rw [hy_eq, grid_correct 10 10 9 y (by norm_num)] at hb
  exact hb

theorem boundary10 (t : ℕ) (ht : 10 ≤ t) (y : ℤ) (hy : 0 ≤ y ∧ y ≤ 3)
    (hm : inMask ((t : ℤ) - 10) y = true) :
    front t 10 y = band ((t : ℤ) - 10) y := by
  have hp : 10 ≤ phase10 t ∧ phase10 t < 26 := by unfold phase10; omega
  have hmod : ((t : ℤ) - 10) % 8 = ((phase10 t : ℤ) - 10) % 8 := by
    have hdiv : t = phase10 t + 16 * ((t - 10) / 16) := by
      have := Nat.mod_add_div (t - 10) 16
      unfold phase10; omega
    omega
  have h1 := loop10_at 16 10 (phase10 t) hp.1 hp.2 loop10_verified
  simp only [checkAt10, Bool.and_eq_true_iff] at h1
  have hy' := List.all_eq_true.mp h1.2 y.toNat (List.mem_range.mpr (by omega))
  have hy_eq : ((y.toNat : ℕ) : ℤ) = y := by omega
  have hmp : inMask ((phase10 t : ℤ) - 10) (y.toNat : ℤ) = true := by
    rw [hy_eq, ← inMask_congr _ _ _ hmod]
    exact hm
  simp only [hmp, ↓reduceIte, Bool.and_eq_true_iff] at hy'
  have hb := beq_iff_eq.mp hy'.1
  rw [hy_eq, grid_correct 10 (phase10 t) 10 y (by norm_num),
    ← front_phase10 t ht 10 y (by norm_num)] at hb
  rw [hb]
  exact band_congr _ _ _ hmod.symm

theorem edge10 (t : ℕ) (ht : 10 ≤ t) (y : ℤ) (hy : 0 ≤ y ∧ y ≤ 3)
    (hm : inMask ((t : ℤ) - 10) y = true) (west up : Bool)
    (hwest : inMask (left ((t : ℤ) - 10)) y = true → west = band (left ((t : ℤ) - 10)) y)
    (hup : inMask ((t : ℤ) - 10) (y + 1) = true → up = band ((t : ℤ) - 10) (y + 1)) :
    update (band ((t : ℤ) - 10) y) (front t 9 y) west up
      (band ((t : ℤ) - 10) (if y = 0 then 1 else y - 1)) = band ((t : ℤ) - 10) y := by
  have hp : 10 ≤ phase10 t ∧ phase10 t < 26 := by unfold phase10; omega
  have hmod : ((t : ℤ) - 10) % 8 = ((phase10 t : ℤ) - 10) % 8 := by
    have hdiv : t = phase10 t + 16 * ((t - 10) / 16) := by
      have := Nat.mod_add_div (t - 10) 16
      unfold phase10; omega
    omega
  have h1 := loop10_at 16 10 (phase10 t) hp.1 hp.2 loop10_verified
  simp only [checkAt10, Bool.and_eq_true_iff] at h1
  have hy' := List.all_eq_true.mp h1.2 y.toNat (List.mem_range.mpr (by omega))
  have hy_eq : ((y.toNat : ℕ) : ℤ) = y := by omega
  have hmp : inMask ((phase10 t : ℤ) - 10) (y.toNat : ℤ) = true := by
    rw [hy_eq, ← inMask_congr _ _ _ hmod]
    exact hm
  simp only [hmp, ↓reduceIte, Bool.and_eq_true_iff] at hy'
  have hbw := List.all_eq_true.mp hy'.2 west (by cases west <;> simp)
  have hb := List.all_eq_true.mp hbw up (by cases up <;> simp)
  have hbeq := beq_iff_eq.mp hb
  rw [hy_eq] at hbeq
  have heast : readGrid 10 (grid 10 (phase10 t)) 9 y = front t 9 y := by
    rw [grid_correct 10 (phase10 t) 9 y (by norm_num), ← front_phase10 t ht 9 y (by norm_num)]
  have hcen : band ((phase10 t : ℤ) - 10) y = band ((t : ℤ) - 10) y := band_congr _ _ _ hmod.symm
  have hwest' : (if inMask ((phase10 t : ℤ) - 10 - 1) y = true
      then band ((phase10 t : ℤ) - 10 - 1) y else west) = west := by
    rw [inMask_congr ((phase10 t : ℤ) - 10 - 1) ((t : ℤ) - 10 - 1) y (by omega),
      ← inMask_left ((t : ℤ) - 10) y]
    by_cases hmw : inMask (left ((t : ℤ) - 10)) y = true
    · simp only [hmw, ↓reduceIte]
      rw [hwest hmw, band_left ((t : ℤ) - 10) y (by omega) hy]
      exact band_congr _ _ _ (by omega)
    · simp [hmw]
  have hdown : band ((phase10 t : ℤ) - 10) (if y.toNat = 0 then 1 else y - 1) =
      band ((t : ℤ) - 10) (if y = 0 then 1 else y - 1) := by
    have hy0 : (y.toNat = 0 ↔ y = 0) := by omega
    simp only [hy0]
    exact band_congr _ _ _ hmod.symm
  have hup' : (if inMask ((phase10 t : ℤ) - 10) (y + 1) = true
      then band ((phase10 t : ℤ) - 10) (y + 1) else up) = up := by
    rw [inMask_congr ((phase10 t : ℤ) - 10) ((t : ℤ) - 10) (y + 1) hmod.symm]
    by_cases hmu : inMask ((t : ℤ) - 10) (y + 1) = true
    · simp only [hmu, ↓reduceIte]
      rw [hup hmu]
      exact band_congr _ _ _ hmod.symm
    · simp [hmu]
  rw [heast, hcen, hwest', hdown, hup'] at hbeq
  exact hbeq

theorem strip (t : ℕ) (ht : 10 ≤ t) (x y : ℤ)
    (hx : 0 ≤ x ∧ x + 10 ≤ (t : ℤ)) (hm : inMask x y = true) :
    cell 654 t x y = band x y := by
  have hy : 0 ≤ y ∧ y ≤ 3 := by
    simp only [inMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    omega
  induction t generalizing x y with
  | zero => omega
  | succ t ih =>
    by_cases h10 : t < 10
    · have ht10 : t + 1 = 10 := by omega
      rw [ht10] at hx ⊢
      have hx0 : x = 0 := by omega
      subst x
      have q := boundary10 10 (le_refl 10) y hy hm
      unfold front at q
      simpa using q
    · have ht' : 10 ≤ t := by omega
      by_cases hb : x + 10 = (t : ℤ) + 1
      · have q := boundary10 (t + 1) (by omega) y hy (by
          rw [show ((t + 1 : ℕ) : ℤ) - 10 = x by omega]; exact hm)
        unfold front at q
        push_cast at q
        rwa [show (t : ℤ) + 1 - 10 = x by omega] at q
      · by_cases he : x + 10 = (t : ℤ)
        · have hx' : x = (t : ℤ) - 10 := by omega
          have old (u v : ℤ) (hu : 0 ≤ u ∧ u + 10 ≤ (t : ℤ)) (hmv : inMask u v = true) :=
            ih ht' u v hu hmv (by
              simp only [inMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmv
              omega)
          have cen := old x y (by omega) hm
          have hwest : inMask (left ((t : ℤ) - 10)) y = true →
              cell 654 t (x - 1) y = band (left ((t : ℤ) - 10)) y := by
            intro hmw
            rw [← hx'] at hmw ⊢
            by_cases h0 : x = 0
            · have ht10 : t = 10 := by omega
              subst t
              rw [h0]
              simp only [left, ↓reduceIte]
              rw [show (0 : ℤ) - 1 = -1 by norm_num, reflectX]
              have q := front10_9_eq y hy
              unfold front at q
              simpa using q
            · simp only [left, h0, ↓reduceIte]
              exact old (x - 1) y (by omega) (by simpa [left, h0] using hmw)
          have down : cell 654 t x (y - 1) = band x (if y = 0 then 1 else y - 1) := by
            by_cases hy0 : y = 0
            · subst y
              simp only [↓reduceIte, show (0 : ℤ) - 1 = -1 by norm_num, reflectY]
              exact old x 1 (by omega) (by simp [inMask])
            · simp only [hy0, ↓reduceIte]
              exact old x (y - 1) (by omega) (by
                simp only [inMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
                omega)
          have hup : inMask ((t : ℤ) - 10) (y + 1) = true →
              cell 654 t x (y + 1) = band ((t : ℤ) - 10) (y + 1) := by
            intro hmu
            rw [← hx'] at hmu ⊢
            exact old x (y + 1) (by omega) hmu
          have qe := edge10 t ht' y hy (by rw [← hx']; exact hm)
            (cell 654 t (x - 1) y) (cell 654 t x (y + 1)) hwest hup
          rw [← hx'] at qe
          rw [cell_step, cen, down]
          have heast : cell 654 t (x + 1) y = front t 9 y := by
            unfold front; rw [hx']; congr 1; omega
          rw [heast]
          exact qe
        · have old (u v : ℤ) (hu : 0 ≤ u ∧ u + 10 ≤ (t : ℤ)) (hmv : inMask u v = true) :=
            ih ht' u v hu hmv (by
              simp only [inMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmv
              omega)
          have cen := old x y (by omega) hm
          have heast : inMask (x + 1) y = true → cell 654 t (x + 1) y = band (x + 1) y := by
            intro hme
            exact old (x + 1) y (by omega) hme
          have hwest : inMask (left x) y = true → cell 654 t (x - 1) y = band (left x) y := by
            intro hmw
            by_cases h0 : x = 0
            · rw [h0]
              simp only [left, ↓reduceIte]
              rw [show (0 : ℤ) - 1 = -1 by norm_num, reflectX]
              exact old 1 y (by omega) (by simpa [left, h0] using hmw)
            · simp only [left, h0, ↓reduceIte]
              exact old (x - 1) y (by omega) (by simpa [left, h0] using hmw)
          have down : cell 654 t x (y - 1) = band x (if y = 0 then 1 else y - 1) := by
            by_cases hy0 : y = 0
            · subst y
              simp only [↓reduceIte, show (0 : ℤ) - 1 = -1 by norm_num, reflectY]
              exact old x 1 (by omega) (by simp [inMask])
            · simp only [hy0, ↓reduceIte]
              exact old x (y - 1) (by omega) (by
                simp only [inMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
                omega)
          have hup : inMask x (y + 1) = true → cell 654 t x (y + 1) = band x (y + 1) := by
            intro hmu
            exact old x (y + 1) (by omega) hmu
          rw [cell_step, cen, down]
          exact band_local x y hx.1 hm (cell 654 t (x + 1) y) (cell 654 t (x - 1) y)
            (cell 654 t x (y + 1)) heast hwest hup

theorem front_eight (t k : ℕ) (ht : 10 ≤ t) (hk : k ≤ 9) :
    front (t + 8) k 0 = front t k 0 := by
  by_cases h : k ≤ 7
  · exact front_eight7 t k (by omega) h
  · by_cases h8 : k = 8
    · subst k
      change front (t + 8) 8 0 = front t 8 0
      rw [front8_eq (t + 8) (by omega), front8_eq t ht]
      apply band_congr
      omega
    · have hk9 : k = 9 := by omega
      subst k
      change front (t + 8) 9 0 = front t 9 0
      rw [front9_eq (t + 8) (by omega), front9_eq t ht]
      apply band_congr
      omega

open PowerSeries

theorem a_origin (n : ℕ) :
    a n = ∑ x ∈ Finset.range (n + 1), if cell 654 n x 0 then (2 : ℤ) ^ x else 0 := by
  unfold a
  have href := Finset.sum_range_reflect
    (fun k : ℕ => if cell 654 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [← href]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_range.mp hx
  have hsub : ((n - x : ℕ) : ℤ) - (n : ℤ) = -(x : ℤ) := by omega
  have hexp : n - (n - x) = x := by omega
  rw [hsub, hexp, reflectX]

def diffStep (n : ℕ) : ℤ :=
  (∑ j ∈ Finset.range 10, if front (n + 1) (9 - j) 0 then (2 : ℤ) ^ j else 0) -
    (∑ j ∈ Finset.range 9, if front n (8 - j) 0 then (2 : ℤ) ^ j else 0)

theorem diffStep_period (n : ℕ) (hn : 10 ≤ n) : diffStep (n + 8) = diffStep n := by
  unfold diffStep
  have h1 : (∑ j ∈ Finset.range 10, if front (n + 8 + 1) (9 - j) 0 then (2 : ℤ) ^ j else 0) =
      ∑ j ∈ Finset.range 10, if front (n + 1) (9 - j) 0 then (2 : ℤ) ^ j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hle : (9 - (j : ℤ)) = ((9 - j : ℕ) : ℤ) := by omega
    rw [hle, show n + 8 + 1 = (n + 1) + 8 by omega,
      front_eight (n + 1) (9 - j) (by omega) (by omega)]
  have h2 : (∑ j ∈ Finset.range 9, if front (n + 8) (8 - j) 0 then (2 : ℤ) ^ j else 0) =
      ∑ j ∈ Finset.range 9, if front n (8 - j) 0 then (2 : ℤ) ^ j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hle : (8 - (j : ℤ)) = ((8 - j : ℕ) : ℤ) := by omega
    rw [hle, front_eight n (8 - j) hn (by omega)]
  rw [h1, h2]

theorem a_difference (n : ℕ) (hn : 10 ≤ n) :
    a (n + 1) - a n = (2 : ℤ) ^ (n - 8) * diffStep n := by
  have hr1 : Finset.range (n + 1 + 1) = Finset.range ((n - 8) + 10) := by congr 1; omega
  have hr0 : Finset.range (n + 1) = Finset.range ((n - 8) + 9) := by congr 1; omega
  rw [a_origin (n + 1), a_origin n, hr1, hr0, Finset.sum_range_add, Finset.sum_range_add]
  have hcancel : (∑ x ∈ Finset.range (n - 8), if cell 654 (n + 1) x 0 then (2 : ℤ) ^ x else 0) =
      ∑ x ∈ Finset.range (n - 8), if cell 654 n x 0 then (2 : ℤ) ^ x else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hL : cell 654 (n + 1) x 0 = band x 0 := by
      apply strip (n + 1) (by omega) x 0 (by omega) (by simp [inMask])
    have hR : cell 654 n x 0 = band x 0 := by
      by_cases hx9 : x + 10 ≤ n
      · exact strip n hn x 0 (by omega) (by simp [inMask])
      · have hxe : x = n - 9 := by omega
        subst x
        have hq := front9_eq n hn
        unfold front at hq
        have heq : (n : ℤ) - (9 : ℤ) = ((n - 9 : ℕ) : ℤ) := by omega
        rw [heq] at hq
        exact hq
    rw [hL, hR]
  have htop1 : (∑ j ∈ Finset.range 10, if cell 654 (n + 1) ((n - 8 + j : ℕ) : ℤ) 0
        then (2 : ℤ) ^ (n - 8 + j) else 0) =
      (2 : ℤ) ^ (n - 8) * ∑ j ∈ Finset.range 10, if front (n + 1) (9 - j) 0 then (2 : ℤ) ^ j else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcoord : ((n - 8 + j : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (9 - (j : ℤ)) := by omega
    rw [hcoord]
    change (if front (n + 1) (9 - j) 0 then (2 : ℤ) ^ (n - 8 + j) else 0) = _
    split <;> simp [pow_add]
  have htop0 : (∑ j ∈ Finset.range 9, if cell 654 n ((n - 8 + j : ℕ) : ℤ) 0
        then (2 : ℤ) ^ (n - 8 + j) else 0) =
      (2 : ℤ) ^ (n - 8) * ∑ j ∈ Finset.range 9, if front n (8 - j) 0 then (2 : ℤ) ^ j else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcoord : ((n - 8 + j : ℕ) : ℤ) = (n : ℤ) - (8 - (j : ℤ)) := by omega
    rw [hcoord]
    change (if front n (8 - j) 0 then (2 : ℤ) ^ (n - 8 + j) else 0) = _
    split <;> simp [pow_add]
  rw [hcancel, htop1, htop0]
  unfold diffStep
  ring

theorem recurrence_ge19 (n : ℕ) (hn : 19 ≤ n) :
    (a n : ℚ) = a (n - 1) + 256 * a (n - 8) - 256 * a (n - 9) := by
  have h1 := a_difference (n - 1) (by omega)
  have h2 := a_difference (n - 9) (by omega)
  have h3 := diffStep_period (n - 9) (by omega)
  rw [show n - 1 + 1 = n by omega, show n - 1 - 8 = n - 9 by omega] at h1
  rw [show n - 9 + 1 = n - 8 by omega, show n - 9 - 8 = n - 17 by omega] at h2
  rw [show n - 9 + 8 = n - 1 by omega] at h3
  rw [← h3] at h2
  have hpow : (2 : ℤ) ^ (n - 9) = 256 * (2 : ℤ) ^ (n - 17) := by
    rw [show n - 9 = 8 + (n - 17) by omega, pow_add]
    norm_num
  rw [hpow, mul_assoc] at h1
  exact_mod_cast (by linarith : a n = a (n - 1) + 256 * a (n - 8) - 256 * a (n - 9))

def gridValue (g : Grid) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if readGrid 18 g (k : ℤ) 0 then (2 : ℤ) ^ (n - k) else 0

theorem gridValue_correct (n : ℕ) (hn : n ≤ 18) : a n = gridValue (grid 18 n) n := by
  unfold a gridValue
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hrx : cell 654 n ((k : ℤ) - n) 0 = front n k 0 := by
    unfold front
    rw [← reflectX n ((k : ℤ) - n) 0]
    congr 1; omega
  rw [hrx, grid_correct 18 n k 0 (by omega)]

def table : Array ℤ :=
  #[1, 3, 7, 13, 29, 53, 113, 219, 475, 859, 1819, 3515, 7595, 13739, 29099, 56235, 121771, 220075, 465835]

def checkInitial : ℕ → ℕ → Grid → Bool
  | 0, _, _ => true
  | fuel + 1, n, g =>
    (gridValue g n == table[n]?.getD 0) && checkInitial fuel (n + 1) (advance 18 g)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2500000 in
theorem table_verified : checkInitial 19 0 (grid 18 0) = true := by decide +kernel

theorem initial_at (fuel start n : ℕ) (hn : start ≤ n) (hl : n < start + fuel)
    (h : checkInitial fuel start (grid 18 start) = true) :
    gridValue (grid 18 n) n = table[n]?.getD 0 := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have hs := Bool.and_eq_true_iff.mp h
    by_cases he : n = start
    · subst n
      exact beq_iff_eq.mp hs.1
    · exact ih (start + 1) (by omega) (by omega) hs.2

theorem a_initial (n : ℕ) (h : n < 19) : a n = table[n]?.getD 0 := by
  rw [gridValue_correct n (by omega)]
  exact initial_at 19 0 n (by omega) (by omega) table_verified

theorem rec_init_ok : ∀ n : Fin 6,
    table[13 + n.val]?.getD 0 ==
      table[12 + n.val]?.getD 0 + 256 * table[5 + n.val]?.getD 0 -
        256 * table[4 + n.val]?.getD 0 := by decide

theorem recurrence (n : ℕ) (hn : 13 ≤ n) :
    (a n : ℚ) = a (n - 1) + 256 * a (n - 8) - 256 * a (n - 9) := by
  by_cases h19 : 19 ≤ n
  · exact recurrence_ge19 n h19
  · let i : Fin 6 := ⟨n - 13, by omega⟩
    have hi0 : 13 + i.val = n := by dsimp [i]; omega
    have hi1 : 12 + i.val = n - 1 := by dsimp [i]; omega
    have hi8 : 5 + i.val = n - 8 := by dsimp [i]; omega
    have hi9 : 4 + i.val = n - 9 := by dsimp [i]; omega
    have hok := beq_iff_eq.mp (rec_init_ok i)
    rw [hi0, hi1, hi8, hi9] at hok
    rw [← a_initial n (by omega), ← a_initial (n - 1) (by omega),
      ← a_initial (n - 8) (by omega), ← a_initial (n - 9) (by omega)] at hok
    exact_mod_cast hok

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by rw [a_initial 0 (by norm_num)]; rfl)
private lemma v1 : (a 1 : ℚ) = 3 := by exact_mod_cast (show a 1 = 3 by rw [a_initial 1 (by norm_num)]; rfl)
private lemma v2 : (a 2 : ℚ) = 7 := by exact_mod_cast (show a 2 = 7 by rw [a_initial 2 (by norm_num)]; rfl)
private lemma v3 : (a 3 : ℚ) = 13 := by exact_mod_cast (show a 3 = 13 by rw [a_initial 3 (by norm_num)]; rfl)
private lemma v4 : (a 4 : ℚ) = 29 := by exact_mod_cast (show a 4 = 29 by rw [a_initial 4 (by norm_num)]; rfl)
private lemma v5 : (a 5 : ℚ) = 53 := by exact_mod_cast (show a 5 = 53 by rw [a_initial 5 (by norm_num)]; rfl)
private lemma v6 : (a 6 : ℚ) = 113 := by exact_mod_cast (show a 6 = 113 by rw [a_initial 6 (by norm_num)]; rfl)
private lemma v7 : (a 7 : ℚ) = 219 := by exact_mod_cast (show a 7 = 219 by rw [a_initial 7 (by norm_num)]; rfl)
private lemma v8 : (a 8 : ℚ) = 475 := by exact_mod_cast (show a 8 = 475 by rw [a_initial 8 (by norm_num)]; rfl)
private lemma v9 : (a 9 : ℚ) = 859 := by exact_mod_cast (show a 9 = 859 by rw [a_initial 9 (by norm_num)]; rfl)
private lemma v10 : (a 10 : ℚ) = 1819 := by exact_mod_cast (show a 10 = 1819 by rw [a_initial 10 (by norm_num)]; rfl)
private lemma v11 : (a 11 : ℚ) = 3515 := by exact_mod_cast (show a 11 = 3515 by rw [a_initial 11 (by norm_num)]; rfl)
private lemma v12 : (a 12 : ℚ) = 7595 := by exact_mod_cast (show a 12 = 7595 by rw [a_initial 12 (by norm_num)]; rfl)

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 13) : ℚ) + (-1 : ℚ) * (a (m + 12) : ℚ) + (-256 : ℚ) * (a (m + 5) : ℚ) + (256 : ℚ) * (a (m + 4) : ℚ) = 0 := by
  have h := recurrence (m + 13) (by omega)
  rw [show m + 13 - 1 = m + 12 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4) : PowerSeries ℚ) = 1 + 2 * X + 4 * X ^ 2 + 6 * X ^ 3 + 16 * X ^ 4 + 24 * X ^ 5 + 60 * X ^ 6 + 106 * X ^ 7 - 128 * X ^ 9 - 64 * X ^ 10 + 160 * X ^ 11 - 16 * X ^ 12 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-1 : ℚ) * (S * X ^ 1) + PowerSeries.C (-256 : ℚ) * (S * X ^ 8) + PowerSeries.C (256 : ℚ) * (S * X ^ 9) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 2 * X + 4 * X ^ 2 + 6 * X ^ 3 + 16 * X ^ 4 + 24 * X ^ 5 + 60 * X ^ 6 + 106 * X ^ 7 - 128 * X ^ 9 - 64 * X ^ 10 + 160 * X ^ 11 - 16 * X ^ 12 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (2 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (4 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (6 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (16 : ℚ) + (X ^ 5 : PowerSeries ℚ) * PowerSeries.C (24 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (60 : ℚ) + (X ^ 7 : PowerSeries ℚ) * PowerSeries.C (106 : ℚ) + (X ^ 9 : PowerSeries ℚ) * PowerSeries.C (-128 : ℚ) + (X ^ 10 : PowerSeries ℚ) * PowerSeries.C (-64 : ℚ) + (X ^ 11 : PowerSeries ℚ) * PowerSeries.C (160 : ℚ) + (X ^ 12 : PowerSeries ℚ) * PowerSeries.C (-16 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have hr := recD m
    simp
    linarith

end Rule654

theorem OMA.solution : type_of% @OMA.S_oeis_a283587.main :=
  ⟨Rule654.generating_function, fun n hn => Rule654.recurrence n (by omega)⟩
