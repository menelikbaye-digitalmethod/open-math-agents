import OMAStatements.S_oeis_a282985
import Mathlib

-- Reduction oeis-a282985.R1 of A282985 (Rule 541, x-axis from the origin to the right edge).
-- Credit: @mw079
-- The conjectured recurrence and generating function follow from three conditions on four cells near the corner,
-- for all t >= 30:  H1: t odd -> not (cell (7,2) and cell (8,3));  H2: t odd -> cell (11,3) is OFF;
-- H3: t even -> cell (11,3) or cell (12,4) is ON.
-- Proved here without them: the moving front is 4-periodic (kernel simulation of a packed bit-row automaton, written as
-- explicit Nat.rec terms because a reduction file may declare no helper definitions), and, given H1-H3, the rows 0-3
-- behind the front carry an explicit period-4 pattern, by induction on t with finite local checks.

namespace OMA.R_oeis_a282985_R1

open OMA.S_oeis_a282985
lemma cell_succ (t : ℕ) (i j : ℤ) : cell 541 (t + 1) i j =
    (Nat.testBit 541 (Bool.toNat (cell 541 t i j) + 2 * (Bool.toNat (cell 541 t (i + 1) j) + Bool.toNat (cell 541 t (i - 1) j) + Bool.toNat (cell 541 t i (j + 1)) + Bool.toNat (cell 541 t i (j - 1))))) := rfl

lemma rb_formula : ∀ c l r u d : Bool,
    ((c && ((((l ^^ r) ^^ (u ^^ d)) ^^ (((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d))))) || ((l && r) && (u && d)))) ^^
      (true ^^ (c || ((((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d)))) || ((l && r) && (u && d)))))) = (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat l + Bool.toNat r + Bool.toNat u + Bool.toNat d))) := by
  decide

lemma stepG_testBit (g k : ℕ) (h1 : 161 ≤ k) (h2 : k < 25921) :
    ((let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))).testBit k = (Nat.testBit 541 (Bool.toNat (g.testBit k) + 2 * (Bool.toNat (g.testBit (k + 1)) + Bool.toNat (g.testBit (k - 1)) + Bool.toNat (g.testBit (k + 161)) + Bool.toNat (g.testBit (k - 161))))) := by
  have hl : (g >>> 1).testBit k = g.testBit (k + 1) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hr : (g <<< 1).testBit k = g.testBit (k - 1) := by
    rw [Nat.testBit_shiftLeft]
    have : decide (k ≥ 1) = true := by simp; omega
    rw [this]; rfl
  have hu : (g >>> 161).testBit k = g.testBit (k + 161) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hd : (g <<< 161).testBit k = g.testBit (k - 161) := by
    rw [Nat.testBit_shiftLeft]
    have : decide (k ≥ 161) = true := by simp; omega
    rw [this]; rfl
  have hm : (2 ^ 25921 - 1).testBit k = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using h2
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hl, hr, hu, hd, hm]
  exact rb_formula _ _ _ _ _

lemma sim_spec : ∀ (t i j : ℕ), t ≤ i → i + t < 161 → t ≤ j → j + t < 161 →
    cell 541 t ((i : ℤ) - 80) ((j : ℤ) - 80) = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)).testBit (j * 161 + i)
  | 0, i, j, _, hi, _, hj => by
      simp only [cell]
      show _ = (2 ^ 12960 : ℕ).testBit (j * 161 + i)
      rw [Nat.testBit_two_pow, decide_eq_decide]
      omega
  | t + 1, i, j, h1, h2, h3, h4 => by
      have a0 := sim_spec t i j (by omega) (by omega) (by omega) (by omega)
      have a1 := sim_spec t (i + 1) j (by omega) (by omega) (by omega) (by omega)
      have a2 := sim_spec t (i - 1) j (by omega) (by omega) (by omega) (by omega)
      have a3 := sim_spec t i (j + 1) (by omega) (by omega) (by omega) (by omega)
      have a4 := sim_spec t i (j - 1) (by omega) (by omega) (by omega) (by omega)
      have e1 : ((i + 1 : ℕ) : ℤ) - 80 = (i : ℤ) - 80 + 1 := by omega
      have e2 : ((i - 1 : ℕ) : ℤ) - 80 = (i : ℤ) - 80 - 1 := by omega
      have e3 : ((j + 1 : ℕ) : ℤ) - 80 = (j : ℤ) - 80 + 1 := by omega
      have e4 : ((j - 1 : ℕ) : ℤ) - 80 = (j : ℤ) - 80 - 1 := by omega
      rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
      have k1 : j * 161 + i + 1 = j * 161 + (i + 1) := by omega
      have k2 : j * 161 + i - 1 = j * 161 + (i - 1) := by omega
      have k3 : j * 161 + i + 161 = (j + 1) * 161 + i := by omega
      have k4 : j * 161 + i - 161 = (j - 1) * 161 + i := by omega
      rw [cell_succ, a0, a1, a2, a3, a4]
      show _ = ((let wl := ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)) >>> 1; let wr := ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)) <<< 1; let wu := ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)) >>> 161; let wd := ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)) <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)) &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)) ||| (wh ||| wq))))).testBit (j * 161 + i)
      rw [stepG_testBit _ _ (by omega) (by omega), k1, k2, k3, k4]

lemma cell_zero_off (a b : ℤ)
    (h : (0 : ℤ) < a + b ∨ (0 : ℤ) < a - b ∨ (0 : ℤ) < -a + b ∨ (0 : ℤ) < -a - b) : cell 541 0 a b = false := by
  simp only [cell]
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  omega

lemma bg_on : ∀ (t : ℕ) (i j : ℤ),
    ((t : ℤ) + 1 < i + j ∨ (t : ℤ) + 1 < i - j ∨ (t : ℤ) + 1 < -i + j ∨ (t : ℤ) + 1 < -i - j) →
    cell 541 (t + 1) i j = true
  | 0, i, j, h => by
      have h' : (1 : ℤ) < i + j ∨ (1 : ℤ) < i - j ∨ (1 : ℤ) < -i + j ∨ (1 : ℤ) < -i - j := by
        omega
      rw [cell_succ, cell_zero_off i j (by omega),
        cell_zero_off (i + 1) j (by omega),
        cell_zero_off (i - 1) j (by omega),
        cell_zero_off i (j + 1) (by omega),
        cell_zero_off i (j - 1) (by omega)]
      decide
  | t + 1, i, j, h => by
      have h' : ((t : ℤ) + 1 + 1 < i + j ∨ (t : ℤ) + 1 + 1 < i - j ∨ (t : ℤ) + 1 + 1 < -i + j ∨
          (t : ℤ) + 1 + 1 < -i - j) := by
        omega
      rw [cell_succ, bg_on t i j (by omega),
        bg_on t (i + 1) j (by omega),
        bg_on t (i - 1) j (by omega),
        bg_on t i (j + 1) (by omega),
        bg_on t i (j - 1) (by omega)]
      decide

set_option maxRecDepth 100000 in
lemma tip_check : ∀ i < 25, ∀ j < 25, j ≤ i + 12 → 12 ≤ i + j →
    ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 37)).testBit ((j + 68) * 161 + (i + 93)) = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 33)).testBit ((j + 68) * 161 + (i + 89)) := by
  decide +kernel

lemma tip_base (x y : ℤ) (h1 : 9 ≤ x - y) (h2 : 9 ≤ x + y) :
    cell 541 37 (x + 4) y = cell 541 33 x y := by
  by_cases hout : 33 < x + y ∨ 33 < x - y
  · have b1 : cell 541 37 (x + 4) y = true :=
      bg_on 36 (x + 4) y (by omega)
    have b2 : cell 541 33 x y = true :=
      bg_on 32 x y (by omega)
    rw [b1, b2]
  · have hA : x + y ≤ 33 := by omega
    have hB : x - y ≤ 33 := by omega
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = x - 9 := ⟨(x - 9).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = y + 12 := ⟨(y + 12).toNat, by omega⟩
    have hx : x + 4 = ((i + 93 : ℕ) : ℤ) - 80 := by push_cast; omega
    have hx' : x = ((i + 89 : ℕ) : ℤ) - 80 := by push_cast; omega
    have hy : y = ((j + 68 : ℕ) : ℤ) - 80 := by push_cast; omega
    have s1 := sim_spec 37 (i + 93) (j + 68) (by omega) (by omega) (by omega) (by omega)
    have s2 := sim_spec 33 (i + 89) (j + 68) (by omega) (by omega) (by omega) (by omega)
    rw [← hx, ← hy] at s1
    rw [← hx', ← hy] at s2
    rw [s1, s2]
    exact tip_check i (by omega) j (by omega) (by omega) (by omega)

theorem tip : ∀ (n : ℕ) (x y : ℤ), (n : ℤ) + 9 ≤ x - y → (n : ℤ) + 9 ≤ x + y →
    cell 541 (n + 37) (x + 4) y = cell 541 (n + 33) x y
  | 0, x, y, h1, h2 => by
      have h1' : 9 ≤ x - y := by omega
      have h2' : 9 ≤ x + y := by omega
      exact tip_base x y h1' h2'
  | n + 1, x, y, h1, h2 => by
      have a0 := tip n x y (by omega) (by omega)
      have a1 := tip n (x + 1) y (by omega) (by omega)
      have a2 := tip n (x - 1) y (by omega) (by omega)
      have a3 := tip n x (y + 1) (by omega) (by omega)
      have a4 := tip n x (y - 1) (by omega) (by omega)
      have e1 : x + 1 + 4 = x + 4 + 1 := by ring
      have e2 : x - 1 + 4 = x + 4 - 1 := by ring
      rw [e1] at a1
      rw [e2] at a2
      have k1 : n + 1 + 37 = n + 37 + 1 := by omega
      have k2 : n + 1 + 33 = n + 33 + 1 := by omega
      rw [k1, k2, cell_succ (n + 37) (x + 4) y, cell_succ (n + 33) x y, a0, a1, a2, a3, a4]

theorem axis_tip (t : ℕ) (x : ℤ) (ht : 33 ≤ t) (hx : (t : ℤ) - 24 ≤ x) :
    cell 541 (t + 4) (x + 4) 0 = cell 541 t x 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 33 := ⟨t - 33, by omega⟩
  have h := tip n x 0 (by push_cast at hx; omega) (by push_cast at hx; omega)
  have k : n + 33 + 4 = n + 37 := by omega
  rw [k]
  exact h

lemma a_eq_aux (n : ℕ) (hn : n ≤ 40) : ∀ m : ℕ, m ≤ n + 1 →
    (∑ k ∈ Finset.range m, if cell 541 n (k : ℤ) 0 then (10 : ℤ) ^ (n - k) else 0) = (((@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) n)).testBit (12960 + k) then 10 ^ (n - k) else 0)) m) : ℕ) : ℤ)
  | 0, _ => by
      show (∑ k ∈ Finset.range 0, if cell 541 n (k : ℤ) 0 then (10 : ℤ) ^ (n - k) else 0) = ((0 : ℕ) : ℤ)
      simp
  | m + 1, hm => by
      have ih := a_eq_aux n hn m (by omega)
      have hs := sim_spec n (m + 80) 80 (by omega) (by omega) (by omega) (by omega)
      have e1 : ((m + 80 : ℕ) : ℤ) - 80 = (m : ℤ) := by push_cast; ring
      have e2 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
      have e3 : 80 * 161 + (m + 80) = 12960 + m := by omega
      rw [e1, e2, e3] at hs
      rw [Finset.sum_range_succ, ih, hs]
      show _ = ((((@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) n)).testBit (12960 + k) then 10 ^ (n - k) else 0)) m)) + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) n)).testBit (12960 + m) then 10 ^ (n - m) else 0) : ℕ) : ℤ)
      push_cast
      try rfl

lemma a_eq (n : ℕ) (hn : n ≤ 40) : a n = (((@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) n)).testBit (12960 + k) then 10 ^ (n - k) else 0)) (n + 1)) : ℕ) : ℤ) :=
  a_eq_aux n hn (n + 1) (le_refl _)
lemma aN_0 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 0)).testBit (12960 + k) then 10 ^ (0 - k) else 0)) (0 + 1)) = 1 := by decide +kernel
lemma a_val_0 : a 0 = 1 := by
  rw [a_eq 0 (by norm_num), aN_0]; norm_num
lemma aN_1 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 1)).testBit (12960 + k) then 10 ^ (1 - k) else 0)) (1 + 1)) = 1 := by decide +kernel
lemma a_val_1 : a 1 = 1 := by
  rw [a_eq 1 (by norm_num), aN_1]; norm_num
lemma aN_2 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 2)).testBit (12960 + k) then 10 ^ (2 - k) else 0)) (2 + 1)) = 1 := by decide +kernel
lemma a_val_2 : a 2 = 1 := by
  rw [a_eq 2 (by norm_num), aN_2]; norm_num
lemma aN_3 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 3)).testBit (12960 + k) then 10 ^ (3 - k) else 0)) (3 + 1)) = 1001 := by decide +kernel
lemma a_val_3 : a 3 = 1001 := by
  rw [a_eq 3 (by norm_num), aN_3]; norm_num
lemma aN_4 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 4)).testBit (12960 + k) then 10 ^ (4 - k) else 0)) (4 + 1)) = 1001 := by decide +kernel
lemma a_val_4 : a 4 = 1001 := by
  rw [a_eq 4 (by norm_num), aN_4]; norm_num
lemma aN_5 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 5)).testBit (12960 + k) then 10 ^ (5 - k) else 0)) (5 + 1)) = 1001 := by decide +kernel
lemma a_val_5 : a 5 = 1001 := by
  rw [a_eq 5 (by norm_num), aN_5]; norm_num
lemma aN_6 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 6)).testBit (12960 + k) then 10 ^ (6 - k) else 0)) (6 + 1)) = 1101001 := by decide +kernel
lemma a_val_6 : a 6 = 1101001 := by
  rw [a_eq 6 (by norm_num), aN_6]; norm_num
lemma aN_7 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 7)).testBit (12960 + k) then 10 ^ (7 - k) else 0)) (7 + 1)) = 10001001 := by decide +kernel
lemma a_val_7 : a 7 = 10001001 := by
  rw [a_eq 7 (by norm_num), aN_7]; norm_num
lemma aN_8 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 8)).testBit (12960 + k) then 10 ^ (8 - k) else 0)) (8 + 1)) = 1101001 := by decide +kernel
lemma a_val_8 : a 8 = 1101001 := by
  rw [a_eq 8 (by norm_num), aN_8]; norm_num
lemma aN_9 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 9)).testBit (12960 + k) then 10 ^ (9 - k) else 0)) (9 + 1)) = 1100001001 := by decide +kernel
lemma a_val_9 : a 9 = 1100001001 := by
  rw [a_eq 9 (by norm_num), aN_9]; norm_num
lemma aN_10 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 10)).testBit (12960 + k) then 10 ^ (10 - k) else 0)) (10 + 1)) = 10111101001 := by decide +kernel
lemma a_val_10 : a 10 = 10111101001 := by
  rw [a_eq 10 (by norm_num), aN_10]; norm_num
lemma aN_11 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 11)).testBit (12960 + k) then 10 ^ (11 - k) else 0)) (11 + 1)) = 11110001001 := by decide +kernel
lemma a_val_11 : a 11 = 11110001001 := by
  rw [a_eq 11 (by norm_num), aN_11]; norm_num
lemma aN_12 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 12)).testBit (12960 + k) then 10 ^ (12 - k) else 0)) (12 + 1)) = 10001101001 := by decide +kernel
lemma a_val_12 : a 12 = 10001101001 := by
  rw [a_eq 12 (by norm_num), aN_12]; norm_num
lemma aN_13 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 13)).testBit (12960 + k) then 10 ^ (13 - k) else 0)) (13 + 1)) = 10011100001001 := by decide +kernel
lemma a_val_13 : a 13 = 10011100001001 := by
  rw [a_eq 13 (by norm_num), aN_13]; norm_num
lemma aN_14 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 14)).testBit (12960 + k) then 10 ^ (14 - k) else 0)) (14 + 1)) = 10010111101001 := by decide +kernel
lemma a_val_14 : a 14 = 10010111101001 := by
  rw [a_eq 14 (by norm_num), aN_14]; norm_num
lemma aN_15 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 15)).testBit (12960 + k) then 10 ^ (15 - k) else 0)) (15 + 1)) = 10011110001001 := by decide +kernel
lemma a_val_15 : a 15 = 10011110001001 := by
  rw [a_eq 15 (by norm_num), aN_15]; norm_num
lemma aN_16 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 16)).testBit (12960 + k) then 10 ^ (16 - k) else 0)) (16 + 1)) = 11001010001101001 := by decide +kernel
lemma a_val_16 : a 16 = 11001010001101001 := by
  rw [a_eq 16 (by norm_num), aN_16]; norm_num
lemma aN_17 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 17)).testBit (12960 + k) then 10 ^ (17 - k) else 0)) (17 + 1)) = 100101011100001001 := by decide +kernel
lemma a_val_17 : a 17 = 100101011100001001 := by
  rw [a_eq 17 (by norm_num), aN_17]; norm_num
lemma aN_18 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 18)).testBit (12960 + k) then 10 ^ (18 - k) else 0)) (18 + 1)) = 10000010111101001 := by decide +kernel
lemma a_val_18 : a 18 = 10000010111101001 := by
  rw [a_eq 18 (by norm_num), aN_18]; norm_num
lemma aN_19 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 19)).testBit (12960 + k) then 10 ^ (19 - k) else 0)) (19 + 1)) = 11011110011110001001 := by decide +kernel
lemma a_val_19 : a 19 = 11011110011110001001 := by
  rw [a_eq 19 (by norm_num), aN_19]; norm_num
lemma aN_20 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 20)).testBit (12960 + k) then 10 ^ (20 - k) else 0)) (20 + 1)) = 100010001010001101001 := by decide +kernel
lemma a_val_20 : a 20 = 100010001010001101001 := by
  rw [a_eq 20 (by norm_num), aN_20]; norm_num
lemma aN_21 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 21)).testBit (12960 + k) then 10 ^ (21 - k) else 0)) (21 + 1)) = 10011101011100001001 := by decide +kernel
lemma a_val_21 : a 21 = 10011101011100001001 := by
  rw [a_eq 21 (by norm_num), aN_21]; norm_num
lemma aN_22 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 22)).testBit (12960 + k) then 10 ^ (22 - k) else 0)) (22 + 1)) = 11001010000010111101001 := by decide +kernel
lemma a_val_22 : a 22 = 11001010000010111101001 := by
  rw [a_eq 22 (by norm_num), aN_22]; norm_num
lemma aN_23 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 23)).testBit (12960 + k) then 10 ^ (23 - k) else 0)) (23 + 1)) = 100001001110011110001001 := by decide +kernel
lemma a_val_23 : a 23 = 100001001110011110001001 := by
  rw [a_eq 23 (by norm_num), aN_23]; norm_num
lemma aN_24 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 24)).testBit (12960 + k) then 10 ^ (24 - k) else 0)) (24 + 1)) = 11001000001010001101001 := by decide +kernel
lemma a_val_24 : a 24 = 11001000001010001101001 := by
  rw [a_eq 24 (by norm_num), aN_24]; norm_num
lemma aN_25 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 25)).testBit (12960 + k) then 10 ^ (25 - k) else 0)) (25 + 1)) = 11001100111101011100001001 := by decide +kernel
lemma a_val_25 : a 25 = 11001100111101011100001001 := by
  rw [a_eq 25 (by norm_num), aN_25]; norm_num
lemma aN_26 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 26)).testBit (12960 + k) then 10 ^ (26 - k) else 0)) (26 + 1)) = 101100110110000010111101001 := by decide +kernel
lemma a_val_26 : a 26 = 101100110110000010111101001 := by
  rw [a_eq 26 (by norm_num), aN_26]; norm_num
lemma aN_27 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 27)).testBit (12960 + k) then 10 ^ (27 - k) else 0)) (27 + 1)) = 100110010001110011110001001 := by decide +kernel
lemma a_val_27 : a 27 = 100110010001110011110001001 := by
  rw [a_eq 27 (by norm_num), aN_27]; norm_num
lemma aN_28 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 28)).testBit (12960 + k) then 10 ^ (28 - k) else 0)) (28 + 1)) = 110011011000001010001101001 := by decide +kernel
lemma a_val_28 : a 28 = 110011011000001010001101001 := by
  rw [a_eq 28 (by norm_num), aN_28]; norm_num
lemma aN_29 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 29)).testBit (12960 + k) then 10 ^ (29 - k) else 0)) (29 + 1)) = 110011001001111101011100001001 := by decide +kernel
lemma a_val_29 : a 29 = 110011001001111101011100001001 := by
  rw [a_eq 29 (by norm_num), aN_29]; norm_num
lemma aN_30 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 30)).testBit (12960 + k) then 10 ^ (30 - k) else 0)) (30 + 1)) = 1011001101101110000010111101001 := by decide +kernel
lemma a_val_30 : a 30 = 1011001101101110000010111101001 := by
  rw [a_eq 30 (by norm_num), aN_30]; norm_num
lemma aN_31 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 31)).testBit (12960 + k) then 10 ^ (31 - k) else 0)) (31 + 1)) = 1001100100101001110011110001001 := by decide +kernel
lemma a_val_31 : a 31 = 1001100100101001110011110001001 := by
  rw [a_eq 31 (by norm_num), aN_31]; norm_num
lemma aN_32 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 32)).testBit (12960 + k) then 10 ^ (32 - k) else 0)) (32 + 1)) = 1100110110101000001010001101001 := by decide +kernel
lemma a_val_32 : a 32 = 1100110110101000001010001101001 := by
  rw [a_eq 32 (by norm_num), aN_32]; norm_num
lemma aN_33 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 33)).testBit (12960 + k) then 10 ^ (33 - k) else 0)) (33 + 1)) = 1100110010010001111101011100001001 := by decide +kernel
lemma a_val_33 : a 33 = 1100110010010001111101011100001001 := by
  rw [a_eq 33 (by norm_num), aN_33]; norm_num
lemma aN_34 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 34)).testBit (12960 + k) then 10 ^ (34 - k) else 0)) (34 + 1)) = 10110011011011101110000010111101001 := by decide +kernel
lemma a_val_34 : a 34 = 10110011011011101110000010111101001 := by
  rw [a_eq 34 (by norm_num), aN_34]; norm_num
lemma aN_35 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 35)).testBit (12960 + k) then 10 ^ (35 - k) else 0)) (35 + 1)) = 10011001001010101001110011110001001 := by decide +kernel
lemma a_val_35 : a 35 = 10011001001010101001110011110001001 := by
  rw [a_eq 35 (by norm_num), aN_35]; norm_num
lemma aN_36 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 36)).testBit (12960 + k) then 10 ^ (36 - k) else 0)) (36 + 1)) = 11001101101010101000001010001101001 := by decide +kernel
lemma a_val_36 : a 36 = 11001101101010101000001010001101001 := by
  rw [a_eq 36 (by norm_num), aN_36]; norm_num
lemma aN_37 : (@Nat.rec (fun _ => ℕ) 0 (fun (k : ℕ) (acc : ℕ) => acc + (if ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 37)).testBit (12960 + k) then 10 ^ (37 - k) else 0)) (37 + 1)) = 11001100100100010001111101011100001001 := by decide +kernel
lemma a_val_37 : a 37 = 11001100100100010001111101011100001001 := by
  rw [a_eq 37 (by norm_num), aN_37]; norm_num

open PowerSeries in
set_option maxHeartbeats 4000000 in
lemma gf_claim (hrec : ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8)) :
    PowerSeries.mk (fun n => (a n : ℤ)) * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℤ) =
      -1000000000000000000000 * X ^ 33 - 910000000000000000000 * X ^ 32 + 899900091000000000000000000 * X ^ 31 + 8909991000000000000000000 * X ^ 30 - 10901099000000000000000000 * X ^ 29 + 990110000000000000000000 * X ^ 28 - 899889891000000000000000000 * X ^ 27 - 8920890900000000000000000 * X ^ 26 + 10901980100000000000000000 * X ^ 25 - 989089010000000000000000 * X ^ 24 - 10121010000000000000000 * X ^ 23 + 10901100000000000000000 * X ^ 22 - 990999000000000000000 * X ^ 21 - 10011000000000000000 * X ^ 20 + 10911100000000000000 * X ^ 19 - 90010000000000000 * X ^ 18 - 9000000000000 * X ^ 17 + 10901000000000000 * X ^ 16 - 101000000000000 * X ^ 15 - 91100000000000 * X ^ 14 - 990000000000 * X ^ 13 - 1000000000 * X ^ 12 - 88900000000 * X ^ 11 - 900000000 * X ^ 10 + 1090000000 * X ^ 9 - 8900000 * X ^ 8 - 10000 * X ^ 7 + 1091000 * X ^ 6 - 9000 * X ^ 5 - 9000 * X ^ 4 + 1001 * X ^ 3 + X ^ 2 + X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * (s * X ^ 0) + C (-10001 : ℤ) * (s * X ^ 4) + C (10000 : ℤ) * (s * X ^ 8) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-1000000000000000000000 * X ^ 33 - 910000000000000000000 * X ^ 32 + 899900091000000000000000000 * X ^ 31 + 8909991000000000000000000 * X ^ 30 - 10901099000000000000000000 * X ^ 29 + 990110000000000000000000 * X ^ 28 - 899889891000000000000000000 * X ^ 27 - 8920890900000000000000000 * X ^ 26 + 10901980100000000000000000 * X ^ 25 - 989089010000000000000000 * X ^ 24 - 10121010000000000000000 * X ^ 23 + 10901100000000000000000 * X ^ 22 - 990999000000000000000 * X ^ 21 - 10011000000000000000 * X ^ 20 + 10911100000000000000 * X ^ 19 - 90010000000000000 * X ^ 18 - 9000000000000 * X ^ 17 + 10901000000000000 * X ^ 16 - 101000000000000 * X ^ 15 - 91100000000000 * X ^ 14 - 990000000000 * X ^ 13 - 1000000000 * X ^ 12 - 88900000000 * X ^ 11 - 900000000 * X ^ 10 + 1090000000 * X ^ 9 - 8900000 * X ^ 8 - 10000 * X ^ 7 + 1091000 * X ^ 6 - 9000 * X ^ 5 - 9000 * X ^ 4 + 1001 * X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (1001 : ℤ) * X ^ 3 + C (-9000 : ℤ) * X ^ 4 + C (-9000 : ℤ) * X ^ 5 + C (1091000 : ℤ) * X ^ 6 + C (-10000 : ℤ) * X ^ 7 + C (-8900000 : ℤ) * X ^ 8 + C (1090000000 : ℤ) * X ^ 9 + C (-900000000 : ℤ) * X ^ 10 + C (-88900000000 : ℤ) * X ^ 11 + C (-1000000000 : ℤ) * X ^ 12 + C (-990000000000 : ℤ) * X ^ 13 + C (-91100000000000 : ℤ) * X ^ 14 + C (-101000000000000 : ℤ) * X ^ 15 + C (10901000000000000 : ℤ) * X ^ 16 + C (-9000000000000 : ℤ) * X ^ 17 + C (-90010000000000000 : ℤ) * X ^ 18 + C (10911100000000000000 : ℤ) * X ^ 19 + C (-10011000000000000000 : ℤ) * X ^ 20 + C (-990999000000000000000 : ℤ) * X ^ 21 + C (10901100000000000000000 : ℤ) * X ^ 22 + C (-10121010000000000000000 : ℤ) * X ^ 23 + C (-989089010000000000000000 : ℤ) * X ^ 24 + C (10901980100000000000000000 : ℤ) * X ^ 25 + C (-8920890900000000000000000 : ℤ) * X ^ 26 + C (-899889891000000000000000000 : ℤ) * X ^ 27 + C (990110000000000000000000 : ℤ) * X ^ 28 + C (-10901099000000000000000000 : ℤ) * X ^ 29 + C (8909991000000000000000000 : ℤ) * X ^ 30 + C (899900091000000000000000000 : ℤ) * X ^ 31 + C (-910000000000000000000 : ℤ) * X ^ 32 + C (-1000000000000000000000 : ℤ) * X ^ 33 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hrhs]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n ≤ 33
  · interval_cases n <;> norm_num [a_val_0, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7, a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13, a_val_14, a_val_15, a_val_16, a_val_17, a_val_18, a_val_19, a_val_20, a_val_21, a_val_22, a_val_23, a_val_24, a_val_25, a_val_26, a_val_27, a_val_28, a_val_29, a_val_30, a_val_31, a_val_32, a_val_33]
  · have hr := hrec n (by omega)
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega, show n ≠ 17 by omega, show n ≠ 18 by omega, show n ≠ 19 by omega, show n ≠ 20 by omega, show n ≠ 21 by omega, show n ≠ 22 by omega, show n ≠ 23 by omega, show n ≠ 24 by omega, show n ≠ 25 by omega, show n ≠ 26 by omega, show n ≠ 27 by omega, show n ≠ 28 by omega, show n ≠ 29 by omega, show n ≠ 30 by omega, show n ≠ 31 by omega, show n ≠ 32 by omega, show n ≠ 33 by omega, show 4 ≤ n by omega, show 8 ≤ n by omega]
    linarith

lemma map_series (f : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
      PowerSeries.mk (fun n => (f n : ℚ)) := by
  ext n; simp

theorem main_of_rec (hrec : ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8)) :
    type_of% @OMA.S_oeis_a282985.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact_mod_cast hrec n hn
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (gf_claim hrec)
    simpa only [map_mul, map_one, map_add, map_sub, map_pow, map_neg, map_ofNat,
      PowerSeries.map_X, map_series] using h

lemma shiftS (H1 : (∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0)) (m t : ℕ) (hm : m ≤ 14) (ht : 30 ≤ t) : (∑ k ∈ Finset.range m, if cell 541 (t + 4) (k : ℤ) 0 then (10 : ℤ) ^ ((t + 4) - k) else 0) = 10000 * (∑ k ∈ Finset.range m, if cell 541 t (k : ℤ) 0 then (10 : ℤ) ^ (t - k) else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m := Finset.mem_range.mp hk
  rw [H1 t ht k (by omega)]
  split_ifs
  · rw [show t + 4 - k = (t - k) + 4 by omega, pow_add]; ring
  · simp

lemma split_a (t : ℕ) (ht : 9 ≤ t) : a t = (∑ k ∈ Finset.range 10, if cell 541 t (k : ℤ) 0 then (10 : ℤ) ^ (t - k) else 0) + (∑ x ∈ Finset.range (t - 9), if cell 541 t ((10 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t - (10 + x)) else 0) := by
  unfold a
  rw [show t + 1 = 10 + (t - 9) by omega, Finset.sum_range_add]

lemma split_a4 (H1 : (∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0)) (H2 : (∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0)) (t : ℕ) (ht : 30 ≤ t) :
    a (t + 4) = 10000 * (∑ k ∈ Finset.range 14, if cell 541 t (k : ℤ) 0 then (10 : ℤ) ^ (t - k) else 0) + (∑ x ∈ Finset.range (t - 9), if cell 541 t ((10 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t - (10 + x)) else 0) := by
  have h14 := shiftS H1 14 t (le_refl _) ht
  have e : a (t + 4) = (∑ k ∈ Finset.range 14, if cell 541 (t + 4) (k : ℤ) 0 then (10 : ℤ) ^ ((t + 4) - k) else 0) + ∑ x ∈ Finset.range (t - 9),
      (if cell 541 (t + 4) ((14 + x : ℕ) : ℤ) 0 then (10 : ℤ) ^ (t + 4 - (14 + x)) else 0) := by
    unfold a
    rw [show t + 4 + 1 = 14 + (t - 9) by omega, Finset.sum_range_add]
  rw [e, h14]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x < t - 9 := Finset.mem_range.mp hx
  have h2 := H2 t ht (10 + x) (by omega) (by omega)
  have e1 : ((14 + x : ℕ) : ℤ) = ((10 + x : ℕ) : ℤ) + 4 := by push_cast; ring
  rw [e1, h2, show t + 4 - (14 + x) = t - (10 + x) by omega]

theorem rec_of_axis (H1 : (∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0)) (H2 : (∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0)) :
    ∀ n : ℕ, 34 ≤ n → a n = 10001 * a (n - 4) - 10000 * a (n - 8) := by
  intro n hn
  by_cases h38 : 38 ≤ n
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 8 := ⟨n - 8, by omega⟩
    have ht : 30 ≤ t := by omega
    have s1 := split_a4 H1 H2 (t + 4) (by omega)
    have s2 := split_a (t + 4) (by omega)
    have s3 := split_a4 H1 H2 t ht
    have s4 := split_a t (by omega)
    have s5 := shiftS H1 14 t (le_refl _) ht
    have s6 := shiftS H1 10 t (by norm_num) ht
    have e8 : t + 4 + 4 = t + 8 := by omega
    rw [e8] at s1
    have e9 : t + 8 - 4 = t + 4 := by omega
    have e10 : t + 8 - 8 = t := by omega
    rw [e9, e10]
    linarith
  · interval_cases n <;> norm_num [a_val_0, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7, a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13, a_val_14, a_val_15, a_val_16, a_val_17, a_val_18, a_val_19, a_val_20, a_val_21, a_val_22, a_val_23, a_val_24, a_val_25, a_val_26, a_val_27, a_val_28, a_val_29, a_val_30, a_val_31, a_val_32, a_val_33, a_val_34, a_val_35, a_val_36, a_val_37]

theorem main_of_axis (H1 : (∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0)) (H2 : (∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0)) : type_of% @OMA.S_oeis_a282985.main :=
  main_of_rec (rec_of_axis H1 H2)

lemma h2_small : ∀ s < 3, ∀ x < 33, 10 ≤ x → x ≤ s + 30 →
    ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 34))).testBit (12960 + (x + 4)) = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 30))).testBit (12960 + x) := by
  decide +kernel

lemma axisH2_of_mid (H : (∀ t : ℕ, 33 ≤ t → ∀ x : ℕ, 10 ≤ x → x + 24 < t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0)) : (∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0) := by
  intro t ht x hx hxt
  by_cases h33 : 33 ≤ t
  · by_cases hm : x + 24 < t
    · exact H t h33 x hx hm
    · exact axis_tip t (x : ℤ) h33 (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
    have hs : s < 3 := by omega
    have c1 := sim_spec (s + 30 + 4) (x + 4 + 80) 80 (by omega) (by omega) (by omega) (by omega)
    have c2 := sim_spec (s + 30) (x + 80) 80 (by omega) (by omega) (by omega) (by omega)
    have e1 : ((x + 4 + 80 : ℕ) : ℤ) - 80 = (x : ℤ) + 4 := by push_cast; ring
    have e2 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by push_cast; ring
    have e0 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
    rw [e1, e0] at c1
    rw [e2, e0] at c2
    rw [c1, c2]
    have k := h2_small s hs x (by omega) hx (by omega)
    have i1 : 80 * 161 + (x + 4 + 80) = 12960 + (x + 4) := by omega
    have i2 : 80 * 161 + (x + 80) = 12960 + x := by omega
    have i3 : s + 30 + 4 = s + 34 := by omega
    rw [i1, i2, i3]
    exact k

theorem main_of_mid (H1 : (∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0)) (H2 : (∀ t : ℕ, 33 ≤ t → ∀ x : ℕ, 10 ≤ x → x + 24 < t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0)) : type_of% @OMA.S_oeis_a282985.main :=
  main_of_axis H1 (axisH2_of_mid H2)

lemma rb_lr : ∀ c l r u d : Bool, (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat l + Bool.toNat r + Bool.toNat u + Bool.toNat d))) = (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat r + Bool.toNat l + Bool.toNat u + Bool.toNat d))) := by decide
lemma rb_ud : ∀ c l r u d : Bool, (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat l + Bool.toNat r + Bool.toNat u + Bool.toNat d))) = (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat l + Bool.toNat r + Bool.toNat d + Bool.toNat u))) := by decide
lemma rb_sw : ∀ c l r u d : Bool, (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat l + Bool.toNat r + Bool.toNat u + Bool.toNat d))) = (Nat.testBit 541 (Bool.toNat c + 2 * (Bool.toNat u + Bool.toNat d + Bool.toNat l + Bool.toNat r))) := by decide

lemma cell_neg_x : ∀ (t : ℕ) (i j : ℤ), cell 541 t (-i) j = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t (-i) j, cell_succ t i j, cell_neg_x t i j,
        show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring,
        cell_neg_x t (i - 1) j, cell_neg_x t (i + 1) j, cell_neg_x t i (j + 1),
        cell_neg_x t i (j - 1)]
      exact rb_lr _ _ _ _ _

lemma cell_neg_y : ∀ (t : ℕ) (i j : ℤ), cell 541 t i (-j) = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i (-j), cell_succ t i j, cell_neg_y t i j,
        show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring,
        cell_neg_y t i (j - 1), cell_neg_y t i (j + 1), cell_neg_y t (i + 1) j,
        cell_neg_y t (i - 1) j]
      exact rb_ud _ _ _ _ _

lemma cell_swap : ∀ (t : ℕ) (i j : ℤ), cell 541 t i j = cell 541 t j i
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i j, cell_succ t j i, cell_swap t i j, cell_swap t (i + 1) j,
        cell_swap t (i - 1) j, cell_swap t i (j + 1), cell_swap t i (j - 1)]
      exact rb_sw _ _ _ _ _

lemma succ_row0 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 0 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t x 0) + 2 * (Bool.toNat (cell 541 t (x + 1) 0) + Bool.toNat (cell 541 t (x - 1) 0) + Bool.toNat (cell 541 t x 1) + Bool.toNat (cell 541 t x 1)))) := by
  rw [cell_succ, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_y t x 1]

lemma succ_row1 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 1 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t x 1) + 2 * (Bool.toNat (cell 541 t (x + 1) 1) + Bool.toNat (cell 541 t (x - 1) 1) + Bool.toNat (cell 541 t x 2) + Bool.toNat (cell 541 t x 0)))) := by
  rw [cell_succ, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num]

lemma succ_row2 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 2 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t x 2) + 2 * (Bool.toNat (cell 541 t (x + 1) 2) + Bool.toNat (cell 541 t (x - 1) 2) + Bool.toNat (cell 541 t x 3) + Bool.toNat (cell 541 t x 1)))) := by
  rw [cell_succ, show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num]

lemma succ_row3 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 3 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t x 3) + 2 * (Bool.toNat (cell 541 t (x + 1) 3) + Bool.toNat (cell 541 t (x - 1) 3) + Bool.toNat (cell 541 t x 4) + Bool.toNat (cell 541 t x 2)))) := by
  rw [cell_succ, show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num]

lemma succ_00 (t : ℕ) : cell 541 (t + 1) 0 0 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t 0 0) + 2 * (Bool.toNat (cell 541 t 1 0) + Bool.toNat (cell 541 t 1 0) + Bool.toNat (cell 541 t 0 1) + Bool.toNat (cell 541 t 0 1)))) := by
  rw [succ_row0, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_x t 1 0]

lemma succ_01 (t : ℕ) : cell 541 (t + 1) 0 1 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t 0 1) + 2 * (Bool.toNat (cell 541 t 1 1) + Bool.toNat (cell 541 t 1 1) + Bool.toNat (cell 541 t 2 0) + Bool.toNat (cell 541 t 0 0)))) := by
  rw [succ_row1, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_x t 1 1, cell_swap t 0 2]

lemma succ_11 (t : ℕ) : cell 541 (t + 1) 1 1 =
    (Nat.testBit 541 (Bool.toNat (cell 541 t 1 1) + 2 * (Bool.toNat (cell 541 t 2 1) + Bool.toNat (cell 541 t 0 1) + Bool.toNat (cell 541 t 2 1) + Bool.toNat (cell 541 t 1 0)))) := by
  rw [succ_row1, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    cell_swap t 1 2]

def H1 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 →
  ¬ (OMA.S_oeis_a282985.cell 541 t 7 2 = true ∧ OMA.S_oeis_a282985.cell 541 t 8 3 = true)
def H2 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 → OMA.S_oeis_a282985.cell 541 t 11 3 = false
def H3 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  (OMA.S_oeis_a282985.cell 541 t 11 3 = true ∨ OMA.S_oeis_a282985.cell 541 t 12 4 = true)

lemma r1_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : (if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool) = (if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool) := by
  have h1 : ¬ a < 8 := by omega
  have h2 : ¬ b < 8 := by omega
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

set_option maxHeartbeats 4000000 in
lemma q0_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : (if a < 11 then (if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool) else decide (a % 2 = 0) : Bool) = (if b < 11 then (if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool) else decide (b % 2 = 0) : Bool) := by
  have h1 : ¬ a < 11 := by omega
  have h2 : ¬ b < 11 := by omega
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

set_option maxHeartbeats 4000000 in
lemma P0_congr (r a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) :
    (if r = 0 then (if a < 11 then (if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool) else decide (a % 2 = 0) : Bool) else if r = 1 then !((if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool)) else if r = 2 then (if a = 0 then true else (if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool)) else (if a = 0 then false else !((if a < 11 then (if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool) else decide (a % 2 = 0) : Bool))) : Bool) = (if r = 0 then (if b < 11 then (if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool) else decide (b % 2 = 0) : Bool) else if r = 1 then !((if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool)) else if r = 2 then (if b = 0 then true else (if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool)) else (if b = 0 then false else !((if b < 11 then (if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool) else decide (b % 2 = 0) : Bool))) : Bool) := by
  have h1 : ¬ a = 0 := by omega
  have h2 : ¬ b = 0 := by omega
  rw [q0_congr a b ha hb e, r1_congr a b ha hb e]
  simp only [if_neg h1, if_neg h2]

set_option maxHeartbeats 4000000 in
lemma P1_congr (r a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) :
    (((if a < 8 then decide (2 ≤ a % 4) else decide (a ≠ 8 ∧ a % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)) = (((if b < 8 then decide (2 ≤ b % 4) else decide (b ≠ 8 ∧ b % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)) := by
  rw [r1_congr a b ha hb e]

set_option maxHeartbeats 4000000 in
lemma L0z : ∀ r < 4, (Nat.testBit 541 (Bool.toNat ((if r = 0 then (if 0 < 11 then (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool) else decide (0 % 2 = 0) : Bool) else if r = 1 then !((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) else if r = 2 then (if 0 = 0 then true else (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) else (if 0 = 0 then false else !((if 0 < 11 then (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool) else decide (0 % 2 = 0) : Bool))) : Bool)) + 2 * (Bool.toNat ((if r = 0 then (if 1 < 11 then (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool) else decide (1 % 2 = 0) : Bool) else if r = 1 then !((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) else if r = 2 then (if 1 = 0 then true else (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) else (if 1 = 0 then false else !((if 1 < 11 then (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool) else decide (1 % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((if r = 0 then (if 1 < 11 then (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool) else decide (1 % 2 = 0) : Bool) else if r = 1 then !((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) else if r = 2 then (if 1 = 0 then true else (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) else (if 1 = 0 then false else !((if 1 < 11 then (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool) else decide (1 % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (if ((r + 1) % 4) = 0 then (if 0 < 11 then (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool) else decide (0 % 2 = 0) : Bool) else if ((r + 1) % 4) = 1 then !((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) else if ((r + 1) % 4) = 2 then (if 0 = 0 then true else (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) else (if 0 = 0 then false else !((if 0 < 11 then (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool) else decide (0 % 2 = 0) : Bool))) : Bool) := by
  intro r hr
  interval_cases r <;> decide +kernel
set_option maxHeartbeats 4000000 in
lemma L1z : ∀ r < 4, (Nat.testBit 541 (Bool.toNat ((((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + 2 * (Bool.toNat ((((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((if r = 0 then (if 2 < 11 then (if 2 < 8 then decide (2 ≤ 2 % 4) else decide (2 ≠ 8 ∧ 2 % 4 ≠ 3) : Bool) else decide (2 % 2 = 0) : Bool) else if r = 1 then !((if 2 < 8 then decide (2 ≤ 2 % 4) else decide (2 ≠ 8 ∧ 2 % 4 ≠ 3) : Bool)) else if r = 2 then (if 2 = 0 then true else (if 2 < 8 then decide (2 ≤ 2 % 4) else decide (2 ≠ 8 ∧ 2 % 4 ≠ 3) : Bool)) else (if 2 = 0 then false else !((if 2 < 11 then (if 2 < 8 then decide (2 ≤ 2 % 4) else decide (2 ≠ 8 ∧ 2 % 4 ≠ 3) : Bool) else decide (2 % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((if r = 0 then (if 0 < 11 then (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool) else decide (0 % 2 = 0) : Bool) else if r = 1 then !((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) else if r = 2 then (if 0 = 0 then true else (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) else (if 0 = 0 then false else !((if 0 < 11 then (if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool) else decide (0 % 2 = 0) : Bool))) : Bool))))) = (((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) != decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L1o : ∀ r < 4, (Nat.testBit 541 (Bool.toNat ((((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + 2 * (Bool.toNat ((((if 2 < 8 then decide (2 ≤ 2 % 4) else decide (2 ≠ 8 ∧ 2 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if 0 < 8 then decide (2 ≤ 0 % 4) else decide (0 ≠ 8 ∧ 0 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if 2 < 8 then decide (2 ≤ 2 % 4) else decide (2 ≠ 8 ∧ 2 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((if r = 0 then (if 1 < 11 then (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool) else decide (1 % 2 = 0) : Bool) else if r = 1 then !((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) else if r = 2 then (if 1 = 0 then true else (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) else (if 1 = 0 then false else !((if 1 < 11 then (if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool) else decide (1 % 2 = 0) : Bool))) : Bool))))) = (((if 1 < 8 then decide (2 ≤ 1 % 4) else decide (1 ≠ 8 ∧ 1 % 4 ≠ 3) : Bool)) != decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L0 : ∀ r < 4, ∀ x < 18, 1 ≤ x →
    (Nat.testBit 541 (Bool.toNat ((if r = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if r = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if r = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool)) + 2 * (Bool.toNat ((if r = 0 then (if (x + 1) < 11 then (if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool) else decide ((x + 1) % 2 = 0) : Bool) else if r = 1 then !((if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) else if r = 2 then (if (x + 1) = 0 then true else (if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) else (if (x + 1) = 0 then false else !((if (x + 1) < 11 then (if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool) else decide ((x + 1) % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((if r = 0 then (if (x - 1) < 11 then (if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool) else decide ((x - 1) % 2 = 0) : Bool) else if r = 1 then !((if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) else if r = 2 then (if (x - 1) = 0 then true else (if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) else (if (x - 1) = 0 then false else !((if (x - 1) < 11 then (if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool) else decide ((x - 1) % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (if ((r + 1) % 4) = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if ((r + 1) % 4) = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if ((r + 1) % 4) = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) := by
  intro r hr x hx h1
  interval_cases r <;> interval_cases x <;> decide +kernel
set_option maxHeartbeats 4000000 in
lemma L1a : ∀ r < 4, ∀ x < 18, 8 ≤ x →
    (Nat.testBit 541 (Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + 2 * (Bool.toNat ((((if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((if r = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if r = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if r = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool))))) = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L1b : ∀ r < 4, ∀ x < 8, 2 ≤ x → ∀ u : Bool,
    (Nat.testBit 541 (Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + 2 * (Bool.toNat ((((if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat u + Bool.toNat ((if r = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if r = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if r = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool))))) = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L2a : ∀ r < 4, ∀ x < 18, 12 ≤ x →
    (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 1))) + 2 * (Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 0))) + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L2b : ∀ r < 4, ∀ x < 11, 9 ≤ x → ∀ u : Bool,
    (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 1))) + 2 * (Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat u + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L2c : ∀ r < 4, ∀ x < 12, 11 ≤ x → ∀ u : Bool, (r % 2 = 1 → u = false) →
    (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 1))) + 2 * (Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat u + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma L2d : ∀ r < 4, ∀ l u : Bool, (r % 2 = 1 → ¬ (l = true ∧ u = true)) →
    (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 1))) + 2 * (Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat l + Bool.toNat u + Bool.toNat ((((if 8 < 8 then decide (2 ≤ 8 % 4) else decide (8 ≠ 8 ∧ 8 % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 1)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L3a : ∀ r < 4, ∀ u : Bool, (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 0))) + 2 * (Bool.toNat ((decide (r % 2 = 0))) + Bool.toNat ((decide (r % 2 = 0))) + Bool.toNat u + Bool.toNat ((decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 0)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma L3b : ∀ r < 4, ∀ l u : Bool, (r % 2 = 0 → (l = true ∨ u = true)) → (r % 2 = 1 → l = false) →
    (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 0))) + 2 * (Bool.toNat ((decide (r % 2 = 0))) + Bool.toNat l + Bool.toNat u + Bool.toNat ((decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 0)) := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma P0_small : ∀ r < 4, ∀ x < 12, 10 ≤ x → (if r = 0 then (if (x + 4) < 11 then (if (x + 4) < 8 then decide (2 ≤ (x + 4) % 4) else decide ((x + 4) ≠ 8 ∧ (x + 4) % 4 ≠ 3) : Bool) else decide ((x + 4) % 2 = 0) : Bool) else if r = 1 then !((if (x + 4) < 8 then decide (2 ≤ (x + 4) % 4) else decide ((x + 4) ≠ 8 ∧ (x + 4) % 4 ≠ 3) : Bool)) else if r = 2 then (if (x + 4) = 0 then true else (if (x + 4) < 8 then decide (2 ≤ (x + 4) % 4) else decide ((x + 4) ≠ 8 ∧ (x + 4) % 4 ≠ 3) : Bool)) else (if (x + 4) = 0 then false else !((if (x + 4) < 11 then (if (x + 4) < 8 then decide (2 ≤ (x + 4) % 4) else decide ((x + 4) ≠ 8 ∧ (x + 4) % 4 ≠ 3) : Bool) else decide ((x + 4) % 2 = 0) : Bool))) : Bool) = (if r = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if r = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if r = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma G0 (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 1 ≤ x) :
    (Nat.testBit 541 (Bool.toNat ((if r = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if r = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if r = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool)) + 2 * (Bool.toNat ((if r = 0 then (if (x + 1) < 11 then (if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool) else decide ((x + 1) % 2 = 0) : Bool) else if r = 1 then !((if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) else if r = 2 then (if (x + 1) = 0 then true else (if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) else (if (x + 1) = 0 then false else !((if (x + 1) < 11 then (if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool) else decide ((x + 1) % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((if r = 0 then (if (x - 1) < 11 then (if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool) else decide ((x - 1) % 2 = 0) : Bool) else if r = 1 then !((if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) else if r = 2 then (if (x - 1) = 0 then true else (if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) else (if (x - 1) = 0 then false else !((if (x - 1) < 11 then (if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool) else decide ((x - 1) % 2 = 0) : Bool))) : Bool)) + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (if ((r + 1) % 4) = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if ((r + 1) % 4) = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if ((r + 1) % 4) = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) := by
  by_cases h : x < 18
  · exact L0 r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P0_congr r x z (by omega) (by omega) (by omega),
      P0_congr r (x + 1) (z + 1) (by omega) (by omega) (by omega),
      P0_congr r (x - 1) (z - 1) (by omega) (by omega) (by omega),
      P1_congr r x z (by omega) (by omega) (by omega),
      P0_congr ((r + 1) % 4) x z (by omega) (by omega) (by omega)]
    exact L0 r hr z (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma G1a (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 8 ≤ x) :
    (Nat.testBit 541 (Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + 2 * (Bool.toNat ((((if (x + 1) < 8 then decide (2 ≤ (x + 1) % 4) else decide ((x + 1) ≠ 8 ∧ (x + 1) % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((((if (x - 1) < 8 then decide (2 ≤ (x - 1) % 4) else decide ((x - 1) ≠ 8 ∧ (x - 1) % 4 ≠ 3) : Bool)) != decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((if r = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if r = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if r = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool))))) = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (((r + 1) % 4) % 2 = 1)) := by
  by_cases h : x < 18
  · exact L1a r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P1_congr r x z (by omega) (by omega) (by omega),
      P1_congr r (x + 1) (z + 1) (by omega) (by omega) (by omega),
      P1_congr r (x - 1) (z - 1) (by omega) (by omega) (by omega),
      P0_congr r x z (by omega) (by omega) (by omega),
      P1_congr ((r + 1) % 4) x z (by omega) (by omega) (by omega)]
    exact L1a r hr z (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma G2a (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 12 ≤ x) :
    (Nat.testBit 541 (Bool.toNat ((decide (r % 2 = 1))) + 2 * (Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 1))) + Bool.toNat ((decide (r % 2 = 0))) + Bool.toNat ((((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide (r % 2 = 1)))))) = (decide (((r + 1) % 4) % 2 = 1)) := by
  by_cases h : x < 18
  · exact L2a r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P1_congr r x z (by omega) (by omega) (by omega)]
    exact L2a r hr z (by omega) (by omega)

lemma cell_sim0 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 0 = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)).testBit (80 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 80 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim1 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 1 = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)).testBit (81 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 81 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((81 : ℕ) : ℤ) - 80 = 1 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim2 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 2 = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)).testBit (82 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 82 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((82 : ℕ) : ℤ) - 80 = 2 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim3 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 3 = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) t)).testBit (83 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 83 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((83 : ℕ) : ℤ) - 80 = 3 := by norm_num
  rw [e1, e2] at hs
  exact hs

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma band_check : ∀ s < 4, ∀ d < 3,
    (((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 34))).testBit (80 * 161 + (s + 13 + d + 80)) = (if ((s + 34) % 4) = 0 then (if (s + 13 + d) < 11 then (if (s + 13 + d) < 8 then decide (2 ≤ (s + 13 + d) % 4) else decide ((s + 13 + d) ≠ 8 ∧ (s + 13 + d) % 4 ≠ 3) : Bool) else decide ((s + 13 + d) % 2 = 0) : Bool) else if ((s + 34) % 4) = 1 then !((if (s + 13 + d) < 8 then decide (2 ≤ (s + 13 + d) % 4) else decide ((s + 13 + d) ≠ 8 ∧ (s + 13 + d) % 4 ≠ 3) : Bool)) else if ((s + 34) % 4) = 2 then (if (s + 13 + d) = 0 then true else (if (s + 13 + d) < 8 then decide (2 ≤ (s + 13 + d) % 4) else decide ((s + 13 + d) ≠ 8 ∧ (s + 13 + d) % 4 ≠ 3) : Bool)) else (if (s + 13 + d) = 0 then false else !((if (s + 13 + d) < 11 then (if (s + 13 + d) < 8 then decide (2 ≤ (s + 13 + d) % 4) else decide ((s + 13 + d) ≠ 8 ∧ (s + 13 + d) % 4 ≠ 3) : Bool) else decide ((s + 13 + d) % 2 = 0) : Bool))) : Bool) ∧
     ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 34))).testBit (81 * 161 + (s + 13 + d + 80)) = (((if (s + 13 + d) < 8 then decide (2 ≤ (s + 13 + d) % 4) else decide ((s + 13 + d) ≠ 8 ∧ (s + 13 + d) % 4 ≠ 3) : Bool)) != decide (((s + 34) % 4) % 2 = 1)) ∧
     ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 34))).testBit (82 * 161 + (s + 13 + d + 80)) = (decide (((s + 34) % 4) % 2 = 1)) ∧
     ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 34))).testBit (83 * 161 + (s + 13 + d + 80)) = (decide (((s + 34) % 4) % 2 = 0))) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma inv_check : ∀ x < 14,
    (((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 34)).testBit (80 * 161 + (x + 80)) = (if (34 % 4) = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if (34 % 4) = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if (34 % 4) = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) ∧
     ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 34)).testBit (81 * 161 + (x + 80)) = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide ((34 % 4) % 2 = 1)) ∧
     (8 ≤ x → ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 34)).testBit (82 * 161 + (x + 80)) = (decide ((34 % 4) % 2 = 1))) ∧
     (12 ≤ x → ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) 34)).testBit (83 * 161 + (x + 80)) = (decide ((34 % 4) % 2 = 0)))) := by
  decide +kernel

lemma h1_small : ∀ s < 4, ∀ k < 14,
    ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 34))).testBit (80 * 161 + (k + 80)) = ((@Nat.rec (fun _ => ℕ) (2 ^ 12960) (fun (_ : ℕ) (g : ℕ) => (let wl := g >>> 1; let wr := g <<< 1; let wu := g >>> 161; let wd := g <<< 161; let wa := wl ^^^ wr; let wb := wl &&& wr; let wc := wu ^^^ wd; let we := wu &&& wd; let wp := wa ^^^ wc; let wk := wa &&& wc; let ws := (wb ^^^ we) ^^^ wk; let wq := wb &&& we; let wh := wp &&& ws; let wi := wp ^^^ wh; (g &&& (wi ||| wq)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (wh ||| wq))))) (s + 30))).testBit (80 * 161 + (k + 80)) := by
  decide +kernel

theorem band : ∀ t : ℕ, 34 ≤ t → ∀ x : ℕ, 12 ≤ x → x + 19 ≤ t → t ≤ x + 21 → (cell 541 t (x : ℤ) 0 = (if (t % 4) = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if (t % 4) = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if (t % 4) = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) ∧ cell 541 t (x : ℤ) 1 = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide ((t % 4) % 2 = 1)) ∧ (8 ≤ x → cell 541 t (x : ℤ) 2 = (decide ((t % 4) % 2 = 1))) ∧ (12 ≤ x → cell 541 t (x : ℤ) 3 = (decide ((t % 4) % 2 = 0)))) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht x hx h1 h2
    by_cases hsm : t < 38
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 34 := ⟨t - 34, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, x = s + 13 + d := ⟨x - (s + 13), by omega⟩
      have hc := band_check s (by omega) d (by omega)
      rw [cell_sim0 (s + 34) (s + 13 + d) (by omega), cell_sim1 (s + 34) (s + 13 + d) (by omega),
        cell_sim2 (s + 34) (s + 13 + d) (by omega), cell_sim3 (s + 34) (s + 13 + d) (by omega)]
      exact ⟨hc.1, hc.2.1, fun _ => hc.2.2.1, fun _ => hc.2.2.2⟩
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 37 := ⟨t - 37, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, x = z + 4 := ⟨x - 4, by omega⟩
      have hp := ih (n + 33) (by omega) (by omega) z (by omega) (by omega) (by omega)
      have t0 := tip n (z : ℤ) 0 (by omega) (by omega)
      have t1 := tip n (z : ℤ) 1 (by omega) (by omega)
      have t2 := tip n (z : ℤ) 2 (by omega) (by omega)
      have t3 := tip n (z : ℤ) 3 (by omega) (by omega)
      have ez : ((z + 4 : ℕ) : ℤ) = (z : ℤ) + 4 := by omega
      have em : (n + 37) % 4 = (n + 33) % 4 := by omega
      rw [ez, t0, t1, t2, t3, em,
        P0_congr ((n + 33) % 4) (z + 4) z (by omega) (by omega) (by omega),
        P1_congr ((n + 33) % 4) (z + 4) z (by omega) (by omega) (by omega)]
      exact ⟨hp.1, hp.2.1, fun _ => hp.2.2.1 (by omega), fun _ => hp.2.2.2 (by omega)⟩

theorem inv (hi : H1) (hii : H2) (hiii : H3) :
    ∀ t : ℕ, 34 ≤ t → ∀ x : ℕ, x + 21 ≤ t → (cell 541 t (x : ℤ) 0 = (if (t % 4) = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if (t % 4) = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if (t % 4) = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) ∧ cell 541 t (x : ℤ) 1 = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide ((t % 4) % 2 = 1)) ∧ (8 ≤ x → cell 541 t (x : ℤ) 2 = (decide ((t % 4) % 2 = 1))) ∧ (12 ≤ x → cell 541 t (x : ℤ) 3 = (decide ((t % 4) % 2 = 0)))) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro x hx
    rw [cell_sim0 34 x (by omega), cell_sim1 34 x (by omega), cell_sim2 34 x (by omega),
      cell_sim3 34 x (by omega)]
    exact inv_check x (by omega)
  | succ t ht ih =>
    have K : ∀ x : ℕ, x + 19 ≤ t → (cell 541 t (x : ℤ) 0 = (if (t % 4) = 0 then (if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool) else if (t % 4) = 1 then !((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else if (t % 4) = 2 then (if x = 0 then true else (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) else (if x = 0 then false else !((if x < 11 then (if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool) else decide (x % 2 = 0) : Bool))) : Bool) ∧ cell 541 t (x : ℤ) 1 = (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide ((t % 4) % 2 = 1)) ∧ (8 ≤ x → cell 541 t (x : ℤ) 2 = (decide ((t % 4) % 2 = 1))) ∧ (12 ≤ x → cell 541 t (x : ℤ) 3 = (decide ((t % 4) % 2 = 0)))) := by
      intro x hx
      by_cases h : x + 21 ≤ t
      · exact ih x h
      · exact band t ht x (by omega) hx (by omega)
    have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have er : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
    intro x hx
    have kc := K x (by omega)
    have kr := K (x + 1) (by omega)
    have e1 : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
    rw [er]
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      by_cases hx0 : x = 0
      · subst hx0
        have k1 := K 1 (by omega)
        rw [Nat.cast_zero] at kc
        rw [Nat.cast_one] at k1
        rw [Nat.cast_zero, succ_00, kc.1, k1.1, kc.2.1]
        exact L0z (t % 4) hr
      · have kl := K (x - 1) (by omega)
        have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [succ_row0, e1, e2, kc.1, kr.1, kl.1, kc.2.1]
        exact G0 (t % 4) hr x (by omega)
    ·
      by_cases hx0 : x = 0
      · subst hx0
        have k1 := K 1 (by omega)
        have k2 := K 2 (by omega)
        rw [Nat.cast_zero] at kc
        rw [Nat.cast_one] at k1
        rw [Nat.cast_ofNat] at k2
        rw [Nat.cast_zero, succ_01, kc.2.1, k1.2.1, k2.1, kc.1]
        exact L1z (t % 4) hr
      · by_cases hx1 : x = 1
        · subst hx1
          have k0 := K 0 (by omega)
          have k2 := K 2 (by omega)
          rw [Nat.cast_zero] at k0
          rw [Nat.cast_one] at kc
          rw [Nat.cast_ofNat] at k2
          rw [Nat.cast_one, succ_11, kc.2.1, k2.2.1, k0.2.1, kc.1]
          exact L1o (t % 4) hr
        · have kl := K (x - 1) (by omega)
          have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
          rw [succ_row1, e1, e2, kc.2.1, kr.2.1, kl.2.1, kc.1]
          by_cases h8 : 8 ≤ x
          · rw [kc.2.2.1 h8]
            exact G1a (t % 4) hr x h8
          · exact L1b (t % 4) hr x (by omega) (by omega) _
    ·
      intro h8
      have kl := K (x - 1) (by omega)
      have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [succ_row2, e1, e2, kc.2.2.1 h8, kr.2.2.1 (by omega), kc.2.1]
      by_cases hx8 : x = 8
      · have h7 : cell 541 t ((x - 1 : ℕ) : ℤ) 2 = cell 541 t 7 2 := by subst hx8; simp
        have h83 : cell 541 t (x : ℤ) 3 = cell 541 t 8 3 := by subst hx8; simp
        have hP : (((if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3) : Bool)) != decide ((t % 4) % 2 = 1)) = (((if 8 < 8 then decide (2 ≤ 8 % 4) else decide (8 ≠ 8 ∧ 8 % 4 ≠ 3) : Bool)) != decide ((t % 4) % 2 = 1)) := by rw [hx8]
        rw [hP]
        exact L2d (t % 4) hr _ _
          (fun h => by rw [h7, h83]; exact hi t (by omega) (by omega))
      · rw [kl.2.2.1 (by omega)]
        by_cases h12 : 12 ≤ x
        · rw [kc.2.2.2 h12]
          exact G2a (t % 4) hr x h12
        · by_cases hx11 : x = 11
          · have h11 : cell 541 t (x : ℤ) 3 = cell 541 t 11 3 := by subst hx11; simp
            exact L2c (t % 4) hr x (by omega) (by omega) _
              (fun h => by rw [h11]; exact hii t (by omega) (by omega))
          · exact L2b (t % 4) hr x (by omega) (by omega) _
    ·
      intro h12
      have kl := K (x - 1) (by omega)
      have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [succ_row3, e1, e2, kc.2.2.2 h12, kr.2.2.2 (by omega), kc.2.2.1 (by omega)]
      by_cases hx12 : x = 12
      · have h11 : cell 541 t ((x - 1 : ℕ) : ℤ) 3 = cell 541 t 11 3 := by subst hx12; simp
        have h124 : cell 541 t (x : ℤ) 4 = cell 541 t 12 4 := by subst hx12; simp
        exact L3b (t % 4) hr _ _
          (fun h => by rw [h11, h124]; exact hiii t (by omega) (by omega))
          (fun h => by rw [h11]; exact hii t (by omega) (by omega))
      · rw [kl.2.2.2 (by omega)]
        exact L3a (t % 4) hr _

theorem axisH1_of_corner (hi : H1) (hii : H2) (hiii : H3) : (∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0) := by
  intro t ht k hk
  by_cases h34 : 34 ≤ t
  · have a1 := (inv hi hii hiii (t + 4) (by omega) k (by omega)).1
    have b1 := (inv hi hii hiii t h34 k (by omega)).1
    rw [a1, b1, show (t + 4) % 4 = t % 4 by omega]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
    rw [show s + 30 + 4 = s + 34 by omega, cell_sim0 (s + 34) k (by omega),
      cell_sim0 (s + 30) k (by omega)]
    exact h1_small s (by omega) k hk

theorem axisH2mid_of_corner (hi : H1) (hii : H2) (hiii : H3) : (∀ t : ℕ, 33 ≤ t → ∀ x : ℕ, 10 ≤ x → x + 24 < t → cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0) := by
  intro t ht x hx hxt
  have a1 := (inv hi hii hiii (t + 4) (by omega) (x + 4) (by omega)).1
  have b1 := (inv hi hii hiii t (by omega) x (by omega)).1
  have e : (x : ℤ) + 4 = ((x + 4 : ℕ) : ℤ) := by omega
  have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [e, a1, b1, show (t + 4) % 4 = t % 4 by omega]
  by_cases h12 : 12 ≤ x
  · exact P0_congr (t % 4) (x + 4) x (by omega) h12 (by omega)
  · exact P0_small (t % 4) hr x (by omega) hx

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282985.main :=
  fun hi hii hiii => main_of_mid (axisH1_of_corner hi hii hiii) (axisH2mid_of_corner hi hii hiii)

end OMA.R_oeis_a282985_R1
