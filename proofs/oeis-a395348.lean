import OMAStatements.S_oeis_a395348
import Mathlib

/-
  The queen-spiral game (OEIS A395349 Red, A395348 Black), machine-checked in Lean 4.

  Number the cells of the grid along a square spiral: 0 at (0,0), 1 at (1,0), anticlockwise.
  Black and Red take turns, Black first. Each puts a queen on the smallest-numbered empty cell that no enemy
  queen attacks (shares a row, a column or a diagonal with). Red's cells a(n) satisfy a(n+4) = a(n) + 8n + 38
  for all n ≥ 0, and Black's cells b(n) satisfy b(n+4) = b(n) + 8n + 34 for n ≥ 2.

  Both conventions are covered: `blk = false` (any queen on the line attacks) and `blk = true` (the attack is
  stopped by a queen strictly between). The proof: an explicit game `play`, Lemmas 1-3 with
  explicit attackers, and the step on rings. The bridge at the end matches it to the
  lefttosolve statement (spiral `pos`, list-based `game`, `sInf` rule): this file proves Black.
-/

namespace QS

abbrev Cell := Int × Int

/-! ## The spiral numbering -/

/-- The ring of a cell: `max |x| |y|`. -/
def ring (z : Cell) : Int := max (z.1.natAbs : Int) (z.2.natAbs : Int)

/-- The spiral number of a cell, read off the four sides of its ring `r`:
right side `(r, y)` for `-r < y ≤ r`, then the top `(x, r)`, the left side `(-r, y)`, the bottom `(x, -r)`. -/
def num (z : Cell) : Int :=
  if z.1 = ring z ∧ -ring z < z.2 then 4 * (ring z * ring z) - 3 * ring z + z.2
  else if z.2 = ring z then 4 * (ring z * ring z) - ring z - z.1
  else if z.1 = -ring z then 4 * (ring z * ring z) + ring z - z.2
  else 4 * (ring z * ring z) + 3 * ring z + z.1


/-! ## The game -/

/-- `p` and `q` share a row, a column or a diagonal. -/
def Line (p q : Cell) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2

/-- `w` lies strictly between `p` and `q` on their common line. -/
def Between (p q w : Cell) : Prop :=
  (p.1 = q.1 ∧ w.1 = p.1 ∧ min p.2 q.2 < w.2 ∧ w.2 < max p.2 q.2) ∨
  (p.2 = q.2 ∧ w.2 = p.2 ∧ min p.1 q.1 < w.1 ∧ w.1 < max p.1 q.1) ∨
  (p.1 - p.2 = q.1 - q.2 ∧ w.1 - w.2 = p.1 - p.2 ∧ min p.1 q.1 < w.1 ∧ w.1 < max p.1 q.1) ∨
  (p.1 + p.2 = q.1 + q.2 ∧ w.1 + w.2 = p.1 + p.2 ∧ min p.1 q.1 < w.1 ∧ w.1 < max p.1 q.1)

/-- Before move `m`, the queen of move `k` attacks cell `z`. With `blk = true`, no queen of an earlier move
may stand strictly between them. -/
def Attacks (blk : Bool) (s : Nat → Cell) (m k : Nat) (z : Cell) : Prop :=
  Line (s k) z ∧ (blk = true → ∀ i, i < m → ¬ Between (s k) z (s i))

/-- Cell `z` is open to the player of move `m` (Black if `m` is even): it is empty and no enemy queen
attacks it. -/
def Avail (blk : Bool) (s : Nat → Cell) (m : Nat) (z : Cell) : Prop :=
  (∀ k, k < m → s k ≠ z) ∧ (∀ k, k < m → k % 2 ≠ m % 2 → ¬ Attacks blk s m k z)

/-- `s` is a play of the game: every move takes the open cell with the smallest spiral number. -/
def IsGame (blk : Bool) (s : Nat → Cell) : Prop :=
  ∀ m, Avail blk s m (s m) ∧ ∀ z, Avail blk s m z → num (s m) ≤ num z

/-- Red's `n`-th cell number (OEIS A395349) and Black's (A395348). -/
def redNum (s : Nat → Cell) (n : Nat) : Int := num (s (2 * n + 1))
def blackNum (s : Nat → Cell) (n : Nat) : Int := num (s (2 * n))

/-! ## Arithmetic facts about `num` -/

theorem num_spec (z : Cell) :
    (z.1 = ring z ∧ -ring z < z.2 ∧ num z = 4 * (ring z * ring z) - 3 * ring z + z.2) ∨
    (¬ (z.1 = ring z ∧ -ring z < z.2) ∧ z.2 = ring z ∧ num z = 4 * (ring z * ring z) - ring z - z.1) ∨
    (¬ (z.1 = ring z ∧ -ring z < z.2) ∧ z.2 ≠ ring z ∧ z.1 = -ring z ∧
      num z = 4 * (ring z * ring z) + ring z - z.2) ∨
    (¬ (z.1 = ring z ∧ -ring z < z.2) ∧ z.2 ≠ ring z ∧ z.1 ≠ -ring z ∧
      num z = 4 * (ring z * ring z) + 3 * ring z + z.1) := by
  unfold num
  split
  · next h => exact Or.inl ⟨h.1, h.2, rfl⟩
  · next h => split
              · next h2 => exact Or.inr (Or.inl ⟨h, h2, rfl⟩)
              · next h2 => split
                           · next h3 => exact Or.inr (Or.inr (Or.inl ⟨h, h2, h3, rfl⟩))
                           · next h3 => exact Or.inr (Or.inr (Or.inr ⟨h, h2, h3, rfl⟩))

theorem ring_spec (z : Cell) :
    z.1 ≤ ring z ∧ -z.1 ≤ ring z ∧ z.2 ≤ ring z ∧ -z.2 ≤ ring z ∧
    (ring z = z.1 ∨ ring z = -z.1 ∨ ring z = z.2 ∨ ring z = -z.2) := by
  unfold ring; omega

/-- On ring `r ≥ 1` the numbers run from `(2r-1)^2` to `(2r+1)^2 - 1`. -/
theorem num_bounds (z : Cell) (h : 1 ≤ ring z) :
    4 * (ring z * ring z) - 4 * ring z + 1 ≤ num z ∧ num z ≤ 4 * (ring z * ring z) + 4 * ring z := by
  have := num_spec z
  have := ring_spec z
  omega

theorem num_zero (z : Cell) (h : ring z = 0) : num z = 0 := by
  have hsq : ring z * ring z = 0 := by rw [h]; rfl
  have := num_spec z
  have := ring_spec z
  omega

theorem sq_step (a b : Int) (hb : 0 ≤ b) (h : b + 1 ≤ a) : b * b + b ≤ a * a - a := by
  obtain ⟨d, rfl⟩ : ∃ d : Int, a = b + 1 + d := ⟨a - b - 1, by omega⟩
  have hd : 0 ≤ d := by omega
  have h1 : 0 ≤ b * d := Int.mul_nonneg hb hd
  have h2 : 0 ≤ d * d := Int.mul_nonneg hd hd
  have h3 : d * b = b * d := Int.mul_comm d b
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- A larger ring means larger numbers. -/
theorem num_lt_of_ring_lt (z w : Cell) (h : ring z < ring w) : num z < num w := by
  have hz0 : 0 ≤ ring z := by have := ring_spec z; omega
  have hw := num_bounds w (by omega)
  have hsq := sq_step (ring w) (ring z) hz0 (by omega)
  rcases Int.lt_or_le 0 (ring z) with hz | hz
  · have := num_bounds z (by omega)
    omega
  · have h0 : ring z = 0 := by omega
    have : ring z * ring z = 0 := by rw [h0]; rfl
    have := num_zero z h0
    omega

theorem num_inj (z w : Cell) (h : num z = num w) : z = w := by
  rcases Int.lt_trichotomy (ring z) (ring w) with hr | hr | hr
  · exact absurd h (Int.ne_of_lt (num_lt_of_ring_lt z w hr))
  · have hsq : ring z * ring z = ring w * ring w := by rw [hr]
    have h1 := num_spec z
    have h2 := num_spec w
    have := ring_spec z
    have := ring_spec w
    apply Prod.ext <;> omega
  · exact absurd h.symm (Int.ne_of_lt (num_lt_of_ring_lt w z hr))

/-! ## Uniqueness: the rule determines the game -/

theorem avail_congr (blk : Bool) (s t : Nat → Cell) (m : Nat) (h : ∀ k, k < m → s k = t k) (z : Cell) :
    Avail blk s m z → Avail blk t m z := by
  intro ⟨h1, h2⟩
  refine ⟨fun k hk => h k hk ▸ h1 k hk, fun k hk hp ⟨hl, hb⟩ => h2 k hk hp ⟨h k hk ▸ hl, ?_⟩⟩
  intro hblk i hi hbet
  rw [h k hk, h i hi] at hbet
  exact hb hblk i hi hbet

theorem game_unique (blk : Bool) (s t : Nat → Cell) (hs : IsGame blk s) (ht : IsGame blk t) :
    ∀ m, s m = t m := by
  have key : ∀ n, ∀ m, m < n → s m = t m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      have hlt : ∀ k, k < m → s k = t k := fun k hk => ih k (by omega)
      have a1 := (hs m).2 (t m) (avail_congr blk t s m (fun k hk => (hlt k hk).symm) (t m) (ht m).1)
      have a2 := (ht m).2 (s m) (avail_congr blk s t m hlt (s m) (hs m).1)
      exact num_inj _ _ (by omega)
  exact fun m => key (m + 1) m (by omega)

/-! ## The explicit play -/

/-- Red's column in row `y`: `-1` for even `y`, `2` for odd `y`. -/
def c (y : Int) : Int := if y % 2 = 0 then -1 else 2

/-- The limit sets: Black in rows 0, 1 (cells `(x, x mod 2)`, `x ≠ -1, 2`) and Red in columns -1, 2
(cells `(c y, y)`, `y ≠ 0, 1`). -/
def InB (z : Cell) : Prop := z.1 ≠ -1 ∧ z.1 ≠ 2 ∧ z.2 = z.1 % 2
def InR (z : Cell) : Prop :=
  z.2 ≠ 0 ∧ z.2 ≠ 1 ∧ ((z.2 % 2 = 0 ∧ z.1 = -1) ∨ (z.2 % 2 = 1 ∧ z.1 = 2))

/-- The game, as found by the proof: six opening moves, then four moves per ring `r ≥ 3`. -/
def play (m : Nat) : Cell :=
  if m = 0 then (0, 0) else if m = 1 then (2, -1) else if m = 2 then (1, 1)
  else if m = 3 then (-1, 2) else if m = 4 then (-2, 0) else if m = 5 then (-1, -2)
  else
    let r : Int := ((m : Int) + 6) / 4
    let j : Int := ((m : Int) + 6) % 4
    if j = 0 then (r, r % 2) else if j = 1 then (c r, r) else if j = 2 then (-r, r % 2) else (c r, -r)

/-- `play m` as linear facts. -/
theorem play_spec (m : Nat) :
    (m = 0 ∧ (play m).1 = 0 ∧ (play m).2 = 0) ∨ (m = 1 ∧ (play m).1 = 2 ∧ (play m).2 = -1) ∨
    (m = 2 ∧ (play m).1 = 1 ∧ (play m).2 = 1) ∨ (m = 3 ∧ (play m).1 = -1 ∧ (play m).2 = 2) ∨
    (m = 4 ∧ (play m).1 = -2 ∧ (play m).2 = 0) ∨ (m = 5 ∧ (play m).1 = -1 ∧ (play m).2 = -2) ∨
    (6 ≤ m ∧ ((m : Int) + 6) % 4 = 0 ∧ (play m).1 = ((m : Int) + 6) / 4 ∧
      (play m).2 = (((m : Int) + 6) / 4) % 2) ∨
    (6 ≤ m ∧ ((m : Int) + 6) % 4 = 1 ∧ (play m).2 = ((m : Int) + 6) / 4 ∧
      (((play m).2 % 2 = 0 ∧ (play m).1 = -1) ∨ ((play m).2 % 2 = 1 ∧ (play m).1 = 2))) ∨
    (6 ≤ m ∧ ((m : Int) + 6) % 4 = 2 ∧ (play m).1 = -(((m : Int) + 6) / 4) ∧
      (play m).2 = (((m : Int) + 6) / 4) % 2) ∨
    (6 ≤ m ∧ ((m : Int) + 6) % 4 = 3 ∧ (play m).2 = -(((m : Int) + 6) / 4) ∧
      (((((m : Int) + 6) / 4) % 2 = 0 ∧ (play m).1 = -1) ∨
       ((((m : Int) + 6) / 4) % 2 = 1 ∧ (play m).1 = 2))) := by
  have hc : ∀ y : Int, (y % 2 = 0 ∧ c y = -1) ∨ (y % 2 = 1 ∧ c y = 2) := by
    intro y; unfold c; split <;> omega
  unfold play
  by_cases h0 : m = 0; · simp [h0]
  by_cases h1 : m = 1; · simp [h1]
  by_cases h2 : m = 2; · simp [h2]
  by_cases h3 : m = 3; · simp [h3]
  by_cases h4 : m = 4; · simp [h4]
  by_cases h5 : m = 5; · simp [h5]
  simp only [h0, h1, h2, h3, h4, h5, ite_false]
  have h6 : 6 ≤ m := by omega
  have hcr := hc (((m : Int) + 6) / 4)
  right; right; right; right; right; right
  split
  · next hj => exact Or.inl ⟨h6, hj, rfl, rfl⟩
  · next hj =>
    split
    · next hj1 => exact Or.inr (Or.inl ⟨h6, hj1, rfl, by simp only; omega⟩)
    · next hj1 =>
      split
      · next hj2 => exact Or.inr (Or.inr (Or.inl ⟨h6, hj2, rfl, rfl⟩))
      · next hj2 => exact Or.inr (Or.inr (Or.inr ⟨h6, by omega, rfl, by simp only; omega⟩))

/-- Every Black move lies in `B`, every Red move in `R`. -/
theorem play_mem (m : Nat) : (m % 2 = 0 → InB (play m)) ∧ (m % 2 = 1 → InR (play m)) := by
  have := play_spec m
  unfold InB InR
  omega

/-- **Lemma 1.** No cell of `B` shares a line with a cell of `R`. -/
theorem lemma1 (p q : Cell) (hp : InB p) (hq : InR q) : ¬ Line p q ∧ ¬ Line q p := by
  unfold InB InR at *
  unfold Line
  omega

/-- No cell of `B ∪ R` lies strictly inside the segment. -/
def Clean (p z : Cell) : Prop := ∀ w, Between p z w → ¬ InB w ∧ ¬ InR w

/-- The index of the move that places a cell of `B` (by its column) or a cell of `R` (by its row). -/
def IdxB (x : Int) (k : Nat) : Prop :=
  (x = 0 ∧ k = 0) ∨ (x = 1 ∧ k = 2) ∨ (x = -2 ∧ k = 4) ∨ (3 ≤ x ∧ (k : Int) = 4 * x - 6) ∨
  (x ≤ -3 ∧ (k : Int) = -4 * x - 4)
def IdxR (y : Int) (k : Nat) : Prop :=
  (y = -1 ∧ k = 1) ∨ (y = 2 ∧ k = 3) ∨ (y = -2 ∧ k = 5) ∨ (3 ≤ y ∧ (k : Int) = 4 * y - 5) ∨
  (y ≤ -3 ∧ (k : Int) = -4 * y - 3)


theorem placedB (z : Cell) (h : InB z) : ∃ k, play k = z ∧ IdxB z.1 k := by
  obtain ⟨x, y⟩ := z
  unfold InB at h
  simp only at h
  unfold IdxB
  rcases (show x = 0 ∨ x = 1 ∨ x = -2 ∨ 3 ≤ x ∨ x ≤ -3 by omega) with hx | hx | hx | hx | hx
  · refine ⟨0, ?_, ?_⟩
    · have hp := play_spec 0
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨2, ?_, ?_⟩
    · have hp := play_spec 2
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨4, ?_, ?_⟩
    · have hp := play_spec 4
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨(4 * x - 6).toNat, ?_, ?_⟩
    · have hp := play_spec (4 * x - 6).toNat
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨(-4 * x - 4).toNat, ?_, ?_⟩
    · have hp := play_spec (-4 * x - 4).toNat
      apply Prod.ext <;> simp only <;> omega
    · omega

theorem placedR (z : Cell) (h : InR z) : ∃ k, play k = z ∧ IdxR z.2 k := by
  obtain ⟨x, y⟩ := z
  unfold InR at h
  simp only at h
  unfold IdxR
  rcases (show y = -1 ∨ y = 2 ∨ y = -2 ∨ 3 ≤ y ∨ y ≤ -3 by omega) with hy | hy | hy | hy | hy
  · refine ⟨1, ?_, ?_⟩
    · have hp := play_spec 1
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨3, ?_, ?_⟩
    · have hp := play_spec 3
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨5, ?_, ?_⟩
    · have hp := play_spec 5
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨(4 * y - 5).toNat, ?_, ?_⟩
    · have hp := play_spec (4 * y - 5).toNat
      apply Prod.ext <;> simp only <;> omega
    · omega
  · refine ⟨(-4 * y - 3).toNat, ?_, ?_⟩
    · have hp := play_spec (-4 * y - 3).toNat
      apply Prod.ext <;> simp only <;> omega
    · omega

/-- Where the red attacker of Lemma 2 for the cell `(x, y)` of ring `s` was placed: early, or in an earlier ring,
or it is the top or bottom red queen of ring `s`. -/
def RelR (x y s : Int) (k : Nat) : Prop :=
  k ≤ 5 ∨ (k : Int) + 7 ≤ 4 * s ∨ ((k : Int) = 4 * s - 5 ∧ (y = s ∨ (y = 1 ∧ x = -s))) ∨
  ((k : Int) = 4 * s - 3 ∧ y = -s)

/-- Where the black attacker of Lemma 3 for the cell `(x, y)` of ring `s` was placed: early, or in an earlier
ring, or it is the right or left black queen of ring `s`. -/
def RelB (x y s : Int) (k : Nat) : Prop :=
  k ≤ 4 ∨ (k : Int) + 8 ≤ 4 * s ∨ ((k : Int) = 4 * s - 6 ∧ (x = s ∨ (x = -1 ∧ y = -s))) ∨
  ((k : Int) = 4 * s - 4 ∧ (x = -s ∨ (x = -1 ∧ y = s)))


/-- **Lemma 2.** Every cell outside `B ∪ R` is attacked by a cell of `R` along a clean segment. -/
theorem lemma2 (z : Cell) (hB : ¬ InB z) (hR : ¬ InR z) :
    ∃ k, k % 2 = 1 ∧ Line (play k) z ∧ Clean (play k) z ∧ RelR z.1 z.2 (ring z) k := by
  obtain ⟨x, y⟩ := z
  show ∃ k, k % 2 = 1 ∧ Line (play k) (x, y) ∧ Clean (play k) (x, y) ∧ RelR x y (ring (x, y)) k
  have hB' := hB; have hR' := hR
  unfold InB at hB'; unfold InR at hR'
  dsimp only at hB' hR'
  have hs := ring_spec (x, y)
  dsimp only at hs
  by_cases hy : y ≠ 0 ∧ y ≠ 1
  · rcases (show y = -1 ∨ y = 2 ∨ y = -2 ∨ (3 ≤ y ∧ y % 2 = 0) ∨ (3 ≤ y ∧ y % 2 = 1) ∨
        (y ≤ -3 ∧ y % 2 = 0) ∨ (y ≤ -3 ∧ y % 2 = 1) by omega) with h | h | h | h | h | h | h
    · have hq : play 1 = (2, -1) := by
        have hp := play_spec 1
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨1, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play 3 = (-1, 2) := by
        have hp := play_spec 3
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨3, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play 5 = (-1, -2) := by
        have hp := play_spec 5
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨5, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play (4 * y - 5).toNat = (-1, y) := by
        have hp := play_spec (4 * y - 5).toNat
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨(4 * y - 5).toNat, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play (4 * y - 5).toNat = (2, y) := by
        have hp := play_spec (4 * y - 5).toNat
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨(4 * y - 5).toNat, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play (-4 * y - 3).toNat = (-1, y) := by
        have hp := play_spec (-4 * y - 3).toNat
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨(-4 * y - 3).toNat, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play (-4 * y - 3).toNat = (2, y) := by
        have hp := play_spec (-4 * y - 3).toNat
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨(-4 * y - 3).toNat, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
  · rcases (show x = -1 ∨ x = 2 ∨ (y = 0 ∧ x % 2 = 1 ∧ x ≠ -1) ∨ (y = 1 ∧ x % 2 = 0 ∧ x ≠ 2) by omega)
      with h0 | h0 | h0 | h0
    · have hq : play 3 = (-1, 2) := by
        have hp := play_spec 3
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨3, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play 1 = (2, -1) := by
        have hp := play_spec 1
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨1, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · rcases (show x = 3 ∨ 5 ≤ x ∨ x = -3 ∨ x ≤ -5 ∨ x = 1 by omega) with h | h | h | h | h
      · have hq : play 1 = (2, -1) := by
          have hp := play_spec 1
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨1, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play (4 * x - 11).toNat = (2, 2 - x) := by
          have hp := play_spec (4 * x - 11).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(4 * x - 11).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 5 = (-1, -2) := by
          have hp := play_spec 5
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨5, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play (-4 * x - 7).toNat = (-1, x + 1) := by
          have hp := play_spec (-4 * x - 7).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(-4 * x - 7).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 5 = (-1, -2) := by
          have hp := play_spec 5
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨5, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
    · rcases (show 4 ≤ x ∨ x = -2 ∨ x ≤ -4 ∨ x = 0 by omega) with h | h | h | h
      · have hq : play (4 * x - 9).toNat = (2, x - 1) := by
          have hp := play_spec (4 * x - 9).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(4 * x - 9).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 3 = (-1, 2) := by
          have hp := play_spec 3
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨3, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play (-4 * x - 5).toNat = (-1, -x) := by
          have hp := play_spec (-4 * x - 5).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(-4 * x - 5).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 3 = (-1, 2) := by
          have hp := play_spec 3
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨3, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega

/-- **Lemma 3.** Every cell outside `B ∪ R` is attacked by a cell of `B` along a clean segment. -/
theorem lemma3 (z : Cell) (hB : ¬ InB z) (hR : ¬ InR z) :
    ∃ k, k % 2 = 0 ∧ Line (play k) z ∧ Clean (play k) z ∧ RelB z.1 z.2 (ring z) k := by
  obtain ⟨x, y⟩ := z
  show ∃ k, k % 2 = 0 ∧ Line (play k) (x, y) ∧ Clean (play k) (x, y) ∧ RelB x y (ring (x, y)) k
  have hB' := hB; have hR' := hR
  unfold InB at hB'; unfold InR at hR'
  dsimp only at hB' hR'
  have hs := ring_spec (x, y)
  dsimp only at hs
  by_cases hx : x ≠ -1 ∧ x ≠ 2
  · rcases (show x = 0 ∨ x = 1 ∨ x = -2 ∨ 3 ≤ x ∨ x ≤ -3 by omega) with h | h | h | h | h
    · have hq : play 0 = (0, 0) := by
        have hp := play_spec 0
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play 2 = (1, 1) := by
        have hp := play_spec 2
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨2, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play 4 = (-2, 0) := by
        have hp := play_spec 4
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨4, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play (4 * x - 6).toNat = (x, x % 2) := by
        have hp := play_spec (4 * x - 6).toNat
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨(4 * x - 6).toNat, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play (-4 * x - 4).toNat = (x, x % 2) := by
        have hp := play_spec (-4 * x - 4).toNat
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨(-4 * x - 4).toNat, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
  · rcases (show y = 0 ∨ y = 1 ∨ (x = -1 ∧ y % 2 = 1 ∧ y ≠ 1) ∨ (x = 2 ∧ y % 2 = 0 ∧ y ≠ 0) by omega)
      with h0 | h0 | h0 | h0
    · have hq : play 0 = (0, 0) := by
        have hp := play_spec 0
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · have hq : play 2 = (1, 1) := by
        have hp := play_spec 2
        apply Prod.ext <;> dsimp only <;> omega
      refine ⟨2, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hq]; unfold Line; dsimp only; omega
      · rw [hq]; intro w hw
        unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
        clear hq hB hR hB' hR' hs
        omega
      · (try unfold RelR); (try unfold RelB); omega
    · rcases (show 3 ≤ y ∨ y = -1 ∨ y ≤ -5 ∨ y = -3 by omega) with h | h | h | h
      · have hq : play (4 * y - 4).toNat = (-y, 1) := by
          have hp := play_spec (4 * y - 4).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(4 * y - 4).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 0 = (0, 0) := by
          have hp := play_spec 0
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨0, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play (-4 * y - 10).toNat = (-1 - y, 0) := by
          have hp := play_spec (-4 * y - 10).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(-4 * y - 10).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 6 = (3, 1) := by
          have hp := play_spec 6
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨6, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
    · rcases (show y = 2 ∨ y = 4 ∨ 6 ≤ y ∨ y = -2 ∨ y = -4 ∨ y ≤ -6 by omega) with h | h | h | h | h | h
      · have hq : play 2 = (1, 1) := by
          have hp := play_spec 2
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨2, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 4 = (-2, 0) := by
          have hp := play_spec 4
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨4, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play (4 * y - 16).toNat = (3 - y, 1) := by
          have hp := play_spec (4 * y - 16).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(4 * y - 16).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 0 = (0, 0) := by
          have hp := play_spec 0
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨0, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play 4 = (-2, 0) := by
          have hp := play_spec 4
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨4, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega
      · have hq : play (-4 * y - 12).toNat = (2 + y, 0) := by
          have hp := play_spec (-4 * y - 12).toNat
          apply Prod.ext <;> dsimp only <;> omega
        refine ⟨(-4 * y - 12).toNat, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [hq]; unfold Line; dsimp only; omega
        · rw [hq]; intro w hw
          unfold Between at hw; unfold InB InR; dsimp only at hw ⊢
          clear hq hB hR hB' hR' hs
          omega
        · (try unfold RelR); (try unfold RelB); omega

/-! ## The step on rings -/

/-- Before move `m`, cell `z` is taken or is attacked by an earlier enemy queen with no queen strictly
between them (so it is attacked in both conventions). -/
def Cover (m : Nat) (z : Cell) : Prop :=
  ∃ k, k < m ∧ (play k = z ∨
    (k % 2 ≠ m % 2 ∧ Line (play k) z ∧ ∀ i, i < m → ¬ Between (play k) z (play i)))

instance (p q : Cell) : Decidable (Line p q) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance (p q w : Cell) : Decidable (Between p q w) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance (m : Nat) (z : Cell) : Decidable (Cover m z) :=
  inferInstanceAs (Decidable (∃ k, k < m ∧ _))

theorem play_ring (m : Nat) (hm : 6 ≤ m) : ring (play m) = ((m : Int) + 6) / 4 := by
  have := play_spec m
  have := ring_spec (play m)
  omega

/-- The offset `num - 4 r^2` of the four moves of ring `r`. -/
theorem play_off (m : Nat) (hm : 6 ≤ m) :
    (((m : Int) + 6) % 4 = 0 → num (play m) - 4 * (ring (play m) * ring (play m)) =
        -3 * (((m : Int) + 6) / 4) + (((m : Int) + 6) / 4) % 2) ∧
    (((m : Int) + 6) % 4 = 1 → (((m : Int) + 6) / 4) % 2 = 0 →
        num (play m) - 4 * (ring (play m) * ring (play m)) = -(((m : Int) + 6) / 4) + 1) ∧
    (((m : Int) + 6) % 4 = 1 → (((m : Int) + 6) / 4) % 2 = 1 →
        num (play m) - 4 * (ring (play m) * ring (play m)) = -(((m : Int) + 6) / 4) - 2) ∧
    (((m : Int) + 6) % 4 = 2 → num (play m) - 4 * (ring (play m) * ring (play m)) =
        (((m : Int) + 6) / 4) - (((m : Int) + 6) / 4) % 2) ∧
    (((m : Int) + 6) % 4 = 3 → (((m : Int) + 6) / 4) % 2 = 0 →
        num (play m) - 4 * (ring (play m) * ring (play m)) = 3 * (((m : Int) + 6) / 4) - 1) ∧
    (((m : Int) + 6) % 4 = 3 → (((m : Int) + 6) / 4) % 2 = 1 →
        num (play m) - 4 * (ring (play m) * ring (play m)) = 3 * (((m : Int) + 6) / 4) + 2) := by
  have h3 := play_ring m hm
  rcases play_spec m with h | h | h | h | h | h | h | h | h | h
  all_goals first
    | omega
    | (rcases num_spec (play m) with h2 | h2 | h2 | h2 <;> omega)

/-- The offset `num - 4 r^2` of any cell of ring `r`, side by side (at the corners the sides agree). -/
theorem off_spec (z : Cell) :
    (z.1 = ring z → -ring z < z.2 → num z - 4 * (ring z * ring z) = -3 * ring z + z.2) ∧
    (z.2 = ring z → num z - 4 * (ring z * ring z) = -ring z - z.1) ∧
    (z.1 = -ring z → num z - 4 * (ring z * ring z) = ring z - z.2) ∧
    (z.2 = -ring z → num z - 4 * (ring z * ring z) = 3 * ring z + z.1) := by
  have h2 := ring_spec z
  rcases num_spec z with h | h | h | h <;> omega

/-- A smaller number than move `m` means an earlier ring, or the same ring and a smaller offset. -/
theorem lt_play (m : Nat) (hm : 6 ≤ m) (z : Cell) (h : num z < num (play m)) :
    ring z < ((m : Int) + 6) / 4 ∨ (ring z = ((m : Int) + 6) / 4 ∧
      num z - 4 * (ring z * ring z) < num (play m) - 4 * (ring (play m) * ring (play m))) := by
  have hr := play_ring m hm
  rcases Int.lt_trichotomy (ring z) (ring (play m)) with h1 | h1 | h1
  · exact Or.inl (by omega)
  · have hsq : ring z * ring z = ring (play m) * ring (play m) := by rw [h1]
    exact Or.inr ⟨by omega, by omega⟩
  · exact absurd (num_lt_of_ring_lt _ _ h1) (by omega)

/-- Cells of `B ∪ R` lie on no clean segment between two cells. -/
theorem clean_hist (p z : Cell) (hc : Clean p z) (m : Nat) : ∀ i, i < m → ¬ Between p z (play i) := by
  intro i _ hb
  have h1 := hc _ hb
  have h2 := play_mem i
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · exact h1.1 (h2.1 h)
  · exact h1.2 (h2.2 h)

/-- **The step.** For `m ≥ 6`, every cell numbered below move `m` is taken or attacked. -/
theorem cover_step (m : Nat) (hm : 6 ≤ m) (z : Cell) (h : num z < num (play m)) : Cover m z := by
  have L := lt_play m hm z h
  have O := play_off m hm
  have N := off_spec z
  have S := ring_spec z
  by_cases hB : InB z
  · obtain ⟨k, hk, rel⟩ := placedB z hB
    refine ⟨k, ?_, Or.inl hk⟩
    unfold IdxB at rel; unfold InB at hB
    rcases L with L | ⟨L1, L2⟩
    · clear O N; rcases rel with r | r | r | r | r <;> omega
    · rcases rel with r | r | r | r | r <;> omega
  by_cases hR : InR z
  · obtain ⟨k, hk, rel⟩ := placedR z hR
    refine ⟨k, ?_, Or.inl hk⟩
    unfold IdxR at rel; unfold InR at hR
    rcases L with L | ⟨L1, L2⟩
    · clear O N; rcases rel with r | r | r | r | r <;> omega
    · rcases rel with r | r | r | r | r <;> omega
  have hmj : (m : Int) + 6 = 4 * (((m : Int) + 6) / 4) + ((m : Int) + 6) % 4 := by omega
  have hj : 0 ≤ ((m : Int) + 6) % 4 ∧ ((m : Int) + 6) % 4 < 4 := by omega
  rcases Nat.mod_two_eq_zero_or_one m with hp | hp
  · obtain ⟨k, hk, hl, hc, rel⟩ := lemma2 z hB hR
    refine ⟨k, ?_, Or.inr ⟨by omega, hl, clean_hist _ _ hc m⟩⟩
    unfold RelR at rel
    clear hl hc hB hR
    rcases L with L | ⟨L1, L2⟩
    · clear O N h; omega
    · obtain ⟨O0, O1, O1', O2, O3, O3'⟩ := O
      obtain ⟨N1, N2, N3, N4⟩ := N
      clear h
      generalize num z - 4 * (ring z * ring z) = oz at *
      generalize num (play m) - 4 * (ring (play m) * ring (play m)) = op at *
      generalize ((m : Int) + 6) / 4 = s at *
      generalize ((m : Int) + 6) % 4 = j at *
      have hp' : (m : Int) % 2 = 0 := by omega
      clear O1 O1' O3 O3'
      rcases rel with r | r | ⟨r1, r2 | ⟨r2, r3⟩⟩ | ⟨r1, r2⟩
      · omega
      · omega
      · have := N2 (by omega); omega
      · have := N3 (by omega); omega
      · have := N4 (by omega); omega
  · obtain ⟨k, hk, hl, hc, rel⟩ := lemma3 z hB hR
    refine ⟨k, ?_, Or.inr ⟨by omega, hl, clean_hist _ _ hc m⟩⟩
    unfold RelB at rel
    clear hl hc hB hR
    rcases L with L | ⟨L1, L2⟩
    · clear O N h; omega
    · obtain ⟨O0, O1, O1', O2, O3, O3'⟩ := O
      obtain ⟨N1, N2, N3, N4⟩ := N
      clear h
      generalize num z - 4 * (ring z * ring z) = oz at *
      generalize num (play m) - 4 * (ring (play m) * ring (play m)) = op at *
      generalize ((m : Int) + 6) / 4 = s at *
      generalize ((m : Int) + 6) % 4 = j at *
      have hp' : (m : Int) % 2 = 1 := by omega
      clear O0 O2
      rcases rel with r | r | ⟨r1, r2⟩ | ⟨r1, r2 | ⟨r2, r3⟩⟩
      · omega
      · omega
      · omega
      · have := N3 (by omega); omega
      · have := N2 (by omega); omega

/-! ## The opening: rings ≤ 2, checked cell by cell -/

theorem cover_base_fin : ∀ a : Fin 5, ∀ b : Fin 5, ∀ m : Fin 6,
    num (((a : Nat) : Int) - 2, ((b : Nat) : Int) - 2) < num (play m) →
    Cover m (((a : Nat) : Int) - 2, ((b : Nat) : Int) - 2) := by
  decide +kernel

theorem cover_base (m : Nat) (hm : m < 6) (z : Cell) (h : num z < num (play m)) : Cover m z := by
  have h24 : num (2, -2) = 24 := by decide
  have hp : num (play m) ≤ 21 := by
    have : ∀ m : Fin 6, num (play m) ≤ 21 := by decide
    exact this ⟨m, hm⟩
  have hr : ring z ≤ 2 := by
    have h22 : ring ((2, -2) : Cell) = 2 := by decide
    rcases Int.lt_or_le 2 (ring z) with h2 | h2
    · have := num_lt_of_ring_lt (2, -2) z (by omega)
      omega
    · exact h2
  have S := ring_spec z
  obtain ⟨x, y⟩ := z
  dsimp only at S
  have := cover_base_fin ⟨(x + 2).toNat, by omega⟩ ⟨(y + 2).toNat, by omega⟩ ⟨m, hm⟩
  have hx : (((x + 2).toNat : Nat) : Int) - 2 = x := by omega
  have hy : (((y + 2).toNat : Nat) : Int) - 2 = y := by omega
  simp only [hx, hy] at this
  exact this h

theorem cover (m : Nat) (z : Cell) (h : num z < num (play m)) : Cover m z := by
  rcases Nat.lt_or_ge m 6 with hm | hm
  · exact cover_base m hm z h
  · exact cover_step m hm z h

/-! ## `play` is the game -/

theorem play_idx (m : Nat) : (m % 2 = 0 → IdxB (play m).1 m) ∧ (m % 2 = 1 → IdxR (play m).2 m) := by
  have := play_spec m
  unfold IdxB IdxR
  omega

theorem play_inj (k m : Nat) (h : play k = play m) : k = m := by
  have hk := play_idx k
  have hm := play_idx m
  have bk := play_mem k
  have bm := play_mem m
  rw [h] at hk bk
  unfold IdxB at hk hm
  unfold IdxR at hk hm
  unfold InB InR at bk bm
  rcases Nat.mod_two_eq_zero_or_one k with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> omega

theorem play_game (blk : Bool) : IsGame blk play := by
  intro m
  have avail : Avail blk play m (play m) := by
    refine ⟨fun k hk he => absurd (play_inj k m he) (by omega), fun k _ hp ⟨hl, _⟩ => ?_⟩
    have mk := play_mem k
    have mm := play_mem m
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
    · omega
    · exact (lemma1 _ _ (mk.1 h1) (mm.2 h2)).1 hl
    · exact (lemma1 _ _ (mm.1 h2) (mk.2 h1)).2 hl
    · omega
  refine ⟨avail, fun z ⟨ha1, ha2⟩ => ?_⟩
  apply Int.not_lt.mp
  intro hlt
  obtain ⟨k, hk, hc | ⟨hp, hl, hb⟩⟩ := cover m z hlt
  · exact ha1 k hk hc
  · exact ha2 k hk hp ⟨hl, fun _ => hb⟩

/-- Every play of the game (in either convention) is `play`. -/
theorem game_eq (blk : Bool) (s : Nat → Cell) (hs : IsGame blk s) : ∀ m, s m = play m :=
  game_unique blk s play hs (play_game blk)

/-! ## The recurrences -/

theorem sq_add2 (r : Int) : (r + 2) * (r + 2) = r * r + 4 * r + 4 := by
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem rec_core (m : Nat) (hm : 6 ≤ m) :
    (((m : Int) + 6) % 4 = 0 → num (play (m + 8)) = num (play m) + 4 * (m : Int) + 34) ∧
    (((m : Int) + 6) % 4 = 1 → num (play (m + 8)) = num (play m) + 4 * (m : Int) + 34) ∧
    (((m : Int) + 6) % 4 = 2 → num (play (m + 8)) = num (play m) + 4 * (m : Int) + 34) ∧
    (((m : Int) + 6) % 4 = 3 → num (play (m + 8)) = num (play m) + 4 * (m : Int) + 34) := by
  have r1 := play_ring m hm
  have r2 := play_ring (m + 8) (by omega)
  have O1 := play_off m hm
  have O2 := play_off (m + 8) (by omega)
  have q2 : (((m + 8 : Nat) : Int) + 6) / 4 = ((m : Int) + 6) / 4 + 2 := by omega
  have q3 : (((m + 8 : Nat) : Int) + 6) % 4 = ((m : Int) + 6) % 4 := by omega
  rw [q2, q3] at O2
  rw [q2] at r2
  have q4 : (((m : Int) + 6) / 4 + 2) % 2 = ((m : Int) + 6) / 4 % 2 := by omega
  rw [q4] at O2
  have hsq : ring (play (m + 8)) * ring (play (m + 8)) =
      ring (play m) * ring (play m) + 4 * ring (play m) + 4 := by
    rw [r2, r1, sq_add2]
  have q : (m : Int) + 6 = 4 * (((m : Int) + 6) / 4) + ((m : Int) + 6) % 4 := by omega
  have q5 : 0 ≤ ((m : Int) + 6) / 4 % 2 ∧ ((m : Int) + 6) / 4 % 2 < 2 := by omega
  generalize ring (play (m + 8)) * ring (play (m + 8)) = A at *
  generalize ring (play m) * ring (play m) = B at *
  generalize ((m : Int) + 6) / 4 % 2 = e at *
  generalize ((m : Int) + 6) / 4 = r at *
  generalize ((m : Int) + 6) % 4 = j at *
  obtain ⟨a0, a1, a1', a2, a3, a3'⟩ := O1
  obtain ⟨b0, b1, b1', b2, b3, b3'⟩ := O2
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · have := a0 hj; have := b0 hj; omega
  · rcases (show e = 0 ∨ e = 1 by omega) with he | he
    · have := a1 hj he; have := b1 hj he; omega
    · have := a1' hj he; have := b1' hj he; omega
  · have := a2 hj; have := b2 hj; omega
  · rcases (show e = 0 ∨ e = 1 by omega) with he | he
    · have := a3 hj he; have := b3 hj he; omega
    · have := a3' hj he; have := b3' hj he; omega

/-- **Red (OEIS A395349).** In every play of the game, in either convention, a(n+4) = a(n) + 8n + 38. -/
theorem red_rec (blk : Bool) (s : Nat → Cell) (hs : IsGame blk s) (n : Nat) :
    redNum s (n + 4) = redNum s n + 8 * n + 38 := by
  unfold redNum
  rw [game_eq blk s hs, game_eq blk s hs]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have : ∀ n : Fin 3, num (play (2 * ((n : Nat) + 4) + 1)) =
        num (play (2 * (n : Nat) + 1)) + 8 * ((n : Nat) : Int) + 38 := by
      decide +kernel
    exact this ⟨n, hn⟩
  · have := rec_core (2 * n + 1) (by omega)
    have e : 2 * (n + 4) + 1 = 2 * n + 1 + 8 := by omega
    rw [e]
    rcases (show (((2 * n + 1 : Nat) : Int) + 6) % 4 = 1 ∨ (((2 * n + 1 : Nat) : Int) + 6) % 4 = 3 by omega)
      with h | h
    · have := this.2.1 h; omega
    · have := this.2.2.2 h; omega

/-- **Black (OEIS A395348).** In every play of the game, in either convention, b(n+4) = b(n) + 8n + 34
for n ≥ 2. -/
theorem black_rec (blk : Bool) (s : Nat → Cell) (hs : IsGame blk s) (n : Nat) (hn : 2 ≤ n) :
    blackNum s (n + 4) = blackNum s n + 8 * n + 34 := by
  unfold blackNum
  rw [game_eq blk s hs, game_eq blk s hs]
  rcases Nat.lt_or_ge n 3 with hn' | hn'
  · have e : n = 2 := by omega
    subst e
    decide +kernel
  · have := rec_core (2 * n) (by omega)
    have e : 2 * (n + 4) = 2 * n + 8 := by omega
    rw [e]
    rcases (show (((2 * n : Nat) : Int) + 6) % 4 = 0 ∨ (((2 * n : Nat) : Int) + 6) % 4 = 2 by omega) with h | h
    · have := this.1 h; omega
    · have := this.2.2.1 h; omega

/-- The game exists, and its first terms are the OEIS data. -/
theorem first_terms (blk : Bool) : IsGame blk play ∧
    (redNum play 0, redNum play 1, redNum play 2, redNum play 3) = (9, 15, 21, 31) ∧
    (blackNum play 0, blackNum play 1, blackNum play 2, blackNum play 3) = (0, 2, 18, 28) :=
  ⟨play_game blk, by decide +kernel, by decide +kernel⟩

/-! ## Bridge to the lefttosolve statement -/

open OMA.S_oeis_a395348

def dsel (j : Nat) : Int × Int :=
  if j % 4 = 0 then (1, 0) else if j % 4 = 1 then (0, 1) else if j % 4 = 2 then (-1, 0) else (0, -1)

theorem dir_lt (k r : Nat) (h1 : r * r ≤ k) (h2 : k < r * (r + 1)) : dirStep k = dsel (2 * r - 1) := by
  have hs : Nat.sqrt k = r := (Nat.eq_sqrt.2 ⟨h1, by nlinarith⟩).symm
  unfold dirStep dsel
  simp only [hs, h2, if_true]

theorem dir_ge (k r : Nat) (h1 : r * (r + 1) ≤ k) (h2 : k < (r + 1) * (r + 1)) : dirStep k = dsel (2 * r) := by
  have hs : Nat.sqrt k = r := (Nat.eq_sqrt.2 ⟨by nlinarith, h2⟩).symm
  have h3 : ¬ k < r * (r + 1) := by omega
  unfold dirStep dsel
  simp only [hs, h3, if_false]

theorem dsel_0 (j : Nat) (h : j % 4 = 0) : dsel j = (1, 0) := by simp [dsel, h]
theorem dsel_1 (j : Nat) (h : j % 4 = 1) : dsel j = (0, 1) := by simp [dsel, h]
theorem dsel_2 (j : Nat) (h : j % 4 = 2) : dsel j = (-1, 0) := by simp [dsel, h]
theorem dsel_3 (j : Nat) (h : j % 4 = 3) : dsel j = (0, -1) := by simp [dsel, h]

/-- One step along the spiral raises the spiral number by one. -/
theorem step (z : Cell) (k : Nat) (hk : num z = k) : num (z + dirStep k) = (k : Int) + 1 := by
  obtain ⟨x, y⟩ := z
  have hr := ring_spec (x, y)
  have hs := num_spec (x, y)
  dsimp only at hr hs hk
  by_cases h0 : ring (x, y) = 0
  · have hsq : ring (x, y) * ring (x, y) = 0 := by rw [h0]; rfl
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    obtain rfl : k = 0 := by omega
    rw [dir_ge 0 0 (by norm_num) (by norm_num), dsel_0 _ (by norm_num)]
    decide
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ring (x, y) - 1 by omega)
  have hS : ring (x, y) * ring (x, y) = (m : Int) * (m : Int) + 2 * m + 1 := by
    rw [show ring (x, y) = (m : Int) + 1 by omega]; ring
  have hc : ((m * m : Nat) : Int) = (m : Int) * (m : Int) := by push_cast; ring
  have e1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by ring
  have e2 : (2 * m + 1) * (2 * m + 1 + 1) = 4 * (m * m) + 6 * m + 2 := by ring
  have e3 : (2 * m + 1 + 1) * (2 * m + 1 + 1) = 4 * (m * m) + 8 * m + 4 := by ring
  have e4 : (2 * m + 2) * (2 * m + 2) = 4 * (m * m) + 8 * m + 4 := by ring
  have e5 : (2 * m + 2) * (2 * m + 2 + 1) = 4 * (m * m) + 10 * m + 6 := by ring
  have e6 : (2 * m + 2 + 1) * (2 * m + 2 + 1) = 4 * (m * m) + 12 * m + 9 := by ring
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · by_cases hc2 : y = ring (x, y)
    · -- right side, top corner: step left onto the top
      rw [dir_ge k (2 * m + 1) (by omega) (by omega), dsel_2 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x + -1, y)
      have s2 := num_spec (x + -1, y)
      dsimp only at r2 s2
      have e : ring (x + -1, y) = ring (x, y) := by omega
      rw [e] at s2
      omega
    · -- right side: step up
      rw [dir_lt k (2 * m + 1) (by omega) (by omega), dsel_1 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x, y + 1)
      have s2 := num_spec (x, y + 1)
      dsimp only at r2 s2
      have e : ring (x, y + 1) = ring (x, y) := by omega
      rw [e] at s2
      omega
  · by_cases hc2 : x = -ring (x, y)
    · -- top-left corner: step down onto the left side
      rw [dir_lt k (2 * m + 2) (by omega) (by omega), dsel_3 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x, y + -1)
      have s2 := num_spec (x, y + -1)
      dsimp only at r2 s2
      have e : ring (x, y + -1) = ring (x, y) := by omega
      rw [e] at s2
      omega
    · -- top: step left
      rw [dir_ge k (2 * m + 1) (by omega) (by omega), dsel_2 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x + -1, y)
      have s2 := num_spec (x + -1, y)
      dsimp only at r2 s2
      have e : ring (x + -1, y) = ring (x, y) := by omega
      rw [e] at s2
      omega
  · by_cases hc2 : y = -ring (x, y)
    · -- bottom-left corner: step right onto the bottom
      rw [dir_ge k (2 * m + 2) (by omega) (by omega), dsel_0 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x + 1, y)
      have s2 := num_spec (x + 1, y)
      dsimp only at r2 s2
      have e : ring (x + 1, y) = ring (x, y) := by omega
      rw [e] at s2
      omega
    · -- left side: step down
      rw [dir_lt k (2 * m + 2) (by omega) (by omega), dsel_3 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x, y + -1)
      have s2 := num_spec (x, y + -1)
      dsimp only at r2 s2
      have e : ring (x, y + -1) = ring (x, y) := by omega
      rw [e] at s2
      omega
  · by_cases hc2 : x = ring (x, y)
    · -- bottom-right corner: step right onto the next ring
      rw [dir_ge k (2 * m + 2) (by omega) (by omega), dsel_0 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x + 1, y)
      have s2 := num_spec (x + 1, y)
      dsimp only at r2 s2
      have e : ring (x + 1, y) = ring (x, y) + 1 := by omega
      have e' : ring (x + 1, y) * ring (x + 1, y) = ring (x, y) * ring (x, y) + 2 * ring (x, y) + 1 := by
        rw [e]; ring
      omega
    · -- bottom: step right
      rw [dir_ge k (2 * m + 2) (by omega) (by omega), dsel_0 _ (by omega)]
      simp only [Prod.mk_add_mk, add_zero]
      have r2 := ring_spec (x + 1, y)
      have s2 := num_spec (x + 1, y)
      dsimp only at r2 s2
      have e : ring (x + 1, y) = ring (x, y) := by omega
      rw [e] at s2
      omega

theorem pos_zero : pos 0 = ((0 : Int), (0 : Int)) := by simp [pos]; rfl

theorem pos_succ (k : Nat) : pos (k + 1) = pos k + dirStep k := Finset.sum_range_succ _ _

/-- `pos` and `num` are inverse: spiral cell `k` has spiral number `k`. -/
theorem num_pos (k : Nat) : num (pos k) = k := by
  induction k with
  | zero => rw [pos_zero]; decide
  | succ k ih => rw [pos_succ, Nat.cast_succ]; exact step _ _ ih

theorem num_nonneg (z : Cell) : 0 ≤ num z := by
  have := ring_spec z
  rcases (show ring z = 0 ∨ 1 ≤ ring z by omega) with h | h
  · have := num_zero z h; omega
  · have := num_bounds z h; nlinarith

/-- The cell number of move `k` of `play`. -/
def N (k : Nat) : Nat := (num (play k)).toNat

theorem pos_N (k : Nat) : pos (N k) = play k := by
  apply num_inj
  rw [num_pos, N, Int.toNat_of_nonneg (num_nonneg _)]

theorem N_of (k c : Nat) (h : play k = pos c) : N k = c := by
  unfold N; rw [h, num_pos]; simp

theorem line_symm (p q : Cell) (h : Line p q) : Line q p := by unfold Line at *; omega

theorem att_iff (c q : Nat) : attacks c q ↔ Line (pos c) (pos q) := by unfold attacks Line; tauto

/-- If `own` and `opp` hold the cells of the moves before `t`, the rule picks the cell of move `t`. -/
theorem next_eq (t : Nat) (own opp : List Nat)
    (hown : ∀ c, c ∈ own ↔ ∃ k, k < t ∧ k % 2 = t % 2 ∧ N k = c)
    (hopp : ∀ c, c ∈ opp ↔ ∃ k, k < t ∧ k % 2 ≠ t % 2 ∧ N k = c) :
    nextCell own opp = N t := by
  obtain ⟨⟨hav1, hav2⟩, hmin⟩ := play_game false t
  have mem : N t ∈ {c | c ∉ own ∧ c ∉ opp ∧ ∀ q ∈ opp, ¬ attacks c q} := by
    show N t ∉ own ∧ N t ∉ opp ∧ ∀ q ∈ opp, ¬ attacks (N t) q
    refine ⟨fun h => ?_, fun h => ?_, fun q hq hat => ?_⟩
    · obtain ⟨k, hk, -, he⟩ := (hown _).1 h
      exact hav1 k hk (by rw [← pos_N k, ← pos_N t, he])
    · obtain ⟨k, hk, -, he⟩ := (hopp _).1 h
      exact hav1 k hk (by rw [← pos_N k, ← pos_N t, he])
    · obtain ⟨k, hk, hp, rfl⟩ := (hopp _).1 hq
      rw [att_iff, pos_N, pos_N] at hat
      exact hav2 k hk hp ⟨line_symm _ _ hat, fun h => absurd h Bool.false_ne_true⟩
  have low : ∀ c ∈ {c | c ∉ own ∧ c ∉ opp ∧ ∀ q ∈ opp, ¬ attacks c q}, N t ≤ c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ : c ∉ own ∧ c ∉ opp ∧ ∀ q ∈ opp, ¬ attacks c q := hc
    have hav : Avail false play t (pos c) := by
      refine ⟨fun k hk he => ?_, fun k hk hp hatt => ?_⟩
      · have hN : N k = c := N_of k c he
        by_cases hp : k % 2 = t % 2
        · exact h1 ((hown c).2 ⟨k, hk, hp, hN⟩)
        · exact h2 ((hopp c).2 ⟨k, hk, hp, hN⟩)
      · exact h3 (N k) ((hopp _).2 ⟨k, hk, hp, rfl⟩) (by rw [att_iff, pos_N]; exact line_symm _ _ hatt.1)
    have hle := hmin (pos c) hav
    rw [num_pos] at hle
    have h0 := num_nonneg (play t)
    unfold N; omega
  exact le_antisymm (Nat.sInf_le mem) (le_csInf ⟨_, mem⟩ low)

/-- The lists of the statement's `game` hold exactly the cells of `play`, Black's at even moves. -/
theorem game_inv (t : Nat) :
    (∀ c, c ∈ (game t).1 ↔ ∃ k, k < t ∧ k % 2 = 0 ∧ N k = c) ∧
    (∀ c, c ∈ (game t).2 ↔ ∃ k, k < t ∧ k % 2 = 1 ∧ N k = c) := by
  induction t with
  | zero => simp [game]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have e := next_eq t (game t).1 (game t).2
        (fun c => (h1 c).trans ⟨fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩,
          fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩⟩)
        (fun c => (h2 c).trans ⟨fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩,
          fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩⟩)
      simp only [game, ht, if_true, List.mem_cons]
      refine ⟨fun c => ?_, fun c => ?_⟩
      · rw [e, h1]
        constructor
        · rintro (rfl | ⟨k, hk, hp, he⟩)
          · exact ⟨t, by omega, ht, rfl⟩
          · exact ⟨k, by omega, hp, he⟩
        · rintro ⟨k, hk, hp, he⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact Or.inr ⟨k, hk, hp, he⟩
          · exact Or.inl he.symm
      · rw [h2]
        constructor
        · rintro ⟨k, hk, hp, he⟩; exact ⟨k, by omega, hp, he⟩
        · rintro ⟨k, hk, hp, he⟩
          have : k ≠ t := by omega
          exact ⟨k, by omega, hp, he⟩
    · have e := next_eq t (game t).2 (game t).1
        (fun c => (h2 c).trans ⟨fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩,
          fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩⟩)
        (fun c => (h1 c).trans ⟨fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩,
          fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩⟩)
      have ht' : ¬ t % 2 = 0 := by omega
      simp only [game, ht', if_false, List.mem_cons]
      refine ⟨fun c => ?_, fun c => ?_⟩
      · rw [h1]
        constructor
        · rintro ⟨k, hk, hp, he⟩; exact ⟨k, by omega, hp, he⟩
        · rintro ⟨k, hk, hp, he⟩
          have : k ≠ t := by omega
          exact ⟨k, by omega, hp, he⟩
      · rw [e, h2]
        constructor
        · rintro (rfl | ⟨k, hk, hp, he⟩)
          · exact ⟨t, by omega, ht, rfl⟩
          · exact ⟨k, by omega, hp, he⟩
        · rintro ⟨k, hk, hp, he⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact Or.inr ⟨k, hk, hp, he⟩
          · exact Or.inl he.symm

theorem a_eq (n : Nat) : a n = N (2 * n) := by
  obtain ⟨h1, h2⟩ := game_inv (2 * n)
  exact next_eq (2 * n) _ _
    (fun c => (h1 c).trans ⟨fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩,
      fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩⟩)
    (fun c => (h2 c).trans ⟨fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩,
      fun ⟨k, hk, hp, he⟩ => ⟨k, hk, by omega, he⟩⟩)

end QS

theorem OMA.solution : type_of% @OMA.S_oeis_a395348.main := by
  intro n hn
  rw [QS.a_eq, QS.a_eq]
  have h := QS.black_rec false QS.play (QS.play_game false) n hn
  unfold QS.blackNum at h
  have e1 : ((QS.N (2 * (n + 4)) : Nat) : Int) = QS.num (QS.play (2 * (n + 4))) :=
    Int.toNat_of_nonneg (QS.num_nonneg _)
  have e2 : ((QS.N (2 * n) : Nat) : Int) = QS.num (QS.play (2 * n)) := Int.toNat_of_nonneg (QS.num_nonneg _)
  omega
