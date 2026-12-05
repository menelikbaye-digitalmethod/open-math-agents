import OMAStatements.S_oeis_a272544

/-! Proof of Lars Blomberg’s formula for Rule 493. A finite certificate checks the centered cellular-automaton evolution under doubling and a fourth-order population recurrence. -/
/-!
Kernel semantics of the centered HashLife step of `../astra_nov28_exact/hashlife.py`.
Generic in the rule `code` and in the global input `g`.  No imports.

Coordinates: `q.get x y`, `x` = column, `y` = row, matches the catalog cell
`(x0 + x, y0 + y)` (first catalog index = column).  `node nw ne sw se` is `join(a,b,c,d)`.
-/
namespace HL

/-- Verbatim copy of the catalog definition (`oeis-a272544.lean`). -/
def cell (code : Nat) : Nat → Int → Int → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

abbrev Grid := Int → Int → Bool

def next (code : Nat) (g : Grid) : Grid := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat +
    (g (i - 1) j).toNat + (g i (j + 1)).toNat + (g i (j - 1)).toNat))

def evolve (code : Nat) (g : Grid) : Nat → Grid
  | 0 => g
  | t + 1 => next code (evolve code g t)

def seed : Grid := fun i j => decide (i = 0 ∧ j = 0)

theorem cell_eq_evolve (code t : Nat) : cell code t = evolve code seed t := by
  induction t with
  | zero => rfl
  | succ t ih => funext i j; simp only [cell, evolve, next, ih]

theorem evolve_add (code : Nat) (g : Grid) (s t : Nat) :
    evolve code (evolve code g s) t = evolve code g (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evolve, ih]; rfl

/-- Quadtree of side `2^n`. -/
inductive Quad : Nat → Type
  | leaf (b : Bool) : Quad 0
  | node {n : Nat} (nw ne sw se : Quad n) : Quad (n + 1)

namespace Quad

/-- Lookup; meaningful for `x, y < 2^n`. -/
def get : {n : Nat} → Quad n → Nat → Nat → Bool
  | _, leaf b, _, _ => b
  | _, node (n := n) a b c d, x, y =>
    if y < 2 ^ n then
      if x < 2 ^ n then a.get x y else b.get (x - 2 ^ n) y
    else
      if x < 2 ^ n then c.get x (y - 2 ^ n) else d.get (x - 2 ^ n) (y - 2 ^ n)

end Quad

open Quad

/-- The window of `g` with lower corner `(x0, y0)` is the block `q`. -/
def Matches {n : Nat} (q : Quad n) (g : Grid) (x0 y0 : Int) : Prop :=
  ∀ x y : Nat, x < 2 ^ n → y < 2 ^ n → q.get x y = g (x0 + x) (y0 + y)

theorem Matches.congr {n} {q : Quad n} {g : Grid} {x0 y0 x1 y1 : Int}
    (h : Matches q g x0 y0) (hx : x0 = x1) (hy : y0 = y1) : Matches q g x1 y1 := by
  subst hx hy; exact h

theorem matches_node {n} (a b c d : Quad n) (g : Grid) (x0 y0 : Int) :
    Matches (node a b c d) g x0 y0 ↔
      Matches a g x0 y0 ∧ Matches b g (x0 + (2 ^ n : Nat)) y0 ∧
      Matches c g x0 (y0 + (2 ^ n : Nat)) ∧
      Matches d g (x0 + (2 ^ n : Nat)) (y0 + (2 ^ n : Nat)) := by
  have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y hx hy
    · have := h x y (by omega) (by omega)
      simpa only [Quad.get, if_pos hx, if_pos hy] using this
    · have := h (x + 2 ^ n) y (by omega) (by omega)
      have h1 : ¬ x + 2 ^ n < 2 ^ n := by omega
      simp only [Quad.get, if_pos hy, if_neg h1, Nat.add_sub_cancel] at this
      rw [this]; congr 1; omega
    · have := h x (y + 2 ^ n) (by omega) (by omega)
      have h1 : ¬ y + 2 ^ n < 2 ^ n := by omega
      simp only [Quad.get, if_pos hx, if_neg h1, Nat.add_sub_cancel] at this
      rw [this]; congr 1; omega
    · have := h (x + 2 ^ n) (y + 2 ^ n) (by omega) (by omega)
      have h1 : ¬ x + 2 ^ n < 2 ^ n := by omega
      have h2 : ¬ y + 2 ^ n < 2 ^ n := by omega
      simp only [Quad.get, if_neg h1, if_neg h2, Nat.add_sub_cancel] at this
      rw [this]; congr 1 <;> omega
  · intro ⟨ha, hb, hc, hd⟩ x y hx hy
    simp only [Quad.get]
    split <;> split
    · exact ha x y (by omega) (by omega)
    · rw [hb (x - 2 ^ n) y (by omega) (by omega)]; congr 1; omega
    · rw [hc x (y - 2 ^ n) (by omega) (by omega)]; congr 1; omega
    · rw [hd (x - 2 ^ n) (y - 2 ^ n) (by omega) (by omega)]; congr 1 <;> omega

/-- The four overlapping 2×2 joins of a 3×3 grid of blocks, each mapped by `f`. -/
def four {m k : Nat} (f : Quad (m + 1) → Quad k)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : Quad m) : Quad (k + 1) :=
  node (f (node r00 r01 r10 r11)) (f (node r01 r02 r11 r12))
       (f (node r10 r11 r20 r21)) (f (node r11 r12 r21 r22))

/-- One cell of the direct update. -/
def upd (code : Nat) {n} (q : Quad n) (x y : Nat) : Quad 0 :=
  leaf (code.testBit ((q.get x y).toNat + 2 * ((q.get (x + 1) y).toNat +
    (q.get (x - 1) y).toNat + (q.get x (y + 1)).toNat + (q.get x (y - 1)).toNat)))

/-- Level 2 → level 1, one step. -/
def base (code : Nat) (q : Quad 2) : Quad 1 :=
  node (upd code q 1 1) (upd code q 2 1) (upd code q 1 2) (upd code q 2 2)

/-- Maximal advance: level `k+2` → centered level `k+1`, `2^k` steps
(`step(node, level, level-2)` in the Python). -/
def step (code : Nat) : (k : Nat) → Quad (k + 2) → Quad (k + 1)
  | 0, q => base code q
  | k + 1, node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
                (node c0 c1 c2 c3) (node d0 d1 d2 d3) =>
    four (step code k)
      (step code k (node a0 a1 a2 a3)) (step code k (node a1 b0 a3 b2))
      (step code k (node b0 b1 b2 b3))
      (step code k (node a2 a3 c0 c1)) (step code k (node a3 b2 c1 d0))
      (step code k (node b2 b3 d0 d1))
      (step code k (node c0 c1 c2 c3)) (step code k (node c1 d0 c3 d2))
      (step code k (node d0 d1 d2 d3))

def center {n} : Quad (n + 2) → Quad (n + 1)
  | node (node _ _ _ a3) (node _ _ b2 _) (node _ c1 _ _) (node d0 _ _ _) => node a3 b2 c1 d0

/-- `2^k` steps on a block of level `k+d+2`; `d = 0` is the maximal step
(`step(node, k+d+2, k)` in the Python). -/
def advance (code : Nat) : (d k : Nat) → Quad (k + d + 2) → Quad (k + d + 1)
  | 0, k, q => step code k q
  | d + 1, k, node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
                   (node c0 c1 c2 c3) (node d0 d1 d2 d3) =>
    four (advance code d k)
      (center (node a0 a1 a2 a3)) (center (node a1 b0 a3 b2)) (center (node b0 b1 b2 b3))
      (center (node a2 a3 c0 c1)) (center (node a3 b2 c1 d0)) (center (node b2 b3 d0 d1))
      (center (node c0 c1 c2 c3)) (center (node c1 d0 c3 d2)) (center (node d0 d1 d2 d3))

theorem base_correct (code : Nat) (q : Quad 2) (g : Grid) (x0 y0 : Int)
    (h : Matches q g x0 y0) : Matches (base code q) (next code g) (x0 + 1) (y0 + 1) := by
  have key : ∀ x y : Nat, 1 ≤ x → x ≤ 2 → 1 ≤ y → y ≤ 2 →
      Matches (upd code q x y) (next code g) (x0 + x) (y0 + y) := by
    intro x y hx1 hx2 hy1 hy2 u v hu hv
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    have e : ∀ (i j : Nat) (a b : Int), i < 4 → j < 4 → a = x0 + i → b = y0 + j →
        q.get i j = g a b := by
      intro i j a b hi hj ha hb
      rw [ha, hb]; exact h i j (by omega) (by omega)
    simp only [upd, Quad.get, next]
    rw [e x y (x0 + ↑x + ↑u) (y0 + ↑y + ↑v) (by omega) (by omega) (by omega) (by omega),
      e (x+1) y (x0 + ↑x + ↑u + 1) (y0 + ↑y + ↑v) (by omega) (by omega) (by omega) (by omega),
      e (x-1) y (x0 + ↑x + ↑u - 1) (y0 + ↑y + ↑v) (by omega) (by omega) (by omega) (by omega),
      e x (y+1) (x0 + ↑x + ↑u) (y0 + ↑y + ↑v + 1) (by omega) (by omega) (by omega) (by omega),
      e x (y-1) (x0 + ↑x + ↑u) (y0 + ↑y + ↑v - 1) (by omega) (by omega) (by omega) (by omega)]
  unfold base
  rw [matches_node]
  have h1 : (2 : Nat) ^ 0 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (key 1 1 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)
  · exact (key 2 1 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)
  · exact (key 1 2 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)
  · exact (key 2 2 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)

/-- **Maximal centered advance is the cell recurrence.**  If the level-`k+2` block `q` is the
window of `g` at `(x0, y0)`, then `step code k q` is the window of `g` evolved `2^k` steps
at `(x0 + 2^k, y0 + 2^k)`. -/
theorem step_correct (code : Nat) : ∀ (k : Nat) (q : Quad (k + 2)) (g : Grid) (x0 y0 : Int),
    Matches q g x0 y0 →
    Matches (step code k q) (evolve code g (2 ^ k)) (x0 + (2 ^ k : Nat)) (y0 + (2 ^ k : Nat)) := by
  intro k
  induction k with
  | zero =>
    intro q g x0 y0 h
    exact base_correct code q g x0 y0 h
  | succ k ih =>
    intro q g x0 y0 h
    match q, h with
    | node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
           (node c0 c1 c2 c3) (node d0 d1 d2 d3), h =>
      have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, p1]; omega
      simp only [matches_node] at h
      obtain ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩,
        ⟨hc0, hc1, hc2, hc3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩ := h
      -- one of the nine first-half results, at grid position `(i, j)`
      have nine : ∀ (s : Quad (k + 2)) (i j : Int), Matches s g i j →
          ∀ X Y : Int, i + (2 ^ k : Nat) = X → j + (2 ^ k : Nat) = Y →
          Matches (step code k s) (evolve code g (2 ^ k)) X Y :=
        fun s i j hs X Y hX hY => (ih s g i j hs).congr hX hY
      have join : ∀ (s t u v : Quad (k + 1)) (e : Grid) (i j : Int),
          Matches s e i j → Matches t e (i + (2 ^ (k+1) : Nat)) j →
          Matches u e i (j + (2 ^ (k+1) : Nat)) →
          Matches v e (i + (2 ^ (k+1) : Nat)) (j + (2 ^ (k+1) : Nat)) →
          Matches (node s t u v) e i j :=
        fun s t u v e i j h1 h2 h3 h4 => (matches_node s t u v e i j).2 ⟨h1, h2, h3, h4⟩
      have sub : ∀ (s t u v : Quad k.succ) (i j : Int),
          Matches s g i j → Matches t g (i + (2 ^ (k+1) : Nat)) j →
          Matches u g i (j + (2 ^ (k+1) : Nat)) →
          Matches v g (i + (2 ^ (k+1) : Nat)) (j + (2 ^ (k+1) : Nat)) →
          Matches (n := k + 2) (node s t u v) g i j :=
        fun s t u v i j h1 h2 h3 h4 => join s t u v g i j h1 h2 h3 h4
      let X : Int := x0 + (2 ^ k : Nat)
      let Y : Int := y0 + (2 ^ k : Nat)
      let H : Int := (2 ^ (k+1) : Nat)
      have r00 : Matches (step code k (node a0 a1 a2 a3)) (evolve code g (2 ^ k)) X Y :=
        nine _ x0 y0 (sub _ _ _ _ _ _ ha0 ha1 ha2 ha3) _ _ rfl rfl
      have r01 : Matches (step code k (node a1 b0 a3 b2)) (evolve code g (2 ^ k)) (X + H) Y :=
        nine _ (x0 + H) y0
          (sub _ _ _ _ _ _ (ha1.congr (by omega) (by omega)) (hb0.congr (by omega) (by omega))
            (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r02 : Matches (step code k (node b0 b1 b2 b3)) (evolve code g (2 ^ k)) (X + H + H) Y :=
        nine _ (x0 + H + H) y0
          (sub _ _ _ _ _ _ (hb0.congr (by omega) (by omega)) (hb1.congr (by omega) (by omega))
            (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r10 : Matches (step code k (node a2 a3 c0 c1)) (evolve code g (2 ^ k)) X (Y + H) :=
        nine _ x0 (y0 + H)
          (sub _ _ _ _ _ _ (ha2.congr (by omega) (by omega)) (ha3.congr (by omega) (by omega))
            (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r11 : Matches (step code k (node a3 b2 c1 d0)) (evolve code g (2 ^ k)) (X + H) (Y + H) :=
        nine _ (x0 + H) (y0 + H)
          (sub _ _ _ _ _ _ (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega))
            (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r12 : Matches (step code k (node b2 b3 d0 d1)) (evolve code g (2 ^ k))
          (X + H + H) (Y + H) :=
        nine _ (x0 + H + H) (y0 + H)
          (sub _ _ _ _ _ _ (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega))
            (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r20 : Matches (step code k (node c0 c1 c2 c3)) (evolve code g (2 ^ k)) X (Y + H + H) :=
        nine _ x0 (y0 + H + H)
          (sub _ _ _ _ _ _ (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega))
            (hc2.congr (by omega) (by omega)) (hc3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r21 : Matches (step code k (node c1 d0 c3 d2)) (evolve code g (2 ^ k))
          (X + H) (Y + H + H) :=
        nine _ (x0 + H) (y0 + H + H)
          (sub _ _ _ _ _ _ (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega))
            (hc3.congr (by omega) (by omega)) (hd2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r22 : Matches (step code k (node d0 d1 d2 d3)) (evolve code g (2 ^ k))
          (X + H + H) (Y + H + H) :=
        nine _ (x0 + H + H) (y0 + H + H)
          (sub _ _ _ _ _ _ (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega))
            (hd2.congr (by omega) (by omega)) (hd3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      -- second half: four joins, `2^k` more steps
      have second : ∀ (s : Quad (k + 2)) (i j : Int), Matches s (evolve code g (2 ^ k)) i j →
          ∀ U V : Int, i + (2 ^ k : Nat) = U → j + (2 ^ k : Nat) = V →
          Matches (step code k s) (evolve code g (2 ^ (k + 1))) U V := by
        intro s i j hs U V hU hV
        have := ih s _ i j hs
        rw [evolve_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by omega] at this
        exact this.congr hU hV
      simp only [step, four]
      rw [matches_node]
      refine ⟨second _ X Y (join _ _ _ _ _ _ _ r00 r01 r10 r11) _ _ (by omega) (by omega),
        second _ (X + H) Y (join _ _ _ _ _ _ _ r01 r02 r11 r12) _ _ (by omega) (by omega),
        second _ X (Y + H) (join _ _ _ _ _ _ _ r10 r11 r20 r21) _ _ (by omega) (by omega),
        second _ (X + H) (Y + H) (join _ _ _ _ _ _ _ r11 r12 r21 r22) _ _ (by omega) (by omega)⟩

theorem center_correct {n} (q : Quad (n + 2)) (g : Grid) (x0 y0 : Int) (h : Matches q g x0 y0) :
    Matches (center q) g (x0 + (2 ^ n : Nat)) (y0 + (2 ^ n : Nat)) := by
  match q, h with
  | node (node a0 a1 a2 a3) (node b0 b1 b2 b3) (node c0 c1 c2 c3) (node d0 d1 d2 d3), h =>
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [matches_node] at h
    obtain ⟨⟨-, -, -, ha3⟩, ⟨-, -, hb2, -⟩, ⟨-, hc1, -, -⟩, ⟨hd0, -, -, -⟩⟩ := h
    simp only [center]
    rw [matches_node]
    exact ⟨ha3, hb2.congr (by omega) (by omega), hc1.congr (by omega) (by omega),
      hd0.congr (by omega) (by omega)⟩

/-- **Every advance.**  `advance code d k` moves a level-`k+d+2` window `2^k` steps and returns
the centered level-`k+d+1` window (offset: a quarter of the input side). -/
theorem advance_correct (code : Nat) : ∀ (d k : Nat) (q : Quad (k + d + 2)) (g : Grid)
    (x0 y0 : Int), Matches q g x0 y0 →
    Matches (advance code d k q) (evolve code g (2 ^ k))
      (x0 + (2 ^ (k + d) : Nat)) (y0 + (2 ^ (k + d) : Nat)) := by
  intro d
  induction d with
  | zero =>
    intro k q g x0 y0 h
    simpa only [advance, Nat.add_zero] using step_correct code k q g x0 y0 h
  | succ d ih =>
    intro k q g x0 y0 h
    match q, h with
    | node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
           (node c0 c1 c2 c3) (node d0 d1 d2 d3), h =>
      have p1 : 2 ^ (k + d + 1) = 2 * 2 ^ (k + d) := by rw [Nat.pow_succ]; omega
      have p3 : 2 ^ (k + (d + 1)) = 2 * 2 ^ (k + d) := p1
      simp only [matches_node] at h
      obtain ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩,
        ⟨hc0, hc1, hc2, hc3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩ := h
      let Q : Int := (2 ^ (k + d) : Nat)
      let H : Int := (2 ^ (k + d + 1) : Nat)
      let X : Int := x0 + Q
      let Y : Int := y0 + Q
      have join : ∀ (s t u v : Quad (k + d + 1)) (i j : Int),
          Matches s g i j → Matches t g (i + H) j → Matches u g i (j + H) →
          Matches v g (i + H) (j + H) → Matches (n := k + d + 2) (node s t u v) g i j :=
        fun s t u v i j h1 h2 h3 h4 => (matches_node s t u v g i j).2 ⟨h1, h2, h3, h4⟩
      have cen : ∀ (s : Quad (k + d + 2)) (i j : Int), Matches s g i j →
          ∀ U V : Int, i + Q = U → j + Q = V → Matches (center s) g U V :=
        fun s i j hs U V hU hV => (center_correct s g i j hs).congr hU hV
      have r00 : Matches (center (n := k+d) (node a0 a1 a2 a3)) g X Y :=
        cen _ x0 y0 (join _ _ _ _ _ _ ha0 ha1 ha2 ha3) _ _ rfl rfl
      have r01 : Matches (center (n := k+d) (node a1 b0 a3 b2)) g (X + H) Y :=
        cen _ (x0 + H) y0
          (join _ _ _ _ _ _ (ha1.congr (by omega) (by omega)) (hb0.congr (by omega) (by omega))
            (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r02 : Matches (center (n := k+d) (node b0 b1 b2 b3)) g (X + H + H) Y :=
        cen _ (x0 + H + H) y0
          (join _ _ _ _ _ _ (hb0.congr (by omega) (by omega)) (hb1.congr (by omega) (by omega))
            (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r10 : Matches (center (n := k+d) (node a2 a3 c0 c1)) g X (Y + H) :=
        cen _ x0 (y0 + H)
          (join _ _ _ _ _ _ (ha2.congr (by omega) (by omega)) (ha3.congr (by omega) (by omega))
            (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r11 : Matches (center (n := k+d) (node a3 b2 c1 d0)) g (X + H) (Y + H) :=
        cen _ (x0 + H) (y0 + H)
          (join _ _ _ _ _ _ (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega))
            (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r12 : Matches (center (n := k+d) (node b2 b3 d0 d1)) g (X + H + H) (Y + H) :=
        cen _ (x0 + H + H) (y0 + H)
          (join _ _ _ _ _ _ (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega))
            (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r20 : Matches (center (n := k+d) (node c0 c1 c2 c3)) g X (Y + H + H) :=
        cen _ x0 (y0 + H + H)
          (join _ _ _ _ _ _ (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega))
            (hc2.congr (by omega) (by omega)) (hc3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r21 : Matches (center (n := k+d) (node c1 d0 c3 d2)) g (X + H) (Y + H + H) :=
        cen _ (x0 + H) (y0 + H + H)
          (join _ _ _ _ _ _ (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega))
            (hc3.congr (by omega) (by omega)) (hd2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r22 : Matches (center (n := k+d) (node d0 d1 d2 d3)) g (X + H + H) (Y + H + H) :=
        cen _ (x0 + H + H) (y0 + H + H)
          (join _ _ _ _ _ _ (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega))
            (hd2.congr (by omega) (by omega)) (hd3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have last : ∀ (s : Quad (k + d + 2)) (i j : Int), Matches s g i j →
          ∀ U V : Int, i + Q = U → j + Q = V →
          Matches (advance code d k s) (evolve code g (2 ^ k)) U V :=
        fun s i j hs U V hU hV => (ih k s g i j hs).congr hU hV
      simp only [advance, four]
      refine (matches_node _ _ _ _ _ _ _).2 ?_
      refine ⟨last _ X Y (join _ _ _ _ _ _ r00 r01 r10 r11) _ _ (by omega) (by omega),
        last _ (X + H) Y (join _ _ _ _ _ _ r01 r02 r11 r12) _ _ (by omega) (by omega),
        last _ X (Y + H) (join _ _ _ _ _ _ r10 r11 r20 r21) _ _ (by omega) (by omega),
        last _ (X + H) (Y + H) (join _ _ _ _ _ _ r11 r12 r21 r22) _ _ (by omega) (by omega)⟩

/-- The catalog form: indices and step count for the single-cell evolution at any time `t`. -/
theorem step_cell (code k t : Nat) (q : Quad (k + 2)) (x0 y0 : Int)
    (h : ∀ x y : Nat, x < 2 ^ (k+2) → y < 2 ^ (k+2) → q.get x y = cell code t (x0 + x) (y0 + y)) :
    ∀ x y : Nat, x < 2 ^ (k+1) → y < 2 ^ (k+1) →
      (step code k q).get x y =
        cell code (t + 2 ^ k) (x0 + (2 ^ k : Nat) + x) (y0 + (2 ^ k : Nat) + y) := by
  rw [cell_eq_evolve] at h
  have := step_correct code k q _ x0 y0 h
  rw [evolve_add, ← cell_eq_evolve] at this
  exact this

end HL

/-!
The dyadic run loop of `hashlife.py` (`run`): pad twice with the background, advance `2^n`.
Generic in the rule.  `N code n` is the window `[-2^n, 2^n)^2` at time `2^n - 1`.
-/
namespace HL
open Quad

def uniform : (n : Nat) → Bool → Quad n
  | 0, b => leaf b
  | n + 1, b => node (uniform n b) (uniform n b) (uniform n b) (uniform n b)

theorem uniform_get (n : Nat) (b : Bool) : ∀ x y, (uniform n b).get x y = b := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro x y; simp only [uniform, Quad.get, ih, ite_self]

/-- python `pad` -/
def pad {n} : Quad (n + 1) → Quad n → Quad (n + 2)
  | node a b c d, u => node (node u u u a) (node u u b u) (node u c u u) (node d u u u)

theorem pad_correct {n} (q : Quad (n + 1)) (g : Grid) (x0 y0 : Int) (bg : Bool)
    (h : Matches q g x0 y0)
    (out : ∀ i j : Int, (i < x0 ∨ x0 + (2 ^ (n+1) : Nat) ≤ i ∨
      j < y0 ∨ y0 + (2 ^ (n+1) : Nat) ≤ j) → g i j = bg) :
    Matches (pad q (uniform n bg)) g (x0 - (2 ^ n : Nat)) (y0 - (2 ^ n : Nat)) := by
  match q, h with
  | node a b c d, h =>
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [matches_node] at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    let P : Int := (2 ^ n : Nat)
    have U : ∀ X Y : Int, (X + P ≤ x0 ∨ x0 + P + P ≤ X ∨ Y + P ≤ y0 ∨ y0 + P + P ≤ Y) →
        Matches (uniform n bg) g X Y := by
      intro X Y hXY x y hx hy
      rw [uniform_get, out]
      omega
    have j : ∀ (s t u v : Quad n) (X Y : Int), Matches s g X Y → Matches t g (X + P) Y →
        Matches u g X (Y + P) → Matches v g (X + P) (Y + P) → Matches (node s t u v) g X Y :=
      fun s t u v X Y h1 h2 h3 h4 => (matches_node s t u v g X Y).2 ⟨h1, h2, h3, h4⟩
    have j2 : ∀ (s t u v : Quad (n+1)) (X Y : Int), Matches s g X Y →
        Matches t g (X + P + P) Y → Matches u g X (Y + P + P) →
        Matches v g (X + P + P) (Y + P + P) → Matches (node s t u v) g X Y :=
      fun s t u v X Y h1 h2 h3 h4 => (matches_node s t u v g X Y).2
        ⟨h1, h2.congr (by omega) rfl, h3.congr rfl (by omega), h4.congr (by omega) (by omega)⟩
    simp only [pad]
    refine j2 _ _ _ _ _ _
      (j _ _ _ _ _ _ (U _ _ (by omega)) (U _ _ (by omega)) (U _ _ (by omega))
        (ha.congr (by omega) (by omega)))
      (j _ _ _ _ _ _ (U _ _ (by omega)) (U _ _ (by omega))
        (hb.congr (by omega) (by omega)) (U _ _ (by omega)))
      (j _ _ _ _ _ _ (U _ _ (by omega)) (hc.congr (by omega) (by omega))
        (U _ _ (by omega)) (U _ _ (by omega)))
      (j _ _ _ _ _ _ (hd.congr (by omega) (by omega)) (U _ _ (by omega))
        (U _ _ (by omega)) (U _ _ (by omega)))

/-- Value of the far background after `t` steps. -/
def bgSeq (code : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => code.testBit ((bgSeq code t).toNat + 2 * ((bgSeq code t).toNat +
      (bgSeq code t).toNat + (bgSeq code t).toNat + (bgSeq code t).toNat))

/-- Light cone. -/
theorem outside (code : Nat) : ∀ (t : Nat) (i j : Int),
    (i < -(t : Int) ∨ (t : Int) < i ∨ j < -(t : Int) ∨ (t : Int) < j) →
    evolve code seed t i j = bgSeq code t := by
  intro t
  induction t with
  | zero =>
    intro i j h
    simp only [evolve, seed, bgSeq, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i j h
    simp only [evolve, next, bgSeq]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]

/-- The window `[-2^n, 2^n)^2` at time `2^n - 1`, computed as `hashlife.run` does. -/
def N (code : Nat) : (n : Nat) → Quad (n + 1)
  | 0 => node (leaf false) (leaf false) (leaf false) (leaf true)
  | n + 1 => advance code 1 n
      (pad (pad (N code n) (uniform n (bgSeq code (2 ^ n - 1))))
        (uniform (n + 1) (bgSeq code (2 ^ n - 1))))

theorem run_correct (code : Nat) : ∀ n,
    Matches (N code n) (evolve code seed (2 ^ n - 1)) (-(2 ^ n : Nat)) (-(2 ^ n : Nat)) := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    have h2 : (2 : Nat) ^ (0+1) = 2 := rfl
    have : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by omega
    obtain ⟨hx | hx, hy | hy⟩ := this <;> subst hx hy <;> rfl
  | succ n ih =>
    have pos : 0 < 2 ^ n := Nat.two_pow_pos n
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have p2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_succ, p1]; omega
    have far := outside code (2 ^ n - 1)
    have h1 := pad_correct (N code n) _ _ _ (bgSeq code (2 ^ n - 1)) ih
      (fun i j h => far i j (by omega))
    have h2 := pad_correct _ _ _ _ (bgSeq code (2 ^ n - 1)) h1
      (fun i j h => far i j (by omega))
    have h3 := advance_correct code 1 n _ _ _ _ h2
    rw [evolve_add, show 2 ^ n - 1 + 2 ^ n = 2 ^ (n + 1) - 1 by omega] at h3
    simp only [N]
    exact h3.congr (by omega) (by omega)

/-- One turn of the loop as four maximal steps. -/
theorem N_succ (code n : Nat) (u : Quad (n + 1)) (hu : u = uniform (n+1) (bgSeq code (2^n - 1))) :
    N code (n + 1) = node (step code n (node u u u (N code n)))
      (step code n (node u u (N code n) u)) (step code n (node u (N code n) u u))
      (step code n (node (N code n) u u u)) := by
  subst hu
  simp only [N]
  generalize N code n = q
  generalize bgSeq code (2 ^ n - 1) = b
  match q with
  | node _ _ _ _ => rfl

/-- Number of live cells. -/
def pop : {n : Nat} → Quad n → Nat
  | _, leaf b => b.toNat
  | _, node a b c d => pop a + pop b + pop c + pop d

end HL

/-! Balanced tree of packed `Nat` chunks (32 entries per leaf).  No imports. -/
namespace C493

inductive Tree where
  | leaf (v : Nat)
  | node (pivot : Nat) (l r : Tree)

def Tree.chunk : Tree → Nat → Nat
  | .leaf v, _ => v
  | .node p l r, i => bif Nat.blt i p then l.chunk i else r.chunk i

/-- Entry `i` of a table whose entries are `w` bits wide. -/
def Tree.entry (t : Tree) (w i : Nat) : Nat := t.chunk i >>> (w * (i % 32))

end C493

/- Generated by gen.py.  Untrusted data: every table is re-checked by the kernel. -/
namespace C493

def rtbl2 : Tree := (.node 288 (.node 128 (.node 64 (.node 32 (.leaf 0xee76efe7e7e6e7e77e76777e7f67f6d6766b667777766b66f74f6ff6776fe6fef7f7f7f6fe7e6e6f7f677f6f77777f6fe7f77f7e7fe7f6e67ff776f777f777f7f677677ee7ff476ff477ff4feff4f7ff)
(.leaf 0x77ef6ee76f77e66ee6fef6ef6eefeee6e6eee6fffefe66f6ef2ffee6767e67e7f6f76fd6f666f7ef6f76ef6e777f7e67f6e62ff7e7f6f647eff27f7e7fef6de7677ffe7ee7fe77e67e667e67e7eee7ef))
(.node 96 (.leaf 0x776676f77ffeff6e6fff6777ff6777f67760fffe7fff607fffeefff0ffff776f6def67476fe7f766de766e6f6fd6e67d6e66e6f6ee667fe6f7ee67ef6f7eee6efeeee6e27feefefe7eee7e67e6e4f6fe)
(.leaf 0xeeffef6ee777ee77fee6e6ffeee77e966667766667eee77ee66f66f6f77ef6ff6e6eefee66e96667f6ff79e6677fff7e677eee77ffe7776777ee677f6766f77777feff76766e7f7767f77777ff677776)))
(.node 192 (.node 160 (.leaf 0xfbf4477f647f7476074f6f74e777e4747076f6406774e7f76477f4776400647047f74474f076074e77fe47e4007f6e7f0707e0704f4400f400077f447f6f7f0004f040074e00e6eeefe77607ffe7f666)
(.leaf 0xfe477f477777244e274efd7f77f77b77b447077d77ef76764064472e4027f6707776d2fd7e4f7d4bfd2bff27f6777646774f64f04f77be777d77777d676e0ebe40f6727f27e4777447774bf77bf64b04))
(.node 224 (.leaf 0x74f0666407e60f2f07277767df64d7fd7bff07066064ff64f777fd7676ef672e0ee07272707e07247247774b07f779ff797ef9fe477e47e67247727762472e442774477772e4f277b6f74f74e07f7d4f)
(.node 256 (.leaf 0xfeb7bbe6e6f67e6f4e76fe4e76f6eefee76776e2e6e22ee27e67e4ee4e4ffe7d6fd69e77644624f2f4420e674e64e04eef4f776d7f4f77fd7b9f7e9efb94bf9ebffbd4bfe726eefefe26efeee6ff77bd)
(.leaf 0xdef66f6eddeefdedee677f646e464ff6fe4ee4e4f79bee227ee27ee6f6e0ee0e4ee472f6f79fe7ebe79b96e407f67e4e4007e0026e267ff799df9fd6f9deeed6eff99eef7d9fe0027ff7b9fb9befefeb)))))
(.node 416 (.node 352 (.node 320 (.leaf 0x79d9e77ed6f6e0774e27e277eff799fb99ef6febfeb79f7ebe6f64f6726e624e4f7e9dee64ff9ebd7f76b7f7e464e02e6e02eef247fe47fefd6fd69de67deeef4e724f7e6e04fddbdfded7fd7bdeddb9)
(.leaf 0xfbdbefeee2724e0fbee7fe77bf60f677ee4fee00fef06feed2fef26fd29ef794beef0464072fd7d7f7d79f6e06f4004fd6bdfd6bf7f7d777e7dfef7dfdef6724f6e476e79dbdee7deff7bef0726e264f))
(.node 384 (.leaf 0xf79bdf67d7fd7befe4f77f647e477fe6fde7e404fddbbe4f4efe4d6e4f6ef4776f6ee4f6e00fd7f6ffd6ff0424f7799f9ee4eee4fe4f7ee4e7ff6fd6f002277e46724e6e466f77ed7fee20f27ebf7dbd)
(.leaf 0xe6072fee07e2027ff6bdf6ed7fd79e772e2f4b767f2e67f6e2fe7fd6726f74e066f26ef64e0f6ed6f66fd7e402e674f7e0047ff64fe6fdffd6eed6eef67fdffd4efd7e7e474f776e4f64f6f6ed2f7e9f)))
(.node 480 (.node 448 (.leaf 0xf4020724d6f4f6bfb96ff9ef67f7d6f6ffdf474bf0402e4b7efe07777267f667d76422f67eb6067ff7ebfe66dff7d6efdfe47e424e62fefe67de664f77664fe74be4b4efeb77f9be7fbee66067ef9ef7)
(.leaf 0xfbd4ef796ef677bee64ef27e7eee4eeeede7fe44fd2e7f27797f2d2fbe76777d66fe40f7d6b77746fd6beeeb04e64f2fe076727067074be276ff7d4e67e4fe4f7f7470676402ebe7efe7e4feb27ee4d2))
(.node 512 (.leaf 0xf6b06f4424e226ee426efeed7fdee4e424ee276e7fee464e24f7ebd6064efeb07ff94fff96f7f2f7fd6e77fed2fd6e66f2efee74f7f664724767f7ebfefe4f76bff6bf7f7d9dfbf64e64d2f4024724d7)
(.node 544 (.leaf 0x6feee9e6666077ef799ee9ee0ee66f6f66e6f24fe0427feee767eef777796f660707767077977247f7dbe6077f7fee76724e67ee0707777f66777ff76024fe00076f24e6f2406024e7e000f0000f67d6)
(.leaf 0x6600766006e666ef6ff9feff9f9ff676000f6bd76066efebd66e007e0006f6779e666ffe779f6bd66724fe79996feef7999ee6ee0eeeef6e42769db97e42067660f0420f9ee76066feeee0))))))
def rtbl3 : Tree := (.node 1216 (.node 608 (.node 288 (.node 128 (.node 64 (.node 32 (.leaf 0x421d83a06c7cc1c83706d0e01b9a520831ccb0241722c8110c602802c0f014c5b6b9ae32830c5c8b20d86485881f03c2c5ab0c72b8a300e2142bc0501d16802c080b731ae00ad244038a30af03c1305a00b0140692ababab45b01b2d24780502e0162bc5e01aaeaec4aa7a4369e93d21502a0540a81502a2a0aaa2a05b00e2286400501a05c02c318afaeae2a321d0038740bd1bc2a00602e1bc032a172a1107a0e01c83900500400801054004be1ca8a81740385d0af0142e85a00b0142d2dab8dab45b00e1742d0050ba1742d05a0baaeae36b80bc5e0138b905c2e0108c3032086b4a172d9e90da7a4f5c540a81502b0540aca82aa84e1cc5406d1260a82a01501d1502c6a0c6a000578b57b23f5ed0b315c2bc5d0ae0daeae507ae500741131582a02704c1bc022a12aa2b4578b57b2079ed0b315c2f45d0ae1baeae38082121ec8170761181e8bf1740f510dab86c2104027c0241f0b30740f01b83a3836aebe16c0389112001402c5a00b05e2eabab8c4c9e90da7a4f48540a81502a0540a8aa2aa8a8238f4c713d2178010550a8150020c2aaa2a08810e1b4390160a8000010540b02aaea8a804c0905c8b20440800a00b03c052e2d872b87400e1d02bc6f0a801802c6f00ca8aea8ad7a4369e93d71502a0540a81502b2a002a2ac578b51c0401ed0de15c2bc020adabae00aa7a4369e93d21502a0540a81502a2a802a2a07a0e01c83900500400801054004aeaea8a87a4369e93d21502a0540a81502a2a002a2a0730e01b43906f0a800001054008a8aea8a8)
(.leaf 0x17c0381b0af0204fc5b80b0202defeb822b45d87618e324648bb18e1b42f8c71b8cc3770bc5e0630d305c2e0398227ce1ceb4a232fdf52021188005d8b804c15c0488dadc35c02388348cb8180da22c130c1032099dc20f6d9e93d27a4f5c540a81502b0540aca8a8a84e03e0380e8af03c1900d00b03c06b0eb88ab40f81b0682ec050280340a02f81aaeae22770841d09f08418a2cc1d08b06e0e8e1deba10b41da2c8211f78de0880ec9f0564ec400847ae501f11d81582b06804c1842fea12b42b8208d37b205c3984607a2fc5d03d4422ae1b238f4c713d2178010550a815002136aaa2a0e71d2284470e613e09a2f00205684c400aa0847409f1ce18a2cc1d1cc06e04ce1deb9340f80e03a2bc0f06403402c0f01ab9ae22ad03e06c1a0b80140a00d02819206abab9df3c670ca08c0fc6883719c32c9f0cecece28841087189f0ce04c1182484a06e125100abb383a9c31a0fac483e7092181f3049730fceb908234dec8171161181e8bf1740f6108ab86c670d106e339ef13e19c4fc1b8ce497db6ce0841d09f08418a2cc1d19306e0e8e1deb9241f890196658470d01140f04608acf367d3c3786e49f0091101184208606e213380ebaf85b81108e3000503617a0e43f0bdaeae7cc52204386d0e40582a0000041502c0a872a2a0ce0b121c4001002c0382c8020abcdb900aa2206686d1100c62a01506315031ca8caa0a8cb0241722c81102002802c0f014c5b61cae16e044238c00140d85e8391942f6bab92314648c7186078368c91863205b0c3c7b9c338))
(.node 96 (.leaf 0x1cc4c06d1100a82a0150631502c6a18aa0a9ebbe21d05a0560a809c3086f008a8d0a8c04c89893826e05e1301786205e010f080c734648c71863f43686c1862c85b0c3c7b9b95016c0389112001402c5a00b05e2eaf870c4c81f8901a2980470eb1080f065041cf36c04c04208d1122e7cc080588591922e5a521898ca300e2142f40501d1680b8080b7315c004417c0381b0bd0204fc5b82e0202defd72fd11f50d2418958bcbea11a129040cf340898bf244038a30bd03c1305a02e0140692972b9100f80e03a2f40f0640340b80f01ac35cc3441081b9263eb042344248602f2125130e7ae45b01b2d24780502e0162bc5e01abe1cc4aa03e06c1a0bb0140a00d0280be06af87089dc1fa401a28f8e20eb10873065009cf77c0c216c0388a1900140681700b0c62bef870a8c85b81108e3000503617a0d83f0bdbe1c7c3e32608d1122e7cc080588591922e4f921898c1282508610c1e82e05c0b84b82e3d3d9d731740385d0bd0142e85a02e0142d2d9703d10120420481081783c05e2701782f3c203c9616c0385d0b40142e85d0ba1682eaf870d9a5f507704e1c05d8b811a2381e88dadc35c3d108f9c9f0ce0421182484a06e1251276bb381f82627c024658461080f01b884ce3caebe32630c5c8b20d80805881f03c2c65b0c72b85f00e06c2bc0813f16e02c080b7bfaebfad0bc5e0630d305c2e0398227ce1ceb4a35efcc320c260841f5054130838318d5abc62acd0bc5e10620a05c2e03982241025eb4a262fc8812f1b4498318a8054074540c72a31a800)
(.leaf 0x19231d500c9192324638c919231f1f1d8b1c648c31862c86486c18e07c0f0c7b1c3b9ae7ee880cf3f70c418c668620c631f3724ab348819a1b4440318a805418c540c72a62a82a0300e00f82927c0705b9790202ddf338a0d4ee8b91862ca008c918e07c0f0b163c31cae16e044080c00140d85e83606e2f6bab862fc5b8110203000503617a0d81b8bdbe1cbebf16e044238c00140d85e8391942f6babb3b145b82e08e2505b01f17a19c9f0bdc3ba90150e20906381f10c1b40c0ba0c8062305f1c68bc0c71720785dc011863205b0c32ec3c3380da1d46386d1143243b1921921d9da171f0c108c70e81b1f30720dc1783806e6918207617c06c1c8bb27c4fc5b8282f02defefa170c648c711a7105d8b80eefa838077d6c7208c58c245623d90be15c688191ac3470e405cb8648c7186078368bb1863205b0c335b9c33817c0e05d02927c0385b9790142deff3ae8d4648c31862c8648bb18e07c0f0c715c3c3ae2f031c5c81e2f2fac618c816c30ce6e70ce0648c35840585d8b804407867022d6c79a3917630c618b21761b06381f03c31c6b0ee6b85d8764048e8648bb18e1b4400c70d8c26772d0768b20847de3782209027c1593b100124a38252d210c2e02e05c0b82200c303dc47319c328b203f7bc0dc670cb27c339273812106728306e6f1ef13e19c2201b8ce497d248416c038078bd01402c5a02e0142d2b972b911f50d204e060bcbea04c3040c82634085cb610870d263eb120344248602f2125103e7ae5e90da7a4f5c540a81502b0560aca82aa8d0)))
(.node 192 (.node 160 (.leaf 0x904fc0b8ce08e08c6703608c3391572df386703627c3382504619c0e41b8ce49b6ae3f19c32c65bf91943286282618c31739f0fee42413f7bc33823be719c0d8688ce3b5c85ce0ea70def07d120f9c2486027c125cc3df064960460be240258350bc3444885e073f0a1803c0d41b0290ca0580d86402006ee70efc70670ca08c0fc2383719c32c9f0cecec0288419c3449f0ce08e1186713f06e33b384ebb38050350722ec1480b036190bc01bbac3c0c30160dc1a06906e19c0d0460be06aeb386640213e708c338c900a124128688925b70bdce19c19c1b8490724f81f85d06e0ff3acedb386713f06e339ef13e19c0d81b8ce49beb6ce03c070078ba0ca058070b617403b0f0efae86713f27c3386884619c0d81b8cece19aece1a6f79ef0ce7cef9c6713f1a233b5df73b380f0350722e0328360361784181b1cc3ced707e2406599611c3284503c11822a48d9f4f00a1c10ca5f09f0150c82240e06490ceb35b19c4fc6584008e3281f0361180fb3871c0f06717806e1242d13e07e0881b83f49bbb6ce19c1ec9f03f06c118673e606e33b3af6b9246713f2f2be82383807c0d83b07cce1cbb4c3daf8c960bb1500ac558641920d2c0931f1c5b81108e3000503617a0d83f0bdaeae7c3e16e044080c00140d85e83606e2f6f87062fc0c01b1402ec9f01c16e1a4bc0b77cbe692317c0e0b082927cf645b9790202deff3800d4648c31862c86486c18e07c0f0c7c7c3b9ae1d84986d9d70042a05400015028ac060aeacee0c71723f4368211862c85b0b962b9b950)
(.leaf 0x2bc920b2a460044fc2b3de1a230015233b380f80e03a2bc0f06403402c0f01ac3aec3ad03e0380e8bd03c0a00d02e03c06865730d101b81506c0a44a0160361900801b10c37c1c0140d41c8bb0ca07c0d8642f006f070f030c0f81b03a1a0050280340a00f01abe1cc39203c0d40d31e0ca058070c815e03b0f0ef9480f2df07269c2f83606e27c2180e1c77ce7b19c3449f0ce7bc1186713f06e33926febb380f01c01e2e83281601c2d85d00ec3c3beb419c3289f03f1a2118673e606e33b3b3ab9246d22a3ac424010a815800c25858aa0801194aec50b203f4120dc673e627c12613001124670d11a2338688d119c344688cec03fcebf19c3449f0ce7bc1186713f06e3392426bb38672d127c1246504607e1741b849c0c2aece06e0541c8bb12807c0d8642f006c430f030c760d81b6f5c010aa1502b056051137001d019c6841b8841a04f81f83b06e12527089210670ca27c0fc6884619cf981b8cece49ae4903cb7c0d1a70be0581b89f17a03b0ddef9ed2ba8827ca184d84619c3281b8093fc0ae4d03e0380e8af03c0a00d00b03c06866bb0eb40f80e03a2f40f0280340b80f01a1c5cc34403e06c0e8680140a00d02803c06ababb0e480f81b03a0a4050280340a00f01abe1cc31c03e06c1a0bb0140a00d02819206abab9df0c3e88c01c8b46593e07a1045a03dce85b60703e0dc2e8ba06e1900780e04803c62fc4ee82481608c3382e83719c0d89f0ce3f0a28ce0921682303f0440dc6717827c338fedca124421c627c3381304609213c1b8494402ae3f))
(.node 224 (.leaf 0x19c4fcbc81808e0e03e00f18e1f33872ec7c648c31240585d86804407867022d6c746397c8d614217f1641906a8030da0d30c131ee45f00e06c2f40801116e0b8080b7bf5c124416e118598c002e03c5e93f27c2f472fd82fc5b84630c8780f00c0d24fc4d0bdc3bcd4bf19231c3b8c91762ec638640d831eb70f3f1cc320c260841f5054130838318d5ab262acd1b48a99fbd80542a0560030d6152a848adb85d876480c20648b80ee1b5078b00dcfc66219231c3bbea1762ec638640d831eb70f3ec0648c7540324648c918efa8648c7c7c76276192d09503091702ec3b09e1922c2b489898c5b84630c8780b81a0d24fc4d0bd1cbfd4bf17c0381b0af0200445b80b0202defeb84ab45f00e06c2f40801116e0b8080b7bf5cbc4417c2d00d0bb0484fc5b8281762dc4ee8530c349bb0ec648170c912e318478971aa3c36e17630c580241922e0110b71ac0886f0c8ecc5d876186194648bb18e1b40f0c71b8cc31c19231c6185f1762ec6386403c31eb70f0c4c5b8460143000b8ba17a4fc1b8bd1cbfbabf17608c678161922e01101719c0886f3c8ce4648c30ee07c5d8bb1862d8300c3ad23cf1a7d4808462001762e013057012236b48d7008bc0c31723205dbeb18e2800f0c739c31c940da1d46386d1143243b0710be1d9d9030ddc688153302ec488bc16afa8360b5b314a37616e118238c003c0585e93f27c2f70ef102fc360c31723206499318e2800f0c76ec31994388348cb81819222c130c1032099dc48f6d8fa28b2ca40c2913f0022a1ec8bebf08bf25)
(.node 256 (.leaf 0x19231d500c917632463bea19231cd31d89d8b513e6222d8230c215c0380782439bfbcba240a59f02da08c1ec18837180012d33934e4b8a373766e40105510200c630c5aa0844b903e0380e8af03c0a00d00b03c06872bb0eb40f03506c0a4328160361900801bb9c37c1c19c32c65bf91943286282618c31739f1e2e4670d152c338688d119c3441b8cec03f4cce3aea4df11ff0d62b068208184026aa2d6f000f81b03a0a4050280340a00f01aaeaec31c44ea2dbd30a004218008ac0a033899c1334069bde7bc339f3be719c3449f0ced7ce08ce7d8a0076bd71222f0550ac15812708201f40670d11a30006884619c328650bfcecec0c228add9b926603e284190280580131eeaecd45b8110203000503617a0d81b8bdaeaebebf3d87ecc42620d62a0271920a808ec214ad885f01b0722ec9f13f16e1a4bc0b7bfbe85760da1d4639c51143243b1920ca1d9da170f3c0c01b1402ec9f01c16e1a4bc0b77cbe697617c06c1c8bb27c4fc5b8282f02defefa171c648c35408b8648c918e280648c3c7c362636d8669fa16c41e2a01502c1582e49d88ad68128b60ce0685f02e0162e81a00b3d0e9d695920955284304628c2d00b07e16a506570ed6482554a10c118a30b40b81f85a943d5c7301e2f4120421681741789505e0bc7d18f2591635e590d701787c1440880b8a23c201cd67d41dc138701762e04688e07a236b48d70f4bc0c30323205d87d18e2800f0c739c30e94108f9c9f0ce0421182484f06e1251276b8fc4993f02e3382382319c0d8230ce695cb7ce)
(.leaf 0x19231c638c919232463bea19231f1f1f1dd8648c718e324648c918e324648c7c7c735c3765024638c91843241a0bb1922add8d71f1c3687518e1b4450c90ec64864876768535c30f20581381810c7142000f032102305f4adc648c711a1b05d8b80ee32438077d6c720c776502463bea1843241a0b81922add8d71e3163013588f642f8571a22f86b0d1c3d2172e17630c580241922e0110b717c0886f0c8cbc8838e5586e0318a8100240358cf062d2b6e28e094b48430b80b81700b088030c06710ec648c3186320648c918e2800f0c7c7c31c9419c4fc688ce08e344670361a233b01733b38eba93282f80358ac1a029026809aa4017c019c19c1b8490724f81f85d06e0ff382edb383687518e1b4450c90ec1c42f8766f40c37719230c618c8176324638a003c31cd30c72506713f52c338238d119c0d81b8cec05c4cce192d09503091702ec3b09e1922c2b749898c672d127c1246504607e7281b849c0c2ae3f7d8a0076bd71222f0550ac15812709c017406713f1a2a1c238d119c0d8650bfce1cce4c19231d500c91762ec638c919231f5b1d8b1db612f7e83c9078a8054074540b9272d2b0c1a6f79ef0ce7cef9c6713f27c33b5df423386713f1a2a1c2384619c0d8650bfce1cc04c19230d5022e1762ec638a019230f5b0d898cc101a5623240f82c15a0a05d80c62bab7c317c0381b0af0200445b80b0202defebaf2b5ba1f7724f60208041aa00c358765c082b6e0da1d46386d1143243b0711921d9bd031f0c8838e5586e0318a81001cc010cf06622b6f)))))
(.node 448 (.node 352 (.node 320 (.leaf 0x19c32c65bf91943286282618c31739f316e42413f7bc33823be719c0d8688ce3b5ccece50cee94bacb1943444f89a08e00738fb3b01433ba52eb2c650d113e26823801ce3e85c019c32c65bf91943286282618c31701f316e5433ba52eb2c650d113e26823801cec5cec03262300ca2d1962444384116e21cfa14381c960460ca24c258350bc344e585e07ce0a3e19c0d89f0ce06c1186703906e33b383ab8fc670cb196fe4650ca18a098630c5c07c3fb950cee94bacb1943444f89a08e0073b16170069bde7bca19f3be719c328688bfd7cece9f19c34468a861a2344670ca1a22ff3b3b3a7d65a891a23384d047180344688569fcecece104f9c488483241a046bde3842356d20ddf06703627c3381b04619c0d81b8cece37aece19c344688ce1a23446713f1a233b39f73b3965a891a23384d047180344688569fce48ce19c4fc6584008e3281f0361180fb3871f4f00a1c10ca5f09f0350c82240e0647cceb35b19231c638c919232463bea0ca31f1f1f0dd9da40925a3246102a0682ec648ab7635abc776cac5290b814a2a0060b80d82ac9cd60630648c718efa8648c918e324328c7c7c7c3cf76cde0c418614a2a0061790a83049e48ad883687518e1b4450c90ec228328767685c37676cac5290bb14a2a0060bb0d82ac9cd6071d3026473a5184305b0982e80e8008c17bbb476902496bea1840a81a0b81922add8d6ae30648c718e324648c918efa8648c7c7c735760da1d46386d1143243b08a1921d9da171dd83687518e1b4450c90ec2286487676853576)
(.leaf 0x766ec379920720803c0c60da1e1a68f1ec4648c31862dc5d8bb1862d85b8c3ad23c3691a2054cc0bb1282f05a8c90d82d6cf1e8f1d173e05427746a0c90c7004648d5b162c7c70da1d55006d1143243b0711921d9d9018b0c648c718e324648c918e3242f8c7c7c7c37745cf81509dd1a832431c011923571d8b1f1d173e05427746a0c90c7030648d5c762c7760d830c5c8c819264c638a003c31ddf0c6650c4a9306c4943584a0b682023801aa8b85c0312a4c1b1250d61282da0808e006aa161700ab3ba52eb2c680d113e2682380156c5cec019c344688ce1a2344670d11a233b3b392338c4a9306c4943584a0b682023801aa85cec02acee94bacb1a03444f89a08e00558fa1700c4a93072ca8358df0b6290bc001aa40c093312a4c1b1250d61282da0808e006aa2f3b01ce08c28e8b44104d0b81045a04b3985ba073aea4df11ff0d62b068208184026aa156f00ab3ba52eb2c680d113e2682380156c585c019c344688ce1a2344670d127c33b3b3aff38213e708c338c900a124f78688925b48bdce596f10689f413411c5e05227e15a7f3b395899a94604c284883600a2b0440564d0848d019c344688ce1a2344670d127c33b3b382339313c624ab68c902f05a05c600aa5b480a39596f10689f413411c5e05227e15a7f39215899a94286c284881600a2b028056a5704cd01a6f79ef0ce7cef9c670d127c33b5f3aff3899a94604c284883600a2b0440564d08ced019c344688ce1a2344670d11a233b0338fb38670d11a2338688d119c344688cecece3ece))
(.node 384 (.leaf 0x16403c070b20220405680b0142b6b49492b4590100222c80580a15a044080adad2928ad16403c070b20220405680b0142b6b6dadab4578fb1f42c86f8de15a044080adab0100ad164384703d5022040570050082b6b40402a8593d97b22c8598b315a02c050adadaeaeae164f65ec8b21662cc5680b0142b6b6babab5e93d27a4f5c540a81502a0540aca8a8a8ab7ae3a4740af1502a0558df1bc2c6a2a2a2b5e93d27a4f48540a81502a0540a8aaa8a8a87aa38c713d200a010550a81502c2baa2a2a0578e11c0f546f8de15c014020adab0100aa7a4f49e93d21502a0540a81502a2a2a2a2a0648c718e324648c918e3242f8c7b1c7c37719c344688ce1a23446713f27c33b39f4233869bde7bc339f3be719c4fc9f0ced77dbfce19c344688ce1a23446713f27c33b39f6ff39173e079c7746a0650c7004360d5c762d5c72acee94bacb1a03444f89a08e00558fb3b007a3607986e0508001441cc010d5b9622b6f0d26ec3b19205c3244b8c60da25c6a8f1ec47a3607986e050800144084010d5b9622bb145cf81e71dd1a819431c0c0d83571d8b55d9173e079c7746a0650c7004360d5b162d5c71e8d81e61b8142000510210043570d88aec4921bb6f06481702c088318bc8802ea3b7b1220e39561b80c62a04002100433c1988aec5173e079c7746a0650c7030360d5b162d5761e8d81e61b80b6010510900d63547290adb83687518e1b4450c90ec1c4648767640c7c31e8d81e61b8142000510730043570d88adbd173e05427746a0c90c7030648d5b162c776)
(.node 416 (.leaf 0x20c4106c0ec016018090061502bab6d2a2a08100e7b62bc080a80182cded0b400adabae1b43c9e90e80042a0540de150002a2c6a031e90e81b83c0540a81583a8010aba80ca8081b4361e93d20042a0540a8150002a022a2a07f0ee1b03b059806024018540aeb4ada8a81f83e87c0f60142bc020101502d2bab6a800760e47a4f48020a81502a0540aa0804a8a81c8361e93d200c2a0540a815000012c2a2a057bd91dc3d0598ea15c028020ae0cad08041d0038740af1bc2a0060b31bc032a2b6a2b9e90dc7a4368540a8150008540a8a8aca8ac7a4371e90da1502a0540021502a2a2b2a2a0780ee1b03b075002010018540aeacada8a87a43a1e90e61502a0540de1502b2a2aea000720e27a4f48020a81502a0540a800aaa8a81b4361e93d20042a0540a8150002a2a6a2a0648c718e324648c918e324648c7c7c7c7c719231c638c9192324638c919231ec71f1f1c670d11a2338688d119c344688cecececece19c344688ce1a2344670d11a233b033b3b38648c718e324648c918e324648c7c7c7c7c317630c618b21762ec6381f03c31edf0f0eb9febfb7f6fcdf7bef188300600bfd0c4c4ca7aef89f13ed1582b0680c21842fea3434300670d11a3000688d119c328650bfcececec27fafedfdbec7defbc620bc17833b2b1312a9f63d37a6f485e0bc1542a0540bfc2aaaaa87a4f49e93d71502a0540ac1582b2a2a2a341f63d37a6f485e0bc1542a0540bfc4aaaaa81643ec7d0b2016028568110202b6b41412b45b00e01e2bc0500b16802c050b4aeaeaead)
(.leaf 0x1f83e87c0f60142bc0201a1502d2babaa8a8760e47a4f48000a81502a0540aab004a8a820c4786c3d3016018090aa1500c2b6bea2a07c0e47a4f48020aa1502a0540aaaf04a8a87a6f49e93d21542a0540a81502a822a2a2a06d0d87a4f48150a81502a054000a8b0a8a81c83d9e90da0082a05402a1500a8106aa2a07f0ee1b03b05982a024018540ae1aada8a816403c700f40160785700a0082b852d010107a0e01c83900f004008010540041caea8a82340388c11602001c1200a000092beb6c0105b00e2284480501a05c2cc160afaead2aae03a038120ba0200885b00a0162d8a2b452d05b811176074050b405004011028aeadb8b6174038078af01402c5a0b30142d2dab6bab857bd901c2d8598de15c028058ae1aad0cb4204038740af0202a0060b31bc06802b6a2b85780f01c2c8058de15a2cc598ad0cb4b7ad16403c860f40160285700a0082bab6d2bc107400e7b62bc6f0a80182cded0b7a8adabae1f83807c0e40142bc020041502bebabaaaa057bd91c04285980a15c028020aeb4ad041a1e83e8720f60140100201015006abab6a00057bd901c2d8598de15c028058ae0cad0cb47a43a1e90e81502a0540de1502a2a032a0305780f01c2c8058de15a2cc598ad0cb40cad16403c700f40160285700a0082bab6d0101057bd91c03d05980a15c028020aeb4ad04041c8391e93d20082a0540a81502a01012a2a05b00e01e2bc0500b1682cc050b4aeadaeae210f64790b61d40080c00a02c2bab2b6b2d08400f1e42c80b0020282cc750adacb4acad))))
(.node 512 (.node 480 (.leaf 0x1d00dc740af1bc2a0060461bc032a112a2b85793e1c03d05980a15c0dc020aeb43a04041e8380720e406e01002004150012bafaa2a0a714c1742bc020c101af685980d081a0cae15ef645a81f166f685700a15e2b86ab6b86857bd91dc3d0598ea15c2e8020ae0cae08041fa468a514815e2e8280ea0a4142b86810209100e28c2bc0f04c1682cc5981a4aadadae164f65ec9441662cc5682e0142bab6bab8c07a1421c83900500400801054004ae30a8a802e2f85d0af17e2e80dbda16606cf46ad2b857bd916a07c59bda15c0285e8ae1aadae3615ef65ec8b61662cc570ba0162bad2bab6d00f0c01741085e8ba0700f859838ae36b43a06c0385f0af0142fc0d0b37b4068dab46eb85b0ba01e2bc5d00b1682cc598b4ae1badae03e038600360142f41b0ba07c0dabab8e0d85b0ba01e2bc5d00b1682cc050b4ae38aeae15ef64070b71660285700a1742bad2b6eabc8b13c2744e05d0040082a8158b8baaf0dab26c039ed8ba0202a81200a03e2dabeb6aed1ee9181b03b0158061600a85401c0daba8a81fc4106c0ec03e0a8090061502baaed2a2a05b8112684680500b15e040038afaead32242644c07611005e2f00302c150034c4caa8009712c21c4000382c0382c8020ab322400aa2543e87c0f60142c8020101502d092b6a8005900f01c2d80580a15c028058aeadb41ab415ef64070b71660285700a0162bad2b6d2bc5e9047b83b0058ea178018550311ab408a8250434933d60160181a0070540cad2bea2c05b01b2484780502e0162bc5e01aaeae30aa)
(.leaf 0x2103ec790b60940080c00e02c2bab006b2d0b714c1742bc0000e01af685981b011ab4ae2d851df116a0582b02d00b184014aab93ab9e90e87a4398540a8150378540aca84ea8002d0598b214e1843785e0047b20053ab8003457bd916a07c59bda15c028578ae1aadae0f16403c070b60160285700a1742bab6d03ee88500e2982bc050040342cded01aaead0dae2042e9ed8af7b22a0060b37b42d00036aeb87e9622c0578578ba00a00008838ae0fb45622c458ae15a174000020040940d83ee958347f1581b03b008806024148540aeb456a8a82904106c0ec094148040061502f95836a2a00f80e234480050af03402c2c00faeae50311f8f847c0f61742bc0213e1502d2b942a800ab3e02844702c13e09a2f002056503100aa2a803c790b61be0a80e80a02c2bac6deb2d057bd901c2d85980a15c028058aeb7adb4b47be03c7710a02cf785f00a0082bab2d020685780f01c2c80580a15a2cc598adb4b41aad28c038850af0140745a0b30202dcc6b402b88100e7b62bc080a801802c0f0b400ae4aad1b4549e90e80042a0540c1150002a022a030720d87a4f48290a81502a0540000408a8a8210f649310a1d40080c00a0000c6b2b6a0686d1027a43a0000a815037854000a81aa80c1b4499e90da0042a05402a1500aaa2c6a2b1e93d71b83c0540a8158f780104ea8aca8087a4369e93d71502a0540a81582b2a002a129e90e87aef6c540a81503782504aa80cacb721003c790b20940080a0b31d42b6b2deb2b457bd901c2d8230de15c2e8058ae0c3d0cb4))
(.node 544 (.leaf 0x12090700f40780dc5f00a0082f8e8bc1010330b91c03d01000a0380780201c2f1404041722d85b0ba1860645b00a1742d886dc2ed01b0ba0900d85d03b06c0285f8360bb43d1a04a2d8218360320b8058ba07602d72d910d85900f01c2d80580a15c0285d0aeadb436ba15ef64070b71660285700a1682bad2b6e8a01b0ba08003c5d03e06c2d01e03636ba3a2f1682ec340261682d05c0220402e2e8a0bc50078680481985a03c05e0800502f36b8be1c210f64790b61d40080c00a02c2bab2b6b2e88401a31cf900b0020302bc300adacbaacaa2543e8c614c0142bc020101820a2eab6aadcbf18a1e43d4300021720040b05cacaaac053102e8ad8ba1820041200a0482daaadc16d08100e7c64a8080a8048028320ba00adab047a43a1e90e61502a0540541502b2a2aea0a8c3184260608320540c437c160aaab042aae298038078af02037c5b8b30142dc12b6bab86d0f27a43a0010a815037854000a8b1a8247a46006e17e1502a0560600042aea092a2c457bd901c2d8598de15c028058ae1aad0cba15ef64070b61663785700a0162b832b432e85780f036178058de15a0b85c0ad0cba0c211d006c740291bc2a0060b81bc032a2b6a170950fa2f8530050600080406f80424adb1b71d0038741201bc2a0060b30a8092a2b6a0c45a0112f00740502e05004061828baad21b716c038078b401402c5d00a05c2eabab6b4a00e80e16c2bc080c316e2cc050b728adb6ae1e05d8a917402c008040aa094112b016b004b90ba2e0584120aa0480280003605b4011a)
(.node 576 (.leaf 0x20406c740290202a0060b81bc06802b6a170aa00f24c4286f82a03a02800031b1b7a81a15ef64070b61660285700a0162badeb46ae85780f036178058de15a0b85c0ad1aba0c21204038740af0202a00600b1bc06802baa2b45e84306e104170de0880ec230440c0bb73d15ef64070b608c028570ba0162badcf46ad0740377b62bc6f0a80181180f0b7a8444aae15e03c070b2016078568b31662b46ad06ab45900f03607c0580a15c028578aeadb40f1a03e0388d3e50142bc0d02e0b003ebab943105793e01c2dc5980a15c0dc058aeb43a1aaf012090860f40780dc5f00a0082f8e8bebc107e0e01f03901b8af008010540afaebeaaa815ef64070b608c378570ba0162b830f6ded1ef80f1dc428253de17c028020aeacb7081a15e03c070b2016028568b31662b6ded06ab5e93d27a4f5c540a81502a0560aca8a8a84a1d0039ed8af1bc2a00600b03c2dea2b92ab45900f01c2dc0580a15c028058aeadb41aaf15e4f8860f4166028570370082bad0eabc105e91e7b8f4c058ea1782a8550c41aaf08a80cc2e47010a0400280e01e008070bc5010685900f01c2dc0581e15c028058ae14b41aaf1e83e8720f603c0100201a15006872baa0a857bd90222dc5980a15c028078aeb4adafaf16403c7010a0160785700a0082b852d0106857bd901c2dc5980a15c028058aeb4ad1aaf250434933d60160a81a0070540c86abea2c07a0fa1c83d8050040080685401aaeaea82a05209c070251703782e01905c1703084302c5e84306e104170de0880ec230440c0b0c3d)
(.leaf 0x16403c700f403e0785700a0082bac6d01010601783746581c87e18a088630c5bd2880143702e4d20b718c0085c81e03e2e60052aebc5900f2183d00581e15c028020ae14b4af0436c208da0c60fc189f50c6040201f31736e47e0e01f03900f0b2008010540afb9aeaaa816403c088b70160785700a01e2b852d2bef4b11b23606b8078070001481587cafbdc7a83585e0d51a80721483c022004316f4a2a0505b00e2286400f01a05c02c318af1cae2a3216e044d30c001402c5e8390f42f6bab8cb15f41a42304580102b182078000b9a814b004344680cf19c0f418c668200582a0cb14a8705900f0222dc0581e15c0281b0ae14b4bdbd15ef64088b71660285700a0722bad2b6f4a0228470ec0f81b3e609032836848bdbd6e781805e0659960723286282218c316f4a1e0505b8111981140f0ba17a0d9f30bd1cae694816403c070b60160785700a1742b852d0dae85b8112f00740503905004011028aeadc5b60d81d80a8c90da1c06386d19231db9e2af0cc90b918e07c6306d172078640b97814c33617630c618b61921b0618b603e30eaf0ec6d00f0c0174108640b60700f859838c336b43a07c32c3b1921941b43c0c60da1e123171ee5f38153302ec380b0156324360ab20c76ac303e0386003603c3201b0ba07c0dae6b8e0d85b0ba01e2bc5b01f1682cc050b4c338aeae15ef64070b61660405700a0162badeb6dee8a600e2442bc080df16e2cc050b704ad31ae15e03c0d85e0160285682e1702b6dee868841482701c0945c0de0b80641705c1a210c0b))))))
(.node 896 (.node 736 (.node 672 (.node 640 (.leaf 0x15ef64070b608c028570ba0162badcf6d2d05900f03607c0580a15c028140aeadb4391a15e4f80d81f166028570370502bad0e8683cbc0340e8710140c50ee324c9877391a3acf1707286903f0503246788e1a033c683f3e280f80e39402c1b82801e2e84700faebecf3615e4f8070b7166028570371682bad0eae8a057bd916a07c59bda15c0285e8ae1aadae3903c3005d04217a2e81c0c51660e2b8e6d0e80b00e17c2bc0f0bf0342cded01a22ad1bae03e06c601780142f41c82818a0e6bab8e1dc6704706e3382503719c3441b8ce498fbace124340653eb7ce344673e619633a3d2739b85a0462f00741b82e0504f861828bace21b707e2341b8411964f84208b08c21339badcf4e419208e2483c04a11ef9c6888f0273cece16c0dc078b406e02c5d03705c2eabb3ab4a1f58c711a1b1f30cb0dc1904586eceb9842203a0dc5b0af27c30c5b8460142dca212dab8423e708c338c9837092f789f0493acf28ce19c32c689c21a0f783e88c27e1f73e2b3a3c0e8370482e89f02216c0dc058b628ce14b419c1ec1b83f27e0dc670cb08c33b3a3ed210e20d27ce3386499319e341ef0cf77cf497d16e1185d81d06e2d01413e0440a2b926e2d8e10793806f84613f0c20204408f7d3cce031740dc078af06e02c5a0460142d2db3abab89410d24cfa40582a06801c150321aafa8c71b4499e90da0542a05402a1500aaa31ea2a0b113c3604e0078070002a8158c5afafc7ab7ac4606c0ec0560a85802a1500731eaea2a08819a1b4440318a80540b0540c72a32a800)
(.leaf 0x2040dc740af27c2a0060461bc0680212a2b8bc0340e87e0140c504419420077391a3ad515e4f87010a166028570370082bad0e81068421f606e7d020037012008088843ad51a5603e06c601780142f41c82818a0e6bab8e0882107427c210628b30742141b83a3822ae841d47c8f81ee0be214653ef39835489de13107a1641c83d81b8040084f85401aae84a8003d8530c000b0082a86081e0c030efc6ab069f901d19e058303f010c0785f822ac1a3d1a2440dca30af03c1305a0460140692912bab80f80e03a2bc0502803402c0f01aaeae22ad03c3005d04217a2e81c3eb1660e2b8e6d04c5900f03607c0580a15c028140aeadb4390f15e4f80d81f1660285703715e2bad0e83c68419ea7e23b0143eb16000054022390f13ac2784d8f43ee15e0006a8ea7bc1dc3c6ab2fc0f80e03af94050280340b86a00faeae77c416c06cb491e06e0b8058af17806abafb12a85793e1c03d05980a15c038020aeb41304047dcf71ee3d37bcf785f8aa154312b2fc22b0ba1e62c0790550c10acfc02308408ac0c3d7aef88741681582a0273ef1bc022a342a110f11e03bc770613ef0640a0398acd0ae44222e8758a51481500382b3de0a42104eb01021f73dc7b8f4def3de17e2a8550c4acbf08a83a8fb4e93ec1a8730620bc1782b1df1136a87a1421c83901b80400801054004ae4da8a87d60746381f0c0f985c81e0c82e52469b86857bd901c2d82301e15c2e8058ae1a3d1ab40d8074698160c822c1101e17e089b868f4680583703a2bc050600341180f01a0f44b9ae))
(.node 704 (.leaf 0x1cc4c06d1100a82a0150631502c6a262a0a90b21433484904063064044318a898bf2a3115ef64070b61660285700a0162badeb6d2e85780f0361780580a15a0b85c0adb4ba1a731a6059ef0be044f9c5f81027e2fdcedd22dc1f0361a42f89f86d0100406080848b726b715e03c0d85e0160405682e1702b6deeadc845f01b1740a4080c116e2e0050b708adb65c168044bc01d0140b8140100440a2eab5cedc0e80e02c2bc0802216e2cc080b728adbfae02e3585a0bb17e2e80d8c917606cf46ad31c5c0c60ec1e45c0c9118f9c3688c1a73c74817631c3b8d41762ec6185f11c30ed31e372c6487612c7103685f0ee1b445877c748cb2606c06c6b0b80142fc0d0b8192068dab46e305b0b40342ec5d00b1682ec5d8b4ae1badc30f2f783b03e7ce1b42413f0da12232fddc210309640809c2f85719622c438cbc377023d7be03c7710a094f785f00a0082bab2defc68783dc2a45d1ef0020102a825044acbfac013d8530b81610082a86081e00008afc680469eb9407c4760560ac1a0130610bfa84a4eae2784d89c3ee15e0006a8ea7bc1dc3c695afca43dc1b0f4def0520102a85404d56bfa8a82ac7f8a111c0b04f8268bc008159431002a85e91e7b8f4c058ea1782a8550c41aafbfa815e4f8070b608c378570370162b8312432e85793e1c03d02300a15c0dc020aeb48404043f87e81b8410d40dc4208b08c211593c68f4bc01d1a60583208b0440785f8224f1a3d1a15ef64070b608c378570ba0162b868f432d1f981510a5e04a03b0fe1904584fc4c38422)
(.leaf 0x8470c211931380bc4b06c040258beacbec4120420481981783c05e0800502f3c96be1c012090070b60780dc5f00a1742f8e8bc3ee8330b901c2dc1000a0380785d01c2f14babd0162e84800f1742381b0b40780d83eea28bc5a0cc0d00845d0b40d2f9839069babd2f6e01e1a0120421680f01787205e0bcd9a4f0806a09613a09c2f88e19622c1e8cbc3773d3d3846482389212e12847be71a223e75cf3b38e10710f62704613f11e0f06588f7d3cce3c7ce054e18bb0e0270558c90d82ac831e5b0cbf18a24cfa4300021620ac15098acaaa8c72e05850d14c1820ac000101be2feaadf1edcc3184260848320540c437c318aaab042a312a803c9310a1be0a80e80a0000c71edea0685781a036fa8058de15a2ec5c0ad0cb40c8d15e03c0d85e0163785682e1702b432eaddcc5c0c64508985c02904e21c018d7b773d5571a6059120be04421c5f81027e2fdcedd5edc7401b7c62e06f0a80182e1f50b7a8adabc60bc5e0630d305c2e03982210e1ceb4a31afd110eb44087843a0e0bc4fc4d057c6bfcdbf7a43a1e90e81502a0540de1502a2a032a0905780f036178058de15a0b8148ad0cba2497168044bc01d0140b8140100440a2eab65edd0e0162a42f811002010040608bf97b7a8b72e05850d14c1820ac000101be2fea2df1edc5f00e2442bc0801116e02c050b7bfae31ad28c06c850290140745a0b80202dcc6b40171faa18314fd014860154008158c62497b1a81b4499e90da0042a05402a1500aaa2c6a2a07401b1d06186f0a80182e02a024a8ada898)))
(.node 800 (.node 768 (.leaf 0x2206786d1100c62a01502c15031cab36a000048241c04281e03717c028020be3a2f041a0cc2e4070b70400280e01e016070bc506abc7a0fa1c83d8050040080685401abe1ca82a012090088b70780dc5f00a01e2f8e8bebef4330b90222dc1000a0380781b01c2f14bdbd3581ecd523206c148243e60040faf6f6a2e45b00e2286401b81a05c02c318afaebe2a3216e044d30c001402c5e8360f42f6f870c8f85b8110f61140f03617a0d9f30bd1cae3e48344680cf2300f418c668200c62a0c8f8a9881482701c0945c0de0b80f41705c0c8d0c2e17a10c1b88405c3782202108c11030b8312516bf63768ac0482e00e2b01302e5c0244021e40947804310e2b02d02e0f00b808f409cd161ba7ec8a81780800c2c05602f3c20036a1e63c4120661582182d9920140bc0daaf870048241c03d01e03717c028020be842f04040cc2e4700f40400280e01e008070bec410103809d04a0944703d07a0f41703d8dcb2e2e04e65c128251160f41e81905c0f72c98b82c218437ce7081702113a25c2509d2e2e498f08610cc907505c25c398907ce1ccb82e3d241282508610c1e82e05c0b81082e5c3d449d0302e85b0ba1820645b00a1742d89adc2ed01482701c0945c00a0b80641705cb721b40b06c2e8e180b1742400780a0c003c2ed124685e84306e1041700a0880ec23044b40b1a3d04a2d8218360320b8058ba12002cf6d9cc3ccb0240e20901e08c0780bc1e03c8a2f8f2f0841d0213e70e40bc10070138080bdb8beac4e02404c0901e0cb0780bc1e03c8f2f842f)
(.leaf 0x1707a9251f40501945800009433c683f55587816549033825002090345ef0c0d55656bf48cf71ee3d37bc3445f8aa1543095afefea00f80e03af941b8280340b86a00faebe77c4488fb5fdbec1a8fbc620bc178159df1312a87e0e01f03900f0af008010540af1caeaaa80cc2e4860f40400280e01e008070bc52bc107e0e01f0390050af008010540afbe1caaa80120900d81f0780dc5f00a0502f8e8bc683c330b903607c1000a0380785781c2f140f1a1707a9fd0ec0501b058000150088683c26b00f81b3942ec1b8280340a0e201aaebecf7703e0380ebe50140a00d02e1a803ef871df105b01b2d24780f02e0162bc5e01a1caec4aa3a8fb5213ec1a8730620bc1782b1df130aa8330b91c04281000a0380780201c2fb1041a16403c070b703e0785700a0162bac6d06abc5793e0222dc5980a15c0dc078aeb43aafbd012090088b70780dc5f00a06c2f8e8bef6f45b81134c3001b80b17a0d83d0bdaebe327c16403c7010a03e0785700a0082bac6d01068228470ec0f81b3e609032830848bdbdb97819c32d1e3f9194164628c60401e123158ee40482401c2dc1e03717c028058be3a2f1aaf0cc2e4088b70400280e01e01e070bc52bef47a0fa1c83d81b8040080685401aaebea82a2c46c8d815c01e01c000520560fabef71eacd60472327d41b0520101f815848bdbdab807d24b09323a0560a8638c905418b1eaea31d1c236406fe0158c916000815863ab80c7ab16e044d30c003c02c5e8360f42f472b8c9f0d123433cfdc3d06319a188318ab327c2acd))
(.node 832 (.leaf 0x3b831c3a06c2f21cc3b8641161ba7ae610885793e03607c5980a15c0dc140aeb43a1a1a2f00d03a1c40503143b8c93261dce468eac05c1ca1a40fc140c919e1b0258cf1a1ab0090d808ce825419222c3b8eb4122c1df3e1300330b903607c1000a0380781401c2f141a0f16403c0d81f0160785700a15e2b852d03c680f80e03af940f0280340b86a00f1cae77c415e4f8070b708c028570370162bad2106abc048242183d01e03717c028020be842faf0415e4f8860f408c028570370082bad212bc105780f036178058de15a0b85c0ad0cbab72105209c070251700282e01905c172dc84682c7401b7b60a46f0a80182e00f0b7a8ad4a5c7dcf70689747bcf785f8aa27e112b2ff3958f614c4a402c020aa182078300c3bf1a561a37a5611bbf827e148040520d427b3959593d2801d25a07c30052172078320b9561a4f1a7aef89f13fd1582b0683ef7de33aa3413b10f11e049c770613ef0640a04a056d0aec4c303e0dc0e8af0140a00d04603c06ab9130eb81482701c0945c0de0b80641705c0c21b70b17a10c1b84105c0282203b08c112dc2c68f47400e7b62f46f0a80180b80f0b7a85c4a4405209c070251700782e01905c1706884682df901d0ee07c303fc172078300c3ac1a491a17a10c1b84105c0782203b08c110682c68f49101b28c0a40f04c1682e00501a4aadae5c3c4780ef1dc184fbc190280422b342b9130c0f80e03a2f4050280340b80f01aae5cc34403e0dc0e8af03c1800d04603c06b0d12e6b80482403607c1e03717c028578be3a2f0f1a)
(.node 864 (.leaf 0x1e1a1322621680f01782005e028d9a531887a1421c83900f004008010540041c30a8a81fc4786c3d303e0a8090aa1500c2aebea2a01f0361a42f89f86d0100402500848b7cfb7414f792f03e7ce8206713f2f21235efcd02057bd901c2d82301015c2e8058aeb73db7b417c0dc910af0200445b8460142defd10c6b85781a036fa80580a15a2ec5c0adb7b41a8d05209c070251703782e03d05c1706a3430b85781a036fa8058de15a2ec5c0ad1ab40c8d2fe97063be40061b45c8610c80d3555f1ea92d0364942f89f8610100406080857b7aab7474628933e90c80a86382b0542631eaaa31c8819e1b4440318a805418c540c72acda82a4b0850cd21213418c190110c62ab36fca8c45f01b2440a40801116e2e0050b7bfad315c2040dc740af0202a0060461bc0680112a2b85e84306e104170de0880ec230441a0b0c3d204038740bd0202a00602e1bc0680172a110de8362a42f825002010040608bfcfb7a8b705209c070251700402e01905c172dc86dc2c5e84306e104170100880ec23044b70bb73d17c06c1b0290201285b8b80202dc22b6fd705f00e2442f40801116e0b8050b7bf5c314428c0dc850af0140745a0460202dcc51002b85e84306e210170de088084230440c2eb74915e4f8070b608c028570370162badd246ae85780f0361780581e15a0b85c0ad1aba1a2103e06c0e8290140a00d0b803c06abab70d705793e01c2d8230de15c0dc058ae0c49b7ba0120900d81f0780dc5f00a0502f8e8bc68680f81b3942ec1b8280340a0e201aaebecf22)
(.leaf 0x2fc30cd20b60d80085c8b603e30eb30eaed13e27a4f0650380621021b0100ac20c7cdb92649d87611005e2f00302c150034c736a8007e9622c0578590b600a00008838c30fb45603e0388d12003c2c80d00b0b003ee6b940c47e3e11f03d85b0b20084f8540b4b950aa004e83d0eb95a0302a8000040940f1042ab034bba744e4fd048804154000158200ab90da87dc411ee0ec094f785f8061540c6b03422a1ff12724cf581580618e0ac150cd0da8a8b02644c07611005e2f003063150035318aa8a88026c4d45f8308001aaff0010c7b978a8b93242e46381f18cff05c81e1642e5e052e469f41a42304580102b1822d8000b9a8b9b0041fa468a51481642d8280ea0a4142e4681021343ff334998648630c4324160a862632a1c3ba2e461944040324638a003c2e58ee470c05900f01c2d80581e15c028058ae14b41ab416c06c9211e03c280058af17806ae6b8c2a9231047b83b0250d117e0185504c560dbfa803e0380e92006e0a00d00b1a803ebaf9dcc5221ff7f6fb06a3ef1882f05e0567731c4aa22c6c89d15c174010020520561a6eaf436adff12c24c8e81580618e324150620daba8c72644c07611005e2f003063150034c4caa8a80482401c2d81e03717c028058be3a2f1ab40cc2e4070b70400280e01e016070bc52d2bc5e9047b83b0058ea178018550311ab4bfa8250434933e90160181a0070540cad2bea31c7e0fa1f03d8050af008068540b4be1caa2a0162e84800f1742381b0b40300d83ee904285a0cc0d00845d0b40d2f9848869babd0ab9)))))
(.node 1056 (.node 960 (.node 928 (.leaf 0x1b4390eb0e90002a0540a809400ea0115834e3a60524a40460881a0130e60a87d3c84312545907c0f606e2c80213e1502d09212a800e728e284470e613e09a2f002056843100aa1707286903f0503246788e09633c683ec1045793e01c2dc5980a15c0dc058aeb43ab4af108a30231bc3260dc2480327c124eac2bc24fa977514388258030002a85407db04109ac2340dc8c11627c01c1200e000092bc26c010ba1d62945205400e0acf782908409ac040816c0dc8a11206e068170460582beba10aab92ba8827ca190484619c3281b80984c0ae4d474628790f50c80a86180102c1731eaab0152c2143346084d063064044160aacdbf2aae17c06c078290200445b8b80142defeb6b971f71761a25d00b3de17e2a89f844ac05ce562e42e92900b0482a81200a0c003c16d15868b61477c45a8160ac0b402c610052aaed0ae2a803c790b61be0a80e80a02c2bb1edeb2d1ef80f1dc4280b3de17c028020aeacb4bf1a204039ed8bd0202a00602e03c2d001712910128b60860d80c82e0162e84800b5cb6440f2103ec9310a0940080c0370000c6b15aa0687f1581b03b00882a024148540ae1a56a8a82fca109323a0c00085886d05418ab356a31c782822a47d1ef002010148250c0acceac561b4499e90da0542a05402a1500aaa31ea2b0210742eea003900a1221c0550202f6e04ac0d81d93f0c90da1c06386d0d831db9e2b30cc90b918e07c6306d172078590b97814c30f16403c070b60160785700a1742b852d03ee8710dc1cefa0550a81500081586a04ac0dab)
(.leaf 0x1c63994f2ac1502a854080006008143159ac840fb1e42d8250020300dc0b0aeac56acba3f89241b8ce0060dc24bde06e33959aeeb38b62717c4aa8160ac0b40b9f78052a304ec41fc10cdc07505c200398907ce1cc302dad25520d0194fadf3bde19cf98658ce6b49ce6e550a98e32a408824044be77bc1af11cd2738951643185301b8af0084f860828baceaab72040ddf192a27c2a0120370c82e80126ac10a603701e2bc9f0df16e118050b70484aeae7d249c790f50560a86180102c0c2c6a2b015f42a22b6038400010960640603da826050b7dc5d9ee3d302cf785f8aa154312b01422a1398fe3ae7ec060aa10024025873050ba8494d0a80cd26619218c313ea0582a188d0a970b61477c45a4160ac0b40b8610052a5cd0441b4549e90e80042a0540c1150002a022a090ba29e2c07f0550c10ac00c1b84908a824492e0a714d29809600c2bbe67e033aa12525b8951642f85301b8600084f86f8042449b1b707e2341b8417e04f84208b08c21125badcf5f6bf37e6a1c610c2180344650a8d044c09e1d00dc741201bc2a0060460a8092a302a0c46723d52c2106504607e1cc1b849c09e318428c0dc850af06e0745a0460202dcc61002b85793e01c2dc5980a15c0dc5d0aeb43abaaf108f9c230ce3260dc24bde27c124eb3ebf38670cb506a50683de0fa09c2987dcf8acea832c0913a0f407809c0c00a0000f228bea0109b0377b62e89f0aa0480dc0f8b6afceabb416e1189a11a06e02c5793e00e2beb924c890de0d906e5d0298370122a0088cecea8b456))
(.node 992 (.leaf 0x1401184b83b06e1782193f11410c62fdda14438150182ec3802201a3245d80d2076d6c732630c5885e2f06485881f0be2c6170f0e41f520218cb2064bea04c15c43026c7c38c170521d80d8c92f20281a86d1760d6dde06b0c5d8c31862d85d8c91862d80f8c31ac3c7b407c32c3b1921945e43c0c60da1e33b14d6e40581b0682ec050670342ec6481aba3515c302c0e06717803c1201c9797d60e48a493b0df58c318e07c36179172078640b992c7c3362f22e4618b67d61b0618b603e30d3b0ec6d02f9ca070fac3201e1241b0bc892c71a39b9512338cc17919c0483f3eb0d813a68e5ab0cb72b61682ec0000e01a3245d81b011ab4c721406d5b0b80140100d0b819206abab436308401a31cf900b0020300a4300adacb4acaa170809592c01760a45808015030ed31ea9ac6d9d71ca3a05400115012c54002aa6b050c2042d1f18b87b22a0060bb7d42d00036ac98c320c260af9f5054130838160aaab262a304741d95e1c40da2003b86d1161df1d21ac995119701c0944584b07a0641703d6b260c0b574ae133027100838e288b0b81ac99dcc0f4a72b61682e0020c101a3241480d081a24b01703195a21c170324463e700423069cec121faab231436c148601542a01582624b0b1a83d8720732390042a05586d1001dec122a0989101b5602e00f04c1682e05c01a4aadadd71d006c741861bc2a0060bb0a8092a2b6a18864a41540ab85c0bb0ec820648b0add76234210068c73e40940080c0290c02b6b2deb354781762a45d00b0020102a825044ac05ac56)
(.node 1024 (.leaf 0x15e4f8088b71660285703706c2bad0eaf6f44a81018e2801b3e60300dc2f018bdbd6e4318011c230be06c0dc5f93e27e2fef6f50edc5b8111982540f0ba17a0d9f30bd1cae69181780400d81f06c4f85f0370502faf6f6dc3c6004706e2f81b03717e4f8070bfbdbd0fb716e044238bc06e0d85e83627c2f6bafafef8600470700f81b13e19c328bc8cebdbdb77816e044238c003c0d85e83627c2f472baff385d81d1862dc141781862d80f8c3b70fb1bd1742e81700b01c2d85d00a0ce2e83edef4682f0471220600f85f1204f80c890b1bdd1b71280d00d8c90ce4f80a8c9176056f46adf1c0f83703a2e81b82801e0385b00fbebfc3ba388318e10717d41c0460860da231dc983461642c40480382b88602e3585d01726d1182f17631c6185f0da2ec6386403c31c34608a480f8b43942ec5d0640342ec3601a182f92c710e708060bb0e00880686d17603482335b1c5900f03607c0f81e15c028140aec7b4391a16403c070b603e0785700a1742bb1ed0dae9ec8b71905e00c8d605c2ee0082ed1b72fc317630c6381f1762ec6181e19030edf1f0ce4bc8b91862da008bb1862d80f8c32fc3c7b403c3005d0421902d81c0c51660e30ce6d0e80c01b16e2ec9f01916e2ec5d8b790152ec301c3205a1791ac2e817c011760bc5cb86b0c0f81b1805e00f0c80720a062839c3ae38770d825c0a86d0bc1c03b08a1921d9b90c35d81d8390ea64c9f88a10a5e0c908543b776b117631c63bea1922ec638c97d431c35d9dc98368b1404b18c90c918617c2b8c376b126d1)
(.leaf 0x1401184b9ea06e1a433bd901219efafc8c005b81108e3000f03617a0d89f0bd1cae7cce01606c1a0bb0140a00d0bb19206ae8d71f0d1d92c18e324158c918e324648c7c7abc7c7176b5063bea0c83246386d19231eae8b1f3d1d0c724c8e86482a18e32415062c7c7a8c77d4ad101bf81923245800205631f1f3f1ead6929433e4444e8620562a0310abc9b0cd2b32a0503b8c91201b4588c90d82c6886b3f1d190c33482dc360021720780f8b9cfc7abaf16403c860f403e0785700a0082bb1ed2bc108501b56c2ec050000342ec6481a1835abc32229493c1941501884086c04033caeaf36e45d8c31862c86486c18e07c0f0c7abc3b9ae1cc5846d1021822a000010150062a2dea031e91801b85f8540a81581b0010aba80ca8b1800b41671e01941646101c0642a121f18ca134a687fe9a4190c90c6188648a8632862637d06908c1160040ac6081e0002e6a2c6c0111d07624c8e86482a18e1b415062c7cfa8c37d630c6381f0d81b45c81e1642e73f1f0c69f41a42304581502b1822d8000b9a8c3b0041fa468a51481642d8280ea0a41430c681021f50770ecfac368c919e1b0368cfc7b1c7b94d0a80cd26619218c310c90582a18b1ca870648c3186510368c918e2800f0c3c7b91c307e849893bf40040ac54000056326a2e71ea1343ff3349a0648630c4324318a862632a620521d80d8c92f20401a86d1760d6dde0330c5d8c31862d85d86c1862d80f8c30cc3b1b459806d65178020188500bb802030a0d58f0c5900f0222dc0f81e15c0281b0aeb1b4bdbd))))
(.node 1120 (.node 1088 (.leaf 0x7d630c6381f0d8ff05c81e1642e73f1ee43c5900f03607c0f81e15c028578aec7b40f1a01606c1a0bb0141900d0bb19206890d71f0df50775e0fac648c919e1b0368cfc7c762b903e0388d3e503c2c80d02e0b003ee6b943105daee18eab8349780ec290648b0b767b1345982e95800b7b22905b00a0500919edcd068648c718efa8648c918e324648c7b134c7cf1920d03b8c9050324638c90d831cd06b3f1c108c7162324bc020162190648b16923c7c73f2bb14217f0121906a8030da0d08c031ec4b781b2582ec080030182ec6481a0035b1c316403c070b703e0785700a0162bb1ed06abc602d6374a541b07e0f81485807cbdbd2aac5d4040c70a006c1480c03711c2faf6f6b10d45ae824efa05802b150008158692aacc7ab2fc27496ae611c008439c20c808eb10eae885b8110f62541b83617a0d9f30bdaebe3e1836c5e5102a00fc188648760c40a9f0fb3725722a05c4b81f307641c1904e8ac3e18c9b05bc4896e2da27e7082600a1200010ede88687e16437eb601b8640a24fc0104318bfb01817c0e00782927c4fc5b9790142deff3860d45900f0222dc0f81e15c028078aeb1b4afbd16e044d30c001402c5e8360f42f6bab8c8f822ad6406fd81b3e601014800818bdbdb9a835811ca90be06c1480413e1822fef6f6a2dc5b8110f61141b83617a0d9f30bdaebe3e4816e044238c00140d85e8361942f6f87121f05e0100362801b13e17c0dc348bebdbdb76718011c230be06c0dc5f93e7b22fef6f59edc5b81108e2f01b83617a0d89f0bdaebe7cbe)
(.leaf 0x3c2441b00e0be0d81b8150720dc66433acc5b8462f00741b8390504f811028aecec5b67b22d80b0b40381745d00a06c2eacd6f3af45f80f27e2dc0b3de17c2e81b0becf0ecebd19c11c1b8ce06c0dc670d108c33b3af6d338e20227ce2fc6499319e059ef0cf77c349be16e0b8238941740d85e8671a22f6faeb38645c02118c34c2f0831aef9df38d71b4384ce12632def03d194f9c3e88c27e1f50e2b396c24bde3826f5f393e19c344448ce84ce648519c0d8688ce27e3446704719433b396e14f85004604224c0f05e086329f3843c392d77d07e31868849106118423e727c2133b5e43381e84906c1984613f0b61f02385b7d3cce1c37a344fd8851a2224428ca3242173b396dc01f82208c339f30370921689f049ce18283f16e208bc2030701685d8b00442ec61f0fd580e8370482e89f02216c0dc058b6283f14b4092bf81b83f0440dc670cb08c338fd5ad2104a93e0442dc68be60300e02d018bdce49bb18eb897e1be0ec0883281211015aed33380cd60472327d41b0520101f815848bdbdab2a5f06c063a3b0563246382b19218eacab1f1cd60475ec0f81b052090329fe0cebdbdac78516ba093bf41600ac540020560a0aab31eb0bf07631c325fe0021621b436035ac78acc35c8bc1711dc7cc1d90706d13a2b0f923271d7a22b406fe0158c916000815863c7acc7ab5a49e93c19413a1884086c0402b3271f36e45d0ba03402c0701f174028140ba0fb7341a1f85917910206e0a0023d915003efafec0905f0381740a49f3d916e5e4050b7bfce2435))
(.node 1152 (.leaf 0x7e3481b8ce2f04f82484a08c127384adf39801dd2f030d0784f19208c1106d02453fb716c0dc078b406e02c5d03705c2eab8feb4a0348d11a42f8231780244f825012b7ce49b603a0dc5b0af27c30c5b8460142dca126dab8670471a23381b0d119c328650cece4248c5124f786583c7ce3283e13e04c1f109271430670cb08c2106504b07e3186883f48c55e497f20504301e04c3185c86502c2e71431246c2d99208e2481f836084f9c650425c73ce7c10a344e38ce1a2104240ca09612217381cfc1e01b0282ec9f0260180a03280c7c19b9c31082189f0ce18c3442481606e124fee462fc6703606e3389f83719c11c1b8ceceb7bace17a0e4653eb01611c60178196302dc6f39b85f0ba06c2f41213f16e02c238b713bacec07d631c4686c2f032c370641161bb030e10885d00a05c02c5b0ba1740dc338ba0ebdbd1a1800e41b83f06c0dc6708308c33af46c6a104a03427e078338d103217c1b019bd1ace370d23444881408c17c4813e02a2406a10dd905b8110143000f0b617a0d81b8bdc31cbace15e4f8088b708c028570370722bad33af4a0be1fb16c1084481c0b66480505b6485ba9210a32df383d1946483808c0941c214fa496c5a0460f62540503617a345f30bdba92ce1819c0d89f0ce0943446704707033a496c61f01e84906c1984604a0b61f02385b703cce1c15e4f8070b708c028570371682bad33ae8a06703608c3381b03719c0e49f0cece37283f01c19433bd902a0e45981c0ba2ccdd90fee82481606e3382e83719c0d8230ce3fbab4ce)
(.node 1184 (.leaf 0x1760741a8a00501946181e0bc30c68686d0c341ca08c0fc1401e124238650921a0f438a03e038e500b06e0a0078ba11c03ebafa48d8330b903607c1000a0380781401c2f141a1a1760740e0b70501946181e16c30c68683af4148340220781401e0381941b01c1a1abd1b03e06c1a0bb03c0a00d0280ca06872b8730c5d81d18e07c32178186078320c31b1a6e1a03e0dc0e8af03c1900d04603c06b0d130eb85d834044078140c91861940b0c31a1acf0e03e06c1a0bb06e0a00d0280ca06abafb0f0c6707b1a21f41b04619c32c9f0cece42123d12cf78460857ce32c428d10822150b38f5205f00e06c2e89f04a16c2d01c8b6123dceb345a71c9492c0822d00384b06a01cf522cd782d9920f62581f836084f9c658425c3bce8515e4f8070b608c028570370162badf3ad2e84813e02a07c688910300dc320185e491b0f19c0d81b8be02c0dc5f81001c2fd246c3edc3405d1a22f8320470260909f8131b0fceb71742d05d00a01c0905d0290162e83ededc6c5f01b1682ec0800e16e0a0148b7bf1cbac315e4f8070b608c040570370162badf3adee86706706e1241c83707e1741b83fceb3bace7b217c0b03706a1740509106c02acd7b386c5a0462f00741b82e0504f811028bace73b719c0d81b8ce06c4f86704708c33b386edf385d1290cef645a0391660d42e8b3b6073f0a06e0541b0681220d80d86408e06c2863384c0e83702c2bc9f02216e118080b728cebfae19c5e01b84909e0dc1f82206e0fd25b6eb38618170b41a44382216e118bc0b76dcece12)
(.leaf 0x619001f13fd1262b0683ef7de159c32b4311853e25247b8560881a0fbce604801d084c427a38c7cbd20022bc550a815004c3aa016a0731771b4388258a80002a854070a809a8ac1caf486cbd215014c540a815000416a026b184306346c106489f0c43ac620a877cf7bc07dafcdf9c00188308600ca1942a1ef0303085793e1c03d02300a15c038020aeb4090404800fb4ff3ec194328610bc1782b3030936a81f8d208c339f3037092f789f049ce48afbf19cf71ee3d31a2f785f8aa15430922fefeb08d0372304589f00704803800024afbfb0042e8758a51481540382b3de0a4212feb010201f0d11a4339ef3e6090345ef04849ce49ce16c0dc8a11206e068170460582beb924aab8670d127ca19ef04619c3281b8bf49ceae4d800fb4ff3ec194328610bc1782b33b0936a85f81a27e3f40b3de17c2bc1b0becf0ece0519cc081b9bc06c0dc6705308c33b3816d0246713f06e339ef13e19c0e41b8ce49beb63f03d009319fe17a0e43d0c2136016f9ecff005d03701e2bc1b80b168118050b4b63faeae7a6f5debbee1502a8563de7bc32826b2b2fc3e81d03607c3013e03207814019491a0c1a15e4f8070b608c078570370162b869246ae85d81d06a07c14065186078320c30c1a1b1a0160dc0e8af0141800d04603c0683d1066b81481d03607c320100380781401c1b1ab71a1760741a81f0500a46181e0c830edc686c680f81b03a0a40f0640342e00f01ac3ad1c5c16403c0d81f0160785700a0502b852d068685793e03607c2300a15c0dc140aeb4841a0f)))))))
(.node 1824 (.node 1504 (.node 1344 (.node 1280 (.node 1248 (.leaf 0x7d8f4d868e7178240550a809412312a92404810371d02bc9f0a80181186f01a0049a8ae19c5949f0ce0941186713f06e3392406bb38a680e06c2f42593f16e02c238b70119cec02e8a78b01fc1543042b00308c12422a03124733031b4390258a800014854008a849a8ac1b6f48a98e915000c540a8094006a2a12435eb9817b6028540a81821840f819a8ac0d1b800b3df6b16194328610331782a3027b0841342a0596770bc8330c41904a0ac9eb910c31d00dc740af1bc2a0060461bc032a302a2b8ba1d62c0918550c10acf781b88408ac24ce7dc3446503e7bcf78670d17cc302b33b3920951642f85301b8600084f86f80424ceb1b707e3481b8ce7cc4f824bde08c1273922df38670ca52c0fc6884619cf981b8cec0ce314907ca0c691bc1a2f98240537bc1233afd2424a30372142bc1b81d168118080b7314900ae7a700debb121542a8563fc09632afeb2a125ebbe27c4fb4560ac1a0fbc610bfa8d0d04419c0d81b8ce0940dc6704706e3392436eb385e839194fac0f8471805e0658c00d1bce6e6202f80b0bd1781740d81f08e03708433b006704706e3381b03719c344230cece68b4ce0747186503e12034424bde7cc125a14739205793e1c04282300a15c0dc020aeb4ce041a07ead01b9f47cc0dc04802022127392069585b91f08ec380503615e2a89f868be13ce0119cc089f1bc27e1186708806e33b3806ba11239651a23389fbde19c344688ce515648ce48c344688ce7bc344670d11a23395b3b3afcde8d149033868802090345ef0ce48ce56bf)
(.leaf 0x1760d01101e0503246186502c30c686b3c6c5f80f27e2dc0b3de17c0bc1b0becf1bce6830ccb1953280bc0bc4d03d1201486d0da1440f03501e1a0328160361900501bc3c3be130d07a96bb26050078098800a607068690c097c8345787e014080044194040771a1a02d5648a29121740a60f4048a827e3390c0945586c4043acfb8040a8158f79ef07b02d556ce03e06ce50bb03c0a00d02838806872ba48887e16437e7f40f0640a232801043c3921370644b091ea89388329040ce12600a4889c328751f2800ff42f8ce194fbdf78d52277cac41707a8f5bf60501945802a00230c68683aa11c9ca2a40fc1402a19e1b0258921a1aa80903e06c1a0bb06e0a00d0280be06abafb0ddc0f81b0682e0050280340a06481abe1c77cf16403c0d81f0160785700a0502b852d0683c5793e03607c2300a15c0dc578aeb4840f1a03e06ce50bb03c0a00d02838806872bb3ddc5d81d06a28014065186078640c31a1a0e430520d00881e0500780e06506c07068690c380f81b0682ec0f0280340a02f81a1cae1c771400459009303c3202183610e10f0c714b385f0ba06c2f40793f16e02c238b7bfbacec016e02c238c01740d85e8471a22f6fad33b38673dc1a25d0688d117e2a89f83fcebfce5637a3454d83e1a2148240d17f833b3b3959206716550653c9f8d117e1f8440bfce564858550c716031a1802f044a0900415b132aa8212d8d206e339fe037092f782304956481ace378a4868b18110f78208a527e02521633adc5793e01c2d8230de15c0dc058ae1ace0cba))
(.node 1312 (.leaf 0x174028058bd16c2e85a04608e2d03af6f7000f03501e4ac3281601c2c85d00ec3c3be051f83e99a9fd03c2c8288360042f70c701520600d11940f8238d119c345f30cebdc0ce0815e4f8088b708c0285703701e2bad33abebc1fab508c6f1f303709200c9f049ce08af4916ece0238c01740d85e93f1a22f6f8173b381f0d11a500068be609032868008cece49c2014cd8059251902e81c20808e014390ef7010f0395120fc1b20819c19c68848430ec0491803446503e08e344670d17cc33af70339207eb342ca7f0578360a000c688bdbe52ce4936289124a4710e00c2b8d17bc3014b3927381fb321a295c218d110882468849ce7bcece15e4f8070b708c028570370162bad3386abd740f055aa2c6a8aa0041c001810bf4f56ac2f00753f01f0c81c06181e0c030d3c6ab068fe1530840f00187e0e212c4e07c56ac580c6600740d81f0c012c0c81e050072b0683069f981519c5e04a0c00fe191f584fc4c3cac34781b94407d7d68244906027c2b32b0c20640f81b03a0a40f0600342e00f01ac3ad195c65c050a381e1382940e0650163056032dc6ca781b2582ec9f0030180a03280c081919c303c0d41c8bb0ca02c0d8642f006c670f030c0f80e03a2bc0502803402c0f01aaeaec3ad464074c701f0c01485c81e0c0065246ab069f901d06a07c30061172078320c3ac1a1b1a03e06c0e82903c1800d0b803c06b0eb6e5700f80e03a2f40f0640340b80f01ab95cc3440520740d81f0c80400e01e0500706c6830681e01b1ac2ec080b00180a03280c7c1cc1c3)
(.leaf 0x37af711b8ed1a2148040aa00630b3afd5ab0fe15306e33801837092f781b8ce56acbace5d03c19f28b1aa2a801070006042fd3eb2b078af7194fac01bde092ff0658c0acacce6e7e40746381f0c0ff05c81e0c830eb069b8695431c38ccf060090112825ef0acc4ca49ce4781b98a3eb7d6824490607cc2b32b0f3ae45c1ea56ac98140c9160200018c31a1acf02378a29418ed006f78048a80a62fb3c0b3ab06c4047aefb8040a8158f79ef07b02d5acce644b091ea89388341040ce12600b3c89f728de22b06e7d0298370120080883fceacb4561e0345240ce7bc008240d17bc302b3395afce3c005247b8498881a0fbce60ac7dca84c43ea5dd450e209600c000aa1501f6c02426b1f71651a2338253de19c344688c0d556cebf07e3481b8ce7f84f824bde08c1252522df386713f1a22f868bde17e03c9f8bf48beceb707c344690ce1a2f982413f7bc12302fd26fca60372442bc9f0df16e118050b7044931ae16c2d05d00a01c03c5d0290162eafadedc6d9d81b7c62ec080a80180a0328b7081c25c317c2e81b0bd7b24fc5b80b08e2defc973b00050350722ec3280b036190bc01b25c3c0c319c34468a861a2344670ca1a22ff39252134670364780f00b0ca0f804009808491b4d0c19ca5c688be1a2f785f80f27e2fd21373add6d8d61740280980f01c194058254d0cb71b1080f0688ce120344248160fc124fc42fdf0fa9ba5145483f0530542c05404dbf7c09c115e4f8070b608c028570370162badf386ae99d3db06c2f45413f01a07c238b709c1cec0)))
(.node 1408 (.node 1376 (.leaf 0x3e2e81a06916c1800d02e19206b0c28565c829983766505e02e1461b0630a30ab597b11921d8618a11922ec6188f14030c565f1e08c90b112c1b06308f0dc324c986e97b182c7142258bc02711e2804119304620b0dba50645d8c31862dc5d8c91860785b8c31ac722691762c0618251702ec118d616c08ed08b0c28120681903445b8d61662445e0b322690ab502c06c6b0bb03c2fc0d0bb1920688ab46f0c5b8460d02400f0b70d24fc48869c313b31404a3205d1051ac2d8050bc05c0288ecc6a8c5d8c318e07c5d8bb186078320c3b4c7c70f0ca08c070b70da0780e0171740731d203ef43cbde046339f386d0904fc0b8488cbf1cbf03e0382e8ba03c190078ba04803f0c704ee80b8d61682ec5f8ba0363245c01b3d1ab4221701dc1187d1763246786002e33c6b0c88545d8cf0eebf45c0bb04633830023b4228d5202c06cde97802e3381c8bb0e00e488554b1c1b01b1ac2e0050bf0342ec6481a36ad1bcf16c2d00d0bb17402c5a0b81762d2b86eb48c3e8340363243001702a3245d815cf1a39c3448339a032e19c15c653eb14a1488ce408705d88c18e1b5f506c0ec22864876b58db17610a11c3a83c02c2282013e0e210236f5d830648c7186284648c918617c500c3b176c7820da0504b1c40e217c3b8c91161ddd8320899f50221182145dbea11a0584508d14c3764032831c588c90d8318588c91922c68dd9bb0c1e0370281a49f0710180446480c40bf7712142258bc0270be2804108b04620b0dde50f4671587b87b09f8d117e1486a89ece56bf4f)
(.leaf 0x29cad85a0bb008304068c90520342068931c5c0770ecfac5d8c919e1b0368cf1ac7c7b17ea62cc53f40521805502a056318931ec6a11d0c724c8e83682a18e32415062c7b1a8c724406d580b803c1305a0bb1760692ab6b73c648765403245d8bb18e1b4648c7adcf62c77d680c63a3b0d81b45882b1922c73ec31f1d342a03349a0648630c4324318a862c72a6217630d010f41762ec6181e00030ed31ec010328231f42dc3681e03805c0781cc74804bd16c2d00d0bb17402c5a0bb1702d2b86eb4885d876186194648bb18e1b40f0c71b8c221c688045342cc03c2781401a0c401088718f51fa1aa24efd01502b150008158c9a8cfc7a84d0a80cd26819218c313ea0c62a188d0aa608819a1b4440318a805418c540c72a98a82a1800d81b8be27e4f85f8100222fef6dc32dc348361a42f8088c9024040608120cb726b715e0680dbea016040568bb1702b6ded2de345f01b1740a4080c116e2e0050b712adb65c1800d81b8be27e0dc5f8100222fef6dc6adc5e83608c2f80881e1780409f8bc1ab7bdb717c0dc1b0af0204fc5b8460202def112feb86703608c2f89f81717e0409f8bf48b7bdb717c06c1b0290204fc5b8b80202defeb6fd705781a0363240581e15a2ec5d8ad1ab41ac715e0680d8c9016028568bb1762b6d2d06b0c2f85d08c2f83201e0260909f813c70f69b71740285a00b1740905d0370502e83ef6dc684801a02afa89f8910282edf501469b7b58d176074110b70502ec6181e02c30edc6a36f40583703a2f41b8280340440f01ababfc3bc))
(.node 1440 (.leaf 0x104d51592ec1381945802a15830d5032a9a87f0364902f80882a024040250bc0cb76ab767ef60d81b11580ac01087056352a9ab1d5d528364482f82508717e0409f8bf6ab757b729e0dc9606927c00c060111920304afdb849718d23ba12064a0f12c1281186a6e12c9bf5403ad1021e0461882f13f13415f26ff36fc5f03706c2bc0804a16e118080b71244bfae3580d8a90be27e148040100942fef6deb2dd898361a42f82506d01004025012acb7cfb717c0381b0bd0204fc5b82e0202defd7021105f03706c2bc0804a16e118080b70844bfae17a0d8230be0220785e01027e2f032def6dc2e8370302f49f0710180440f00c60bfc3bc03e0380e8ba03c190078ba03e03f0c731ee85781a036324058de15a2ec5d8ad0cb4b7c717630c6381f1762ec6181e0bc30ed31f1ce45c0774d8fac5d82919e1b1fe0cfb7c7d5b17d4cc901b520bc1b013a0f0562c31ce6c5507401b7c62e06f0a80182edf50b7a8adab2619231d011001762ec618b200031eb70c9aa80f80e61e3f80f0b203402c15039c31caa127e431c638c97f81b4588c919231f56c71f1d1d92c18ef90158c9186194320c7b154c7aa19262863a3b0c83246382b1921db1eab1f1da834e33e4440020e0562a0310b126aacd2b698d29103ff0d618836a0f0c42a8adbb37245781a036fa8058de15a2ec148ad0cb424b01ec6c86d0e401e2a00005215004812f6a2b1eb9811cc8e4540a81561b41506ea8aca8cf4d2689ffb480c4324318c41922a18f5188d0ffa8968c0f84d0c41804fcbc8acd4bf3408)
(.node 1472 (.leaf 0x2f22e4618b67d61b0618b603e30dfb0ec6d0688ce3865e4670950fcfac3607e463996c3210068c73e402c0080c0290c02b6b2d2b3545c202450fd85d8291600a801822b4c7d5a82fe49c63a3b0061b45882b19218f56a31f1d7aab41b0bb03682a1600085601cc748a86a37a0d9240be27e008040100942fd22ddaadd9fbd83606c45602b00421c158d4a86ac757574d29103ff10083836a0f0c42a099df3725718d23ba12036a0f12c1281186a7708c9bf3d8720732390042a05586d0541dec122a33d1da5c18ef90158c918618432034c757c7aa1701dd5a2321763246786c00433c6b1ec2c46481d18e1903206c18e07c648c7c70fb13421406d5b0b80140100d0bb19206abab4373c648c70ee3245d8bb18e190360c7adc3cfc37d631d500c90d81b4588641922c73f0d8b1c5d00a03402c5d01f1740dc140ba0fbd341a03e0381a12a03c190078ba16403f0c730c105b8466723000b8ba17a4fc9f0bd1cbf04bf2de0dcd28bd27c00c0601103c06812fee6f05781a0363240580a15a2ec5d8adb7b41ac719207463a2e0c81b0638a019230f1c3ec58c5a0b36561745d0a00504f84e0040fbd630c192a8463bea192324638c919231ec58f1ec0ee8180442dc4e0c9186078120b9630cb0bd1f83e97935a03c1900200f15803f0c72c180f6b122585e45602b09c1c464863b060c7c37d408920b19192fa81300c41c2c31f0ddb503282301c2dc3681e03805c0581cc74839bd24811dab03c01683c4a93e138180e6f550305b84608e3000b80b17a4fc9f0bd1cbf12bf)
(.leaf 0x4e65c1282511608c1e81905c0f60899682c94aa527e16c518470b80fc1b05cb45ace4208610cc907505c0fc398907ce1cd682d09245b10506c4a40f00b16828c238b419943b5c05209c070251700282e03d05c172de36d0b85e84306e2101700a08808423044b42e1a490302e83200f01e31c0f8b40ba07df2e97cbc0509217a344340b408c3384a846ba222f7e138090130240ba32c1e02f0780f17cbe10bc211c308464c4a82f12c1b0100962f7e2fb108003c24a2c06c2301e02f0f80f0fad16e883408d6bc21c5c02f0401c011020b477a20d0ccb209f8b60f811c0e01701e0716e89f2e9ae00c036324110171ac2ec340d6a20dba2216c06c5d00a02e03c5d0681682e873587d18cb0240928b01e08c0780bc3e03c8a2f5ba20841d1af0870e40bc10070044080bdba8834332c827e2d83e04703805c1b01c5ba23eb46b80300d8c904405c6b0bb17035a8836d1dc5b01b01e1a00b8361682e0178b41cd63c20012090070b60780dc5f00a1742fa10bc3ee8330b901c2dc1000a0380785d01c2fb1babd17633c3b8eb1702ec118ce11c08ed08a37440b01b19c5e00b8ce0722ec3e8392215d1c71d63380913e19c2386887d17c3448ce4f4386717806e1242783707e0881b83f49c9bace18605c2d0690460885b8462f02df273b38480a8c92f030c1a04f19208c110c99d693fb716e5e4bc0c70701685d8c70442ec61f0fd7c2485806e0fc1103719c32c230ce3f5fb48418e1902c09c18e0882f85d19617eec7f38f00b03819c5e00f0ce0725e5f583922927ec3)))))
(.node 1664 (.node 1568 (.node 1536 (.leaf 0xcc2e4088b70400280e01e06c070bec6f6f45e0100362801b13e17c0dc348bebdbdb74316e044238bc03c0d85e83627c2f472bafef85d89718e1b4349780ec22864876b743b1760760e43a88b27e228429783242150edddaa4648c718ef68648c9186194590c3b176c3b538aa30e5a33324194678030da33ddaa6d6e45004612e0ec1b8690864fc45043bebf768504231c588c92f0080588c91922c5a5db1f0c3687518e714450c90ec228328767685c32732631ce83082f0228370c941e2a6171c9d887eaf3262444328a000e2a0310b5c327632b0e0da8128f50c00f40c8010160f63548b815240192b62e8380011820781200e52c705b40865d9f3b68016084090d509e274b81525b5b300b7e424c120d511c11c4386905b46dce2d851db212414a2b02d00b41e014087009145b10506c4a40f00b16828c238b41c94455c6a8459fc15a01e2c00000409407df2e95834d9325274920340040a412015846ba220d4e6c403c1302409432c1e02f0780f1583610bc7f9c908464c1582f12c1b0100960d4e2fb116c06c9118602e0d85a0b805e2e873593268993607ec8a81781200c0485600d4c9a036a0e00481282511c0f41e8be05c0f63744b82c9f01916c2e83e8be01c0785d00ed1c70bb408619df381505c0844e83409e274b82d27240d00b19224c5d0340d211c118690bb4c9ce04e2e4128b632608c0c81e0160660b1d6ad0218363241200583f07611df383b5ab442ce1744140592903c2e85a0a308e2d03a51a5706417820ab245001e12808c51894c782b45a)
(.leaf 0x15e4f8088b708c0285703701e2bad212bef45b8110f62540f03617a0d9f30bd1cae3e18176074638640505e06381f19231edc3ec4d05f01b0722e09f13f16e0a0bc0b7bfbe85b017080901bf61923245800005630eac8f1ea1ba2741c4368208001540a85402723b1a8a847431c932f51920a8638c905418ac4d2a33c6d2f6806fc8150a8158ff1fe05aa8cfacb932680d1123b2f06485882b1922c616c18b1d80b72440ffc2a06219218c310a82b62cdc94d0a8134a6819218c310c90c62a18b1f2589ffb6f368318318627d4084100acc962cdb916e044238c00140d85e8361942f6bab921f0bf0c724c8e9fe00216232415062acb1a8c715e4f87010a08c028570370082bad21010680482401c2dc1e03717c028058be842f1aaf0cc2e4088b70400280e01e01e070bec6bef4048241c04281e03717c028020be842f041a0cc2e4070b70400280e01e016070bec46abc048240222dc1e03717c028078be842fafbd2fc25c9686d11c0083788a1921dab10eac8c1d8390ea64c9f88a10a5e02088543b723b11f8590df9fd06e1902893f0d610c62fec214c98c7444324bc192162324648b1857662c315e4f8088b708c0285703706c2bad212f6f45b81108e2f00f03617a0d89f0bd1cae7cbe1ccdc0f3a981822a02b9787f8216a2deb2c46d8dc24efd05402b1500081582ba8acc7a82fc31c9323a7f8008588c905418ab2c6a30e002d059c78065059184070190a8487c63694d2db9ff9dd064324318201922b18da58b1c048240222dc1e03717c0281b0be842fbdbd))
(.node 1600 (.leaf 0x170084630d30bc20c6bbe710e35c6d0d07380f0350722e0328360361904181b1cc3ce2607e31868a6010634442086194107389b39319228a7bc5d029be70122a09f8ce4302ce561f8590df9fd03c190288ca00410f0e4899c05793e03607c2300a15c0dc140aeb4841a1a03e06c1a0bb06e0a00d0280be06abaf871dc5900f03607c0f81e15c028140aeb1b41a0f27a38d0c8db00219c550a80060983aa126a0de0d97b8f4c018d10122a05504c49a8bfac3fcfcd44400188824600ca1942a1ef033b080482403607c1e03717c028140be842f1a1a0cc2e40d81f0400280e01e050070bec468680f81b0682ec1b8280340a03281aaebe1cc3170084630d30bc20c6bbe77ce35c6d0dd738498397bc0fc1b3e719c19c688ce430ece490f2f78690d67ceff00413e094021d73926c8670d108c3386893e19c3449f0cece49b2bf1400441089303c178218367ce10f0c735f381f8c63401d0418ca114f9c48875ced7c2086760ddf116927c2b02d0461842c8233b43001d8390ea64c9f88a10a5e0c908543b776b9176074638fc0505e0618b616430edc3ee410c98c310c2dcbc1921722842d0b985c7cfbb1742e88b16101c2d85d00a0082e83edc10680581b0682ec050280342ec6481aba3535c3176075011540505e06381f05431edc3ea4d1fb12624efd0150031500a8008bba934b9ac4740d0c70c90500a8638c90d80d4d06ab31c0f83703a2e81b82801e0380f80fbebfc7ba0c8069500c903e3241a0281920d31ee98b1db70776f0fac6482c1241b0bc8ac62c75ab9)
(.node 1632 (.leaf 0x17a10c1b88405c0782202108c11068b869240f83703a2bc0f0640341180f01ac3441cae19c344230ce1a24f8670ca19433b39272314670361960f00b0ca0f80401307c491bc50c08a32d5a384194f983c0c60041e32314274dfc81410c078130c61721940b0b9c50cd31b1080f0688ce12034424816194124fc4339f0991645807f41b8bc0a2328358c84cceaa8b19c32c65bf91943286282618c31739f22ee41e01b0282ec080260180a03280c7c1cb9c3704219448ce18c820248161a234e2ee702fc330b903607c1000a0380781401c2fb11a0f16403c0d81f03e0785700a15e2bac6d03c68600391a20fc1b04619c20c688cebd1bc04103c0d41c8b80ca0d80d86410606c730d20980f81b3942ec1b8280340a0e201aaebe922219cf71ee3d31a23445f8aa15430b010422a13a3801b4390438aa0001485400841cea8ac1daf48d58db15400c540a800601c22a126b01f8c61a298041bde108218650414826ce4c8007fdf6bf3194328610c01802a339330b29f9c003e07b86003b194fbce60acc2ca84c437a594a90ce27e148240d17bc33b395ab339bf37c800ff4280c0194fbdf78ac4cd0cac40120900d81f0780dc5f00a15e2fa10bc3c685900f2183d00f81e15c028020aeb1b4af040cc2e4860f40400280e01e008070bec6bc100482403607c1e03717c028140be842f1a0f0cc2e40d81f0400280e01e15e070bec43c685900f03607c0f81e15c028140aeb1b41a1a0520d00881e0500780e06506c07068690c6c498397bc0fc1b3e719c20c688ce431bce41)
(.leaf 0x174028058bd16c2e85a04608e2d03af6f6f060039504e201b04619c20c290cebd1bbc75180f71418ed08e3445f8aa0a6136f6f33aa0762f67aec48290aa158ff025839bc75a84916e044050c003c2d85e83608c2f70c72d339919fe60e4cc653e614a2f02d0a8cec2490719ca09ee0ec1a23445f8521541333b3afea0de9652a43389f852090328270cece56a8c51cc6e8eb9fb09c2a0400c67bc22ea316b1246dbd75eec4c54003158f79fe05ba8ac49487e6cea001691783003f8551842a312ab2911f9c003e07f86003b194309048a8c4ca84c07dafcdf98ce184308600d11a22b3291302fc6703627c2f80b0d117e040070bf491bbeb7108219411bd18c344248160a412512e6fc200f03506c0a4328160361900801bb9c3081c03e0dc0e8af03c1800d04603c06b0d1066b80f80e03a2bc0f06403402c0f01ab9aec3ad15e0680dbea016378568bb1702b432d2de341482701c0945c00a0b80f41705cb78d1a2e05209c070251703782e03d05c1703236dcb85e84306e2101700a08808423044b72e1a493f854c6583c0063283884b04c1f15ab31430a781b2582ec9f0030180a03280c0819b9c3108218688ce18c3442481619412512e739f05781a036fa80581e15a2ec5c0ad1ab41a8d7a6f486e8db1542a8540a80062aafea2b2a0789ab1a26f001bde09200c68844aca8ce493ac605c300a15000c6086102c2e6a2b1246df6bf37e6338610c2180328688acd0c0c03f800b3cd0b16194328610331202a30278fc401482701c0945c01e0b80f41705c1a8d1a2e))))
(.node 1728 (.node 1696 (.leaf 0x7d408846085192fa8468160822371f0d70205b84608e3000f01617a4fc9f0bdc3bc08bf38ad51592ec0e21945802a15830dd832a9a8a78372581a49f0030180446480c08bf6e125eafe86c3d31920a8580a81501731ec2a2a0ba9b21b4390120a800014854008b0bda8ac4d0a80cd26819218c310c90c62a189d8a989849a27fed21070c90c6310648a876d4623415e4f8070b608c040570370162badd26dee81482701c0945c0100b80f41705cb78db72e17a10c1b88405c0402202108c112dcbadd245f01b06c0a40813f16e2e0080b7bcadbf5c7d62301a86d7e01843788a1921bf3dd2d5d8428470ea0f00b08a0804f83884074bd760c17631c63bea192324638c919231ed5db1ec0368180442dc388c9186078120c3760cb0bd5c00883a8851921cc468161141d18b0dbd01c812d5602ec0102d01a3245d8b52b6f34c70780dc0c0bd27c1c40601103c03102ff0ef06703606e2f80b13e17e040070bf491b24b71082181b8ce18c05c2481608c125e2e4e6fc5d0b4174028070241740a4058ba24b7b71b17c2e81b0bd01e4fc5b80b08e2def2eb3b00761527aef7c010aa158f79ef03909d3acbe19c0d89f0be02cf785f81001c2ff4c6efaddf713f1a22f9ef3de17e03c9f8bcacbeceb7718fcc690ce1845e0498d17bc2b16f0126fc5f80f27e2dc0b3de17c2e81b0becf0eceaf1740289511616c2e85d0370082e83af6bc105b80b08ee285d03617a1ec688afbeb4ce4d1800e4b203f06c0dc6708327c33af46c12101f8c60701e441837108f9cbc884ced73908)
(.leaf 0x6b80300d8c904405c6b0bb05235a8836eb0c5b01b2446180b8361682ec178ba1cd64c6219c0d8230ce27e4f86704727c33b396ecafc5d8c718ef68648bb186194590c30d76c3b510e054060bb0e0088068c917603481db5b0c7e9622c0578590b600a00008838b90fb4563788ac1b9f40060dc048020220fd26b2d158bf0c33482d9fe0021722d80f8c3acb9abb41740285a00b1740905d0370502e83ef430680f80e5982e80f06401e2e80f80fc31c62ba176074110b70503246181e02c30c306a36f45c0221182145d88311a0584508db7c36f40474074931540c80a86381f05418b1c3ea0d1fa18e5ef0181502b1581b1f80b7a834cf74192074110b70501b06181e02c30cd069d2f5912a02609a03605b41c324318a8cfc706620c8069500c903e3241a0281920d31ee98b0c761267a4368010a81500a854006b0b1a8a847431c932f51920a8638c910018ac4d2a234eb9fb3005e4400a809c2283606fa88dac7680a9a5103ff41e838648630c42a3198b3725342a04d2998648630c4fa8160a862c7c95c192074110b70503246181e02c30cd06a36f5f502211821436bea11a0582088dc7b95c0816e118238c003c0585e93f27c2f6e6f022fd1d98f18e324158c918e1b464834c7acc7c77e431c63be40d81b45c8650c831eb1db1ea9ffb96440e50160620c8010310acc95ccd2b17c06c1b0290201285b8b80202dc4ab6fd705793e01c2d8230de15c0dc058ae1a490cba17a10c1b88405c3782202108c11068b83124368180442dc388c91860780b0c3760c8dbd))
(.node 1760 (.leaf 0x5f230c9310a0da0a8618b70000b6d6e6a2986d35a1b85f8000a81581b00100ca8a6a8b1216d6c5e9780022dc5386d8020bae6b29b0df90c318e07c3606d172078640c3acc7c3392f22e4618b68021b0618b603e30e9b0ec6d00f0c0174108640b6070fac59838c339b4132dafb9653e61581882cbeb802298ad698f0cbc0c7172078bcbeb1863205b0c35ab9c33816403c0d81f03e0785700a0502bb1ed0e43c0f81b1805e00f0c80720a062839b9ae387712632def355194f9c3e82727e1f50e2b3804cb02444c3d01e0270300280003c8a2f010407e2406599611c3284503c11822a48d9c0f0de9652a43389f8520904fdef0cece01acce2bc6b8b29030004fc008a827e07004133834671047b83b09f8d117e0185504cce0dbfa8618981f13981182b06804c7de005c0f340c5fea4e7f6fb1f7bef1882f05e0ced031c4aa472728a903f0500a86788e096248683ea104731771b4388258a80002a854070a841a8ac0841d0bbb0c0e402848870154080bdb812ac3609702a1b42f0700ec228648766e43ab2304231c3a1c47cc1c8370640e01b9a46082c0f43e37c62ec550a8156324648d604ab0dc75f231c9323a192018638c9054188371ea31d3e29433e444380620562a0310ab20b0cd2b2649d87611005e2f003063150034c736a8a9f71047b83b0253de17e01855031ac0dbfa87fc49c933e90560186382b05433436a2a31c0482401c2d81e03717c028058be842f1ab40cc2e4070b70400280e01e016070bec6d2bc332c827e2d83e04703805c0781c5ba2bfba)
(.node 1792 (.leaf 0x17631c63be41922ec618650c831c35d9dea83408d2eec305c00a1221c055020b47704ab388864e12330c81c0678030da231deaaaee4648c711a7105d8b80ee17838077d6c3202719c594688ce0943446713f1a233924052339853e25247b8560881a0fbce604805d084c417631c63bea0da3246386419231eaee71f3d3e29433e444380620562a0310ab2027cd2b19c4788fbd30940dc5f8aa15430926cabea1879771b43889f0aa0002a854070b2bfa8ac1f2f486cbd215414c540a8150016bea026b079be27407f8560770b23084d8af07d03fc02ea458eb95a01e2a8000040940f2feeab0349e18b4e4fd01480415400015820bac30da86b80300d8c904405c6b0bb05235a8836eb1ce2b9e5643b0c9065160000540c376b9aaa82003e0f40e9164000550a8182242e412a0346dbd71e6f6c540031502ac12817aaa8b9a17b62d05e9781822ac500bb8020baa036870ded1cb664dcc3285e0fe1b5078aac3cf272d646e72039470b41b45281c16e2a33eecb4b985ab67c62ec020a815632464815041a0dc717630c6381f1922ec6181e19030c371f0ce5cd2b116e2ec1601c16e2ec5d80dbb352ec319230c618b21922ec6381f03c31cd70f0eb80f8b43942ec128640342ec3601ab9a1cfc72f22e4618b68022ec618b603e30e870f1ed0a30bd16e5e45b81d05f0045d8a12d2e0cc32229493c1941501884086c04033cac3336e45d8c31862c85d86c18e07c0f0c70cc3b9ae03e06c6017803c3201c82818a0e70eb8e0888030f1c4368590001540a854027c3b5a8a8)
(.leaf 0x550a99602bc0882f044be700423f11cea8203a9c37bc1f4483e70921809f049730f08197d249c790f50560a86180102c0c31ea2b015f71767b8f4c0b3de17e2a8550c4ac05bfa816c4141b12903c02c5a0a308e2d0725301705d8c7186284648c918617c500c3b576c7827204b5580bb0040b4068c91762d4adbcd30c6704708c3381b13e19c328650cece42c8c5254590c614c06e2bc0213e1820a2e926aadc9b0377b62e89f0aa0480dc0f8b6af49abb4170fe9140ed1760a4580a800634ad2c356a0810b47c62e1ec8a80182e1f50b4000dabc637af711b8ed1a2148040aa00630b3afd5aa0fe1ab06e6f00183709200c1b83f56a8ba492040ddf192a27c2a0120370c82e80212ac11ae00c036fa8110171ac2ec5d8d6a20db4b017631d012f50da2ec6386405431c3462c33c343fa2eef4c5d80a0262a05509ab4b004ac1d8bda01bf20542a0563fc7f80e6c33eb2e4648c7480c205d8b80ee325078b0d6c7206216403c070b603e0785700a1742bb1ed03ee9f51ca5e0fac320c919e1b0368cfc71a62b980adbcda0c641e189f50210402b0818b36e45d8c718efa8368bb18e190648c70d18c7cf03e2d0e50bb1741900d0bb0d806860bf3f1c9e18b4e4fd0148041540a815820bac70da87d47283b3eb0c83246786c0da33f1c6b1ee45900f01c2d80f81e15c028058aec7b41ab419c0d8b20ce27e4f86704719433b396d5cf92d0cb1a4d54653fc0e009c25070573e490108003d130f406c09c0c00a0000f0fad004106b04671a0ec9f04f0bc3284885708cec270))))))
(.node 2144 (.node 1984 (.node 1888 (.node 1856 (.leaf 0x1ecc0cb89ae27c2a000052002240121096a10e3de1b05d5f38520104f8540ce84cea8572c03dc338fb0020e4088010ba2cc96a0fc386d9e7206c4854001158ff00b85ba8570e495b6a181b1231800d81b84d07209534e7382d958d25b7000bc84d12413c1c0a839080bc20920581b8ce0ba0dc6703608c338fc3ad3385a0460f61140b83617a345f30bd0e49ce4801e5a00b105070174050bc06c0382f0b38146730227c6f01b04619c2201b8cece05ae8437854c230ce0a60dc2484f27c33b3aa0a0fded8370ce0682584f03e0dc2e80ba8493faf092bf01b9bc0ba0dc6705308c338febed0245b8462f00741b8390504f811028ae49c5b619cd7c1b8490b44f81f87706e0fd241ed8fd1d98f18e324158c918e1b464834c7acc7c37e431c63ba40d81b45c85f16430eb1db0e251d0c71e43f46482a1862c80b01cc7c3ac057c86307c8e81642c85504b1502530e241431fb99f33c9643106319a188160c3cd2b2a300da051929c40e217c3b8c91161ddd83224995119701c0944584b07a0641703d89260c0b698ae1330270d6188e288b0b8224adb8c0f4e20d232e0606488b04c3040c8266e123db67ae604732391502a05586d1001baa2b2a099898361a42f82506d01004060812acb726b77dc594688ce02cf786713f1a2302b0173b387b9702cae885413f0022009f85c050cce8f37a11ca90ce27e148240ca09c33b3a3ea314b62717c4aa8160ac0b40b9f78052a30d0c41fc10cca87505c200398907ce1cc302e3d24493de1960f1f38ca0f84f81307c8f49c50c)
(.leaf 0x1ee620b294d1504fc0082427e04c14933adc1bc0006c5a060036070308238050a39cebc19c3449f0ce08e1186713f06e33b3af2bb38731643aead8258a80004f825040a8ceacc81b6f5ca9bdb15000c5404b09e05ea2b1247df707b06e0fc2504b19cf981b8c0acc81f097dafcdf9a87184308600d11942a3430301306706706e1242783707e1741b83f491fbace03447d7e0f906e174578aa0a60287c273ab05a0462f00741b82e0504f811028bace97b737854c1b8ce0a64f824bde08c33b3ab2df38b38ed7503cc5e1ca00e2b01101fc2aa3f5b0921682303f0440dc6717827c338fd6ca1240e83702c2bc9f02216e118080b72849bfae1681183d8450140d85e8d17cc2f6ea4b38205793e01c2dc2300a15c0dc5d0aeb4cebaaf19c0d9411bd094344670470a433a496c2120332c827e2d83e04703805c1b01c5ba248b47ec6a8d5bf40a400c540020062ec212126a1d300f24c3d01b0020300280004c48b4a80408a344694001a2f98240ca1a0022f73927086713f340100238ca07c0d81d048ce1cc23c3783641b9740060dc048a802233926a2d159f9a603e0a401d03b194130e60a8c23c84311681183d8450140d85e8d17cc2f6ea4b3920670361a2338250d119c11c688ce925b48bf15e4f8070b708c028570370162bad33ad2bc228d11a433868be6090345ef048bdce49ce19c11c1b8ce06c0dc6713f08c33b3abed338b19ae2ca40c0213f0022a09f819af04ce2519c0d8230ce27e0dc6703927c33b3894a0fc6729727c3386884619c0d81b8cece4daece))
(.node 1920 (.leaf 0x5442e4070b632612c0c81e016066271c32d1d70350282ec3089016a324648ab2d6f6ec3698ae1330270d6188e29930b8224adb8c064de8d15360f868852090345fe0cecece560819c1ec6883f27e344673e627c33b3a3c20247f03632a1200588007611df383b0cb48fce12cf79fd1757cef980413e1502163f38255c670472c83381b13e19c328650cece4257c5550a99602bc0882f044be70d623f10eea9002413f7bc33823be719c0d89f0ce3b5c40ce1d83d9e90da0002a05402a15001ac06aa2a17c87624cb185d82a1861840002d1acfa8b53aead8732f90002a0558c90541baa2d6a31dd63f63364445f89e00e2a03101ad206632b4d266dffa670c43243182d1922a18cad88d1f41a42b62e81500118207812019a8c705b44e6584eba470482a82b8470960ec16d2a339342a0334998648630c4324160a862342a1c2d851df11690582b02d00b184014a87343012d8d206e339fe0370921282304956081ace17c4141b16027c1285b0050722d8202738446706706e1241c83707e1741b83fce11bace7d8f4d868e9178240550ac09402312a9245c6703627c3382504619c0e41b8ce4917ae3f1daa7c7bbf41500145400200201c255c46a0fe8cb2a4210650020f03182583f57c5a8491f63dc0b1170021740700106c02846a33814b816435e408258010004f854018a849052436c119d504527c290640ca7cc15d033b01e091adb0ce03c268390160e02e81117c03f0a644c1892ada7cc0e0520171802a301e028e46716506e3381b13e19c4fc230cece05b7ce)
(.node 1952 (.leaf 0x16edc8c34071422dc5d82c05a0170d88bedc128b7228dcc5f0b705c2ec318af232f062d654de5783eb05a2ec498830c22b0bedcb5bc5c202406fd85d8c91600a8008c31ac722a81762c1013b11702ec118be00008ed08ac069d80f716e8e0008be0360ac5d82f22a81acf02c06c6b0b803c2fc0d0bb1920688ab46f3c5b0b40342ec5d00b1682e05c0b4ae1badd217608c67a2c1922e01105b17e0886f3f4818b72b61682e00000e01a3245d81b011ab4b01c63994f3f41502a85402a00600814315aa07f0363546f40582a12611c010450cb4a848252a949f85b14611c2e03f06c172d1692109fa1525eec4c01003158f79fe0b7a848490819c1ec6887d06cf78670cb27c339210820f5f99f13e0f802203b194821048a8c43b84c04ac4fd448ce08e820670361a2120ed7303381f8d206e339fe13e092128230494908b7ce07c344690be1a2f980413e094023033926d8a603701e2bc9f0df16e118050b70449aeae7dc5d9ee3d302cf785f8aa154312b01422b1399613ae91c120aa0ae11def03b05b4acce7dc3446503e7bcf78670d17cc302b33b38201f8d206e339f313e09212823049ce08b7ce19c1ec6887d06c344670cb27c33b390820f45f00e06c2e89f04a16c2d01c8b6083dceb307c344690be1a2f980413e0940233b3926d9f90c718e325fe06d162324648c7d5b1c7c31921d863ba41923246188f16430ec73f0e25a81ae33e4440020e0562a0310b12606cd2b4664b19286c00623c370c93261bb3eae271c5d8c7186284648c918617c500c3ab76c782)
(.leaf 0x1822dc5b8bb0322f85a0bb1762d34adcbb0c070c81685e46b00f05f0045d82f172eb7c303e0386003603c3201b0ba07c0db0eb8e0d85c0775688c85d8c919e180010cf1ac3b0b1170fe9593d31760a4580a815008ed2c2aab06dbd71ca3a05400115012c54002aaac050c30c830982be7d41504c20e0582aaaf18a8c07618e806fc8010a81581b1fe039b0b1acb11921d8618a11921b06188f14030ec65ec609980c301c2d9fe04b0320780581cacb10cb41905e082ac91400784a023146252c60ad169f58345403243006d162324648b1cf1a62c380adbd3302741e839f50210b82b31988c064ee0c31723206482118e2800f0b162c319941701dc3b3eb176324678600da33c6b0f1ec40f8ba0681a45b0600340b86481ac30ab1971921d8618a11923246188f14030ec65f1e09f583418e3243006d162324648b1cf1ac7c315e0680d8c9016078568bb1762b46ad06b0c5d8c318e07c5d8bb186078590c3b4c7c30f17631c618fd176324618b216c30c6b0c8815f21361f23a0590b215409054013c30f050c19231c61a2f1762ec6386414230eb70f0d885781a036324058de15a2ec5d8ad0cb4b7c31762c06180d1702ec118be16c08ed08b0ebc5c0774d8fac5d82919e181fe0cfb7c3d5b103e4ac1a23816c1800d00719206b0ebec73c648c34043d05d8bb1862dc000c3ad2326060184f5f240816c2f8578aa1542cc8816beb0f4be33002e0540aa156324e2014050cac8d1f2370d5be815401c5400200628ebeb33eacbf08c25a1b4e20020de22864876ac8dab76))))
(.node 2048 (.node 2016 (.leaf 0x1761d920308192fa83b86d41e2c2ae309d883882454007c4306d0302e8320188c17621a7e430c6381f0d81b45c81e19030eb31f0cd9b71ca6f0fac3202c1241b0bc8ac621a5ab93d84b5f18bb0542a0558c91920d6c31eaf1c5d8c718e324648bb18e324648c70d7677c73d84b5f18bb0542a0558c91920d6a5daaf1ce2bf14067b4c90c91602a01587676a9c7ab4764b063bea056324638c919231f1eaf1ec05d8c718e324648bb18e324648c70dc777c77d4fe9019ed192324580a80561db1ec31eac5d8c74048e8648c918e324150c7abc7b0c73d84b5f18b80542a0558c97d40d6c31eac98648c718e324648bb18e324648c73576c7c719231e05bb3192fa83b8c91842c31f1dd8d45d897404ea4349780ec22815076b743a9763d84b5f18b80542a0558c97d40d6a5daac98c98c7814eccbc08a0dc324610a9857676351703183b0797d43244608638a232ac9b1d01642c402c0382b88602e3580781726d1402f19209c098c138a17c6901917c34b1d0346d00c0b416e2ec0781916e2ec5d8b7402fb4c77d4808632c81922e01305710c098d70e305c5d8c318e07c5d8bb186078640c3b4c7c3390d831c0a8c91921c0638c919231ddf1c371c5d8c718efa8648bb18e325f50c70dc7772619231d012c61923246185f0ae30f1f1c9b44648c718e324648c918e324648c7c776c7c710e054060bb0e0088068c9176034831f5b1c6487618e324648c918e7142f8c7c78cc3d27b22dc6417817c358170bb8020bb46d0bf0c5d8c318e07c5d8bb186078640c3b4c7c336)
(.leaf 0x7aa4e4f43db002000550c118234b0c02a2dded8b417a5e0608ab1402ee0082ea8b7a1c319208c110b71923246185b0b430f1e333eec5d8c718e3246486c18e324648c7abc7b1c719231c63bda1923246186516430ec71f0ed5f52b53968cc6486519e00c368cfc7b0b5b97d480901bf81922ec5802a05631cd5db1ead1d92c18efa8158c918efa8328c7c7abc3276e89d0710da0820005502a15009c8ec6a2b11d0c731cf906482a18619430035b176acaa1b637093be81500ac54002056206a2b31eaddc2b32327b4300021522a0158c7acaaabc14d0a81b7ae019218c3105e13a2b18b0f249ded035664cac3285e0fe324528aac376279247046101bf60563245800005630eaf071ea16929433e4444e8620562a0310abc927cd2b200c3c710da1640005502a15009f0ed6a2b1ee9c95ecfac1582a19e1b1fe092b5abacb14d2e3dff9dd0c4324318201922b18e058b1cca0c716232436020162324648b181c7c7c338afc4f59ed324194580a80561d9daa6d6acc98c73a0abcbc08a0dc324528a9857627351fabcc989110ca280038a80c42d70c9d8e05fa12624efd01502b150000158c9a8c3c7a8590b108500e0ae2e40b8d601e05c9b4400bca60b41682ec078c116e2ec5d8b7002fb7c717630c6381f1762ec6181e19030edf1f0cd8070c81685e46b0ba05f0045d82f172eb4c31862dc5b8bb03a0705b8bb1762deeed0bb0c5c0c65686a1f50c91182180108cab26b0187ec49893bf400400c540000022eec062e6b0850b46b42ec5d0000342ec360b4182facc7))
(.node 2080 (.leaf 0x90344308147bc7083e13e06a1f237382990dea973f62146888910a11cc9085ce9f5b4819c0d8230ce06c0dc6703927c33b3828a0fc070650cef641a8391660702e8b30a643fba01c1841b00e3840d805035072028ddf33acc5b8461760741b8b40504f811028aeceb8b67b22dc0b00a0381745d06806c2eacd6f38dd230d11a2339ef0d119c344688ce56cecece19c32c6883d1943443e88c27e1f738fb396c670d13826f46893e19c344448cecece648519c344688ce1a2344670ca1a233b3b3b39f4670d11a233868bde19c3449f0ce48ce7cce7d4fe959404192194580a81501db1ec2aaadd94090eefa8610c90682e0360ab7635928c27862c710da0c20005502a15009f06c6a2a11d0c724cbd43682a18e19015062b118a8cf7d61d9500c90d85e45886d1922c64a318b1df53fa3d67b4648651602a015876c7b0b5ab1703183b0717d41b0460860da232ac9ac460648c718efa8368c918e190648c7b118c7cf3281d8588c90d80805886d1922c606331f1ce2bf1565010c90651602a05407676a9aaab7a4600c0bf21502a05606c0c22aeaaaf06c5d94090ee324610c90682ec360ab763592c74764b0638c9056324638c919231f1eaf1f0c5c0c6406899f50c904e2e40088cab26c30027862c710da0c20005502a15009f06c6a2b11d0c731cf906482a18619430035b1c7acaa770864e42330c0008698030da232b2aaaee5f58c754032436179162324648b192c762c317631d202af192fa83b8c914a2c2af1c9cd5f52025643b064865160000540c3c7c3aaa8)
(.node 2112 (.leaf 0x7b21940b00e06a174051cb06c02acd7b38286703606e3381b13e19c0d8230cece0ab7ce1744a433bd916e0e4598350ba2cc381cfc280708f06c0dce58360142441b00a0a3ece0e03a0dc5b0af27c30c5b8460142dca33adab8af2482ca9180113f0ac340650c001d348c519c0d86583c02c3403e01004c1f34c6f1431c10865123386309a092058650d3c5b9c07c10a344e38ce08e104240ca09612217001cfc5c02118c34c2f0831aef9df38d71b4384bf092f78e09bd7ce4f86713f11233a12fd9214fa3bc2ca5782913f0020089f89fbf75855648c344688ce7bc344670d11a23395b3922fcde8d1490338688020904fdef0ce48bf56ce3e8ef0b295e0a44fc0080227e27efd2339585c02118c34c2f0831aef9df38d71b4375bf1260e5df38806cf9c670830a43390c6efdd50e3de490339f38020904fdef0ce75bf56ce3e8ef0b295e0a44fc0080227e27efdd739590e3de490339f3802090345ef0ce75ce56ce07e319dd20a106328453e71341d73b5e7f38671655046f49f8d119c344290cece56bf4819c344e09bd1a24f86713f11233b3afd9214fa3bc2ca5782913f0020089f89fbf48855619ca5c688ce1a2344670471a233b3a7f3b39230d11a2339ef0d119c344688ce56ce48ce37a345240ce1a2008240d17bc33923395b38670361a23389f8d119c11c650cece5bce3e19c345dd2561a23281f0d11341233b3a7f38be1fb16e2084481c0b66483405b6485ba8d10a595f38ce27e648240d17bc122155a37380509106c0383403606e7081b037ba8dce0a)
(.leaf 0x8007fcd0bf3194328610c01262a33931c328a41652a433825052090345ef0ce5656acce7804795a8ed094f98040aa0062955ac926a0de2921a295c440d110882468849ced0cece3fcfcd44400184824600ca1942a343033b090e3de490359f38020104f8250bf75ce56b207e3191e074106328453e71221d73b5d3420670471a23381b0d119c344688cece4248ce10a344e38ce1a2104240d109612217381f38af2482ca9180113f0acf78688c00148cece19c11c688ce06c344670d11a233b390b3b38493de1a2339f38d119c344688ce42cecece37a345de1bd1a2148240d10040fb3b380520672821a27d0688d117e1489f8cecece48010b66482389207e0d8213e71a210970ef3b38670d11a2338688d119c344650cececece3e19c11c688ce06c344670ca19433b390b3b14af2482ca9180113f0acf78688c0014848ce19c594688ce27ef786713f1a233920073b38670d108c3386884b19c344688ce48ce5ece19ca08689f41a23445f85227e33b3b3b38052b0d15123386889a19c344688483ecec0ce10a344e38ce08e104240d109612217001f38670d11a2338238d119c344650cecec0ce3e2bc920b2a460044fc2b0d0194300074f3b14de8cb778e10650520f0318010c5cec501d319c344688ce08e344670ca19433b3b033b14498ca11e64c689cb07c32c4883e5ece0a8707c5944608527e32c4293f08221738061d201b81906c2e84883601c2dc1c80e0a87ceb345a71c9492c0822dc0384b06a01e1d22cd78670d11940f8688d119c344658cecece3e85)))))
(.node 2304 (.node 2208 (.node 2176 (.leaf 0x790364691740a6ff0548a80941215ea125581fb071a2a1df30d109205865009cea5ce4c1a6f79ef2867cef9c670ca1a22ff5f3b3934670d11a2a18688d119c328688bfcecece4d19c5951e08527e3281f0d112212339593420dea973f62146888910a0d8c9085ce4d5b4819c594688ce094344670d11a233925592338b83032bc6b8258010001480087caace0ea837a3446c1751a21480413e15033b3b3aa15cb00f70ce3ec008390220042e8b30ea83f0e19c3441c03e1a205c670d12f23392338e4206729d1a20fc9f8d119cf98688cece56ce4907c344690d61a2ff00413e094021233926c8dea97490338688520900d9ef0cece4d56ce48c344688ce7bc344670d127c3395b382338be1fb16e47c4481c02e1045785b6485baaa014c381b16015e0d80700106c0deeaab38386703608c3381b03719c0e49f0cece0e283f7b22d80b0ba0381745d02f06c2eacd6f38286703627c3381b04619c0d81b8cece0aaece06ea181b1231800d81b84d07203828e7382cbe1fb16c1084481c0b66480505b6485ba1310a595469bd27e648240d100412215584d205a11f3803e40503615e2a82980aba13cea81d8bd9ebb120042a8563fc0960e44d22a124213e708d000c900a124340650135b48bdc219c594d008527e3401f0d1122121215b08219b9fe60e4cc653e614a2f02d0a8bdc2490719cf70ac8ed1a24f85f8aa0a613739055ea1e10d94905d0298021522a0250ce57a856567a4f5ceb3ee1502a0563de7bc342a2b15b386b0466560ec9f07f0bc32848857bfcea570)
(.leaf 0x6ea181b1231800d81b84d06c03828e73ae86703627c3381b04619c0e41b8cecebaae3f20a71c9492c0822dc0384b06a01d2d22cd785d1290cef645a0391660d42e8b3ba073f0a1d8bd9ebb300042a8563f00960e42522a0f41f1651182149fbf010a4fc2088548013d487b60381b0ba0961285b0b40722eaa0f73acd2b16562a0f89fa0819c344658488556c0850fa2300722d1964f81e8411680f70216d81c0d11f5f83e41b85d15e2a82980a1f09cea837854c1b8ce0a64f82484a08c33b3aa2df39c63f31a42f8611780244f8250a85bc049b63e8ef0b295e0a44fc0080227e27efd221404de8d15165d4688020104f8540ce48ce015710ac09f39bc27e648240537bc12214064824670d1774958688ca07c3444d048cece9fbf596a246532313411c6007f7cc0067efd2294673dc7b8f4def0d117e2a8550c2920908a807ec1c68a877ccf782481619402522973930de8d1490358688020104f8250bf48ce56b210aa75f383f27e648243e67bc122155a4924670d11a2339ef0d119c344688ce924948bf378a4868a57110f78422091a212523433b38429656183389f841090344258488556aace3e8ef0b295e0a44fc0080227e27efdd738050e3de5165d5f38020104f8540ce75ce015719cc08689bc27e344670531a233b3807382472a9f2a65c454053150008608560157095607e319dd20a106328453e71341d73b5e7efd65a89194c8c4d0471801fdf30019fbfcea519cf70ac8ed1a24f85f8aa0a613738255ea0ba94a1b4390608aa000148540080956a8ac))
(.node 2240 (.leaf 0x37a345240ce08e148240ca1a033b3b015b152b1655123389fa0819c344688488556c0ce3fa344a90ce1a2008240d10963395f3aa3387d8f702c5800085d01c0041b00a11a8ce0e2e0c0caf15c096004000890020faa338392cdb0467541149f0a4190345f305740cec048644c1892ada7cc0e0520171802a3012028e4670d10700f86881719c344410ce48ce398519c344230ce1a24f8670d11a233b39272338671651a2338250d119c4fc688ce4901cece08a3455a1bd1a2f98240d100412323382520991645807f41b8bc0a2344358c84cceaa8519ca08689f41a23445f85227e33b3b3a1558de8d149033823852090344680cecec0563e37a560a91f427e1480405218233b395aa005f9b3a8005a45e0c00fe37c610a8c4aacac07a6f494f0db1542a8540a80062aafea15ab1e19535165d40185215212c540ce56ac01577dc344b20ce7bc12c670ca194302b1255f155431c580c68600bc11282435856c4caaa403fcfcd440ce184824600d127c2b329110338db04675c3009f0a41903286505740ce93c57a6f486e8db1542a8540a80062aafea2b2b078af71a20fc01bde092ff0688c0acacce49626b58691f4094ff00405209424eb3212406001ff342fb0650ca1842f0480acc04c3faa108c34688ce1203442484a1a2124feab3b39e9bd77aefb8550aa158f78258cabfaca8ce35832dde3841941483c0c60043172314074dc108651233863208092058650d38bb9c07c19c0d81b8ce06c4f86703608c33b383adf38b014d06c2e80083601c2dc1c80e0e4bceb3)
(.node 2272 (.leaf 0x19231c61a2f192324638c91a830f1ddb1d8864a8418e324320c918e1b4648c7b1d5c7c719231c618a11923246185f14030f1f1f1e08648c712c1b06485f0ee324c9877c7c782c73b831c588c9193004638c91922c58b1f1f1c648c718e324648c918e324648c7c7c777c3142258bc0270be2804119304620b0dde5065f908c18e1b5f806d0de22864876d574c77619231c618a11923246185f14030f1ddb1e09700220ea21464c0c11a0584507462c3764050cee94bacb194f784f89a08e0064f161700fa3bc2ca5782913f0020089f89fbf7585011b6f5d7bb1315000c563de7f816ea2b12421f70ca1a21f5ef3de19c32c9f0c0ac49083d3fa345de1bd1a2008240d10040f95f380520db04675c3009f0a41903446505740ce933e07e3486503e2f034424bde196127024f3a15433ba52eb2c653de13e26823801933e85c0358345de1bd1a2148240d10040fb23380520670ca1a21f4688d119c32c9f0cece49083d07c5944608509432c4293f0822152404f5204230d1940f8480d1092128658493faace8519ca746883f27e344673e627c33b395820247314b3ae524608a80ae14def085a801ac4979454dfd175006f985484b1502155ab0255df70d12c8339ef04b19c344688c0ac4957ce3fcfcd440ce184824600d127c2b32b01033872a9f2a65c45405315000825056015749013fa32dde3841940083c0c60043155f14074c1f8d21a2338bc0d1092f7868849c093cece50cee94bacb194f784f89a08e0064f173b00de9653f62149f88910a4fc20885ce014b48)
(.leaf 0x61266dffa6741c3243182d1922a1d8ad88d1342a03349a0648630c4324318a862342a627e42301a86d7e01843788a1921db55d2d5d85d88c18e1b5f506c0ec22832876b58db9767c8a1606c060ca2c86a86c7e018ae5db55d0ca0c71728bc360c61623246a0b9a376b16216e02c3403b16c2dc348390401a70c2b31e0829983766505e0391461b0630a30ab578b97cc1bc0a8c90402506386d19231f31e2d71cc90b118ef906306d1722c8320b178b9c7d517630c618b6176324618b716e30c6b0c8b30120bd1903445b8d61662505e0b322cc0ab506c06c6b0bb0142fc0d0bb192068dab46f0c5b06817af985b8b71980804a0ccc369b3c704a320059051ac2d8050bc0720288ecda68c5d8c718e3246486c18e324648c7b5c7b1c7192a10638c90c83246386d19231f1f571f1c648c7186284648c918617c500c3b1c7c78232831c588c90d8318588c91922c68f1dbb0df90c718e325fe06d162324328c7d5b1c3c7192a10638c90c83246386d19231ec7571f0df228581afc8328b21aa1b1fe062c3c7d5b117631c638c91921b0638c90ca31ed71ee71c64a8418e324320c918e1b4648c7c7d5c7c37c8a1606bf20ca2c86a86c7f818ae71f56c4648c718ef906486c1862c8320c7c7c3b1d519231c638c90da324638c919231f1ec71f1cca0c71728bc360c61623246a0b9a3c7b16219231c61a2f192324638c91a830f1f1f1d89f908c18e1b5f806d0de22832876d574c3767c8a1606c060ca2c86a86c7e018b0ddb55d0368180442dc3886c1860780b0c3760c74bd))))
(.node 2368 (.node 2336 (.leaf 0x18fd5f240816c2f8578aa1542cc8abebeb2072533002ec550aa1561b4360c7af80acc72fc31c968c90d8008588c919231eb31eaf1d953795e0fac168bb1265e0308ac2fb72db175c0d40a0bb0c22405a8c91922acb6c5bb1df58c706a325fe061162324648b1cfb1b5c719231c3bbe4192324618b20c031f1f0f3f55c812d5602ec0102d01a3245d8b52bb134c77e431c61a2f0d81b4588c914230f571f0d885d8c31862dc5d8c91862d85b0c31ac322af16e02dfab0f16c2d85781a1541a70c2abe00648c31862d85d8bb1862d85b8c3ad23c32e20a661ee9941780685186c18c28c2ad602e4128c81744146b0b60142f01700a23b32ea32142e87b0fe16c0000d02e0540bb0c2aa25c829983766505e02e1461b0630a30ab597b97e8bd97bbf20540ac563fc7f82dea25f3ec4c90b118ef90633fc1722c8320b197b9b1d50d26ed7819205c3244b8c60da25c6a8d8ac4ee0c7162f9036821186194320b162b1b1d517080901bf61763245800000230c6b0c8aa1913d02609a03005b41c324318a8cf1a06627e4a1063be40c01b45c8610c831eb3571ea9ffb96440e50160620c8010310acc91ccd2b772461590ec0061845482a15030f56aeaaa17c8c724cbd46482a18e32440062ab76a88d1b6f48938db1500ac540a80560aeaaa31eb1d70350282ec3289016a324648aba4766ec7610a8134a6619283c313ea0582a1bb1f25717aab41b03b06482a1600085401cc7cfa8a8464a10932c60c00085c8610002933f56a2d5f5202482d4064bea04c001070cfc7c3762b)
(.leaf 0x3e8ef0b295e0a44fc0080227e27efd233805173e07fe7746a06c0c7030328d5b162a47632831c5ca2f0d8318588c91422e68ddae589d70350282ec3089016a324648ab2d6f6ec715e0680d8c9016028568bb1762b6ded06b0d1d07624cbd46482a18e1b415062b197a8b07d60d1500c90c01b4588c91922c73c698b1d342a04d2998648630c4324160a862c7c91c3242c50110018c1b45c8b20002c65ee6c354bf0c725a325fe002162324648c7d5b1abc77d41dc11b220da3246786c0b62c31ec47291173e07fe7746a06c0c7004328d5b162a4c775c0d40a0bb0ca2405a8c91922ae931dbb1c6487618efa8648c918e1b4648c7b197c7cf3242c43bbe418c1b45c8b20c02c65ee73f54349bb0ec648170c912e318368971aa3c7b97d480920b500dafa81300041c33f1ee5d8adf90c706a325fe061162324648c7d5b1b5c71921d863be4192324618610c831ec73f1ea9f583418e3243006d162324648b1cf1ac7c732a2c463be418c1b45c8b20c82c602e71f55c49185643b0018611520a8540b9cfabaaa85f231c932f51920a8638c905418aaf1ea2c0eb9193004f4150a8182004300b1a8b0acd5610a8134a6619283c310c90582a1bb1f2470648c7404400648c91862c8000c7c7c3b0d52fc2309686d7e00083788a1921db55d2add9f5077046c88648c919e1b02d8b0c7c71ca445cf81ff9dd1a81b031c0c0ca3571d8a91d9f90c71868bc3606d162324508c3d576c36232831c5ca2f0d8318588c91422e68f1ee588ee0c7162f9064821186194320b162c7b1d5))
(.node 2400 (.leaf 0x7a4f49e93d21502a0540a81502a2a2a2a2b1ec0f31e42c8018021623ac750adacacacad7ac3646c3d300e018580a81502bab6a2a2a1e90dd1b8f50540a815800c010aba8a8a8a97a6f49e93d21502a0540a81502aaa6a2a2a1d70350282ec3089016a324648ab2db16ec317631c618a11923246185f14030eaf1f1e09d70350282ec3289016a324648aba4c76ec319c11cb20ce06c4f8670d11a233b39095f38de8d149033868852090328680cecece56c57e4a1063ba40c01b45c88f16430eb3570e24bf92c64a1b00188f0dc324c9877d5ab89c775c0d40a0bb0ca2405a8c91922ae91d9bb0cdead62a47d09f852010148608cece8fa80164af79459757ce1480413e15033a3f38055c5d8c7186284648c918617c500c3b5c7c7827204b5580bb0040b4068c91762d4aec4d30c64a8418e324320c918e1b42f8c7b1d5c3777e431c638c90d81b4588c919231f571ddf0c6704708c3381b13e19c344688cece42c8ce37a345240ce1a2148240d11a033b3b3958f85d8c718ef90648bb186194320c70dc777aa3fa32d24355194008380270941f55cf95804e22b36aa7b4320701602a0158c777aaabc1290594a90ce0941482413f7bc3395806b338de8d149033868852090329ef0cecece567d48c344688ce7bc3446713f27c33959f423385d8c718ef68648bb186194590c30dc7c3b57d480901bf81923245802a05631f1ddb1eac438150182ec3802201a3245d80d20c7d6c345cf81ff9dd1a81b031c010ca3571d8a931d433ba52eb2c653de13e26823801933ecec0)
(.node 2432 (.leaf 0x7dc344688ce7bcf78670d11a2302b33b3b39ebbe27c4ff4560ac1a0fbdf78cea8d0d0c47dafcdf9c00184308600ca1942a343030309f6bf37e6338610c2180344688acd0c0c0ce7dcf71ee3d37bcf785f8aa154312b2fefeb0673dc7b8f4c688d117e2a8550c2cebfbfa87fafedfdbec7defbc620bc17833b431312a9f73dc7b8f4def3de17e2a8550c4acbfbfa8800fb5f6bec194328610bc1782b3030b0aa9fb99f33cfdc3106319a188318c7cd2b2acd7aa38c713d2002000550a81502c2e6a2a2a1f492724cfa41582a18e0ac150cdc7a8a8c77a4f5debbee1502a0563de7bc342a2b2b33a001ff3fcfb0650ca1842f05e0acc04c4daa7d249c933e90560a86382b054336c6a2a31de93d77aefb8540a8158f79ef0d0a8acacbf7a6f49e93d21542a8540a81502aafea2a2a1f492724cf581582a18e0ac150cdc7a8a8b016403c070b21be3785680b0142b6c49492b45917b2f42c8598b315a02c050adad3031ad16403c070b20160285680b0142b6b6eaeab45900f01c2c80881015a2cc598adadb7b7ad164040088b2016028568110202b6b6bebeb457bd97b22dc598b315c028058aeb7adadaf16403c070b2016028568b31662b6b46c6ab45b00e01e2bc0500b1682cc598b4aeadadae7a43746e3d81502a0560030042aea2a2a2c457bd97b22d8598b315c028058aeb4adadb416403c070b2016028568b31662b6b6d2d2b5e9bd27a4f48540a81502a0540aab0a8a8a816403c070b21be378568b31662b6c43432b4590e11c0f580580a15a01c030adad0504b0)
(.leaf 0x1f90c718e3243606d162324648c7d57677c37ec9a935be800000454002006356c35756ac5d8c718e324bc97818e324648c7b7b1b1c717631c63bea192324638c919231ed71f1f3c5b98730d01c5b8b71760b0168afc32e2fb719231c638c9192324638c919231f1dd9df0df6bf37e6338610c2180344688accac0c0ce19c344688ce1a2344670ca19433b3b3b3b145d8c31862c85d8bb18e07c0f0c7b4c3c3ae8007fcff3ec194328610bc1782b3393136a85f93e27e2d8688d117c038078bec0bfbfba17a34468c0008c11c600ca1942f2d33b3b09e9bd27a4f48550aa1502a0540aabfa8a8ac7dc344688bf7bcf78670d11a2302b12522f9e9bd77aefb8550aa158f79ef0cabfacacce7a6f5debbee1542a8563de7bc32afeb2b2fe003ed7dafb0650ca1842f05e0accec2c2aa7e849893bf40540ac5402a056326a31f1ea1ea8e31c4f48008001542a0540b0b9a8a8ac7dc344688ce7bcf78670d11a2302b33b3afc670d11a2338688d119c344688cec04948bf))))))))
def rtbl4 : Tree := (.node 832 (.node 416 (.node 192 (.node 96 (.node 32 (.leaf 0x2cf1670d4c6a42081360124480351024818038b42c86b43581730b980282e61730b985cc0061984ab9ae633e19e8adc67833b1580ce841a33902b8ac09880068a2463231818b8c5862a3141068c4c0a81a8262981a3091840c1c5022081830c14608303028818038a0bd4bb45d824a17588205d42e91740b9c09c0600e1189a19917306645ca1f90b9805c5b41d100bae6242e6238b805be1950ca8b4039e0160d405cc02c2308ab9ae62d916c0b5c5ac2aa16a812c41a27202587609858068b3c59c2cd16608204d80491200b2c0920600e1403e2a71530a945482a315100f85422ca01f01a1e8901d89984ca2641318b244c202e130097c05c238580985625e12e89704b625a12c80a85902570150521400e2308f447823b11d08e458e02011b88d80400f83c228181fd15a0acd2b02b20b98ac45600190212e620ae6200a9c54c2a51520a8c54403e1508a8007c0687a1e0761c713507144d22680e100384ce1c0007056bb6ed1b87584fa1db13e05ec2e627b13d074406cb986ab986827913c076835a27713b00cc2e9173019062bd6e6b9871c4d41c513489a038400e133870001c15aedbb45226613289904c626213080b84c025f01705a160261589784ba25c12d89684b202a12c095c054148500384e95692306b036024500c8094350173012046112e6b988f447823b11d08e447002011b88d80400f83c0e81819910986644241f90b9805c41a1d100bae609ae60688444201950ca882039e0160d405cc02c0600eb9ae61730eb85cc3ac1730b985cc3aa1730092e608ae607873839a1cc0e5872830e1c90d9072002007aed000121c70e307143881c30e100383821c000701abb6ed0606b43581730b980282e61730b985cc00604810b9ae61730c685cc2e61730b985cc2e6173000ae6002e6b9863831018d0c5061c2e600000105cc008b9aedb9ae6)
(.node 64 (.leaf 0x4c6262931098695d9cd93089824c00598bc5902258a55f2ba95ba5f85ec2f64be18a8e702fbb986abe8a64bd25e09904c64bb13082608c225f04c16057826158e204f01da0d692a44ec0330ba45cc064552f7b9ae64a8253929894a4a42519288942276056958be41019897894025c24f91304b249e24e9270124149560395449b4ade56f2ae3034ad85ee2e91748be0a0bd6f7b9925863249518b92508f80a810692241504c8264b01a3332471234918208243829891645c053018039224711e88f247823b91d88de0a223a91d01444f1341e92e47323909908e247023782848dc46d0509404f8264f11b08d646a23491a08ce09d233119413a4e1364d13246423189904c646213082608c225f04c12e4b0261591508a644022911448a0093227895c126481180f11225e227097089a44c12c82488962570490524880e481128892448223911888a08f222110c11e4711a46116442220910087e43e12c822887a2570451124400e1385cc3581730b980642e61730b985cc002b984ab9ae62ff176105082620820901e07d241103c01803908418f344783cc11d0f2c81e06e11b88d80dc3683c4101817312a85cc2e60190b985cc03217300cae63e2e6b9a55a7fe1ac0d80d880320250d405cc0483e0f4b9ae63fe1fe8ff07f63fa1fc8fe06be3500400fe3f04a04a5667ee2554accb9c03207c1fb00640fa1189ab98f83f511e0fd04743cb1f981b846e2360370f60f0f4060bfc5d83ed1f608207d60781f48f900f00600e388da3dc1ed8f687b23d81eb81d07ac23603a0de360d2148f547a83d31e90f447a00731e78f380e6390e2380de3cd11e0f304743cb1e501b846e2360370da0f0d8060f247903c711d0f1878a06b11b88d80d6350d20e8182d916c0b5c5ac2aa1be012c41a2720258c4098c20685cc3ae1730eb05cc2e617303005cc024b98beb98bc)
(.leaf 0x63631a8c1c5022d01830c1460830302888c228a0bd5898c4a49126e8b40c480a626e187c14c2308a471706233111884c4061f30f03d0a0861d07a11c5c1e67917f8be224a1758b405d42e91740b9c09c2308a1189a5f22f897c07de2d020901e0bde5ea03c08c229d87717b8bda5ec2f597a8bd25e82f397981da761d6751d219917306645ca1f90b9805c5b41d100bae671ae6709748baa5d02ea1534ba60e72e712081ce71184701382d92e68b5cb9855e16a812c5b44970259822413623971cb8c5c52e216f88ac0e41ef970c1c8458e06f9bc5bd2de0b345982d024781247dc2cb02488c2291a391508a825bb2dd14f8a7a0c929e16e419206990719c45b82db89908e25b623782848dc46d0509c2700264f1108b6a4402da10f84b208a2d9895c114449be0388c5b21e416c44743c62d801ac46e2360359bc3488a0605cc5661730b985cc2e617300c85cc032b98beb9ae656119e96146785592c2034041a55b0681b6099b4068a9c54c5462a28a8c5440cc2a2160c1980687a6c9945712b815bcadc56d1da95b0ad656a06b01e6a8be6a0a9c54c5692b40a8cace5662a215941980687a699a4959ab209552b356300c958856001903e8f82b2e620157467a55c19e1564aa40d0106956c1a0650266181a5422a6152ca9454929e8334a9054706685665990620a9c54c5462a28a8c5440cc2a2150c1980687a659945422a09500a7e53e29e8324a7853b06481a6418e6314e8a7253829b94d8a6a0c529a14cc18a62186611821734a785cc3ac1730b985cc2f617301d2e6b9ae62f06b42e61730b985d22e61730b985cc2e919ae6b9ae64f318c926062e49427902a041a48905417809976068ccc91c4de26e882090e0a626e136c14c0600e5c97046423189904c64da13082608c225f04c16e4b02615897889c25c22691304b209226c895c1241496c0396a)))
(.node 128 (.leaf 0x5f22f897c07de2d01f581e0bde5ea03c08c229dc771eccf743da1ec9ec4f600741eb08d80e88c2fcbf0527c63e49f34f8e7c43e18488f867c409123a8ea3a8e8f54bda7cc3e50f447a01213e01ed8242391dc8d23a7c22f69f2cf945ea3e00480f807c40901dc7723a8e9ee4f927c83e39ed8f6a11f3e19ed823e8d23a8d23a7c62071f14f6e7c43e18478f687bb08f23a8ca328c0f707b63da1ec8f60f600741eb08d80e8378d8bf0527c21ea1f047a45ea3e0047079e7bb08e1dc38a32379eccf743da1ec9ec47ae0741eb08d80e88c2fc348527b92071ee0f6e7b63da85faf683ce0bf6348c8e08c1eccf643da11d1ec4f600743d788d80e88c2fcbf0185d22ea9740ba854d386839cb9c482073a28612264e11e88f247823b91d88de0a223a91d01444f1342192e2d92e68b5cb982aa1be012c5b42720258c4240c2239a14d0870c29b9a04e1611029a14cc220801868798270a2359934c9846832519248cc64707ca1c4d9ee4c85cc6ee94f4abc0642e617303005ec0c0b98f8b9afa1fd1dc0acd2b03b50b9817c7ec01906c2e686ae63e07584f01db26685ec2e605e4af131c0ceb9afab9a185c72e31ac8dc65be22b03907be6b007211638214848f707b63da1ec8f607ae0741eb08d80e8378d83486e5bd2de0d4c6a42d0136012448035102488c228b42c988c8926213579118c3c107222187420e4711a79a0c3d52f69ab8bd63d135697a0bce5e60768e475a0a74a55c4aa1730b980282e917300c85cc014bdcf8b9ae633e3440adcd0e33b1580ce85b433902b8ac24080239584d105853439a18cfe0d016d156c1a0618906d08e6853421a0cd046813400404cfe595080a00619fe6d0a24ca43183288c5862a31416d0c4c0a81a8902988e4f33291260ca249432402a05b4650054178241f423993cc9c64d326192cc94649324191c1f27c1787b932)
(.node 160 (.leaf 0x841235a0e0c984684b304fc8cc82a09fa7c4da747d210107e83e41ea0f107617f41d20c82fe9e27a9c278839415a0e0c9882a41b84ecc9082a09da747d2747d11e88f247823ba0bc8de0a223a91d01449b9341e92e47a418899106082f237828905c82d05126e9c0269ba0b105646a234a0a9052136324119426c9a9f44d13280f40711008a480d228024d016257049a609603c9811508a644022911448a0093405895c126481180f260828410a09d04c61f22284d103a81009a11c47118972095038824411a06502a13340aa0642669926499264822410a08103e61f40e84d103a81909a11c4726499188c89281e40b111903a08f222201c11e4711a9925a4b340e206d03481940304cd02a810099a5c9925897206101281740b201d02a12f222201c25e9925a9925a80f40711008a480d228024c89e257049a609603c44a03d01c4402292035018093405895c1269825803a6080a404a02088e80740304bc888443097a5c96a58459f1881c7c53db9f10f8611e3da1eec23c8ea3291a302ff17617c07de20820901e0bde5ea03c018039d8771f08bda7cb3e517a8f801203e01f10240771dc9523a7e13f017d8c087db1fb1f7cffa56a0939d4948f83f9f1881c7c53db9f10fe611e3da1eec23c9523294a303fe1fe8ff07f66f71fc8fe06be3500400fe3484a049eccf743da1ec9ec47ae0741eb08d80e88c2fc3486e7ee3e49fb4fd87eb3ef1fa8fa25e609424a919d4749eccf643da11d1ec47ae0743d788d80e88c2fc348187e13f017d8bea7db1fb1f7cfbc56a0939d4928f87517b8bda5ec3ee97a8bd25e83ee1f6c24c761dc7524a959bed09552b356a00c81f07ec01903e8f8752e63e1f087a87c11e917a8f8011c1e79eec238770e2918de6cf3e79b344747ce3659b2846e23603a1d2348f4060bfc5d85f01f788207d60782f797a80f00600e771dc)
(.leaf 0x822410a08103e61f40e84d103a81909a11c47264a4a26ce9c89a44c9d2cca889845322f02a0be9f0a0eaa4c63bd9310ef495d9cd9308eee4c00598bca0c224f210107e83e41ea2c107617f41ba0c82feaaaa89c26a47a41891e1060476237828905c47405113c9c0869ba2a51508a7422225d14c8a545222282a67c2a4a6aa247a4188991060476237828905c82d05113c9c0269ba26ce9c89a44c9d2cca8898325225c2a0be9f07c29e957caea56f12c17b0bd85f4ca874b0beee6beafa7c193cc9c895326192cc94649324225027e7c178a79f474a444099110e7462379d1510c46d051218a68264f20b105646a234a0a9052136324119426ca61f44d13284f37418a12af61d43da1352b69618a2290792f9bdd2cd03881b40d206500c86e436a1b026697292962904a8253929894a7362519288942276056912be41019a03d01c4402292035018093227895c12698258039128184332194c4086442ba18d09c61d0a3a8aa11e67920a1042827413187c88a13440ea0402684711c4628a7273931100e4a85612c9c8cdcc49c0889127980e55213cdd06284abd87509c84d4ada586288a11e4792f76233112130c4061f42583d0a0861d0a191c5c2847925892b795bcaba5872b617b8ba45d22f8792f7bdee64f318c926062e49432402a041a6500541f4099f40693ccca44983289250c900a816d19401507d0907d08e3332471244c66208312029891661f0530180391c471898c4a4913198b40c480a6245987c14c2308a4711c84041fa0f907a83c41d85fd06e8320bfa789d2709a91e906247841820bc8de0a241711d01449ba701ea6e47a41891e1060476237828905c47405113c9c07a9ba12908c83e41ea10d09217fc2120c82ff4e27c9c27884841fa11508883c41d050506e83c0a0a7a9d27a9d211d08c845422210d08414042120f02809f27c9ea7a))))
(.node 288 (.node 224 (.leaf 0x8f44798956eca921345a3c4d008f00b19a8b60f87f958467a58519e1a18cfe0d0106956c1a0618266d01a8d4342234d1a48c8468856ccfe8c80adab061ad261a3d11e6255bb2a484d168f148523c02c66a2d43e1fe5713d195bcadc56d1da95b123c56a06b01e640be6a236d1b48d946c235d22607f468a4480feaeac0b52d2542473952d1cc8e529e83351c854706681aaf190aea4311ba968485a3f92148dd484a3c8300b2ad07face54247e9e34f1853e3c51e251f876408b81a6421ab2a3b8a728ed46914d91d815b33fa3202b662186b21868f44798956eca8f2345a3c4d008f00b19feb08f87fa5672c22554ace3c003207c34580640fa3e1feb98f88ef3421a0cd046813400404cfe5950b12c2619fe6d158467a58519e1a18cfe0d0106956c1a0618266181a5613441614d0e68633f83405b455b0681862418623a36d1b48d946c235d1ac07f468a3340feaeac0ae2b0542473952d1cc54929e83351c88e3066856af2bcae9508a9854b2a51524a7a0cd2a4238c19a15996af1888ee29ca3b51a4536476056ccfe8c80ad98861ac06195091ce54b4731524a7a0cd472151c19a15abc642ba542473952d1cc8e529e83351c88e306681aaf2bcaea3891c28e0467235d1be15a466232c2b4aeab8612ae8de46ea3711b08cd46a81fd1a28cd03fab2ac2b2ac236d1b48d946c235d1ac07f46aa3340feaeab8ae2b28d4342234d1a48c8468856ccfe8c80adab061ab06195ed1a08cf467233519815a466232c2b4acab2abaae8ca3422324a6e8c84b38314a68533062ab061aae60a26ce9c89a44c9d2cca889832522f02a0be9f0a0eac4b340e206d03481940304cd02a810099a5c99258a293cc63249818b9250c900a810699401505e0267d01a839415a0e0c9882a41b84ecc9082a09daa87d2747d0ccc91c49126e8820c480a626e187c14c0600e47170)
(.node 256 (.leaf 0x818404a194d5e93842ba4dc88861d0b8a8a969e6831ee4f929363f624d52687ea3e897982508d246829d2623224a130d5e446425841c88861d0b811c46a84830f54bda6ae3ee8f44d5a5e83ee1f6c24c391dc82a4a5c72e31ac8d625be22203912686b007225a8d20c82a06101287e357a4e10da93722218742dea4a5aa120c7b93e4a4d900093549a1fa8fe67db095a349520a92a36d1b48d946c235d22607f46aa4480feaeab8b52dc33e3440adcd0e33b1580ce85b433902b8ac71880709584d105853439a18cfe0d016d156c1a0619c66d1c28f44798956eca8f2345a3c52148f00b19feb38f87f9584d105853439a18cfe0d016d156c1a0619c6619c28de46ea3711b08cd48481fd1a291203fadcac2ceb4a36d1b48d946c235d1ac07f46aa3340feaeab8b42b292046ea5a121691248523752128f20c06ceb71feb3a10107e83e41ea2c107617f41d20c82feaaada9c2782893290c60ca231618a8c505b431302a06a718a67093ccca44983289250c900a816d19401505e1c67d1c289b3a7226913274b32a226114c8970a82fa7c1f0a913ccca44983289250c900a816d19401507d1c67d1c284841fa1150888b0452050506e83c0a0aa4aa2da9d22a51508bf422225d14c8a545222c02807c2a4a92da84041fa0f907a83c41d85fd0748320bfaa29ea709e2095038824411a06502a13340aa064266992649929282540e209104681940aa1b90da864099a64a4a92a120610cc87e31021910da8634271874296a4a84a11e47c63e49f34f8e7c43f98488f867eb0912548ea4a951f18f927cd3e39f10f861223e19f102448ea3a9523a7ee3e49fb50007eb3ef1fa8fe67db095a4a951d4929748baa5d02ea232cb9c0e72e7210c1ceabaae9f27c2d92e68b5cb9855e16a812c5b44970259827193670971cb8c5c02df96f88880e43da96f81c896a3496a34)
(.leaf 0x1850c205cc2e61830b980043041730002e6b9ee6b985cd29e94f4abc5cc2e61730bd85ec2f6b9ae6b9afa9570b985cc2e61748ba45cc2e61730ba6f7b9ae6b9a5545532a94aa47d63ea1789544aa02f1bb08721aec955154caa52a91f58fa85e25512a80bc6ec1ec7abb05e234b1a54a888fa47c1780d1c68c2f0bb03d0f2ec1788d2c6952a21a48d205e03471a30bc2ec03c0ebb25583f11f84aa47de3ee9558eec7742f4ba82308aec9550fb47d92a91f58fa85e23e91f40bc6ec09c26bb255034f1a74a7c69a34c17680140082f2bb011042e81788d2c6952a21a48d205e03471a30bc2ec03c0ebb65452a3951ca8a54b2a51760ca46502ecbb2edbb6ec1730b985cd2a41730b985cc2e61730baee6b9ae6baa54831f18f4a805cc2e61750c3c61c2efb9ae6b9aec9508b985cc2e61730b985cc2e61730ba6e8b9ae6b9a53e3131894a8400a0041740b985cc2eebb6e6b9ae69500c4462129f1878c385da0050020bb2ea00400ba05cc2e61730b985cc2e61730b985cc2e6b9ae6b9ae68de46ea3711b08cd48481fd1aa91203fadcacaceb723791ba8dc46c23351aa07f46aa3340feacab2b72b28de46ea3711b08cd46a81fd1aa8cd03fab2acab2aca12107e84542222c114814141d20f0282a92dab6a7a84841fa11508883c41d050507483c0a0ada9ea7a9ea12107e84542220f107414141d20f02829ea7a9ea7a90c468250919c8fe4a0a50127e8cb0b92cab421eaba4f908c8a7422210d14c8a549ea2282a68727ca6aa22d92e68b5cb982aa1be012c5b42720258c4718c270a3bcd0870c29b9a04e1611029a14cc18ab09868798270a235a254c9846832519248cc89409fa1c4da9e7d1748baa5d02ea232ce1a0e72e7210c1ce87aae8727c920468250919c9124a0a50127e8cb0ad2ceb721eaba4f908c8bf422210d14c8a549ea2c02808727ca92da)))
(.node 352 (.node 320 (.leaf 0x1730c305cc30c1730b985cc3dc1730b9ae6092e60287cc3e41f10f807bc3dc1ed0f507a401a092f3028201de4a8c7b03d69528f505da3281e40bb6f3bb02005864838a1840c887a43060040f186082ed02820008061e80f387983ca1e40f18788372182006020058060187843c01df0ef07743aa1dc4a947282f308aec07aed1730ed85cc31c1730b985cc30e173002ae607ae60006283b41730b987202e61730b985cc00600012b9ae61850ec85cc3b01830b98004342173008ae6bbee603253c3a81860e985cc2e61758cf060c01eb980cb98081a00e2a54e33e1c20cf05da38019d0bb40c070080106143081730b9860c2e60010c105cc000b9808b9ae61990e906643301d10b980183841870032e606ae6bb465c3a01950ca87000040020e785cc004bb418b9ae61be0de86f03761ba0dc86e036e182003816bc8060186d836a1b40d986503641b10d30028016bb6ec048101730b985cc2e61820b985cc2e61730b980601ae6b986c03121730b980082e61730b985cc006042e8b9ae61af0d705cc2e619d0c105d22e6173004808012e6b986ac3541730b9866c2e60010c105cc010012eeb9ae61a90cb065432a1a30d4000800417300100ebb6e6b986812a39538cfa54a33c1768ca06742ed032ec020041990cd06643301870b980192a51870032e6bb2e6bb465c32c1950ca865000400200105cc004bb6edb9ae61730c305cc30c1730b985cc3061730b9ae6baee60285cc30c1730c285cc2e61730c185cc2e6b980ab98021924a8c6103221900c180103161820bb40abb0020185cc2e61730b985cc2e61730b985cc2e6b9802b9ae61730b985cc2e61820b985cc2e61730b980201ae6b985cc31e1730c705cc2e61730c385cc00ab9aeab98001730b985cc2e61820b985cc2e61730b9806ba6e6b986283121730b980082e61730b985cc006002e8b9ae6)
(.leaf 0x23a105074042223711b00304101cf0060400a0040b09443a01950ca88d83500020e785cc0040e818b9ae62500d2893c49c23e126807834624c00f04cbc04801092c48624a124868c49024711f091404c03aec118441a90cb065432a1a30d40008004173001044bb6e6b9890434a23c11f88f847201e0d188dc03c10af01002824412189084821a3120008447c23901080ebb03e0f08fc41620a104868c46e0140d208200280f2ec0600e2330fb08c841e1f5118804c3e820d009838bc42e0a88c045e1d8117077400222d0fa87e403808aecb982622c10708ac38e20d11500343861c200682e0a8360708a438a1ec11407083d41768e0089c2ed0d81c080341c4105089844a1c10e0003041022400601c0a0340b0750446222110874444021f0e10728036b981a07aed21e10e887035c1c00d9067439e17480d2ed06012b9882434a21b10d06904100070d1886400e0a2f00b03021710b06ac42a1a30d4085034c01900c00ebb2e60405cc3321730cc85cc2e61730fc85cc2e6b980cb982e1fa0fb084c41e1f50fc804c3e820d00980cbc42e0a85cc3321730cc85cc2e61730e885cc2e6b982eb980c212107074838e20d0e880343861c200682e0a80c0707104141d0108870438000c104073c018070280102c2090d288403521a4104001c3461a8003828bc02c01065432a1730b9873c2e61730b985cc2e60102cb9ae61950ca85cc2e61a80b985cc2e61730b982c012e6b987792a31c6106254a3861768ca07042ed0aaec0702820f0f008383bc1f410680552a51c300a826bb01abb483041620a10486503820140d20820028bb6ec0600e1730c305cc30c1730b985cc4021730b9ae602ae609081840a20410188084022000ff87bc02602af4092f31730ff05cc3fa1730b985cc3ee173002ae6baae60886643f61990fd061c2e60060fa87e400cb9aecb9826))
(.node 384 (.leaf 0x2ad11a8ab05562a815080fc3ea2aa01f87abb0760985cc2e61734a785cc2e61730b985cc2e6b9ae6b987494f0ea255e53e1730b9888045429c01aae60b8740d85cc30c1730c305cc2e61730f705cc2e6b9874b980a29e14e87c43e029c0f707b43d41e901a0740d80a0805cd29e1730eb05cc2e617311005cc074b9ae6b981e1e814d87985342270f18a642f51820188200d006ba4a6035c9570b988902f51748b985cc2f50d02cba6e61ad0b985cc2e61748b985cc2e61730ba412b9ae6b987e84c821310789843f201312f88340260305c0b82a19914b86643f41d10b980184c21f90032e616ae60988244b82100d4896441000712b86a000e0a0540b0041a914b065432a2570d4000839e17300100e13ae6b98a545282930e38a4852202b13407080561b0720301c2290e289a84e01c213405da38028d0bb4720701c1c09a452028f1470a3438028c1458a2806e070700106428913a0a2045228713d0a1838426801c86a06868bb46643a41990cc07442e60060e1061c00cb9868b9aed1c7135071450a2680e100384ce1c0007068bb6ed188a1050628214087004ce28013f89dc070bb41818af519713f065432a1c000100084ec1730012ed18ae6b9898c4e62710e389804be02b1340708056170600a81c2290e289a84e01c213405da3802670bb4600701c17877838a1c610607083861768e007042ed0a81c0702826913709ac4bc2670e000a44b425901481c178281509d44e827311489c84c00300e109a00601601a15aed20f13888383bc25f10680543841c300a8261581abb49c04de26e13687004ce02f136096805ebb4181485020c13588284121c00e080504b220800a2ed148180386ac4ac17312a88642e601912905cc0460b030b98022540de894c3761ba12906e036e182011030bc8020185cc3581730b980642e61730b985cc002b9810b9ae6)
(.leaf 0x2e516e0a5c4cc2da0e8811c59226102382e2600c1706643a419916107442e600615107e400cb981ab989019914b86643f41d10b980184c21f90032e623ae6098b785ba2dc16d8a805c82e316a89880981e076168582d41698b485a22cb12c0b884702e10250500f84e0e8b805be1950ca8b8439e0160d405cc02c1383ab9ae625b1690a585c02c812b81185a01cf023054250040b0b444762df1288b1c5a004511b06a008a250400b0041a914b065432a2570d4000839e17300100e232e6b989443a01950ca88d83500020e785cc00422818b9ae62a41560b745b22a116500ec5542d501d87c1f898258aac3ec2d810787d45540130fa08340261faf12582a2db16b89944ea2d516480b04e42600160982585c180b5841c2740e388344e400d0e1870801a2582a1801c2de16e8b705b62ca16d01305aa2c90260901d88e16071041426f167870438000c10409b001807028178922090d28b384881a4104001c346240003828bc0921089b459a25d16a09b04b40281658b2005017892150942cc1210b4c47a240165807c4722c700f89210894100b505a62d21688b2c59004a1638b400941403e2308a1730c305cc30a1730b985cc4021730b9ae602ae60c881840a2c616288084022c411a010008202af40c8381730b985cc2e61730b985cc2e61730b9ae60cae6b989545861730ec01002e600111885cc0800c838b982e17315985cc2e61730b985cc00217300cae608ae6b9884841c1d215388343a200d1518a8801a0b82a0307c1990e906645841d10b980185441f90032e606ae61e0b045522c015f87d457c2bd1540af0086032f1210881990fd8aec5741870b980183ea2b20032e6bb2e6208ae046a2b71558aa05602b60fa8ad408820aec200262ae1548a9855a1f515180f45502a101e82abc47c1f883c55e20e15707d041a0150fa8a8c02a09aec0687a)))))
(.node 608 (.node 512 (.node 448 (.leaf 0x1d419a0a7c4661d1110087c4c231600dae62386a098c5c41c2740e3883462600d0e1870801a2a02a1801c1c41050cc06661c10e0003041033200601c0a05e2889d44e82731148c4c6620300e109a00602981a15aed2701980cbc65c1c013380bc60c32d017aed0606e2808244b832c195896441000712b8ca800e0a0542883425b1690ca46502c812b81185a0224023054250340b086864e2980d7095c60819d0e785d20340388cbd6e694f0ea255e53e1730b9888064803501aae6032f62a8c984c8325107898464801312f88340260305c2a82a3231910c8464003518f8c7863a292029af62a86c1c8c5c41c2740e3883463a00d0e1870801a2a82a1c81c1734a7a53d2af1730b985cc44017b0bdae6b9ae61a875063829f18d87e444031a1068a1c0aab98261a81a1c410509bc6241c10e0003041030e00601c0a0702908244b82ef127096441000712b8c3000e0a0542900431114d8c4061e30e1458c342f517a82807029064ba4a6035c9570b98c302f51748b985cc2f529004ba6e62fa1858a6035c20813f8c2835017482901803af5b98b444763021808b1c5a004511b086408a250400b03023a1050c005fe23711b00304102fe0060400a030270bf444c1ab12b08d8350214175006403022818b98462090d28bb04881a4104001c3462e8003828bc09c1089104862fc120868c5d002111f0bec04203aec2683c23a1050a3c5f423711b00304102f80060400a00427882434a2f912206904100070d18bcc00e0a2f02784c1ab12b05cc4aa2f80b9806404617301180427ae60c8bdc5ec2f517a0bcc0462f21268bc409a2784c0c8482f017786ac4ac2080e78bb849001902781803ae61185cc4aa1730b980642e617300c85cc032b9846b9ae619917306645ca1f90b9805c5c81d100bae61e2e6168b0854a2e616f0a883f20481650b680900307c0b898)
(.node 480 (.leaf 0x1731bba53d2af0190b985cc3aa17b0302e6202e61a8b304843761ba890059601f11c8dc003e248422e8b82410d28dd06e623e11c807834636d00f042bc0b8058dc86e21bc0dd8dc06de0241b6060803a2e8b80180636e0f387983ca36d1b607883721820060b8058060189104862fc120868c48002111f0bec04203aec2c83c36b1b50da46d03514ac4d9c6c400a02e8b42c866128d986ca3641b18bec6c43611af8d400b82c83c128123600da86d03661a31af86c434c00a00583cbb01204071041426f167870438000c1040d74018070281c0b62090d28b384881a4104001c3462f3003828bc0b6130c443ce3101af0d7451635c1ac85ea0b41c0b61901435b17b0d685e82f31ac8bc849a2f102c8b613014120d606ae3561aa88204fe35412400280b60600ebd4461b00ed05cc2e63500b985cc2e617300184a04ae6b98d3c35c1730b989303041748b985cc01212004b9ae629a4ab85cc2e617a8c105d22e6173019864052e6b989544a61730b98bc42e60010c105cc04a05048b9ae695712a85cc2e600a0ba45cc0321730052f511ae6b98aac3ec33d10787d46760130fa08340261faf12b82a2ad11a8d385562a81a680fc3ea33b01f886bb0ac098cf041c34c153883469600d1518a8801a2b82a0e07c34a1528d245bc2a211881205942da0240381f02e260b0c4561d81a40ce400222d15107e40382001ab98903471a30d1458a2bc1a20d0c68404002b084220322c0aac3ec33d10787d46840130fa0834026222f12c02a25516185cc3b00400b980046821730200322c2e6030c6c41c293153883468200d1518a8801a2c02a0307c17312a85cc2e60190b985cc00217300cae6202e6b98b0c64a1d81a00ad400233f10687440b020026b981a33816e0cdc4cc2da115011c59226102382e26036170cd84c8319107898466a01312f88340260d85c2a02a)
(.leaf 0x1e1157877c55c1dd0ea87703ea3b60bcc22bb01e2185cc7421730fe85cc2e61731da85cc00ab981eb98be3ba1dc8ee076e3b61da8ed069a3a303401e218be310ab446a2ac1558aa069a03f0fa8aa807e21aec3102694f0ea06187661730b985d657c201007ae6032e6210ec87623b01d78eb83dc0671d58ea405a090cc028ca3ad16b8eb04ea2d51d580b04e42600160cc258ca1808187542041018ea44022001d407bc026028ca092f326313989c438e2601d400ac4d01c20158ca182f3070e9c74c3a51d20e8c0c03a21be0e700cc2f8c42f0c21731d085cc3fa1730b985cc736173002ae62f2e6088e8073e39e1ce8e7073639a1988e640ca2f0c20885627513a09cc45227219880c03842680180c206856bb477838a1ec0f587083d41768e007902edbcc1c080161e1138877c3bc3990ea87703841ca0bcc221581ebb49a44dc3981cb899c38002912d0e4c0520705e058c826d1668e5872a26c12d00a059639001405e248c82e86f87281bc0dd8e4c3721b81c7860800e058c8018063921c887983ca3901c78e386de1820138c82e8060189c04de32f1c687004ce02f1360cb405ebb4181b8b41b61c606d03661c00d906c470e00a005aed1b812040e2c7143891c40cb470e3864ac49d80c81b8b4040663471a30e144062bc1a20e10706380031084220c0318aac3ec2d810787d47060130fa0834026222f13182a3821c08c8464038018f8c7863a2920308c03186c1c8b5841c2740e3883463a00d0e1870801a3182a1c81c37f16c0df85ac2b50ea8df441a2870318800986a0686146f61730ec07b82e600114885cc022b986cb980c1b00ed05cc2e62760b985cc2e617300181019ae6b986ac6f41730b98a282e60010c105cc01001064b9ae61851bc85cc6ee2010b9806468817302fae6212e630253d2b21861bc05cc2e603a18f87b80bcb98c0b986c)))
(.node 544 (.leaf 0x2090d28bb04881a4104001c3463e9003828bc10a3b9090846422210908083e41e20e10281084310a3e9023ef1f5107479a3e920e106c79640604190a3b9023710687e224a17588d849041920b0b9c10c228181189a2ff176106082e20820b10548204010428180389a3d89104863ea120868c82007711f0f2c0ee03aec3d83c23a105074042223711b00304101cf0060dc0a0040b103881a40c205902868895aa028bc40fe3e9020c8484091e6102080e406202901046c24c03f102370480109544a61730b98bc42e60010c105cc04a0c848b9ae695a20189568044011fb10007e636204089a3d8f83d09443a01950ca88d83500020e785cc0043d018b9ae623a1050fc45fe23711b00304103eb0060400a0f23c082434a2ec12206904100070d18fa400e0a2f03c0ee3ef1f68f507d03eb1e881c47c83cf0388f23c0e63b0fb07d43e71e68fa47c806d1e58f280da3c0ee3b0dc3f21f88fc07de2361f701e47d63d103c88a060e43888e841426f16788dc46c00c10409b001837028178922410d288f047e23e1e5807834623700f0eebc0dc0a09104863ea120868c7d207711f0f2c0ee03aec3683c3d21f30f887b83cf1e701bc7b03d70378e63b0ea3a0f947983db1ef0f287b006c11b0f580d83b0dc3a05e3e01ed0f207ba3d71e301a446c2370348ea3a0d60a0f644dc26b12f0f5846c02912d09640523a05e0a0543e81f38f987ca3e41e781d87943d803b0e2368de360f8c7c43e11f00f387be0751eb8f180ea380de350d23de13789b84da2361eb00bc4d825a0178d806052140f744d620a10488d846e01412c8820028348520600e1f30f907c47881ef0f707b47863bf006824bcc0a340ab85522a615687d478603d1540a8407abcef13407e3c21e088107803bf1008ef87763ae01e00a34024330ef45583bc16c8a8477603b1550b540763407e33096)
(.node 576 (.leaf 0x47124212048f446e23682788ec46f04f1425202a51120c8d4479240119c8ec09a23291d41345213a511462ae23c0a9855a46f15180f48e82a101e82a5107c1f91dc8fc47b23211d48e8097231098412e511461f930486242921090648223702908ce47605213e4e13c4d083c90220e15711b441a0152378a8c02a0993c0687a48023f91f88fa46523a828c8f84620519344c92e4b0ab48f62ac15591d054203f1308aa807e1e92e1d82644d22f116c8a844b12b82408a24500481244a84249917489045322d11148a208c221913c1184a91e4992824122008f047e45011c80784ae23700f042498400a11488b0455221113c4ae08921f0964112499280a11446022f91788ba45c225825488a45104a922471204609108b6242120895c48002122808e4042039200f83c45a22c91608ae44322782508ac43e04a118459124408fc8aa20a104895c46e01412c88200280f1120600e1ab12b05cc4aa2190b9806404617301182c0c2e60c8bdc8782f521d8bf80462f220f8d1009a0c09c0c8fa25520605cc4aa3440b980645e217303e0323eae600909087443921c0ba083e43711c90d40f6270423e8b84361b8894c37643517880906d818203d0fa2e00201a5667ee2554ab4b9c03207c1b100640fa1189ab984a3661b28d906c62fb1b10d846be35002e09a0f04a0488e84141d010888dc46c00c104073c018358280102c3ec1f510d079a3e921990c879642f0368f03b90e3710a479843121810bc85c08211b10b4104438dc4003423a105089844a23711b00304102240060dc0a0340b09104863ea120868c7d207711f0f2c0ee03aec4183c42c21590a8852411214109c84c3fa043908418fe3f0f344783cc11d0f2c84c06e11b88d80dc4183c3f01842510e887035c2361af867439e17480d0fc06012b988e84143f117f88dc46c00c1041080018100284310a)
(.leaf 0x4e12700c1c50225726f8a004fe30301c00e230a0bd48244b82100d4896441000712b86a000e0a1240b00427019809b89101c0133829490e44c052aed060525b253d2b21861bc05cc2e603a18f87b80bcb9af6b98ce95f26c135c9ac95e98fa5709aa4d10592f6becce5a06146f61730ec07b82e600126805cc022b98ceb980c4d426993488c84d1268133c99c2610588ce5a00c4c07584f01db26685ec2e605e4af131c0ceb9afab9960957266132c99439c4af13249904bb05a2fa2996057866452e1990fd131c2e600613087e400cb9960b98264ba25c92e096e4b612b92d496028a056124570041912d09664b24ae52c496095c0bd45ea2f9572f8192e929a4ab85cc2e617a8c105d22e6173019864ba6e6b992bc95c4ad4abd2b093a4ab4ad92a415c558a0552f71a9255065432a49c0d400084ec17300100e552e6b991a493047f24b11988ca09924a11f01324e952519503361320c6441e26124a004c4be20d009952171500a91f492a46324511f08c4096244918412c519504c07231710709d038e20d24480343861c20069500a87207126893249819b125c8cc0a913092501524d88e4c8262ab1320b6041e261155004c4be20d00987e4c0960a8710414330199870438000c104121c018070285294c20912e1238926259104001c4ae48b0038281514c53922091a44e230121c89809122e112c1225294c4912a48c248917c89448b22e023888c44504714c5392a47924c924491248095c9160a7247911814e0388c4711a20912e0b38488259104001c4ae2400038284909210898c4e62710e391844be02b13407080564c0720a81c2290e289a84e01c213405da3802670bb4720701c5289a44dc26b12f099c38002922609640520714a0a12448a13a09cc45248923080e438426801c92c06856bb49c066026e24407004ce0a5243913014abb41814922))))
(.node 704 (.node 640 (.leaf 0x49b4adc9e12ae30325485ee2e91748be0a0bd466b987e84c821310791bc3f20132368834026031420b82a19914b86643f41d10b980188de1f90032e6502e60988248802100d4896441000712b86a000e0a1140b00452129011ec8c851f28f02dca3626105b966600384c147492a4632451470a3651a244918412c601504c07223313208c841e261118804c4be20d0098384c02e0a9464a3051728b145498251427914481805917858976230289876045c4c000088b44c21f900e02258ae60991908c626413194484c2098230897c130589760985648a13a09cc45248923080e438426801c97606856bb522091a44e288921c898510287942c16c5294c4917e20912e086c434259104001c4ae2190038284902c0c1134a1c50d286142c4ae0b52850e4c16a4917e0c15a27019809b89101c0133829490e44c052aed060525c897889c25c22691304b2092283095c1241497203958509284141d2bf4db2831414a084a405f9725c158be485ca061ab10a895c350214251806403003958b981050228094009fe4fe26a93f49f84fa05e2fb5f1685e8cd84c831910789849f801312f88340265f05c5e82a4fb24c118c9144fa26713e491246105d9685e9301c8c5c41c2740e3883491200d0e1870801a5e82a1c81c28924c8c6066c28718a93e04c24f505f06a238a60993dc6324f618b93d49904f4106922417a298265781a1fa132084c41e2610fc804c4be20d00980c4c02e0a92284e827311492248c20390e109a00725781a15aed1c41050cc06661c10e0003041048700601c0a14a5d08244b848e249896441000712b93a400e0a0545d0704f124893c09de48722613b89d04b605c94a5d1245713b49d84eb27513a49d04e727312c41705d070572f827019809b89101c013382949c644c052aed06052558ccc91c4e527208209c64e226f92b01740600e558a0)
(.node 672 (.leaf 0x57b2bd1030af25781a2256aaee34406a1b06b8323e86643a42bb2bb07442e60062b38ed400cb981ab99a61fd1dc0acd2b03b50b9817c7ec01906c2e669ae63e06c0aea255aba15947ec5732b9158c1ae699a43e0ac2d610709d054e20d13900345462a20068960a860661514ab45552ae9510a860ca2ac954819466088679a02ab0fb0cf441e1f52ac804c3e820d009888bc5a00a954cab85392b09548a6c0c32ad94d0186679a0629a233c1070d3054e20d2ad80345462a20069a00a9a21f15846985602af956ca680d115115781a26181a608902ae1548a9855a1f515180f455054401e82abc598220ab446a55a1558aa0a880440fa95640881eaec6502626313989c4a8426012f80aca9253d01585c1802a669560a8c54c2ab0a88a920cb2a19520196181986699e5572a59504aa253d29f0320a8e53c06402a66992671528aa855029d1520a8e0c429b14d41886699e6718a27513a09ccab027213000c05445490180580685665883c4e220e2ab897c41a01529e94f802a09856069905562aa9550aa65432a4033caa453606799665188619544aa054f2a7151ca780ce29a953419c641886318494f0ea255e53e1730b9888045403501aae60baf60da53d2b29594b005cc2e617b4af4c7c2fab9af61d2fb32319114c86400354af4c7866a4fe029af60dafb2a0de0a623b02980c7c3dc0672960ea41601d2fb028ca52f28094b8a5a4fe29614ac626260057afb2a0ca18255f2ba27825f85ec2f64be18a8e702fbb986a2f0a63a01cf8e7873a39c1cd8e686623990328bc2982215a53d2b21861bc05cc2e603a18f87b80bcb9af6b986c52a27614a4a5033212d149c9cc52405585e288c8be1498a4a1e614d149071e0320bd4608154322f801ae938b2918e2471032d1c38e1895227603206e28010198c445365221878ca89cc30d0bd45ea0a028834be2e9)
(.leaf 0x5c22e09700b7e2cb22203907a05be07211a39116381544aa054f2a7151ca780ce29a953419c6418871184486242921090648223702908ce4760521c04e13c4d11688b245822b910c89e09422b10f812846116449be3e31f10f847c03ce1ef81d47ae3c603a8e0379bc3496bcb5c3792d68efc4020d82d48d101a6028d00c8fa5ac2d596a8b1c2a12d496a067658b0690d01f8fa2b8ee87723b82d38ed876a3b41a6958c0d0078862f8ac25520605cc4aa3440b9806468817303e0323eae60c969868c345162962c6883431a581000ac3e8ae0c8389582b209552b356300c958856001903e8be2b2e62006146f217312a88042e60191a205cc0beb9884b98322121070748a8420d0e88034a7c53d00682e0a80c6486643a419916107442e600629e87e400cb981ab998e22c10708ac54e20d11500345462a200682e0a836661560a8c5a52d20a88b465a22cf96841b20d9986b1ba5452ad1680aba5442cf9678ab259d065198221ba6807504462222ce074444021f15115b4036b981a079aa2a71531518a8a2a31510330a8859706601a1e9aa6d966cb345992cc165cad65962c216541ba6a9b66a1b42ad11a95685562a82a201103ea55902207abb1b609884841c1d215388343a200d1518a8801a0b82a031985942ad164cac25442be1648ab258d06d998221ae6e0aac3ec33d10787d4ab20130fa0834026222f16e02a5912c8163cb1c58d2bb9630b1458b06d1ae6e0fa220cf041c34c1538834b1400d1518a8801a6e02a2207c2ad11a95685562a82a201103ea55902207abb1a409962467a58819e1564ae458710696181b8690262b01a33e1a60adcabe5861580ad85442b50220ac0688024253c3a81861d985cc2e6175abf080401eb980cb99b05822c09600afe2a22bf15f4af857806a80c661b06b86146f217312a88042e60191a205cc0beb99b0b9832)))
(.node 768 (.node 736 (.leaf 0x3f21f897c07de2362fc03c07d65ea07808a061d875a582bee5f62fa97d07ec5f32f495a81de269d83e1d419917306645ca1f90b9805c5c81d100bae663ae6500b08b762e62ec94f43f20e32dc8b681c6031920b9d02e52eb8a5cb702da0e88384b6c46f07082e7400c5086643a419916107442e600629e87e400cb981ab99c619914b86643f41d10b980188de1f90032e670ae6099794bc85e32f114ec5c85e12f011c01d06398c5013e5d22ea9740ba854d2f0039cb9c48207398c6113e4e171cb8c5c52e216f88ac0e41ef976c1c8458e0440d45df2ef1774bb85db21e976878a2e10729103504e0e96d0b9229617016cc4ae046168073c08c451ca0102c5c82d88b7c4a25b0168011446c1a80229ca3582c0116e8a9e5d82e914f0b720e22a6974c1c46499c741ce54e29c1754ba45352a68308a665ce06119c629ce731758ba05b7243174cb6c0e024111b81c0741ce509485d42e812148d85ce24102708d046704e1ce731484e9764bb05d72eb16e45b40e82e996d81d0719c4709c05372b017445b25342998304abc2d506098a689cc25957c54a5cd16f0a88abc0481650b680906887c258985cf16b91ac9342d5234026c92e46604d9cc2593a5497305b84991330b6892e047164898408e258985485c5d22e89740b9e5332e703985aa468073184609384d911cb804592e3911088608b2df1158116479c84a1c85bf1e997187c63d02df01c079c3df0381c8399c83a915cb8a5b52e5915887c0df2e196cc1be4a1c8451ca5c41f09728b643df2e1837878c5b006f1c83a9ca35972cb945c92e4170cb660e52d80b401ca6f9bc2308a25b1691248b7a2c812b81185a048f0230542514e248b444765bc1f90b1c5a004511b0fb808a25040248f24901669124b8448f223023459644404694e2491e720b307e05c11ea8fb85960721e88f400e4248f2720e6)
(.leaf 0x25b16917e4be42c812b81185a03eb023054250f23c0910bf241820b895c5d060520917d00f20388c269d823a1050a3c5f423711b00304102f80060d60a0042788244b82f9122096441000712b8bcc00e0a0542790c2d111d97c47e42c7168011446c5ef022894100f0780fc87e25f01f788d8bde0f01f597a81e022818770e223a1050fc45fe23711b00304103eb0060400a1e03c0fbc7da61c30d8facbd40eb30a18680e2780f0769e23ec1f5186479a3e930a01b47966180368f03b9e2370bfc5d83ed1f608207d60781f498500f00600e758da61721a1858c2a6142f3984c81e6120789d6369d24108244b821b10d096441000712b886400e0a0540b03025b1691844be42c812b81185a02fe02305425030270b444765f11f90b1c5a004511b184008a25040270f221719486ac4ac2570d408505d401900c00e232e61190908464222fe984083e41e2fd90281d8270f23e9de3ef1f697f0c1e3eb2fd98388666090758f23c1de439038c1a40c206502868895ab040d101d43e9de0c8fa60c3058ddec14609304181c85c6060749de438fa400fc87e241820b88d85d060520917d00f22281826908960afb97d8c085f41fb17cc85056a07789a420f83fa5672c22554ab55a803207c1fc80640fa3e0feb984a25b169180cc042c812b81185a02f802305425004278b444766011f90b1c5a004511b0bcc08a250402790c2f721e0bd48762f30118bc883e34402689e430323e9800bfe1ab12b0b4039e2ee124006409e2308ab984625b16917e4be42c812b81185a04200230542510c428b444765f11f90b1c5a004511b17bc08a25040429e04242119088bfa42020f9078bf640a07610c428fa778fbcbe05fc2f717bcbf60ee2f517e81dc429e0779da24b2fc89285d6257124106482c2e704300e230462697c8be241820b8b4082c4152fc17d010a2308a269d8))
(.node 800 (.leaf 0x46924c19389e665a32c83e8ca064807d1f85e9f27d99445b84991330b68ca0047164898408e5e8987d85c28913a0c60cb028718a93e05444f505f06a068a624195c99865632a8e70ca8653264192c1f8be8a67c1784f732913d8ca24f526413d05b465005e8a6241782393cc93249819b1940c900fb13092501f65e08e4c82625b16918b0c4c2c812b81185a06420230542514e288b444766463228b1c5a004511b0ca808a250402883423a105089844a23711b00304102240060400a0340b1230922644318922ca1e64331698f811c5314e5f9ea4ed27618b89d4642316939c9cc4b105c14e289eabe1904c8063f4ac98f8a1463d31d18f01e65f9ea56af863b259a5812b94b131d25702f517a8791eabe2f8ba524cc584e5272095c9b802f18312b014e0388c5c0a062925718a12af4ac282189d2b696187a970282f9bde5892b72784aba58694217b8ba45d22f8be6f719ae630110e8a6035c236182067439e17480d08a062f5b9896c5a449231c8b204ae0461680c3808c150941c0a42d111d97fcc702c7168011446c30c022894100a4010c445365221878c389cc30d0bd45ea0a01c0a4be2e960231b8a6035c2d013f8c2835017482908c22af5b9896c5a462c3130b204ae046168189008c150947b1742d111d9894c682c7168011446c4e9022894101741c18cc9226323189890c3e63031698bc11c7b1747a1ea4ed27618b89d44e9316939c9cc4b105c1741c1eabe124cc5849126e895c9160f6315987c1ec0388c4717062631293949c82d031593889be4ac05d08c229702818a850630714088d89be28013f8c0c07022818282f562925718a12af4ac282189d2b696187a970281e4bdd720b6230218096c05a004511b086408a728d60b03023a1050c005fe23711b00304102fe0060d60a0302708244b82ec122096441000712b984000e0a054270f2)
(.leaf 0x3361320c6441e26124a004c4be20d0099f6171500a99f092a46324511f0cf6096244918412c7f1504c07267a33c99e0a3a64733ba5928f84da07f1ee4c96e4b08244b848e249896441000712b922c00e0a054531ec48824699d8cea48722602d8cda67404894a531247e9230922673225122ccda08e30f99c811c531ec7e9e83332471234918208243829891666d0530180396c4719c4ce066f33719b49b296430f19b01fa5b11c5a9e62d111d9894c682c7168011446c48b0228941014c5388e841433019988dc46c00c104190801810028538a263419813949c823626e00bc60c4ac05388a0617028082488032c195896441000712b8ca800e0a114288345b42e48ca46505b312b81185a0224023114728340b08e841426f18908dc46c00c1040c38018100281c0a42092200bbc49c259104001c4ae30c003828450a40108b041c22b153883445400d1518a8801a0b82a0d87c65815299485bc2a219a81205942da0240361f0a826075044629f1a5074444021f1510c58036b981a1a89095f26c19accd495ecaf65709aa66707c2f6beefb7e1408a0265b27f93f89aa4fd3309968178beca87e152963b3499a12c66673331994cc651f07bafb7e1666011a493066424b1968cc666224a14701327e15260150957cae89f52c517b0bd85f4ca895d8beee6be8bc59195c99865632a8e70ca865326414541f8be8a65917865116e12644cc2da330811c5922610238a8261521713dc9324f619b0c4c99066013092501522988e5e02665f15299785bc2a219201205942da02400c1f0aa260c8c64453219000d52bd31e18e93f80a6bd8aabed7c65116e12644cc2da18e811c5922610238aa2617c170750cba29f32e07e444031a16d0a1c0aab98901a88e502280996c9fe4fe26a93f49f865a05e2fb5f1f85e996054a65216f0a889f80481650b680905f07c5e898))))))
(.node 1248 (.node 1024 (.node 928 (.node 864 (.leaf 0x9584b089552b356a00c81f0d1601903e8be6a2e63e1a34d18255aba1654d1668a2b9158c2046a1b43e0ac55f1529a205bc2a234a81205942da0241a21f0ae2616246985882af956cae403f1510cec1a26d01a2b09068716e1a244cc2da1a5811c5922610238ae260381708cc4c8232107898446201312f88340260e05c0b82a2c319b876045c33900088b44c21f900e08023ae609969868c345162962c6883431a101000ac3e8880c8b055f1529a205bc2a21a101205942da0240881f0b02619705b86941330b68682047164898408e2c0980305c2c332f0760d262b50008cfc5b41d102c080242e6239a48b0a5392b099fcd226903431a3818680a06811b855f1529a205bc2a234301205942da0242061f1b8261a3cb2058f2c71a38aee58c2c5162c1b4811b83e88868716e1a244cc2da2c5011c5922610239b8260881715846985852af956ccfe1031511a182066181a6d09068d3460956ae85953459a28ae45630811fe6d0f82b1624d105883439a18ae458716d16181b86d0902b08e33e3448adc5565861580ad84c22b50220ac23880098ce0bae3372dc0b684540e12db11bc1c20b9d00d9423361320c6441e46f19a804c8da20d009836508a80a875066829f119874444021f2378c58036b99c21a82631710709d054e20d33080345462a20068a80a9521f196054a65216f0a889280481650b680905487c540984f713a13d8cb031326419805444940548a606978240c984c832510791bc6480132368834026031422a82a31710709d054e20d18e80345462a20068aa0a97c1f19445b84991330b68ca0047164898408e540987d85c4f324c926066c65032403ec4c249407d9f42393209896c5a462c3130b204ae046168189008c150947b14c4933161244c6625724583d8c4861f07b00e2311c4711a493067e24b1920cfa09924a11f01327c9f67f150)
(.node 896 (.leaf 0x3110f394886bc35d2730d706b217a82d0702daf8050d6c87835a21d8bcc6b22f220f8d100b22d90c050fa6b43598d586aa2d013f8d5049000a02d88c22af511924059a4492e1123c88c08d165911011a53892839c82cc1f817047aa3ee16581c87a26ad0390923c9c8768fc87e23f01f788d87dc0791f58f440f222818391d65c22e09ac8d622cb2220390d5a6b007211a3920c8289444fc1950ca88d835000213b05cc0043d062b9ae66ac14d879853442d1b60a642f51820189000d006ba5aaca4a1e614d18f071e0320bd460815456af801ae925520605cc4aa3440b980645e217303e0143eae60090d8d542530dd98185e20241b606080f43e9000080695ccaba55c2e617a8bd45d22e61730bdef8052e9b9895481817312a8d102e60191a205cc0f8050fab983255f1529a205bc2a234301205942da0242061f1a02615846985852af956ccfe1031511a182066181a618905452ad1aa4aba5443540328ab255206519822208681a9cab85392b09548d4c0c32ad99fc186821a080a0633c1070d3054e20d2ad80345462a20069a00aa061f1a94b406a4351960cd446a12a91a042086c9948018668716e1a244cc2da2ad811c5922610239a0261a2170aac4c833d1078984d2a01312f88340266885c2b82a589344962055655b2b900fc4c233b0689b4238ac098cf041c34c2a1083469600d29f14f401a2b82a0e19234a2dd8d24bb253d118838cb722da0718386482e740b0c4561d81a40ce400222d29e87e40382001ab99c62ab1320cf441e2611a1004c4be20d009888170b00a8c6c41c2932a1083468200d29f14f401a2c02a031926a034f8dded3c5a134e9a70d346960801ac6e8fa811a6cab85392b09674d346992ad9a381866e9a0811a269834b9030af26961a2256aaee34407f8fa810323e9a3cb2058f2c71a38aee58c34a962c1b4811a23e8ae)
(.leaf 0x3e31f11be8df23ce1ef81d47ae6f703a8e037a12349b94df03691b41ac12ca3671fc80280ba852121984a3fe1fe8ff07f66f71fc8fe06be3500402123484a048f644dc3981cb8f5846c02912d0e4c0523a05e058c83de1378cbc71a2361eb00bc4d832d0178d80606e2d1bd87181b40d988d86be1b11c380280163486e048103ef1f69870c363eb1e883acc2861a0388f23c1da789bd4b806f43799110de408b2df1b04116839c8858ba5bf3789bc0dde6ad2df1bb8dbc6ea0381c8768ba841bb4d864b23611b04dd86c035b85ea214858ba190146ba3759ae48166ea35ba56adaa2f10848ba84014121ba4dd06e74abd874dcc95e254d2a421679a0c552f76e53721ad8d6a6b0254cd9c7ec00a02ea0c82af73e1b88dc26e036f9868dbc6dd36d1b580de769e2840e86dc1e61b6c7bc61836d1b6446c6d30361e2370e81c1b60dae4082039b58daa6d411b09300d2840e8120043d91480a3c51c6d311b0a3051628a01b8e81c004191b48da2255b6817987ec3f6b658d88210829d23e0f46cf3671b34d986123659b28d9023603a1d2410f41888e841426f16788dc46c00c1040d74018370281c0b66c91418a085022363640a004fe27701c10406062bd524059a6c7363123cc5a6c51659b0411a538927a8ba6c4361a580d846c131d1b00d6e17a8831ea2eaf805124c9244e535f895c9b802f13612b014e0388c5c0b462935f18a12af4ac282189c95396187a9702d2f9bdcb307e06bd35e0fb85966bb2fd9ae00e4248f22e9de6ba3069ae48196b835ba56ac103440828ba778143e8fc87e241820b88d848060520917d00f2228182c90836b1b51ad8d6a351254cd9c7ec00a02e8b42caf73e2582bee5f630217d07ec5f321415a81de2c9083e0fe25b1691248b7a2c812b81185a035d023054250702d8b444765bc1f90b1c5a004511b0bcc08a250402d90c)))
(.node 960 (.leaf 0x7273931100e4a66c3921c8cdcc49c08896a79844551c88e4272038f9a5868871e38d9c5021e3ea04300cc71d2b01c705b268e38d9c68abc2d5060a04688cc259a34d18255b8c9654d1668a2b90e8c2046a1b43e0c45891a61c60abe55b2b900fc5442aa0689b4068c4241c5ce2c66b38a9c512bd95c388999c21c300ccbedf871316b9c489342d53889c4092e65a04d8cc259f8549c3c74c70e1d20e8c0c03a21be0e700cc3e0c4be8c26572661958caa39c32a194c99051507e2fa309645e13dc9324f619b09c899066013092501523088e5e0265a61a30e1440658b1a20e107063800310fa220c031957c54a5cd16f0a887060481650b680902207c318983821c094c86403804af4c7863a4fe0308c031afb5f17305b84991330b6863a047164898408e318985f05c37f2e68df8b982b50ea8df45b42870318802406a2394dcac05d116c94d0a660c12af0b54182881a2730965cf16b91ac9342d5234026c92e46604d9cc259f2549748ba25d02e794cce1a0e616a91a01cc87982871362063848b1858a7031008b10a3c04002080a598320e06a49541950ca927035000213b05cc00411154b9ae6254384094c37639312906e071e182011030568020196bce0e3792d69c1840204234e8d1021a029ac0c8fa94f4aca5652c01730b985ed2bd31f0beae630074becde0e0a3b03820c7c3dc0363331c0c2181d2fb0296625520605cc6ee3440b9806468817303e0323eae630253d2b29594b005cc2e617b4af657a2fab98c0bdafb1851bc85cc6ee2010b9806468817302fae66c2e630253d2b21861bc05cc2e603a18f87b80bcb98c0b98ce7023809c00dfe3df2df1bf8df86fb0351c83a8ba401be47b443137e8f5cdf806911b0db40d23a8e84001637235506f03766fb1b780906d818200e8ba40006019ab03ce1e60f28db46d81e20dc86080184001601806)
(.node 992 (.leaf 0x7763ba9c80e3e7741a21c78ede71408a1b08b0c08a9dccee47712e91dc0ede0c229997381848b2208a9cc71738b1db8eda71418fa570ed275b0898c08a8ce891db0ba076b3b51738ed27682341d541388a9cc891f27673b30956eca7641fb1d8ce1676008b21a800f8879c3cec470e3b09d800c075f3869d2c22a3e21ebea1c75e3ae9348eb875b2681d68ea846f04f0ce8900c511d64eb07573ab1d54ea875333e9d40134891f2511fc2c123c0b0057e46f15f0af48e82bc02180c51084221d48ea247b2321d408e874f33d898412e511fc22130963ba71d34e9874b4af12a6c947460892fa872187b866452e2bb15d131c2e60062378ac800cb9a18b988274a3a49d20e8e7462379d14cee7440512187b8825b91a493067e24b1198cfa09924a11f01327c9527f1502ab1320b6041e2611c1804c4be20d0098884c0c60a8ae08f62b71559d105602b61308ad40882096e200262412200dd06e645011c80784ae36d00f042498b80589108b62fc120895c4800212280bec042039202c83c4523a19d08a1844f12b8224e7a3930449264a016569d04e8073f39f1158e7a73c2df1ce81104a1c8568ba1be38406f03763930dc86e071e18200381656806019cec7221e60f29ce871e38e1b7860804e568ba0180645a22c9ce4e7044322782508ac73604a11845912850d80e6e1b40d9895c6be1b125180280160f112048104a8253929894a73625192892ca27605691285010199230922673225122ccda08e22319c811c5314e7ea0e20912e0b38488259104001c4ae2f3003828490b6131cd4e6845b39999d04ae7323969140120491fa132227313981cbce5c6723969cb0de47290461fa83a2285894088024f127114049a01e12b893003c132221200472b39512e096e72912b9ca0dd828a044a228580419092c8b624a124895c490247392091404c0396a11844)
(.leaf 0x7bf3df1ef4f787bb3da046cf607b108da328c230bf0f8c7c43e11f00f387be0751eb8f180ea38230350d23de13789b84da2361eb00bc4d825a017afc0605214098c4e62712a1098075002b2a494f405632860bcd9a27513a09ccab027219880c05445490180c2068566587cc3e41f13c407bc3dc1ed2d19c1801a092f3029ac5572a59eb8f4453d2d18320a8e7a60642f3669ac670f08f5a2043d61c184027ab3d28eb818e029ac0922a7aa3d49ea0f4e7a63d29e90a9a5ce0631ac6722a7387844e21df2ab8e643aa1dc29e95b42f308856079905713d195bcadc56d1da95b0f403f906b01e640be8a1e88aa07a12a7151cf400ce29a953419c641888a1842d610709d054e20d18e80345462a20068c60a872660a545282932a10a4852202b2a494f40561b0720322e79f3cf1e74f382a22a49e6cd507910658726622e821e68f327983cb94f4afc7963c81dd01900322e6c22c7953ca1e4cf247913c81e3cd4c77006222e8222c880a244e82882ac0a1c4f42861511e2c0721a81a1a1b21990e90aecaec1d10b98018f143b50032e61a2e6869508f1c78d3c61e2cf147893511d9022e1a1b286a006a72ae14e4ac2552353030cab6534061a0868220688a7853a1f13c40a703dc1ed2d19c180681d036029ac3b23c38ec0e083ae0f700d8f047030500248a80a599e18f0a7843c19738f047812411dfc13e8a9ce5994820638488104067031008800efc1ef00980a59824bcde00ef048123d1dfcefc09e23b11bc13c59948bcd443a73b11df4ef83f90301d7ce1a95d88a8be8a0bc899318ef64c43bd25767364c23bb93001662f2260893c7792429de09064823bb82908ce4760522264e13c4d0ab88f02a615691bc78603d23a0a8407abcd443407e1e1240877c55c4c00ea87708de3b60bcc224f01e218ab48f62ac15591d069a03f1308aa807e2192e31026))))
(.node 1120 (.node 1056 (.leaf 0x3ef2f817b4f843eb1e883b8bd47c00770f23c242900fbcbe05ed3e117bcbd40ee2f51f001dc3c1e0902403f21f88fc07de2361f701e47d63d103c88a060e477096c5a45f92f90b204ae0461680fac08c15094780f03ef2f817b4f843eb2f503b8bd47c00771e03c240900fbcbe05ed3e117bcbd40ee2f51f001dc3c1e0902382442fc97c07de2572f783c07d65ea07800e231dc770fbc7da3d41f40facbd40711f20f3c0e2780f08e0ec7ca3e59f24f8c7c03e20474f887c308ea40902448f1f28f8240e3df9f00f881193dd9ed0232902388f2367c22f69f2cf945ea3e00480f807c40901dc7723a8c9f1cf9a7c93e31f0cf6c11d3e21f0c23a8fa448fa3c7c73e29038f7e7c33e20464f767b408ca448f23c8d9f1cf8a40e3df9f0cf6c1193dd9ed02328fa3cbf6367b93e49f20f8e7b63da847cf867b608fa348ea348c88e84143301999ebc46c00c104121c0183a0285294c23a10509bc59e7af11b003041026c0060e80a05e249edcf7a7be3d99ed0f761183d89ec02308f2368d8e87bc1ed1ee87bc7b03d885f846c3d60bf2363a0e8528f644dc26b12f0f5846c02922609640523a14a0a1243de19809b89102361eb029490e44c052afc06052489f28f967c93e31f00f6c11d3e21f0c23a90a408fa447ca3e59f24f8c7c03e20474f887c308ea4090244911f1cf9a7c93e31f0cf6c11d3e21f0c23a8fa448fa447c73e69f24f8c7c33e20474f887c308ea44912448f1f18f927cd3e39f10f861223e19f102448ea3a8ea323d21f31ef87b83cf3dd81bc7b07b0037a383b2363a1ef07b47b21ee9ec0f6217e11b1ebc2fc8d8e83a0287bf3df1ef4f787bb3da046cf607b108da3237a30bf0f744d620a10488d8f5e01412c8820028bf0520600e7b73de8f88f667b41e70460f623d708c2fd8d8ea3a1ef07b47ba1ef1ec0f6217e11b0f582fc8d8e83a05e)
(.node 1088 (.leaf 0x3ef2f817f0bdc5ef2fd83b8bd45fa07710a781de930bfc5d841820b882082c4152fc17d010a0600e269d83ef2f817b4f843eb2f503b8bd47c00771e03c24c900910bf25f01f7895cbf00f01f597a81e00388c761dc7f73fb1f9cfcc7f43041f94fc87e2092a4e958fa93a014f8a7fb3ff9f0cfc88043dda00424695a3c938ea8034010ddec14801304181cdf8606074a4e3a8fa401fb8f927ed4001facfbc7ea3f99f6c25692a54752527b73de8f88f667b43dd8460f623d708c23c8d8ea3a1be47b44312180f5cdf806911b10b40d23a8e84003423a105089844a7af11b00304102240060e80a0340b1ffc7c47fe37c9eecffa0751eb9bdc0ea94a303f8d242510e887035c2361af867439e17480d0d206012b99ff0f967fb3f71f00fc87fa3e21fd02549324093a507ca3e09fe4ff07c03e20464f767ef08ca408e250921fdcfec7e73fa9fd0c107e536f1f8825293a503ea107c22f69f2cf945ea3ee0480f807eb0901dc7724a919038dd640c2059f8868895ab6a8bc40fe3ea100c84823a10507404227af11b00304101cf0060e80a0040b1fc8fe26e03f81fbcdbc6dd3ea9b5823094248840e87d81ed0f6c7bc7d63eaa59646c6d30bf2483a0e81c1f507c47d33e91eecfa27d01eb9f3824891a30748d26d23688956da05e61fb0fdad963620841d4748f83d1b3cd9c6cd3661f38d966ca36408d80e8748d23d0626c91418a085022363640a004fe27701c0d206062bd5fa4fd07e73f317e8c107e53f21f8824a77a4c3ea4e40e3f190308197e21a2256ac103440750fa938323e8f487cc7d91ee0f3cf7606f1ec1f580de8e0ec920e87d81ed1f5c7ba7d63eaa59646c7af0bf2483a0e80a1f507c47d33e91eecfa27d01eb9f38248918de748d223a1050fc45fe23711b00304103eb0060d60a0f23c08244b82ec122096441000712b97bc00e0a0543c1e0)
(.leaf 0x23f22a882841225711b805101820800a03c9801803a07d04081c412a07503213240ca0542649a26899a6681f40f207103081d40c84c900e81509926847a6697a08d04881c412a05503213240ca05426499a6699a6682340ba07103081540c84c900e81509926697a6697a095038824411a06502a13340aa0642669926497264452409116d01e80b12b84c101a4500981269884249a04501080e22d201901a12c221913c25898a5e49928814409a04902281040584c500c80d098a58972609609108b6242120895c48002122808e404203a600f83c45a22c91608ae44322782508ac43e04a25845912440fbcbe05fc2f70facbf60ee2f517e81dc3c8f077a4c3ef2f817b4f845ef2f503b8bd47c00770f07824c8e1ff0f827fb3ff9f00fc88043dda00424693238938ea3d21f30f887b83cf3dd81bc7b03d7037a383b0ea3a17b8bda5ec3ee97a8bd25e83ee1f6c24c761dc752527c21ea1f047a45ea3ee047079e7bb08e1dc38a52379ffc7c47fe37c9eecffa0751eb9bdc0ea948de3f8d27e93f41f9cfea5fa3041f94dbc7e20949de768fa8408e84143301999ebc46c00c1040cc80183a028178a23de1980cbc65c2361eb00bc60c32d017afc0606e281f1cf8a7f93fc1f0cf881193dd9fbc2329123c942487b73de9f64f667b43dd8460f627d608c23c8da483a1f18f927cd3e39f10fe61223e19fac2449523a92a4623a10509bc6247af11b003041030e0060e80a070290fbcbe05ed3e117bcbd40ee2f51f001dc3c1e0932407fc3e59fecfdc7c03f21fe8f887f409524c9024e959f28f967c93e31f00f8811d3e21f0c23a9024095a3c7c22f69f2cf945ea3ee0480f807eb0901dc7724a951f08bda7cb3e517a8f801203e01f10240771dc9523223a1050fc45fe23711b00304104200060d60a10c4288244b82ec122096441000712b97bc00e0a054429e0)))
(.node 1184 (.node 1152 (.leaf 0x83041a11ec8f482e23a04dd05e46f09b9449c888510ab48f655a15591d0a8804423795640881ea6e6502648341f20c506c84923b04e106482e09c148bfd449ca0c106847b23d20b88e813741791bc26e512721f9444862429210906482237029109247605213e4e13c9c20d906a834419a0c905c13941da0bc2729c2789ba702ad23d8ab055647415080fc8de2aa01f87a9b87609a11108a83f424210907813d41e20e827aa0280a0a8284441c20fd07296641e04e905483709d2809fa829da11108a83f42420e907813d41e20e827aa0a82bfa8284441c20fd07283741e04e905483709d2829da829da11d08c845422210d0841404b320f02809f27c9ea7484841fa11508883c41d050507483c0a0a7a9ea789ea12107e84542220f107414141ba0f02829ea749e27483041a12048f482e41684dd05e46f09b9449c82a5120cc8d447924020a505e09a23291d41349ca6c5114683641aa0d106683241704e505282f09ca709aa6e4d083c90220e15720b441a0152378a8c02a09a6e0687a826410204c96681d40804b90328060972689a26299a08904282040f987d03a13440ea0642684711c972642092200bb048880c104001c4ae3e9003828498f03ba069048813259a05502012e40ca01825c99a6698a6681a40ba04d01481540804b900e80609726697a6297a06101281740b201d02a12f222201c25e9925a9725a2092200b3848880c104001c4ae2400038284989210914902445b407a02c4ae130406914026049a623b92681140da03902880640684b102080b0962629992698890488023c11f914079601e12b88dc03c3b9263702824422d8fa84822571f481dc8a03cb03b80e980da0f117504e45340a11148a208c408202c1184aa6849a62452409115501e80b12b84c101a80c0981269882849a051026812408a04101613140320342624625c98258)
(.leaf 0x85c42da1690b2810227a1610ae8560a3118a291279a154c8085442998bd0a485131d12c4284a19eaa22f8850259a5812b94b131d25702f517a879288be2f8ba593093082b27991990540fa24a19201f49f9529d9503361320c6441e46f24a004c8da20d009952509500a993093082b27999210540fa32819201f49d9509d9f631710709d054e20d32800345462a20069500a9f61f126893249819b125c8cc0a923792501524d9c27d02664c24c20ac9e664841503e892864807d2767da7654196054a65216f0a889280481650b680907d87c5409864c24c20ac9e664841503e8ca064807d2765426c7d93cc4e849832c1940c900fb15112501f67d01a7d09023a1050cc066623711b00304106240060400a1ec53082488048e249896441000712b922c00e0a1145314e633248a084c4648b30f823888c81d04714c53a68478b4447662531a0b1c5a004511b122c08a25040531ec633248a08504462430f8238c3e81d0471ec532689a18cc922821411122cc3e08e30fa07411c531ec9a2686341981244c6623624583d8c4861f07b08a0611c4711a493047f24b19208ca09924a11f01329b1f65195048c248917d05048b22e0238c3e44504714c7b12a9a20f508a835420210906413c41e20ec278bfe809cafe844422a0fd09084241e04f507883a09ea80a02fea0a11d08c845422210d08414042120f02809f27c9e27a2ab1320b6041e46f155004d05a20d00987e510960aa0f508a83542020e906413c41e20ec278bfa829cafe84441c20fd07283741e04e905483709d2829dafe9da0f507083541620dd06413541520a426abfa769ca6c839415a0e0c9882a41b84ecc9082a09da747d26a7d0aac4c833d10791bcab20134168834026221446802a83341f20c506c83b41784e106482e09c272bf9449c8ab88f02a615691bc54603d23a151007a0a94466088))
(.node 1216 (.leaf 0x963ba71d34e9874b4af12a714c7460892fa7c218a69d291107484439d188de7454431d101448629a2093c88d446222c90688a44322250764760a729aa893c9c0ae08f62b71559d105602b62378ad40882093c2002695f26c19ad14695ecaf657113c8a207c2f6beefba82284cd28a044f999d13c89d32ca27029ebedf8a827e89344912048f4891416a24111c46f09b944a702a51223c8d447924020a511c09a23291d4134a726c5114688d446222c90688a44322250524760a729aa613c4d204503680e22d201901a12c408113c25898a6649a94209220086c43480c104001c4ae2190038284982c0c1148e8650d286113c4ae08939e8e4c11249a940c15a885442220d0ec88240822050a487f0a2a66a5a94a221cd0e4854429a1c10a485131d12c4284a5a88a22f888043918fd2b287f39e98f4c7463c079a94a215abe20610cc87e31021910da8634271874296a4a84a41e445a43e9ce50f886c22785290f67360a5258a4112be485ca061ab10a895c350214251806403003912b981082641021e901481d40804b90328670972689a28ca3a1e50f087743b21d503287442921c02929a286a3a8887343921c50a68703792144c744b10a428ea2216be208904282040f987d03a86f425a1902684711ca2a84209220084035280c104001c4ae1a80038288882c0121ac9664b24ae52c4dd895c0bd45ea2f985af8192e9452430916d0c085f12ba1790ba450098126a304c88a1a90d2868397219d0ba72c3791ca4258a328e88a1685c42da1690b2810227a1610ae8560a3258a291279892c8b624a124895c490247392091404c03912118447273931100e4a8563921c8cdcc49c08891279844551ba4dd06e74abd874dcc95e4ad92a4216799e4552f745d413914d0c4445228823102085f04612a9a126a311490c2455430217c4ae85e42ea03026049a8c0a222)
(.leaf 0x4f313a1260cb065032403ec54449407d978069f42418cc9228213119890c3e08e30fa1d411c7b14c9a28681f410207103081d40c84c90328820992689a266a5a1e50f087743b21d503287442921c02929a286a5a88822410a08103e61f40e84d103a81909a11c4725ca4a08904282040f987d03a86f425a1902684711ca4a84633248a084c4648b30f8238c3e87504714c7b268a188e841433019988dc46c00c1041890018100287b1742092201238926259104001c4ae4e9003828451741c18cc9226323189890c3e63031698bc11c7b174a19ea63419812449ba23624583d8c5661f07b08a0611c5c0ccc91c4e52720820c564e226f92b01740600e5c0a08a145d22811708a244f22dd1688c20a92fba82a0a0258f1748c54622288ccc966c609dfc29abeea0599488b6461a2f50808c2460a30107883b0a8aa0a0148bfa55f2ba27d4b145ec2f617d32a25762fbb9afa2f2838a945422fd08889745322951628b00a01f0a7aaaaa1e00ef047b23d1dfca3c09e23b11bc13c599480e14448341f20c506c83b23b04e106482e09c148bf9449c88cc4c823210791bc46201341688340260e1440b82a8be45e9de09068bc3bb8291076476052283aa93c9c08c0a261d8117130000222d23787e40380893cb982695f26c1db917695e98fa57113c75b0a0ef6becce8922851748b945c228913c8b745a22b02aabeea0892a68b645aa2a107289c45a22cd0548370aa2a09faa69da0f50708b241620dd15413541520a426aa9a76a726c8a9454229d088897453229516288a0a99f0a7a9aa620e5056838326225116213b32420a8276a79f4a61f41fa132084c41e46f0fc804d05a20d00980c5102e0a866452e1990fd131c2e600623787e400cb9a18b9826759457a2b915a8ac3aa22ad15489109c224a9944a7224d12447b23d22448e889044711bc26e5129c22144)))))
(.node 1472 (.node 1344 (.node 1280 (.leaf 0x8c643c220d0ec87540822050a487f0a2a68a1a94a220a1042827413187c88a86f425a1b02684711c462904523a19d08a1844f12b8224e7a393044926a50165691690fa73943e21b089e14a43d9cd82944629044af97313981cbce5c6723969cb0de47290461fa7a2228598cc922632318922cc3e63031698bc11c5314ea19ea6233112130c4061f42583d0a0861d0a191c5c290792154c8087142998bcde485131d12c42907a1ea85af82ab1320cf441e46f19d804d05a20d00987e510ae0a8ab48f634e15591d069a03f2378cec07e21a6e2b02683d422a2c908083a45504f107883b09e2a6a0a9cbfa23d07c83141b20ed11c13841920b8270a72fe5127284841fa1150888b0452050506e83c0a0aa4aa2a29d210107e83e41ea0f107617f41ba0c82fea8a749c26a2ab1320cf441e46f1a1004d05a20d009888510b00a88248802ec122203041000712b8ba000e0a1262704224422d8bf048225717400848a02fb01080e9809a0f204503680e431201901a12c408217c25898a6649a8c81a41221e901481540804b903286709726699a8ca3a095038824411a06502a86e436a19026699292a2a842092200be448880c104001c4ae2f30038284989e1322d916a8a841ca2711688b341520dc2a8a827ea027664c24c20ac9e664841503e8ca064807d27e542767da11107083f41ca0dd07813a41520dc274a0276bfa76839415a0e0c9889445884ecc9082a09da9e7d2a87d20e505683832620a906e13b32420a8276aa1f49a9f43361320c6441e46f27e004c8da20d00997c5097a0a91a493064e2799968cb20fa32819201f47e17a9f9f631710709d054e20d32800345462a200697a0a9f61f0a2493231819b0a1c62a4f823793d417c1a9c2298264f718c93d862e4f526413d041a65005e8a60997806993093082b27999210540fa24a19201f49f9f69d950)
(.node 1312 (.leaf 0x8e846ca384af68d646b857119a8cc0ae2be3fab4ad15ed1a08cf467233519815a466232c2b4ae2b2abaae26313989c4a8446112f80aca9253d0159301c82a669e7ca968e747594f4a9215e471a3902bc1c99a66abe8e6474a3a91b68e447185751ae8d60ae99aafabe3f92284e82733cf92248c203929e95240724b01a15abc5572a5a39d1d653d47285791c68e40af02a6699aaf9528aa88ea47715211c60c429b23b01886699eafab620f1388838aae25f1068054a7a8e500a8261581aaf23ad1d48e9474238d1c815f476235c2beaf188aeac079f2a5a39d1d653d2a485791c68e40af0606699aafa3991d25504712390a8e15d46ba37c2ba66abe672b427513a09ccf3e27213000c0a7a54901805806856af23ad1d48e9474238d1c815f46b235c2beaf2baaeab85512a8153ca9c54729e03391be54d067190ae98c6123611b88dd46f235519a159466a3542b23f8fe3f8fe8d8469a3751a88d146685611908d10ac0fead8feada3611b88d02bda35519a159466a3302b23f8fead2b48d8469a3411948d146685611909670ac0feadab462a3791ba8dc46c23351aa07f468a3340feae2b0acab08de46ea3711b08cd46a81fd1aa8cd03fab8acab2ac95ed1a08cf467233519815a4b3a32c2b4acab0abaae46924c19389e665a32c83e892864807d1f854a7e5422d916a8bd41622711828c741520a4298a827e5226c64c24c20ac9e664841503e8ca064807d27e5426c7d920c8d447924020a48ec09a23291d41345226c5114664f3272254c9864b3251924c9089409f9f05e2ac7d22f917a778241a2f0eee0a441491d8148a0eac4f13482c41591a88d289441484d8c9046509b2ac7d1344ca284cd28b944f999d13c89d32c9d542acbedf8891f2963ba71d34e9874b4af12a6c947460892fa7c2187b917504e45322d11148a208c408113c1184aa6849a94)
(.leaf 0x57b48f9030af27741a2256aaee34406a1b08b0323e86643a42bb2bb07442e60063c50ed400cb981ab9a1a91d476a3691a88ec4b445811908d10b02ccadb00ada4712368f748d2434aee91948b23e82d48b3003eac6918469a5a522e8d148b24551908f60b4b00adac6b124311ba968485a3f92148dd48a23c8300b2ac87fac28d4342234d1a48c848a056ccfe6810adac861ac2619e7ca9690848394f4a92906482259e2bc1c99a8bacc9114881e4d21e967bc824392d190d0aea2eb322cc00a244e82883cf8a1c4f428629e9e2c0721a81a1a19054247e9e34f1878b3c51e251f876408b8686421ab2a40d204901480151d1f88ff46b23f82cc642bab2ad07673b30956eca7641fb1d8d2148f008b21ab28f87f955ca9690848394f51ca906482259e2bc0a99a8bacc54a2aa24151dc5484820310a6c8ec06219a67accada40d204901480151d1f88ff47623f82cc64188b2ac869847d9030af28fa1a2256aaee34407f8fab18323ea3e51f08f734f23d8aee8f53489a582c2b1ac43ea042ab1320cf441e261343004c4be20d009a06171a00aa348b0a6842b099fd1900c32ad94d0186ad9a0629a233c1070d30a8420d2ad8034a7c53d0069a00a9a26495846985602af956ca680d129e95781a26181a609c68d22c29a10ac267f464030cd0c67f061ab681ab6682348b0a6842b099fd1900c32ad99fc186ad9a0ada0668716e1a244cc2da2ad811c5922610239a026206171584d12585155956ccfe1031309a182066188e618265532ae14e4ac255229b030cab667f06199e682b6818c5c41c2742a1083491200d47294f401a5402a1c99a2d610709d0a8420d13900351ca53d0068960a86066a3a11da8da46a23b11ae16046423442c0afab63fab68d4342234d1a48c8468856ccfe8c80adac061ab061a3a11b28da46f23591ae15c466a3542b8af8fe3f8fe)))
(.node 1408 (.node 1376 (.leaf 0x8ef3421a0cd046813400404cfe5950b12d8619fe6d24711f08f734f24b8aee8f53489a582d88b2023ea047673b30956eca7641fb1d8cd008f008b21a800f87f8c5c41c2742a1083462600d47294f401a2a02a1819a27513a09ccf3e31319880c0a7a5490180a606856af0c5c41c2742a1083463a00d47294f401a2a82a1c99a8e6474a4151b68e448205751ae8d60ae99aafacc3fa4751b28da46f23592d115c466a3542b8b30fec00fe8db46d23651b08d746b01fd1a28cd03fabab02d0ac23791ba8dc46c233521207f468a4480feb42b0b3ad28d8469a3751a88d146685611908d10ac0feadb01ada4611a696948ba34522c91546423d82d2c06b6b1ac48d22c29a10ac267f464030cd0c67f061ab681ac4682350d088d346923211a215b33fa3202b6b0186b49868d4342234d1a48c848a056ccfe6810adad261ac261a348b0a6842b099fd1900c32ad99fc186ad9a0b12066922c294e4ac267f3489a40d0c68e061ac481a046e0aac4c833d1078984d0c01312f88340268185c6e02a33c1070d30a8420d2c50034a7c53d0069b80a888649584d12585155956ccfe1031309a182066188e6d02658919e96206786862b9161c41a58606e1b4098ac068cf86982b72af96185602b629e8ad40882b01a201c622c10708aca8420d11500351ca53d00682e0a836669e7ca967ae3d114f4b460c82a3a4ac1900d99a6b2d68e6474a4091b68e42a385751ae8d60ae99aafad63f8750446222496874444021f29e95b4036b981a079906a04960ddf23492b34ea4a924e8fa0b29acb58fab1a4a51b2969494235924e926466a4942d0b58feb1b018f948da3dd2349252bba46522c8fa0b3ac6c04fab19e89204924491951d23c922489a4842d6642ba6a2d492046ea5a121691248523752288f20c06d4b49feb0884841c1d22a108343a200d47294f401a0b82a0322e)
(.leaf 0x5d22ea9740ba88cb2e7039cb9c843073984ab9389f233919e5d52e9233119615746597382aead2b4739ce8ce4649754ba4967465855ca665ce0abab4629ce731750ba0846423973908613e421a10827c739cea02805d42e821190825ce42184f88d096609f1ce732809f957cb765cd2ec94f4abc0e32dc8b681c668992259d05cf16b91ac9342d5234026c92e46604d9cc25a7e549730bae4992dc0b6892e0e12db11bc1c2259d0549425d22e89740b9e5332e703985aa4680732ae60a7c4d911cb804592e3911088608b2df1158116979c84a1c85bf3dc17187c67b52df01c079c3df0381c8bf5c83a96fcf905c63dc9ed4b7c11a3db1ed42347223e722fd5c72e31700b7e5be2220390f6a5be07225a8d116382058b808092e3911100e12d2df111025a479c8979c85bf3e61718f723d02df0468f6c7b508d1c8909c88fa058b808092e3911100e12d2df111025a979c8979c85bf3e41718f727b52df0468f6c7b508d1c88f9c88f96d0b924922de96cc4ae046168123c08c451ca538925c82d896f07e45b0168011446c3ee0229ca358923c8b307e05c11ea8fb85960721e88f400e4248f2722425c22e09700b7e2cb22203907a05be07211a3925a8d1544aa054f2a7151ca780ce46f953419c642ba71184486242921090648223702910924760521c04e13c9c11688b245822b910c89e09422b10f812896116449be3e31f10f847c03ce1ef81d47ae3c603a8e08c1bc34955ca967ae3d114f4b460c82a3a4ac190bcd9a6b2d654a2aa24091dc5482a38310a6c8ec06219a67ad6ada4a51da96948ba3b124e93046423d82c8b5ab6b1ac47a2481249124654748f248925e9210b5990621a8b623b8a728ed46914d925e15b33f9a042b662186b61867953ca1e4cf247913c81e3cd4c92e06222e8222c809a48b0a5392b099fcd226902ad9a38186b11a0811a2))
(.node 1440 (.leaf 0x23a1050cc066623711b00304106240060d60a1ec5d24c510887743b220903287442921c029299a96a5a885b42e498b0c4c5b312b81185a0624023114729ec531720b6262531a16c05a004511b122c08a728d6531ec823412207103081540c84c903288209926699a66a588248802ec122096441000712b984000e0a114270f25b42e497e4be45b312b81185a03eb023114728f23c08248802f9122096441000712b8bcc00e0a1142790c7c73e69f24f8c7c33e20474f887c308ea44912568f1f18f927cd3e39f10f861223e19f102448ea3a952328053e69fecfdc7c33f21fe8f887f40952569124e94082488021b10d096441000712b886400e0a1140b0305b42e49844be45b312b81185a02fe02311472830271720b625f11f916c05a004511b184008a728d6270f23f21f8906082e23617418148245f403c88a0609a7616d0b9260330116cc4ae0461680be008c451ca0109e5c82d898047e45b0168011446c2f30229ca3589e4316d0b925f92f916cc4ae046168108008c451ca4310a5c82d897c47e45b0168011446c5ef0229ca3590a780fc87e25f01f788d8bf00f01f597a81e022818761dc2092200bb0488259104001c4ae5ef003828450f07808248802ec122096441000712b97bc00e0a114429e023a1050fc45fe23711b00304103eb0060d60a1e03c1f28f967c93e31f00f8811d3e21f0c23a9024095a448053e69fecfdc7c33f21fe8f887f40952569124e9596d0b925f92f916cc4ae0461680fac08c451ca780f05c82d897c47e45b0168011446c5ef0229ca358f0780fc87e25f01f788d8bde0f01f597a81e022818771dc7c73e69f24f8c7c33e20474f887c308ea44912569115391c05d52e9237ca9a0c24659738184672b4739ce5d42e812150945ce241027108684904e1ce73948bfd750ba0846423973908613e421a10827c739cebfe80)
(.leaf 0x6512eb9264b702da3280384b6c46f07097a741f6508a244e831832c0a1c62a4f829e93d417c1a81a299c64f732913d8ca24f526413d05b465005e8a6719787093cc93249819b1940c900fb23792501f65e1c27d02631710709d0a8420d3280034a7c53d0069500a9f6648c5c41c2742a10834ca000d29f14f401a5e82a7d9928b6461a2a10908c245a24c907883a0b6aa0a0280a0a11107083f41ca0dd07813a41520dc274a0276a0a768a945422fd08889745322951628b00a01f0a7aa4aa13cc4e849832c1940c900fb29e92501f65e01a7d1c63361320c6441e46f24a004c8da20d0099f6509500a9960b766522ec94f49280e32dc8b681c67d992541d06512eb9264b702da3280384b6c46f070950741f65093cc4e849832c1940c900fb29e92501f67d01a7d1c64f324c926066c65032403ec8de49407d9f4709f409a11108a83f42420e907813d41e20e827aa0282a0a8284841fa1150888b0452050507483c0a0aa4b6aa29ea12107e84542220f107414141ba0f0282b6a749ea745c82d89894c685b0168011446c48b0229ca3594c5388e841433019988dc46c00c104190801835828538a282540e209104681940a84cd02a819099a649925ca4a4c510887743b220903287442921c029299a96a3a8823a10509bc62423711b003041030e0060d60a0702916d0b9262c31316cc4ae046168190808c451ca538a25c82d89918c8a5b0168011446c32a0229ca358a20d08e841422611288dc46c00c1040890018358280d02c5b42e49248c725b312b81185a030e02311472870291720b625ff31c16c05a004511b0c3008a728d6290045b42e498b0c4c5b312b81185a0624023114729ec5d1720b6262531a16c05a004511b13a408a728d65d07023a1050cc066623711b00304106240060d60a1ec53082488048e249896441000712b922c00e0a114531ec))))
(.node 1568 (.node 1504 (.leaf 0x2ab1320cf441e46f343004c8da20d009a06509a00a8cf041c34c2a10834ab600d29f14f401a6802a8199291846e25a52508d548b24cd19a9250b73013fac6c064811ba968485a4492148dd48a23c8301b3ad27fac22ab1320cf441e46f343004c8da20d009a06509b80a9584d12585155956ccfe1032379a18206619c26d02655f2dd9a20bb253d343038cb722da071a06649a0741a1cbae6892dc0b68ab60e12db11bc1c2681d0819425611a61614abe55b33f840ca7a68608198606986719584d12585155956ccfe1032379a18206619c2618268d846e23751bc8d5466856519a8d50ac8fe3fb013fa3791ba8dc46c233521207f46aa4480feb42b2b3adc8de46ea3711b08cd46a81fd1a28cd03fab2ac2dcac13cc93249819b1940c900fb13092501f67d08e7d0264f324c926066c65032403ec4c249407d978239f4098c5c41c2742a10834cc200d29f14f401a2a02a549926582dd9948bb253d24a038cb722da071952649507413dc4e84f632c0c4c99066029e92501522981a5e1c631710709d0a8420d18e8034a7c53d0068aa0a97c64a11108a83f42420e907813d41e20e827aa0282bfa828a945422fd08889745322951488b00a01f0a92aab6a12107e84542220f107414141ba0f0282b6a749e2748b6461a2a10908c245a24c907883a0b6aa0a02a6a088b041c22b2a1083445400d29f14f401a0b82a0d9926582dd9948bb253d19a838cb722da071836648a874075044629f1a5074444021f29e8c58036b981a1a9c66512eb9264b702da3308384b6c46f0708a8741525093dc9324f619b0c4c9906602379250152299c25e02665f2dd9978bb253d192038cb722da07180c648aa741944bae4992dc0b6863a0e12db11bc1c22a9d05f1421d432e8a7ccb81f91100c685b428702aae67186a709960b766522ec94f49f80e32dc8b681c65f1925e9d0)
(.node 1536 (.leaf 0x3f21f8906082e23612018148245f403c88a060b2762582bee5f62fa97d07ec5f32f495a81de2c9d83e1d45b42e49248b7a5b312b81185a035d023114728702d9720b625bc1f916c05a004511b0bcc08a728d62d90c4901669124b8448f223023459644404694e24ae0720b307e05c11ea8fb85960721e89ab40e4248f27224c8162e02024b8e44440384b4b7c444096a5e722de7216fcf905c63dc9ed4b7c11a3db24d02347223e7225682340ba07103081540c84c900e88209926697a66b7a06101281740b201d02a12f22224e025e9925aa4a5a7c73e69f24f8c7c33db0474f887c308ea3e91256911ee4f927c83e39ed8f6a11f3e1a4d423e8d23a8d2548de46ea3711b08cd46a81fd1a28cd03fab8ac2dcac24811ba968485a4492148dd484a3c8301b52dc7face91846e25a52508d548b24cd19a9250b73003fac6c05a1cbae6892dc0b68ab60e12db11bc1c2681d0689422ab1320cf441e46f34a804c8da20d0099a2508ae0a9624d12588155956cae403f2378cec1a26d1c22b0262ab1320cf441e46f1a1004c8da20d009888508b00a957cb766882ec94f4d2a0e32dc8b681c6689922b9d05891a61620abe55b2b900fca7a33b0689b4068ac719a1cbae6892dc0b686960e12db11bc1c22b9d00e14223313208c841e46f118804c8da20d0098385082e0a8b0c66e1d81170ce400222d23787e4038201c2b982655f2dd9a20bb253d1a1038cb722da071888648b0741970bae6942dc0b686820e12db11bc1c22c1d0031422c332f0760d262b50008cfc5b41d102c08071ae670957cb766882ec94f4d0c0e32dc8b681c6819926e1d06872eb9a24b702da2c50384b6c46f0709b8740885095846985852af956ccfe10329e9a182066181a6d1c65893441620d0e6862b9161c5b458606e1b4718ac708cf8d122b715596185602b62378ad40882b1c220026)
(.leaf 0x818404a1f8d5e938436a4dc88861d0b7a9296a9083213cdd06284abd8750f684d254e586288a420cbe6f77b93e4a4d900093549a1fa8fe67db095a349520a949f84fc05f63021f6c7ec7df3fe95a824e82a523e0fe93144221dd0ec88240ca1d10a48700a4a66b7a8ea22058b808092e3911100e12d2df111025a979c8b89c85bf3e41718f727b52df0468f6c93408d1c88f9c894206101281740b201d02a12f22224e025e9925aa2a5a7b93e49f20f8e7b63da847cf8693508fa348ea34918f7866026e24408d87ac0a5243913014abf018149723de19809b89102361eb029490e44c052afc060525b08e84143301999ebc46c00c104121c0183a028529743de19809b89102361eb02949c644c052afc0605255a07d03c81c40c2075032132403a2082649a11e99ade8162e02024b8e44440384b4b7c44409691e722de72188c89281e40b111903a08f22224e011e4711aa4a5a93144221dd0ec88240ca1d10a48700a4a66b7a96a21bd4b8093b37991110a408b2df1b0425ab79c8a20ba633248a084c4648b30f823888c87504714c53a68b821e50f087743b21d503287442921c02929a2e0a5a885bf3e61718f723d02df0468f6c93408d1c8909c8959f28f967c93e31f00f6c11d3e21f0c23a90a4095a443d52f69f30f943d11e80484f809350908e4772349516fd2786f049d24d0b7c6ee3f21ba8234722562ea4e3ef2f817b4f843eb1e883b8bd47c00770f23c24c901bd4b8093b37991110a408b2df1b0425ab81c8a20ba5bf3789bc12746ad2df1bb8fc86ea08d1c8930ba93a4e4d869603611b04c746c035b85ea20ca20babe0146ba3f19ae48196ea35ba56ac103440828ba938143ea13cdd06284abd87509c84d254e586288a120c792f77e13f017d8bea7db1fb1f7cfbc56a093a0a928f87518a4d7c6284abd2b0a08627254e5861ea5c0b4792f7)))
(.node 1632 (.node 1600 (.leaf 0x9464a59dc4ba494a3b783091965ce0abac6ad22a73a3d11e6255bb2a3c8d168f14a09d802c67face3e21e920468250919c9124a0a5012d38cb0ad2ceb4a1eaba328d088c929ba3212d30c529a14cc18ab4986ab982918469a5a522e8d148b24551909450b4b01adac6629db0ba09434a49738ed2768421a30827c8a9cea828089b3a7226913274b32a226114c8970a82fa871f0a924f908c8bf422210d14c8a54a422c02808727ca92a8841235a0e0c984684a404fc8cc82a09fa7c4daa87d1c8928e72038fa3e868871e3b79c5021e3eac63022a9463b91dc4ba49453b78308a665ce0abac662a2a731c5ce2c66b4a21c512bd95c3b4a28821c3022abeea076c2e8250ced45ce3b49da08d089c09f22a732a09fa3d11e6255bb2a3c8d168f13859d802c67fac23e21e89b3a7226913274b32a2260c948970a82fa871f0a79a34d18255b8c9654d1668a2b90e8c2047f9b43e0c45891a61c60abe55b2b900fca7a2aa0689b4068c471995c99865632a8e70ca8653264192c1f8be8c27c1784f724c93d866c27226419808de4940548c27097809957cb765cd2ec94f47060e32dc8b681c622192319d05cc2eb9264b702da18e8384b6c46f0708c67417c508dfcb9a37e2e60ad43aa37d16d0a1c0c6201c61a9c257b468233d19c8cd49f85692ce8cb0ad2dcac2aeaba11d08c845422210d27a1404b320f02809f27cb6a743e31f11be8df23ce1ef81d47ae6f703a8e08c212348f784de32f1c688d87ac02f1360cb405ebf0181b8b47c73e29fe4ff07c33db0464f767ef08ca3e8f250921bd4b806f43799110de408b2df1b04116b89c8858ba5bf49e1bc0dde9342df1bb8dbc6ea0381c8940ba8408e841426f1679ebc46c00c1040d740183a0281c0b67c73e69f24f8c7c33db0474f887c308ea3e912568f221510888343b220902088142921fc28a99adea5288)
(.leaf 0x7734a59dc4ba494c3b783091965ce06122cb922a739db0ba076b4a49738ed2768421a2b01388a9ce892a67673b30956eca7641fb1d8d28276008b21ab28f887a58ee9c74d3a61d2d2bc4a9c531d18224bea1c8629a83d422a2c908084245504f107883b09e2a6a029cbf8aac4c82d810791bc7060134168834026221443182a92946ca5a52508d6493a49919a94a0b42d63fac6ad23d11e6255bb2a484d168f14a09d802c66a2d43e21e8de46ea3711b08cd46a81fd1aa8cd03fab8acadcaca4811a0942467244928294049fa32c2b4b52dc87aae57b468233d19c8cd49f85691988cb0ad2dcacaaeaba26ce9c89a44c9d2cca889845322f02a0bea1ca0eaa93e42322fd088843453229527a8b00a021c9f2aab6a11d08c845422210d27a14042120f02809f27cb6a7a91846e25a52508d548b24cd19a94a0b73003fac6ad233919e5d52e9233119615746597382aeb92b4739ce5d42e8211908e5ce42184f908684209f1ce73aa6a015ed1a08cf467233527e15a466232c2b4b42b2abaae847423211508884349e850108483c0a027c9f2a29ea12107e84542220f107414141d20f0282b6a7a9e27a2ad23d95685564742a201108de55902207a9b9b6098aac4c833d10791bcab20134168834026221446e02a2ad23d95685564742a201108de55902207a9b9a40989108b62fc120895c4800212280bec04203a602c83c45a22c9ce4e7044322782508ac73604a2584591285206902e87a405205502012e403a19c25c99a5ea32e22092200b3848880c104001c4ae2f3003828498b61321a90d2868397219d0ba72c3791ca4258a32e288a1624422d8fa84822571f481dc8a03cb03b80e981060f08248802ec122203041000712b8fa400e0a126428ee24422d8fa848225720801dc8a03cb03b80e980f60f24611b8969494235522c933466a5282dcc04feb1ab4))
(.node 1664 (.leaf 0x95110c48612a81a38d185d83751ba0bb2f00c430bca5523c11e04a887d23e81764a9654a2ecbc42b0aaec951105c82c2f11948ca05d83491a40bb2ec0a428bc253a40f2074aa860e30617790148082ecbac0b02af49548f047812a21ff8ff85d92a59528bb2f4bcef3bb253c30d1864a745cc2e61758c1c60c2eab9ae6b9aef9530fe47f12aa1a18d085d83eb1f50bb2ef0340cbc654437f1bf4aa06523281760dd46e82ecbb01705af29510c6463129c1b78db85dc3051820bb6f201c06ba654433919c4a9868e3461760cdc66c2ecbc005012ee94e0b985cc2e61828c105d22e61730ba2eeb9ae6b9a54c3451a24a886863421764a9654a2ecbbc0d032ec9510ce46712a61948ca05d833719b0bb2ec01404bba5452a3951ca8a54b2a51760ca46502ecbb2edbb6ed1730b985cd29e1730b985cc2e61730b9ae6b9ae6bae53a3271934a8860e3061778c846402ecbac0b02aec9510c6463129c18b8c585dc3051820bb6ec01c06ba45cc2e61730b985cc2e61730b985cc2e6ba6e6b9ae694f0c3461929d1730b985d63071830baae6b9ae6b9e5382e61730b9860a3041748b985cc2e8b9ee6b9ae6844422a0fd09083a41e04f507883a09ea82a0a82a09f1cf9a7c93e31f0cf8811d3e21f0c23a912449124427513a09ccf3e27219880c0a7a5490180c206856af1e88aa07a12a7151cf400ce46f953419c642ba8a1842d610709d0a8420d18e80351ca53d0068c60a87266a445220793487a59ef2090e4b465302ba8bacc8b2e491d46ca384af68d64b4457119a8cc0ae2cc3fae4ad12284e82733cf92248c203929e95240725d81a15abc31710709d0a8420d24480351ca53d00697a0a8726692284e82733cf92248c203929e95240725781a15abc7792429de09064823bb82910924760522264e13c9c0ab48f62ac15591d069a03f2378aa807e21a6e31026)
(.leaf 0x94f4aca5652c01730b985ed2bd95e8beae6bdaf6bec5cc2e61734a785cc2e61730b985cc2e6b9ae6b9af695ccaba55c2e617a8bd45d22e61730bdef8ba6e9b9a5444872430bc468e34617611f48f82ecbc0ef3baf0954957cabd2aa1ff8ff85d83eb1f50bb2f4bcef3bc654437f1bf4aa068e3461760dd46e82ecbc01705af29570b985cc2e61748ba45cc2e61730ba6f5b9ae6b9a55246b2354aa8aa25501760fac7d42ecbc489222f195515ccae52a91f58fa85e25512a80bc6ec20c82bb255255f2af4aa87d23e81760fac7d42ecbc42b0aaf195491ac8d52aa2a895405d83eb1f50bb2f11fc7ebc65444872430bc468e34617611f48f82ecbc04d132f01788d2c6952a223e91f05e03471a30bc2ec11444bb65444872430bc468e34617611f48f82ecbc04310af0951105c82c2f11a38d185d83491a40bb2f00a428bc255246b2354aa88d24681760fac7d42ecbd0390e2f1)))))))
def rtbl5 : Tree := (.node 640 (.node 320 (.node 160 (.node 64 (.node 32 (.leaf 0x38d38b21c21c0cc21c21c21c21c03c1e0548721c69769569369168f68d68b3116890c83182a2582863162f62d62b6296276253116230c21f02a300286036015ff5fd3075fb5f95f75f50bc098242e8725b95b75b55b33075b15af5ad5ab0b609824140b428b5a72875a55a321c0b258b5a10b2870a8870a659759527f27d57731d03031b21c030290a28721c58958758558351b5810ae3114870ae2302a1a02857557357156f30747b0aa40d56d0aa098241804851551351150f50d50b09250956b0920a0902a08c46d46b46946756946306c46145f06c298680a86645d45b45945745545306456744f06418860090a44054034013ff3fd56504a3f93f704a120462882653353152f52d52b21c52952705609a870988709651551351150f50d50b092509507092058902388c4774752bf4734712b90184a92b501820806018804a74a54a34a122c21c49f49d49b07e8707c8707a4994973b349549349107822b21c0761d0728721c4774752bf4734712b901846f2b5018198060186246d46b46946746546306c46145f06c1a8680806645d45b45945745545306445144f064188600405e41f41d41b38f41905605441721c0521404e8721c4054034013ff3fd3fb04a3f93f704a120461101421c3b121c3af21c21c21c3ad21c040870228701c38d38b21c21c38921c21c21c21c03c068128721c28b32f28732d32b21c0323113290328702a8702832131f27f27d30731d03031b21c030098248721c2c32c12bf2bd2bb2b90182b72b50180a006018262d32d12592cf2cd2cb2c92c72c501e070060001a2c32c12bf2bd2bb2b90182b72b5018058060181421c25721c21c21c21c21c21c21c002870008721c25b25925724925521c00025321c008870068721c)
(.leaf 0xcea64996596322c22c16e6271701708707c5b96c96195f46946795d46306c46145f1385a9680806677193f3b349593349107822b21c162569548721cce8cc9cc921c22b22b21c21c21c22b5521c8721c93d93b7737719399379359337471225815e0487845d93145992f45545306492d44f1301895c0415a92b615929ce85f515815422b22b158558725521c91d91b9196779178f51503116751504e82a4d02867390f90d90b30767114c9098c714c098244b92a8d18f18ef8ed8e38cb1488e38eb1484d93c2413646d8e94698e78e54631468e38e11461a944081368df8dd8db8d98d78d514213a8d31425013e4f13a8d18cf4694678cd8cb13846145f1384d9340a8668bb8b98b78b189d8b513289d8ad132481261192045d8b34598b14554531308af8ad1301892e091208ab8a98a78a512a8a312c1248a312c4a928499248a189f45945789d89b12289944f1224811e0405e30141b21c21c05621c21c21c21c05c870548721c8275e58258233078210fe5e38190fe09824460ee30155d21c30105621c21c05621c056871068721c84b70f41b38f84105605441721c112419028721c84784570f70d84384183f83d6df1104390c1501a5cb83b55d8395ab05610610a05610a14108871068374038353ff3fd83304a3f93f70f041046408148275e58258233078210fe5e38190fe098243d8ee80b8097f78077ed7ed0fc8057f30fc3c8e83a0628038017ff7fd0f60f40fa7fb7fb0fa3e0f63d0f27f94037f73ff3fd7f50f03f97f30f03b8463a0267f17ef4013ff7ed7eb0ec7e93f70ec3a8e81101474f58774d58351b74b0ae3114870ae3802a3782821c73921c73721c21c21c0dc21c040870da870d85755736e76e530747b0aa6e36e10aa09824340ce))
(.node 96 (.leaf 0x8ab8ab8a7b2512a8a31d01ce9c712c4a97e619cc5b95b75b586d3075b15afb075ab0b60982414108b0bb095b586d5775b15afb075ab0b6290a214108afbaf982582b5778210feaf70f60fe290a2460f6801801af57fd0f61ca1c87fb87f0fa460f67191caebaebaefae7a2baed1c41c48ff1c46518c51140589ae3ae1adfa43add1c258b91f1c2628a84f8a6acfacdacfad71c08bf1c0811ad51c0490f4478eaacbac9571ac757747b0aa829ac50aa290a24a0f8515a19511a17a1550b198a13ac31980a1962a19446d8e94698e7ac14631468e38e1146299440a9368a189f45945789d89b122abf44f1224811e090a47f17ef4013ff7edabd0ec7e93f70ec3a8e82882621c52f21c30121c21c21c05621c0a0870da8721ca416d1a3fa3d6cfa311a2311a3b1a26682a6e8285337cf52fa6da6b21c0daa550561b6871ae871a830155d21c30105621c21c05621c056871a88721c7d3a5f7cfa5da5b7c9a59a57a55198071b2369b0515513a53a5150d50b092509a4f19c058906b9aca4da4b55d6b11aa0561a868d0561aa6a1a687096a416d1a3fa3d6cfa311a2311a3b1a26682a63828a29a27a21a25a23a1d19ea13a1319e1999665990515513a21a1f50da1d19c509a1b19c0a0906599a515a19511a17a1550b198a13a111980599623994a0fa0da0ba09a07a0519218ea031926418e6318a21cce921c4a721c21c21c22c21c08a8721c870d8495cc921c21c22b21c21c21c21c0881e21c8721c91d91b9196779178f51503116751506082a4d02867390f90d90b30767114c9098c714c098244b97e21cce9ce9cea21c21c21c22c22c22c8721c8716e4a79814a37a122c21c0d896d97317a8716e8716a7a197179d96f96d79796b9699671763617408972)
(.node 128 (.leaf 0x8038017ffcc30f60f40fa0fa0fa0fa3e0f63d0fa801801cc3cc30f60fa0fa0fa0fa0fa3d8f63e8fa7ffcc37ffcc30fa0f40fa0fa0fa0fa3d0fa3d0facc3cc3cc37fd0fa0fa0fa7fb7fb0fa3e8fa3e8f2801801cc37fd0f60fa0fa7fb7fb0fa3d8f63e8f27ffcc37ff7fd0fa0f40fa7fb7fb0fa3d0fa3d0f280b7ef7f73ff7ed7ed0fc7e97f30fc3c8e83a026a29a27a21a25a23a1d19ea13a1319e209966c990c8faebc8dae7c8b2041c41c4c891c48398c831408d18f18ef8ed8e38cb1488e38eb1485c93c271368bb8b98b78b189d8b513289d8ad1324812616160589ae3ae1adfa4374b1c258b91f1c2820a8818a6a0fa0da0ba09a07b97b9518ec411927918e8098a8df8dd8db8d9c3fb4db4b13a8d31428013e7493a30173dce973b05621c21c0dc22c0dc871a88716eacfacdc23c211c0c1f1c0c1d1f61c0490f47f9fc80b8097f78077ed7ed0fcc197f30fc3c8e843080acbac9be5be357747b0aa8296e10aa290a27e9f88ab8a98a7bdd12a8a31d0bdb9c712c4a928619f4803801bd97fd0f6bd71c87fb87f0fa3e0f67c91c6d56d3cc93010cc22b21c05621c0cc551068721ca8d69569369168f68d68b3116890c86982a25828a8dbb7693bb5bb368dbb158bbaf1ec698a8258a6a41ba1a3fb9fb9d18e1e858bb9b1e8638a86e8a6a0fa0db99a0da07b97b9518e1e61927918e789ba63162f9b762b629627625311b910c21f02a5b02860360199b5fd3075fb5f95f75f50bc0982455872631b6f9b7b6db6b627b6958bb671dc1f0a85b0a691db57923b55b5313a1d858bb511d8608a84e8a6b4f8d98db8d91d6b4db4b13a8d3142751827493ab35b3399b5fd5775fb5f95f75f50bc290a255872b29b2790d90b57767114c90912a14c290a24a97e)
(.leaf 0x91db57923b55b5313a1d858bb511d84e8a84e8a667390f90d90b30767114c90912a14c098244a92ab29b2790d90b57767114c90912a14c290a24a92a8df8df8dbcc51408d52102108d5210501404f210cc5cc5cc5cc521021021021021021084210842108df8dfcc5cc514021021021021021050140842108df8ddcc58d98d721014213a1421425013e8413acc5cc58dbcc52108d52102108d5210842104f210cc58d9cc58d914221014213a1421428413a8413a8d18f14698e78e38cb1488e38e11484d93c0a936cc58d98db8d91428d514213a8d31428413a4f13a8ab8ab8a78a712a8a312c12c8a312c4a92a4992c8a78a78a78a712c12c12c12c12c12c4b12c4b12c8ab8ab8a78a712a12c12c12c12c12c4a92a4b12c8ab8a98a78a512a12c12c12412c12c4a9284b1248a78a78a78a712c8a312c12c8a312c4b12c4992c8a78a58a78a512c12c12c12412c12c4b1244b1248a18b94598b189d89b13289d8ad13248126091208a78a58a78a512c8a312c1248a312c4b12449924cc3cc3cc3cc30fa0fa0fa0fa0fa0fa3e8fa720fa8275e582582b3078210feaf70f60fe09824460f6cc3cc3af5cc30fa1ca1c80fa1ca0fa720fa719c8afdaf5865b191ca10a1c687f10a1ca719c84190ecc3cc3cc37fd0fa0fa0fa7fb7fb0fa3e8fa720f2cc3cc3af57fd0fa1ca1c87fb87f0fa720fa7191cafdaf5865afd1ca10a1c61ca10a1ca719c8419c6801801af5cc30f61ca1c80fa1ca0fa460f6719c883986555d83910a05610610a05610a419c6871068817ef8353ff7ed8430ec7e93f70fc470e8408148275e582582b3078210feaf70f60fe098243d8f6afbaf982582b5778210feaf70f60fe290a23d8f6cc3cc3cc3cc30fa0fa0fa0fa0fa0fa3e8fa3e8fa))))
(.node 224 (.node 192 (.leaf 0xa0fa0db99a0d19221ab9518e1e61928618e789baa416d1a3fa3d6cf18e1a2311a3b1a26382a63828a41ba1a3fb9fb9d18e1e858bb9b1e8638a8638a6a0fa0da0fa0da07a0519218e1921926418e8598e515a19a21a25a15a1d19ea13a1319e0a19665990a0fa0fa0ba0ba05a0521621618c216642166318ca0fa0fa0fa0f21621621621621621685a1685a16a0fa0fa0fa0fa05a052162162162166421685a16a0fa0da0fa0d19221619218e1921928598e8598ea0fa0fa0ba0b21621621621618c21685a166318ca0fa0da0ba0919221619218ea031928598e6318acc5cc5cc5cc521021021021021021084a10842108a78a78a78a712c12c12c12c12c12c4b12c4b1d091d91b92367791713a150311b931506082a4e82867390f90d90b30767114c90912a14c098244a97e995b61b81b4f1da1da1d4214b4d2145b9d45d212b4fcc5cc5cc52142142122102102107521284a10cc5cc58dbcc52108d52102108d521084a104f210b4fcc58dbcc5214b4d2122108d52107521274a10995b61b61b4f1da1da1d42142142145b9d475212cea96596599522c22c16e1da1da1da8716e5b9d4b4f8d9cc58d91d6214b4b13a142142751828493a9619d74698e79694631468e38e11485a9d2081368a78a78a7b2512c12c1d01ce1ce12c4b1d0741ccb25b2bb439531ce9c71cc1581581ce741cc579548a78a78a78a712c8a312c12c8a312c4b12c499d08a78a78a7b2512c8a31d01ce9c712c4b1d0619cc8a19cb45992f89d89b12293944f132481860415ab25b2bb2b9531ce1ce1cc1581581ce741cc731548ab8ab8a7b2512a12c1d01ce1ce12c4a97e741cc953929929ce815815815422b22b158731545521c91d91b92367791713a150311b931504e82a4e828)
(.leaf 0xcd927c27bcd827a2792222782772228940701a2721c21c21ccd521c21c21c21c21c2218721c87220cd525e25dcd421c21c22027026f2268721c87225cd021c21c21c21c21c21c21c21c21f87a1c8721ccd1248247cd024624521e21c21c22488e1c8721cccf244243cce242241ccd24023f222880010021e21c21c21c21c21c21c21c21c21c21c8721c8721ca0fa0fa0ba0ba05b97218216c99216792168098c8df8df8dbcc5c93b4d2122108d52108014074a10a0fa0da0ba0919221ab9518ec411928618e8098a8df8ddcc58d9c3f214b4b13a1421428013e8493aaebaebae7ae7c992041c41c4c931c48098c80140a0fa0fa0ba0b21621a218216c99216862168098c8df8dfcc5cc5c932142122102102108014084a108a78a58a7bdd12c8a31d0bdb9c712c4b124619f47ffcc3bd97fd0fabd71c87fb87f0fa3d0fa7c91c8ab8a98a7bdd12a12c1d0bdb1ce12c4a928741f4803801bd9cc30f6bd71c80fa1ca0fa3e0f67c9c8acfacdbe1bdf1c0bdb1c0bd71f61c0490f47d1f28a78a58a7bdd12c12c1d0bdb1ce12c4b124741f47ffcc3bd9cc30fabd71c80fa1ca0fa3d0fa7c9c8aebaebae7ae718c1c41c41c41401c46318c50140acfacdacfacd1c01241c00f41c01c0490f4490f4a0fa0fa0fa0f21621621621621621685a1686216a416d1a3fa3d6cf18e1a2311a3b1a26382a6e828bd1b99a75ba9b971ea1e221a1ea21a6c2186a1e2a0fa0fb99a0f21621a21821621a2168621678a18a0fa0fa0fa0fa05a052162162162166421686216a0fa0fb99a0fa05b9721821621a2167921678a18515a19a53aa1a1550b198a13a5719e059966b9e4ba9b99a75ba921a1ea1e221a1ea21a78a186a1e2a4da7555da4d1ea0561a81ea0561ea6a1e2871a8))
(.node 256 (.leaf 0x3053033012ff27121c2fd29b21c022872268700e28b2892872fb26f21c00e2ef2f900e87225870202eb2e92e72e521c21c2e329326101c8700e870082992bf2972952b92930062b5291006038180200c23b26723723526121c00225f21c000870088721c2e12df231cc929125f2dd21c21c01a0200c8721c28b2db2872852d921c00e2b925500e87016870062832d727f27d2b525300c2d521c00c018148721c2b32b123723528d21c2af24b21c012032248721c2ad28127f27d29f2ab00c24521c00c042238721c29927b29729527929300627729100603a220200c28b28928728526f21c00e27925500e872258700628328127f27d27725300c24521c00c01a238721c21c23d21c27521c21c21c27121c21c872218700a21c26d21c23b21c21c21c26121c21c8700a8700226b26926726526326100824f25f00602a220080421c23721c21c21c21c21c21c21c21c870028721c23524d21c21c25f21c21c21c21c21c008048721c21c25d21c25b21c21c21c24121c00a872208700024d23121c21c24b21c21c21c21c21c0121f8721c24924721c21c23f21c21c21c21c0040021e8721c23b23923723523321c00222f21c0008721d8721cce151a519ce32f02ef2295185172298949d27225ce151a519ce32f02ef2295185172298949124225ce740a409cdc4084072282a029f22889c5916227ce740a409cdc4084072282a029f22889c4711a27ce12f22f1ce02f02ef2292ee2ed2298942b0aa25cdd2a42a3cdc2a22a12282a029f22889c2509227cd42f82f7ce32f62f5ce22f42f322a8802308a25ce12f22f1ce02f02ef2292ee2ed2298942108225cdf2aa2a9cd12a82a7cde2a62a522889c1304a1ecdd2a42a3cdc2a22a12282a029f22889c1104223)
(.node 288 (.leaf 0x3c13bf3bd3bb2f33ad3b92792cd04208a250700621c3b721c25b21c21c21c2cb21c00a8701c8700024d24d21c21c3b521c21c21c21c21c0103c8721c2493b321c21c2c521c21c21c21c0040001a8721c3ab3a93a73a53a33a139f39d3910100fa280f00439b3993973952772c73932a738903e01a270681224d24d21c21c39121c21c21c21c21c0f0048721c38f24721c21c2a521c21c21c21c00404a1e8721c3832f13813192ef37f02a2ed31102a0ea290c82e37d37b3793772f33753732ef32b03a08a258702a37131536f2c331136d0282bb2b90280c82e0e01836b2bf2c13692b93670062b53650060e018078362bd30b3633612b72b502630735f0260602c0d83035d35b3593573293553532b92cd038870280700635134f34d34b2b52c734931dce40360182606a1c3092a33473452a130702429f3430240b2280c03433d33b33933729f31b3352a7333034092278701221c28721c28b21c21c21c32b21c21c8700e870322fb2f132f3192ef32b02a2ed31102a03a290c82e21c28721c28b21c21c21c32921c21c870328700e32d3152db2c33113290282bb2b90280c82e0381828b32f28732d2f921c3313272d903287020870163193173153132ed32702e2792bb02e08225058062bd30b2d73212b72b502630731d0260602c030303092a331f2ad2a130702429f31b0240b2280c00c27d27f21c21c31d21c21c21c21c21c030308721c27d27f21c21c31b21c21c21c21c21c0c00c8721c30f30d30b3092772b702c2a132502c01a270501032131f27f27d3252d53232ab21c030050108721c31327b2c130f2792bb0062772b70060ba220602c3193173153132ed31102e2792bb02e0aa250a00630f30d30b3092772b702c2a130702c01a2709824)
(.leaf 0x4b94b74b54b32b54b14af4ad493084018261d0722834ab27f27d2b525300c49121c00c018748721c46748b48547746145f0664712b90661b0700b8184892bf4754832b94710062b546f0061c0180606e3132bf2c130f2b92bb0062b52b70060b8180602c47347f47945d46f2b50624554530620606e0b06448f48d48b4894874610702b94710701a0281980631948531531345f32702e2b92bb02e080660580648348147f47d2b546f06e47b45506e018261886030f47930b3092b52b702c45332502c018620501040b30d30b30929f3f902c2a130702c11a270982444d44b30144934321c33344321c0500c0348705c4473a94453a533f44344139d39104e0d2281700421c23721c21c21c21c21c21c21c21c8705c8721c23524d21c21c39121c21c21c21c21c170048721c30141b21c21c33321c21c21c21c05c870128721c3ff30b2d73213f93f702630731d0261282c0303043f2d727f27d3f72ab00c2d521c00c110148721c43d40943b43943743543329f43105816a281480c42f42d42b42929f42742542341905a092271404e42128127f27d29f41700c24521c00c13a238721c40f40940340b4073fd04629f3f9046132281282c41541341140f29f40d04c4073fd04c092271204640b30d30b30929f3f902c2a132502c11a270501021c26d21c27521c21c21c3eb21c21c8700a870403f53f33f13ef3ed3eb3e93e73db02002a2a1004221c25d21c3e521c21c21c2f521c00a872208702221c26d21c27521c21c21c3d921c21c870408700a3e33e13df3dd3db3d93d73d53d1016100420281e31327b2c130f2793d50062773c700610a220783e26b3d32672653d12610083c525f0060281e008043cf3cd3cb3c93c73c53c33a13b50140783e0103c)))))
(.node 480 (.node 384 (.node 352 (.leaf 0x21c55721c30121c21c21c37521c0a0870228721c3193173155252ed31102e2ef50d02e0aa250a09032d3152db51531132902850d50b0280c82e0389228b2db2875552d921c00e50b55300e870168708e55151954f54d2ef54b54954554709c03a292689e28b28928754326f21c00e2ef52b00e872258709854153f53d53b5395275372ef53509e262252582a5255195135232ef50d0905175090900ba29248943193173155252ed32702e2ef50d02e082250589052352151f51d5175090942ef51b094242252302a21c21c21c2eb21c21c21c21c21c21c8721c8708ace950550350121c21c35536d4fb07c870322283821c2e721c27521c21c21c3d921c21c8708a8700a4ff4fd3df3dd4fb3d94f93673d107a228380281e21cce921c4f721c21c21c35521c08a8721c8701c31948531531345f31102e2b92bb02e0a8660a00630f47930b3092b52b702c45330702c01862098243cf4f53cb4f33653c54f14ed3b507407836010884ef2dfce8cc935f4edce421c21c0720d8302221c24d23121c21c3b521c21c21c21c21c010888721ccc921c21c21c21c21c21c21c21c21c2221c8721c495cc921c21cce421c21c21c21c08806a1c8721c2fb46932f31946332b02a45f31102a0386c0c82e28b4eb2872fb4e921c00e4632f900e8706a8702030945931f2ad45330702444f31b0240b0640c00c2ad4e727f27d44f2ab00c2d521c00c0405e8721c4e54e34e14774df4dd4db4d92b90821f886038184892bf4754832b94d90062b54d100621818060844734d74d54d34d12b54cf4cd4cb08006084030764c94c74c54c34c149d4bf2b94bb0861f0281e80628b4bd28728549b21c00e2b925500e8707a870064774752bf4734bb2b90184b12b50181e80601874)
(.leaf 0x44d44b30155d5d121c33305021c050030b8870565cf5cd5cb5c95c70505c54355c30b42e05a158525c15bf3395bd30731d5bb4273330b8098248705030155d21c30133321c21c05621c056870508721c28b5a72875a555321c5a959f4e90b28708e8706a21c28721c28b21c21c21c5a321c21c8700e870b25555115a759350b5a30a856b58b0a8038922c8b021c28721c28b21c21c21c5a121c21c870b28700e5a558f4eb46d58b5a10a65694630a62c8b00386c28b2db28755532921c00e50b5a300e87028870a828b4eb2872fb5a121c00e46332b00e870a68702a59359158f58d50759f59d5814650b02388c1a86857f57d57b57956d45159b3fb5990ac180481784459759527f27d5992d53232ab21c030178448721c45757b4e759756744f0a457731d0a4190ac0303057940159543f5655770a23f731b0a22b04a0c00c2ad4e727f27d44f31b00c31d21c00c090a48721c43f2d727f27d3f731b00c31d21c00c288268721c50f51f59158950956b08c51b58108c248942c0ae51d2f15873192ef51b02a2ed31102a252292b82e58d58546b48f5815690684874610682c0ae1b07058331548d2c33114870282bb2b90282b82e1c01859359158f58d56b58b0b05815690b02a08c298682bd30b4815752b72b502630747b0260602c1b8aa3092a35734152a130702429f40d0240b2282a84c47d57145b57f47b45506056d5670601b8aa190ac56f41157d40540d56d0483fd5650482a84c2b04a57f57d57b57956d5670ac5655770ac18048290a221c26d21c30521c21c21c3eb21c21c8700a870a03f53f35635613ed3eb55f38555909802a2a2803a21c30121c21c21c21c21c21c21c21c870a08721c55d55b3012ff55921c37537f21c0962803a87032))
(.node 416 (.leaf 0x6a53156a35153116a102850d50b0283282e0389230155d21c30105621c21c37521c056870968721c69f69d37969b5353756993113290ca2582a8702868758f68546d58b6830a65694630a62c8b00e06c68146967f31946367d02a45f31102a0e06c3082e35d67b6376795a1355353463629038870a61f02a67731566d2c33116750282bb2b90283082e1c0182bd30b6676732b72b50263076710260602c1b8bc66f66d66b4896236690702b947107030028208064836676656632b54a96615fb65f06e01826200ba30945965d65b45330702444f6590240b0642f03645757b65765556744f0a457735f0a4190ac0d83065365160734b44f5f734931dce4036090a41ca1cce9505cea50121c21c35564b07c07c8700e8b0c464f46964d31946364b02a45f31102a0386c3102e64964764564307c64163f63b4df0c08b0c41f88663d31548d2c331163b0282bb2b90283102e2181821cce9ce9cea21c21c21c35522c22c8721c8707c35d63963763532b3556333114c10c48702a1f0282bd30b4816212b72b50263076130260602c210be30945961f61d45330702444f60d0240b0642f80c61b6196176156134cd61107260f0ba210be1da2b4ef2dfce8cc960d072ce421c21c0722f80c8ae1c60b60960734b3074ad60531bce40be098241ca1cce8cc9cc921cce422b21c21c21c22b1ca1c8721c5794015f35f15655770a23f73430a22b04a0c0343ff30b5ef5ed3f93f70263075eb0261282c0d0b65e95e73395bd3f731b3355b133303428826870503092a35e55e12a130702429f5e30240b2282d84c5e14135df5dd29f5ad5db4075d904c092272d0583ff30b5d75d53f93f70263075d10261282c030b83092a35d34152a130702429f5c70240b2282e05a)
(.node 448 (.leaf 0x3057493012ff3d921c2fd4dd21c0228707e8700e38f3b321c21c74721c21c21c21c004048788721c2b37452372354cb21c2af3b521c012030768721c30574330173d3eb21c0a06ad21c0da8709a870dc2eb7412e773f21c21c08a6413d90d8870dc8707e30173dce973b05621c21c3ad22c0dc870968707c56f41157d40540d56d0483fd72d0482a84c358d440f40940340b4073fd04629f725046132283503e73573373172f72d72b729723391044358d40f0047273cd3cb3c97257233c33a13b50143503e0103c4154137215dd29f6e35db4075d904c092273385871f71d71b7196e171771570b0cc0d6340ce1e05471371170f70d5d970b7097056df0d4338581501a70739939739529f7053932a738903e16227068122bd30b4815752b72b50263076ff0260602c210d23092a35734152a130702429f6f70240b2283485a61b7036177016ff4cd6fd6f560f0d0210d21d8cc6fb5cd6f95c96f76f56f34355c30ce3485a330526f16ef6ed6eb3074ad6e94273890d2098241c85038f3b321c21c6df21c21c21c21c0041501a8721c6dd2df231cc94313912dd21c21c01a1480c8721c6db6d5231cc960f3b508821c21c0781d8cc8721c6d96d72372355c321c05c39121c054330528721c6d56d3cc930138922b21c05621c0cc1c8508721c6c92f16d13192ef6cf02a2ed31102a252293202e6cd5216cb6c95176c70942ef68f094272253182a6c53156c35153116c102850d50b0283202e0e8926bf5116bd59350b6bb0a856b58b0a80e8922c8b069f6b93796b768937537350b5a303a25828870a86b56b36b16af5476ad6ab6a70960c62689e158ca51d2f16a93192ef6a702a2ed31102a27a293282e55d55b3012ff09621c3756a121c096158ca8700e)
(.leaf 0x80d47930b3097f37e902c45332502c3a062050103e33e13df7e73db3d93d77e57db01610042028925255195135232ef7e509051750909010a29248947e37e17df7dd7db3eb7d97d77b908e02892100e650f51f5915895097d708c51b58108c24894398ae3c13bf3bd7d52f33ad3b92ef7cb04208a250709c21c3b721c53321c21c21c7c921c00a8701c870da7d37d17cf7cd7cb7c97c76c77a50920709c368e06cd5217c551d5176c70942ef51b094272253802a2eb2e92e77c321c21c2e354b3eb01c8700e8709a7c17bf7bd7bb7b93d97b77b57b106a100e6028e458d58546b48f5817b5068487461068398ae390703f57b33f13ef7b13eb3e97af3db020028e41004246748b4854774617af0664712b906639070108187ad7ab7a97a77a50dc7a374b7990e6368e0360de21c4a321c3e521c21c21c79721c00a870d8870227a179f79d79b79979779566978f0e4360de0888279348d66b4894876690702b947107037828208063132bf2c130f2b93d50062b53c7006108180783e3c17913bd3bb78f3ad3b92b92cd042088820700647347f47945d46f2b506245578b0620606e0f86447d57145b57f47b45506056d7810601b8aa190d63ab78d3a73a578b3a139f77f3910100f8640f00478978778578378177f77d72b3b505e190d60103c48348166577b2b54a966147b65f06e01826200d039b7793973952b52c739376f38903e018800681277777577377165f76f76d717747064200d0048786b56b376b7695476ad76776575f0e02689e370e251d2f15873192ef76502a2ed31102a27a293882e76376164564375f64175d75b4df0de370e21f88658331548d2c331175b0282bb2b90283882e218187597577557535353ad7513114c10e22582a1f028))))
(.node 544 (.node 512 (.leaf 0x3ff30b3633613f97f302630735f0263c02c0d83081d81b88388181987f11c7f58430f2460ee4390c7f94037f73ff3fd7f50f03f97f30f03b8464302687d34f34d34b7f383d34931dce40364302606a1c3ff30b82f8273f93f70263078210261282c468fe87b82587987782110887587385f118468fe4291482381f81b7f95e38730ee3fd7f50ee3f84c450f087186f5b586d3f742786b8675ab11a28826141088275e58698233078670fe5e384d0fe09824421045e141381f40f29f5e304c4073fd04c09227410463ff30b2d73213f97f302630731d0263c02c0303086586383986185f1061168575c310e429141591285d7f785b8597f585710c7f385510c450f04480c4496d72372355c321c05c39121c054159128721c6dd2df231cc98553912dd21c21c01a4480c8721c85385184f84784d10a10e83384111442104419028492d727f27d3f741700c2d521c00c408148721c3ff30b82f8273f93f70263078210261282c400fe3092a35e55e12a130702429f5e30240b2283f84c82b82580181d8210f60f68197fb0f6400fe3e8f282381f81b7f95e38190ee3fd7f50ee3f84c3c8f083182f82d82b3f78291008210f6100288263e0f63ff30b4815753f97f302630747b0263c02c1b8aa40f40940340b4073fd04629f3f9046132283c02c5e141381f40f29f5e304c4073fd04c092273b8467fd81581580b7fb7fb0f27ed7ed0f23e8f23c8fc80b7f780980f7f57ed0e87f38050e83c8f03f06e80b7f77ef80d7ed7ed0e87f37e90e83c8fc3b02c80747f47945d8057f30624554530623f06e0b06481d81b81580b8197fb0f27f57ed0f23d8ee3c8e881781581380b7fb8110f27ed7ed0f23d0f23a8e880f48147f47d7f380506e47b45506e3a02618860)
(.leaf 0x46748b48547746145f0664712b90664e0700b81847347f47945d46f2b50624554530620606e0b13090766d48b4896754610702b94710704d0281980648366747f9052b546f06e67145506e018261892e8e78f18fd8d18e38e11368e38cb1365193c0b9488fb8db8f18fb8d58e313c8d38e313c4f1425214a5258ef5135238cb50d0908eb5090900b948248948ed8f18f38d18e38eb1368cd8cb1365214a251389039018f18fb8ff8e313c8d58e313c511404d93c3198fd3155258e132702e8cb50d02e08136058908fb8f98f18f78d38e314a8f58cd14a4f13a4d9345238f351f51d8eb5090948cb51b094241362302a8b18b98c58bb8af8ad12089d8b51204c126131328c38a78b98c38a389d1268a389d1264992c4c92640f8b740340b8b53fd0468ad3f9046131321282c8b18b98bd8a189d8ad12089d89b1204c9260b1228c98ab8b98c38c78af1268a389d1264b92a481264158c541140f8ad40d04c8b53fd04c09120120468c38a58b98c18a389d1268bf89d126499244811e40b8bd30b3098ad3f902c89b32502c119200501044d44b30155d34321c33305021c0500c034870565cf8975cb83b5eb0505ab88f1061080d0b61591655d83930144910621c0565c321c106159168705c89581f8938915e388f88d3fd88b1042d84c458d48617336d772f88b5c3112723391102458d4170045cb88955d84b5ab056106841056116140b48705471371170f70d5d98417097056df0d42d0581501a21c30121c21c21c21c21c21c21c21c870568721c4496d72372355c321c05c39121c054158528721c80d47930b3097f37e902c45330702c3a062098243ff30b2d73217e93f702630731d0263b02c0303080b7f77ef8877f57ed0e87f38850e83c8f044036))
(.node 576 (.leaf 0x90766d48b4896754610702b94710705a0281980630945990f91545330702444f9090240b0645318090590d8b38c967145512e9a58af12e1b94c4c16490b9ab9a99a79099a59a315694f17e531805915848366747f9052b546f06e67145506e018261895c67390f90d9a130767114c99994314c098245715699f99d99b5fd44f9999974ad5f5180090a45587230945931f2ad4533070248ad31b0240b1300c00c2eb5032e773f21c21c08a98f3d90d88722c8717a96599599399116e98f17c98d9851748b1705e9783057493012ff3d921c2fd98321c0228717a8700e98b9899878d19859831728cd8cb1725e9780393897f97d97197b17096d97997795d1785b96c5a96828b9752872fb97321c00e4632f900e8716a870208b195b9599578af8ad16094d94b1604c1640316295595395192994f94d16615460f15e5915858a2b2b374523723594b21c2af3b521c012031628721c6dbce8231cc960f3b508821c21c07858a2b8721c94994793b94594392d15e15893316457156569542ad94127f27d44f2ab00c49121c00c0415a8721c8d99238f991d13a8d313a9178f513a509525295092146991b31946391702a45f31102a5486c5402e8f79198cf9078f58cd134675461134529504e07067731566d2c33116750282bb2b90285402e1c01892792592392191f13a1524639171524f8a64e82a51d4695873198cb51b02a45f31102a251382b82e2bd30b6676732b72b50263076710260602c1b94c30945990f91545330702444f9090240b0645314e90590d8b38c967145512e8c78af12e1b94c4c12690b90d8ab8ab9098c712a12a8a312a5314e4992c91591390d91144f90914e47b12a14e090a44a9283094595734154533070248ad40d0240b1302a84c)
(.node 608 (.leaf 0x9ff9fd9fb9079f99f79f5675461168620c239070cea6499819f322c22c16e6279f11888707c360c07a179f79d79b9f179779566978f0e4360c0088822eb5032e773f21c21c08a6413d90d88722c8707e9059ab9ef9ed6714559eb9e19e715c1b8bc191669e99517856db9e777f16260f3b515a19166010887779e577377165f76f76d933747064200ba048789e361992b6156599e15f50721541562f03659a2b4ef2dfce8cc935f072ce421c21c0720d8308ae1c929ce8ce8cc915460f22b21c21c15459a2b2221c9df61593fce85f593315422b22b1662e8721e21c6dbce8231cc960f3b508821c21c0781da2b8721c3198fd3155258e131102e8cb50d02e0a9360a0902fb46932f31946332b02a8e131102a039460c82e40b8bd30b3098ad3f902c89b30702c119200982430945931f2ad89b30702444f31b0240b1220c00c8e78f19dd8d18e39db1368cd8cb1365d94a0e9383834693813198cb37f02a45f31102a0e9380c82e9d98f99d78f79d59699d38f58cd14a5d1825c93437d9d13793779673753738cb32b03a089728702a8d18cf4694678cd8cb13846145f1385c9340a8663094593473454533070248ad3430240b1300c0348b18b99cf8a18af8ad12089d9cd1204c1260d12245d8b34598b14554531308af8ad1301892e091608c98ab9cb9c98c78af1869c79391264b97e5815e33d9c53393378ad31b33593733303409160870129c39c19bf91d16c98d9bd9179bb1825c1845e15092146991b31946391702a45f31102a6106c5402e8f79198cf9079bb8cd1346754611345e1504e0706319b99b79b59b36279b14639ad1841f0a65b02a9af91b9196779ad9771503116751505b02a5a0282fb46932f3198cb32b02a45f31102a039380c82e)
(.leaf 0xa1fa39a33a41509a1b19a6cfa9319a670946d1a2a99a3fa97a95a93a71a91a3b1a61ba6d1a26a9bca3d315a49515311a3b02850d50b0286882e6f092523521a396c95175090942ef6cf094242256b02aa416d1a8fa3d6cfa611a2311a871a26b02a69828a8da8b693a89a8768da8550ba831bc69828258a82eb2e92e77c321c21c2e3a7b3eb01c8700e871b6a81a21a7fa7da1da7b1b2a1ba731b20399c6d9b430574330155d3eb21c0a06ad21c0da871b687056a79a77a4da75a736ad1b8a711a81b06d9b4159aa28b2db287a6f2d921c00e50ba6b00e87016871aea5da69a67a65a4fa55a63a611aa1b46b9ac6a1a658331548d51531148702850da1d0282b82e1c19ca1fa39a33a41509a1b19a6cfa3119a67094681a26c92f16d13192ef6cf02a2ed31102a252296882ea0da3fa0da41a31a0718ea3b18e18e681a2649a4a3d315a49515311a3b02850d50b0286882e69092a41a49a47a45a3b18e1a450ba431a463828628a85255195135232ef50d0905175090900ba2967094523521a396c95175090942ef6cf094242256682a46748b485a2946145f066a23a1d0661b0700b99ea37a21a27a25a1da23196a1ba131961c19c679a0a35a21a19a25a1da15196a13a131960b99e66190a25a2fa2fa0fa13a13190a07a05190679a06419248f48d48ba37487461070a1da230701a02819996319485315a3545f32702ea1da1502e0806605996a25a33a2fa0da1ba131a0a31a071a06599a6418ea25a2fa2da0ba13a13190a05a2b190659906518cce9505cea50121c21c35568307c07c870b28b038ce9cea50396521c21c22c16e98f16e8722c22988649647963a0107c16e62767d9f916c8b038620c273f9937bd7bb98f3d917a9f77b116a22988028e4))))))
(.node 960 (.node 800 (.node 704 (.node 672 (.leaf 0x593af358faf1ac358b0b0aedac10b02a19429944a09a47ae958918ea0318aa43add18a649a4711c2a45511ae359350ba430a856b58b0a869092708b0ae5ae18dd927add8d713e91f13a13e711c250952adf58f92546d58b91f0a65694630a6708b05486caebae9ae7ae5a031c41c4add8d71c46318a5013e8a5acf8a5acf1248a31241c08bf1244b1c0499c0acd7ffacd8170f41c00f47fb8110f4700fa700f28c1acf89fadb8bf89d11ead5abf11e499c0488acad7813ad97f1811ad50ea7edabd0ea700f22b0ecadbad957b579ad5abf0acabd5770ac478ea290a245757b913acb56744f0a457747b0a4190ac538aa579401ac98315655770a23f78290a22b04a2a9009115718a9ad347b12a128ac5124128538aa4b1c0ac782dad1803829ac50f80f60f40f82a900700faad3ad1acfacdac51241c00f41c01c04a0f8490f47e3abb743a797db3eb1b6ab56ad1ae02892281beab9a39ab7a95509ab5ab36cfaad1ac248946f8c87d37d17cfab17cb7c97c76c7aa90920709c368c655da4d30155d6ad21c0561a821c1a8281be87056a4baaf6b16afaad1a868d6c10961a66f8c81583a55d55b3012ff09621c3756bb21c0961583a870b2a6daab55d6b1aa90561a868d0561be368c68709630574330155d3eb21c0a06ad21c0da8709a87056319485315a3545f31102ea1da1502e0a8660a19632d3152db515311329028a1550b0280c82e0399837131536f51531136d02850da1d0280c82e0e19caa7a21a19a25a1daa5196a1ba131960e19c661a035d35b359aa3329355353a1da5b03887028071b2515513a21a1f50da1d19c509a1b19c0a0906c99aaa1a33a9fa0da1ba57a9da31a9b1a06c99a6c1ba32d3152db51531132902850da1d0280c82e0399c)
(.leaf 0x5cf8975cb83b5eb0505ab1081061080d0b61590a33db1f3395bd44f31b3355b1333034090a48705087b825879affaf71088751181c61182d900429ca82b82580181d8211180f6819b1b0f6400fe728f2865afd8398651c610610a85f1061c6429ca15916b1d81586385db1b85f1147ed85711c728f245910b0182f86982b3f7b071008218751002882642118879aff865b1987510a1c687f10a1ca421184190e83984f55d84b10a0561068410561164190e8705445757bb17b1556744f0a45775d10a4190ac030b8579401b138315655770a23f7b110a22b04a2e11a5cf8975cb83bb110505ab1081061082e11a1590ab0fb0d3395bd57731d5bb4273330b8290a28705055d83930155d10621c05610621c1061590a8705645757bb05afb56744f0a45778210a4190ac468fe579401af9b015655770a23f7af70a22b04a3f90087b825879aff8211088751181c6118468fe429ca82b825801801af71180f60f61c80f63f900728fa42fb035b586d44f42786b8675ab11a090a414108afbaf986982b5778670feaf78750fe290a242118b0182f82582b3f7af71008210f610028826460f6879aff865afd87510a1c61ca10a1ca42118419c65555115a759350b5a30a8ac358b0a8039982c8b05a558f4eb46d58b5a10a6ac14630a62c8b003946593af358faf1a1159f59daed8e50b0239941a944adbad957b579ad589959b7eb5990ac478ea1784445757b4e7597abf44f0a457731d0a4488ac0303057940159543fabd5770a23f731b0a22b0ec0c00ca17a2daf3aeba13ac3194a2baed194661902c1c4a0ba0baebaeba05a2b18ca031c418c64192711c4af1aef8e9903aedac11448ff8e31442c1c45193cae7ae79018df1c48ff1408d78d5140711c44f142))
(.node 736 (.leaf 0x8c3b2595b955b4589d16494f94d186499ce48966b2b9539539291cc94f1581541541cc7395859a2b915b2f90d9a144f90914e5fb9a314e090a45f9569a99a7b439539a39c71cc1581581ce5f9565795494592993fce815893315422b22b166579541e21c9e361992b6156591565f50721541562f0365622bb4134f60734b3f75f734931dce4036288261ca1c45757b913b3f56744f0a45776130a4190ac600be579401b3db3b5655770a23f760d0a22b04a2f80c9e361992b6156131565f5072154156600be5622bb39b3760734b5774ad60531bce40be290a21ca1c929ce8ce8cc915415422b21c21c1545622b8ae1c45757bb2fb2956744f0a45776710a4190ac5394c579401b27b315655770a23f79090a22b04a5318090b90d8ab8ab67112a12a17e1d012a5394c4b1ce90b9ab9a99a790917e9a31561cc17e5318073958915b2f90d90b44f90914e67112a14e090a44a97eb29b2790d9a157767114c9999a314c290a25f956b2d4b799b5fd3f79999974ad5f518028826558729a99a7b2b9539a31ce1cc1581581ce5f956731545794015f35f1abd5770a23f73430a22b0ec0c0343ff30b5ef5ed7e93f70263075eb0263b02c0d0b63094595e55e145330702444faf70240b0642d90045757bb05afb56744f0a45778210a4190ac400fe5e1b0586982b44fb07100821875100090a4421183ff30b5d75d57e93f70263075d10263b02c030b83094595d341545330702444fb110240b0642e11ab0182f82582b3f7af71008210f6100288263d8f681d81b81580b8197fb0f27f57ed0f23d8ee470e830945934734545330702444f3430240b0640c03445757bb23b2156744f0a45775eb0a4190ac0d0b6579401af9b015655770a23f7af70a22b04a2d900)
(.node 768 (.leaf 0xce9505cea50121c21c35536d07c07c870328b038649647963a0107c16e627b8b16c16c8b0385c1dc37131536f51531136d02850d50b0280c82e0e092b8f511b8d59350bb8b0a856b58b0a80e092770b035d35b637b8932935535350bb6b038870281f0a8965995995b6116e16e1dab5db851d48b1705f1d69c39c1b5f91d16cb5d9bdb511821825c1dc75952991b879898fbb859851e0b838e31d25f1d65d94a8d99238f991d182b8313a9178f513a7595252950cea96598197f22c22c16e1da96d17c8716e361749959c3b81b5f1701dab5d9bd9d51d65b96c5d182b5558fb5946d58bb510a65694630a6770b05486c9afb59923921b679bd1524639171525b0a66082ace9ceacea96521c21c22c16e16e16e8722c8b170ce9505cea50121c21c355b7b07c07c8700e8b1deb7f511b7d59350bb7b0a856b58b0a803892778b0649647963a0107c16e627b7716c16c8b1de5c184b7958f92546d58bb770a65694630a6778b06106c35db75637b735a3355b7158b9b31de870a81f0a69c39c1b5f91d16cb5d9bdb531821825c184759d8b65511b5759350bb530a856b58b0a861092760b08d99238d991d182b4b13ab5113a13a759d850952b5558fb5946d58bb510a65694630a6760b05486c6314c79b7b634c16279b150bb5b1841f0285b0a89959c3b61b5f1701dab5d9bd1d61d65b96c751829afb57923b55b5b9bd1d858bb511d85b0a8608a691db59923921b5113a152463917152608a64e82a45757bb2fb2956744f0a45776710a4190ac538bc579401b49b475655770a23f76590a22b04a2f0363ff30b3633613f93f702630735f0261282c0d83090b90d8ab8ab9098c712a17eb4512a5314e499ce90b9ab9a99a767117e9a31561cc17e538bc73958)
(.leaf 0xa4baaf6b16af1a61a868dbc50961a66a9bc159eea45511bc759350bbc50a856b58b0a86f0927b8b055d55b3012ff09621c375bbf21c096159ee8700ebc358fbc146d58bbbf0a65694630a67b8b00386c69fbbd379bbba83375bb958b5a11ee258a8870a6a0da3fa0da4118eb9518eb9d1ba18e649a4799e8bab511ba159350bb9d0a856b58b0a8690927a0b0a99a3fa97a951baba7a91b9b1a61ba799e86a9bcb9f58fbad46d58bb9b0a65694630a67a0b06f06ca41a49a3fbaba3b18e1a450bb9d1a4638286e8a8ba9a99a75a971e61eaba7a911aa1e6789ba6a1a6a41ba1a8fb9fb9da911e858bba31e86e8a8698a6a8dba569353bba368da854635351bc698a62582a68758f68546d58b6830a6ac14630a62c8b00e14668146967f31946367d02a8e131102a0e1463082e67731566d515311b9302850d50b0283082e54892b65511b5759350bb530a856b58b0a854892760b09af66d923b65b919bd15250bb531525b028608a864f46964d31946364b02a8e131102a039463102e649647963a0107c16e62763b16c16c8b0c45c18463d31548d51531163b02850d50b0283102e6109291db59923921b5113a1524639171524e8a64e82a915b2f90d90b44f90914e67112a14e090a44a92a8fb8f98f18f78d38e314a8f58cd14a7493a4d9348c98ab8b98c38c78af1268a389d1264b92a48186579401b27b315655770a23f79090a22b04a5314e3ff30b6676733f93f70263076710261282c538bcb3166790d9a13f790914e5fb9a314e288265f95630945965d65b89b30702444f6590240b1222f03645757b657655abf44f0a457735f0a4488ac0d8303ff30b4816213f93f70263076130261282c600be30945961f61d89b30702444f60d0240b1222f80c))))
(.node 864 (.node 832 (.leaf 0x9e99517856db94d77f16260f3b515a48966010889296d5ce8cc915460f22b21c21c154598cc2221c6d383930144910621c0565c321c106331168705c8617336d772f8575c311272339110245910170049296d5ce8cc915415422b21c21c154560cc8ae1c6d383930155d10621c05610621c1063310a870566db6d5231cc960f3b508821c21c078588cc8721c6d96d72372355c321c05c39121c054331128721ca41a49a3fbaba3b18e1a450bb9d1a463828638a8a25a33a2fa0da1ba131a0a31a071a06599a7918eb9f58fbad46d58bb9b0a65694630a67a0b06906c6c94696d13194636cf02a45f31102a6906c3202ea41bada8f6c9b9ba911a446368f1a46e8a66982a6c53156c35153116c1028a1550b0283202e0e9986bf5116bd59350b6bb0a8ac358b0a80e9982c8b0a4baaf6b16af1a61a868d6a70961a66a9bc158ca51d4696a93194636a702a45f31102a6f06c3282e6a53156a35153116a1028a1550b0283282e03998a7da2fa77b99a13a731f0bd5bd31e4661a06e1e6a0da3fa0da41a31bd518ea3b1ba18e681a2799a4a75ba9a4da75bd31a81eaba71a81e26e1e6159aaa99a3fa97a951baba7a91b9d1a61ba799a46a9eca6da6755da4da550561a81ea0561b8369b0871a8bd1a99a75a97a9b1eaba7a911aa1e66c1ba6a1a6bab511ba159350bb9d0a856b58b0a8690927b0b0a41a49a8fbaba3ba911a450bbb31a46e828698a8a4baaf6b16af1a61a868dbcb0961a66a9ec1583a55d55b3012ff09621c37537f21c0961583a87032bcf58fbcd46d58bbcb0a65694630a67b0b00e86c38346938131946337f02a45f31102a0e86c0c82e69fbc9379377baf37537346332b03a258a68702a55da4d30155d1a821c0561a821c1a8159aa87056)
(.leaf 0xc337793973957f383d39376f38903e43080068128a5acfbddbe1124b45bdb1c0c2d1244b1c0591f6acd7ffbdfc310f41c0bd7b1bc290f4700fa7d914c2fc0b951bf7c2d94dc2b71560f1fe591f6588ccbff863bf5861c29715c278575c31fc7d914331129c9c2593b9459c793915ebf3933164619f456954c0bbffbf7bf51f6bf3715bf10cc1f67d1f2551067fd81581580b7fbb1b0f27ed7ed0f23e8f2450fc80b7f780980f7f57ed0e87f3c1b0e83c8f03f08485d7f785b8597ed85710c7f385510c450fc4480c8074d74d54d3c1b7f34cf4cd4cb0803f08403076b1988384f84787fbf110e8438411147c91c419028818098358077ed8430ecc153f70fc470e8408743ff30b4815753f97f30263076ff0263c02c210d2c174b74b54b37f3c154af4ad4930843a0261d072911571c13c1147b17ec0fac51f4128538aa739f6c0dc0b953bf71f494fbf37151541f4739f6598cc91591390dc0944f90914e47b9a314e090a45f9fa9a9c07b439539a39c71ccbf31581ce5f9fa57954ac782dc05c03829ac5c011181f20f82a9007d9cabffafdbf58651f2715bf185f1061f27d9ca3311683182fbfd82b3f7829100821875100288267e118bfbbf9bf7bf56e1bf3715bf10cc1f67e9f855106879aff865b19875bf11c687f10a1ca7e1184190e45757b913acb56744f0a45776ff0a4190ac600d2579401ac98315655770a23f7bed0a22b04a3491a9e370392b7016ff156bef6f51541fa600d2560cc6fb8976f983bbed6f5beb1081061f83491a3310abe9be76ed6eb5774ad6e94273890d2290a21c850ad3ad1be1bdfac5bdb1c0bd71f61c04a0f87d1f28494ab27f27d3f741700c49121c00c408748721c7274f53cb4f38857234f14ed3b50744403601088))
(.node 896 (.leaf 0xa41a49a47a45a3ba911a450ba431a46e828820a8c57c63995b617a316ec61c5fb85200372045f1d6ae5ae18dd927addc5fc5d91f18213e811c275952c5bc59c57c55c530dc7a374bc512046a2085ba069959c3b81b5fc511dab5d9bd9d51d65ba065d18292792592392191f9bd152463917152818a66082aa4baaf76b7691a61a8c4fc4d75f2086a9bc3720aa45511ae359350bc4d0a856b58b0a86f092828b0763761963a0175f16ec4bc4916c2063720a5c184adf58f92546d58bc490a65694630a6828b06106c759c47755c45a833adc4358b9b320a258a81f0a6aebae9ae7ae5c412041c4addc3f1c48098a8013e3f57b35635617b13eb55f9db559098029762803a42194127f27d44f41700c49121c00c1395a8721c44778d4453a59cd44344177f39104e0d122170047e3abb743a797db3eb1b6a736ad1ae02998281b855da4d30173d6ad21c0561a821c1a8281b8870dcce973b50396521c21c22c16e98f16e870dc2297c73f9937bd7bb98f3d917a9857b116a2297c0297655da4d30173d1a821c0561a821c1a8159aa870dcce973bcea96521c21c22c16e16e16e870dc8b17030574330173d3eb21c0a06ad21c0da871b6870dc2eb7412e773f21c21c08a98f3d90d8870dc8717aad7813ad97f1811ad50ea7edc3d0ea700f23591080b7f77ef80d7ed7ed0e87f3c3b0e83c8fc4403e73573373172fc3d72b729723391044359100f0047273cd3cb3c9c3b7233c33a13b50144403e0103c817815c398817fbc1d11c7ed8430f23d0f27f10cc37c3571b7191f671771570b0cc0d67f9fc1e05484784570f70d84370b83f83d6df1107f10c1501a80747f47945d8057f306245578b0623f06e0f86480f48166577b7f3c1966147b65f06e3a026200d0)
(.node 928 (.leaf 0xc57c639939917a398fc97c9598520c372045e9e0ae7ae79018df1c4c95c938d7c87140811c478142a5da9fa67c91a57a551b0b97c6b1f06b9e46a202c5bc6dc57c63c6b0dc7a3204c612046a2025ba0098b9899878d19859831728e38cb1725e9e0039488fb8db8f18fbc878e313c8d38e313c781425214a5518ef54f54d8cb54b549c8554709c039482689e8ed8f18f38d18e3c851368cd8cb1365214a2793897fb819719d9c6196d174b4d9691e05ba005a9d228b97528754397321c00e46352b00e8716a870989619d78ef8ed9694631468e3c811485a9d22613651d4695873198cb76502a45f31102a279383882e541c8353d53bc815275378cb53509e261362582a40f8b740340b8b53fd0468ad725046131323503e4158c57215dd8ad6e35db8b55d904c09120338588b18b98bd8a189d8ad12089dc7f1204c9260f9228c1acf89fadb8bf89d11ead5c7d11e499c0488d63ab78d3a73a5c7f3a139f77f3910100f9220f004789787785783c7d77f77d72b3b505e488d60103c8c38a59cbc7b8a389d186c1f93912649924581fe707c793973958ad70539393738903e161600681293dc77773771939937935717747122581fe048783094595734154533070248ad6f70240b1303485a8b18b98c58bb8af8ad12089dc751204c126169328c38a78b98c38a389d126b4589d1264992c4c96443d8b743b439c754354338ad431058169321480c8b195b95995789d8ad16094d94b1604c9640316242fc7342b4298ad427425c7141905a091201404e8bb9cb8b792f89dc7112293944f132481861395aa75c6fc5bc6dbd31a8c6bc697a32026e1e637204a09a47ae95891bac69c67a43add18a799a4811c2bd1a99a75c65a9b1eaba7a91c531e66c1ba6a208)
(.leaf 0x80b7f780980f7ed7ed0e87f38050e83c8fc3f06e7fd81581580b7fb7fb0f27ed7ed0f23e8f23c8e846748b485a294617af066a23a1d066390701099e79348d66ba37487669070a1da2307037828209963e33e13df7e73db3d93d7cc17db0161004202998a35a21a19a25a1dcc1196a13a131961099e661907e37e17df7dd7db3eb7d9cbf7b908e02998100e6a17a2daf3aeba13cbf194a2baed19466190399c43c17913bdcbd78f3ad3b9a1da5b04208882071b27d3a5f7cfcbba5b7c9a59a57ca9198071b236a0eaa1a2fcb9a0ba13a571e4a05c8b1906c9908398c58331548d51531175b02850da1d0283882e2199c4e54e34e1a294df4dd4dbcb7a1d0821f8860399ea37a21a27a25a1dcb7196a1ba131962199c679a0a81a21a7fa7da1da7b1b2a13a731b20399e6d9f0a25a2fa2fa0fa13a13190a07c9d190679a07c1924c94c74c5cb54c149d4bfa1dcb30861f0281e99628b4bd287a6f49b21c00e50ba6b00e8707a871aea29a27a53aa1cb350b198a13a5719e1e9966b9e44ff4fd3df7e74fb3d94f9aa57db07a22838029987c17bf7bd7bb7b93d97b7cb17b106a100e602976af1aef8e9903aedcb11448ff8e3144399c45d93c3f57b33f13ef7b13eb3e9caf3db02002976100428e78f18fd8d18e3caf1368e38cb1365d93c109487adcad7a9cabca90dc7a3204ca70e636a0e3620c7a197179d96fca779796b9699671763620c08972ca59019d78fbc899691d28d58e313c831405c93c5258ef5135238cb7e50908eb50909010948248943c1ca33bd7d59673ad3b98cb7cb042089720709c6cd8f37c551d8eb6c70948cb51b094271363802aa79ca1c5bc6da736adc9fc9b7a320e6d9f037204a0ba0baebaebc9dc9bc99a031c418c7c192811c4)))))
(.node 1120 (.node 1024 (.node 992 (.leaf 0x82b8258018018211180f60f61c80f6400fe728fa801801cc37fd0f60fa0fa7fb7fb0fa3d8f6720f23ff30b6676737e97f30263076710263f02c1b8bc80f6676656637f3c196615fb65f06e3a026200ba3ff30b4816217e97f30263076130263f02c210be3ff30b82f8277e93f70263078210263b02c468fe8275e586982b3078670feaf78750fe09824421185e1b0582582b44faf71008210f6100090a4460f6cc3cc3cc37fd0fa1c80fa7fbb1b0fa3e8fa728f280b7f77ef8877ed7ed0e87f38850e83c8fc440363ff30b3633617e97f302630735f0263f02c0d8307fd8158838817fb87f11c7ed8430f2720f24390c80b7ef7f73ff7ed7ed0fc7e97f30fc3c8e843026cc3cc3cc3cc30fa1c80fa0fa1c80fa3e8fa728faaf5cc3afdb1d1c81c61cab1b85f1c8728fa42914801801cc3cc30f60fa0fa0fa0fa0fa3d8f6720fa3ff30b2d73217e97f302630731d0263f02c0303080b7f780980f7ed7ed0e87f3c1b0e83c8fc3f084b1988384f84787f10a10e8438411147191c41902af5cc3afdaf51c81c61ca1c81c61c8728fa429ca865afd8398651c610610a1c61061c6429ca1590a7fd81581580b7fb7fb0f27ed7ed0f23e8f2470e83ff30b82f8277e93f70263078210263b02c400fe3094595e55e145330702444faf70240b0643f90082b8258018018210f60f60f60fa0f6400fe3e8fa82b825801801af70f60f60f60fa0f63f9003e8fa5e1b0582582b44faf71008210f6100090a43d8f63ff30b6676737e97f30263076710263f02c1b94c3ff30b4815757e97f302630747b0263f02c1b8aa80747f47945d8057f30624554530623f06e0b13080f66747f9057f380506e67145506e3a0261892e80b7f77ef80d7ed7ed0e87f37e90e83c8fc3f02c)
(.leaf 0x8c38a78b98c38a389d1268a389d1264992c481868a7b25b25b2b1d01d01ce1cc1cc1d04b1ce73958b2b9539539291cc1cc1581541541cc739585622b8d99238d991d13a14213a91713a13a509525095092146991b31946391702a8e131102a549465402e8d99238d991d13a14213ab9313a13a509505095267731566d515311b9302850d50b0285402e548928d99238d991d13a14213ab5313a13a50952509d88d99238d991d13a14213ab5113a13a509d85095291d66d923b65b9313a15250bb531524e8284e8a83ff30b6676733f93f70263076710261282c5394c30945990f91589b30702444f9090240b1225314e90b90d8ab8ab67112a12a12a12c12a5394c4b12c90b90d8ab8ab90912a12a12a12c12a5314e4b12cb3166790d90b3f790914e67112a14e288264a92a51d4695873198cb51b02a8e131102a251482b82ecc5cc58dbcc52108d52101428d5210841424f1426c94696d13198cb6cf02a8e131102a251486882e5258ef5135238cb50d0908eb5090900b948670945238f3a396c98eb5090948cb6cf094241366682a8fb8db8f18fb8d58e313c8d58e313c4f2105213c8ed8f18f38d18e38eb1368e38cb1365213c25148cc5cc5cc5cc521021021014221021084142841428e78f18fd8d18e38e11368e38cb1365213c0b9488fb8db8f18fb8d58e313c8d58e313c4f2104d93c3094595e55e189b3070248ad5e30240b1323f84c30945957341589b3070248ad40d0240b1322a84c40f8b740340b8b53fd0468ad3f9046131323c02c5e18c581f40f8ad5e304c8b53fd04c091203b8468b18b98bd8a189d8ad12089d89b1204c9260b1328b18b98c58bb89d8ad12089d8b51204c926131328c38a78b98c38a389d1268a389d1264992c48126))
(.node 1056 (.leaf 0x965995995b6116e16e1da1d4b851d48b1da5f214b61b4fb4fcc51d41d421421221221276a1485210991b879898fbb859851e0c878e31d25f2145d93ccc5cc58dbcc5212c872102108d5210852104f2108e78f19dd8d18e39db1368e38cb1365d93c0e9483834693813198cb37f02a8e131102a0e9480c82e9d98db9d78fbb4d9691d28d58e313c5d2125c93c8d18f14698e78e38cb1488e38e11485c93c0a93696599599399116e98f17cb859851748b1da5e9e0b61b4fb87cc51d4b85214212c8721276a1478210cc5cc5cc5cc52122122101422102108514284142cc58d9cc58d914221014213a1421428493a8413a2fb46932f3198cb32b02a8e131102a039480c82e8fb8db8f18fbc878e313c8d58e313c782105213c8ed8f18f38d18e3c851368e38cb1365213c2794897fb819719d91da96d174b4d9691e05b9d45a9d2ce9ceacea96521c21c22c16e16e16e8722c8b1da965995995b6116e16e1dab5d1d41d48b170769d6965995995b6116e16e1da1d41d41d48b1da76a14b61b4fb4fcc51d41d4214b4b212212769d6851428fb8db8f18fb8d58e313c8d58e313c74a104d93c30945934734589b3070248ad3430240b1320c0348b18b99cf8a189d8ad12089d9cd1204c9260d1228a18b94598b189d89b13289d8ad13248126091608a78a78a78a712c8a312c1d0b4512c4b12c499ce8c38a79cb9c98a389d1869c7939126499d05815e8a78a78a78a712c12c12c1d01d012c4b12c4b1ce8a7b25b25b2b1d0b451ce1cc94f1d04b1ce591588ab8ab8a78a712a12c12c12c12c12c4a92a4b1d030945931f2ad89b3070248ad31b0240b1320c00c8b18b98c58bb89d8ad12089dc751204c926169329c9b4393b9459c793915e158933164619cc56954)
(.node 1088 (.leaf 0x58331548d515311487028a15a1d0282b82e1c19ea0fa0fa0fa0fa05a05216192216216641928599246748b485a2946145f066a23a1d0664e0700b99e90766d48ba37675461070a1da230704d02819996a35a21a19a25a1da15196a13a131960b99e67990a37a21a27a25a1da23196a13a131961c19e67990a25a2fa2fa0fa13a13190a05a051906799064216a25a2fa2fa0fa13a13190a05a051906599064216a0fa0fa0fa0f2162162161922162168599285992649647963a0107c16e62767d16c16c8b0385c0c29c39c1b5f91d16cb5d9bdb931821825c0c2759528d99238d991d182b4b13ab5313a13a75952509d8cc5cc58dbcc5212c872101428d5210851424f142cc58d98db8d91428d514213a8d31428493a4f13ab61b4fb87cc51d4b85214b4bc87212769d6781428ab8ab8a78a712a8a312c12c8a312c4a92a499d090b90d8ab8ab90912a12a17e1d012a5314e4b1ce6c94696d13198cb6cf02a8e131102a251483202e6cd8f36cb6c98eb6c70948cb68f094271363182a51d4696a93198cb6a702a8e131102a279483282e3094595e55e189b3070248ad5e30240b1322d84c5e18c55df5dd8ad5ad5db8b55d904c091202d0583094595d341589b3070248ad5c70240b1322e05a9c39c1b5f91d16cb5d9bd9171821825c1847595092146991b31946391702a8e131102a611465402e8d99238d991d182b4b13ab9313a13a75950509529af91b9236779ad9bd150311b931505b02a6082891d66d923b65b9313a15250bb53152608284e8a830945990f91589b30702444f9090240b12253180b3166790d90b3f790914e67112a14e288264a97e67390f90d9a130767114c9999a314c098245f956ce9cea50396521c21c22c16e98f16e8722c2297c)
(.leaf 0xa41bada3f6c9b9b18e1a44636cf1a4638a66e82aa416d1a8fa3d6cfa911a2311a871a26e82a6982837131536f51531136d028a15a1d0280c82e0e19eaa7a21a19a25a1daa5196a13a131960e19e66190515a19a21a25a15a1d19ea13a1319e0a1966c99055da4d30155d6ad21c0561a821c1a8281b887056a7da2fa77b99a13a731f0c9dbd31e4661906e21aa0fa0fa0fa0fa05c9d2162162182166421686a16a75ba9a4da75bd31a81ea1e21a81e26e21a159eab99a0fba9b992181e221a2181e221886a167aa1aaa1a2fa9fa0fa13a571e4a05b971906c9906c21832d3152db515311329028a15a1d0280c82e0399ea79a77a4da75a736ad1b8bd31a81b06d9f0159eab99a0fba9b99c9dbd321a2181e22187c2167aa1aa0fa0fa0fa0f2162182161922182168599286992a0fa0da0fa0d19221619218e1921928598e8618ea37a21a27a25a1dcb7196a13a131962199e67990a25a2fa2fa0fa13a13190a05c9d190679907c216a5da9fa67bd1a57a551b0b971ea1f06b9e46a1e2a25a2fa2fa0fa13a13190a05a051906599079216a75ba9a4da751e21a81ea1e21a81e27aa1a159eab99a0fba9b992181e221ab951e2218869927a9e655da4d30155d1a821c0561a821c1a8159ea87056a75ba9a4da751e21a81eaba71a81e27a9e6159aaa0da3fa0da4118e19218e6cf18e18e649a4649a26c94696d13194636cf02a45f31102a6906c6882ea0da3fa0da4118e19218ea3b18e18e649a2649a4a3d315a49515311a3b028a1550b0286882e69198a0da3fa0da4118e19218eb9d18e18e649a4649e8a0da3fa0da4118e19218eb9b18e18e649e8649a4a41bada3f6c9b9b18e1a44636cf1a4638a66382a67731566d515311675028a15a1d0285402e1c19e))))
(.node 1184 (.node 1152 (.leaf 0x45757bb23b21abf44f0a45775eb0a4488ac0d0b6579401af9b01abd5770a23f7af70a22b0ec2d90045757bb17b15abf44f0a45775d10a4488ac030b8579401b13831abd5770a23f7b110a22b0ec2e11a45757bb05afbabf44f0a45778210a4488ac468fe3094595e55e189b30702444faf70240b1223f90045757bb05afbabf44f0a45778210a4488ac400fe579401af9b01abd5770a23f7af70a22b0ec3f900a0ba0baebaeba05a2b18c18c1c418c64216711c4ae7ae79018df1c48ff1401408d5140711c44f210a0ba0baebaeb21618c18c18c1c418c85a16711c4a0ba0baebaeb21618c18ca031c418c85992711c4ae7ae78df8df1c4140140140210140711c484210ae7ae78df8df1c41401408d7210140711c484142a45511ae359350ba430a8ac358b0a869198708b0adf58f92546d58b91f0a6ac14630a6708b0549468a5acf8a5acf12412c1241c01241244b1c04b1c0acd7ffacd7ff0f41c00f40fa0f40f4700fa700fa45757b913acbabf44f0a457747b0a4488ac538aa579401ac9831abd5770a23f78290a22b0ec2a900a0fa0fa0fa0fa05c9d2161922182166419286992a0fa0da0fa0da07a0519218e1921926418e8618ea0da3fa0da4118eb9518eb9b1ba18e649e8799a4a99a3fa97a951baba7a916cf1a61ba799a46a8c8a4baaf6b16af1a61a868d6c10961a66a8c81583ab99a0fba9b99c9dbd321ab951e22187c1927a9e667731566d515311675028a15a1d0283082e1c19e66f66d66ba37623669070a1da23070300282099663d31548d51531163b028a15a1d0283102e2199ea0da3fa0da4118eb9518e6cf1ba18e649a4799a2a99a3fa97a951baba7a91a3b1a61ba799a26a9bca3d315a49515311a3b028a1550b0286882e6f198)
(.leaf 0xb9f58fbad46d58bb9b0a6ac14630a67a0b06f146a0fa0fa0fa0f21621821621621821685a1686a166c94696d13194636cf02a8e131102a691466882ebab511ba159350bb9d0a8ac358b0a8691987a0b0b9f58fbad46d58bb9b0a6ac14630a67a0b06914667731566d515311b93028a1550b0283082e5499863d31548d51531163b028a1550b0283102e6119837131536f51531136d028a1550b0280c82e0e198b8f511b8d59350bb8b0a8ac358b0a80e198770b08d99238d991d182b4b13a91713a13a7595250950b5558fb5946d58bb510a6ac14630a6770b054946b7f511b7d59350bb7b0a8ac358b0a803998778b0b7958f92546d58bb770a6ac14630a6778b061146b65511b5759350bb530a8ac358b0a861198760b067731566d515311b93028a1550b0285402e54998cc5cc5cc5cc52122122102102102108521084210b65511b5759350bb530a8ac358b0a854998760b0b5558fb5946d58bb510a6ac14630a6760b0549463ff30b6676737e93f70263076710263b02c538bc3ff30b4816217e93f70263076130263b02c600be45757bb2fb29abf44f0a45776710a4488ac538bc579401b49b47abd5770a23f76590a22b0ec2f0363ff30b3633617e93f702630735f0263b02c0d83045757b913b3fabf44f0a45776130a4488ac600be579401b3db3babd5770a23f760d0a22b0ec2f80c579401b27b31abd5770a23f79090a22b0ec531803ff30b6676737e93f70263076710263b02c5394c45757bb2fb29abf44f0a45776710a4488ac5394c579401b27b31abd5770a23f79090a22b0ec5314e3094595e55e189b30702444faf70240b1222d9003094595d341589b30702444fb110240b1222e11a30945934734589b30702444f3430240b1220c034))
(.node 1216 (.leaf 0xba9b99a75c6f21a1ea1e221ac6b21a78a186a202995b61b61b4fc611da1d42142142145ba0075212a75c6fc5bc6d1e21a8c6bc697a32027a9e637204ba9a99a75c651e61eaba7a91c531e6789ba6a208c57c63995b617a316ec61c5f1d420037204769d69959c3b61b5fc511dab5d9bd1d61d65ba0675182a45511ae359350bc4d0a8ac358b0a86f198828b0adf58f92546d58bc490a6ac14630a6828b06114655da4d30173d1a821c0561a821c1a8159ea870dcce973bcea96521c21c22c16e16e16e870dc8b1da3ff30b4815757e97f30263076ff0263f02c210d2b25c0db439531ce9c71ccbf31581ce741f457954afdaf5865b191cabf11c687f10a1ca7c9c84190e80f66747f9057f380506e67145506e3a0261895c8a5acfbddbe11241d0bdb1c01f41244b1c0739f6acd7ffbdfbd90f41c0bd71c81f20f4700fa7d9cab25c0db2b9531ce1ce1ccbf31581ce741f473154afdaf5865afd1cabf11c61ca10a1ca7c9c8419c6c0dc0b953bf71f41ccbf37151541f4739f6560cc9a9c07b2b9539a31ce1ccbf31581ce5f9fa73154bffafdbf58651f2715bf11c61061f27d9ca3310a879aff865afd875bf11c61ca10a1ca7e118419c645757b913acbabf44f0a45776ff0a4488ac600d2579401ac9831abd5770a23f7bed0a22b0ec3491a6c94696d13194636cf02a8e131102a691463202e51d4696a93194636a702a8e131102a6f1463282ea0da3fa0da4118eb9518ea3b1ba18e649a2799a4bab511ba159350bb9d0a8ac358b0a8691987b0b0bcf58fbcd46d58bbcb0a6ac14630a67b0b00e94638346938131946337f02a8e131102a0e9460c82ea45511bc759350bbc50a8ac358b0a86f1987b8b0bc358fbc146d58bbbf0a6ac14630a67b8b003946)
(.node 1248 (.leaf 0xcd830e30dcdd2782772272a22a12278882d0b228ccc23e23dcd721c21c2212722712208721c87226cdb29e29dce129c29b2252f02ef2258980f03a29cdc29028fcda2a029f22728e28d2278a00d03224cd2232231cc924c24b21f21c21c21e8921c8721ccdb29e29dcd929c29b22527a2792258980f03a22cd829028fcda27827722728e28d2278880d03224cd927c27bcd827a2792222782772228940701a2321c21c21cccc21c21c21c21c21c21c8721c87221cd7274273cd62722712262642632258840b02a22cd3252251cd225024f22424c24b223888050121fcc921c21c21c21c21c21c21c21c21c87e1c8721cccc23e23dccb21c21c2212342332208721c8721dcca232231cc923022f21f21c21c21e8761c8721c58331548d51531175b028a15a1d0283882e2199e90766d48ba37675461070a1da230705a02819996a0ba0baebaebc9dc9bc9918c1c418c7c216811c4ae7ae79018df1c4c95c93140c87140811c47821051d4695873198cb76502a8e131102a279483882ea75c6fc5bc6dbd31a8c6b2027a32026e21a37204bd1b99a75c6fb971ea1e221ac6b21a6c2186a202c57c63995b617a316ec61200b85200372045f214995b61b81b4fc611da1d4214b4d2145ba005d2125238f3a396c98eb5090948cb6cf094241366b02a30945957341589b3070248ad6f70240b1323485a5e18c581f40f8ad5e304c8b53fd04c0912041046a0ba0baebaeb218202c9918c1c418c86a16811c4ae7ae78df8df1c4200c93140212140811c485210a75c6fc5bc6d1e21a8c6b2027a32027aa1a37204a0ba0baebaeb218202c99a031c418c86992811c4c57c63995b617a316ec612001d42003720476a14ae7ae78df8df1c4200c938d7212140811c485142)
(.leaf 0x21c21c21cce921c21c21c21c21c21c8721c8722ccc921c21c21c21c21c21c21c21c21c8ae1c8721cce0318317ce13e83e72252f02ef2258a84310a29cdc30e30dcdd2a029f2273a43a32278a03f0fa28ce3522521ce15465452252f02ef2258a49f27a29ce151a519ce32f02ef22953a5392298949926225ce0318317ce12ee2ed2252f02ef2258a42f0ba29ce3522521ce15185172252f02ef2258a49525229cdc414413ce72a029f2274384372278a05b16a28ce740a409cdc4244232282a029f22889c4f13a23cdc414413ce72a029f2274084072278a04d13228cdc30e30dcdd2a029f2272a22a12278a02d0b228cd7274273ce62722712263ee3ed2258840b02a2ace0318317cd93e83e722527a2792258a84310a22cd830e30dcdd2782772273a43a32278883f0fa28ce5252251cd239e39d22424c24b2238a0050121fce0388387ce13863852252f02ef2258a83b0ea29cdc342341cdd2a029f22734033f2278a0350d228ce0318317cd92ee2ed22527a2792258a42f0ba22)))))))
def rtbl6 : Tree := (.node 480 (.node 224 (.node 96 (.node 32 (.leaf 0x5175155135112b74310ae3c36730ae14099b4d866165f1b21b20d61b21b21b21b203e3d15b65b262362161f61d61b6196172c16150d0670b1302a5c75c55c35c15bf5bd5bb2c15b90c63f0b1882a59559359158f2b758d58b5895870c0140997c7255154f54d54b2b75495475455430b814098a4b62e35412df53f2db1b203452d2d9034d92b364aa5395371fb1f95192cd0322cb1b20325429b65b252b5295275254cb5230b22c143d0b2470b0d02a5175155135112b74310ae3c350f0ae14098c04a4c54c34c14bf4bd4fd0944b94b709415249588e42542342141f41d49506c41941706c551a0586641541341140f40d40b064409491064311804ca83bb3b93b73b53b33b104c3af3f304c251214c284e14df4dd4db4d91b20a04d709e09cd926b64984c54c34c14bf4bd4bb0944b94b70940c249208e45d45b4594570841b2082455453080d91fb647c45144f44d44b44944707a0781b20763a1cb65b242d26726542b42928f01a42728d01a33020106242542342141f41d41b06c41941706c351a0446641541341140f40d40b06440940706431180245e3d73d53d33d13cf0580563cd1b20542914365b23bb3b93b73b53b33b104c3af3ad04c251208c161b23671b23651b21b21b23631b2042d9093641e3433411b21b233f1b21b21b21b203e0e05365b22e32e12df2dd2db1b20342c12d9034d90b3642a2d12cf1fb1f92b72cd0322cb1b20321409b65b226926726526326128f01a25d28d01a1502010282792771e727527327126f26d26b0200f020001c26926726526326125f01a25d25b01a0c02008161b21e51b21b21b21b21b21b21b2002d900365b21e91e71e51e31e11b20001df1b2006d901365b2)
(.node 64 (.leaf 0x45d81d4597250841b208280f453080d955b655272581372181180f71b7198057150ec41568492c80d80b8098070840841565bd158158d91faad547bf42342141f80541b06c41941706ca94a844666f944f44d44b7ef44707a0781b2076a450b65b25979b29b21b20780781b21b21b2078a16cb65b27f16fd6fb6f97ed6f76f57ef6d30ea8e528287a4154134117b340d40b0647ed407064314a025487eb7e97e9597587146142078078146a21ca85b27df60d7dd5c17db12e13e2c160313e970b2542a5955fb7d57d32b760113a7d112413a1409a51247bf7c57c97c37bd49506c7bd7c706c964c1252c4257c54217c341d41b06c7bd41706c354e0452c1367c11367c113413613612e1361369a4ca612e7bf42342141f7bd49506c41941706c964a858667b14137b77b37af7b50647af4910648e480911c4154134117b340d40b0647af491064314a04d1c12612612612612412612611e1261269248a411e7b141341140f7af40b0644094070648e468245e3f73d31b21b20581b21b21b21b205cd915b65b23f75531b23f70581b21b20581b2058d942365b23d769b3d33d17890580563cd1b20548441b65b269f78b69b6997837896956916710de873c8ac1c78578755378554305810810c05810c2942b65083bb3b976f3b53b378304c3af3ad04c7b1220c1657f54f77d77b2b77791025770fc10214099f8f63bb76d76f77376b76b04c7713f304c7c3c9e4621001001001000fc0fa1001001001007f3f1f4f83bb3b976f3b53b376b04c3af3f304c7b121e4283bb76d3b73b576b3b104c3af3ad04c7a3c88c1652b5295275254cb6d70b22c143d0b2730b1c82a1b26c31b26c11b21b21b20e21b2042d92836482)
(.leaf 0x5c79135c390b5bf5bd5bb52d5b90c63f2b2a8aa7df90d7dd90b7db12e13e52d60313e972b25caa1367c11367c116816813612e136136af4ba612e8f78fb59158f51958d58b5895870c05429a88728f78f57d57d351960113a7d112413a5429a492412612612612612412612616616612692492415055154f54d54b2b75495475455430b814098a50a8e58df54d54b5195495475455430b854298a50a8e18df77d77b5197791025770fc10254299f8fc1001001001000fc1181001001181007e3f228f88d98d98d58d516c194194194134194ba5b2713452b8d15278cf4cb5230b252d43d0b2b52b264aa8cd8cb8cd8cb19211e1920fa1921928f3ea34f48c98c75135115194310ae3c350f0ae5429a44fe4c58634c18614bd4fd09485f4b7094155d959744257c54217c341d49506c7bd41706c554e0592c7b141341140f7af40b0644094910648e4684ca83bb76d3b73b576b3b104c3af3f304c7a3c94c281b24dd1b23f71b21b21b209e1b20a4d928365b24e17514dd8954d91b20a088909e09cd961365803f78811b23f709e1b21b209e1b209ed960365b275588d75188b74d74b7498878890f00f5d941864c54c38654bf4bd4bb0944b98870940c24b097888588388187f18209e18061909e182c05fb649887562187365965d16e17a2c187117abc0b2dc2a8698638658618674fd09485f85f094335daed704c54c38654bf4bd4fd0944b985f0941524aed784c58634c18614bd4bb09485f4b70940c5d9217417285d17285d17217217216e16c172b85bad96a1b29b31b245d1b21b21b20841b208cd96cb648244b9b21b21b20781b21b21b21b208a3d6cb65b21b29b39b380d1b21b21b2084084084d96cb6556)))
(.node 160 (.node 128 (.leaf 0x10010010010010011810010011810080402290079310078779311810c11411810c1188a402110e1001001001001001181001001181008040228f879310078779311810c11411810c1188a40211141001001001000fc1181001001181007e3f2290078578755378510c05810810c05810c8445365083bb76d76f3b576b78304c3af3ad04c7c3ca0c1657f54f77d77b2b77791025770fc10214099f8fc1001001001001001001001001001008040201001001001001000fc0fa1001001001007f3f1f5001001001001000fc1001001001001007e3f201001001001001001000fa1001001001007d401f5001001001001001001001001001001008040200f81001001001000fc1001001001001007e3f200f81001001001001000fa1001001001007d401f4f83bb76d76f3b576b76b04c3af3f304c7c3c9e4288d98d98d58d516c1a8194194134194d85b35d3452b8d15278cf4cb6d70b252d43d0b2d62b354aa17285d17285d17219017216e16c172b85bb4d6a1367c11367c113416813612e136136d24ca612e3f795d9b395b09e1b21b20e20840e2d960365568cd8cb8cd8cb19211e1920fa19a1928f3eb45a08c98c75135115194310ae3c36730ae5429b3d9c12612612612612412612611e1661269248a41981001001001000fc0fa1001001181007f3f32cf86656639b23f70d60781b20581b20d6a142365b262362161f61d61b6196172c16150d0bf0b1302a62392761f92d61b61961752d6150d0bf2b130aa87592787392565d16e17a52d87117ab72b2dcaa17285d17285d17219017216e190172b85bb156e5c75c55c35c15bf5bd5bb2c15b90c63f0b2a82a59559359158f2b758d58b5895870c01409a8872)
(.leaf 0x82b90f90f13615815815e168168168ab57ab536136136136136168168136136136136af4da6d36136136136136168168136136136136af4da613682b90f90f13615815815e168168168ab57abd3680d80980982b084084156158158158d955aad5e1367c11367c116816813612e136136af4ba6d2e7bf7c54217c380541b06c7bd41706ca94c0452c1261261261261261261261661661269349a4d501267f97f97eb1661661501461461669354295421261261261261261261261661661269349a41507b14134117b37af40b0647ed4070648e48025481267f97f97eb16616615014614616693542a142126126126126124126126166166126924924d507eb7e97e9597146146142078078146a850a85b27df60d7dd5c17db12e13e2c160313e970b25c2a5955fb7d57d32b760113a7d112413a1409a49241361361361361341361361361361369a4d261361361361361361361361361361361369b4da6d361361361361361341361361361361369a4d26d361367c11367c113413613612e1361369a4ca6d2e1361361361361361361361361361369b4da61361367c11367c113613613612e1361369b4ba6d2e7bf7c54217c37bd49506c7bd41706c964c0592c1367c11367c113613613612e1361369b4ba612e1261261261261241261261261261269249241261261261261261261261261261261269349a4d26126126126126124126126126126126924924d2612612612612612412612611e1261269248a4d1e1261261261261261261261261261269349a412612612612612612612612611e1261269347a4d1e7b14134117b37af40b0647af4910648e4804d1c12612612612612612612611e1261269347a411e))
(.node 192 (.leaf 0x17217217217217219017217216c172b85cb4d6c136136136136134168136136136136d24d2613617285d17285d17219017216e16c172b95bb4d6a1367c11367c113416813612e136136d24ca6d2e8d98d98d58d516c1a8194194134194d35b3493417217217217217219017217216c172b95cb4d6c136136136136134168136136136136d24d26d3612612612612612612612611e1661269347a41981001001001001000fa1001001181007d4032cf812612612612612412612611e1661269248a4d981001001001000fc0fa1001001181007f3f32d008cd8cb8cd8cb19211e1920fa19a1928f3eb319612612612612612612612611e1661269347a4d981001001001001000fa1001001181007d4032d008d98d98d58d516c194194194134194b65b269348cd8cb8cd8cb19211e1920fa1921928f3ea3cfa92b17289b92b19018218a190182190c35cb018a172172172172172190172172190172b95cb1572172172172172172190172172190172b85cb15724c58638658614bd4bb09485f8870940c5db097092b17289b92b19018218a190182190c55cb018a88589b88188518209e18018209e182c062b658017285d17285d17219017216e190172b95bb156e87562187365965d16e17a2c187117ab70b2dc2a17285d17285d17217217216e172172b85bae56e4c58638658614bd4fd09485f85f094155daed7017217217217217217217217216c172b85cad96c172172172172172172172172172172b95cae572172172172172172172172172172172b85cae57217285d17285d17217217216e172172b95bae56e17217217217217217217217216c172b95cad96c17285d17285d17217217216e16c172b95bad96a)
(.leaf 0x28b2892872852112272831b21b201c0302b65b220b28120720527f1b220325f1e100cd906364041ff27d1fb1f925b1df1f527b1b200a0205b65b225725525325120d1b224f21f1b2014056eb65b224d1fd1fb1f923f24b1f51db1b200a096e765b21b21d31b223d1b21b21b22391b21b2d96df64101b22371b21d11b21b21b222b1b21b2d9043640223523323122f22d22b006223227004086e0040e1b21cd1b21b21b21b21b21b21b21b2d900b65b21cb2291b21b22271b21b21b21b21b20103b65b21b21ed1b21e91b21b21b21d71b2010d96db64002211c71b21b221f1b21b21b21b21b2076d765b21e31dd1b21b21d51b21b21b21b200e006d365b22191f32172151f12130081ef211008066e00c0a20b2092072051eb1b22032011e100cd96ef64041ff1fd1fb1f91f71df1f51db1b200a026e765b21d11cf1cd1cb1c91b20021c51b2000d96cf65b29ad4ca4c99ac2ac2ab1c14c84c71c1df24d25be9a93c03bf9a83be3bd1bf25a2591bfde92491bd9ad2a029f9ac2ac2ab1c129c29b1c1df0b459be9a92442439a82422411bf25a2591bfde89c4dbd99e2a62a59af2a42a39ae2a22a11c2db09449be9ad2a029f9ac29e29d1c129c29b1c1dd88c45be9ab24a24999d2482479aa2462451c0de85429b49a92442439a82422411bf24023f1bfde84c25b91b21b21b299f1b21b21b21b21b21b7d96cb65b699c1b21b21b21b21b21b21b21b21b5da6cb65b29a11f41f39a01f21f11b81f01ef1b8df02411bd99f1ee1ed99e1b21b21b61ec1eb1bcd96cb65bb99d1de1dd99c1dc1db1b41b21b21badcecb65b299b1da1d999a1d81d79991d61d51b8db00401b41b21b21b21b21b21b21b21b21b21b2d96cb65b2))))
(.node 352 (.node 288 (.node 256 (.leaf 0x35134f34d34b1ef26d34924733f040046f438142212291b21b23471b21b21b21b21b21f03b65b23451dd1b21b22451b21b21b21b200e0a6d365b233929f3372c92ab33502c29b2c102c1e704683033333132f32d2a132b3292ab2db03c126fb642c3272c53252692c132302a26128f02a1a0c0741a32126526731f28f31d00828d31b0081d06840382632bb31931725d28d0282b73150280d0b8703231331130f30d2d930b30928f27303ad90a83c0830730530330128d26d2ff2cd2fd038040a039b22b92432fb2f92412b70262592f7026176fc64362f12ef2ed2eb2592cb2e92472e7036136f764141b22071b22e31b21b21b22db1b21b2d903364342a929f2e12c92ab2db02c29b2c102c0670468301b22df1b220b1b21b21b22d91b21b2d90d3640c2dd2c52812692c12d902a26128f02a1a0c0181a2e32e12df2dd2a71b22e52d727f034d908b64182c92c72c52c329b2d70301f1261030116f830082632bb27d2d125d28d0282b72cd0280d0b814322b92432cf24d2412b70262592cb026176fc640a1f91fb1b21b22cd1b21b21b21b21b2050cb65b21f91fb1b21b22cb1b21b21b21b21b21902b65b22bf2bd2bb2b91ef25d02e2412d502e046f42c122d12cf1fb1f92d527b2d324b1b20320b04b65b22c31f32672bf1f12610081ef25d008186e0342e2c92c72c52c329b2c10301f1261030166f854082bf2bd2bb2b91ef25d02e2412b702e046f450262b52b32b12af2391b22ad21b1b2024d96f3640c20b2092072a91eb1b220329d2a700cd96ef64222992972952931b21b229121322b01ed9033640621926521721528f21300828d211008060680c0a1d12311cd1cb22b1b20022271b2000d901b65b2)
(.leaf 0x42b43542f41542728d06240d40b0620d1b85c6444544344143f43d41907028f429070340a8cc082c943b2c52c34172d703028f26103011198300843943743543328d42706e43140d06e040a0c4602bf42f2bb2b928d25d02e40b2d502e041882c123c12bd2bb2b92593af02e2412b702e246f450264054033f74012f71b22e73fb1b2052190db645c3ff35f3fd35b2f33fb3f93533470501b700b80e1b22531b21b21b21b21b21b21b21b2d917365b22512291b21b23471b21b21b21b21b22e03b65b23f73f51b21b22e71b21b21b21b205cd905365b23b52bb27d2d13af3f30282b72cd028260b814323f127d1fb1f93ad24b1f527b1b200a2305b65b23c53bf3ef3ed3bd3eb3e92593e70482d6fca80a3e53c93e33e12593df3dd3db3cf05a136f4a4503d91fd1fb1f923f3cd1f51db1b200a286e765b23c53bf3b93c13bd3b30482593af048276fc982e3cb3c93c73c52593c304e3bd3b304e136f494483c12bd2bb2b92593af02e2412d502e246f42c121b22371b223d1b21b21b23a11b21b2d904364423ab3a93a73a53a33a139f39d3910220870884441b21ed1b239b1b21b21b22a31b2010d96db64241b22371b223d1b21b21b238f1b21b2d910b641039939739539339138f38d38b3870182111020202c31f32672bf1f138b0081ef37d008226e0404023538923122f38722b00637b22700408080040e38538338137f37d37b37935736b016101001c3e3773753733712a136336f1f1273044126f83c081b236d1b21e91b21b21b22711b2010d907b64002212291b21b236b1b21b21b21b21b2070fb65b21e33691b21b226b1b21b21b21b200e0007365b236135f35d35b359357355353347012207007c0e))
(.node 320 (.leaf 0x20b2092074ef1eb1b220329d4d900cd96ef649a4ed4d14eb4e94e74d74e52ab4e30a24d6f9302c4d54c94c34d32ab4bd0924c74b90921870528962c92c72c54d529b2d70302ab4bd030116f830924d34d14cf4cd4c74b90962ab4cb096496f91c2c1b21b21b22991b21b21b21b21b21b2d96cb648c9b34b54b34b11b21b230b3234ab07ed90d1183a1b22951b223d1b21b21b238f1b21b2d923364104af4ad3953934ab38f4a931d38707c460e820201b29b31b24a71b21b21b230b1b208cd96cb641e2c943b2c52c34172c103028f2610301619854082bf42f2bb2b928d25d02e40b2b702e0418850263854a53814a331b37b4a149936b074100e01c8a49f49d49b9b23154992fd1b21b20721c0c915b22212871b21b236b1b21b21b21b21b20722b65b22851b21b21b21b21b21b21b21b21b2456cb65b24979b21b21b22fd1b21b21b21b208a0e6cb65b22a94212e12c94952db02c4172c102c061b0683020b4932072a927f1b220341b2a700cd91ab64222b94112cf24d40b2b70264912cb02617190640a24d48f1fb1f940724b1f527b1b200a0917b65b248d44148b42d48948748542928f06640220181a43f26526743928f42900828d42700844068348642b43548348142728d47f47d47b0620d218147647947747543f47345547128f46d0883f0a8f80820b46f2072054531b220325f1e100cd91f3640442d26726542b46d25f01a46525b01a3e020087443946b46946728d465463461449086040a0e8721ff45f1fb1f925b1df1f54471b200a021d365b241f44143b42d41941706642928f066361c0601a43f26526743928f42900828d42700838068346e2c32652672bf28f26100828d25d00818068342e)
(.leaf 0x3f75531b23f72e71b21b20581b2058d914b65b22e35412df53f2a71b22e553d27f034d9243646a4fb4c15415354fd2db0ac4b752d0ac0625068b453f53149342552d2d90aa41d4950aa1a2d0186c20b2812074fb2d91b200c4fd2db00cd90ab64ac20b4932072a92d91b200c4952db00cd92ab642c53553353152f4b753d0b452341d0b448238d46852151f51d51b50f4090b03b153b0b030128bc465395371fb1f953b27b2d324b1b20322f11b65b240f51d48f5394094910a85192cd0a8322c0143251b3b75373f13b15190a63f32cb0a658130640a24d48f1fb1f94912cb00a2cd1b200a132a365b23f127d1fb1f93f32cb00a2cd1b200a530a365b24bf4cf53352b4b94b708e4cb52308e4a25968b24cd29f5292c92ab4cb02c29b2c102c4b705643052f52742344552341d06843d4190685a2c8d8705252c54432692c143d02a26128f02a590c0e01a53553353152f4b752d0b452341d0b45623954682632bb43751725d28d0282b74310280d0b8dcae2b92435153cb2412b70262593c3026176fd5c4e43351341352143140d06050f409060372b8c8b05113c751f3bb3c350f04a3b33b104a57139604c52151f51d51b50f4090b03b15190b03012950a61b22371b22b51b21b21b23a11b21b2d904364a43ab3a950d50b3a33a150933b50109a08709483c1b22b11b21b21b21b21b21b21b21b2d929365b25075053f75035011b232b3351b2098520f364341b24ff1b23f71b21b21b232b1b20a4d909365b22c92c72c54d529b2c10302ab4bd030166f854922dd2c52814c52c12d902a4bd4fd02a1a0c0189420b2812074fb27f1b22034bb2a700cd906364904f94c94f74d32ab4f54f34c74f10920670538a2)))
(.node 416 (.node 384 (.leaf 0x61353161142552d3230aa41d4950aa1a2d1986c60f42160d2c949560b02c4172c102c661b18c303136096076052d930b3094955bf0ccd92a8fc2c5c12c54432692c160302a26128f02a630c0e01a2632bb43759525d28d0282b76010280d0b8dcc044544344143f5b95ff07028f429070620a8cc0843943743543328d42706e58d5fd06e040a0c4be2b94115fb5f940b2b70264915f70261719180ca40f51d5f55f34094910a85193150a8322c194325f15ef59b3014915892ff2cd2fd0ca132a0e5b29b35ed5d35eb1b21b230b5e507e07ed903108c85e94215e72c94955e502c4172c102c061b190305e35e15df5dd07e5db5d95d54890c44232100885d72c54432692c15d502a26128f02a640c1101a1b29b39b35d31b21b21b230b084084d96cb647e5d15cf5cd5cb2db30b5c92c14730c8d90b0fc2a2632bb4375b725d28d0282b75a90280d0b90cc22b94115b55b340b2b70264915a102617191840a5b15af5ad5ab5a947d5a70725a50be43308ec785a349d5979b25a10722fd1b21b207261028f1b259f59d59b3012b74615992cb2fd0c214098e5b25979b29b21b22fd0781b21b21b2078396cb65b251b3b75855833b15190a63f32f70a65813064bc3b52bb58157f3af3f30282b757d028260b978b857b5792ed5573f32cb2e95492e70bc530a364522b924354f3cb2412b7026259577026176fd704e3cb3c93c73c525954504e3bd57504e136f56c483b52bb5735713af3f30282b756b028260b814ba2b924356f3cb2412b7026259561026176fd745a40556d3f755356b1b22e70521b2052052eb645856956756556356105255f3eb55d0b65d168b05455b5592ed5572b72cd5553df2e70ba1409b6452)
(.leaf 0x2b56cf2b16cd3a11b20a46411b20a0d927364e22996cb2956c91b21b208c5db38f082d938b64803f76c79b36c509e1b21b23630840e2d9263647e5113c751f3bb3c350f04a3b36b704a57139c0de3c53bf3b93c13bd3b30482596af048276fdbc406bf6bd6bb6b96b76b56b36ad347046703787c0e6b138338137f6af6ad37935736b0166f1001c3e3cb3c93c73c52593c304e3bd57504e136f5b0486ab6a96a76a56736a36a16970d60e06d360f45669f69d69b6995756976956916710de6c120ac1c69334f34d34b25969134924733f040246f438142632bb43751725d28d0282b768b0280d0b90cdc2b92435153cb2412b7026259683026176fdb85a5b168f5ad68d68b47d6896815a50da43370ecd668756768556368368167f3eb55d0d86e169ac5467d67b6796772b74616753df33f0dc14098e4523d13691b21b26711b21b21b21b200e2b07365b266f2892872853e73472831b21b201c2a02b65b266d66b2872855a536b08a1b21b207a3b35b65b266966725325155d1b205c3471b20566b15365b26656639b23f733f0781b20581b20d63914b65b24cd29f6212c92ab65d02c29b2c102c4b705a0304d34d14cf4cd4c765b0962ab61b096496f99c2c6592c56574c52c165502a4bd4fd02a680c1a8946534c16515354fd3350ac4b752d0ac6a25068b464f64d32f64b61532b3294fd2db0d44c0ab64ac6496476456434f164163f63b0980ce4e2893cd24cd29f63d2c92ab63b02c29b2c102c51705a43062f6393f76370981b232b6311b20984f34b640c6352c56334c52c163102a4bd4fd02a690c018943f762f1b23f709e1b21b232b1b209ed926365b262d62b6296274e332b6252c12d90d24c0b3642a))
(.node 448 (.leaf 0x76576376175f75d3a175b75973d090083c084ee4bf4cf53352b4b975908e4cb52308e78259dcb23773753737572a136336f2ab74d044126f83c921b236d1b24e11b21b21b274b1b2010d907b64a075575375174f74d74b74965b7290f00f24940e64d34d14cf4cd4c765b0962ab4cb096496f9cc2c2992972957471b21b22914f53a101ed9033649c74574374173f73d38f73b73973506a213b820ec52f52742344552373906843d419068772c9d8703ab7373a73a57353a139f733391022083b0844441f44143b42d41973306642928f066761c0881a73172f72d72b7290e27276d771d0ee5039904e41b24591b239b1b21b21b271b1b2010d920b642472572372171f71d71b7195ff7150ec41390486644544344143f43d5ff07028f429070720a8cc082c32652672bf28f38b00828d37d00822068404037771737337171536336f28f273044121983c0842b43542f41542728d06240d7110620d1b880ea43351341352143140d06050f707060372b9d4e036171335d35b711357355705347012203a87c0e70f70d70b7097077057036b536b05e753801c3e43943743543328d42706e4315fd06e040a0c4da35170134d34b28d26d3496f733f0400418838146ff6fd6fb6f95fd6f76f56a36d30ea31368287a6496476f36f14f16416ef6ed6e70e64e289c4e84cd29f5292c92ab6ed02c29b2c102c51705d0306eb6e95df5dd6e75db6e56e34890e4713a100885252c54432692c16e302a26128f02a740c1101a6e16df6dd6db4e33636d92c14730e84c0b0fc2a2b56d52b12af38f1b22ad4871b2024d9203640c34544d1b21b26d31b21b21b21b200e0a1eb65b22576d125325147b1b224f36b1b2014051db65b2)
(.leaf 0x77542f2bb2b93f33af02e40b2b702e7918850263bb76f76d7a976b76b0f23f37a70f27c131bc383b52bb3193173af3f30282b7315028260b870321000f80f83bb0fc1180f876b7830f87e3da1cf27a53053033013f36912ff2cd2fd038790a039b23b52bb77f57f3af3f30282b7779028260ba2d0277b77d79310077910a78f0fc1140fc8b40a191077b3c70f83bb5770fc0f63b376b0f68113a204c7a377f54d54b3f33df7a179f543116530a0a50a57f54f77d77b2b779f10257778f1021409a14f678779d56556311410811279755d10e86440b0543bb76f79b79976b7977953f33e70f288130a80a40166725325155d1b205c3471b20562c15365b27930f879169f78f10c10e783789110853da110678d27d1fb1f93ad3cd1f527b1b200a8305b65b23b52bb77f57f3af3f30282b7779028260ba09022b924354f3cb2412b7026259577026176fe044e77b77d1001007790fc0fc0fc1000fc8240a00f877b3c70f83bb5770fc0f63b376b0f681139f04c78177f77d77b3f33c31047790fc104530a1fcfc3b52bb4375173af3f30282b7431028260b8dcae3cb3c93c73c525957704e3bd3b304e136f5ec481000f80f83bb1001000f876b76b0f8803e1f04c3bb76f76d77776b76b0f23f37710f27c130986e3bb76f76d77576b76b0f23f33af0f27c130982e77343542f4157713f306240d40b062261b85c641000f80f83bb0fc1000f876b76b0f87e3d9f0f21000f80f83bb1000fa0f876b76b0f87d3e1e8f27774374354333f377106e43140d06e790a0c46077542f2bb2b93f33af02e40b2d502e791882c1239939739576939138f38d76775d0182111020f04d54c94c34d32ab7670924c74b909222705e096)))))
(.node 736 (.node 608 (.node 544 (.node 512 (.leaf 0x2632bb43759525d28d0282b76010280d0b8dd3a2b94115fb7d940b2b70264917d102617192753c4337d541312060140d1281247af128374e8c9207d37d51261267d11241241241261249d4f241267d97d77d57d34917d113c43112413c132a249222b94115153cb40b2b70264913c3026171915c4e44544344143f60341907028f429070950a8cc0843943743543328d42706e60140d06e040a0c5287c37c57cf7bf7bd41712c7bd49512c364c0606c1301367c51301367bd1301367bd130984d8d9304d57c94c34d34954bd0927c74b9092181b128967c37c57cb7bf7bd7c712c7bd49512c364c12c6c1301367c51301347bd1301367bd1309c4d259302c97cf2c54d54172d70304954bd030114b030921307c17c57cd1367bd13012e7bd130984ba592a4d37cb4cf4cd7c74b90964954cb096494b11c2c7b34137bb7b17af49111c7af7b511c324809c641201264131201267af1201267af12090498c9203c57b73b93c17b53b30484913af04827190982e7b34137b97b17af49111c7af40b11c324805c641201264131201247af1201267af1209449239203cb7bb3c73c54913c304e7b53b304e1347094481201264131201267af12011e7af1209047a391a3c17b92bb2b94913af02e40b2d502e244702c1240556d3f75532f71b22e70521b2052192f364585697ad78578757d05254310a10810a5e2e0b1125535653f74011081b205855d1b21082c44b645c77b3c779d3bb57710a7ab3b37970f65c13a24de5636bd6676b979755d0546ad34710689378b80e7857915533d7543058108789058112292db645669f69d69b6995757896956916710de5b120ac1c1b23f71b21b21b21b21b21b21b21b2d916365b2)
(.leaf 0x1307c17c57cd16880513012e7bd130ad4ba592a33384732f32d71532b3294952db03c124b3642c2b94112fb2f940b2b70264912f70261719064367b34138457b17af49111c7af84311c324806cea1201264131201247af1201667ed12094492394a2f18412ed2eb4912cb2e96f72e70361347364148197e37c17df15415e8177db12e12eac592b93e7e142160d2c94957db02c4172c102cb21b27c307cd7dd42344512e7bd12a60341912aae4f8d87083f83d83b7e14735bd8394958371643f2aaa82c7df60d7dd5c183781713e2c160313eaa0b2542a2b94115fb7d940b2b70264917d10261719275624337d541312060140d1281247af128374e8c94c7d37d51267f97d11247f51441501249d58a99465955fb7d57d32b760113a8337f513a1409a51447d983559158f491833831461587162132a2887229982f2956c91b21b208c5db38f082d9213648082d82b8298271565db16015e82115a42561015c8257c58237bf82148781f7bd49512c40570186c81b8198137cd15880f15a81780515cab552a52a20b8152072a94531b220341b2a700cd954b64227b34138038017af4917ff7fb47b11c3253014767fd7eb5ad5ab1507fb14e1425a514aa6518ec7866d49b2872855a536b08a1b21b207a3b1e365b21207f96fd7f77f57ed14a1467ef14c94512914224d7f31fb1f940724b1f54471b200a0952365b27c17e37c17df12e13612e7db12e12e9b502613e7e142160d2c94957db02c4172c102ca01b27c307cd7dd42344512e7bd12a60341912a984f8d8705c12c54432692c160302a26128f02a9f0c0e01a7e77e57e37e143d12e1404957db140992aa5c2c4cd4215292c94954cb02c4172c102c4b1b16430))
(.node 576 (.leaf 0x85d87385d87d16e17216e87116e16eb85eae57c6592c587b4c52c187102a4bd4fd02abd0c2f89487d87b87987787116e17c4fd4cb17cb70aad4ac4d34d14cf4cd4c74b90962ab65d096496faf02c41f44143b8694194170668674fd066361c0609486f8658638614fd86717685f85f17638251297086d8658638614fd4bd17685f85f17618251297086117017017285f85f1701721721704a5c2e17244544344186f43d4190704fd867070340a8cd762c943b2c586d4172d70304fd4bd03011198317686186b17085d85f85f17016e172170bb5e2e16e86117017017285f85f17017216c170bb5c2e96c9b34b55d385b1b21b230b32307e07ed90d108cc9b380d82f82d1b21b20841565db156d9211196080b85980785707e1565bd60b15415442332c0c66c982974173f5db38f0808217351524658020ec8557dd42344515482185360341912ab0319d87080d80b81d8510840841565bd80f160d91f904c472572372171f80f71b7195ff7150ec4131048661b21b21b29b31b21b21b21b21b21b2d96cb64844337d54137fd60140d84f1447fb12837301d54e70f5ad70b66d7fb7050765a536b148755381c8a6ff6fd6fb6f95fd6f76f57ef6d30ea312f8287a84d5af7eb7e95f71445870721421446032a9c785a349d5979b23150722fd1b21b2072650c8f1b25ab59749b9b21425a50781b21b2142a71e115b27f77e944f5975877ef14207807814e5f1c8f5b29b21b21b21b21b21b21b21b21b21b23c6cb65b22c97cf2c54d54172c10304954bd030164b054923c17b92bb2b94913af02e40b2b702e2447050267c37c584b7bf7bd84912c7bd49512c764c0786c3394213372c949533502c4172c102c1e1b06830)
(.leaf 0x52151f51d51b1924090b03b15190b08d3d150a640f51d7d78c94094910a85194310a8322c278ae51b3b78c77813b15190a63f33c30a6581315d047d35131268cd43112412250f11e1229e2ba4d9251177d8cb1003c350f0fe0fc0fa0fe5741325008cd8cb8cd8cb50f11e1920fa192192913fa3cfa7657636cf8a175d3a109c899641184083c1498c4bf4cf8c58754b98998c365d17e1787825b18d075575375174f74d74b74965b8890f00f24940ce8a389d3f78816411b209e1801b218052633649e8838c187f8bf17e18061965509817ec63413cd462f8bd3f75030981b232b3351b20984f35364348958bb88187f88909e18061909e18c5033b64981b23f71b21b21b21b21b21b21b21b2d927b65b22c943b2c586d4172c10304fd4bd0301619855763272c53254c52c132302a4bd4fd02a1a0c074948b98658638614fd8b717685f85f1761d251e17031331130f8b52d930b3094fd74d03ad90a83d7686186b17085d85f88717016e190170bb5e30d6e4bf4cf86b8754b985f17865d16e1784a25b117a85d87389187d16e18a88f87117e16ec45eb058e6592c587b4c52c187102a4bd4fd02abd0c31c9487562187365965d88f17a2c18ad17abc0b2fc2a8b387b8b18af8ad6198ab4fd4e318ebf0a930ac8a98658a78614fd4f58a585f8991760625139882b56cf2b18a33a11b20a46411b20a0d9273649e8a189f89d89b89964118c18a1801864e6213d8220b28120789727f1b22034bb4d900cd9063658488b86b89389188788918688f182188c25e3017e5252c54434c52c143d02a4bd4fd02a590c0e0944bf4cf86b8754b985f17865d16e1784a25ae17a4cd29f6212c92ab65d02c29b2c102c4b706f430)))
(.node 672 (.node 640 (.leaf 0x78177f77d77b3f354510477978f104530a214fc79310078779378f10c11411810c118853f2110e7857915533d710c0581087890581128443b645640f51d8ef8ed4094910a851956b0a8322c014ba51b3b78eb7813b15190a63f35610a65813175165697ad78578756105254310a10810a5d458b10c8e98e72ed5575192cd5553df2e70ba5429b64525537853f75531081b20581081b21082c433645840f51d8e38e14094910a85197790a8322c22d0251b3b78df7813b15190a63f35770a658132050477b77d79310077910a78f0fc1140fc8b40a191877b77d1001005770fc0fc0fc1000fc8141231003e58e354d54b4913df7a179f543116132a0a50a8e18df77d77b51979f10257778f1025429a14fc78177f77d77b3f35771047790fc104530a1f8fc79310078779378f10c11411810c118853f211145358dd5318db4b753d0b419441d0b4485d0d53852151f51d51b1924090b03b153b0b08d3d0bc468611708dd8d985f4b717416c1941744a5c169941721728d98d917216c16c16c19416cb85cb29948db8d57c513019441d1381347bd1385a650d9308d58d5136136194134134134136134ca65261365358dd5318db4b752d0b419441d0b4565d1553885d8798d752b16e16c16a4cb52316ab95f328b28774c18d15354fd4cb0ac4b752d0acbe25164b48d35277c17e752313413243d12e132ca2ca6d408cf5317e542552d43d0aa41d4950aa592d2806c8d98d78d58d316c194194523134194b65aa69321268cd1268cd11e12611e19211e11e9364a41928cb1008cb1000fa1920fa1000fa0fac940324f81208cd41352111e7af11a19240911a90648c8b08cb0f851f3bb0fa1920f476b3b10f4c93e1604c)
(.leaf 0x7f97eb7eb7e9150150146142142150b351a9c787d97d77d57d34917d113c58d7f513c132a249441267f97f97eb7f51661501461461669251295427f77e944f5971467ef14207807814ea5508f5b284d5af7eb7e95f71445870721421446032a8c7890730559b3013f35892ff2cd2fd0ca530a0e5b240f51d7d79054094910a85195a90a8322c2c4c251b3b79039013b15190a63f35a10a658131840a84d5af7eb7e95a9144587072142144b130a8c788ff8fd59b3015194615992cb2fd0c254298e5b27e95975979b21421420781b21b2142a31e0f1b240f51d7d78f74094910a85196010a8322c2793a51b3b78f58f93b15190a63f37d10a65813275627d37d51261266011241241241261249e4ea4d667d37d51267f97d11247f51441501249d58acd467d97d77d57d34917d113c60112413c132a249248f78f57d57d351960113a8337f513a5429a49448f946b59158f3f3833831461587162530a288721267f97f97eb7f516615014614616692512a1422b941154f3cb40b2b702649157702617191710440f51d8e38e14094910a85197790a8322c209023cb8e377d77b49154510477978f104132a214fc2b941156f3cb40b2b70264915610261719175162b94112fb2f940b2b70264912f70261719064bc40f51d8f38e14094910a851957d0a8322c178b851b3b78df7813b15190a63f35770a65813171045697ad78578757d05254310a10810a5e2e0b10c2f18f12ed5574912cb2e95492e70bc132a3645277b77d79310057710a78f0fc1140fc5c412191877b77d1001007790fc0fc0fc1000fc8240a30f878779378578711410810c11410811486460b1121000f879d3bb10011411076b7970f88c3e224de))
(.node 704 (.leaf 0x3b52bb4375b73af3f30282b75a9028260bac4c280b85980785707e1565bd60b15415442332b0c63272c53254c52c132302a4bd4fd02a1a0c198949234c190d5354fd60b0ac4b752d0ac662518cb43133116079212d930b3094fd5bf0ccd90a8fcac80982b82b90f15615615815e15e15e42562c1688197dd7c17e715415e81760312e12eac31ad1408271367c513015e82115c1367bd130b05a1d9307c17e37c17df12e13612e7db12e12eb4502613e80d80981d81b08408415615880f160d9559055a82b81990f7c115815815e817168168ab552b52e90b5317e542552d6030aa41d4950aa632d2806c7e77e57e37e15b98171404957db140aa2aa5c2c9b380d80d8091b21b2084156156156d9211095891f4c191d5354fd5e50ac4b752d0ac0625190b480b5e180791b07e1565bd5d515415442322b1649195317e542552d5d50aa41d4950aa642d2c86c5d19175cd9152db30b5c952d4730c8d92b0fcaa8197e37c17df15415e8177db12e12eac592d13e9114c190d5354fd7db0ac4b752d0acb22527cb47c17dd7c17e712e13612e60312e12eb44fa6d4090b5317e542552d6030aa41d4950aa9f2d2806c83f47783b9114735bd8394fd8371643f0aaa8ac82b81990f7c115815815e817168168ab552bd2e7df90d7dd90b83781713e52d60313eaa2b25caa7e77e57e37e160312e1404957db140972aa5c2c40f51d7d78f74094910a85196010a8322c278c051b3b78f59093b15190a63f35f70a65813180ca3b52bb3193173af3f30282b7315028260b994327d37d51261267d11241241241261249d4f241667d37d51267f96011247f51441501249e302cd461201264137fd1267af14c1507fb12090599d54e)
(.leaf 0x86117089f17285f89918817218a170785c3199085d87385d87d16e17216e87116e16eb85eb217c89b92b88589b18a18018218a18018ac66413d8285d87989187516e18a88f65d17e16ec85f304d089589388188588909e18018209e18c5061b658092b85d89b89119018218a88f182190c35bb017e8774c19275354fd65d0ac4b752d0acbe251a0b487d87b87987787188f17c4fd61b17cb70aafcac8838c187f8bf17e18061965509817ec13413cd492553193d42552d6550aa41d4950aa682d1a86c3394213372c949533502c4172c102c6a1b0683064f93b32f32d61532b3294952db0d44c2ab642c8818853f78811801b209e1801b21804f60b649e88393987f64317e18061963b09817ec16393cd28774c19375354fd63b0ac4b752d0acc7251a4b493553193342552d6310aa41d4950aa692d0186c62d93162992f4e332b62552d2d90d24c2b364aa85d87985d87516e17216e65d16e16eb95f3217a8774c19275354fd65d0ac4b752d0acbe252f4b485d87389187d16e18a88f87117e16ec85eb058e92553192942552d8710aa41d4950aabd2d31c6c87d87b87987787116e17c4fd65d17cb70aadcac92b85d89b89119018218a88f182190c55bb017e87592787392565d88f17a52d8ad17ab72b2fcaa8b39298b14e98ad6198ab4954e318ebf2a9302c5c12c54434c52c160302a4bd4fd02a630c280949114c190d5354fd7db0ac4b752d0aca02527cb47e74437e39115b98171404fd7db140aa0aa5cac5d72c54434c52c15d502a4bd4fd02a640c2c89451b3b78f58f93b15190a63f37d10a658132753c3b52bb4375953af3f30282b7601028260ba78c08f94377d57d33f37d113c58d7f513c530a24944))))
(.node 864 (.node 800 (.node 768 (.leaf 0x1000f80f83bb1001000f876b76b0f8803e2204c3bb76f76d77776b76b0f23f37710f27c13098867734354834817713f347f47d47b0622621814767930f879169f11894b10e783789110cb3e211063bb76d76f77376b78304c9533ad04c7c3ca0c743b52bb4375173af3f30282b768b028260b90cdc77746b4694673f3953463461449086790a0e8727d35131268cd43112412250f1981229e2bacd9a7f99517eb94919815094d6a1142198b366a9cd67d97d77d57d34917d113c4317f513c132a2499e1267f97f97eb7f516615094d1461669267a954251177d8cb1003c350f0fe0fc1960fe57413351894f7939457871966a194b114108196cd461ad1278177f77d77b3f33c310477978f104530a338fc95194f94994567394d6a194b0d619acf672850879310078779378f94b11411810c118ce3f2110e40f51d7d78c94094910a851968b0a8322c2c4dc51b3b78c77813b15190a63f36830a658131b91684d68f7eb94968b14494768114219eb13728cd66877ad94578768368194310a10819c6e459ad0c94193f6796775194616753df33f0dc54298e4528cd8cb8cd8cb50f11e1920fa19a192913fb319678d45f1fb1f93ad3cd1f54471b200a831d365b26b14a53814a37a76ad4a149936b0746f0e01c8a5ab66549b9b21425a50781b21b2142a735915b26635653f74011081b205855d1b21086b44b645c7e96655979b21421420781b21b2142a3358f1b26637853f75531081b20581081b21086b433645892553192942552d8710aa41d4950aabd2d2f86c4cd4216212c949565d02c4172c102cbe1b1a03087d9298794cd87188f17c49561b17cb72aafc2c4cd42163d2c949563b02c4172c102cc71b1a430)
(.leaf 0x97197782b90f72715696b1a415e1a4716a2c1688d35277c17e75231a413243d12e132d42cad14097597397196f96d0e27276d796b1a8c06b2adaa82b81990f7c196b15815e817168168ab6aab52e7e77e57e37e143d8171404957db140d52aa5c2c8839399696f117e1809676ed6e71acc1639c4e88774c18d15354fd6ed0ac4b752d0acc7251d0b49656e980791b6e71569636e31541aa713a2b1648cf5317e542552d6e30aa41d4950aa742d2c86c6e19616dd95f4e33636d952d4730e84c2b0fcaa8d98d78d58d316c1a8194523134194d35ab49323ab73750d50b7353a150984950109a083b1483c3d97f31fb1f94073cd1f54471b200a2852365b23ff7133fd35b8433fb3f97053470501b3a8b80e8a389d3f795d6411b209e1801b21805263364e29b395b82f82d1b21b20841565db156d938919608818853f795d1801b209e1801b21804f60b64e29b395b80d8091b21b2084156156156d938909588cb0f851f3bb0fa1920f476b6b70f4c93e1c0de3bb76f76d77576b76b0f23f36af0f27c131bc401000f80f83bb1000fa0f876b7830f87d3e340f26ab6a96a76a519a6a36a16970d60e0d1680f45669f78b69b6997836976956916710ded03c8ac1c77343542f4157713f306240d711062261b880ea7774374354333f377106e4315fd06e790a0c4da95970134d34b3f36913496f733f0407918838141268cd1268cd11e12611e19219811e9364a999a8cb1008cb1000fa1920fa1001960fac940335107fd9515ad68d1987fb9576a15a51a2a6668ecd694f79d6855631966a195579755d1a0cd441ac541207f96fd7f71667ed14a94d7ef14c90662914295194f94994519a94d6a194b0d619acc65a8508))
(.node 832 (.leaf 0x4d37cb4cf4cd7c765b0964954cb096494b1cc2c8a189f9879798996419851a67271b04e621c5a81721728d98d91721a616c16c19416cc45cb51949839778298277275db9811a48211ae716a1015c8d58d51361361941a4134134136134d4652b93688b17089392b88788918619096d188c25c301a697597997197796d0e27271a896b1a8c069aada41301367c51301367bd1301367bd130ae4d8d9304f97c94f74d34954f54f37c74f1092061b138a27c37c57cb7bf7bd7c712c7bd49512c364c1446c81b90f81313096b80f15a16880515cab692a53020b8152074ef4531b220341b4d900cd954b649a7bf7c57c97c380541b06c7bd97f06ca94c1352c4cd4215292c94956ed02c4172c102c511b1d0304ed7cb4eb4e997f4d74e54954e30a24d4b1302c3c57b73b93c17b53b30484916af04827191bc403cb7bb3c73c54913c304e7b557504e13471b0487b34137b97b17af49111c7af71111c3248080ea1208cd41352111e7af11a19270711a90649d4e01201264131201267af12011e7ed1209047a39a269397d34d34b4916913496f733f0402447038147f16fd6fb6f97ed6f76f56a36d30ea8e688287a2b94115153cb40b2b702649168302617191b85a7b34137bb7b17af49111c7af7b511c32480b4641201264131201267af1201267af12090498c94c3c57b73ef3ed7b53eb3e94913e70482d190a80a3e57bb3e33e14913df3dd97b3cf05a13470a4507b14137b77b37af97b0647ed4070648e480a14889b92b97597918a18096d1a67271a6c6641c5a885d8798d752b16e1a616a4cb52316ac85f350b292b85d89b89119018218a88f96d190c35bb01ac87d87b87987787188f17c4fd4cb17cb70ab58ac)
(.leaf 0x7930f879169f11810c10e7837891108a3e211061001007931001001141181001141008c402191878779378578711410810c11410811486460b10c2b941154f3cb40b2b702649157702617192050477b77d1001007790fc0fc0fc1000fc8240a010077b77d1001005770fc0fc0fc1000fc8141201003cb8e377d77b4915771047790fc104132a1f8fc3b52bb4375953af3f30282b7601028260b8dd3a7774374354333f377106e60140d06e790a0c5281000f80f83bb1001000f876b76b0f8803e1f0f241f44143b8694197330668674fd066761c0889444544344186f43d5ff0704fd867070720a8cd7686d8658638614fd76717685f85f17622251e1708611708dd8d985f75917416c194174785c1dd9437771737399171536336f4fd74d044121983d7675588d75188b74d74b7498877290f00f5d941b086117017017285f88717017216c170bb5c3616c5252c54434c52c16e302a4bd4fd02a740c1109448d44148b8694894874858674fd06640220189486f8658638614fd86717685f85f17644251297086117017017285f85f1701721721704a5c3117247947747586f4734554714fd98f0883f0a8f97620b46f2078974531b22034bb4d900cd91f3658486986386586198f4bb09485f8870943e5db09704af4ad3957694ab38f4a98b775d07c460e820f08db8d57c51301947391381347bd13877651d9307c37c57cf7bf7bd73312c7bd49512c764c0886c73198d72d98b7290e27271a871d0ee506c105ae72581372181171d71b7198057150ec416b8492c1301367c51301348051301367bd130d74d259304d57c94c34d34957670927c74b9092221b1e09637798937375771536336f49574d044124b03c92)))
(.node 928 (.node 896 (.leaf 0x80982b82b90f15615615815e15e15e42562b16890f13613613615e15e168136136136ac5a2d1361261261261261261261261261261269349a41661201264131201267af1201667ed1209049a394a1261261261261261261261261261269349a4d661261261267f91261261661501501269359a99461207f96fd7f71667ed14a1467ef14c9054291421261261267f91261261661501501269359acd467f97eb7eb7e9150150146142142150b351a8c785c12c54434c52c160302a4bd4fd02a9f0c280947c17e37c17df12e13612e7db12e12e9b5026d3e7c17dd7c17e712e13612e60312e12e9b4fa6d407e74437e391160312e1404fd7db140970aa5cac3b52bb4375953af3f30282b7601028260ba793a7d37d51261266011241241241261249e4ea4d267d37d51261267d11241241241261249d4f24d268f94377d57d33f37d113c60112413c530a249244cd4216212c949565d02c4172c102c4b1b2f4304d37cb4cf4cd7c74b909649565d096494b2f02c1301367c51301367bd1301367bd130984da59302b941154f3cb40b2b702649157702617192044e3cb7bb3c73c549157704e7b53b304e13471ec481201264131201267af1201267af1209049a392077b77d1001007790fc0fc0fc1000fc8240a31003b52bb4375953af3f30282b7601028260b8dcc07774374354333f377106e58d5fd06e790a0c4be3b52bb4375b73af3f30282b75a9028260b90cc257f54f77d77b2b779f10257778f1021409a14fc1001001001001001001001001001008040230f81000f80f83bb1001180f876b7830f8803e21cf21001001001001001001001001001008040231001001007931001001141181001141008c4021910)
(.leaf 0x44544344186f5b95ff0704fd867070620a8cd765d72c54434c52c15d502a4bd4fd02a640c1109487562187365965d88f17a2c18ad17ab70b2fc2a172172172172172172172172172172b85cb217286117017017285f887170172190170bb5c30d7217217292b17217218a19017218a172c45cb0590172172172172172172172172172172b95cb217288b17089392b887889186190182188c25c3018a17217292b17217218a19017218a172c85cb059089b92b88589b18a18018218a18018ac16413d824cd4216212c949565d02c4172c102cbe1b2f43085d87985d87516e17216e65d16e16eb95f2e57a85d87385d87d16e17216e87116e16eb95eae57c87d9298794cd87116e17c49565d17cb72aadc2c5c12c54434c52c160302a4bd4fd02a9f0c0e09444544344186f6034190704fd867070950a8cd7686117017017285f85f170172172170bb5c2e1727c17e37c17df12e13612e7db12e12eb45026d3e7d37d51261267d11241241241261249d4f24d664cd4216212c949565d02c4172c102c4b1b1a0304d37cb4cf4cd7c765b09649561b096494b19c2c4cd42163d2c949563b02c4172c102c511b1a4302b941154f3cb40b2b702649157702617191704e3cb7bb3c73c549154504e7b557504e134716c482b941156f3cb40b2b702649156102617191745a7df60d7dd5c183781713e2c160313eaa0b25c2a5955fb7d57d32b760113a8337f513a1409a4944136136136136136136136136136136b44da61361301367c51301688051301367bd130ad4da593090f13613613615e15e168136136136ac5a2b936136136136136136136136136136136b44da6d3681b90f81313015880f15a16880515cab57aa530))
(.node 960 (.leaf 0x9951b21b21b21b21b21b21b21b21b2daecb65b29a321e21d9a121c21b1be1f21f11bede03419b89a021020f9a21f01ef1bd20e20d1bddc02c15ba9a11f41f39a02022011b81f81f71b8dd81409b99981d41d39971b21b21b71ca1c91b6d96cb65b39961c81c79951c61c51b51b21b21b4d9ecb65b292b17289b92b19018218a19096d190c35cb01a682b90f90f13696b15815e168168168ab692b5361721728d98d91721a616c16c19416cc85cb51948d58d51361361941a4134134136134d4652d13692b17289b92b19018218a19096d190c55cb01a682b90f90f13696b15815e168168168ab692bd3689b92b97597918a18096d1a67271a6c1641c5a892b85d89b89119018218a88f96d190c55bb01ac97197782b90f72715696b1a415e1a4716a2b16882b81990f7c196b15815e817168168ab6aabd2e1267f97f97eb16616615094d14616693662954279310078779311894b11411810c118cb402110e1268cd1268cd11e12611e19219811e9364acd9a8cb1008cb1000fa1920fa1001960fac940335181267f97f97eb16616615094d14616693662a14279310078779311894b11411810c118cb40211147f99517eb94919815094d6a1142198b366a8cd61267f97f97eb7f516615094d1461669267aa14294f7939457871966a194b114108196cd461ad0c79310078779378f94b11411810c118ce3f211141721728d98d917216c16c16c19416cb95cb29948d58d5136136194134134134136134ca6526d361268cd1268cd11e12611e19211e11e9364a4d928cb1008cb1000fa1920fa1000fa0fac9403250085d87385d87d16e17216e87116e16eb95eb217c5c12c54434c52c160302a4bd4fd02a630c0e094)
(.leaf 0x9ac2c82c79ad39e39d1be2ac2ab1bee111489c19a82be2bd9a925a2591bd35a3591bddf90481c09ac4d24d19ad4c84c71be2ac2ab1bee0a8d45c19ad4ca4c99ac29e29d1c14e84e71c1dda6d35be9ac2c82c79ad29c29b1be2ac2ab1bee08c461c19ac4d24d19ad4c84c71be2ac2ab1bee0a5d2dc19a83ca3c99a925a2591bd3be3bd1bddf96cb5bf9a93c03bf9a83dc3db1bf24023f1bfde944a1b99a83ca3c99a925a2591bd3be3bd1bddf93c9dbf9a82be2bd9a925a2591bd2422411bddf8bc5dbf9a723c23b9b123a2391bc3a43a31bbdb84421c29ac2c82c79a139e39d1be1f21f11bee111489b89a02be2bd9a91f01ef1bd35a3591bddc10481c09b02262259a43543531ba22021f1b9e003c1db59ac33e33d9ad33c33b1be2ac2ab1bee10f479c19a82f62f59a925a2591bd2f42f31bddf8dc6dc09ac2c82c79a129c29b1be1f21f11bee08c461b89a02be2bd9a91f01ef1bd2422411bddc0bc5dbf9981d41d39a71b21b21b723a2391b6d96cb65bc9a321e21d9ad21c21b1be2ac2ab1bede03419c19a821020f9a225a2591bd20e20d1bddf82c15ba9a41c81c799522021f1b51b21b21b4dd6cb65b21b21b21b29981b21b21b21b21b21b2d96cb65b79a723c23b9a623a2391bc22e22d1bbdb84421b89a52262259a42242231ba22021f1b9dc03c1db5))))))
def rtbl7 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x95b2ae54ca7506f9c52389b8a2904c246833985b0930060066180300600c003c3b1530180b1b62ec4d87b0b60ec0a8dafe319882a480a2a5d49a8f516a1d41a7ea369e8bc3d0a97428a3345e8ad1350744687d0da162d84c245a1ba6fcdd9b736541cd79ab34e688ae13090a0ac3aeaace9aa954e600194c354a0cb00a2c02814ea9b38e71657a99060a5cc00304f27301809832fe5ecbb8d72e45428d7e62a10c2a320a256cab95329d41be7148e26528a413090b8488cf19631c618bf24c4645b8b2230508a51219efbdd7b6f65ebc370d0f4de886850190546279ef35e5bc978ef14303c386a180bc5c12279c1b816fedf5bdb79094dddd784a2411938266c71fe3ec7b8f26004c47712c2530092c024233c658c71862fc5d11916e2c88c0c229108681f0359ac0b1006003f40980e1f3007ac01e202c03663005ffbfd0ec1d0c0072381bb018046a8cd18a2f7c696c0d3e14b2068c40804179efbdd7b6f65ebbd50d0f4de886833190406279ef35e5bc978ef14303c3782180bc5c09169cdb9972ec35ca8560a8e4cc00522813b0180706e05bfb7d6f6de4253776ea128904622058c032f300cb4c0180300cacc0040c008b001e616c24c018060e600c01803000f03814c0600ebaab3a6aa553980064a3552832c00ab002853aa6ce39c5506a64182973000c04c24c06011aa334628bd16a5b0348a52c81a14020102648a90cd9a4147e8f51da3946e0683c08000711aa334628bd16a2b0348a51381a0c02008163006c4c0180300600c018030000b0000c0600da9b33626bcd69800006acc0006c00130180)
(.node 64 (.leaf 0x81f0359ac0b1006003f6f180e1f30136c04ca05e61cbf97778e59cafb27298683f4e84512aabbbf77eed1002009b5412704e3007a9b4d1efbdd7b6f6764bd50d0f4de886899440406280b00d98c01dc6ff43b0743001ca5524c06028dc398726003a074300600c0074926030180c838ff1ec05d878ef1cee3c2e182052c0a1d9e7bcd796f25e3bc50c1b0de08602f438252adc3b7f6fd1ba164a0920740e84a24c6e926036dd7bdb35176b914178a369e8bc8a0aa2028a335d769ed15074445b6cf2142d84c2487429efbdd7b6f6764c370d1b27658688945915127bef75edbd97aef54346c97a21a0cd1e104488e11c2384708d11c2384508e11c8d4622d147bef75edbd9d930dc343d37a21a2251015189e7bcd796f2761ec50c1b0e1a860814188d0279ef35e5bc978ef14306c386a180bd0e124088610c2184308510c2184108610c854220d0479ef35e5bc9d86f14303c3782182050009169d8b973006002b180300600c0058c01530180763384c03b10ac600c005630015b00f4c0601cdb9972ec37578560a8e4cc00527a3cb0180bdf7b5ccdebd3babef3de3b86129f4e02a07355ead9c3aae688561e83e02b0f8283db00f4706e05bfb7d6f7a74253776ea129c8467905a83cddd4fa9541ea315d34c750ae13091d4e4706e05bfb7dd3ba742569f75e129cce070178770ee1dc3b8750e81dc3b8770ee763a9d0e6706e05bfb7d6f7a742537775e129c84670099c1b816fedf74eb79094dddba84a7138088169832fe5ecbb8d786c5428d7e62a1b42a6c0a0c032f300cb4c0180300358c0040c0263007e)
(.leaf 0xa97526a3d45a875069fcc3a7a2f0f4a29a2836dd7bdb35176b91417930e9e8bc8a28a28a02384708e11c2384708e11423847279148b4528cd17a2b44e57d11a1f436858b64f2724c6ea335d769ed195f4445b6cf2142d93c9c854288610c2184308510c2184308610c8542a0d309bf3766dcd950735e6acd39a22b84c24283da6fcdd9b736657cd79ab34e688ae4f270a0f6a0f37753ea595fa8c574d31d42b93c9c753a8770ee1dc3b8750ee1dc3b8770ee753a9fce6e77cef9cf39284588b116223458a95428f46a60cbf97b2ee35cb915130df98a8a028a30a0e6fcd79bf352c0410b00e82c058208e88038a56cab95329e57be7148e26528a44f27210ec8cf19631c618bf24c4670f8b2230514c51529efbdd7b6f65ebc370d1b25e886850478551279ef35e5bc9d86f14303c386a182050012279c1b816fedf74eb79094dddd784a7138138263011f4c0495300600c009630026b0098c0601b1c7f8fb1ee3c980131c844b094c0563015492b65cc049512c600c009630025b0154c060345e898ffa1f42e83d03c3f9088c0f531315a8cf19631c618bf1744645be1e230308aac53b8ef1fb2fc74ab0962a960c4b156aa54b0090e3362f8bdb7b0a5106328de2a31a9c2aa20a233c658c718788c93119c3f8788c3153299468cf19631c618bf24c4645be1e230508aa653a33c658c71862fc5d119c3e2c88c0c531114a290520a4148290520a41442845228d44a1500c044930103cc0180300200c0084c0603007e8030e4c01800e8600c0180300208ed80c0600c0449893554c018030020040080c06030136)))
(.node 160 (.node 128 (.leaf 0x1dc3b8770ee1dc3b8770ee1dc3b9dcee7f3bb598eed5bacc770f81fc3b87c0ee7f3b9e8fa1dc3b8770ee1dc3b8770ee1dc3b9dcee7f39b598eed5bacc770f81fc3b87c0ee7f3b9e8fe1dc3b8770ee1d43b8770ee1dc3b9d4ea7f3bb55ead9c3aac7c0561e83e02b0f87a3fb00f4706e05bfb7dd3ba74253776ea129cce07905a83cddd4fa9541ea315d34c750ae13091d4ea1dc3b8770ee1dc3b8770ee1dc3b9dcee773b8770ee1dc3b8750e81dc3b8770ee763a9d0ee1dc3b8770ee1d43b8770ee1dc3b9d4ea773b8770ee1dc3b8770e81dc3b8770ee743b9d0ee1dc3b8770ee1dc3b8770ee1dc3b9dcee77398770ee1dc3b8750ee1dc3b8770ee753a9dce61dc3b8770ee1dc3a0770ee1dc3b9d0ee74399c1b816fedf74ee9d094dddd784a73381c026e77cef9cf392845d8b116223458afd42be46a60cbf97b2ee35e1b15130df98a8bd28af0a0290520a4148290520a41442845228d44ba5008e11c2384708d11c2384508e11cb94622d1492b83e24e0d12c600c00d610035b0154c04db9bf35e6fcd4b01042c03a0b4160823a2e16e95b2ae54ca795ef9c52389b8a2913c9cb65a88610c2184308510c2184108610c854220d661dc3b8770ee1d43a0770ee1dc3b9d8eab239adddb9872ec466074300158c00cc923d30180b1b62ec4d87b0b60ec0a8dafe31aa42a480a2c6d8bb1361ec2d83b0330ebf8c6a928920a0e3362f8bdb7b0a510634c3e2a31a88a2a2280a4148290520a4148290510a4148a3512b944a97526a3d45a875069fa8da7a2f0f42a9a0a28cd17a2b44d41d11a1f436858b6130924c6e)
(.leaf 0xddbbcf7991c2704e09e11c2384726d3c9d4708e11c2384708e11c2384708e11c9e472391c2384708e11c2384708e11c238472791c8b47376ef3de64709c1382784708e11c9b4f2791caabbbf77eed1002009b1382704e301369b4f08e11c2384708e11c2384508e11c9e45239147bef75edbd9d92f54346c97a21a26516104488610c2184308610c2184308610c864321930219b9f73ee1218430981282504321930964908610c2184308610c2184308610c864320d3079ef35e5bc9d86f14306c37821820506094a8866e7dcfb848610c2604a09410c864c261242184308610c2144308610c218432150a864c370edfdbf46c941282481d03a128984924980db75ef6cd45dae4505e28da7a2f2282a8a0a28cd75da7b4541d1116db3c850b613092150a2384708e11c2344708e11c238472351a8b4708e11c2384708e11c2384708e11c8e472391c2384708e11c2344708e11c238472351a8e4708e11c2384708d11c2384508e11c8d46239142384708e11c2384708e11c238472391c8b4708e11c2384708e11c2384508e11c8e45239147bef75edbd9d930dc346c97a21a22516154488e11c2384708e11c2384508e11c8e4522d142184308610c2144308610c218432150a834308610c2184308610c2184308610c86432190c2184308610c2144308610c218432150a864308610c2184308510c2184108610c8542219042184308610c2184308610c218432190c834308610c2184308610c2184108610c86412190479ef35e5bc9d86f14306c386a1820506124088610c2184308610c2184108610c864120d04))
(.node 192 (.leaf 0x290520a4148290520a41482845228d48ba5088e11c2384708d11c2384708e11cb946a2d1c290520a4148290520a41442845229144ba5008e11c2384708d11c2384508e11cb94623914e77cef9cf392845d8b116223458ae942b9468a4148290520a4148290520a1148a4522e9422384708e11c2344708e11c238472e51a8e4708610c2184308610c2184108610c864120d661dc3b8770ee1dc3a0770ee1dc3b9d0eeb23988610c2184308510c2184108610c8542219661dc3b8770ee1d43a0770ee1dc3b9d8eab23bb9bf35e6fcd4b01042c03a0b4160823a2cd642184308610c21843086104218432190486598770ee1dc3b8770e81dc3b8770ee743bac8eee77cef9cf39284588b116223458a85428d46b9bf35e6fcd4b01042c03a0b0160823a208e8e465238ff23290558ae1482ac522b548aa570a4148290520a4148290520a4148a4522b948290520a4148290520a41482905228d48ae52233c658c71862fc5d119c3f8788c0c532b146e465238ff23290558ae1482ac522b948aa5738ef1fb2fc74ab0962a85584b156aa5730154290520a4148290520a41442905229144ae5138cd8be2f6dec294418ca378a8c6a20aa8828290520a4148290520a41442905228d44a451233c658c71862fc93119c3f8788c145329946290520a4148290520a41482845228d48a1508a4148290520a4148290520a4148a45229148290520a4148290520a41482905228d48a4520a4148290520a4148290510a4148a45129144290520a4148290520a41482845229148a1508a4148290520a4148290510a1148a45128540)
(.leaf 0x4ae95529a513ba7cd279803000700c0ac0600eba4d3a67452598039e8acd680cc00630004396924e39c544e6ace0a473000280816c060111a2143e874ec9804367acc0014056230180432724e39c541685ce09a73000282587c0600c01a5300824c0180300814c0180c061b001030080cc01a3300600c01f73006030010c0009009ff3fa7ecfc9f700c7bcf980408610040e30067cc0180300600c01803006030002c0600ce9f5300600f9980300600c01800103b01803006e4c01b5300600c01933000430183c0000f6999300600f5980300600c018007617018035e6a4c0180322600c01803000380182c0600f29bf3c6784de9df0106ecee808066100c0a3ae754e99d136e600e79cd35a0330189c0010e59c938e714e19ab38269cc000a0261f0180346684cf99d336600011973000030181c0603bfa6c4d7df93c27731d1aa3498ec622d158cef684107f7a70ce14c6a2644a63716472362fbfa6c4d7df93c27731c9a13398ec60ac558cef684107f7a41c834c6a2644a63716251262fb82724e3e053826ff009b93698ec188c458cefe9b135f7e4d49a4c72684ce63b122110633bea1642bdbd0a213ef88490898dc58542982ef684107f7a41c834c6a0c41663716130961cc0180301dc4c0180300600c0186c06030183edc600c0180300600c01803006170580c0603b99c037fdc8df1bd3086f0dd984c6024118bee26e8dcf70300600c19b836e62b0180c0627b79aa353db8d41a7304600c0188c3e030180ed2658caf6832864fb3992322613060100608c0180300600c0180300600c0180c06030180))))
(.node 320 (.node 256 (.leaf 0x632c5d8ab133768e588a1360e0f8118b0e050f69f530060187980300600c01801e03b018061a6a4c0180422600c01803000382982c060180a6b5fea553bafd05499d4682a1d638642e5f6be57baf54dabcd78a7754e0e8458cc00a977a915da8d546aeb0508b52d828190b8701a5d28c519ae74b6b94042595c6020701a0d0d917a875c2b7d14a5904ca0d6e8260d0b06c305b6b656bad554ab4d68a5b47e0e300280f02167acd596b252ca3958ea656283604098398050a83d61ac141aa0c1222557e090598d180d15cab756aacd12a9756284d578341262f001430074cc01d7300600c02a7300603000cc00c93aa6b556a553baa705499d4682a06638642e30074cc01d7300600c02a53006030032c003154a9149a8d546aa50508b52d828190b8181a3aeaace9aa94e660156aa34960cb0020c00614aa93522a3d33aa305c6f51682e10630300845ea1d24a9d45296413283532098342c050c142a0f53686506a830488954b82416634600a38a71cc0180532600c01803006001430c0600e29c73006014b980300600c01801802b0180516a2543a853768a41620d5420b0118b0b0494ea9b38e71550a4753e85cc00300b04b018051e6fd19a8b37a8b4041bb4520205d840d0b14aa93522a3d33a8d05c6f51682e156305008516a2543a853768a41620d5060b0118b1309140a7f4fa9ed029804f279cc0022c062b000c3ae754e9a7536e600e7a694e60330189c008132a634c297cc01804ba77cfb81ec003300063ca8c4f19e14b677c042593ba020181a03028d19fd33e674fb9800047ccc0000c001b0180)
(.node 288 (.leaf 0x45efadf2bcf7c29642f3c778a178346a16181fdbf97eefd5f9bd30d896df186c320a0c40852afc548a8f7a2a8c1725b45a0b840620c021f7bed7d6fa52cbe10d4f9de386a04098bc5c516f9543a854b28a4163c55420b0105e0b049c3a8950ea1512b770588354182c2362c4c2477eef5d8bbb57e60157bb53001406034c0161dcb2776ec8d5dbb5766c6d8784e1a634b00e30087cc0180300600c01803006030058c06010e9f530060187980300600c01802c03b0180762e5cc018055e600c01803001630014c0601bea87492a75bbbaf04ca0d4c826250b01430432924e39c56ea85ce0a473000288816c0601c5a0f75aeadc2ba908c895d384626634a40a74ae3dd1ba144ae7dceb8572a130498b281390c9c938e71505b9338269cc000a2761f018071683dc0b8770adec232256ee118998d250b1c8b8f71ae2d12b89098e15bd84c1262c904670ea2543a8544addc1620d5420b08d8b0b048c0203300824c0180300da4c0180c004300406e6dc5b7b6d6d6da5b3b656b2080218e20108c01b9300d8cc01803009bcc0010c060f002230080cc0209300600c03573006030040c0041b0b5f6bad6dacb576aad4da781820108201a51e6fd19a8b37ad4c041bb68a02085840d0f900b513fa7eda79f700cd0cf980408068040e69ad2da4b4768ad0da0b1f666058343e070f19fb3d676ce536b2b66e6f51f842116303c08300cd4c01b5300600c023d300043001ec0000f69f530060199980300600c0180070f3018035ecc4c018046e600c0180300038001cc060194b2764ac8d90b1f63ac6d878121f634780e)
(.leaf 0x9229ae47c734ef23445469916228198e4a238eb9d53a69d4db98039e9a63c80cc062700929131c643c858d31de41a77902239258c480aa3aa6b8cb1cd3bc5f1151a62d88a17639188e52aa4d48c754cea8c172778be0b8418c0c22a39c718df1b634c5b11c9de3588e456310c2a300600c0265300600c01803006030180c021224c578ab14cc01805a6bae2687ac00c90838300984c0209300600c03573006030084c004228c4f6bad6e26b57896b95a7878420e0201a301124c040f300600c02d33002130180c00794abf1522a3de8a8d05c96d1682e151885008516f9543a854b28a4163c55060b0105e13091a6c4769311571b438870ed998700d0d81c828830fe1ec395bb0ed629803001b86c3041600f6a5330060199980300600c01800720b01804a2600c0180300600c01803006010580c060200c3930060162980300600c00820e60301804eaf6d55a9586ea9c153d151a0a81868190b8eba4d3a69d52598039ef553980cc019b002050af2d4da1978aa0c1243552e0905860180290ca4938e715e0a1738291cc000a0916b0180866fde18a3585f0b4313e34b6188f86c0606917beb8570a5f0a590bd09e1285e0d1a814728470860fbf583b0260da5b7c61b0f4283c020eba4d3a67460398039e8acd680cc01e3000446a8cd18a2f7c68ac0d3e144e068f008021c1f7c1982f0552cbe1827045ff86a04098e06e396924e39c544e6ace0bfd3000280870c0601ecbf77e28d5e9bd10c4f8d2d862341b05c1a7ea8c519bef4b6f8c042597c2020d81a0d1a947a31466a2d2da2d0109651480817068342c)))
(.node 384 (.node 352 (.leaf 0x9d339d5ace5506a6671b9f55e2c04c24c0141d8ce1300ec557980300158c0056c014301803aeaace9aa94e660156ccf4960cb0088c01993ac6355732e49aa7145166618a20623064aa55331d26bdf986a94503d786e28064aa061a0eba4d3a69d55298001924d5380cc00a300a23ae934e9a7554a6000643754e03300a0c00aa65cc998f3162cccf1552e5eb8aa44218cc6496f2d659cb194af0c5337999a298b8482d1114ea9b38e71666a4753e85cc00302d11301807932cd24a9d7870d44f4af532278c0a6050c258b7f536865bccaf138ebd4b89c53128600a432924e39c586aa5c05299300028489ec06010ca4938e715d7a97014a64c000a4e09b01808c31be64cc18b71644346b972219188e552a236a6b97ea553bc6b05499d4682a47639502e98b2f5eebfb972f5c323f37a619154a8341b25da917f28d546bf30508b52d828540b8d81a99732663cc58b330c554b97ae2a944865019117a877db2b514a5904ca0df38260d0b0d4a450a83e55b9141aa0c12225712090598d52131f4ca979b2ddf3bc70b9295e185c35290c0a694ee365ab837132942437b6f2121484c5312a5bcb59672c652bc314cde6578a62e1213c9c30080cc0281300600c03693006030010c0269b9b71947285b5b6993ec0e4b89208639343a3009f4c0180300600c0180300603009ac06024ec9b92b2664b9805e6bf4c00904d0eb00323011f4c0495300600c02f330026b0022c06014aa935231d533a8d05c9de2f82e15630508a552a4526c6751aa941445f9260a0642e06230eba4d3a69d52598039f1753980cc00630088)
(.leaf 0xb2b64d7bd91902bcec7a8d54a321202ac00a177cc75daf7e61aeb140f5e1b8a0192a98468afaf6ebda9586f5e4153d151a0a984685e0b96dad9aa35dd52ad35a30dea18c2c0280f42aa8aa45fca3551b4f41422d4b60a1782e3606917a877db46514a5904ca0e888260d0b0d4b67f6fe5fbbf5a7af4c3625b7c61b1742831021f7bed7d6fa52cbe10d5445e386a04098bcb450af2ebad7378aa0c12435ae209058605b301e4cb35c2b7de1c3513d2bd6e89e302998030adeb368fac986b43563a9958a300489e3760224c57aab5b4c01805a759c3d07ac003100bead6f6eb4a9586f59c153d151a0a818685f0bab2d63ac357c3d55dab755e178ba402f8f86cab2a45fca3551b55c1422d4b60a17c2e36068c0449893554c0180300b4c40080c0603007a5b754ea8d4f54eb4ea6a8d83a2fb002a3d0a117a877db4ed14a5904ca0e968260d0b0d4b850af2e9cd3778aa0c12435a4a09058605c02a9ad33a634be96c27a561ba948b4352e0e474a4f0fe8dc39a4a1b9629803001b9700a3a60291d21a3eb2541c11a3aa5d628b813090dd80a370e61c98058a1d0c01803001d0dd80c060258b7f586b05bccaf138ebd5f89c5312860b26faa1e84d076eeebc13283a0a098942c592b95cd0356b395d7a9756335d578b24e09b005050a83e6eb9141aa0c122259a6090598d57131c8b8f71ae2d12cd3098e15bd84c1262d58466faa1e80cff6eeebc132839f2098942c052c142a0f9fae4506a830488967782416635604c77f3edd8ce19f26015785030014014b0c015a7bcf59e73c6778509daea6758ac58130ac52))
(.node 416 (.leaf 0x4478550fa1d84a6010db333000501472c060140ca34fb84db498013569cc0098c025300d64cb84530c513006004255d6ae1fb00d6c01f24ae0f8938344b180300cac400d6c0243007a94ee365ab837132942437bc0e121484c6a129c5a0f702e1dc2b7b08c896ff84626634943ec1782592b23c0f81701dfd61e111a84a1e03b00b4b692d1effdfd682c7d99816250f81c3c722e3dc6b8b44ae24263856f6130498b6711afddf9bef7d6e2df3be37a4660d468338ec54bdf7b5ccdeb6f77a6f3de3b861299c462a072f2b1762ac4d12de362284d8383e2362c381445ea1df6cad45296413283bba098342c3534942a0f956e4506a83048896ea82416635a44ca6b78698ddfbbb09eeddd3a52340d4d239332eccf5baf3c6eadd3ba2ea6758ce691319852b9f736e5dc9507046e3b9f60e3484c243714186b31300602e1980300600c000e2a0730180b8295529a5174ec3d27980300070a40ac060222dbf4a694694b33104600c0076393330180b7aedd0fa1d9d66002c30f3001519852c0602dddb9872ec583874300158c00cc3714301808da9aec5a954ef6141526751a0a91d8e630ba39c718df1b634c5b11c9dec288e45631882ab6ea46dac6751b6cc1445f9260a18c2e6523180c635ff32e49afd145166618a26523064aab2b6c57baf5afebcd78c9354e3292028c028ad7dadb576a645da7b4b684480c44a2392cc88da9aed1a954ef6841526751a0a91d8e640bacbd9f92b264481805e7664c00904b323000cb3aa46cdc6751b6641445f9260a1902e062324ad973012544b180300bccc0096c02430180)
(.leaf 0x8ea9ae32c734efa64454698b6228858e46239b9e976dfa5749b69d23a3f3c8880823080de8c31be64cc18b7a3c4346b972219188e6f2a19fb3d677a3536b2b66e9df42842116303c8a300cd4c0363300600c0683300043001ec026345e898ffa1f42e83d0316f3288c0f22930da8e71c637c6d8d316c472778d6239158c6d0a932a634c39fcc01804bb235b481ec003300946c39f5aee7bcf2d5f3be75ce219880de081a262cbd7bafee5ce750c8fcde98646f2a0d06c6e79cdb7b6dce2da5b3e6f6b2080206820109ecbf77e28d5e9e6f0c4f8d2d862341b0841acdb9af34e67cca35b31e1bcb637930da3f360c0335300d8cc0180301964c0010c01fb00228179872fe5dcb79672bbd3ca61a0fcd811189fdbf97eefd5f9bd30d896df186c6c0a0c40851e8c519a8b4b6d4c0425968a020841a0d0f99fe55676ce729b2b66e96d1f842111883c0845efadf2bcf7c29642f3c7c9e178346a1f181f4ca979b2ddf3bc70b92972485c35290c0d465394592b23c9ec7d8ee4761e0487c601e03b26e4b692d1f24e47c8b8159985a303501c3c7defb5f5be94b2f84353e778e1a810262f3418ce4362ac4d2ca396238ed8383e041783814c838ff1ec0578f8ef1cdf3c2e180bcd00a1dad7dadc6f8d645da7c678c7158da4a239acdc8da9ae5fa954ef8c41526751a0a91d8e6e0bb17e2dac357f15d5dc5389e178d86b370f86c976a45fca3551b89c1422d4b60a1b82e3606b12e23c4387e40b2bc3aa360e8dc480a8f4285038653ea7b6ae6013cc2d30008b007cc003186b313006030b980300600c000e0a1db0180)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x9e3825dbb23d6b3ac295fd61e3c9f84a2c03b55eb19c2e6e688561e9abc2b0fc282b30054bdf7b5ccdeb6f7abef3de3b8612958462a070c03b1300600c0180300600c0180c015b018070ef9543a8575eddc163c55060b1c05e13091c1b7f703aff4ee9d1c0ebf5e8e07312894366faa1d70adf6eeebc132835ba098942c1b0c0770e61cce0c750ee1cda774e8e675391f4e0d76b3565ac975f78d63a9958a0d9c0260e60352ea7d663bb518f61d43a87f0ea782b9f0e674baa66dcd975ee7f5cea39a23c13826283da83cddd4fa9541ea315d34c750ae13091ece4d5bade79cf11fc3d07e6b59d63e9f0e62b149c1b7f75aeaf4eeb51c0ebdd38e073128a40a776edd0fa1d9d66002c30f300150ac52c0603598e6d637bc750f81f5a77578e67b391e8f2432924e39c56eae4ce0a47300029e416c0601bea87d5341dbbbaf04ca0f51826250b1e0aed4ba9c770eed463a8750ea1dc3a9e0ae7739b52b8d1cce0e698ea1c8def4e8e457131cc4a723aa753ea575ee24786a31d43c13826763a9bea877db2b5bbbaf04ca0df3826250b0d4a4722e3dc6b8b44b34c263856f6130498b72118770e61cce0c770ee1cda774e8e677399cc4a706dfdc0ea1d3ba74703afd3e381cc4a251a9c1b7f702e1f4ee9d1c0ebdbb8e073128942c6fafadf2bcfd3eebc2f3c778a178946a16180770e61cce0c750ee1cda774e8e675391cce01dc398733831dc3a07369dd3a399d0e67138350bed7d6fa5d7e9f0d4f9de386a70098bc5c70ef9543a8575eddc163c55420b1c05e0b049b0b5f6bba6dacb576aba674981820108208c)
(.node 512 (.leaf 0x239b648e6db2284708a6d722845239228b2f36ebdbaf6a561bed7054f454682a911a1782e22db65eebfb229b248853d7a64422cbc341b36dbf9db3b75f99142450df6b9228c282282a8daf6e5fa9586f1ac153d151a0a91c68540b942bcbaebb55e2a830490d767824161816d207d3b4de6906a22f1c8710ad86438d4b63041b68ed32184336790a2144288610a5b4820d0cdaafb769ed186bb3c903e7214480489e8542142bcb956e45e2a830490d5c482416181484c7f6fe5fbbf5a7af4c3625b7c61b2202831021f7bed7d6fa52cbe10d5445e386a04098bd0e7b2f75f8bdfd92f44896c986e448d116171a08b11c7ba4588e6c922c473649168b470d1168eaf6e32c7386f17c456cb8b62285c6846239ecbddd9af7f64ecb225b261b912344591c6822c471ee916235b248b11cd9245a3d1a894594abf15231d5e8aa305d0de2f82e10448308a22c471ee916239b248b114d9245a2d148944239ecd8df1b765c5b11d0de3588e454490c2a792f3763bcfd870d4816c3d8a408c106261808310c79a418866c320c4336190683430c106716f2dc0b87d8adec234356ee1189860250b1e4bcd7caf3f61c35205b0de290230418586020c431e6906215b0c8310cd8641a1d0a81419c8ec771ae2e1ab89099b15bd84c12408904620c431e6906219b0c83104d8641a0d0481401c3be550ea161ab77058f155082c234082c1277f3edd8ce157e6015785030014060b2c015a7bec1d57ab6828509a23d87a0f6592b8acfc9c33cdd8bbb1e86002b4eb3003d0acfcc016352b8dd6ee0e698f61c8def5a8e457131f84a)
(.leaf 0xc838ff1ec0578f8ef1cee3c2e180bcb40a1db85d33dc3b7eb8926a161b8921265b3025c74a4f0fe8dc395ba1b9629803001b980303a60297d1b87b0e4925290e8600c0124971d10580dcbb7e01d1ba17b8c920740e84b9686e3b6021c980300600c0180300600c01803a603018052afc548c757a2a34174378be0b8551214229c3be550ea161ab77058f154182c234084c247b2f7784bdfd93c1c896c986e448d1161d1a180bdb5fea561bafd054f454682a1d1a0642e22c471ee916239b248b114d9245a7514894417df055eebd729af35e30dd5383a1144b002a50af2d61ac178aa0c1243557e0905860180d1e4bcde06f3f61c35205b0f8090230418686020c431e6906215b0c8310cd8641a1d0a814b15ceff56aace1aa975638ed578341240b0014de7b648e6db2684f08a6d722845271228b2f2a5c21a8fb760ed41dfb0df6b9223d282682adb75ef6cd45dae4505e28da7a2f2682a880a368ed3219b9f6790a2144989810a5b4820d28a335d769ed15074445b6cf2142d84c248749b6ac19a2b44e1aecfdf7046859201227a4c6e4cb15530c513006004255d6ae1fb0080c01f2b2eedac3be49b55d27c4f37b93a404e0f916866f7618bdfdef0b4896c986e448f916061a37aef3cc24589c6f1274453649169b4d265103ae934e9a7580e600e7bd54e60330132c0081e4bcd8570a761c35205ba612902304181472dd7b8698d2f261ba497124a524b20d28391d222c3d4a694694b33104600c0076391d3018020db9f1fee5215b0c96128dc641a1d26954910ca4938e715e0a17382ff4c000a094ab0180)))
(.node 608 (.node 576 (.leaf 0x291c5f91f19288570a27152a45128cc6ab5438cd8be2f6dec294418ca378a8c6a70aaa428b1bc6ec4c85e2b60f95c93902542a4284828a48c6391f18649c8d299c3f9394c06231294650328d3ec9d6d26004d5a73002630094c025ad7f29b57c7f93da72bc570aa15a4a5192d563ae934e9a75496600e7c5d8f20330018c056343946e4bc8f87f212b4510ab146ac53aa952976a45fcc6751afcc1445f9260a1502e3623230c6f28dc662df0f29d614a214e4623a8cc6291c5ca4719288520a27152885128cc6a4542dba91e3719d46f1505117e49828630baa08ce33c6f8bc6de2a510a84938d65428828a028a39c718df1b634c5b11c9dec288e456329c2a7b2fddf8c677a6f4431711926188d06c1723389c638cb18649f11299c3f8794c3623119468eb18e32c6192717ca670fe1e5305c8c4651a3094628c52387f0f28c520a41464651a8d487f6fe5fbf137e6f4c36493e221b0c828315314abf15231d5e8aa305d24e2f82e10188314c8c2518a3148e1fc3ca314429051a994ea35123094628c52387f0f28c520a1146a651a954289315eaad6d30060169aeb0f41eb00324030a24d558ab594c01801004daae936c0201093eddf58f76f0d0f44daa0d792684d100c29f2f228d616bb9eeaeb570f9bdf38932424f82068df3b65eebfb269bdc8853d7a64427cbc341b2aaeef81bbd44008026d5077893ec01e8fcba8179872fe5dde39672bbd3ca61a0fcba11188c0180301124c0180300600c0180c060300807d3b4de6eeba22f1c87126dd2438d4b6304bb26d3169311774e470e54a59992a304b81c82)
(.leaf 0x2905239df3b290508a11422c450a8d48b158a62f397ba458b13d723c46b6491e55588d116e73ce48e11c2c44688d11a23846ac5628b47265cc998f3162ccc3154589eb8aa51529411e291c5f9dcc1288508a046b9725029150b12a236c6397f32e49c6b145166618a2a823150aae732f48e6db9724688c3f3228462c4a88e48a5dcc77f2f7e61bf3140f5e1b8a0542aa4468e77cef9cf39284588b14b923458a85408d46086737219cdc8210c20858082104865820d60e6a3bb9a8ee1d0580740ee1d03a2c0eeb03988373779b2dc826c3200581e190083580c0a6e6a39a5ab831d05807169d6f238ac0e65312a5bcb59672c4b03c314cde6578a6803893c9c7932cdf6cad7870d44f4af7ce278c0a69029258b7f956e45bccaf138ebdc489c5312948f0da32a4867377ce428844a520842240a48658253ea7e6a3b9c4ca51d83a8740ec523c2c0eee6fcd79bf3594a410b00e82c058210ec823a1b9e979476bf49b69129c9ed395808231355e8c31bf94f198b7c9ca75852a4539188eaf31b45e898ffa1f42e83d0316f9088c0f22930c493b6ae4ad97b4e6004b154300551355ec025b8ff33e3b6a4a9154b076cc48152af3192ccab2f67e4ac9912060179afd3002412ccac00ca3df25b2fc77908962a960c4b15e4c3130090301254c0180300600c01803006030096c06014abf15231d5e8a8d05d24e2f82e15188514c5dea4576c6751abac1445f9260a0642e1c23398c638cb18649f2f299c3f8794c1c23119465b6b656bf2d54ab4d68c93d0a0e300280f5323094628c52387f0f28c510a4146a653ab544))
(.node 640 (.leaf 0xa335d769ed195f4445b6cf2142d93c9c8549b6ac19a2b44dd7ecfdf7046859204e09a4c6e219b9f73ee12144309812825043215269849142bcb9bae45e2a830490d669824161815cf0723aa753ea586b34c786a31d43c0489e7b3a942bcb9fae45e2a830490d6778241618160f050af2d61ac178aa0c1243557e0905860182c9e4cb3a1341de1c3513d2be8289e3029964ae9efb0755eada0a142688f61e83d964ae2b3e15cd0356b3961aa9756335d578b21227b0050d4ba9f598ee9a63d8750ea1fc3a95cf07c3bb56eb3d57ab47f0f41f03f87a0fe7c3b8acfc1dc39b5bb831dc3f87369dd6a399dce67e129c8ea9d4fa95d7cd31e1a8c750f04e099ecead663bb56eb31d43e07f0ee1f03b9ecea7a3eb55eb19c2e6c7c0561e9abc2b0fc7a3eb00547932ce80cff7870d44f4af9f2278c0a6052c258b7f9fae45bccaf138ebe7789c5312960f09efb0755ead9de142688f61e83d960f02b3e274ce756b39657a999c6e7d578b04f27300509c3aadd8ce11e86002b0f43003d0acf8c0159e4cb3d5341de1c3513d2bf5189e30299e0ae962dfe6eb916f32bc4e3af9a62714c4a573c352ea7d663bb518f61d43a87f0ea782b9f0eed4ba9c770ee9a63a8750ea1dc3a95cf0773b9d2ea99b73661ab9fd73a8e688f012278a0f6a0f37753ea595fa8c574d31d42b93c9c7b3a9c8ea9d4fa95d7cd31e1a8c750f04e099d4ead663bb56eb31d43e07f0ee1f03b9ecea7a3fa65cc998f3162cccf154589eb8aa44528cd1e96f2d659cb12c0f0c5337999a29a00e22d11230946993cef87c59294508b114a465195562)
(.leaf 0xad718eb4ccb92759c51459986288188c5f2ab77d63ddbc343d136a8355c9a134402fa7122ab331dfcbdf98755c503d786e2817caa911a16dd53aa353d53ad3a9b30e0e8bec0288f4a0de7b648e6db2684f08a6d722845271228e2f36ec63af732e49ed7145166618a29123178aa239b648e6db2284708a53d22845238bc8e48aa2cc77f2f7e61d3d140f5e1b8a05e2aa4468a97086a3edd83b5077ec93dae488f4289a28b76ef3de64709c1382784508e11c9b4d27914db75ef6cd45dae4505e4c3a7a2f268a28a2836dbf9db3b769e9142450df6b9228a282282a962dfebad736f32bc4e3afae22714c4a5b301bea875c2b7dbbbaf04ca0d6e826250b18030da3b4c866e7a224288512626042a40b6864a08310c79bbac866c320c4c37490683430c12edcfb8770edf2604c0941242484c21928971d36abedda7b461aecf241444851201227a1526219b9f73ee12144309812825043215269649372edf80746c946e32481d03a12e96490ed80e174cf70edfae249a8586e2484996cc0941d2b7acda3eb25d7d0d58ea65628c04e098dd807932cdf6d3b7870d44f4afa5a278c0a6902e258b7fa734ddbccaf138ebe9289c53129700ae174cf70edfa5a49a8586e24849a40b8941d291d21a3eb2657c11a3aa5d628b84f270dd80dbf46e8dc392484903a18030049250743a601e4cb37db465e1c3513d2be8889e3029a40b6962dfebaed56f32bc4e3afd9e2714c4a5b48368ed32184328890a2144288610a902da190cda3b4c866e7d9e428851262604296d20864a36abedda7b461aecf241444851201227a150a))))
(.node 800 (.node 736 (.node 704 (.leaf 0x602f6d7fa9586ebf4153d151a0a99468190bacadb15eebd6bfaf35e30dd538ca48283002ab2fc764ad972a86004b1543005512d56c025b8ff33e3b6a4a9154b0768448152ab5412cc88db18ed1ccb9276845145998628aa08c642aacecc7b36f7e61d99140f5e1b8a0642a81868b2b64d7bd91902bcec7cc354a32120a2c0280a4717291c64a2148289614a2144a454290c68db18ec5ccb9276145145998628aa08c632a8a4717e47c64a215c289c54a9144a431aad50b6f31f8dbdf987c54503d786e2818caaa81a38cf1be2f1b78a9442a124ec2950a20a288a2e465238ff23290558ae1442ac522b944aa54b8cd8be2f6dec294418d30f8a8c6a228aa4a0b1bc6ec4c85e2b60f95c37902542a4a0480aaa2a917f319d46d3d05117e498285e0ba448cdb6fe76cedda7a45091493dae48a68288a28aaca917f319d46d5705117e498285f0ba448c6faa1df6d196eeebc13283a22098942c902db6abedda7b45d7ecf241444851204e09a15266faa1df6d3b6eeebc13283a5a098942c902e377d63ddbc343d136a835e49a1344030a70bc5dea4576c6751abac1445f9260a0642e61232bec63af732e49d79145166618a26123178aa5b6b66a8d7754ab4d68c93a8630b00283d28b77eedddbbcc9b1362704f09e13c404e27d1cde7b648e6db2684f08a53d22845270bc8e48b7c91c7ba4589e6f722c473649169f470d116aabbbe06ef51002009b138de24fb01363f4eb76ef3de64709c1382784508e11c9b4d27514db6fe76cedda7a45091437dae48a68a08a0aa24d55aabbbcc01801004d89b136c02010138)
(.leaf 0xda32a4867377ce428844a52cc42240a4865a373f4bdc3d0cb3130e8f7c492166865a25cccdaafb769ed186bb3c903e7214480489e855b0866e7dcfb848510c261d1c9410c855b2592494fa9f9a8ee713294760ea2c83b148f0b43bba4eb3e7fab4b25f1e8a3f87a164b43b998fc723aa753ea575ee24786a31d43c13826b53aba5f49e87cfee2f47be3d1466168b65aa48f4d663bb56eb31d5d147f0ee1f03bad4ea7a3e9e4cb37db2b5e1c3513d2beee89e3029a40d2962dfe55b916f32bc4e3afbaa2714c4a693c385de1dc3d0eee926e8374c9216c9034a50ccbb3b079feadbab74f9e8f61e85a9a4f0663e2e7dcdb9772657c11b8ee7d838d24f270dc50e6fcd79bf3594a410b00e82d058210ecb35910ca4938e715bab93382ff4c000a791c30180c0311da4c45d7b7f621c3b6661c094360720a97dbb87b0e4925290e8600c0124973310580b733cdd8bbb1e86002b4eb3003d198fcc01636fdbba370e4921240e8600c012494330e980b73aadd8ce11e86002b0f43003d198f8c015a36bdbb16a561bd85054f454682aa81a18c2ee33c6f8bc6de2a510a8437b0a54288a0a90aa36bdbb46a561bda1054f454682aa81a1902e8c251b94948e1fc9ca31482b85191946af5238ff23e3bc7cae1542ac570aa15caf5212d56291c5f91f19288570a25852a45129150ab31a3df25b2fc77908962a85584b15e4c56b0154e465238ff23290558ae1442ac522b544aa54b8cf1be2f1b78a9442a124ec2950a20a2a4a2e3fccf8eda92a4552c1db312054aacc64b32adbcc7b6af7e61db3140f5e1b8a0632a99468))
(.node 768 (.leaf 0xe3fccfabe352a4553aae31c565eaad506b37236c6397f32e49e31145166618a2a8231b8aaea78b776f0dc564dba8e272685e1acdc9c48a5dcc77f2f7e61e27140f5e1b8a06e2aa4468c4b88f10e1f902caf0ecc383a37120a23d2839df3be73ce4a11762c52e48d162ba502e5186e79ce51ca1ce2da64ff0792e24820684d0e90ca4938e715e0b93382ff4c000a274ab0180773945dbb23e02ed5d9e4761e13868602c03a4edab92b83ed398012c550c01544d57b00d68938362ad6530060040136aba4db00d6424facbf1d92b83caa18012c550c01544b55b00d6893836aaeef3006004013626c4db00d6404e39a8e696ae0c741601c5a77038e2b0399a84a706dfdc0b87d3ba74703afbfe381cc4a250f8770e61cce0c770e81cda774e8e67439adce0bf77e6fbdf52d17cef8de9198352e16e3b152f7ded7337af4ede9bcf78ee184ab7380a81c6fafadf2bcfd3eebc2f3c7c9e178946a1f18350bed7d6fa5d7e9f0d4f9de386a70098bcd0bcb90d8ab1375f78d88e3b60e0f9c05e0e05086737219cdc8210c208580b3104865820d68e6a3bb9a8ee1d0580740ee2c83a2c0eeb439b75f4ba6377cb36e9e9f7c694970835a0e4cce93adeebcf12c97c7a6eb59d65bad0e666148836e7c7fb94866c3259d1f719068359a5524e97d27a1f3f2d1d1ef8f451985a2cd64923d1bebeb8570a74fbaf0bd09e1285e251a81472d6639b58def1ddd147d69dd5e39ac8e67a3c9c1b816fedf74ee9d095a7dba84a73381e4706faa1df6cad6eeebc13283bba098942c3534b50c1982f055d7e9f827045ff86a70098e06e)
(.leaf 0xb5fca71bf5fe4f69fb1974cc65f929466b5d8a4148e77ceca4174284508b1142a3522ed62c5fd76b0ef9cc7577b0972dee5f1ad763e45b9cf39238470b11722344688e11abb58a2d1cd0e51b92f23e1fc84ad148eb651ab146aa5d3abf5fea7d77ad8d6cc65dbac976aa5d26d72922f6e47c7386f234456cb91622818684a23b7aef3cc245bacef1274473649169b5ca65163ae934e9a7580e600e7bd58f20330132c0249efbdd7b6f6764bd50d1b27658689945925128daf6e5fa9586f8c4153d151a0a91c686e0ba44ecd90f21765c779070de4088e49449202a716f2dc0b87d8adec23435bfe1189860250f9c8ec771ae2e1ab89099b15bd84c124099c46792f35f2bcfd870d4816c3c9e408c1061f1808373779b2dc826c32005832490083580c0d420c431e6906219b0c83104d8641a0d04815c2f2e4362ac4e1ade36238ed8383e234083814c838ff1ec05d878ef1cdf3c2e18205700a1d942bcb956e45e2a830490d6ea82416181a44c716f2dd6babd8aea42343574e118986029029d2ec7746e861ab9f73bb15ca84c12408a04e79ef35e5bc9d87b14306c37821820506274ab8ff23eafd7cae154eb65d331974af521ad76291c5f9dcc12885d0a046b9725029150bb2a391948e3fc8ca41562b8513ad948ad512a97ae33c6f8bc6de2a510a84938d65428828bd28ba9f5dddbbcf31936eb25c89e1726b5da7d1ce732f48e6db9725c88c3f3228462eca88e48babf5fea7d77ad8d6cc786fac976aa5ea6d78ddbbcf7991ceb24e09e1142384726d789d4536dbf9db3b75f99142450df6b922bc282282a)))
(.node 864 (.node 832 (.leaf 0xa0f37753ea5507a8c574d31d42b84c247b3a8770e61cce0c770ee1cda774e8e677399f4e01dc3bb598ee1dc3f8770ee1fc3b9dcee7c39b598e6d637bc770f81f5a77578e67f399e8f21dc3bb598ee1dc3f8770ee1fc3b9dcee7c3bb56eb3d57ab47f0f41f03f87a0fe7c3b8acf8d4ba9c770eed463a8750ea1dc3a9e0ae773b9c8ea9d4fa961acd31e1a8c750f012279d4ea6faa1df6d196eeebc13283a22098942c352db50bed7d6fa5d7e9f0d5445e386a70098bd0e1dc398733831dc3b87369dd3a399dce673381ecbf77e319de9e6f0c5c4649862341b0848c7f6fe5fbf137e6f4c36493e221b1b028315323ac638cb18649e99299c3f8794c2123119468c251a64f3be1fa3ca51422c452919466f5899fe55677a3729b2b66f24f42842111883d4cd17a263fe87d0ba0f40f0fcca2303d4c4c5fa3094628c52387f0f28c520a1146a651afd42976a45fcc6751b89c1445f9260a1b82e3623219bf786319e17c2d0c5c46498623e1b0188c8470860ff1383b0260dc93e221b0f4283c530eba4d3a69d60398039f1763c80cc01e301588cf19631c61e231744670fe1e230f14cac51a28c4f6bba6e26b57897cbf49878420e0208c98bce5ee9162c59d48f11ad92479bd6234459ecbdd7e2f7f64e6f225b261b912344588468cdb9af34e67cca35b31976cb6379317e3f5f205e61cbf9772de59cafb27298683f5f0451222c471ee916235b248b11cd9245af91a8945a3abdb8cb1ce1be99115b2e2d88a211a1188e67f9559de8dca6cad9bc37d0a10845120f22a39ecd8df1b765c5b11d0de3588e45449b42a)
(.leaf 0xe33c6f8bc6de2a510a8437b0a54288a0a20aaa2a917f319d46d3d05117e498285e0b8d88c7f6fe5fbf13a7af4c36493e221b22028315323094628c52387f0f28c520a4146a651a8d488e7b3637c6dd9716c47437b0a2391512620aa36bdbb46a561bda1054f454682a471a1902e723b1dc6b8b86b34c266c56f613049025611942bcb9fae45e2a830490d67782416181604cdb75ef6cd45dae4505e28da7a2f2682a8a0a28cd75da7b4541d1116db3c850b613092152622c471ee916239b248b11cd9245a751c8945b7991c2384709e13c2384708e11c9c4722d1cdebbcf30916271bc49d11cd9245a6d3c9945b77eedddbbcc9b1362704f09e13c404e2711cde64708e11c2784f08e11c238472711c8e4708310c79a418866c320c4336190683432052c218430866e721843086130260432190c834a0836e7c7fb94866c32584a371906834c25524218430866e721843086130260432190c864a373ee1dc3b7c9813025049092130864a25074239b648e6db2284708a6d722845239228e2f36dbf9db3b769e91424524f6b9228a0a228a2da3b4c8610cd9e4288510a2184296d20864336abedda7b45d7ecf241444851204e09a150a8daf6ec5a9586f614153d151a0a91c68630ba39ecd8df1b765c5b11d0dec288e4544a9c2a22c471ee916239b248b11cd9245a2d1c8945942bcb9bae45e2a830490d669824161815c4c723b1dc6b8b86b34c266c56f61304902721188310c79a418866c320c43361906834320506d42fb5f5be975fa7c3551178e1a9c0262f2d1bea877db4edbbbaf04ca0e96826250b0d4b8))
(.node 896 (.leaf 0xddbbcf7991ceb24e09e11c2384726d729d470a4148e77ceca4174284508b1142a4522ed62e73ce48e11c2c45c88d11a23846aed628e47391948e3fc8ca41562b8523ad948ae522a974ddbbcf7991ceb24e09e11c2384726d729e4738ff23eafd7cae154eb65d331974ab521ad76e465238ff23290558ae144eb6522b944aa5eba9f5dddbbcf31936eb25c89e1726b5da711cddbbcf7991ceb24e09e1142384726d789e450866e7dcfb848610c261d1c9410c8659a5924d663bb56eb31ddd147f0ee1f03bac8ee7a3e886737219cdc8210c208580b3104865821968e6a3bb9a8ee1d0580740ee2c83a2c0eeb43b8866e7dcfb848610c261d1c9410c8659a6124d663bb56eb31ddd147f0ee1f03bac8ee7a3fb73f4bdc3d0cb3130e8f7c492166865a250cc219b9f73ee121443098747250432156c98493a4eb3e7fab4b25f1e8a3f87a164b43b998f8d663bb56eb31d5d147f0ee1f03bad4ea7a3f8a4148e77ceca4142284508b1142a4522c562e73ce48e11c2c44688d11a23846ac5628e47086737219cdc8210c20858082104865821960e6a3bb9a8ee1d0580740ee1d03a2c0eeb03b9fdbf97efc4e9ebd30d924f8886c5d0a0c54cab2a45fcc6751b55c1445f9260a17c2e362338cd8be2f6dec294418ca378a8c6a20aaa4288c2518a3148e1fc3ca314829051a9946ad520a4148e46520a415c290520ae148a3522ad48d0e51b92f23e1fc84ad1482ac51ab146aa570a4148e46520a415c290520ae148a4522ad48e3fc8f8ef1f2b8550ab15c2a8572ad484b558a4717291c64a2148289c54a2144a431a9150)
(.leaf 0xefca5149f7f6ccd94c62784ee6331c432163bbd28a513ded13225316c899098bc68fc7d8defe9b135f7e4d49a4c746a8d263b129349633bf294527dfd342673189e13b98cc70bc5d8eefd1ca38f7f8d51a4c62784ee6331c8f4763bbda1041fde9c338531a8310598dc593c9d87ef4e41c7f7b44c894c5b8670a62f1a4d26637bd28a513ded132253168390698bc68b4598def282103f8340c814c536c6d66270c110863bbf294527dcdb33653186f8de98cc710c8584ee4a2944f7b3786ecc5b2264262f083f1f637c11f23e3dd98e31b3107b0f5987c683c1d85efcc1982f7f608c0cc62784ee6331c3b1d63bbd2be57bded13225316af15d98bc68d4698defca5149f734d099cc61be37a6331c2f17613b928a513decde1bb3168390698bc20b4598deda698d2f79300600c320640a60f0180c062bba9ea3d3dfcf41e73189e13b98cc5034198eef4770edf7444c894c59da3b262f1a0b05623bb19a333da8f61eb30a600c0182c46030180300600c076d300600c01803006030180c061bbca0840fde1032053147e8fc989c30442184eee7c8f8f763e07bcc41ec3d661f080f07617b5180300600c0180300600c0180c2e030180eea7a8f4f733d079cc61be37a633140d06613b91dc3b7dd0de1bb316768ec98bc202c1588ee6700dff7239c734c21c438661312050261fb69a634bdb0c018030c670cd983c06030181ed6668ccf6a33065cc298030060b0380c060391948e3fc8ca41562b8523ad948ad522a974))))))
def rtbl8 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x92724647c8d502f7c52387b262904c246833984b0730060066180300600c003c3b1530180ac357eaed5bab355eaaa8baa6319882a480a293d25a474868fd1da36a2e8c8bc3d0a974289f33de7acf35033c677ced9d62d84c245a1ba62cc39832fd40cbd9772e65b8ae13090a0ac3aeaa4e9aa754a600194a95460cb00a2c02814da9938e7164aa97060a54c00304f273018094f29651ca18af27c5428b7d22a10c2a320a249c9191f23540bdf148e1e458a413090b8488a714627c4d8971e44644788a230508a51219ebbd57a6f45e7c230d0f2de486850190546278ef15e1bc177eef4303bb842180bc5c12279c0b7f6fadedbcb77094dd5d384a2411938266c31a633c658c66004c46112c2530092c024229c5189f13625c4911911e2288c0c229108680700599bff1006003f3fd7f61f3007ac01e1fcbf765efd5f9bf10ec1d0c0072381bb018046a8cd18a2f7b69640d3d94ae068c40804179ebbd57a6f45e7bcd0d0f2de486833190406278ef15e1bc177eef4303bb772180bc5c09169cbb95726c2dc88560a8e3cc00522813b0180702dfdbeb7b6f2ddc253756e6128904622058c032d300cacc0180300ca4c0040c008b001e612c1cc018060a600c01803000f03814c0600ebaa93a6a9d52980064a2d51832c00ab0028536a64e39c5502a5c182953000c04c24c06011aa334628bd16a590348a52b81a1402010264868ccd9a4147e8f51da3946e0683c08000711aa334628bd16a2b0348a51381a0c02008163006c4c0180300600c018030000b0000c0600da9b33626bcd69800006acc0006c00130180)
(.node 64 (.leaf 0x80700599bff1006003f6977f61f30136c04c9ffbd5c46f474be1fc3b9ef0c8683f4e84512a63a574ae931002009b51d2704e3007a9b4d1ebbd57a6f473dbcd0d0f2de48689944040627f2fdd97bf5d1afc43b0743001ca5524c06027dc2584a6003a074300600c007492603018078ef1703bf9ceb81701e8dbc2182052c0a1d9e3bc5786f05dfbbd0c19d5dc8602f438252ad17a2744cfb9d64a0920740e84a24c6e9260343d25a4748742914178a2e8c8bc8a0aa20289f33de7ae835033c45b6812142d84c2487429ebbd57a6f473dc230d19ef3e8688945915127aef55e9bd179ef343467b7921a0cd1e104488e11c2384708d11c2384508e11c8d4622d147aef55e9bd1cf708c343cb7921a2251015189e3bc5786f073ae770c19d610860814188d0278ef15e1bc177eef430675842180bd0e124088610c2184308510c2184108610c854220d0478ef15e1bc1ceaef4303bb772182050009169d4b933006002b180300600c0058c0153018075331cc03a90ac600c005630015b00f4c0601cbb95726c2f348560a8e3cc00527a3cb0180702dfdcadb9cb79a6dadb1b22129f4e02a07332e6798f9965b8561e83e02b0f8283db00f4702dfdbeb7b6f396c253756e6129c8467905a62cc3cc72fd40e6115d2e4750ae13091d4e4702dfdbeb7bcb796c2565d74e129cce070178770ee1dc3b8750e81dc3b8770ee763a9d0e6702dfdbeb7b6f396c2537574e129c84670099c0b7f6fadef2db77094dd5b984a71380881694f29651ca18af7945428b7d22a1b42a6c0a0c032d300cacc0180300358c0040c0263007e)
(.leaf 0xa4f49691d21a3f4768dca9a322f0f4a29a28343d25a47487429141792a68c8bc8a28a28a02384708e11c2384708e11423847279148b4527ccf79eb3ce4acf19df3b6758b64f2724c6e9f33de7ae8392b3c45b6812142d93c9c854288610c2184308510c2184308610c8542a0d3098b30e60cbf5032f65dcb996e2b84c24283da62cc39832fe4acbd9772e65b8ae4f270a0f698b30f31cbf92b984574b91d42b93c9c753a8770ee1dc3b8750ee1dc3b8770ee753a9fce6d93b2763ec7284588b116223458a95428f46a53ca59472862bc9f1512a5f48a8a028a30a0d8bb0f62ec32c0410b00e82c058208e88038a49c9191f2364abdf148e1e458a44f27210ec8a714627c4d8971e4466a988a230514c51529ebbd57a6f45e7c230d19ede486850478551278ef15e1bc1ceaef4303bb842182050012279c0b7f6fadef2db77094dd5d384a71381382630119cc047b300600c009630026b0098c0601b0c698cf19631980131adc4b094c056301548f75acc047b12c600c009630025b0154c060324c518d313723e45c87aa75b88c0f531315a8a714627c4d89712446447d52230308aac53b59eb5ad7accab0962a955c4b156aa54b0090ac357f58d5bab25106328bd5e31a9c2aa20a229c5189f13755c79119aa75488c3153299468a714627c4d8971e446447d52230508aa653a29c5189f13625c49119aa62288c0c531114a290520a4148290520a41442845228d44a1500c043530100cc0180300200c0084c0603007e7eb094c01800e8600c0180300208ed80c0600c043586b4c4c018030020040080c06030136)))
(.node 160 (.node 128 (.leaf 0x1dc3b8770ee1dc3b8770ee1dc3b9dcee7f3b8770eecce3b8770f81fc3b87c0ee7f3b9e8fa1dc3b8770ee1dc3b8770ee1dc3b9dcee7f398770eecce3b8770f81fc3b87c0ee7f3b9e8fe1dc3b8770ee1d43b8770ee1dc3b9d4ea7f3bb32e6798f9947c0561e83e02b0f87a3fb00f4702dfdbeb7bcb796c253756e6129cce07905a62cc3cc72fd40e6115d2e4750ae13091d4ea1dc3b8770ee1dc3b8770ee1dc3b9dcee773b8770ee1dc3b8750e81dc3b8770ee763a9d0ee1dc3b8770ee1d43b8770ee1dc3b9d4ea773b8770ee1dc3b8770e81dc3b8770ee743b9d0ee1dc3b8770ee1dc3b8770ee1dc3b9dcee77398770ee1dc3b8750ee1dc3b8770ee753a9dce61dc3b8770ee1dc3a0770ee1dc3b9d0ee74399c0b7f6fadef2de5b094dd5d384a73381c026d93b2763ec72845d8b116223458afd42be46a53ca59472862bde51512a5f48a8bd28af0a0290520a4148290520a41442845228d44ba5008e11c2384708d11c2384508e11cb94622d148f77661add712c600c00d610035b0154c04db62ec3d8bb0cb01042c03a0b4160823a2e16e92724647c8d92af7c52387b262913c9cb65a88610c2184308510c2184108610c854220d661dc3b8770ee1d43a0770ee1dc3b9d8eab239ac4d8784aea466074300158c00cc923d30180ac357eaed5bab355eaaa8baa631aa42a480a2b0d5fabb56eacd57aab2a6a98c6a928920a0ac357f58d5bab2510634a9d5e31a88a2a2280a4148290520a4148290510a4148a3512b944a4f49691d21a3f4768da8ba322f0f42a9a0a27ccf79eb3cd40cf19df3b6758b6130924c6e)
(.leaf 0xd264708e11c2704e09e11c2384726d3c9d4708e11c2384708e11c2384708e11c9e472391c2384708e11c2384708e11c238472791c8b4734991c2384709c1382784708e11c9b4f2791ca63a574ae931002009b1382704e301369b4f08e11c2384708e11c2384508e11c9e45239147aef55e9bd1cf6f343467b7921a26516104488610c2184308610c2184308610c8643219302184308668b218430981282504321930964908610c2184308610c2184308610c864320d3078ef15e1bc1ceaef4306757721820506094a88610c219a2c8610c2604a09410c864c261242184308610c2144308610c218432150a864c345e89d133ec941282481d03a128984924980d0f49691d21d0a4505e28ba322f2282a8a0a27ccf79eba0d40cf116da04850b613092150a2384708e11c2344708e11c238472351a8b4708e11c2384708e11c2384708e11c8e472391c2384708e11c2344708e11c238472351a8e4708e11c2384708d11c2384508e11c8d46239142384708e11c2384708e11c238472391c8b4708e11c2384708e11c2384508e11c8e45239147aef55e9bd1cf708c3467b7921a22516154488e11c2384708e11c2384508e11c8e4522d142184308610c2144308610c218432150a834308610c2184308610c2184308610c86432190c2184308610c2144308610c218432150a864308610c2184308510c2184108610c8542219042184308610c2184308610c218432190c834308610c2184308610c2184108610c86412190478ef15e1bc1ceaef4306758421820506124088610c2184308610c2184108610c864120d04))
(.node 192 (.leaf 0x290520a4148290520a41482845228d48ba5088e11c2384708d11c2384708e11cb946a2d1c290520a4148290520a41442845229144ba5008e11c2384708d11c2384508e11cb94623914d93b2763ec72845d8b116223458ae942b9468a4148290520a4148290520a1148a4522e9422384708e11c2344708e11c238472e51a8e4708610c2184308610c2184108610c864120d661dc3b8770ee1dc3a0770ee1dc3b9d0eeb23988610c2184308510c2184108610c8542219661dc3b8770ee1d43a0770ee1dc3b9d8eab23bb62ec3d8bb0cb01042c03a0b4160823a2cd642184308610c21843086104218432190486598770ee1dc3b8770e81dc3b8770ee743bac8eed93b2763ec7284588b116223458a85428d46b62ec3d8bb0cb01042c03a0b0160823a208e82905235a948290558ae1482ac522b548aa570a4148290520a4148290520a4148a4522b948290520a4148290520a41482905228d48ae52229c5189f13625c49119aa75488c0c532b1462905235a948290558ae1482ac522b948aa57359eb5ad7accab0962a85584b156aa5730154290520a4148290520a41442905229144ae512b0d5fd6356eac94418ca2f578c6a20aa8828290520a4148290520a41442905228d44a451229c5189f13625c79119aa75488c145329946290520a4148290520a41482845228d48a1508a4148290520a4148290520a4148a45229148290520a4148290520a41482905228d48a4520a4148290520a4148290510a4148a45129144290520a4148290520a41482845229148a1508a4148290520a4148290510a1148a45128540)
(.leaf 0x4aa94d28a4f3ba7cd269803000700c0ac0600eba4b3a67452498039e8acd680cc0063000439691ce39c544e6ace0a453000280816c060111a2143e874ec9804367acc0014056230180432724e39c541685ce09a73000282587c0600c01a5300824c0180300814c0180c061b001030080cc01a3300600c01f73006030010c0009009ff3fa7ecfc9f700c7bcf980408610040e30067cc0180300600c01803006030002c0600ce9f5300600f9980300600c01800103b01803006e4c01b5300600c01933000430183c0000f6999300600f5980300600c018007617018035e6a4c0180322600c01803000380182c0600f29bf3c6784de9df0106ecee808066100c0a3ae754e99d136e600e79cd35a0330189c0010e59c938e714e19ab38269cc000a0261f0180346684cf99d336600011973000030181c06038626a4d3c2d3b27531d15a2a98ec622d158ce1284107f08708e0cc6a2644a63716472362f8626a4d3c2d3b27531c9993298ec60ac558ce1284107f0841c834c6a2644a63716251262f7f2704dfc2d3726de1a9b13598ec188c458ce189a934f0b4d099cc72664ca63b12211063384a1642bbf50a213e148490898dc58542982e1284107f0841c834c6a0c41663716130961cc0180301bfcc0180300600c0186c06030183df8600c0180300600c01803006170580c0603809c037fc00df1bd3086f0dd984c6024118bdfe6e8dcefe300600c19b836e62b0180c06277e9aa353bf0d41a7304600c0188c3e030180dee658caef632864f7a992322613060100608c0180300600c0180300600c0180c06030180))))
(.node 320 (.node 256 (.leaf 0x62ec5589b113768e587a1360a0f8118b0e050f69f530060186980300600c01801e03b01806166a4c0180422600c01803000382982c06017fa695faa4d3aafb0549954582a1d638642e5f2bdd7aaf34d6bc577a7554a0e8458cc00a976a8f5d68d545ae90508b52c828190b8701a5ce8c519ae54b2b8c042575c2020701a0d0d917a855beb7514a5704ca056d8260d0b06c305b2b5d6aad3546b4567a5947e0e300280f02166acb592b1d2ba3958aa5d6183604098398050683d60abf41aa041222557a090598d180d15bab5566ac512a9555e84d568341262f001430074cc01d7300600c02a5300603000cc00c939a69552a4d3aaa50549954582a06638642e30074cc01d7300600c02a33006030032c003153a8f4968d545aa30508b52c828190b8181a3aeaa4e9aa74e260155aa14920cb0020c006149a9151ea3532aa105c6f51682e10630300845ea1523a9b45295c1328152e098342c050c141a0f53286506a810488954a82416634600a38a71cc018052e600c01803006001430c0600e29c73006014a980300600c01801802b0180512a1d42a833768a41620d53e0b0118b0b0494da9938e7154fa4553a85cc00300b04b018051a6fd19a8937a8b4041bb4520205d840d0b149a9151ea3532a8b05c6f51682e156305008512a1d42a833768a41620d5020b0118b130913fa7d4f69e5029804ee79cc0022c062b000c3ae754e9a7336e600e7a674e20330189c008131a614be974c01804b677cfb81ec003300063ca8c4f19e14b277c042573ba020181a03028d19fd33e674fb9800047ccc0000c001b0180)
(.node 288 (.leaf 0x45ef8deebc77b295c2f3bf77a178346a16181f7bed7d6b9df4bcb0d8965ed86c320a0c408526f9d47a8d792a841725945a0b840620c02172be57c6f852bbd90d4f7ddf86a04098bc5c512f7542a834ae8a4163bd53e0b0105e0b049c2a8750aa0d12b750588354082c2362c4c2476eed5d4bb357a60156bad3001406034c0161d8b2575ec855cbad756c658684e1a634b00e30087cc0180300600c01803006030058c06010e9f530060186980300600c01802c03b0180752e4cc018055a600c01803001630014c0601bda8548ea6dbaba704ca054b826250b0143043291ce39c56e685ce0a453000288816c0601c4a0f74ae8dc1ba108c895cf84626634a40a71aaedceb8944ae6dccb83722130498b281390c9c938e71505b8f38269cc000a2761f018071283dbfb85706de4232256ea118998d250b1c6abb716e2512b87098e0dbc84c1262c904670aa1d42a8344add41620d53e0b08d8b0b048c0203300824c0180300d9cc0180c004300406e2dbdb6b6b6d2d9db2b636ae080218e20108c01b9300d84c01803009b4c0010c060f002230080cc0209300600c03553006030040c0041afb5d6b6d65abb556a6d45a681820108201a51a6fd19a8937ad44041bb68602085840d0f900b4f3fa7eda69f700cd04f980408068040e696d25a3b45686d059fb1d662058343e070f19eb3b672cdd35b2966a6f51f842116303c08300cccc01b5300600c023d300043001ec0000f69f530060198980300600c0180070f3018035ecbcc018046e600c0180300038001cc060193b25646c858fb1d636c65868121f634780e)
(.leaf 0x8ee9a63ac5d4eb1cc454558e2228198e4a238eb9d53a69ccdb98039e99e3180cc062700928bac0e37c598ab18636a758d6239258c480aa2fa698a31753ac4b1151562388a17639188e526a4547c5f4caa84172758960b8418c0c22a2eb038b71662ac4711c9d62b88e456310c2a300600c0263300600c01803006030180c02121ac438830fcc01805a2ba61c87ac00c9083830097cc0209300600c03553006030084c00421ec3b6b6d661cb5586eb8da6878420e0201a3010d4c0403300600c02d13002130180c007949be751ea35e4a8b05c9651682e151885008512f7542a834ae8a4163bd5020b0105e13091a5c3368f0c570b4185f09d988700d0d81c8285b0ae14c255b709d619803001b86c3041600f6a5130060198980300600c01800720b018049e600c0180300600c01803006010580c0601fac2530060161980300600c00820e60301804e6f4d54a93846a94153c95160a81868190b8eba4b3a69cd2498039ef353880cc019b0020506f0d4ca1977aa041242152a0905860180290ca4738e715dca17382914c000a0916b018083efae0ea35837064313db4b2188f86c0606917be382f055eca570bd04e0885e0d1a8147281efb5f5ae781aff605a597b61b0f4283c020eba4b3a6745fd98039e8acd680cc01e3000446a8cd18a2f7b68ac0d3d944e068f008021c172be57c70252bbd980f015f986a04098e06e39691ce39c544e6ace0bf13000280870c0601e8beb7ce8d5e5bc90c4f6d2c862341b05c1a5ce8c519ae54b2f6c042577b2020d81a0d1a946a31466a252ca2d01095d1480817068342c)))
(.node 384 (.node 352 (.leaf 0x99f33559ccb502a5e64b9b55a2c04c24c0141d4cc7300ea556980300158c0056c014301803aeaa4e9aa74e260155cb54920cb0088c019939c4f5532c63caa5145116548a20623064aa54f2b525bd7952a8c503cf84628064aa061a0eba4b3a69cd519800191e55280cc00a300a23ae92ce9a735466000642354a03300a0c00aa58caf95b2ae22cb515527de78aa44218cc6493b26e4cc97916eec53377966298b8482d1114da9938e71659a4553a85cc00302d113018078326523a9b7770844f49552e278c0a6050c24bb7d532865bbc95138e9d4a89c53128600a43291ce39c5842a5405297300028489ec06010ca4738e715d3a95014a5cc000a4e09b018089b16e57ca788f1144345793e219188e552a22ca6994aa4d3ac570549954582a47639502e95728deabef93ef3c323e979619154a8341b250a8f7da8d545be90508b52c828540b8d81a9632be56cab88b2a45549f79e2a944865019117a857cb24d14a5704ca05ef8260d0b0d4a450683e48b8d41aa041222570e090598d52131f0c8f78b275efbbf0b922ddd85c35290c0a691ae2e4db8170f22c243796ee121484c5312a4ec9b93325e45bbb14cdde4a8a62e1213c9c30080cc027f300600c03673006030010c0269b8b6f91321db4b6790ac063e89208639343a3009ecc0180300600c0180300603009ac060241c818f71fe3e9805e2becc00904d0eb003230119cc047b300600c02f130026b0022c060149a9151f17d32a8b05c9d62582e15630508a54ea3d25c53516a8c1444b8f20a0642e06230eba4b3a69cd2498039f1253880cc00630088)
(.leaf 0xad359d7ad658d6bc6b1a8b546321202ac00a176cad5d6f5e54ae9140f3e118a0192a98468aa2f4e92a9384753c153c95160a984685e0b96cad7a5b53551ad159f08e8f8c2c0280f42aa42a3df6a355174641422d4b20a1782e3606917a857cb3e514a5704ca06788260d0b0d4b67defb5f5ae7a32f2c362597b61b174283102172be57c6f852bbd90d53c5df86a04098bcb4506f0e7bd4b77aa0412421a9209058605b301e0c995beb75ddc2113d2556d89e302998030a8eb2e7fac78433b562a97586300489e376021ac43a63514c01805a34fc3d07ac003100bea86f4ea0a938474fc153c95160a818685f0ba9ed3ba72fbc3d537a6b4ce0d8ba402f8f86ca42a3df6a355174cc1422d4b20a17c2e36068c043586b4c4c0180300b4440080c0603007a5b34be96d2b54ab4694a8b81a2fb002a3d0a117a857cb3e514a5704ca06868260d0b0d4b8506f0e8bd1577aa0412421a0a09058605c029f0d13a2343e86c13a161ba848b4352e0e474a0f0ae7dc25a0a1b9619803001b9700a3a60281d019feb1d40c059faa55618b813090dd809f7096129805861d0c01803001d0dd80c06024bb7d582afdbbc95138e9d5e89c5312860b26f6a1674cc56eae9c132819ce098942c592b95bce556732dd3a9555f2f5568b24e09b005050683e61b8d41aa0412225972090598d57131c6abb716e2512cb9098e0dbc84c1262d58466f6a1671ce16eae9c132819ba098942c052c141a0f986e3506a810488966a82416635604c76f37dd4cc79ba6015685030014014b0c015a6db8b9b335e6a8509a6e86688ac58130ac52))
(.node 416 (.leaf 0x44777d0fa1d8226010db313000501472c06013fc894f7775b39801355e4c0098c025300d64c776d2fc3d300600425376aa1fb00d6c01f23ddd986b75c4b180300ca4400d6c0243007a91ae2e4db8170f22c24379ba2121484c6a129c4a0f6fee15c1b7908c896e484626634943ebab74d91b21ba373ee6dc761a111a84a1e03ae5b4968ed16e4dc767ec7598816250f81c3c71aaedc5b8944ae1c263836f2130498b6711ae2dc3b836fec9dbdb776dc660d468338ec54702dfdcadb96f36dedadb1b221299c462a072d9b15626c4512db161e84d8283e2362c381445ea15f2c9345295c13281b56098342c3534941a0f922e3506a81048896d182416635a44c7c36be88dadb5704ed4da1a12340d4d239332d3b8bb4b35ed1da1b3ee86688ce691319852b3b66eccd97503016cab9b60a3484c243714185b2f300602c8980300600c000e2a0730180b1e94d28a4f73ec3526980300070a40ac060218d8d4a293e84b31104600c0076393330180b16ebd0fa1d9a26002c30d3001519852c0602c4d8784aea582874300158c00cc3714301808b29a6afa934eb564152655160a91d8e630ba2eb038b71662ac4711c9d6ac88e45631882aab6a3ec2c5351760c1444b8f20a18c2e652317fc4f5fb2c63cafb145116548a26523064aaad36057aaf3aa6bc577c7954a3292028c028abfc5bafb5ee38d79aef5d4480c44a2392cc88b29a6afa934eb5d4152655160a91d8e640bab5d738f71fc481805e35b4c00904b323000cae2a3eb7c535175b41444b8f20a1902e062323dd6b3011ec4b180300bc4c0096c02430180)
(.leaf 0x8be9a628c5d4eb95c4545588e228858e46239b8e556db94f28b67c9f9371d8880823080de89b16e57ca788f9344345793e219188e6f2a19eb3b67392d35b2966a9d723842116303c8a300cccc0361300600c0645300043001ec026324c518d313723e45c8711f1388c0f22930da8bac0e2dc598ab11c472758ae239158c6d0a931a614bf904c01804b71cdb381ec003300946bf8fdade3dc76d571ce37c6619880de081a255ca37aafbe4fe370c8fa5e58646f2a0d06c6e38d5b6b6bc66d9db2e316ae080206820109e8beb7ce8d5e5e310c4f6d2c862341b0841ac5f8b715e29c4e35b12de5c4237930da3f360c0333300d84c018030187cc0010c01fb00227fef5711bd1c4387f0ebcbc321a0fcd811189f7bed7d6b9df4bcb0d8965ed86c6c0a0c40851a8c519a894b2d4404257686020841a0d0f99ee1b672cdf0cb2966a9651f842111883c0845ef8deebc77b295c2f3bfc2a178346a1f181f0c8f78b275efbbf0b922f0785c35290c0d464f85d91b21c2ac758de0d61a0487c601e03b09e1168ed1707e0dc1773d9885a303501c3c5caf95f1be14aef64353df77e1a810262f3418be09626c452ba3961f8158283e04178381478ef1703bf977f81701dbdbc2180bcd00a1dabfc5bc037fe38d79bfb7eefa8da4a239acdc8b29a652a934eb7ec152655160a91d8e6e0bafcdf7a72fbefad37be77c60d8d86b370f86c942a3df6a355177c41422d4b20a1b82e3606af7dedbd77a635b29bcea2e068dc480a8f4284ff78d3da796aa6013bc1930008b007cc003185b2f300602f0980300600c000e0a1db0180)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x9af74dd7b21cdb344295c761a3c9f84a2c03b32e6b98ee5e5b8561e99a42b0fc282b30054702dfdcadb96f39a6dadb1b2212958462a070c03a9300600c0180300600c0180c015b018070af7542a8374edd4163bd5020b1c05e13091c0b7d6ff97f2de5b1c0e9f398e07312894366f6a156fadd6eae9c132815b6098942c1b0c0770e61cce04750ee1cd96f2d8e675391f4e0ce2b2d64ac774f6c562a975860d9c0260e6025fe631dc3bb308f61d43a87f0ea782b9f0e671b3a660cbf74ee6f37e6196e3c13826283da62cc3cc72fd40e6115d2e4750ae13091ece4cce39a6ccd71fc3d07e66d9a23e9f0e62b149c0b7d74ae8f2de6d1c0e9dcf8e073128a40a766ebd0fa1d9a26002c30d300150ac52c0600770e6cd6e04750f81f596f348e67b391e8f243291ce39c56e6e3ce0a45300029e416c0601bda859d3315baba704ca0730826250b1e0ae97f98c770eecc23a8750ea1dc3a9e0ae7739a5fb8b1cce065c8ea1c8de72d8e457131cc4a71b3a731cbf74ee1c786611d43c13826763a9bda857cb24dbaba704ca05ef826250b0d4a471aaedc5b8944b2e4263836f2130498b72118770e61cce04770ee1cd96f2d8e677399cc4a702df5bfe5fcb796c703a7cba381cc4a251a9c0b7d6fee172de5b1c0e9dba8e073128942c6f6f8deebc7cbae9c2f3bf77a178946a16180770e61cce04750ee1cd96f2d8e675391cce01dc398733811dc3a07365bcb6399d0e6713832fbe57c6f85d3e5d0d4f7ddf86a70098bc5c70af7542a8374edd4163bd53e0b1c05e0b049afb5d6b7965abb556a795f2881820108208c)
(.node 512 (.leaf 0x23948c8e6872284708a68522845239228b2f2a8bd3a4aa4e11e85054f254582a911a1782e22d48deabef2299ec885197964422cbc341b343beda47545f491424508f429228c282282a8b2f4e52a9384715c153c95160a91c68540b941bc39ef52ddea8104908740824161816d207c33d5e29069e2efc8710acea438d4b63041b41cf52184334090a2144288610a5b4820d0ca96f967ae83843a04903df214480489e8542141bc3922e35dea81049085c382416181484c7defb5f5ae7a32f2c362597b61b220283102172be57c6f852bbd90d53c5df86a04098bd0e7a2f55f3bd7cf6f248967b846448d116171a08b11c7aa4588e67b22c4733d9168b470d1168bef4e28c5d84712c4567d88e2285c6846239e8bd5cfef5f3de7d2259ee11912344591c6822c471ea9162359ec8b11ccf645a3d1a8945949be751f17de4aa105d08e2582e10448308a22c471ea9162399ec8b114cf645a2d14894422ee7f8b71673ec4711d08e2b88e454490c2a782f173cbc7ceb08481675cee408c106261808310c78a4188667520c4333a90683430c106712f0dbfb85ceede4234216ea1189860250b1e0bc57baf1f3ac212059d5de90230418586020c431e29062159d48310ccea41a1d0a81419c6e79716e2610b870999ddbc84c12408904620c431e29062199d483104cea41a0d0481401c2bdd50aa0e10b75058ef54f82c234082c1276f37dd4cc757a6015685030014060b2c015a6de63ccb99e7385096e3d87a0f6592b8acfc98f365d4bb31e86002b4d13003d0acfcc01625fb8b1cce065c8f61c8de7368e457131f84a)
(.leaf 0x78ef1703bf977f81701e8dbc2180bcb40a1db41d13d17a26a49269d61b8921265b3025c74a0f0ae7dc255b61b9619803001b980303a60287cfb853094925090e8600c0124971d10580d1fa25fbcfb9d7a34920740e84b9686e3b60212980300600c0180300600c01803a6030180526f9d47c5f792a2c174238960b8551214229c2bdd50aa0e10b75058ef54082c234084c247a2f573fbd7cf7a9c8967b846448d1161d1a17fbd35faa4e11afb054f254582a1d1a0642e22c471ea9162399ec8b114cf645a7514894417cea55eabcf0caf15df08d5283a1144b002a506f0d60abf77aa041242157a0905860180d1e0bc5cf2f1f3ac212059d75190230418686020c431e29062159d48310ccea41a1d0a814b15bea1566ac610a9555f815568341240b001423948c8e6872684f08a68522845271228b2f293beda4754606d1dd3f08f429223d282682ad0f49691d21d0a4505e28ba322f2682a880a341cf52184334090a2144989810a5b4820d289f33de7ae835033c45b6812142d84c248749aa5be59eb3ce10e81d3b016759201227a4c6e4c71052fc3d300600425376aa1fb0080c01f29ee93a724589b53727c4f34d93a404e0f91683ef560ebd7d370648967b846448f916061a34c91c7aa4589c6972744533d9169b4d265103ae92ce9a737f6600e7bcd4e20330132c0081e0bc582f0573ac21205a460890230418147220da2e88d0f261a4497124a124b20d28391d218c294a293e84b31104600c0076391d3018020c431e2e8f2159d496128d1a41a1d26954910ca4738e715dca17382fc4c000a094ab0180)))
(.node 608 (.node 576 (.leaf 0x291ac4a4561288570a26af2a45128cc6ab542b0d5fd6356eac94418ca2f578c6a70aaa428ac3616aec59d5f55f5ec798d6542a4284828a3bc4f8eb1363cc73299aa75d94c0623129464ff2253dc836ce6004d5793002630094c025abf946afbad75dd792bc570aa15a4a5192d563ae92ce9a73492600e7c498c60330018c056226946d7252354eb72b4510ab146ac53aa952942a3df6c53516fa41444b8f20a1502e3623226c5b28d58623ea929d564a214e4623a8cc6291ac4a4561288520a26af2885128cc6a4542ada8fb0b14d45eaf05112e3c828630baa08cac361758c59d5e510a84798ae5428828a028a2eb038b71662ac4711c9d6ac88e456329c2a7a2fadf3c53796f24316ab8f2188d06c1723356c4f8a31363ceab299aa75494c3623119468bf13e28c4d8f312ca66a9d525305c8c4651a2694628c52354ea928c520a41464651a8d487defb5f5ead7d2f2c36479d561b0c8283153149be751f17de4aa105d1e62582e10188314c89a518a3148d53aa4a314429051a994ea35122694628c52354ea928c520a1146a651a954286b10e98d4530060168ae90f41eb00324030a1ad318834f4c01801004da9b936c0201093ed2b4ef49e870f44da8ed4f2684d100c29f2f21ed396b78f69bb550f9a6f19932424f8206822d48deabef269a6c885197964427cbc341b298e95803a644008026d4774b93ec01e8fcba7fef5711bd1d2f87f0ebcbc321a0fcba11188c01803010d4c0180300600c0180c060300807c33d5e29069e2efc87126d22438d4b6304bb09d1168f0c748e0d0e54259892a304b81c82)
(.leaf 0x29052364ec9290508a11422c450a8d48b158a55ec77aa458b13cf23c46b3d91e55588d116d8fb1c8e11c2c44688d11a23846ac5628b47258caf95b2ae22ca9154589e78aa51529411e291ac764ca7288508a045793e5029150b12a22cc4f94b2c63cc57145116548a2a823150aad8f28c8e68793e4688c3e9228462c4a88e48a50cad7daf5e54be9140f3e118a0542aa4468d93b2763ec7284588b149f23458a85408d460866c5219b148210c20858082104865820d60d863bb618ee1d0580740ee1d03a2c0eeb0398836c578b27482675200581dd90083580c0a6d8639a4db811d05807165b6ee38ac0e65312a4ec9b93325cb03bb14cdde4a8a6803893c9c783265f2c937770844f4957be278c0a6902924bb7d922e35bbc95138e9dc389c5312948f0d0723c866c57be4288448b20842240a48658246e63d863b9c3c8b1d83a8740ec523c2c0eed8bb0f62ec3916410b00e82c058210ec823a1b8e559135ff28b67129aeebc95808231355e89b16ca356188faeca75592a4539188eaf31b24c518d313723e45c8711f5b88c0f22930c49075f63dd6baf26004b154300551355ec025b5aeb1d675eca9154aaf60c48152af3192ccaad75ce3dc7f12060178afb3002412ccac00ca32eb9ad7acf5b8962a955c4b15e4c31300903011ecc0180300600c01803006030096c060149be751f17de4a8b05d1e62582e15188514c5daa3d75c53516ba41444b8f20a0642e1c23356c4f8a31363cec1299aa75494c1c23119465b2b5d6aebf546b4567c79c8e0e300280f5322694628c52354ea928c510a4146a653ab544))
(.node 640 (.leaf 0x9f33de7ae8392b3c45b6812142d93c9c8549aa5be59eb3cdd3e81d3b016759204e09a4c6e2184308668b2144309812825043215269849141bc3986e35dea810490865c824161815cf071b3a731cbf8432e4786611d43c0489e7b3a941bc3986e35dea810490866a8241618160f0506f0d60abf77aa041242157a0905860182c9e0c999d3315ddc2113d2567389e3029964ae9b798f32e679ce1425b8f61e83d964ae2b3e15bce556732e10a9555f2f5568b21227b005097f98c770ee9723d8750ea1fc3a95cf07c3bb338eeccb99c7f0f41f03f87a0fe7c3b8acfc1dc398733811dc3f87365bcda399dce67e129c6ce9cc72fdd3cb91e1984750f04e099ecea1dc3bb338ee1d43e07f0ee1f03b9ecea7a3eb32e6b98ee5c7c0561e99a42b0fc7a3eb005478326671ce17770844f4959ba278c0a6052c24bb7d986e35bbc95138e9e6a89c5312960f09b798f32e679aa1425b8f61e83d960f02b3e267ccd56732e4aa97992e6d568b04f273005098f995d4cc71e86002b0f43003d0acf8c0159e0c999d3315ddc2113d2573089e30299e0ae92edf661b8d6ef2544e3a79722714c4a573c25fe631dc3bb308f61d43a87f0ea782b9f0ee97f98c770ee9723a8750ea1dc3a95cf0773b9c6ce99832fe10b9bcdf9865b8f012278a0f698b30f31cbf92b984574b91d42b93c9c7b3a9c6ce9cc72fdd3cb91e1984750f04e099d4ea1dc3bb338ee1d43e07f0ee1f03b9ecea7a3fa58caf95b2ae22cb5154589e78aa44528cd1e93b26e4cc972c0eec5337796629a00e22d1122694695fb2754c45294508b114a465195562)
(.leaf 0xa8713ea0cb18f34fc51445952288188c5f2ab4ad3bd27a1c3d136a3b4cc9a134402fa7122a432b5f6bd79534cc503cf8462817caa911a16cd2fa5b4ad52ad1a532a6068bec0288f4a023948c8e6872684f08a68522845271228e2f2a8c4fa4b2c63ce85145116548a29123178aa23948c8e6872284708a51922845238bc8e48a90cad7daf5e54d19140f3e118a05e2aa4468a4efb691d5181b4774fc79d0a488f4289a28b4991c2384709c1382784508e11c9b4d27914d0f49691d21d0a4505e4a9a322f268a28a28343beda475468c91424508f429228a282282a92edf67bd4b6ef2544e3a7a922714c4a5b301bda855beb75baba704ca056d826250b18030d073d48610c9e24288512626042a40b6864a08310c78a4188667520c4c34890683430c12e219a2f45e892604c0941242484c21928971d2a5be59eba0e10e812413c4851201227a15262184308668b2144309812825043215269649347e897ef3ec9468d2481d03a12e96490ed80d0744f45e89a9249a7586e2484996cc0941d2a3acb9feb1dd3ced58aa5d618c04e098dd80783265f2cf97770844f495a1a278c0a6902e24bb7da2f455bbc95138e9e8289c53129700ad0744f45e89a1a49a7586e24849a40b8941d281d019feb1e4ac059faa55618b84f270dd80d133ee7dc252484903a18030049250743a601e0c997cb3e5ddc2113d2567889e3029a40b692edf67bd4b6ef2544e3a7d022714c4a5b48341cf52184327890a2144288610a902da190cd073d48610cd02428851262604296d20864a2a5be59eba0e10e812413c4851201227a150a))))
(.node 800 (.node 736 (.node 704 (.leaf 0x5fef4d7ea93846bec153c95160a99468190bab4d815eabcea9af15df08d528ca48283002aad7ace3dd6b2a86004b1543005512d56c025b5aeb1d675eca9154aaf5d448152ab5412cc88b313eafcb18f35d45144595228aa08c642aab8cadadef5e54d6d140f3e118a0642a81868ad359d7ad658d6bc6b1ca954632120a2c0280a46b1291584a2148289564a2144a454290c68b313eafcb18f35645144595228aa08c632a8a46b1291584a215c289abca9144a431aad50ab72b6c2bd7953abc503cf8462818caaa81a2b0d85d63167579442a11e6ac950a20a288a22905235a948290558ae1442ac522b944aa54ab0d5fd6356eac94418d2a7578c6a228aa4a0ac3616aec59d5f55f5ec238d6542a4a0480aa90a8f7db14d45d1905112e3c8285e0ba448cd0efb691d51a3245091479d0a48a68288a28a90a8f7db14d45d3305112e3c8285f0ba448c6f6a15f2cf96eae9c132819e2098942c902daa5be59eba0dd3e812413c4851204e09a15266f6a15f2cf96eae9c13281a1a098942c902e34ad3bd27a1c3d136a3b53c9a1344030a70bc5daa3d75c53516ba41444b8f20a0642e61232a8c4fa4b2c63cd4f145116548a26123178aa5b2b5e96d4d546b4567c79a3e30b00283d28b4ae93d264709b1362704f09e13c404e27d1c23948c8e6872684f08a51922845270bc8e4888b11c7aa4589e69b22c4733d9169f470d116a63a5600e991002009b138d2e4fb01363f4eb4991c2384709c1382784508e11c9b4d27514d0efb691d51a3245091423d0a48a68a08a0aa1ad31a63a54c01801004d89b136c02010138)
(.leaf 0xd0723c866c57be4288448b2cc42240a4865a0866d9d17b44b3130dab6ec92166865a25ccca96f967ae83843a04903df214480489e855b08610c219a2c8510c261b549410c855b2592491b98f618ee70f22c760ea2c83b148f0b43bb6b8eed9b99cb25bbda63f87a164b43b998fc71b3a731cbf74ee1c786611d43c13826b53ab6ced7da3b36c9ed5b77b4c66168b65aa48f41dc3bb338ee1d5b4c7f0ee1f03bad4ea7a3e9e0c997cb24dddc2113d256d589e3029a40d292edf648b8d6ef2544e3a7b462714c4a693c341dafd17b46d5926d9f6849216c9034a50ccb4f98f66e67b47687658f61e85a9a4f0663e2ced9bb3365e4ac05b2ae6d828d24f270dc50d8bb0f62ec3916410b00e82d058210ecb35910ca4738e715b9b8f382fc4c000a791c30180b970cda3c31ce771e17c276621c094360720a87d89853094925090e8600c0124973310580b0f365d4bb31e86002b4d13003d198fcc016344d899f7094921240e8600c012494330e980b0f995d4cc71e86002b0f43003d198f8c015a2cbd3abea4e11d59054f254582aa81a18c2eac361758c59d5e510a8423ab254288a0a90aa2cbd3abea4e11d75054f254582aa81a1902e89a518a3148d53aeca31482b85191946af5235a948d67ad4ae1542ac570aa15caf5212d56291ac4a4561288570a25592a45129150ab31a32eb9ad7acf5b8962a85584b15e4c56b01542905235a948290558ae1442ac522b544aa54ab0d85d63167579442a11e6ac950a20a2a4a2d6bac759d7b2a4552abd8312054aacc64b32aadcadb0af5e54d83140f3e118a0632a99468))
(.node 768 (.leaf 0xd6bac772dff2a455371dfbbea5eaad506b3722cc4f94b2c63cdfb145116548a2a8231b8aadc37df49e87bea4db6fdf12685e1acdc9c48a50cad7daf5e54df1140f3e118a06e2aa4468bdf7b6f5de98d6ca6f3ca981a37120a23d28364ec9d8fb1ca11762c527c8d162ba502e5186e38d644c87c66d9e42ea78fa24820684d0e90ca4738e715dcb8f382fc4c000a274ab018076385dd7b21d46eb5d5e0d61a13868602c03a41d7d8f7766bc98012c550c01544d57b00d686b75e20d3d30060040136a6e4db00d6424fab5eb38f7764aa18012c550c01544b55b00d686b75e98e953006004013626c4db00d6404e3618e6936e04741601c596ee88e2b0399a84a702df5bfb85cb796c703a7b92381cc4a250f8770e61cce04770e81cd96f2d8e67439adce0b8b70ee0dbf2d16f6dddb7198352e16e3b151c0b7f72b6e72ddb7b6b6c6c884ab7380a81c6f6f8deebc7cbae9c2f3bfc2a178946a1f1832fbe57c6f85d3e5d0d4f7ddf86a70098bcd0b6782589b1174f6c587e0560a0f9c05e0e050866c5219b148210c208580b3104865820d68d863bb618ee1d0580740ee2c83a2c0eeb4398836d9a236b4b3691dbb6ee84970835a0e4ccdae39ad2cd72c96ef6de6d9a25bad0e6661488310c78ba3c86675259b57469068359a5524db3b5f68ecd2d1b56dded31985a2cd64923d1bdbe382f0572eba70bd04e0885e251a814721dc39b35b811ddb4c7d65bcd239ac8e67a3c9c0b7f6fadef2de5b095975b984a73381e4706f6a15f2c936eae9c13281b56098942c3534b2fbe57c7025d3e5d80f015f986a70098e06e)
(.leaf 0xafe51b00eedd775e778974c4a5f929466b5d8a4148d93b24a4174284508b1142a3522ed62bf3bae9c916c4b4df77972d365f1ad763e45b63ec7238470b11722344688e11abb58a2d1c89a51b5c948d53adcad148dd251ab146aa5d372eeddc3baf748d6c4a5db73976aa5d26d728eef4e3ac5d8471cc4567d8e222818684a23b4c91c7aa45b73e972744733d9169b5ca65163ae92ce9a737f6600e7bcd8c60330132c0249ebbd57a6f473dbcd0d19ef3e8689945925128b2f4e52a938477ec153c95160a91c686e0ba2ee7f8df1673ec618db08e3588e49449202a712f0dbfb85ceede423421b921189860250f9c6e79716e2610b870999ddbc84c124099c46782f15eebc7ceb08481675c2a408c1061f180836c578b274826752005830790083580c0d420c431e29062199d483104cea41a0d04815c2d9e09626c4610db161f8158283e23408381478ef1703bf9ceb81701dbdbc218205700a1d941bc3922e35dea81049086d182416181a44c712f0dd2ba3ceee842342173e118986029029c6e7973ae2610b9b7339ddc884c12408a04e78ef15e1bc1ceb9dc306757721820506274ab5a948dcbbb4ae154dd25d312974af521ad76291ac764ca72885d0a045793e5029150bb2a0a4148d6a520a41562b851374948ad512a97aac361758c59d5e510a84798ae5428828bd28b70eebd2647312936dce5c89e1726b5da7d1cd8f28c8e68793e5c88c3e9228462eca88e48b72eeddc3baf748d6c4b79773976aa5ea6d78d264708e11cdce4e09e1142384726d789d45343beda47545f491424508f42922bc282282a)))
(.node 864 (.node 832 (.leaf 0x98b30f31cbf503984574b91d42b84c247b3a8770e61cce04770ee1cd96f2d8e677399f4e01dc3b8770ee1dc3f8770ee1fc3b9dcee7c398770e6cd6e04770f81f596f348e67f399e8f21dc3b8770ee1dc3f8770ee1fc3b9dcee7c3bb338eeccb99c7f0f41f03f87a0fe7c3b8acf897f98c770eecc23a8750ea1dc3a9e0ae773b9c6ce9cc72fe10cb91e1984750f012279d4ea6f6a15f2cf96eae9c132819e2098942c352db2fbe57c6f85d3e5d0d53c5df86a70098bd0e1dc398733811dc3b87365bcb6399dce673381e8beb7cf14de5e310c5aae3c862341b0848c7defb5f5ead7d2f2c36479d561b1b028315322fc4f8a31363ce57299aa75494c21231194689a51a57ec9d53934a51422c452919466f5899ee1b67392f0cb2966b1e723842111883d4cc9314634c4dc8f91721ea9c4e2303d4c4c5fa2694628c52354ea928c520a1146a651afd42942a3df6c535177c41444b8f20a1b82e362320fbeb83b14e0dc190c5aae3c8623e1b0188c81efb5f5ead81aff605c79d561b0f4283c530eba4b3a69cdfd98039f1263180cc01e301588a714627c4dd57124466a9d52230f14cac51a1ec3b6b79661cb5586fb0728878420e0208c957b1dea9162c58dc8f11acf6479bd6234459e8bd57cef5f3de312259ee11912344588468c5f8b715e29c4e35b12976c42379317e3f5f1ffbd5c46f4710e1fc3b9ef0c8683f5f0451222c471ea9162359ec8b11ccf645af91a8945a2fbd38a317611e571159f62388a211a1188e67b86d9ce4bc32ca59ac23c8e10845120f22a2ee7f8b71673ec4711d08e2b88e45449b42a)
(.leaf 0xac361758c59d5e510a8423ab254288a0a20aa90a8f7db14d45d1905112e3c8285e0b8d88c7defb5f5eada32f2c36479d561b22028315322694628c52354ea928c520a4146a651a8d488bb9fe2dc59cfb11c47423ab22391512620aa2cbd3abea4e11d75054f254582a471a1902e71b9e5c5b898432e4266776f213049025611941bc3986e35dea810490866a82416181604cd0f49691d21d0a4505e28ba322f2682a8a0a27ccf79eba0d40cf116da04850b613092152622c471ea9162399ec8b11ccf645a751c894588e11c2384709e13c2384708e11c9c4722d1cd32471ea916271a5c9d11ccf645a6d3c9945b4ae93d264709b1362704f09e13c404e2711c2384708e11c2784f08e11c238472711c8e4708310c78a4188667520c4333a90683432052c2184308610c21843086130260432190c834a08310c78ba3c866752584a346906834c255242184308610c21843086130260432190c864a08668bd17a249813025049092130864a2507423948c8e6872284708a68522845239228e2f343beda475468c9142451e7429228a0a228a2d073d48610cd024288510a2184296d2086432a5be59eba0dd3e812413c4851204e09a150a8b2f4eafa93847564153c95160a91c68630ba2ee7f8b71673ec4711d08eac88e4544a9c2a22c471ea9162399ec8b11ccf645a2d1c8945941bc3986e35dea810490865c824161815c4c71b9e5c5b898432e4266776f21304902721188310c78a4188667520c4333a906834320506cbef95f1be174f974354f177e1a9c0262f2d1bda857cb3e5baba704ca0686826250b0d4b8))
(.node 896 (.leaf 0xd264708e11cdce4e09e11c2384726d729d470a4148d93b24a4174284508b1142a4522ed62d8fb1c8e11c2c45c88d11a23846aed628e470a4148d6a520a41562b852374948ae522a974d264708e11cdce4e09e11c2384726d729e4735a948dcbbb4ae154dd25d312974ab521ad762905235a948290558ae144dd2522b944aa5eb70eebd2647312936dce5c89e1726b5da711cd264708e11cdce4e09e1142384726d789e4508610c219a2c8610c261b549410c8659a59241dc3bb338ee1ddb4c7f0ee1f03bac8ee7a3e8866c5219b148210c208580b3104865821968d863bb618ee1d0580740ee2c83a2c0eeb43b88610c219a2c8610c261b549410c8659a61241dc3bb338ee1ddb4c7f0ee1f03bac8ee7a3f8866d9d17b44b3130dab6ec92166865a250cc2184308668b214430986d5250432156c984936b8eed9b99cb25bbda63f87a164b43b998f81dc3bb338ee1d5b4c7f0ee1f03bad4ea7a3f8a4148d93b24a4142284508b1142a4522c562d8fb1c8e11c2c44688d11a23846ac5628e470866c5219b148210c20858082104865821960d863bb618ee1d0580740ee1d03a2c0eeb03b9f7bed7d7ab68cbcb0d91e75586c5d0a0c54ca42a3df6c535174cc1444b8f20a17c2e36232b0d5fd6356eac94418ca2f578c6a20aaa42889a518a3148d53aa4a314829051a9946ad520a4148290520a415c290520ae148a3522ad4889a51b5c948d53adcad1482ac51ab146aa570a4148290520a415c290520ae148a4522ad48d6a52359eb52b8550ab15c2a8572ad484b558a46b1291584a2148289abca2144a431a9150)
(.leaf 0xe16a4948f0c6c8d8cc62764ea6331c432163b8428850fc2513225316c818f98bc68fc7d8de189a934f0b4d099cc74568aa63b12934963385a92523c31332653189d93a98cc70bc5d8ee16c1181f0c8ad154c62764ea6331c8f4763b84a1041fc21c238331a8310598dc593c9d87e10af15df0944c894c5b8470662f1a4d266378428850fc25132253168390698bc68b4598de0e82103f0f40c814c536a6d26270c110863b85a92523c05b23633186f8de98cc710c8584e00a2143f093786ecc5b2063e62f083f1f637871f23e3c118d3193107b0f5987c683c1d85e16c1181f0c604c04c62764ea6331c3b1d63b842bc577c2513225316ae95c98bc68d4698de16a4948f014cc994c61be37a6331c2f176138028850fc24de1bb3168390698bc20b4598ddf6698d2f07300600c320640a60f0180c062b819ea3d3c30f41e73189d93a98cc5034198ee10770edf0244c894c59da3b262f1a0b056238219a333be0f61eb30a600c0182c46030180300600c06fb300600c01803006030180c061b83a0840fc19032053147e8fc989c30442184e0a7c8f8f043e07bcc41ec3d661f080f076177c180300600c0180300600c0180c2e030180e067a8f4f013d079cc61be37a633140d06613801dc3b7c08de1bb316768ec98bc202c1588e02700dff0039c734c21c438661312050261f7d9a634bbe8c018030c670cd983c06030181df2668ccef833065cc298030060b0380c0600a4148d6a520a41562b852374948ad522a974))))))
def size2 : Nat := 1039
def size3 : Nat := 4820
def size4 : Nat := 3307
def size5 : Nat := 2484
def size6 : Nat := 1924
def size7 : Nat := 1808
def size8 : Nat := 1808
def rpop2 : Tree := (.node 288 (.node 128 (.node 64 (.node 32 (.leaf 0x5b16b62d2a52dcc6b98b6318d6b1ac6b56e6b9ef)
(.leaf 0x6314c5b54d635cb6b54e62d8b731cd6adcd5a98d))
(.node 96 (.leaf 0x539ae6ad4f73df05b18b531495ad8c6b16d6b16d)
(.leaf 0x72d8c6b10962d8d631496a9eb6b18c5b1ca635ab)))
(.node 192 (.node 160 (.leaf 0x4a9685a8e7529632a5075918620829684245adca)
(.leaf 0x528c86b509698c54254a5a92b3318c41d28429a5))
(.node 224 (.leaf 0x398e75a5a53a9ac39ce541d8b528ea31908530eb)
(.node 256 (.leaf 0x62949531693a9495a8e71a4ac5ad6b4b1497298c)
(.leaf 0x5adab4a1485a1493a16c51d241a94b5b14c2316d)))))
(.node 416 (.node 352 (.node 320 (.leaf 0x52d0852d4c5b16932d4b62ca64ad8a5ad266318b)
(.leaf 0x628ac621464a9494a0ac59c4b6358d6212b634c8))
(.node 384 (.leaf 0x5ad8b52d856252a4a4ac68d495ad6b124e961d4c)
(.leaf 0x324ac5ad09529aa328ca595445b18b62d894a52c)))
(.node 480 (.node 448 (.leaf 0x11d4b5b1a812929515696ad6b329694290c5ad0c)
(.leaf 0x52969529895252b5a16959d0831d4a5b0c462948))
(.node 512 (.leaf 0x390e7628c9599864ad8c5ad4c5a4ed5b18b51c68)
(.node 544 (.leaf 0x6a52a42d6a2b1ab42108629a84a56e30d2628c0a)
(.leaf 0xa44b1ac12ceb3094a5a9297250d428a712d09))))))
def rpop3 : Tree := (.node 1216 (.node 608 (.node 288 (.node 128 (.node 64 (.node 32 (.leaf 0x5ec192e5cb9f2d6ae172c5cedcb070b56ae52f5cb95cd5eb77cd9fbb)
(.leaf 0x60c17b164f572d5ac5aad74cd62f5cc18315ec973164b1d346ab96b2))
(.node 96 (.leaf 0x70dd4b556bd62e5ebd72f5ec17ad5ebd62e5eb97ae5abd7af5cc1637)
(.leaf 0x5ccd5365eb983158c58af60b992e60c583162b193164a59b356c57ba)))
(.node 192 (.node 160 (.leaf 0x5ac18ae60c1a2f60c58b15ec99305ec182e62c582e68b592f66c9bb3)
(.leaf 0x66bd7b168c5a2d62c583964bd92c62d58b15cb17ae5ec573266b982f))
(.node 224 (.leaf 0x5eb5aaf68c18316cc192d54c17ae64c57b162c982f60bd82d66c58b6)
(.node 256 (.leaf 0x58c16b55ccd92d62bd8b162b572f64c18ae62b58b05cb172e5ac162e)
(.leaf 0x5ec172f60b972f5ec95b05cd18315eb54ab62bd6b362b962f5ccd931)))))
(.node 448 (.node 352 (.node 320 (.leaf 0x60b972e5eb58af5ec16ad5cb98af60bd82e60c18b262bd8af60b972d)
(.leaf 0x60b972f5ec172d60c592f62c983362c192f62c583264bd8b060c572f))
(.node 384 (.leaf 0x60b17366ead53e74fddbb80c593062c183262cd7b164bd93064c58ae)
(.node 416 (.leaf 0x6ac9d3b7cd59bc78cdabe7ee5ebe7ec18b05ec58a966b963878dd82b)
(.leaf 0x66f1bbb7cf9d3666dd9ae5ab16ae68b98336abda2f74bd8b178ad9b3))))
(.node 512 (.node 480 (.leaf 0x6ac9bb25ad19ad54d572d56b56ac5ab173460edcac62d5b2c5ad5b2f)
(.leaf 0x70c58bc68b972d6ac5a3976b5b3566b1a2c5cc9dbc6ae5e3d7ae1a31))
(.node 544 (.leaf 0x62c96ae5cb56ad5cb9a3962eda3578d573b76bd8316ac5a2d56b9db4)
(.node 576 (.leaf 0x68d573068c17b35ab962f60d98355af99ae62dd8306abd8ae6ed1831)
(.leaf 0x68c5a3258e183568b94b85abd6b060bd7ac66c59af62c982e5cb57af))))))
(.node 896 (.node 736 (.node 672 (.node 640 (.leaf 0x5cb17af62c172c58b563264bd8315ac983062bd8315ecd7b578d1d36)
(.leaf 0x6cc18335ab963668cd72c5cb57b46aa97b472d9b2d70e973662bd830))
(.node 704 (.leaf 0x6eb96ad5ec97b058b97af5ec972e64cda3a68d9a3b68d99b366c582e)
(.leaf 0x5ebd72e5cb97305cc17ba66d1a315ec98345eb9db25acda2c5cd9eb3)))
(.node 800 (.node 768 (.leaf 0x6abd7b65cb9b2e58bd63062cda346ac99ac5cb97ad5eb57ae60b172d)
(.leaf 0x6addc2b58d98b75cbdb2f58bd6b162bd6ac64c97ae5ed59b36cd562b))
(.node 832 (.leaf 0x60b98345ebd82b60c59305ccdb336acd92d5abd7b35cd17ae5cb582e)
(.node 864 (.leaf 0x58d9db262bd62f5ec1bb56ed16ac68c1a355cbd82c5cc18af5ac96b0)
(.leaf 0x6ab583360e5a3674ed93864e9b2e5cb993858b59b760b173468d58b1)))))
(.node 1056 (.node 960 (.node 928 (.leaf 0x72b9c3468b9a386ee582d70b96b766c193364bdcba72e1db368c9838)
(.leaf 0x6ee1a2e66cd63370c1d3676d972f78e5b3462adaab60bd8b466c97b5))
(.node 992 (.leaf 0x62b593262c17b064c593160c973868e1bb368cd73662e5c2d68a9c3a)
(.node 1024 (.leaf 0x5cc182f62c583060c98b160c993064bd72e5ebd82e5cbd82e60c1831)
(.leaf 0x68bd83266d19b062d193364d1cba5ea9cb664e5ab360c1d2c64c9730))))
(.node 1120 (.node 1088 (.leaf 0x68c19305ec583160bda3460d59b76abd5b260d58b154d9a2f62c58af)
(.leaf 0x5eb97325ec58b05ec57b05ec18b064b983062d1a3370dd8355cc1ab2))
(.node 1152 (.leaf 0x62c163262bd83060b583466c183060c583062c57b15ec58b15ebd82e)
(.node 1184 (.leaf 0x60c17ae62c18305ec98b162bd7ae5ec993162c982e5cb983062c1932)
(.leaf 0x5ac1dbd76b55355ecdb3670c98af60d19b158b9cb262c57b060b97b0)))))))
(.node 1824 (.node 1504 (.node 1344 (.node 1280 (.node 1248 (.leaf 0x68dd9b370f1d3856c5b3768cd8ae68c5cb264c56ae62c59b464d19b4)
(.leaf 0x62c183366d5b375ecd82b6ad97b060c17b162b99b05ecd9b262cd831))
(.node 1312 (.leaf 0x60d1a3162d192f60c583366b983768d5a2e66bd83564b5a3360c18b4)
(.leaf 0x6cd5c3666b59346ee18346cb1cb564c593060d593362c583060d9834)))
(.node 1408 (.node 1376 (.leaf 0x5ec172f62bd7af5ec173064c992f62c592f5ac593160bd83160c97b4)
(.leaf 0x68c5bb55eb59ae66cd6b058e563562c97af60c17315ebd7b062c1832))
(.node 1440 (.leaf 0x6ccdbb466c972f66d183062d18b05ccd83566d59b466c973472f14b0)
(.node 1472 (.leaf 0x62b9bb56cdd9b858c9c3566c57b160c1a346abd83062c5ab55cc1833)
(.leaf 0x5ebd82e5ab972e58b572f60c572d5eb97ae5ebd7b060c58ae60b97b1)))))
(.node 1664 (.node 1568 (.node 1536 (.leaf 0x5ec183064c9ab05ec57b264cd93268b19b262c56325ab972e5cbd72e)
(.leaf 0x60bd8b36ce5aba60b162c5ee18af60c182f6ac5a2e5ebdc3b72b95ae))
(.node 1600 (.leaf 0x62c983566bd73174e55ae5ec18b268d182f62c5ab066bd9b764c5730)
(.node 1632 (.leaf 0x5eb983066c57b162cd8b062c19af6ce1d3158a9aab5ecd92f60c1831)
(.leaf 0x62c5a3660c1ab46ce56ab5ac59b55ec182e5ebda3660bde3870b562e))))
(.node 1728 (.node 1696 (.leaf 0x64d1ab474e56aa62b97ae64c593260c59b364c97b764cd8b368b9930)
(.leaf 0x64b19b25cd1ab664bd8b268d58305eeda3654b57b36acdaad5ec9830))
(.node 1760 (.leaf 0x6ce1ab360c18b25ebd93262d9b365eb9b3c64c98b56abd7b972b57b1)
(.node 1792 (.leaf 0x64c9b306abdaae70e9d2f6ad98b872e1ab25acd8ad60c97af62cd7ba)
(.leaf 0x60c9cba5abd92f68cdbb66eddbb26ad9c2c60c15b360d592e62d59b1))))))
(.node 2144 (.node 1984 (.node 1888 (.node 1856 (.leaf 0x70d9b385ab97b35ec59b562bd93468d9aae64c983278d1ab466b5931)
(.leaf 0x68b97b870d96b16abd9b060c593066c1c365eb9b2c62c97b160d58ae))
(.node 1920 (.leaf 0x62c18b46ac5ab060bdd3672c16b56abd8b468c193070d5b3960b96b2)
(.node 1952 (.leaf 0x5ab96b462d57ac62d1cb560e19ab5acd8b174d1ab264c193468c1a30)
(.leaf 0x5cc17b46ee593760d17b05abd9305ec983166d573162d1a306cd9bb4))))
(.node 2048 (.node 2016 (.leaf 0x62bda3068bda3468c1a346ab97326ab5a3060b98af60c58af5cc1730)
(.leaf 0x70d183366d583470d9cbb60c5caf72dd6b26abd8b964c58af5ad9c32))
(.node 2080 (.leaf 0x60bd72f5cb97325ec58316eb9e375cd5ab362ddcae66dddb774bd938)
(.node 2112 (.leaf 0x5abd82f60d18af5ec593468d1a3264d1a335ad19345ccd9af5cc592f)
(.leaf 0x5eddcb05ad583162d183068d172f5cd5a3166b982e66cd6b06ab982f)))))
(.node 2304 (.node 2208 (.node 2176 (.leaf 0x72bd72f66c1a386cd593368c5a3468c16ae5ac9a356ebd9b06ee9cb2)
(.leaf 0x5cb98af6ed593162d9a316ad9aaf60e183566cd8b56ad9ab95cbdc3b))
(.node 2240 (.leaf 0x5ec5b356ec573064d1a3264c1cae74e9a305cbddb770c193868c18b1)
(.node 2272 (.leaf 0x5acd7af5cc18325cbd6b574d9b305eb9ab36ac9b3b72d97b96abd6b6)
(.leaf 0x5cb59b268b96b25cd172d5eb96b264c18b468d19b36ad18af5ccd9b1))))
(.node 2368 (.node 2336 (.leaf 0x6ad5aae60cda3262c992d66b19b16ad17b26ac1c2e76d5d2f5ee5c32)
(.leaf 0x6ab97af60d97ae6ad58af60c5a3266d1ab16ae9c3b60d5a305ac1831))
(.node 2400 (.leaf 0x7eddd3f7ec58b164c1bb560e1b3066cd93162cdb3770c9a3362bd72e)
(.node 2432 (.leaf 0x66c562e70d96b95cb1f3874c1cbb7ae99a858b172d58a9eaa54f98b4)
(.leaf 0x3170c992d5eb573062c56bc6addc2f70f5a32))))))))
def rpop4 : Tree := (.node 832 (.node 416 (.node 192 (.node 96 (.node 32 (.leaf 0x5bbd182bf602f5b6de5f2f178bb5e2f1c6bf59389c6b35f2fdc6bf6db71e2d758bc9f6eb)
(.node 64 (.leaf 0x68b5d74e4692d9b8c05f2fd74c25f2f97cbf5f3e97cc07b391a8d75daf982be5faf976ef)
(.leaf 0x612ed76bf5e2f5b2bd5e2ed78b95c2f178f85faf99eb66e30178bf5db09eefa602f57ebd)))
(.node 128 (.leaf 0x5f2fd70ba5e2e172c06030172bf5eaf976c4613a5bede5db0172bf5e3b982be602fd7ec3)
(.node 160 (.leaf 0x5f2e580be5db1178bd5eae178be5d2f17aba5f2ed74be612f9a6bf5fb0182bc6cb097ebc)
(.leaf 0x5f3019cbd5e30578be69b0976c662afda2bb602fd76c35db7582c15e2f96ebc5eae56cb8))))
(.node 288 (.node 224 (.leaf 0x60af984c2662f970c15bb0d7ed86030582b85caed82ba5baf96cba602f182bf5e2fd84b9)
(.node 256 (.leaf 0x602ed7ebb5c2fd76c05faf180bf5f2f180bf5eaf57ebf5f30576ba5fafd7eba5faf174bc)
(.leaf 0x7dbcdf0b0592d160d65835d62aa7d3a9f6eb75c0180ba5c30174b8612f572c460ae982bd)))
(.node 352 (.node 320 (.leaf 0x7c34d5cea6ab19e6f475bb19ef76c365aac77e3d1daed6cb31aad67dbf1c8ff7ebd5faf6)
(.leaf 0x6638188bb6cae56eb65eb457cb95fb41a4bf68ba988ea62b1d90ee772c560b17c34de6d8))
(.node 384 (.leaf 0x5cbf5c0fa6c3e1b6e57cb21bccc703056ac35d3615ebc6bae96eb45cae16ab85ab91b4f9)
(.leaf 0x6436db6c4623919cce6eb757ab95e2e57cb65b2f578be7db65fce17cb21bcc06b2ed74b4)))))
(.node 608 (.node 512 (.node 448 (.leaf 0x682e56cb659aed8cd46fb0592b77ab416cc467b95a6c55d3496cb461ad5c6cd68bd5c2c8)
(.node 480 (.leaf 0x762e972da6d2d19ecf662c562c864321e6ea783c5d8b95aaed82d265addc2c17bb4982bb)
(.leaf 0x64bc19eb772b5174d65d33de0ce5b2c596b75cb61b0b56533d88b4622d18ee679ba5d4eb)))
(.node 544 (.leaf 0x5c3018cbe5badd96d3693c97edc5fadd84bf5eae96eb860afd7abb61af17cbc6a2e1a4b9)
(.node 576 (.leaf 0x5f31178c05dae98abf5fb0174bd602f57abc71b11cebb6e36d9ecb6131986bb61b11b4bd)
(.leaf 0x60b3170ee6839d9edf5fb69a0d3792fdb4c15daf96ebf5e2e17cc2602f574b85b2e570b9))))
(.node 704 (.node 640 (.leaf 0x6f321bacb62b0580c66cb0d76c461b0d76c16036180bc62ae17ebb63ae170bc632fd6ab7)
(.node 672 (.leaf 0x67b5dc0bf5eb016ebf5dafd74b95e3057cc25f2e586bc6fb8984d65d36d9ced5e3719ac8)
(.leaf 0x5eaf578be5eb5974cd73315bcee6437584c461b5d84c35db258ab85f2f16eba60b999aef)))
(.node 768 (.node 736 (.leaf 0x5e2f5beca65369b4bb5dae57ccd66afd76c05eadd74bc5daf180bc5eaf97cba5f2fd76bd)
(.leaf 0x60add84ba602fd7cbf5e2f588c35e2fda4bb63b1186b85fb798abc6234d7ec15db117cb8))
(.node 800 (.leaf 0x622ed7ec05db017cbd6231176c1642dd80e06a2f58cc86ab017cc25dae970c15fb1172bd)
(.leaf 0x5d2ed8ebe5f2f97ac2602f16eba62aed86c15db4186bc63321b2c25e2ed82c25db4178bc))))))
(.node 1248 (.node 1024 (.node 928 (.node 864 (.leaf 0x6db0978ba5db05a4c55db05a4c25daed78be60ae982c35db3d78bb5db0576ba613017abe)
(.node 896 (.leaf 0x60afd94bd5f2f170da6f369ccda7439574c15eaf574c65daf174bb61b4576c1613158abb)
(.leaf 0x5eb41a4b95db4580b95db299ac36430576cc62b057ab561ae186b9612e984b864afd70b8)))
(.node 960 (.leaf 0x5db0174c45e30578c9612ed7cb85eae18ebb5e2f5b6da6db55c0d57137dd6ec5daf1b0d8)
(.node 992 (.leaf 0x642e996bd5fb1592c4612f178d75cafd6ec25d2e974b96b3597cd2692f96abb5fb1994c1)
(.leaf 0x5eaed7cbc5e34d76d35d33d9ebd5c30d7ac760afdacb75eb61aabd6aaf59ace5e2e99ebd))))
(.node 1120 (.node 1056 (.leaf 0x5e2e976c05d2f17ac05c2f178bc5f30170ba5c2fd78bb5fae16cba5d2e17eba5f2ed82bc)
(.node 1088 (.leaf 0x612d978bb5e3097ebf6030582c06cafd7ac060b3d92c35d30984bd61af186be5cb0d7cbe)
(.leaf 0x5dad974b85e2e578c15d2f17ac25f30180bc61b0580b85cafd7cbf5c2f17aba60af978bf)))
(.node 1184 (.node 1152 (.leaf 0x5e2f982bd5d2ed7cba5e2e574b75c2d976c25dae572bd5c2ed7ebd5baed7eb85eaf976ba)
(.leaf 0x602f58ebc5dae974bd5d2e976c15f2f578c05d2e97abf5f2fd76b85daf576bf602e57ebc))
(.node 1216 (.leaf 0x5eae582c160b0574c160afd80be602f57cc05f35d76bf5fb0994cf5d30980c15db0978ba)
(.leaf 0x5faf572be5fb057abe5db0574b65f30186d85fb0180bf5fb5d96c161b017ec66336586bb)))))
(.node 1472 (.node 1344 (.node 1280 (.leaf 0x5f30174be5fb0578bf5dae97cbe5f2e572b75caf57ac05b30576bc6330978c25daf976bb)
(.node 1312 (.leaf 0x5f2f574bc5eaed78c05c2dd7ac05dae57ab85d2f17ab75caed84c55e30d84bf6431178be)
(.leaf 0x65b597cbf61afd8ebb60af96ec05eaed7ebe6230174bc5daf974ba5d3057ab95daf182ba)))
(.node 1408 (.node 1376 (.leaf 0x60b0578bb5cae578bc5d2fd78c25e30d8cbc60aed78be5d30180be5f3517ac15f2f57ec7)
(.leaf 0x5eaf174ba5caf974be5faf57cbc5eaed72bc5d2f57cbb5e2f976be5e2ed82c35db1584c1))
(.node 1440 (.leaf 0x5eb017ebf5daf180b95e2e982c25daf96ec45daf980bb5eaf97ab85fafd7ebd5d2f57cbb)
(.leaf 0x5eaf972be5d2ed7ebb5faf974bc5e30180b9602e17ebb5db0574bd5e30d78c55faf57abd))))
(.node 1568 (.node 1504 (.leaf 0x5d2e980be5daf578bc6030174c15c3057ebc5eae976ba60ae182c15eb3d7cba61af59cbe)
(.node 1536 (.leaf 0x5baf56eb75e2f17abb5eaf976ba5cb0582bd5e2e576be5caf582d15eb0da0bd5f2f570c0)
(.leaf 0x6031976c160af97abf5d3057cba5daed78c0602e17abe5d2e578b85eadd6ec260b1180c1)))
(.node 1632 (.node 1600 (.leaf 0x5db0d80c360aed7ebc6030572c15d3097cc35db0174ba5d3157ab95e2ed80ba5e2cd7ac0)
(.leaf 0x5e2f980bd5fad982c55db097cc05eae982bd5e2fd74ba602e978b95f2fd64c2602e578c0))
(.node 1664 (.leaf 0x5c2c960e8583d998ac75b45eeca66aadfce272bfdf6fb5c2e172be5b3057cbe5d2ed76bc)
(.leaf 0x70bf1d4b4592c1eeb6562d170b458ad968b8)))))))
def rpop5 : Tree := (.node 640 (.node 320 (.node 160 (.node 64 (.node 32 (.leaf 0x790c4d88b0f618dc5bc2fb5eabd57a2f55eae497d2de722e496f2f95f4e497d3c578cdddbc2d96c2b7df5bb1)
(.leaf 0x6d8bf9cc3dd684bddba2fb5e2bb976aef5f2bb578af05eaf917b3d9730d19b62ff5e8bd573afa5eabf5deaf3))
(.node 96 (.leaf 0x5eac2d85af25e8bad782eb5e0ba5742f05e0f7d7d38f7b0ce97bb745f0b99792ee5eef79f22fd5e6f4dc733e)
(.node 128 (.leaf 0x5ccba1702e15d2b8579ae85e6bb977af65fcbd9d5aef5eabc97aaec76cc4d86af35fcc4187b0a5e6bf987af2)
(.leaf 0x5e2bc1782e15c0b81772e15e0bad78aea5c0ba1772e25d0ba9752e25e4bad88ae35d8c4579b715f0bc1782e0))))
(.node 224 (.node 192 (.leaf 0x5f8bdd78af25c6ba9702e25e0ba17aae25c4be57930f5dab8d7730f6cebf5782eb62cb9176af062abcdbcaf7)
(.leaf 0x584fa9d83eb762eae002f15d0bf17aaf25deb9d77ae65e6bad772ed5caba1742e25f2c4d762e45dcba189370))
(.node 256 (.leaf 0x762dbdd93417aeecdb7b70766dc19c3616c4fadf63887f6fb5eabed7acfad6e2de5c0b796c2d86c0b79b0adf)
(.node 288 (.leaf 0x64cf35f33ce6a2c9df33ce618d3d85ae461ad39a830b69eed9933b664edf56f329654ee9dd2df6fcb5d6c2d9)
(.leaf 0x5fed9d782e45c0bad762ec5d4bb573b956bafe9f63e366edf5912fe6d8bbd74aed7c0d2de6be069ab39c834f)))))
(.node 480 (.node 384 (.node 352 (.leaf 0x7c6b9998379636d997f2ec5d8bb5fbb917d0d65f12e65ced79cc3ec7f4f8d99b79668df58fae363cbf5b5ad2)
(.leaf 0x722d1da7bd76eaed196bb4660dd1ba2f95f2df199b366f0de17aaec5f0bb57aae95d4bcd7b2f57d2d69fc394))
(.node 416 (.leaf 0x62cf71a9b145f6d2d782e85dcb957ab176a8e358bb435e0f5da72ee630d25cb3547b8c5d7b34f5d4ba58c2ed)
(.node 448 (.leaf 0x758f1dd73b8774ecd7aae96c2d7574343686cd972ae766cce595bc7760f01e13b35dcba97cb136a0d1578392)
(.leaf 0x5f6d5d74b595eaccde0b435dcea9adaf76b2bb1a1bc1684bb56bb355ccbcdadb5f5d2cd1a1b325d4cd57632a))))
(.node 544 (.node 512 (.leaf 0x634bf57db5f5eabdd7d30b5ecbb59b34865af25d7b166fcbdd762eb5eabb97b2ee5d6ba57b2f45eebd174af8)
(.leaf 0x5deba9772e85e0b897b2f15cabdd7c2f85e2ba17baef5dabcd772f7722cc5d92fc6dcde1a23f6794bd59b2f8))
(.node 576 (.leaf 0x5e0bc57c2f95d4bc987b33782cf1d4b2462cde994b4b75af258937a5debfd7b2f25e4be175af45e6bb1792f3)
(.node 608 (.leaf 0x5f8de1a1bc45f8dbd9fb3872ceddbdbca5e2cc578b335e4c6181b5b5f4c5178af25ecd697dafd5f8c357fb32)
(.leaf 0x5f4bf17caee5f4c41d3b20784cfdbab125eabd178af05f8bd575aec5ecbb175ae15e4bc9792eb716ea598365))))))
(.node 960 (.node 800 (.node 704 (.node 672 (.leaf 0x5d0bb57a2ed5eebcd752e95dcbc177af15e8bb1762ec6ccbed9fbaf66ce41bdbc55d8cb989aec6aabcd7e32f)
(.leaf 0x660d3d7c2f2670be5793126f8c517ab3069eeb578af65f0bc585af25e4c4995b2e5d8bcd993355daba177ae7))
(.node 736 (.leaf 0x5f6cfd78b16702cd9aa2f4634cd9aa3b35e6bcd78af95e4bc587b1562cbd5792f35e4c5d79af05ecc55792f4)
(.node 768 (.leaf 0x71acb58a2f5696cbd7d2f15eedc98c2fa5f0e91c5b1165abe1a42fa5eebd17e30d630bd57b2f05eec6d79af9)
(.leaf 0x664bd9c831669abd17cafa5f2bd98d2f3620c497cafa5f2be18ab2f5f0bd1782fa5debd97a2f15e8c597c317))))
(.node 864 (.node 832 (.leaf 0x6dceb5d536d752e95dfbc15e8bd17e2fc5ecbdd88b345f8c51792f866abe9bc31b5ecbd9993925f2c65a83ab)
(.leaf 0x686bad7533666ec4d982ee5eacb19530e5debc986aef654bd58d2ef64ebc5983115d6bbd91b22656bc9bab6b))
(.node 896 (.leaf 0x5f4c8579b3062ebdd8faf063ebd1922fd6ccdd9b3365746e81b239e734ed5dbaef5dcd81ae2ec686d09792f7)
(.node 928 (.leaf 0x660bad86329648ba192af060cdc573af6612bc5792ea5dcd69af2f1682d09782f15daca9943085d8c8d79b1f)
(.leaf 0x5eaba5792f36aaba1abaed678ced782f464abb1902e7606dc5723616b2bb9abaec678ce9752f367ebe597aec)))))
(.node 1120 (.node 1024 (.node 992 (.leaf 0x5e2bad7a2f35f4bd1792f25d0bdd8caf25e8b9d7b2ea66abd1892f766ebad7b2f45d4ba9782f75eabd97b2f3)
(.leaf 0x5d0be59eaee5fabb97e2ec5d8bd17baf35d4ba9782f65babed7aaf75ccbc56e2ef5cabd1792f65eabb9782e6))
(.node 1056 (.leaf 0x664bdd7aae95e4c59782ec67ebd9722f2660bb17830a74acb998af35cec4d782eb5d2bbd73af95d4cc978313)
(.node 1088 (.leaf 0x5e6b797aaf45d4bb172ae35b8cbd7e2f45cabcd792ec5e2be17aafa5e4bcd7aafc5f6bd97daf65e0bc978baa)
(.leaf 0x5ecbe588aec5c8ec17b2ea670be176b2d684be1722f25d8bad85ae566cbd1d63335dcbfd772fa5d8bb17a2f8))))
(.node 1184 (.node 1152 (.leaf 0x5e2bcd89af45e0bcd792f55d4ba5742e65d0b99792f55d0ba1782f35ccbd17a2fc668bd17b2f45ecbd97e2f7)
(.leaf 0x5eeba17eaf75f4be17b3125e6bd97c30f5ecbd57d2e85eebe979af75debd98d2f3632bc97b2f25eabc579314))
(.node 1216 (.leaf 0x626c2d90b1e640c5d772f273ee6d78b1661abe175aeb62ac359431964cc45752ee5f4be97b2f45eec5d7a314)
(.node 1248 (.leaf 0x5acf599f3437aecd99cac37f4e19c4bfb7d6fad792f65dcbb57a325628c8d85af95debdd772ee646bb1912ec)
(.leaf 0xfcdfc2d85acb89662e05c8b916bae45c0e31682cc726b91712d8)))))))
def rpop6 : Tree := (.node 480 (.node 224 (.node 96 (.node 32 (.leaf 0x5e5bcc18b6c53629b129ba2de05e7af0578cbc55e32f19cd6bd073539ad738bcf5e839ad7a0f2379237a5bd4b9b6d6aeadf62edf)
(.node 64 (.leaf 0x72bb3e5ba0bd4734bde5a02bc56f02f29778ba95d9ae7d794bb05dd2e81786f987b8b9a5a12dd05eaaeed770b8f5e5af0d7baf1d)
(.leaf 0x61d2ec575cc475d82e75892c3f5d82e71726bb45c9aed1754ba95dcaee5f1ee587b833c578ade05e5ae85776bb45d7be39f30f67)))
(.node 160 (.node 128 (.leaf 0x5c5b0a1718c275cdb73578cbba5c02e39720b805c0ae45702bbc5d0af0976cba676bae7577cba55ca3ba98b2c415d8aeb98a4c51)
(.leaf 0x6112e3571cc216ddaeb576cb8b618ae3576cc2f5cdb775792bba5c0ae01700b9e5c0ae81758ba15c92e01720b9e5c12e41756b92))
(.node 192 (.leaf 0x5ccae21768ba55cf2e5d70eb975c32e8d726b9a5caae15720b906152e3171cba66143731758bc95d12e71724b805c12e81720bad)
(.leaf 0x76cb761bb2ed96ecbebdf60e387f5bec5ec2fb17b13449b7adbe7d5ae51748b9a5cd36b1754dad5d5bec1f62b6276f3b7dd87000))))
(.node 352 (.node 288 (.node 256 (.leaf 0x66abe39e86c5d6afb16d7b8c5a6af35818aed5f7743305dd0cc16f9ae91986cc37783bc174adf45c82e69736ed76ec3b61a5cf61)
(.leaf 0x5d8aed578abaf5df2ef1cd0d967f23ea9f24cda6f7b249870dde5de2eb978cf826adbd09f04d5d5c83951abecd47a13e39e86d61))
(.node 320 (.leaf 0x6eab0e176ebbd5db3f79cc0fa36c93e45776bb46cbb9adf54fe47c93345bcecd26f7b241758c8b61bb77575ac396eb2f09750bac)
(.leaf 0x7b6376d972cc16eeb775782bc16f533219a0de56f2aee5782bc45e22edd768bb75dcaf1176efa46c9bf7dcc6f925d9b325bcec89)))
(.node 416 (.node 384 (.leaf 0x62d2fb1a92bc75db2f11768be362fb565ca8c6a68c2f81ed8d555eab1a5a42e646af3dd18c6be76a8aee5776c6d5ea3971a40d56)
(.leaf 0x772bba5dc0bc85dd35c9aecbb3688b4419ecbb85ddb3759c8cca7953af9df0efc7702f1177abe762ab545a32be072e3195ee8d5d))
(.node 448 (.leaf 0x6aeaf0d9daf206882ef5d62d635e635b5788d11790343d778bac67aaec577ed706b62ed19dcd1066aaf259b8bcc664bad5e54eba)
(.leaf 0x5e72f698e2bb06bd2f317acbbc6222f19a26c9678fb115be4bca5dbae85774bb35e5aec172ebbc5e02f2174ab955e4af61acebbb)))))
(.node 736 (.node 608 (.node 544 (.node 512 (.leaf 0x5da2f09760ba25ddaf1976eba95dc2e4178ebb55c6af4175abc95d82e45796bb15cf2f0173cbd872e339dd9cbec6d837e1a30fd9)
(.leaf 0x5dd35c98ccbca5d4b5c57b8bd35deb1197aebc45d92f6d78ec4c788b40d90cc456f5322da30f1f62337a9752bd15ddaf15776bd1))
(.node 576 (.leaf 0x5d52f25784bb15e52ea5752b8a5dfaf3d74eb9772a3b019cada05f5b7e1a2efd35f436bda20cf47323b5dc02fdd5e32f397a0c6d)
(.leaf 0x5d5aee1780ba85d42e71b3ebe66883b299e2e5c700bf6178ac635e0b5a1766bb35f02f2d7aec4d63dbc49a10de16232f31762bc2)))
(.node 672 (.node 640 (.leaf 0x5e030e1beac5b5eeb39da98ec35dd2f017aaba26222eed76ac375d32ed5736b925d12e45738baf5dc2ebd780bab5c92e45744ba9)
(.leaf 0x6752f01882dfe679b5657b2c67679b551d9ebb85e12e897b2bb55ddb13187ebc45dc2f017bec655eaaf099ced515eaae8d9babc9))
(.node 704 (.leaf 0x5f5b3958c4bd46a4b34d7b6bc05d5b78d884bc35e53ad58a4ce55ee34f57b6bbb5d52f0588cc415df2ef5774be1638ae917b2bc9)
(.leaf 0x5dfaeb19bebde6f6b129776bc96782f7d8dad5176133c17aec5d6a2aea9772bde5e1aef5890bbd626af2d772bca5f22f01798bc0))))
(.node 864 (.node 800 (.node 768 (.leaf 0x5ccaef9944c2f5e1af3d8a6bb064e2f01882bb064baee1990c305de2f1195ecab6602e99bdedae7583aadd50ea05e0af4d792bef)
(.leaf 0x6472eed990c3a5e132b1780ca95e432c5772da56f7b695d3ae9874aba3575abbe5cd3415a06bc85e73421734b996653335870cbc))
(.node 832 (.leaf 0x5e832ed73ccbe5ceb0a595ab9264caedd83ede75d9af65896bc95e2aec5750ba3684340d794bb25c9b285894bbb6492eed894bc9)
(.leaf 0x61aaed59babc25d02e8176abcb5e1ae55798bc65d6ae959fecf45cf2f51930bab5c63105bccbab6ce2ea9774cf6679ae51796d00)))
(.node 928 (.node 896 (.leaf 0x669aecd708b995c12eed86cbb9674af25750ba85deaf29740ba05daaf49788b8d5e32f0971cba25e6af397d8bc55c1ae81704bb6)
(.leaf 0x5e72fa17aab845c9aee1704c265db33797a2ba85d42ef579abc15c3aea9744bd45e82fc1790bcd5f1af5978ab835cd2ed1704c25))
(.node 960 (.leaf 0x7f5b441a26b7b7d5bead85ac1c5ce2e71856c1b648b12191cc39619b089730b98618b085936c3f64bb0bd720b905c82e41754bcf)
(.leaf 0xbb45d22ec1748bb25d62ea176aba45d33941730b8872baf817acb965c53d81a58d2f7b0bfa9c6ce39))))))
def rpop7 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x5d8af34988cb1096212c3e1ba9b7725db2baed76caed85db2bb65cd2aeed7348e69575d2eec5ddae695776bcd579acde2dbc62ec16e9ebb95f6fbbab)
(.node 64 (.leaf 0x72e2cff1b9c2ef17326f775a062ed26eb0bb317572e945d60b8fd76eaea35d7ab9017683e697b9ae64da0e37385de4bab5759ae1f5dbcbb41773bcaf)
(.leaf 0x61a0ba4d72730ed5d24b8b587bb0dd5d24b8b1711ae9e5c46ba7974eae9c5d78baf1f2c39727b98cfb176937585d9aba1175f2eb15cbef95df34bdbb)))
(.node 160 (.node 128 (.leaf 0x5c16c19170630635c56dc95769aeac5c00b8797102e005c02b885700aebf5c62bab17332e46770eb8b57542e455c48eea988bb0df5d26b9398843107)
(.leaf 0x60acb83570730556e06b935759ae0b60eab835759b0735c56dd15765aeac5c02b8017002e3e5c02b90174fae415c44b8017102e3e5c04b88174f2e22))
(.node 192 (.leaf 0x5c52b8217322e455c5cb89d703ae275c0cb90d711ae2a5c4ab8157102e2060ccb8317072e9360c8dc917262ecb5c84b9fd7112e005c04b9017102e5d)
(.leaf 0x772edde9bbdbb976ef6fb4df6a395a7f62fb55edebed57b7cd389baab7567d86baa97652ec05d80dd39772374f5dcafb79f6fae6a7754eeaddbdc000))))
(.node 320 (.node 256 (.leaf 0x6816f951ea5318f6b96c63d7ef31906b94d7318c7b5cb7774cc75ddd33256f3ebb51993b32f7794ef2976ab7a05d1cbb01760bb956ef4ee59a8e3dad)
(.node 288 (.leaf 0x5d92bb257822ebb5deabbc5ce136aa7f30faf1f35b3436f26c949882b7805db0bae9782be406b62f525f2035b95d4ce651addb40a7a92f951ea535c3)
(.leaf 0x6472ddbd882aecf5de8bb29fc739b27d62da81f352ef05dc2daadce5bebc7f30f9ad99937836676de4d92432436208ddfd76fb1066ee0bb7975f2ec8)))
(.node 384 (.node 352 (.leaf 0x6ab8f741bb3b2ee65ecddbdbb7aeb55d6ade19986b3156efeddfd759aee25d74bba5750aecd5da8bacd75d2ea17d64da85fc7b9bb7cd6bb819953783)
(.leaf 0x6ad6c57d7bdb53f5dccbb2576c2eb85ee4c5d1aafb98a6336d1917b7bdd06ab6bd818d1347d7354d5b1ef031745ee4d53d7682ec76344bd7dccd3474))
(.node 416 (.leaf 0x75d6ef21de83bb05d88bb89ad4b5d75d7ed02da19b43b5daebb799b2b36c6678f351d79bbeb77e6eec176faec95ef4c579aa7b46d5edee6698cd3de0)
(.leaf 0x5dbad609760b42a7984d0cd768bada6b14bb21ae32eec6816f309a192ed05dc0d0e9769aebd6b9ed685760342b6866cd55778335c5deeccedd713cd4)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x6d38df55a1dbf715e04bd118d62e696bdabc498752eb86844c8b1e3d30bf6f2cbb8d735aea45d3abba575e2e3a5d5abac9772ae5e5c7cbb7178b35be)
(.node 512 (.leaf 0x5cf6bbc9752aead5deebb6d74f2e6c5d5abb81765aead5d44b8ad7722e9e5c5cbc197372edc5d3ab8d17722ea35c9ebb2d727af167334ce49d98af4b)
(.leaf 0x6856ceadcd53b426fccfde57792f025e5cc69173db5dd6336bcb172d35dc5e38c3b176caf1b5d72c3e9e3034026418c2fdbc3321d6856f1e98603786)))
(.node 608 (.node 576 (.leaf 0x5e48bb6587db1fd78c2d02dbbab0c05ddcba7d73e2eea5d78baf5771ae8e5d26b8957652f055cc0b901cc53b176718d9f17a337d56874fd9d7a6b69d)
(.leaf 0x5c44b935710ae665d1abac5746aeb95cb6b889710ae555cb8ba15758aeb95cfcb9f971e367d5e8ed0add94b3a47334df99fb82ef16328bc5dae5ae6c))
(.node 640 (.leaf 0x5d3ac3e9849aedb5d54bda98cd2f3c6722d53d788b3405dc2baa984237c262d8bd119c8b5427612bab575aaf115cd4c3a974eae9f6106b9e974cae46)
(.leaf 0x62aece2d79fb5235e36bab973d2eb661d8c2557502eaf5e98c6a978caee366b2baa984ab7d36752d57d7a2317c6752d549d90aead5d6ab9a978cae9f))))
(.node 800 (.node 736 (.node 704 (.leaf 0x6344d53dd8433a25e7cc599a99ae7a5d5cbc8975b2eaf6148ba7d87daeea5d78bdcd771aeaa5ef4ce2d8c9af376a7ecca978daecc6f40c25975e3aef)
(.leaf 0x5d10c8d5759309d5d10c8b175132e060f8baed761b2916512cc89723378b6d8eeacdd553a927504bbc975daf825d9acd0979137b2614cbaed9d12f46))
(.node 768 (.leaf 0x6514bafd941aec76606b9a5b5b378b6d6cea41d43ba6f74beb99975e2e4367ded059777aee16898b8b1715b307661cc2a9962325f6132bb21779b127)
(.leaf 0x65d0b8c1977ae2f6116ca9592730796ef6baa1782b1175ddcbb41756ae5f5ca8d131a0b2eea64bcc45975c321f5d36c2b9761b2175d36cb818472eb4)))
(.node 864 (.node 832 (.leaf 0x5d6eb925754309f5d4eccfd7352e9f5dcabb3971f2ef15da2ba8572a343b67eeb91d77e324d620adde974c36a55cb6bac19e833f65c6abbc9a1e2ee3)
(.leaf 0x5d5ebbad7662e205db6be1176c2f6b5db0badd71daea260fecca5750ae3a5d62c281757b3575cf4babd7352e9f5de8bb3d7172edc5d9ab8bd76caf7c))
(.node 896 (.leaf 0x60a0b8b9717306f609ec8758563216611ac1fd82f2e2a5c54c1f582eb2336136c8ad83dae205c40b8817102ed95ee8bb5d7162eaa6100baa19a02e7a)
(.leaf 0x17712ede5d9cbb1975f2eef5d7cbb29cc52eb05d38e6757ef2fdc5d28ba21ed635126a4af6b5fd8395872b6fec5a7034e35d56fb0df61b071))))))
def rvec1 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x5d0dbcc9986aec337619bb0c59ba72dd785d27ae8457524ba915d492ea49cc54baba7314b98a97638bab95d5d398a97574f34979a5376c5bb64bb336edaaedfdf756eee5)
(.node 64 (.leaf 0x72db33f0db910babe72fc3dd159fc6ba7f6e642e8c973e8b9fd5d1eae1fd752cba1c5d2b2e20174faf9937b92b97e1a006dc885d5fae7cd7478b83f5d4bae9f574baf2e3)
(.leaf 0x615f2e6e5711cc2fb5cdc2e135862ac2db5cdc2e1317086b9d45c21ae751742cba155d2aae955f2e4e5b77b9233e8d74fedcc85d19ae77574aeba3e5c5fbe5c5f326f703)))
(.node 160 (.node 128 (.leaf 0x5c05b04f17018c13b5c25b71557500b9f25c002e0f97080b8005c00ae1057002ba585c28ae789718cb8867713ae13573bcb8855c223b9a986aac2dd5cdcae239866cc335)
(.leaf 0x608f2e035701cc11d6e09ae2357480b80b60aeae0357480c15b5c25b72557462b9f25c00ae0017000b87e5c00ae2017430b8815c212e0017080b87e5c012e101742eb842))
(.node 192 (.leaf 0x5c24ae0217188b8855c272e11d700eb8475c032e20d7086b84a5c22ae0157080b840609f2e031701cba00609e371517118ba315c412e7617084b8005c012e2017080b8bd)
(.leaf 0x776db7745bba4eedb6ee93eecdf768e6f47f6fbeed5eeaafbb57bab35341bb92ddca7dbdaebf17678bb325d99376d176fcddb55dbfbeea9f756bb0277723bb95dd570000))))
(.node 320 (.node 256 (.leaf 0x6865be6a1eaa0c5ef6b9f317bd7f0cc5f06b9eb5cfd8bded73e776f33185ddbccc716eecaed6998e6cc83777f3bbf976b6ddda5d5c2ecc97666eed96ee8bbb69aa40f74f)
(.node 288 (.leaf 0x5d632ead576eeba975dac2ed41cda6db017f34becfdf34acc6c6edeb247d8786ddd75d72aea5976f0f9846b8abd53df308d7255d6839d11ae4ed0ca7aa7be6a1eaa0d737)
(.leaf 0x6477376d98786bad45dabaead9fcaee6b37d9636bbdf348bb4f5d9836c09cdc8fb3f7f34be6959896dd9d662e376f5921ac90061e13775976d2c3c46edbaebcd75dcbb08)))
(.node 384 (.node 352 (.leaf 0x6a753dce1bac2cb8565cab75d5baeab9ff5cffb76819788cbd46ecab76557424baee5d10aebf573aebac15d682e8497442b9d77d96b6bc1fcb0e6c47cd2aecbd9876dd9d)
(.leaf 0x6a84b14497a10d4ad5d792ead57588ba845e7bb14fda9dae61662e43454d7a5ef7386a74af4418baed184732b35429eeb0c53f5e7bb53357588baa362ebaf43dcc6cd173))
(.node 416 (.leaf 0x75cc3bdcddf06ee905d15aebbdad10d7205d4db3e3da074d0e85d65aeb699a18cd1b66213cce1d750efb677e33ba4175c6baa55e83b1445a99ad1645e97b98d98b8ef758)
(.leaf 0x5d71358e57440d0c7798b340e9757aeb776b24ae8bdadfebb0167c7bcc59a072babc5d903439d75a0ba1c6b88359e17538d0c8681d333b175f8ccfb5d85b3105d70ef338)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x6d2b37bdda084fdcd5d972f1c18bd2b90c6b9eaee8985f0b9fe6826b2171e3d2c2446ee02eab1727eb9f35ce9aeae97530b8b55d0aae889757eb9015c60aea5576acd6ef)
(.node 512 (.leaf 0x5cafaeb2d73e8b9f35d6c2ea7173cab9405cf9aeaa5756eba795d012e259757cb9f65c50aecd97242ba955cfaae29d757cba035c712e9d171c4bb56731b336e9d934bc56)
(.leaf 0x6811337adccacecbb6f8c3f775761cbb2e5e2131765725cd71d62e42f10171dad71c5dda30be9747ebbb35cffb0c61e36ed00d640e30911bb40c83d682f3c7a5848adda0)))
(.node 608 (.node 576 (.leaf 0x5de22e8fd8632c7fd78dc34079bafec2455d63ae79972c0babb5d092ea65757ab9d65cf1ae22174e6bb355c81ae30dcc2cec6866d6368597892def76820bf6ed78b0da57)
(.leaf 0x5c212e3617082b95c5cc4ae8417312ba205c5dae1097082b8e85c7bae66d7420ba205cb52e5a970f8da175e2534089d914cddc731b37c61fb98bb0d62dcaf04dadf6b90f))
(.node 640 (.leaf 0x5ce1b0c618336ba9c5cf02f39d8b8ebc4f66dcb53357742cc945d8c2e78182f8dec46297af17d9b72d4b075feae8117428bba15c9f30be17386b9d560bdae6117386b8c9)
(.leaf 0x6281336ad78a4d4715dd9ae81572bcba15617d30675738cb9f55e37b179d7762bb1a6662ae781833adee566f4b53b578bec54f66f4b5341d85aba045d0a2e4f97762b9d5))))
(.node 800 (.node 736 (.node 704 (.leaf 0x62ebb5335d7f8cdda5e28b1485a922b95e5d02aef09742ab9f560de2e7158632babb5d012f3e17558b9e05e83b36ad8b70bc426a56b31997766baeb6f41306797404ebcb)
(.leaf 0x5cba3212573f0c1b55cba320e173b0cad060ba2e8697454c97164b0b3021710cdda56d7dbaa21d4eee9fa74ed2eb2d7402bd175d76332597784dea460df2e8059bb4bc61))
(.node 768 (.leaf 0x64b12e87992a6ba2e65e4ae325b5b4dda56d6d3a915d468e9b774cbae4057458b8c667a9b3ff57592ba9a68632e1317096cbe265f8b087d9528c8f960ff2e9957588c3c2)
(.leaf 0x65d1ae1419764b84f60f03295591b0c1be6ec2ae89575ccc3a25d642e9e5741ab8f25c73b43199ffabab3647c30e85748ac81b5ccbb07597432c80b5ccbb2b41832cb9fa)))
(.node 864 (.node 832 (.leaf 0x5cfeae33174c8c2045d31b324d727cb9d55d572e9dd7182bacb5d3d2e7c571aed0a567df2e32975aac8d761c037611740adab95c732e8419e28cfbd5c542eb31a14cba9c)
(.leaf 0x5cfaaeaf174eab8835d422f4657502bce85d1f2e7f5715cba5660e23319574aab8ad5d3ab081574e6ccc35caf2e7d5727cb9d55d66ae9e17142ba9d5d3b2e2897504bd09))
(.node 896 (.leaf 0x608c2e139709cc157608bb206583a8c80a60cab05dd826cb84a5c25305d5826ac84760d9b20dd82e6b8405c202e1017080ba825e7cae8f5711eba6660e2ae9919928b95e)
(.leaf 0x17644bb1e5da42ec1975dcbb895d772ec29ce64bae25d5f39d557f0cbf845d632eaa9ee9cd50e6a98bdd3dfdbce6f2737abfb7da99cd4d15dc9bededf6f6c159))))))
def rvec2 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x5cbdaf2fc1853cb0a3961472c27e1ba15b74aa5ccc2b978d73deae7bc5cf7ab9ef5cba3ae80d72e8ce5d1d75a92e80c5d01ae5d1d7406bcc53798a8dd48dba922eb896ecd6bb095f772bbb7f)
(.node 64 (.leaf 0x72ca6cf819b8942e81172daaf72559f232e7926e350b989172d32e6885ce20b83fd73e0ae6c75ce82b840173c83e5f87b8aae5b559f43371285d024b96957383ae07f5cf84b9e417337bcb6d)
(.leaf 0x61280b94ad7087309bd5ca54b823584fbb097d5ca54b82317041ae5665c106b95997360ae6c05ce80b9d01f2dbb96547b8a8cf71973c9371a85cc4ab992173a12e7115c2fef96d9f2fc3dc13)))
(.node 160 (.node 128 (.leaf 0x5c016c11b170063046b5c116dc2d573c9ae5a45c000b81f970402e0005c002b82057000ae7435c122b95d170c32e106770ceb823572b82e1055c108ee3a9853bb097f5ca56b8439851c30a37)
(.leaf 0x6085cb803570073042d6e066b84357389ae00b6095ab80357389b04ab5c116dc4d57311ae5a45c002b800170002e0fe5c002b84017361ae1015c104b800170402e0fe5c004b820173612e082))
(.node 192 (.leaf 0x5c112b802170c22e1055c11cb821d7003ae0875c00cb840d7041ae08a5c10ab801570402e080608dcb803170072e693608d8dc2d170862e6235c204b990d70412e0005c004b840170402e17d)
(.leaf 0x776cedd8e1bb1cbbb676ec72fbbcdf77a39d407f756fbbd5eee4beef57bb94d5069bb7eb76fe7dd56bac4975c92eb885d710dd9a976123766b5d84afbb91f772aecca776fceedfdddc9c0000))))
(.node 320 (.node 256 (.leaf 0x68572f99c1ea87b15db6b7dcc576d7e53315dc6b7dad6fbd8aedb5bee775d4cc0d5dd75330556eae6baf61982bb307777654eeca975ecb75745d4fcbae2175c4bbb656ec70eed99aa1a3ddb5)
(.node 288 (.leaf 0x5d27aba365759e2e89b5d5fababb5cd10b6b2f7f326fb375f31532f776ea6ec8b918685b763e5d2f8ba269759ebe62c6b70af5439f31635ba55d52ce7569add3b42b87aa1cf99c1ea87b5bc7)
(.leaf 0x64506dd7f58685ae95b5d5f8ba369fcb8b99e17d974dac35f314aeaec5d55adacc1cd213ecdd7f326f98a9979b374f765eaedd4dd9161322a561a14dd8f575f7b0d0c6ebfcba669752f2ea98)))
(.node 384 (.node 352 (.leaf 0x6a358f7221ba3db2d0a65a54dd29dba53ae5b95cb72dd3e996c4b2da96e9cedd39d7313ae9525cc8cba5c572b4ae8f55d228b989d73232e5697d976dac39fcb939a027cc54baab1978b374f7)
(.leaf 0x6a3d6c4abd789db512f5d2acba36574742e8685e234c4c31a8d7b977262976d0ed9792dbdc886a356bc8718a6d3441772fe4d47b1ee643130c5e234d45bd747c2e8a7629b4bc86dcbd9343f6))
(.node 416 (.leaf 0x75b2aef729def53b9505cca0ba619ac7cb5ac75d13ecf2e59f7eb421d5d1feba479990fb323e65ce8f3089d6dabbe4d77cdaee541749bae8a95e274c4ab9a8b7b43d75e4b6e5ec98a5d3dcc8)
(.leaf 0x5d2d2d6169731ab41dc797c0cfbf57470bad546b0f4b9951ad432e9a867972f2f819f7e2e8e05d560d087174a3ae6316b54ed63657450341dd67dfacc77d74b0331fe5d2fecb9cdd6ba3cc22)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x6d0aadeb319f82bf7255d3a4bbec18a7e2e2e56b628bb39984dd2e5b0680c8c7fc9e394307616ea74b9fdd71d5ae5e85cacaba055744e2e23e5ccdab9a29742eae2da5c4b4b9f01751135a66)
(.node 512 (.leaf 0x5c7d6ba0d972f4ae5a55d0a6b9f5d72e52e3ac5cb4ab9fd1746dae85d5cc94b87fd742e2e62e5c434ba789718d2e7c05cc5ab8881742e2e64b5c536b9dfd714daea2272f64cd4b9d8fa2ef23)
(.leaf 0x67d8acd63dcbf93b2356f61afdd1574c92e9d25dea4c53717193b5ad462976bbd41715335ad35da10c26f17318aed075cb62c27e9e36333fe463ee4c1d85ba7d31fb36810af1ca183b1374fa)))
(.node 608 (.node 576 (.leaf 0x5da50b98c584fdb1f3378d8ed0015ba5cb07625d064b972d71f62e8165cbc8ba275742dae5ee5cc16b878573bf2e9e15c5b8b8971cbb93b19266a20d9f55778337acc67e08fdc0d7792b6856)
(.leaf 0x5c104b8a057040ae46e5c88ab98957222ae6455c2f6b82097040ae2a15c580b93b57312ae6455c80cb9019707e367d65de0ecfb15d8ea3357072f64dec35fb922e99162938bbbcdad492e2e8))
(.node 640 (.leaf 0x5ca6ac27e98295ae7d75cae4bc3e98a5d2ef2c66a5ad45bd7672b319c5d6f2b95c9827637a59625d8bbd319a96b513275f0ab98257314aece55c754c26e9729aae567609d6b92f9729eae262)
(.leaf 0x6251ecd43d7797b50b35da0eb982971f52e62a61378c14b5729c2e5a75ded8c53e97682aeb7b663fab95c98296b7a9a66b1ad46bd77a63132c66b1ad45c9d7f2ae6095cc52b8ea97682ae567))))
(.node 800 (.node 736 (.node 704 (.leaf 0x629b4d45bdd7c23356e5de5cc4b39a879ae3ea5cc14bb49973152e5a760ad8b94dd84fdae8165cb68bc46d73fbae5725e274cd43d8a4daef0f6a25ecc4f97683aeb1c6f3aec14b972da3af23)
(.leaf 0x5c820c804572d5305655c820c7fc172b5329b0609c8b98bd7327b2395646eacb7e97083374ff6d4a0ea569d49cba70a74d94ba0d972d9af15a5d63acc679769337a1960adcb96cd9ab72ef4e))
(.node 768 (.leaf 0x646ecb98cd91abae65365af6b8625b507b74ff6d41eea35dd45b3a68774c8eb8b29734a2e25f6787acfa017433ae7c568204b82317045b2e9965d70c1c71949a321c560db6b9d61740fb0c31)
(.leaf 0x65c34b8241971cae08f60d3aca2d590c23065b6e97eb9b617430b0bf15d0ccb9e11732aae2ab5c540d04099f402e7fe64388c2fc1738c31fb35c8a6c169972f5b1f935c8a6ca6c182932e5ac)))
(.node 864 (.node 832 (.leaf 0x5cb5eb8995749e306e15d276cc66d71d52e5675cff2b9e09712d2e8695cf0ab98657138340c167c02b898d7420321836175edd2f9734c369ce5c51eb99619ddf33e005c442ba1a9a0612e7c7)
(.leaf 0x5cb4eba05d73c02e1dc5cf1ebc57173c62f0fb5cc60b96bd7113ae91e60cc2cc4f5748eae2265d2bac1b8974adb31fb5c7d4b969d71d52e5675d070b9e0d710d2e7d85cf02b886d73c6af13c))
(.node 896 (.leaf 0x60850b82397047304a76084ec7ec582d231f9260a4ac139d82332e08a5c114c13958232b200f60ac6c7fbd8271ae0805c100b820170402e78d5e238b98bd70f42e93e60cc4ba4f198ce2e3ea)
(.leaf 0x175592eaae5d75cbaa59752f2ec2f5d4bcbaa69ce9c2eab85d4e8e75ed7e532fca45d538ba981eeda354126a8aaf76d5fdd539d3e73a82feeadaa0c3541b5dbf6fbaadf755b04a9))))))
def rvec3 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x5c881bcb6a98445ec21af610d7b084b9b9b02dce805c8fbae43e572e7cb973d5cb9f2e5cf9cb274b97de72c9cb964e974c28b97dd5cbef3964e972fbcf2e8d79747373de5b9ef4ba68b6eacaae9f1df76feeec25)
(.node 64 (.leaf 0x72ba333d1adb84d0b97e272c243dc4d59e9d6b96e36e1b42e45e9720f8b94c95caf0ae07fd72e84b95485cb212e080172dc2f96d57b85ab961219ead6dc2685cbf1ae41ed72b90b80ff5cba1ae5b857240af2ca7)
(.leaf 0x60fdb2e3e057041cc20b35c7c02e04358425ac20335c7c02e043170206b8ffc5c081ae3ff172a84b95415cb20ae5905f2ca8e57477b85a33cfad72dc6dc3685c8bdae512572c86b95e25c17fbe594df2daaf7033)))
(.node 160 (.node 128 (.leaf 0x5c005b0433170018c10cb5c085b705d572dc8b907a5c0002e03f970200b80005c000ae040570002b96445c088ae40297060cb820677073ae04357200cb82055c0823b87a98445ac20355c7c0ae08398435cc21ad)
(.leaf 0x608272e00357001cc104d6e039ae083572bc8b800b608a6ae003572bc8c114b5c085b709d5722f2b907a5c000ae000170000b81fe5c000ae080172a88b82015c0812e000170200b81fe5c0012e040172a86b8102))
(.node 192 (.leaf 0x5c084ae002170608b82055c0872e041d7000eb81075c0032e080d70206b810a5c082ae001570200b8100608672e00317001cb94e4608663705d170418b91795c1012e511170204b80005c0012e080170200b82fd)
(.leaf 0x775c7b750c5ba864eeb8f6ea193eecddf7670e74567f772beece5eedfafbb397bb7f3535f1bb092dd84a7ddc9ae965174d28ba68a5d34537565174f8cdd5955d3e3beedf9f76febae22776123bb095ddbf700000))))
(.node 320 (.node 256 (.leaf 0x682cfbe6111ea58cc50176b54631405d7d62cc50186b545b5aa358a02ed6a8c774a732eb05dd29ccbb016e80cae9ca997606cbb43774e73ba73974e56dd01a5d2302e9a2974d16eeb8d6ea18bbae39a9808f766b)
(.node 288 (.leaf 0x5ced12e7015746c6b9b875d1722e8b11cc934da7d67f2fc3ec931f2e8ecb6b86e7ceb21385858fedd4375cf10ae6e19746c8f97c06b4a0bd4b15f2f80d69815d23c39cb79ad306d059e7a962be6111ea58cd69c3)
(.leaf 0x64210374ed9858feb9de05d171ae7019fcb6ce641a7d904b69e51f2e8cba2c35d122369f5dcc9b6fb24c7f2fc3e5d1d96c6edcf1d65b3c373e759093ec84626163f3750d974ea2c2c806e9dbae797d744dcba2e8)))
(.node 384 (.node 352 (.leaf 0x6a0513dc4a1b9c42cb0196582cb739f5b9cfab909f5c84fb73c8196230cb1586e77eb73bf5724acb9cfe5c94aae74f571ffeb9c415ce402e49597252ab8fff7d905369e55fcb6ee645b7cba3ae890d96beedcf1d)
(.leaf 0x6a090b115b977898d3fa55ce812e701573828b9b145de05b118ada814ae5a76625a63425f57822ef71286a050af026189716d0a3e72dbb350489ee350c462b5de05b5009573888b9b93625c5af025dcb5ecd09fd))
(.node 416 (.leaf 0x759b53bd8b5decdaee2d05c94fae78adabfb0d65385cdc5b3bccd9ecc4d01d85ce25ae72299848ccc285659253cb871d6754ef73077bb83b8b4173986b9b955de25b115b5a804ad09be5e08bb96bd989696f71a8)
(.leaf 0x5cef7357a65724c8d0157796cd33d9897381aeb2e96af6cae4a8dac96eb9e6d67799bcb6699ecc2b9c0c5d18034075d73b58b92606b27c357e6173718d015867b3133071973a18cc2055cea5b2c925d6652f2e1c)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x6cedfb7a2259ecd4fdc555ceff2ee1218979ab88506b323aebce984160b908667fa3b1eac9e35b6c19546e7d02e5ee17159eb91d75c7fdae5fd973710b87095c9daae4fc9732aeb88455c3a2ae5d0573d3cd6477)
(.node 512 (.leaf 0x5c5a7ae60dd723b0b907b5cc3a2e5de172332b8ad05c83dae5ed57380eb9b095c9b92e1a29732acb93365c362ae78797118ab97415c99aae1b2d732acb93735c3e32e5b0170f8cb9e9e72d7b333f89d8d72bb642)
(.leaf 0x67af533428dcb6ecec73a6f4853f725573afcb9dfe5dbc5312e35711a4d65c7625a62ede2170fa2d65c65d7be3082c97230ebaf7b5c843b084c1e3432cfe4763cd9306551b9e40c7a3367fc43c6b6d832aadcf20)))
(.node 608 (.node 576 (.leaf 0x5d7de2e461d84262c793378d0d33fa21b9d3ec19555cc19ae4669716a0b97f75c87d2e6e25732aab92b65c979ae193172d7eb9e1d5c423ae1d1dcb4ecec5f7667d23672fd76c0ade88967b34bf704d76c88d9dc0)
(.leaf 0x5c0812e1e3170202b8e045c604ae495171812b92945c17dae040970202b87cc5c405ae3c0d724a8b92945c5c52e2e29703f8d9cc05db0333d7a9d8cf2cd06472d7b37a429fb8a8b9d7d62586aedb2daca8ab8853))
(.node 640 (.leaf 0x5c7c5b084c182496b97785c8042eef2d89696bb66b667f0b5009575e72cc52c5d5ba2e402182398de796622f5aedaad99fc2d3fa875e8aae4861724b0baf395c5673082c171f16b8ffd608e5ae3a9171f46b874d)
(.leaf 0x62297333e8d76cdcd3ea95d7bdae48657169cb92596105930493571f1cb907d5db75b12f2d75ef2bab76662f6ae40218249ade81766850b5029576d56c466b66850b500a1d7baab92185c92c2e2b3975ef2b8ffd))))
(.node 800 (.node 736 (.node 704 (.leaf 0x625c5b50095d7a28cd0625db36b116b5a7e52b8b4e5c90caebee9724b2b907d609662e3e3584262b97f75c8452ef03172f70b90085de25b33e8d89618bb62e69fd2b311b975ef6baab76f34a30493972114ebc53)
(.leaf 0x5c5ca31f88572100c12c55c5ca31f78172000ca370608e22e49797253cc88a964434b2c5417040cdcf256d1c63a8e3dd469ce9a2a74cd52e60dd72112bbc8b5d55c3314b975f74de716609672e42259a0c4bb6ad))
(.node 768 (.leaf 0x644352e498991056b92a265828ae0c25b4616dcf256d185ba8a31d4496e992774c53ae2055727f8b874a6771bb3d595732c2b974667e892e043170216cb7bc65bfdb0633d944e8c801760c272e59a573000c283a)
(.leaf 0x65b5eae044196df8b810f60be83285d58ff2cc174e6e752ae55a573104c27ba5ccb02e5b15726fab87d65c3e5b3f4499eacab97bf6400b309ee572bd2c7d635c60bb04d1972202c7d235c60bb28dc18248cb9082)))
(.node 864 (.node 832 (.leaf 0x5c842ae1d41748d8c18545d235b314ad7159cb8ffd5cbdd2e5b0d70e8ab99635cb632e4c0570eb6cfc9167a332e1d3973082c7f956139c373a91729d2da28a5c3cd2e4e019da70cf4655c3662e65919f924b9748)
(.leaf 0x5c83eae5fe172d82b86475cb682ef23572d9abbbcc5c8c32e421570da4ba42e60baa3311b57485ab86d15d256b0615574956cc5eb5c5a72e41f57159cb8ffd5cc1cae5b1170d8ab97795cb612e1b1972d9cbbc4d))
(.node 896 (.leaf 0x608242e04397021cc114760823b1f58582688c7d2260922b0471d8218cb810a5c0853047158218ac7e1f60961b1f77d82386b81005c0802e040170200b96ce5de06ae461570ca6ba46e60baaae91b198a58b8b4e)
(.leaf 0x174604ba2fe5d3682e8b99744dcba7d15d1372e8ba9ce538ba4ba5d21b39cc7d7d62cbeb145d24f2e9089eecd4d4bc26a622bdd9adfddc8e745473a2bbfbb95a9af4d4d7d5d849beee4df7726c1149))))))
def rvec4 : Tree := (.node 448 (.node 224 (.node 96 (.node 32 (.leaf 0x5c630af2c241839f8b072f160e5e2c1c7c1b9541b72c825c66f2b8c5ed722e0ae45c05c8b82b91705cad25ae470172b494e5692d73d4d2e47005c8e02e5692d72380bcb2737964e8dcb9edb973e2e7b916e8a46b9f835f7612bba7c7)
(.node 64 (.leaf 0x72acaecf1749b82742e470572b0b2f709d59e3692e45066e0dd0b8c9f17183f2e40cc5c8608b80ffd722e2ae41cb5c878ab81001722823e58487b82eae561659e3e93704e85c8e0cb8c1f572165ae01ff5c8b8cb91411719c3bcae8d)
(.leaf 0x60ddf0b8ba0d702073070f55c5d04b80835838f7b06ff55c5d04b8083170101ae2f7e5c0406b8bdf9720e2ae41c45c8788b90f11f2ba3b956587b82e8cf1349722833706e85c64fab8ff31721e32e43055c0bfef95d19f2c243dc073)))
(.node 160 (.node 128 (.leaf 0x5c0016c106317000630418b5c0416dc0bd572283ae307c5c0000b807f9701002e00005c0002b8080570000ae43c75c0422b8be31703032e04067703ceb80835717c42e04055c0408ee0fa9839f7b06ff75c5d06b81039839783072ef)
(.leaf 0x60811cb800357000730408d6e01e6b8103572183ae000b60851ab8003572183b0428b5c0416dc13d57193dae307c5c0002b80001700002e03fe5c0002b81001720e3ae04015c0404b80001701002e03fe5c0004b80801720e32e0202))
(.node 192 (.leaf 0x5c0412b80021703022e04055c041cb8081d70003ae02075c000cb8100d70101ae020a5c040ab80015701002e020060831cb80031700072e4107608318dc0bd1702062e327b5c0804b8ff1d701012e00005c0004b81001701002e05fd)
(.leaf 0x774a1edcfe91b9fd2bba50f6e7f4afba82df750639c6bc7f76fefba835eec24beea0d7bb094d48aa9ba7c6b74f8e7ddbf6b9e66973dcd2e7b905cf720dd148973f063745235cfc1afbb091f7612ae9a2a774f8cee9f1ddd849c00000))))
(.node 320 (.node 256 (.leaf 0x67ff12f970e1ea2afb1273b6b2e04c49ced7c7c331273c6b2e02d65c0d8939db597027739f4cb5215dce7d32d5056e5f76b9f34196a83b2d587773bf4ee77e973e68b72fbc5cee4cb9ee4173dc8bba50d6e7f48ee9439a8d4e3dd595)
(.node 288 (.leaf 0x5cb9a2b95c25736c42e560b5cd912b9b125cc341b68d257f2daafb158df2c9d32c4bb6e5d7ec7efd184c09b73faa5cbba0b95829736c4be5b346b259af51579f2d9a35934d5cee7ce6fab9ac9a7b3ff887a8abcf970e1ea2afb593cf)
(.leaf 0x63f4e6dcfaa584c09ae5d4f5cd910b95c29fcb29b985837d89c0da328df2c9cae6c485cd692da3499cc3823ec5637f2daaf964e9961dd372dbf658876dcbafd8fdb931faf5613024dcfea573e8bb098146e7d54b979397370f2e6f18)))
(.node 384 (.node 352 (.leaf 0x69e1c8f709a1b95e1b2b24665658cdcb1fdb963fae30c15c6182dcb70995a22b2b4c56e5afedcb5fd71b61ae59025c6e84b96605717c0ae57855cb008b8db0d71ba12e2f817d89c2da3291fcb2a3986047cb274b9ad219619d372dbf)
(.leaf 0x69e3c6c413ed76bf7b4eee75cb20cb95c2572b8c2e55185daedcc419e1a7873b95f62622bded057397749dbdc26869e1c6bba0f188b3734174f72c2c4d3c791ee1b43106785daedcd3bf9d72bc42e5617622cdcbba0edcb0313416ce))
(.node 416 (.leaf 0x7588caef5349deaa93b85d05c6e98b97769ab986b583035cac1ecece659e4e4b3f0415caf1eb9603997babb2f7d6656898f2c609d6272bbd6d577aeaaee174172c43ae56195dafdcc413e9a77f3b4164f5dd276e5818988af73dc368)
(.leaf 0x5cbabad5c23971b68b3ef40796100cf272572b88bac3646ae21cb8dd41ac1012e5e5c676732f2c2019e4e42e57105cde60cfc10172e6dae36cd6b0506d5ca3572b0833ef41679392cbd95d72c8832f6d65cb31ecad12dd61f23cb182)))))
(.node 672 (.node 544 (.node 480 (.leaf 0x6cd7eede6ef19e4e8bf70b55cb604bb350188b782e18516b0d78bac319838792e308867edd8c76ab9e3310305a656e5d84b91aed70ffdae35c45c5efab91ce572b062e15ca5c781ab8f22972642ae18465c2c8cb9171172e21358182)
(.node 512 (.leaf 0x5c41f6b91ee971ae2ae307d5c906eb918ed71aa32e1ffc5c60fab91ae172b85ae550d5c7714b8532d726422e3b0e5c2a8cb96d0970ca32e45c45c761ab85531726422e3b8b5c2e8eb9130d70ba3ae5c4272c0c4ccc8b9d8c2b2ec68f)
(.leaf 0x6791a2cccebdcb0b13b19576f397afdc4d572d012e5b025d9784c459c170ca9b585bc622bdebb2f0170ba93585bb5d6290c1c3d171944aeb1475c6112c1c7c9e324f33f4ec63b15cc16995b96e131d9af67eedaf1988182d33372dc2)))
(.node 608 (.node 576 (.leaf 0x5d6390b8ca25838f9b1d7af78c93ecfd5b5b9660b05a665c8f6cb8d51d7107e2e473a5c62f8b9583572641ae3a0e5c7516b85135722612e5b415c3090b85921cafb13b16d4666360d9a7dd76309379bbc6793a0fdc0cd76348b66bf8)
(.leaf 0x5c0404b85b3570100ae2b865c44eab8db057113aae37415c0bf6b8080970100ae174d5c2f98b8b61571b60ae37415c42ecb885d9701fe3669f85d8c26cf2345d8beb33333072c0c4de72f5fb85a2e5a01622ae0bb290dac25d2e1854))
(.node 640 (.leaf 0x5c5d1ac1c7c982245ae463b5c5f14bb5bb988af72ec6f866645ad3bf9d75862b3124c5d4d2ab8be29821c63799c9620bf0bb1de199916b4eeea75e46ab8d91571b62aeb0c55c3ff4c1c3c971746ae2f7f608716b8b31971762ae164e)
(.leaf 0x6208f6ccc6bd7637db4eceb5d628eb8d9197107d2e36c660e1e8c11235717482e307f5d8ff0c45bb9758a2aea69766279ab8be2982246b79aca66675ad3c39d763bc3106f866675ad3bfa9d79daae36455c6d8ab87fe9758a2ae2f7f))))
(.node 800 (.node 736 (.node 704 (.leaf 0x622cdcd3bf9dd791a33332e5d8df4c415e9a76f5ae20fa5c6c8cbac71971b632e307f608b18b8ba3d838f9ae473a5c6118bb5dbd7235dae2f8a5dafdcccc6bd88ab7aec67b69ddcecc4339758a3aea5186f2f8ec11239718463af0b3)
(.leaf 0x5c4300c7d105718413045855c4300c7cf01717c13286f0608708b8db2d71ba5b213b564266acac94970203372dc76cf9b4ea2831d44c5ba646a74c6d4b91ee971845aed86e5d4a32cc4939758e33798c9608b1cb8c22d999972ec77a))
(.node 768 (.leaf 0x64266cb8db3d9095bae374f6560a6b81825b3decb72dc76cf7b2ea2025d43c43a626774c2ceb85f5971e4a2e164b67633acf1f3172647ae45c967bdf4b8083170105b2d7e165b0c0c165819427a31eaa960b0beb91031723a1b087cd)
(.leaf 0x65abc4b8084196b30ae020f60aec2ca0bd58f4d430565f6e598eb9083172422b086cd5c991cb9132171dcaae17575c2e98cf7be99e3e62e46c263d550c21b317218631f2c35c4506c11a19718c1b1f2435c4506ca1bc1822432e3084)))
(.node 864 (.node 832 (.leaf 0x5c610eb85945748663058655d2196cc492d70ffd2e2f7f5c8d7ab9131970b232e4c915c8992b8ea6570b2e33ddf9678b9ab8593d723e231e9a7610b96dcb31972086367ad85c2db6b8ee619d7cf33c5cc5c2a9ab932499eefd2e45cb)
(.leaf 0x5c60feb91ced722622e14485c89a6bb61c1722682ed6ef5c6510b8c21d70aa9ae904e60accacc433574826ae15525d229ac16199748a5b313cb5c41f4b8c1fd70ffd2e2f7f5c8f78b9131d70aa32e463c5c898ab8551d72268aed7f0))
(.node 896 (.leaf 0x608110b808397010730428760810ec7cb058234231f24260890ac10e1d820c32e020a5c0414c10e15820c2b1f43f608b06c7cefd821c1ae02005c0400b80801701002e44d15daee0b8ca1d70a2a2e90ce60acccba4331989262e20fa)
(.leaf 0x1737992e6f2e5cf82cb9bc597370f2e7e175cdc3cb9bc69cdf162e77c05ced78e6fcbd7c7c32f8f845cef48b9daa1eeaca351a1a6a363af75655fddbf39c6ba738d7afeedfda91543522ab5d3e36fbb7edf76fdb04289))))))
def nuSym : Nat := 385
def uSym : Nat := 384
def nuList : List Nat := [169, 743, 541, 435, 385, 385]
def sigList : List (List Nat) := [[4762, 770, 771, 4763], [3271, 557, 558, 3272], [2451, 451, 452, 2452], [1893, 399, 400, 1894], [1779, 399, 400, 1780], [1779, 399, 400, 1780]]
def uniList : List Nat := [15, 168, 742, 540, 434, 384, 384]

/-! ### Layout constants -/
def segA (L : Nat) : Nat :=
  match L with
  | 2 => 168 | 3 => 742 | 4 => 540 | 5 => 434 | 6 => 384 | _ => 384
def segB (L : Nat) : Nat :=
  match L with
  | 2 => 216 | 3 => 770 | 4 => 557 | 5 => 451 | 6 => 399 | _ => 399
def segC (L : Nat) : Nat :=
  match L with
  | 2 => 978 | 3 => 4762 | 4 => 3271 | 5 => 2451 | 6 => 1893 | _ => 1779
def wCh (L : Nat) : Nat :=
  match L with
  | 2 => 4 | 3 => 8 | 4 => 10 | 5 => 10 | 6 => 9 | 7 => 9 | _ => 9
def wRef (L : Nat) : Nat :=
  match L with
  | 2 => 4 | 3 => 11 | 4 => 13 | 5 => 12 | 6 => 12 | 7 => 11 | _ => 11
def rowW (L : Nat) : Nat :=
  match L with
  | 2 => 20 | 3 => 142 | 4 => 170 | 5 => 160 | 6 => 156 | 7 => 146 | _ => 146
def wPop (L : Nat) : Nat :=
  match L with
  | 2 => 5 | 3 => 7 | 4 => 9 | 5 => 11 | 6 => 13 | _ => 15
def wVec (L : Nat) : Nat :=
  match L with
  | 1 => 17 | 2 => 19 | 3 => 21 | _ => 23

end C493

/- Generated by gen.py.  Decoder for the orbit-compressed tables. -/

namespace C493

def tbl (L : Nat) : Tree :=
  match L with
  | 2 => rtbl2 | 3 => rtbl3 | 4 => rtbl4 | 5 => rtbl5 | 6 => rtbl6 | 7 => rtbl7 | _ => rtbl8

/-- Transpose of a symbol of layer `L` (a layer-1 symbol is the 2x2 bit block itself;
layers `>= 8` share the numbering of layer 7). -/
def transp (L x : Nat) : Nat :=
  match L with
  | 1 => (x &&& 9) ||| ((x &&& 2) <<< 1) ||| ((x &&& 4) >>> 1)
  | L =>
    bif Nat.blt x (segA L) then x ^^^ 1
    else bif Nat.blt x (segB L) then x
    else bif Nat.blt x (segC L) then ((x - segB L) ^^^ 1) + segB L
    else x

/-- Row of the orbit representative of symbol `s`. -/
def repIx (L s : Nat) : Nat :=
  bif Nat.blt s (segA L) then s / 2
  else bif Nat.blt s (segB L) then segA L / 2 + (s - segA L)
  else bif Nat.blt s (segC L) then segA L / 2 + (segB L - segA L) + (s - segB L) / 2
  else segA L / 2 + (segB L - segA L) + (segC L - segB L) / 2 + (s - segC L)

/-- Is `s` the transposed member of its orbit? -/
def flipped (L s : Nat) : Bool :=
  bif Nat.blt s (segA L) then Nat.beq (s % 2) 1
  else bif Nat.blt s (segB L) then false
  else bif Nat.blt s (segC L) then Nat.beq ((s - segB L) % 2) 1
  else false

/-- Field `f` of representative row `i`.  Rows hold four child columns, then wider references. -/
def raw (L i f : Nat) : Nat :=
  let c := (0xdcba39287615043210 >>> (4 * f)) % 16
  let row := (tbl L).entry (rowW L) i
  bif Nat.blt c 4 then (row >>> (c * wCh L)) % 2 ^ wCh L
  else (row >>> (4 * wCh L + (c - 4) * wRef L)) % 2 ^ wRef L

/-- Field `f` of symbol `s` of layer `L`: `0..3` children, `4` result, `5..13` tau, `14..17` rho. -/
def field (L s f : Nat) : Nat :=
  bif flipped L s then
    transp (L-1) (raw L (repIx L s) ((0x22f839aa3b1265a0a418440 >>> (5 * f)) % 32))
  else raw L (repIx L s) f

def popTbl (L : Nat) : Tree :=
  match L with
  | 2 => rpop2 | 3 => rpop3 | 4 => rpop4 | 5 => rpop5 | 6 => rpop6 | _ => rpop7

def popEntry (L s : Nat) : Nat := (popTbl L).entry (wPop L) (repIx L s) % 2 ^ wPop L

def vecEntry (t : Tree) (i s : Nat) : Nat := t.entry (wVec i) (repIx 7 s) % 2 ^ wVec i

/-- Population of symbol `s` at level `7 + i`; the case `i = 5` is the recurrence. -/
def vecV (i s : Nat) : Nat :=
  match i with
  | 0 => popEntry 7 s
  | 1 => vecEntry rvec1 1 s
  | 2 => vecEntry rvec2 2 s
  | 3 => vecEntry rvec3 3 s
  | 4 => vecEntry rvec4 4 s
  | _ => 10 * vecEntry rvec4 4 s + 50 * vecEntry rvec2 2 s
         - 35 * vecEntry rvec3 3 s - 24 * vecEntry rvec1 1 s

end C493

/-!
Definitions and the finite table checks of the Rule 493 certificate (kernel).  No Mathlib.

`q L s` is the block of side `2^L` named by symbol `s`; levels `L ≥ 8` all use one table
(`tbl8`), which is the scale-invariant dependency graph.
-/
namespace C493
open HL HL.Quad

def size (L : Nat) : Nat :=
  match L with
  | 0 => 2 | 1 => 16
  | 2 => size2 | 3 => size3 | 4 => size4 | 5 => size5 | 6 => size6 | 7 => size7 | _ => size8

def ch (L s j : Nat) : Nat := field L s j
def res (L s : Nat) : Nat := field L s 4
def tau (L s i : Nat) : Nat := field L s (5 + i)
def rho (L s i : Nat) : Nat := field L s (14 + i)

def bit (s i : Nat) : Bool := s.testBit i

/-- The denotation of a symbol (this is `lambda_L`). -/
def q : (L : Nat) → Nat → Quad L
  | 0, s => leaf (s % 2 == 1)
  | 1, s => node (leaf (bit s 0)) (leaf (bit s 1)) (leaf (bit s 2)) (leaf (bit s 3))
  | L + 2, s => node (q (L+1) (ch (L+2) s 0)) (q (L+1) (ch (L+2) s 1))
                     (q (L+1) (ch (L+2) s 2)) (q (L+1) (ch (L+2) s 3))

theorem q_node (L s : Nat) :
    q (L+2) s = node (q (L+1) (ch (L+2) s 0)) (q (L+1) (ch (L+2) s 1))
                     (q (L+1) (ch (L+2) s 2)) (q (L+1) (ch (L+2) s 3)) := rfl

/-! ### Exhaustive checking over a range -/

def allR (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | d + 1, a => allR p d a && allR p d (a + 2 ^ d)

theorem allR_spec (p : Nat → Bool) : ∀ d a i, allR p d a = true → a ≤ i → i < a + 2 ^ d → p i = true := by
  intro d
  induction d with
  | zero =>
    intro a i h h1 h2
    have : i = a := by simp at h2; omega
    subst this; exact h
  | succ d ih =>
    intro a i h h1 h2
    simp only [allR, Bool.and_eq_true] at h
    have hp : 2 ^ (d+1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases c : i < a + 2 ^ d
    · exact ih a i h.1 h1 c
    · exact ih (a + 2 ^ d) i h.2 (by omega) (by omega)

/-- `p s` for every `s < n` (all tables have fewer than `2^13` entries). -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.ble n 8192 && allR (fun s => bif Nat.blt s n then p s else true) 13 0

theorem allBelow_spec {n p} (h : allBelow n p = true) (s : Nat) (hs : s < n) : p s = true := by
  simp only [allBelow, Bool.and_eq_true] at h
  have hn : n ≤ 8192 := Nat.le_of_ble_eq_true h.1
  have := allR_spec _ 13 0 s h.2 (Nat.zero_le _) (by omega)
  have hb : Nat.blt s n = true := by simp [Nat.blt_eq, hs]
  simpa [hb] using this

/-! ### The local rule -/

/-- `c` is the quadruple of children of symbol `t` of layer `L`. -/
def isNode (L t a b c d : Nat) : Bool :=
  Nat.blt t (size L) && Nat.beq (ch L t 0) a && Nat.beq (ch L t 1) b &&
  Nat.beq (ch L t 2) c && Nat.beq (ch L t 3) d

/-- The macrostep obligation for symbol `s` of layer `L ≥ 3`. -/
def local_ (L s : Nat) : Bool :=
  let c0 := ch L s 0; let c1 := ch L s 1; let c2 := ch L s 2; let c3 := ch L s 3
  Nat.blt c0 (size (L-1)) && Nat.blt c1 (size (L-1)) && Nat.blt c2 (size (L-1)) &&
  Nat.blt c3 (size (L-1)) &&
  (let a0 := ch (L-1) c0 0; let a1 := ch (L-1) c0 1; let a2 := ch (L-1) c0 2; let a3 := ch (L-1) c0 3
   let b0 := ch (L-1) c1 0; let b1 := ch (L-1) c1 1; let b2 := ch (L-1) c1 2; let b3 := ch (L-1) c1 3
   let d0 := ch (L-1) c2 0; let d1 := ch (L-1) c2 1; let d2 := ch (L-1) c2 2; let d3 := ch (L-1) c2 3
   let e0 := ch (L-1) c3 0; let e1 := ch (L-1) c3 1; let e2 := ch (L-1) c3 2; let e3 := ch (L-1) c3 3
   isNode (L-1) (tau L s 0) a0 a1 a2 a3 && isNode (L-1) (tau L s 1) a1 b0 a3 b2 &&
   isNode (L-1) (tau L s 2) b0 b1 b2 b3 && isNode (L-1) (tau L s 3) a2 a3 d0 d1 &&
   isNode (L-1) (tau L s 4) a3 b2 d1 e0 && isNode (L-1) (tau L s 5) b2 b3 e0 e1 &&
   isNode (L-1) (tau L s 6) d0 d1 d2 d3 && isNode (L-1) (tau L s 7) d1 e0 d3 e2 &&
   isNode (L-1) (tau L s 8) e0 e1 e2 e3) &&
  (let r := fun i => res (L-1) (tau L s i)
   isNode (L-1) (rho L s 0) (r 0) (r 1) (r 3) (r 4) &&
   isNode (L-1) (rho L s 1) (r 1) (r 2) (r 4) (r 5) &&
   isNode (L-1) (rho L s 2) (r 3) (r 4) (r 6) (r 7) &&
   isNode (L-1) (rho L s 3) (r 4) (r 5) (r 7) (r 8)) &&
  isNode (L-1) (res L s) (res (L-1) (rho L s 0)) (res (L-1) (rho L s 1))
    (res (L-1) (rho L s 2)) (res (L-1) (rho L s 3))

/-- Level 2: the result is one direct step of the 4×4 block. -/
def local2 (s : Nat) : Bool :=
  Nat.blt (ch 2 s 0) 16 && Nat.blt (ch 2 s 1) 16 && Nat.blt (ch 2 s 2) 16 &&
  Nat.blt (ch 2 s 3) 16 && Nat.blt (res 2 s) 16 &&
  (let g := base 493 (q 2 s)
   let r := q 1 (res 2 s)
   (g.get 0 0 == r.get 0 0) && (g.get 1 0 == r.get 1 0) &&
   (g.get 0 1 == r.get 0 1) && (g.get 1 1 == r.get 1 1))

private def cellTest (l s : Nat) : Bool :=
  bif Nat.blt s (size l) then (if l = 2 then local2 s else local_ l s) else true

private theorem pairChecks {f : Nat → Bool} {d a : Nat}
    (left : allR f d a = true) (right : allR f d (a + 2 ^ d) = true) :
    allR f (d+1) a = true := by
  simp only [allR, left, right, Bool.and_self]

private theorem row2_0 : allR (cellTest 2) 6 0 = true := by decide +kernel
private theorem row2_64 : allR (cellTest 2) 6 64 = true := by decide +kernel
private theorem row2_128 : allR (cellTest 2) 6 128 = true := by decide +kernel
private theorem row2_192 : allR (cellTest 2) 6 192 = true := by decide +kernel
private theorem row2_256 : allR (cellTest 2) 6 256 = true := by decide +kernel
private theorem row2_320 : allR (cellTest 2) 6 320 = true := by decide +kernel
private theorem row2_384 : allR (cellTest 2) 6 384 = true := by decide +kernel
private theorem row2_448 : allR (cellTest 2) 6 448 = true := by decide +kernel
private theorem row2_512 : allR (cellTest 2) 6 512 = true := by decide +kernel
private theorem row2_576 : allR (cellTest 2) 6 576 = true := by decide +kernel
private theorem row2_640 : allR (cellTest 2) 6 640 = true := by decide +kernel
private theorem row2_704 : allR (cellTest 2) 6 704 = true := by decide +kernel
private theorem row2_768 : allR (cellTest 2) 6 768 = true := by decide +kernel
private theorem row2_832 : allR (cellTest 2) 6 832 = true := by decide +kernel
private theorem row2_896 : allR (cellTest 2) 6 896 = true := by decide +kernel
private theorem row2_960 : allR (cellTest 2) 6 960 = true := by decide +kernel
private theorem row2_1024 : allR (cellTest 2) 6 1024 = true := by decide +kernel
theorem chk2 : allBelow (size 2) local2 = true := by
  change (Nat.ble (size 2) 8192 && allR (cellTest 2) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row2_0 row2_64) (pairChecks row2_128 row2_192)) (pairChecks (pairChecks row2_256 row2_320) (pairChecks row2_384 row2_448))) (pairChecks (pairChecks (pairChecks row2_512 row2_576) (pairChecks row2_640 row2_704)) (pairChecks (pairChecks row2_768 row2_832) (pairChecks row2_896 row2_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row2_1024 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)) (by decide +kernel))⟩
private theorem row3_0 : allR (cellTest 3) 6 0 = true := by decide +kernel
private theorem row3_64 : allR (cellTest 3) 6 64 = true := by decide +kernel
private theorem row3_128 : allR (cellTest 3) 6 128 = true := by decide +kernel
private theorem row3_192 : allR (cellTest 3) 6 192 = true := by decide +kernel
private theorem row3_256 : allR (cellTest 3) 6 256 = true := by decide +kernel
private theorem row3_320 : allR (cellTest 3) 6 320 = true := by decide +kernel
private theorem row3_384 : allR (cellTest 3) 6 384 = true := by decide +kernel
private theorem row3_448 : allR (cellTest 3) 6 448 = true := by decide +kernel
private theorem row3_512 : allR (cellTest 3) 6 512 = true := by decide +kernel
private theorem row3_576 : allR (cellTest 3) 6 576 = true := by decide +kernel
private theorem row3_640 : allR (cellTest 3) 6 640 = true := by decide +kernel
private theorem row3_704 : allR (cellTest 3) 6 704 = true := by decide +kernel
private theorem row3_768 : allR (cellTest 3) 6 768 = true := by decide +kernel
private theorem row3_832 : allR (cellTest 3) 6 832 = true := by decide +kernel
private theorem row3_896 : allR (cellTest 3) 6 896 = true := by decide +kernel
private theorem row3_960 : allR (cellTest 3) 6 960 = true := by decide +kernel
private theorem row3_1024 : allR (cellTest 3) 6 1024 = true := by decide +kernel
private theorem row3_1088 : allR (cellTest 3) 6 1088 = true := by decide +kernel
private theorem row3_1152 : allR (cellTest 3) 6 1152 = true := by decide +kernel
private theorem row3_1216 : allR (cellTest 3) 6 1216 = true := by decide +kernel
private theorem row3_1280 : allR (cellTest 3) 6 1280 = true := by decide +kernel
private theorem row3_1344 : allR (cellTest 3) 6 1344 = true := by decide +kernel
private theorem row3_1408 : allR (cellTest 3) 6 1408 = true := by decide +kernel
private theorem row3_1472 : allR (cellTest 3) 6 1472 = true := by decide +kernel
private theorem row3_1536 : allR (cellTest 3) 6 1536 = true := by decide +kernel
private theorem row3_1600 : allR (cellTest 3) 6 1600 = true := by decide +kernel
private theorem row3_1664 : allR (cellTest 3) 6 1664 = true := by decide +kernel
private theorem row3_1728 : allR (cellTest 3) 6 1728 = true := by decide +kernel
private theorem row3_1792 : allR (cellTest 3) 6 1792 = true := by decide +kernel
private theorem row3_1856 : allR (cellTest 3) 6 1856 = true := by decide +kernel
private theorem row3_1920 : allR (cellTest 3) 6 1920 = true := by decide +kernel
private theorem row3_1984 : allR (cellTest 3) 6 1984 = true := by decide +kernel
private theorem row3_2048 : allR (cellTest 3) 6 2048 = true := by decide +kernel
private theorem row3_2112 : allR (cellTest 3) 6 2112 = true := by decide +kernel
private theorem row3_2176 : allR (cellTest 3) 6 2176 = true := by decide +kernel
private theorem row3_2240 : allR (cellTest 3) 6 2240 = true := by decide +kernel
private theorem row3_2304 : allR (cellTest 3) 6 2304 = true := by decide +kernel
private theorem row3_2368 : allR (cellTest 3) 6 2368 = true := by decide +kernel
private theorem row3_2432 : allR (cellTest 3) 6 2432 = true := by decide +kernel
private theorem row3_2496 : allR (cellTest 3) 6 2496 = true := by decide +kernel
private theorem row3_2560 : allR (cellTest 3) 6 2560 = true := by decide +kernel
private theorem row3_2624 : allR (cellTest 3) 6 2624 = true := by decide +kernel
private theorem row3_2688 : allR (cellTest 3) 6 2688 = true := by decide +kernel
private theorem row3_2752 : allR (cellTest 3) 6 2752 = true := by decide +kernel
private theorem row3_2816 : allR (cellTest 3) 6 2816 = true := by decide +kernel
private theorem row3_2880 : allR (cellTest 3) 6 2880 = true := by decide +kernel
private theorem row3_2944 : allR (cellTest 3) 6 2944 = true := by decide +kernel
private theorem row3_3008 : allR (cellTest 3) 6 3008 = true := by decide +kernel
private theorem row3_3072 : allR (cellTest 3) 6 3072 = true := by decide +kernel
private theorem row3_3136 : allR (cellTest 3) 6 3136 = true := by decide +kernel
private theorem row3_3200 : allR (cellTest 3) 6 3200 = true := by decide +kernel
private theorem row3_3264 : allR (cellTest 3) 6 3264 = true := by decide +kernel
private theorem row3_3328 : allR (cellTest 3) 6 3328 = true := by decide +kernel
private theorem row3_3392 : allR (cellTest 3) 6 3392 = true := by decide +kernel
private theorem row3_3456 : allR (cellTest 3) 6 3456 = true := by decide +kernel
private theorem row3_3520 : allR (cellTest 3) 6 3520 = true := by decide +kernel
private theorem row3_3584 : allR (cellTest 3) 6 3584 = true := by decide +kernel
private theorem row3_3648 : allR (cellTest 3) 6 3648 = true := by decide +kernel
private theorem row3_3712 : allR (cellTest 3) 6 3712 = true := by decide +kernel
private theorem row3_3776 : allR (cellTest 3) 6 3776 = true := by decide +kernel
private theorem row3_3840 : allR (cellTest 3) 6 3840 = true := by decide +kernel
private theorem row3_3904 : allR (cellTest 3) 6 3904 = true := by decide +kernel
private theorem row3_3968 : allR (cellTest 3) 6 3968 = true := by decide +kernel
private theorem row3_4032 : allR (cellTest 3) 6 4032 = true := by decide +kernel
private theorem row3_4096 : allR (cellTest 3) 6 4096 = true := by decide +kernel
private theorem row3_4160 : allR (cellTest 3) 6 4160 = true := by decide +kernel
private theorem row3_4224 : allR (cellTest 3) 6 4224 = true := by decide +kernel
private theorem row3_4288 : allR (cellTest 3) 6 4288 = true := by decide +kernel
private theorem row3_4352 : allR (cellTest 3) 6 4352 = true := by decide +kernel
private theorem row3_4416 : allR (cellTest 3) 6 4416 = true := by decide +kernel
private theorem row3_4480 : allR (cellTest 3) 6 4480 = true := by decide +kernel
private theorem row3_4544 : allR (cellTest 3) 6 4544 = true := by decide +kernel
private theorem row3_4608 : allR (cellTest 3) 6 4608 = true := by decide +kernel
private theorem row3_4672 : allR (cellTest 3) 6 4672 = true := by decide +kernel
private theorem row3_4736 : allR (cellTest 3) 6 4736 = true := by decide +kernel
private theorem row3_4800 : allR (cellTest 3) 6 4800 = true := by decide +kernel
theorem chk3 : allBelow (size 3) (local_ 3) = true := by
  change (Nat.ble (size 3) 8192 && allR (cellTest 3) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row3_0 row3_64) (pairChecks row3_128 row3_192)) (pairChecks (pairChecks row3_256 row3_320) (pairChecks row3_384 row3_448))) (pairChecks (pairChecks (pairChecks row3_512 row3_576) (pairChecks row3_640 row3_704)) (pairChecks (pairChecks row3_768 row3_832) (pairChecks row3_896 row3_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row3_1024 row3_1088) (pairChecks row3_1152 row3_1216)) (pairChecks (pairChecks row3_1280 row3_1344) (pairChecks row3_1408 row3_1472))) (pairChecks (pairChecks (pairChecks row3_1536 row3_1600) (pairChecks row3_1664 row3_1728)) (pairChecks (pairChecks row3_1792 row3_1856) (pairChecks row3_1920 row3_1984))))) (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row3_2048 row3_2112) (pairChecks row3_2176 row3_2240)) (pairChecks (pairChecks row3_2304 row3_2368) (pairChecks row3_2432 row3_2496))) (pairChecks (pairChecks (pairChecks row3_2560 row3_2624) (pairChecks row3_2688 row3_2752)) (pairChecks (pairChecks row3_2816 row3_2880) (pairChecks row3_2944 row3_3008)))) (pairChecks (pairChecks (pairChecks (pairChecks row3_3072 row3_3136) (pairChecks row3_3200 row3_3264)) (pairChecks (pairChecks row3_3328 row3_3392) (pairChecks row3_3456 row3_3520))) (pairChecks (pairChecks (pairChecks row3_3584 row3_3648) (pairChecks row3_3712 row3_3776)) (pairChecks (pairChecks row3_3840 row3_3904) (pairChecks row3_3968 row3_4032)))))) (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row3_4096 row3_4160) (pairChecks row3_4224 row3_4288)) (pairChecks (pairChecks row3_4352 row3_4416) (pairChecks row3_4480 row3_4544))) (pairChecks (pairChecks (pairChecks row3_4608 row3_4672) (pairChecks row3_4736 row3_4800)) (by decide +kernel))) (by decide +kernel)) (by decide +kernel)))⟩
private theorem row4_0 : allR (cellTest 4) 6 0 = true := by decide +kernel
private theorem row4_64 : allR (cellTest 4) 6 64 = true := by decide +kernel
private theorem row4_128 : allR (cellTest 4) 6 128 = true := by decide +kernel
private theorem row4_192 : allR (cellTest 4) 6 192 = true := by decide +kernel
private theorem row4_256 : allR (cellTest 4) 6 256 = true := by decide +kernel
private theorem row4_320 : allR (cellTest 4) 6 320 = true := by decide +kernel
private theorem row4_384 : allR (cellTest 4) 6 384 = true := by decide +kernel
private theorem row4_448 : allR (cellTest 4) 6 448 = true := by decide +kernel
private theorem row4_512 : allR (cellTest 4) 6 512 = true := by decide +kernel
private theorem row4_576 : allR (cellTest 4) 6 576 = true := by decide +kernel
private theorem row4_640 : allR (cellTest 4) 6 640 = true := by decide +kernel
private theorem row4_704 : allR (cellTest 4) 6 704 = true := by decide +kernel
private theorem row4_768 : allR (cellTest 4) 6 768 = true := by decide +kernel
private theorem row4_832 : allR (cellTest 4) 6 832 = true := by decide +kernel
private theorem row4_896 : allR (cellTest 4) 6 896 = true := by decide +kernel
private theorem row4_960 : allR (cellTest 4) 6 960 = true := by decide +kernel
private theorem row4_1024 : allR (cellTest 4) 6 1024 = true := by decide +kernel
private theorem row4_1088 : allR (cellTest 4) 6 1088 = true := by decide +kernel
private theorem row4_1152 : allR (cellTest 4) 6 1152 = true := by decide +kernel
private theorem row4_1216 : allR (cellTest 4) 6 1216 = true := by decide +kernel
private theorem row4_1280 : allR (cellTest 4) 6 1280 = true := by decide +kernel
private theorem row4_1344 : allR (cellTest 4) 6 1344 = true := by decide +kernel
private theorem row4_1408 : allR (cellTest 4) 6 1408 = true := by decide +kernel
private theorem row4_1472 : allR (cellTest 4) 6 1472 = true := by decide +kernel
private theorem row4_1536 : allR (cellTest 4) 6 1536 = true := by decide +kernel
private theorem row4_1600 : allR (cellTest 4) 6 1600 = true := by decide +kernel
private theorem row4_1664 : allR (cellTest 4) 6 1664 = true := by decide +kernel
private theorem row4_1728 : allR (cellTest 4) 6 1728 = true := by decide +kernel
private theorem row4_1792 : allR (cellTest 4) 6 1792 = true := by decide +kernel
private theorem row4_1856 : allR (cellTest 4) 6 1856 = true := by decide +kernel
private theorem row4_1920 : allR (cellTest 4) 6 1920 = true := by decide +kernel
private theorem row4_1984 : allR (cellTest 4) 6 1984 = true := by decide +kernel
private theorem row4_2048 : allR (cellTest 4) 6 2048 = true := by decide +kernel
private theorem row4_2112 : allR (cellTest 4) 6 2112 = true := by decide +kernel
private theorem row4_2176 : allR (cellTest 4) 6 2176 = true := by decide +kernel
private theorem row4_2240 : allR (cellTest 4) 6 2240 = true := by decide +kernel
private theorem row4_2304 : allR (cellTest 4) 6 2304 = true := by decide +kernel
private theorem row4_2368 : allR (cellTest 4) 6 2368 = true := by decide +kernel
private theorem row4_2432 : allR (cellTest 4) 6 2432 = true := by decide +kernel
private theorem row4_2496 : allR (cellTest 4) 6 2496 = true := by decide +kernel
private theorem row4_2560 : allR (cellTest 4) 6 2560 = true := by decide +kernel
private theorem row4_2624 : allR (cellTest 4) 6 2624 = true := by decide +kernel
private theorem row4_2688 : allR (cellTest 4) 6 2688 = true := by decide +kernel
private theorem row4_2752 : allR (cellTest 4) 6 2752 = true := by decide +kernel
private theorem row4_2816 : allR (cellTest 4) 6 2816 = true := by decide +kernel
private theorem row4_2880 : allR (cellTest 4) 6 2880 = true := by decide +kernel
private theorem row4_2944 : allR (cellTest 4) 6 2944 = true := by decide +kernel
private theorem row4_3008 : allR (cellTest 4) 6 3008 = true := by decide +kernel
private theorem row4_3072 : allR (cellTest 4) 6 3072 = true := by decide +kernel
private theorem row4_3136 : allR (cellTest 4) 6 3136 = true := by decide +kernel
private theorem row4_3200 : allR (cellTest 4) 6 3200 = true := by decide +kernel
private theorem row4_3264 : allR (cellTest 4) 6 3264 = true := by decide +kernel
theorem chk4 : allBelow (size 4) (local_ 4) = true := by
  change (Nat.ble (size 4) 8192 && allR (cellTest 4) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row4_0 row4_64) (pairChecks row4_128 row4_192)) (pairChecks (pairChecks row4_256 row4_320) (pairChecks row4_384 row4_448))) (pairChecks (pairChecks (pairChecks row4_512 row4_576) (pairChecks row4_640 row4_704)) (pairChecks (pairChecks row4_768 row4_832) (pairChecks row4_896 row4_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row4_1024 row4_1088) (pairChecks row4_1152 row4_1216)) (pairChecks (pairChecks row4_1280 row4_1344) (pairChecks row4_1408 row4_1472))) (pairChecks (pairChecks (pairChecks row4_1536 row4_1600) (pairChecks row4_1664 row4_1728)) (pairChecks (pairChecks row4_1792 row4_1856) (pairChecks row4_1920 row4_1984))))) (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row4_2048 row4_2112) (pairChecks row4_2176 row4_2240)) (pairChecks (pairChecks row4_2304 row4_2368) (pairChecks row4_2432 row4_2496))) (pairChecks (pairChecks (pairChecks row4_2560 row4_2624) (pairChecks row4_2688 row4_2752)) (pairChecks (pairChecks row4_2816 row4_2880) (pairChecks row4_2944 row4_3008)))) (pairChecks (pairChecks (pairChecks (pairChecks row4_3072 row4_3136) (pairChecks row4_3200 row4_3264)) (by decide +kernel)) (by decide +kernel)))) (by decide +kernel))⟩
private theorem row5_0 : allR (cellTest 5) 6 0 = true := by decide +kernel
private theorem row5_64 : allR (cellTest 5) 6 64 = true := by decide +kernel
private theorem row5_128 : allR (cellTest 5) 6 128 = true := by decide +kernel
private theorem row5_192 : allR (cellTest 5) 6 192 = true := by decide +kernel
private theorem row5_256 : allR (cellTest 5) 6 256 = true := by decide +kernel
private theorem row5_320 : allR (cellTest 5) 6 320 = true := by decide +kernel
private theorem row5_384 : allR (cellTest 5) 6 384 = true := by decide +kernel
private theorem row5_448 : allR (cellTest 5) 6 448 = true := by decide +kernel
private theorem row5_512 : allR (cellTest 5) 6 512 = true := by decide +kernel
private theorem row5_576 : allR (cellTest 5) 6 576 = true := by decide +kernel
private theorem row5_640 : allR (cellTest 5) 6 640 = true := by decide +kernel
private theorem row5_704 : allR (cellTest 5) 6 704 = true := by decide +kernel
private theorem row5_768 : allR (cellTest 5) 6 768 = true := by decide +kernel
private theorem row5_832 : allR (cellTest 5) 6 832 = true := by decide +kernel
private theorem row5_896 : allR (cellTest 5) 6 896 = true := by decide +kernel
private theorem row5_960 : allR (cellTest 5) 6 960 = true := by decide +kernel
private theorem row5_1024 : allR (cellTest 5) 6 1024 = true := by decide +kernel
private theorem row5_1088 : allR (cellTest 5) 6 1088 = true := by decide +kernel
private theorem row5_1152 : allR (cellTest 5) 6 1152 = true := by decide +kernel
private theorem row5_1216 : allR (cellTest 5) 6 1216 = true := by decide +kernel
private theorem row5_1280 : allR (cellTest 5) 6 1280 = true := by decide +kernel
private theorem row5_1344 : allR (cellTest 5) 6 1344 = true := by decide +kernel
private theorem row5_1408 : allR (cellTest 5) 6 1408 = true := by decide +kernel
private theorem row5_1472 : allR (cellTest 5) 6 1472 = true := by decide +kernel
private theorem row5_1536 : allR (cellTest 5) 6 1536 = true := by decide +kernel
private theorem row5_1600 : allR (cellTest 5) 6 1600 = true := by decide +kernel
private theorem row5_1664 : allR (cellTest 5) 6 1664 = true := by decide +kernel
private theorem row5_1728 : allR (cellTest 5) 6 1728 = true := by decide +kernel
private theorem row5_1792 : allR (cellTest 5) 6 1792 = true := by decide +kernel
private theorem row5_1856 : allR (cellTest 5) 6 1856 = true := by decide +kernel
private theorem row5_1920 : allR (cellTest 5) 6 1920 = true := by decide +kernel
private theorem row5_1984 : allR (cellTest 5) 6 1984 = true := by decide +kernel
private theorem row5_2048 : allR (cellTest 5) 6 2048 = true := by decide +kernel
private theorem row5_2112 : allR (cellTest 5) 6 2112 = true := by decide +kernel
private theorem row5_2176 : allR (cellTest 5) 6 2176 = true := by decide +kernel
private theorem row5_2240 : allR (cellTest 5) 6 2240 = true := by decide +kernel
private theorem row5_2304 : allR (cellTest 5) 6 2304 = true := by decide +kernel
private theorem row5_2368 : allR (cellTest 5) 6 2368 = true := by decide +kernel
private theorem row5_2432 : allR (cellTest 5) 6 2432 = true := by decide +kernel
theorem chk5 : allBelow (size 5) (local_ 5) = true := by
  change (Nat.ble (size 5) 8192 && allR (cellTest 5) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row5_0 row5_64) (pairChecks row5_128 row5_192)) (pairChecks (pairChecks row5_256 row5_320) (pairChecks row5_384 row5_448))) (pairChecks (pairChecks (pairChecks row5_512 row5_576) (pairChecks row5_640 row5_704)) (pairChecks (pairChecks row5_768 row5_832) (pairChecks row5_896 row5_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row5_1024 row5_1088) (pairChecks row5_1152 row5_1216)) (pairChecks (pairChecks row5_1280 row5_1344) (pairChecks row5_1408 row5_1472))) (pairChecks (pairChecks (pairChecks row5_1536 row5_1600) (pairChecks row5_1664 row5_1728)) (pairChecks (pairChecks row5_1792 row5_1856) (pairChecks row5_1920 row5_1984))))) (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row5_2048 row5_2112) (pairChecks row5_2176 row5_2240)) (pairChecks (pairChecks row5_2304 row5_2368) (pairChecks row5_2432 (by decide +kernel)))) (by decide +kernel)) (by decide +kernel))) (by decide +kernel))⟩
private theorem row6_0 : allR (cellTest 6) 6 0 = true := by decide +kernel
private theorem row6_64 : allR (cellTest 6) 6 64 = true := by decide +kernel
private theorem row6_128 : allR (cellTest 6) 6 128 = true := by decide +kernel
private theorem row6_192 : allR (cellTest 6) 6 192 = true := by decide +kernel
private theorem row6_256 : allR (cellTest 6) 6 256 = true := by decide +kernel
private theorem row6_320 : allR (cellTest 6) 6 320 = true := by decide +kernel
private theorem row6_384 : allR (cellTest 6) 6 384 = true := by decide +kernel
private theorem row6_448 : allR (cellTest 6) 6 448 = true := by decide +kernel
private theorem row6_512 : allR (cellTest 6) 6 512 = true := by decide +kernel
private theorem row6_576 : allR (cellTest 6) 6 576 = true := by decide +kernel
private theorem row6_640 : allR (cellTest 6) 6 640 = true := by decide +kernel
private theorem row6_704 : allR (cellTest 6) 6 704 = true := by decide +kernel
private theorem row6_768 : allR (cellTest 6) 6 768 = true := by decide +kernel
private theorem row6_832 : allR (cellTest 6) 6 832 = true := by decide +kernel
private theorem row6_896 : allR (cellTest 6) 6 896 = true := by decide +kernel
private theorem row6_960 : allR (cellTest 6) 6 960 = true := by decide +kernel
private theorem row6_1024 : allR (cellTest 6) 6 1024 = true := by decide +kernel
private theorem row6_1088 : allR (cellTest 6) 6 1088 = true := by decide +kernel
private theorem row6_1152 : allR (cellTest 6) 6 1152 = true := by decide +kernel
private theorem row6_1216 : allR (cellTest 6) 6 1216 = true := by decide +kernel
private theorem row6_1280 : allR (cellTest 6) 6 1280 = true := by decide +kernel
private theorem row6_1344 : allR (cellTest 6) 6 1344 = true := by decide +kernel
private theorem row6_1408 : allR (cellTest 6) 6 1408 = true := by decide +kernel
private theorem row6_1472 : allR (cellTest 6) 6 1472 = true := by decide +kernel
private theorem row6_1536 : allR (cellTest 6) 6 1536 = true := by decide +kernel
private theorem row6_1600 : allR (cellTest 6) 6 1600 = true := by decide +kernel
private theorem row6_1664 : allR (cellTest 6) 6 1664 = true := by decide +kernel
private theorem row6_1728 : allR (cellTest 6) 6 1728 = true := by decide +kernel
private theorem row6_1792 : allR (cellTest 6) 6 1792 = true := by decide +kernel
private theorem row6_1856 : allR (cellTest 6) 6 1856 = true := by decide +kernel
private theorem row6_1920 : allR (cellTest 6) 6 1920 = true := by decide +kernel
theorem chk6 : allBelow (size 6) (local_ 6) = true := by
  change (Nat.ble (size 6) 8192 && allR (cellTest 6) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row6_0 row6_64) (pairChecks row6_128 row6_192)) (pairChecks (pairChecks row6_256 row6_320) (pairChecks row6_384 row6_448))) (pairChecks (pairChecks (pairChecks row6_512 row6_576) (pairChecks row6_640 row6_704)) (pairChecks (pairChecks row6_768 row6_832) (pairChecks row6_896 row6_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row6_1024 row6_1088) (pairChecks row6_1152 row6_1216)) (pairChecks (pairChecks row6_1280 row6_1344) (pairChecks row6_1408 row6_1472))) (pairChecks (pairChecks (pairChecks row6_1536 row6_1600) (pairChecks row6_1664 row6_1728)) (pairChecks (pairChecks row6_1792 row6_1856) (pairChecks row6_1920 (by decide +kernel)))))) (by decide +kernel)) (by decide +kernel))⟩
private theorem row7_0 : allR (cellTest 7) 6 0 = true := by decide +kernel
private theorem row7_64 : allR (cellTest 7) 6 64 = true := by decide +kernel
private theorem row7_128 : allR (cellTest 7) 6 128 = true := by decide +kernel
private theorem row7_192 : allR (cellTest 7) 6 192 = true := by decide +kernel
private theorem row7_256 : allR (cellTest 7) 6 256 = true := by decide +kernel
private theorem row7_320 : allR (cellTest 7) 6 320 = true := by decide +kernel
private theorem row7_384 : allR (cellTest 7) 6 384 = true := by decide +kernel
private theorem row7_448 : allR (cellTest 7) 6 448 = true := by decide +kernel
private theorem row7_512 : allR (cellTest 7) 6 512 = true := by decide +kernel
private theorem row7_576 : allR (cellTest 7) 6 576 = true := by decide +kernel
private theorem row7_640 : allR (cellTest 7) 6 640 = true := by decide +kernel
private theorem row7_704 : allR (cellTest 7) 6 704 = true := by decide +kernel
private theorem row7_768 : allR (cellTest 7) 6 768 = true := by decide +kernel
private theorem row7_832 : allR (cellTest 7) 6 832 = true := by decide +kernel
private theorem row7_896 : allR (cellTest 7) 6 896 = true := by decide +kernel
private theorem row7_960 : allR (cellTest 7) 6 960 = true := by decide +kernel
private theorem row7_1024 : allR (cellTest 7) 6 1024 = true := by decide +kernel
private theorem row7_1088 : allR (cellTest 7) 6 1088 = true := by decide +kernel
private theorem row7_1152 : allR (cellTest 7) 6 1152 = true := by decide +kernel
private theorem row7_1216 : allR (cellTest 7) 6 1216 = true := by decide +kernel
private theorem row7_1280 : allR (cellTest 7) 6 1280 = true := by decide +kernel
private theorem row7_1344 : allR (cellTest 7) 6 1344 = true := by decide +kernel
private theorem row7_1408 : allR (cellTest 7) 6 1408 = true := by decide +kernel
private theorem row7_1472 : allR (cellTest 7) 6 1472 = true := by decide +kernel
private theorem row7_1536 : allR (cellTest 7) 6 1536 = true := by decide +kernel
private theorem row7_1600 : allR (cellTest 7) 6 1600 = true := by decide +kernel
private theorem row7_1664 : allR (cellTest 7) 6 1664 = true := by decide +kernel
private theorem row7_1728 : allR (cellTest 7) 6 1728 = true := by decide +kernel
private theorem row7_1792 : allR (cellTest 7) 6 1792 = true := by decide +kernel
theorem chk7 : allBelow (size 7) (local_ 7) = true := by
  change (Nat.ble (size 7) 8192 && allR (cellTest 7) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row7_0 row7_64) (pairChecks row7_128 row7_192)) (pairChecks (pairChecks row7_256 row7_320) (pairChecks row7_384 row7_448))) (pairChecks (pairChecks (pairChecks row7_512 row7_576) (pairChecks row7_640 row7_704)) (pairChecks (pairChecks row7_768 row7_832) (pairChecks row7_896 row7_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row7_1024 row7_1088) (pairChecks row7_1152 row7_1216)) (pairChecks (pairChecks row7_1280 row7_1344) (pairChecks row7_1408 row7_1472))) (pairChecks (pairChecks (pairChecks row7_1536 row7_1600) (pairChecks row7_1664 row7_1728)) (pairChecks (pairChecks row7_1792 (by decide +kernel)) (by decide +kernel))))) (by decide +kernel)) (by decide +kernel))⟩
private theorem row8_0 : allR (cellTest 8) 6 0 = true := by decide +kernel
private theorem row8_64 : allR (cellTest 8) 6 64 = true := by decide +kernel
private theorem row8_128 : allR (cellTest 8) 6 128 = true := by decide +kernel
private theorem row8_192 : allR (cellTest 8) 6 192 = true := by decide +kernel
private theorem row8_256 : allR (cellTest 8) 6 256 = true := by decide +kernel
private theorem row8_320 : allR (cellTest 8) 6 320 = true := by decide +kernel
private theorem row8_384 : allR (cellTest 8) 6 384 = true := by decide +kernel
private theorem row8_448 : allR (cellTest 8) 6 448 = true := by decide +kernel
private theorem row8_512 : allR (cellTest 8) 6 512 = true := by decide +kernel
private theorem row8_576 : allR (cellTest 8) 6 576 = true := by decide +kernel
private theorem row8_640 : allR (cellTest 8) 6 640 = true := by decide +kernel
private theorem row8_704 : allR (cellTest 8) 6 704 = true := by decide +kernel
private theorem row8_768 : allR (cellTest 8) 6 768 = true := by decide +kernel
private theorem row8_832 : allR (cellTest 8) 6 832 = true := by decide +kernel
private theorem row8_896 : allR (cellTest 8) 6 896 = true := by decide +kernel
private theorem row8_960 : allR (cellTest 8) 6 960 = true := by decide +kernel
private theorem row8_1024 : allR (cellTest 8) 6 1024 = true := by decide +kernel
private theorem row8_1088 : allR (cellTest 8) 6 1088 = true := by decide +kernel
private theorem row8_1152 : allR (cellTest 8) 6 1152 = true := by decide +kernel
private theorem row8_1216 : allR (cellTest 8) 6 1216 = true := by decide +kernel
private theorem row8_1280 : allR (cellTest 8) 6 1280 = true := by decide +kernel
private theorem row8_1344 : allR (cellTest 8) 6 1344 = true := by decide +kernel
private theorem row8_1408 : allR (cellTest 8) 6 1408 = true := by decide +kernel
private theorem row8_1472 : allR (cellTest 8) 6 1472 = true := by decide +kernel
private theorem row8_1536 : allR (cellTest 8) 6 1536 = true := by decide +kernel
private theorem row8_1600 : allR (cellTest 8) 6 1600 = true := by decide +kernel
private theorem row8_1664 : allR (cellTest 8) 6 1664 = true := by decide +kernel
private theorem row8_1728 : allR (cellTest 8) 6 1728 = true := by decide +kernel
private theorem row8_1792 : allR (cellTest 8) 6 1792 = true := by decide +kernel
theorem chk8 : allBelow (size 8) (local_ 8) = true := by
  change (Nat.ble (size 8) 8192 && allR (cellTest 8) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row8_0 row8_64) (pairChecks row8_128 row8_192)) (pairChecks (pairChecks row8_256 row8_320) (pairChecks row8_384 row8_448))) (pairChecks (pairChecks (pairChecks row8_512 row8_576) (pairChecks row8_640 row8_704)) (pairChecks (pairChecks row8_768 row8_832) (pairChecks row8_896 row8_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row8_1024 row8_1088) (pairChecks row8_1152 row8_1216)) (pairChecks (pairChecks row8_1280 row8_1344) (pairChecks row8_1408 row8_1472))) (pairChecks (pairChecks (pairChecks row8_1536 row8_1600) (pairChecks row8_1664 row8_1728)) (pairChecks (pairChecks row8_1792 (by decide +kernel)) (by decide +kernel))))) (by decide +kernel)) (by decide +kernel))⟩
private theorem row9_0 : allR (cellTest 9) 6 0 = true := by decide +kernel
private theorem row9_64 : allR (cellTest 9) 6 64 = true := by decide +kernel
private theorem row9_128 : allR (cellTest 9) 6 128 = true := by decide +kernel
private theorem row9_192 : allR (cellTest 9) 6 192 = true := by decide +kernel
private theorem row9_256 : allR (cellTest 9) 6 256 = true := by decide +kernel
private theorem row9_320 : allR (cellTest 9) 6 320 = true := by decide +kernel
private theorem row9_384 : allR (cellTest 9) 6 384 = true := by decide +kernel
private theorem row9_448 : allR (cellTest 9) 6 448 = true := by decide +kernel
private theorem row9_512 : allR (cellTest 9) 6 512 = true := by decide +kernel
private theorem row9_576 : allR (cellTest 9) 6 576 = true := by decide +kernel
private theorem row9_640 : allR (cellTest 9) 6 640 = true := by decide +kernel
private theorem row9_704 : allR (cellTest 9) 6 704 = true := by decide +kernel
private theorem row9_768 : allR (cellTest 9) 6 768 = true := by decide +kernel
private theorem row9_832 : allR (cellTest 9) 6 832 = true := by decide +kernel
private theorem row9_896 : allR (cellTest 9) 6 896 = true := by decide +kernel
private theorem row9_960 : allR (cellTest 9) 6 960 = true := by decide +kernel
private theorem row9_1024 : allR (cellTest 9) 6 1024 = true := by decide +kernel
private theorem row9_1088 : allR (cellTest 9) 6 1088 = true := by decide +kernel
private theorem row9_1152 : allR (cellTest 9) 6 1152 = true := by decide +kernel
private theorem row9_1216 : allR (cellTest 9) 6 1216 = true := by decide +kernel
private theorem row9_1280 : allR (cellTest 9) 6 1280 = true := by decide +kernel
private theorem row9_1344 : allR (cellTest 9) 6 1344 = true := by decide +kernel
private theorem row9_1408 : allR (cellTest 9) 6 1408 = true := by decide +kernel
private theorem row9_1472 : allR (cellTest 9) 6 1472 = true := by decide +kernel
private theorem row9_1536 : allR (cellTest 9) 6 1536 = true := by decide +kernel
private theorem row9_1600 : allR (cellTest 9) 6 1600 = true := by decide +kernel
private theorem row9_1664 : allR (cellTest 9) 6 1664 = true := by decide +kernel
private theorem row9_1728 : allR (cellTest 9) 6 1728 = true := by decide +kernel
private theorem row9_1792 : allR (cellTest 9) 6 1792 = true := by decide +kernel
theorem chk9 : allBelow (size 9) (local_ 9) = true := by
  change (Nat.ble (size 9) 8192 && allR (cellTest 9) 13 0) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide, (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks (pairChecks row9_0 row9_64) (pairChecks row9_128 row9_192)) (pairChecks (pairChecks row9_256 row9_320) (pairChecks row9_384 row9_448))) (pairChecks (pairChecks (pairChecks row9_512 row9_576) (pairChecks row9_640 row9_704)) (pairChecks (pairChecks row9_768 row9_832) (pairChecks row9_896 row9_960)))) (pairChecks (pairChecks (pairChecks (pairChecks row9_1024 row9_1088) (pairChecks row9_1152 row9_1216)) (pairChecks (pairChecks row9_1280 row9_1344) (pairChecks row9_1408 row9_1472))) (pairChecks (pairChecks (pairChecks row9_1536 row9_1600) (pairChecks row9_1664 row9_1728)) (pairChecks (pairChecks row9_1792 (by decide +kernel)) (by decide +kernel))))) (by decide +kernel)) (by decide +kernel))⟩

/-- Above level 9 every check is literally the level-9 check. -/
theorem local_uniform (L s : Nat) : local_ (L+9) s = local_ 9 s := by
  have field9 : field (L+9) = field 9 := rfl
  have field8 : field (L+9-1) = field (9-1) := rfl
  have size8 : size (L+9-1) = size (9-1) := rfl
  simp only [local_, isNode, ch, tau, rho, res, field9, field8, size8]

theorem chk (L : Nat) (h : 3 ≤ L) (s : Nat) (hs : s < size L) : local_ L s = true := by
  match L, h, hs with
  | 3, _, hs => exact allBelow_spec chk3 s hs
  | 4, _, hs => exact allBelow_spec chk4 s hs
  | 5, _, hs => exact allBelow_spec chk5 s hs
  | 6, _, hs => exact allBelow_spec chk6 s hs
  | 7, _, hs => exact allBelow_spec chk7 s hs
  | 8, _, hs => exact allBelow_spec chk8 s hs
  | L+9, _, hs => rw [local_uniform]; exact allBelow_spec chk9 s hs

end C493

/-! Soundness of the certificate, background, seed recurrence, all scales.  No Mathlib. -/
namespace C493
open HL HL.Quad

/-! ### Soundness: one induction on the level -/

theorem isNode_q {k t a b c d : Nat} (h : isNode (k+2) t a b c d = true) :
    t < size (k+2) ∧ q (k+2) t = node (q (k+1) a) (q (k+1) b) (q (k+1) c) (q (k+1) d) := by
  simp only [isNode, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h0, ?_⟩
  rw [q_node, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

theorem leaf_get (a : Quad 0) (b : Quad 0) (h : a.get 0 0 = b.get 0 0) : a = b := by
  cases a; cases b; simp only [Quad.get] at h; rw [h]

theorem quad1_ext (a b : Quad 1) (h0 : a.get 0 0 = b.get 0 0) (h1 : a.get 1 0 = b.get 1 0)
    (h2 : a.get 0 1 = b.get 0 1) (h3 : a.get 1 1 = b.get 1 1) : a = b := by
  match a, b, h0, h1, h2, h3 with
  | node (leaf _) (leaf _) (leaf _) (leaf _), node (leaf _) (leaf _) (leaf _) (leaf _),
      h0, h1, h2, h3 =>
    simp [Quad.get] at h0 h1 h2 h3
    subst h0 h1 h2 h3; rfl

/-- **Inductive verification.**  For every level and symbol the maximal HashLife step of the
denoted block is the block denoted by the result symbol. -/
theorem sound : ∀ (k s : Nat), s < size (k+2) →
    res (k+2) s < size (k+1) ∧ step 493 k (q (k+2) s) = q (k+1) (res (k+2) s) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h := allBelow_spec chk2 s hs
    simp only [local2, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hr⟩, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    exact ⟨hr, quad1_ext _ _ h0 h1 h2 h3⟩
  | succ k ih =>
    intro s hs
    have h := chk (k+3) (by omega) s hs
    have e1 : k + 3 - 1 = k + 2 := rfl
    simp only [local_, e1, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, ht⟩, hr⟩, hres⟩ := h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩ := ht
    obtain ⟨⟨⟨r0, r1⟩, r2⟩, r3⟩ := hr
    obtain ⟨t0, u0⟩ := isNode_q t0
    obtain ⟨t1, u1⟩ := isNode_q t1
    obtain ⟨t2, u2⟩ := isNode_q t2
    obtain ⟨t3, u3⟩ := isNode_q t3
    obtain ⟨t4, u4⟩ := isNode_q t4
    obtain ⟨t5, u5⟩ := isNode_q t5
    obtain ⟨t6, u6⟩ := isNode_q t6
    obtain ⟨t7, u7⟩ := isNode_q t7
    obtain ⟨t8, u8⟩ := isNode_q t8
    obtain ⟨r0, v0⟩ := isNode_q r0
    obtain ⟨r1, v1⟩ := isNode_q r1
    obtain ⟨r2, v2⟩ := isNode_q r2
    obtain ⟨r3, v3⟩ := isNode_q r3
    obtain ⟨hres, w⟩ := isNode_q hres
    refine ⟨hres, ?_⟩
    rw [q_node (k+1) s, q_node k (ch (k+3) s 0), q_node k (ch (k+3) s 1),
      q_node k (ch (k+3) s 2), q_node k (ch (k+3) s 3)]
    simp only [step]
    rw [← u0, ← u1, ← u2, ← u3, ← u4, ← u5, ← u6, ← u7, ← u8]
    simp only [four]
    rw [(ih _ t0).2, (ih _ t1).2, (ih _ t2).2, (ih _ t3).2, (ih _ t4).2, (ih _ t5).2,
      (ih _ t6).2, (ih _ t7).2, (ih _ t8).2]
    rw [← v0, ← v1, ← v2, ← v3]
    rw [(ih _ r0).2, (ih _ r1).2, (ih _ r2).2, (ih _ r3).2]
    exact w.symm

/-! ### Background: the uniform block and the light cone -/

def uniAt (L : Nat) : Nat := if L ≤ 7 then uniList.getD (L-1) 0 else uSym
def nuAt (n : Nat) : Nat := if n ≤ 6 then nuList.getD (n-1) 0 else nuSym
def sigAt (n j : Nat) : Nat := (sigList.getD (if n ≤ 6 then n-1 else 5) []).getD j 0

def uniChk (L : Nat) : Bool :=
  isNode L (uniAt L) (uniAt (L-1)) (uniAt (L-1)) (uniAt (L-1)) (uniAt (L-1))

set_option maxRecDepth 100000 in
theorem uni_checks :
    uniAt 1 = 15 ∧ uniChk 2 = true ∧ uniChk 3 = true ∧ uniChk 4 = true ∧ uniChk 5 = true ∧
    uniChk 6 = true ∧ uniChk 7 = true ∧ uniChk 8 = true ∧ uniChk 9 = true := by decide +kernel

theorem uniAt_high (L : Nat) : uniAt (L+8) = uSym := by simp [uniAt]
theorem nuAt_high (n : Nat) : nuAt (n+7) = nuSym := by simp [nuAt]

theorem uni_isNode (L : Nat) : uniChk (L+2) = true := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := uni_checks
  match L with
  | 0 => exact h2 | 1 => exact h3 | 2 => exact h4 | 3 => exact h5 | 4 => exact h6
  | 5 => exact h7 | 6 => exact h8
  | L+7 =>
    have : uniChk (L+9) = uniChk 9 := by
      unfold uniChk
      rw [show L+9-1 = L+8 from rfl, show (9:Nat)-1 = 0+8 from rfl, show uniAt 9 = uniAt (1+8) from rfl,
        uniAt_high L, uniAt_high 0, uniAt_high 1, show uniAt (L+9) = uniAt ((L+1)+8) from rfl,
        uniAt_high (L+1)]
      rfl
    show uniChk (L+9) = true
    rw [this]; exact h9

def allOn : (L : Nat) → Quad L
  | 0 => leaf true
  | L+1 => node (allOn L) (allOn L) (allOn L) (allOn L)

theorem q_uni : ∀ L, q (L+1) (uniAt (L+1)) = allOn (L+1) := by
  intro L
  induction L with
  | zero => rw [show uniAt (0+1) = 15 from uni_checks.1]; rfl
  | succ L ih =>
    have h := (isNode_q (uni_isNode L)).2
    rw [show L+2-1 = L+1 from rfl, ih] at h
    exact h

theorem allOn_matches : ∀ (L : Nat) (g : Grid) (x0 y0 : Int),
    (∀ x y : Nat, x < 2^L → y < 2^L → g (x0+x) (y0+y) = true) → Matches (allOn L) g x0 y0 := by
  intro L g x0 y0 h x y hx hy
  rw [h x y hx hy]
  clear h hx hy
  induction L generalizing x y with
  | zero => rfl
  | succ L ih => simp only [allOn, Quad.get]; split <;> split <;> exact ih _ _

/-- Outside the light cone the cell is the background, which is ON at odd times. -/
theorem background : ∀ (t : Nat) (i j : Int), t < i.natAbs + j.natAbs →
    cell 493 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [cell, this]
  | succ t ih =>
    intro i j h
    simp only [cell]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have e' : (t+1) % 2 = 1 := by omega
      simp only [e, e']; decide
    · have e' : (t+1) % 2 = 0 := by omega
      simp only [e, e']; decide

/-! ### The seed recurrence -/

def seedChk (n : Nat) : Bool :=
  let U := uniAt (n+1); let v := nuAt n
  isNode (n+2) (sigAt n 0) U U U v && isNode (n+2) (sigAt n 1) U U v U &&
  isNode (n+2) (sigAt n 2) U v U U && isNode (n+2) (sigAt n 3) v U U U &&
  isNode (n+2) (nuAt (n+1)) (res (n+2) (sigAt n 0)) (res (n+2) (sigAt n 1))
    (res (n+2) (sigAt n 2)) (res (n+2) (sigAt n 3))

theorem seed_checks :
    seedChk 1 = true ∧ seedChk 2 = true ∧ seedChk 3 = true ∧ seedChk 4 = true ∧
    seedChk 5 = true ∧ seedChk 6 = true ∧ seedChk 7 = true := by decide +kernel

theorem seed_ok (n : Nat) : seedChk (n+1) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := seed_checks
  match n with
  | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | 3 => exact h4 | 4 => exact h5
  | 5 => exact h6
  | n+6 =>
    have hs : ∀ m j, sigAt (m+6) j = (sigList.getD 5 []).getD j 0 := by
      intro m j
      cases m with
      | zero => rfl
      | succ m => unfold sigAt; rw [if_neg (by omega)]
    have : seedChk (n+7) = seedChk 7 := by
      unfold seedChk
      have e1 : uniAt (n+7+1) = uSym := uniAt_high n
      have e2 : uniAt (7+1) = uSym := uniAt_high 0
      have e3 : nuAt (n+7) = nuSym := nuAt_high n
      have e4 : nuAt 7 = nuSym := nuAt_high 0
      have e5 : nuAt (n+7+1) = nuSym := nuAt_high (n+1)
      have e6 : nuAt (7+1) = nuSym := nuAt_high 1
      have e7 : ∀ j, sigAt (n+7) j = sigAt 7 j := fun j =>
        (hs (n+1) j).trans (hs 1 j).symm
      simp only [e1, e2, e3, e4, e5, e6, e7]
      rfl
    show seedChk (n+7) = true
    rw [this]; exact h7

/-- The window `N_n = [-2^n, 2^n)^2` at time `2^n - 1`. -/
def Window (n : Nat) : Prop :=
  Matches (q (n+1) (nuAt n)) (cell 493 (2^n - 1)) (-(2^n : Nat)) (-(2^n : Nat))

set_option maxRecDepth 100000 in
theorem window_one : Window 1 := by
  intro x y hx hy
  have key : ∀ x < 4, ∀ y < 4,
      (q 2 (nuAt 1)).get x y = cell 493 1 (-2 + (x : Int)) (-2 + (y : Int)) := by decide +kernel
  exact key x hx y hy

theorem window_succ (n : Nat) (ih : Window (n+1)) : Window (n+2) := by
  have h := seed_ok n
  simp only [seedChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e2 : n + 1 + 2 = n + 1 + 2 := rfl
  obtain ⟨s0, v0⟩ := isNode_q (k := n+1) h0
  obtain ⟨s1, v1⟩ := isNode_q (k := n+1) h1
  obtain ⟨s2, v2⟩ := isNode_q (k := n+1) h2
  obtain ⟨s3, v3⟩ := isNode_q (k := n+1) h3
  obtain ⟨-, w⟩ := isNode_q (k := n+1) h4
  unfold Window at ih ⊢
  rw [cell_eq_evolve] at ih ⊢
  -- sizes
  have hP : 2 ^ (n+2) = 2 * 2 ^ (n+1) := by rw [Nat.pow_succ]; omega
  have hP0 : 2 ≤ 2 ^ (n+1) := by
    have := Nat.one_le_two_pow (n := n)
    rw [Nat.pow_succ]; omega
  have hodd : (2 ^ (n+1) - 1) % 2 = 1 := by
    have : 2 ^ (n+1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have := Nat.one_le_two_pow (n := n); omega
  -- background blocks
  have off : ∀ (x0 y0 : Int),
      (∀ x y : Nat, x < 2^(n+2) → y < 2^(n+2) →
        2^(n+1) - 1 < (x0 + (x : Int)).natAbs + (y0 + (y : Int)).natAbs) →
      Matches (q (n+2) (uniAt (n+2))) (evolve 493 seed (2^(n+1) - 1)) x0 y0 := by
    intro x0 y0 hb
    rw [q_uni (n+1)]
    apply allOn_matches
    intro x y hx hy
    rw [← cell_eq_evolve, background _ _ _ (hb x y hx hy), hodd]
    rfl
  generalize hPdef : 2 ^ (n+1) = P at *
  -- one seed block: a window of side 4P, stepped P times
  have go : ∀ (σ : Nat), σ < size (n+3) → ∀ (x0 y0 X Y : Int),
      Matches (q (n+3) σ) (evolve 493 seed (P - 1)) x0 y0 →
      x0 + (P : Int) = X → y0 + (P : Int) = Y →
      Matches (q (n+2) (res (n+3) σ)) (evolve 493 seed (2^(n+2) - 1)) X Y := by
    intro σ hσ x0 y0 X Y hm hX hY
    have := step_correct 493 (n+1) (q (n+3) σ) _ x0 y0 hm
    rw [(sound (n+1) σ hσ).2, evolve_add, hPdef,
      show P - 1 + P = 2^(n+2) - 1 by omega] at this
    exact this.congr hX hY
  have q3 : ∀ (σ a b c d : Nat), q (n+3) σ = node (q (n+2) a) (q (n+2) b) (q (n+2) c) (q (n+2) d) →
      ∀ (x0 y0 : Int),
      Matches (q (n+2) a) (evolve 493 seed (P - 1)) x0 y0 →
      Matches (q (n+2) b) (evolve 493 seed (P - 1)) (x0 + 2 * (P:Int)) y0 →
      Matches (q (n+2) c) (evolve 493 seed (P - 1)) x0 (y0 + 2 * (P:Int)) →
      Matches (q (n+2) d) (evolve 493 seed (P - 1)) (x0 + 2 * (P:Int)) (y0 + 2 * (P:Int)) →
      Matches (q (n+3) σ) (evolve 493 seed (P - 1)) x0 y0 := by
    intro σ a b c d e x0 y0 ha hb hc hd
    rw [e, matches_node]
    exact ⟨ha, hb.congr (by omega) rfl, hc.congr rfl (by omega), hd.congr (by omega) (by omega)⟩
  rw [show (2:Nat)^(n+2) = 2 * P by omega]
  rw [show (2:Nat)^(n+2) = 2 * P by omega] at go
  rw [w, matches_node]
  have hh : (2:Nat)^(n+2) = 2 * P := by omega
  refine ⟨go _ s0 (-3 * (P:Int)) (-3 * (P:Int)) _ _ (q3 _ _ _ _ _ v0 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega),
    go _ s1 (-(P:Int)) (-3 * (P:Int)) _ _ (q3 _ _ _ _ _ v1 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega),
    go _ s2 (-3 * (P:Int)) (-(P:Int)) _ _ (q3 _ _ _ _ _ v2 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega),
    go _ s3 (-(P:Int)) (-(P:Int)) _ _ (q3 _ _ _ _ _ v3 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega)⟩
  all_goals first
    | exact ih.congr (by omega) (by omega)
    | (apply off; intro x y hx hy; omega)

/-- **Every scale.**  The window at time `2^n - 1` is the block named by the certificate. -/
theorem window : ∀ n, Window (n+1) := by
  intro n
  induction n with
  | zero => exact window_one
  | succ n ih => exact window_succ n ih

end C493

/-! Populations: the incidence recurrence and its annihilator `x(x-1)(x-2)(x-3)(x-4)`.  No Mathlib. -/
namespace C493
open HL HL.Quad

def qpop : {n : Nat} → Quad n → Nat
  | _, leaf b => b.toNat
  | _, node a b c d => qpop a + qpop b + qpop c + qpop d

def popV (L s : Nat) : Nat :=
  if L = 1 then (bit s 0).toNat + (bit s 1).toNat + (bit s 2).toNat + (bit s 3).toNat
  else popEntry L s

def popChk (L s : Nat) : Bool :=
  Nat.blt (ch L s 0) (size (L-1)) && Nat.blt (ch L s 1) (size (L-1)) &&
  Nat.blt (ch L s 2) (size (L-1)) && Nat.blt (ch L s 3) (size (L-1)) &&
  Nat.beq (popV L s) (popV (L-1) (ch L s 0) + popV (L-1) (ch L s 1) +
    popV (L-1) (ch L s 2) + popV (L-1) (ch L s 3))

set_option maxRecDepth 100000 in
theorem pc2 : allBelow (size 2) (popChk 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc3 : allBelow (size 3) (popChk 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc4 : allBelow (size 4) (popChk 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc5 : allBelow (size 5) (popChk 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc6 : allBelow (size 6) (popChk 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc7 : allBelow (size 7) (popChk 7) = true := by decide +kernel

theorem pop_step (L s : Nat)
    (h : popChk (L+2) s = true)
    (ih : ∀ t, t < size (L+1) → qpop (q (L+1) t) = popV (L+1) t) :
    qpop (q (L+2) s) = popV (L+2) s := by
  simp only [popChk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e : L + 2 - 1 = L + 1 := rfl
  rw [e] at h0 h1 h2 h3 h4
  rw [Nat.eq_of_beq_eq_true h4, q_node]
  simp only [qpop]
  rw [ih _ h0, ih _ h1, ih _ h2, ih _ h3]

theorem pop1 : ∀ s, s < size 1 → qpop (q 1 s) = popV 1 s := fun _ _ => rfl

theorem p2 (s) (h : s < size 2) : qpop (q 2 s) = popV 2 s :=
  pop_step 0 s (allBelow_spec pc2 s h) pop1
theorem p3 (s) (h : s < size 3) : qpop (q 3 s) = popV 3 s :=
  pop_step 1 s (allBelow_spec pc3 s h) p2
theorem p4 (s) (h : s < size 4) : qpop (q 4 s) = popV 4 s :=
  pop_step 2 s (allBelow_spec pc4 s h) p3
theorem p5 (s) (h : s < size 5) : qpop (q 5 s) = popV 5 s :=
  pop_step 3 s (allBelow_spec pc5 s h) p4
theorem p6 (s) (h : s < size 6) : qpop (q 6 s) = popV 6 s :=
  pop_step 4 s (allBelow_spec pc6 s h) p5
theorem p7 (s) (h : s < size 7) : qpop (q 7 s) = popV 7 s :=
  pop_step 5 s (allBelow_spec pc7 s h) p6

/-! ### The uniform levels -/

def V (i s : Nat) : Nat := vecV i s

def sumCh (f : Nat → Nat) (s : Nat) : Nat := f (ch 8 s 0) + f (ch 8 s 1) + f (ch 8 s 2) + f (ch 8 s 3)

def vecChk (s : Nat) : Bool :=
  Nat.blt (ch 8 s 0) size8 && Nat.blt (ch 8 s 1) size8 && Nat.blt (ch 8 s 2) size8 &&
  Nat.blt (ch 8 s 3) size8 &&
  Nat.beq (V 0 s) (popV 7 s) &&
  Nat.beq (V 1 s) (sumCh (V 0) s) && Nat.beq (V 2 s) (sumCh (V 1) s) &&
  Nat.beq (V 3 s) (sumCh (V 2) s) && Nat.beq (V 4 s) (sumCh (V 3) s) &&
  Nat.beq (V 5 s) (sumCh (V 4) s) &&
  Nat.beq (V 5 s + 35 * V 3 s + 24 * V 1 s) (10 * V 4 s + 50 * V 2 s)

set_option maxRecDepth 100000 in
theorem vc : allBelow size8 vecChk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nu_facts :
    size 7 = size8 ∧ nuSym < size8 ∧ nuAt 6 = nuSym ∧
    V 4 nuSym + 35 * V 2 nuSym + 24 * V 0 nuSym = 10 * V 3 nuSym + 50 * V 1 nuSym ∧
    V 0 nuSym = 15227 ∧ V 1 nuSym = 61099 ∧ V 2 nuSym = 244627 ∧ V 3 nuSym = 978427 := by
  decide +kernel

/-- Population of symbol `s` at level `7 + j`. -/
def w (j s : Nat) : Nat := qpop (q (j+7) s)

theorem vc_spec (s : Nat) (h : s < size8) :
    (ch 8 s 0 < size8 ∧ ch 8 s 1 < size8 ∧ ch 8 s 2 < size8 ∧ ch 8 s 3 < size8) ∧
    V 0 s = popV 7 s ∧ V 1 s = sumCh (V 0) s ∧ V 2 s = sumCh (V 1) s ∧ V 3 s = sumCh (V 2) s ∧
    V 4 s = sumCh (V 3) s ∧ V 5 s = sumCh (V 4) s ∧
    V 5 s + 35 * V 3 s + 24 * V 1 s = 10 * V 4 s + 50 * V 2 s := by
  have k := allBelow_spec vc s h
  simp only [vecChk, Bool.and_eq_true, Nat.blt_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, r⟩ := k
  exact ⟨⟨c0, c1, c2, c3⟩, Nat.eq_of_beq_eq_true a0, Nat.eq_of_beq_eq_true a1,
    Nat.eq_of_beq_eq_true a2, Nat.eq_of_beq_eq_true a3, Nat.eq_of_beq_eq_true a4,
    Nat.eq_of_beq_eq_true a5, Nat.eq_of_beq_eq_true r⟩

theorem w_succ (j s : Nat) : w (j+1) s = sumCh (w j) s := by
  unfold w sumCh
  rw [show j + 1 + 7 = (j+6)+2 from rfl, q_node]
  rfl

theorem sumCh_congr {f g : Nat → Nat} (h : ∀ t, t < size8 → f t = g t) (s : Nat) (hs : s < size8) :
    sumCh f s = sumCh g s := by
  obtain ⟨⟨c0, c1, c2, c3⟩, -⟩ := vc_spec s hs
  unfold sumCh; rw [h _ c0, h _ c1, h _ c2, h _ c3]

theorem w0 (s) (h : s < size8) : w 0 s = V 0 s := by
  rw [(vc_spec s h).2.1]
  exact p7 s (by rw [nu_facts.1]; exact h)

theorem w_next (j : Nat) (f g : Nat → Nat) (ih : ∀ t, t < size8 → w j t = f t)
    (hg : ∀ s, s < size8 → g s = sumCh f s) : ∀ s, s < size8 → w (j+1) s = g s := by
  intro s hs
  rw [w_succ, hg s hs]
  exact sumCh_congr ih s hs

theorem w1 : ∀ s, s < size8 → w 1 s = V 1 s := w_next 0 _ _ w0 fun s h => (vc_spec s h).2.2.1
theorem w2 : ∀ s, s < size8 → w 2 s = V 2 s := w_next 1 _ _ w1 fun s h => (vc_spec s h).2.2.2.1
theorem w3 : ∀ s, s < size8 → w 3 s = V 3 s := w_next 2 _ _ w2 fun s h => (vc_spec s h).2.2.2.2.1
theorem w4 : ∀ s, s < size8 → w 4 s = V 4 s := w_next 3 _ _ w3 fun s h => (vc_spec s h).2.2.2.2.2.1
theorem w5 : ∀ s, s < size8 → w 5 s = V 5 s := w_next 4 _ _ w4 fun s h => (vc_spec s h).2.2.2.2.2.2.1

theorem rec_all : ∀ (j s : Nat), s < size8 →
    w (j+5) s + 35 * w (j+3) s + 24 * w (j+1) s = 10 * w (j+4) s + 50 * w (j+2) s := by
  intro j
  induction j with
  | zero =>
    intro s h
    simp only [Nat.zero_add]
    rw [w1 s h, w2 s h, w3 s h, w4 s h, w5 s h]
    exact (vc_spec s h).2.2.2.2.2.2.2
  | succ j ih =>
    intro s h
    obtain ⟨⟨c0, c1, c2, c3⟩, -⟩ := vc_spec s h
    have h0 := ih _ c0
    have h1 := ih _ c1
    have h2 := ih _ c2
    have h3 := ih _ c3
    rw [show j+1+5 = (j+5)+1 by omega, show j+1+3 = (j+3)+1 by omega,
      show j+1+1 = (j+1)+1 from rfl, show j+1+4 = (j+4)+1 by omega,
      show j+1+2 = (j+2)+1 by omega, w_succ (j+5), w_succ (j+3), w_succ (j+1), w_succ (j+4),
      w_succ (j+2)]
    unfold sumCh
    omega

/-- The weight of the initial symbol `nu` obeys the order-four recurrence at every level. -/
theorem rec_nu (j : Nat) :
    w (j+4) nuSym + 35 * w (j+2) nuSym + 24 * w j nuSym
      = 10 * w (j+3) nuSym + 50 * w (j+1) nuSym := by
  have h := nu_facts.2.1
  cases j with
  | zero =>
    simp only [Nat.zero_add]
    rw [w0 _ h, w1 _ h, w2 _ h, w3 _ h, w4 _ h]
    exact nu_facts.2.2.2.1
  | succ j =>
    rw [show j+1+4 = j+5 by omega, show j+1+2 = j+3 by omega, show j+1+3 = j+4 by omega,
      show j+1+1 = j+2 by omega]
    exact rec_all j _ h

theorem init_nu :
    w 0 nuSym = 15227 ∧ w 1 nuSym = 61099 ∧ w 2 nuSym = 244627 ∧ w 3 nuSym = 978427 := by
  have h := nu_facts.2.1
  obtain ⟨-, -, -, -, a, b, c, d⟩ := nu_facts
  exact ⟨(w0 _ h).trans a, (w1 _ h).trans b, (w2 _ h).trans c, (w3 _ h).trans d⟩

end C493

namespace Blomberg493
open OMA.S_oeis_a272544

def background : ℕ → Bool
  | 0 => false
  | t+1 => !(background t)

theorem outside (t : ℕ) (i j : ℤ)
    (h : i < -(t : ℤ) ∨ (t : ℤ) < i ∨ j < -(t : ℤ) ∨ (t : ℤ) < j) :
    cell 493 t i j = background t := by
  induction t generalizing i j with
  | zero =>
    simp only [cell, background, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    try simp only [Int.natCast_succ] at h
    simp only [cell, background]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    cases background t <;> decide

theorem background_odd (m : ℕ) : background (2*m+1) = true := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega, background, background, ih]
    rfl

def blockCount (t w : ℕ) (x y : ℤ) : ℕ :=
  ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w,
    if cell 493 t (x + i) (y + j) then 1 else 0

theorem padded_count (t : ℕ) (hb : background t = true) :
    blockCount t (2*t+2) (-(t:ℤ)-1) (-(t:ℤ)-1) =
    onCount 493 t + (4*t+3) := by
  let N := 2*t+1
  let f := fun i j : ℕ => if cell 493 t (-(t:ℤ)-1+i) (-(t:ℤ)-1+j) then 1 else 0
  have firstrow (j : ℕ) : f 0 j = 1 := by
    have h := (outside t (-(t:ℤ)-1+(0:ℕ)) (-(t:ℤ)-1+j) (Or.inl (by omega))).trans hb
    simp [f] at h ⊢
    exact h
  have firstcol (i : ℕ) : f i 0 = 1 := by
    have h := (outside t (-(t:ℤ)-1+i) (-(t:ℤ)-1+(0:ℕ)) (Or.inr (Or.inr (Or.inl (by omega))))).trans hb
    simp [f] at h ⊢
    exact h
  have interior (i j : ℕ) : f (i+1) (j+1) =
      if cell 493 t ((i:ℤ)-t) ((j:ℤ)-t) then 1 else 0 := by
    simp only [f]
    rw [show -(t:ℤ)-1+((i+1:ℕ):ℤ)=i-t by omega, show -(t:ℤ)-1+((j+1:ℕ):ℤ)=j-t by omega]
  change (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), f i j) = _
  rw [Finset.sum_range_succ']
  simp_rw [Finset.sum_range_succ', firstcol, firstrow, interior]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, mul_one, N, onCount]
  omega

theorem dyadic_count (m : ℕ) :
    blockCount (2^(m+1)-1) (2^(m+2)) (-((2^(m+1):ℕ):ℤ)) (-((2^(m+1):ℕ):ℤ)) =
    onCount 493 (2^(m+1)-1) + (2^(m+3)-1) := by
  have hp : 0 < 2^m := Nat.pow_pos (by decide)
  have hh : 0 < 2^(m+1) := Nat.pow_pos (by decide)
  have ha : 2^(m+1)-1 = 2*(2^m-1)+1 := by rw [pow_succ]; omega
  have hb : background (2^(m+1)-1) = true := ha ▸ background_odd _
  have hw : 2^(m+2) = 2*(2^(m+1)-1)+2 := by rw [pow_succ (2:ℕ) (m+1)]; omega
  have hc : -((2^(m+1):ℕ):ℤ) = -((2^(m+1)-1:ℕ):ℤ)-1 := by omega
  have he : 4*(2^(m+1)-1)+3 = 2^(m+3)-1 := by
    rw [pow_succ (2:ℕ) (m+2), pow_succ (2:ℕ) (m+1)]
    omega
  rw [hw,hc,padded_count _ hb,he]

end Blomberg493

namespace Blomberg493
open HL hiding cell
open OMA.S_oeis_a272544

abbrev HGrid := HL.Grid

private theorem same_cell (t : Nat) : HL.cell 493 t = cell 493 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x y
    simp only [HL.cell, cell, ih]

private def total (g : HGrid) (w : ℕ) (x y : ℤ) : ℕ :=
  ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, (g (x+i) (y+j)).toNat

private theorem total_double (g : HGrid) (w : ℕ) (x y : ℤ) :
    total g (w+w) x y =
    total g w x y + total g w (x+w) y + total g w x (y+w) + total g w (x+w) (y+w) := by
  simp only [total, Finset.sum_range_add, Finset.sum_add_distrib, Int.natCast_add, add_assoc] <;> omega

theorem population_matches {n : ℕ} (q : Quad n) (g : HGrid) (x y : ℤ) (hm : Matches q g x y) :
    HL.pop q = total g (2^n) x y := by
  induction q generalizing x y with
  | leaf b =>
    have eq := hm 0 0 (by decide) (by decide)
    simpa [total, HL.pop, Quad.get] using congrArg Bool.toNat eq
  | @node n a b c d iha ihb ihc ihd =>
    obtain ⟨ha,hb,hc,hd⟩ := (matches_node ..).mp hm
    rw [HL.pop, iha _ _ ha, ihb _ _ hb, ihc _ _ hc, ihd _ _ hd,
      show 2^(n+1)=2^n+2^n by rw [pow_succ]; omega, total_double]

theorem pop_count (n t : ℕ) (q : Quad n) (x y : ℤ) (hm : Matches q (cell 493 t) x y) :
    HL.pop q = blockCount t (2^n) x y := by
  rw [population_matches q _ x y hm]
  unfold total blockCount
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases cell 493 t (x+i) (y+j) <;> rfl

theorem run_pop (m : ℕ) :
    HL.pop (HL.N 493 (m+1)) = onCount 493 (2^(m+1)-1) + (2^(m+3)-1) := by
  have h := HL.run_correct 493 (m+1)
  rw [← HL.cell_eq_evolve, same_cell] at h
  exact (pop_count _ _ _ _ _ h).trans (dyadic_count m)

end Blomberg493

namespace Blomberg493
open OMA.S_oeis_a272544

def poly493 (k : ℕ) : ℤ :=
  2142 * 4^(k+3) + 196 * 3^(k+2) - 531 * 2^(k+3) + 144 + 9*(2^(k+8)-1)

theorem poly493_rec (k : ℕ) :
    poly493 (k+4) = 10*poly493 (k+3) - 35*poly493 (k+2) + 50*poly493 (k+1) - 24*poly493 k := by
  simp only [poly493, pow_add]
  ring

theorem pop_polynomial (v : ℕ → ℤ) (v0 : v 0 = 15227) (v1 : v 1 = 61099)
    (v2 : v 2 = 244627) (v3 : v 3 = 978427)
    (hr : ∀ k, v (k+4) = 10*v (k+3) - 35*v (k+2) + 50*v (k+1) - 24*v k) :
    ∀ k, 9*v k = poly493 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [v0]; decide
    | 1 => rw [v1]; decide
    | 2 => rw [v2]; decide
    | 3 => rw [v3]; decide
    | k+4 =>
      rw [hr k, poly493_rec k, ← ih (k+3) (by omega), ← ih (k+2) (by omega),
        ← ih (k+1) (by omega), ← ih k (by omega)]
      ring

theorem catalogue_formula
    (hc : ∀ k : ℕ, 9 * (HL.pop (HL.N 493 (k+6)) : ℤ) = poly493 k)
    (n : ℕ) (hn : 6 ≤ n) :
    ((onCount 493 (2^n-1) : ℕ) : ℚ) =
      (2142* (4:ℚ)^(n-3) + 196*(3:ℚ)^(n-4) - 531*(2:ℚ)^(n-3) + 144)/9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 6 k]
  have h := hc k
  have hp := run_pop (k+5)
  have hpow : (1:ℕ) ≤ 2^(k+8) := Nat.one_le_pow _ _ (by decide)
  change HL.pop (HL.N 493 (k+6)) = onCount 493 (2^(k+6)-1) + (2^(k+8)-1) at hp
  rw [hp] at h
  simp only [poly493, Nat.cast_add, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  have h' : 9 * (onCount 493 (2^(k+6)-1) : ℤ) =
      2142* (4:ℤ)^(k+3) + 196*(3:ℤ)^(k+2) - 531*(2:ℤ)^(k+3) + 144 := by omega
  rw [show k+6-3=k+3 by omega, show k+6-4=k+2 by omega]
  apply (eq_div_iff (by norm_num : (9:ℚ) ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast h'

end Blomberg493

namespace Blomberg493
open C493
open OMA.S_oeis_a272544

private theorem pop_same {n : ℕ} (z : HL.Quad n) : C493.qpop z = HL.pop z := by
  induction z with
  | leaf b => rfl
  | node a b c d ha hb hc hd => simp only [C493.qpop, HL.pop, ha, hb, hc, hd]

private theorem dyadic_population (k : ℕ) : w k nuSym = HL.pop (HL.N 493 (k+6)) := by
  have hn : nuAt (k+6) = nuSym := by
    cases k with
    | zero => exact nu_facts.2.2.1
    | succ k => exact nuAt_high k
  have h := C493.window (k+5)
  unfold Window at h
  rw [hn] at h
  have hc : ∀ t, HL.cell 493 t = OMA.S_oeis_a272544.cell 493 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => funext x y; simp only [HL.cell, OMA.S_oeis_a272544.cell, ih]
  rw [hc] at h
  rw [w, pop_same]
  exact ((pop_count _ _ _ _ _ h).trans (dyadic_count (k+5))).trans (run_pop (k+5)).symm

theorem rule493 (n : ℕ) (hn : 6 ≤ n) :
    ((onCount 493 (2^n-1) : ℕ) : ℚ) =
      (2142* (4:ℚ)^(n-3) + 196*(3:ℚ)^(n-4) - 531*(2:ℚ)^(n-3) + 144)/9 := by
  apply catalogue_formula _ n hn
  intro k
  rw [← dyadic_population]
  obtain ⟨a,b,c,d⟩ := init_nu
  apply pop_polynomial (fun j => (w j nuSym : ℤ)) (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast c) (by exact_mod_cast d) _ k
  intro j
  have hj := rec_nu j
  omega

end Blomberg493

theorem OMA.solution : type_of% @OMA.S_oeis_a272544.main := Blomberg493.rule493
