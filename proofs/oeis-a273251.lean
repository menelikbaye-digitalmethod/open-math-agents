import OMAStatements.S_oeis_a273251

open OMA.S_oeis_a273251 PowerSeries

namespace Scale619

/- Each state reads one binary digit from the time and both absolute spatial coordinates.
The local certificate below verifies the two automata from the initial condition. -/
def transitions : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 1, 1, 2, 3, 3, 4], #[1, 1, 1, 1, 4, 4, 4, 4], #[5, 6, 7, 4, 5, 8, 9, 10], #[3, 4, 4, 4, 2, 3, 3, 4], #[4, 4, 4, 4, 4, 4, 4, 4], #[5, 11, 12, 13, 5, 11, 12, 13], #[5, 6, 14, 4, 5, 8, 14, 15], #[5, 14, 7, 4, 5, 14, 9, 16], #[5, 11, 14, 17, 5, 11, 18, 19], #[5, 14, 12, 20, 5, 18, 12, 21], #[4, 15, 16, 4, 10, 22, 23, 10], #[5, 11, 24, 13, 5, 11, 24, 13], #[5, 24, 12, 13, 5, 24, 12, 13], #[13, 25, 26, 13, 13, 25, 26, 13], #[5, 14, 14, 4, 5, 14, 14, 4], #[4, 15, 4, 4, 15, 22, 4, 15]],
  #[#[4, 4, 16, 4, 16, 4, 23, 16], #[27, 25, 4, 17, 27, 25, 28, 19], #[5, 14, 14, 28, 5, 18, 18, 29], #[27, 25, 30, 13, 31, 25, 32, 13], #[33, 4, 26, 20, 33, 28, 26, 21], #[33, 34, 26, 13, 35, 36, 26, 13], #[37, 25, 4, 17, 38, 11, 39, 19], #[40, 4, 26, 20, 41, 39, 12, 21], #[5, 24, 24, 13, 5, 24, 24, 13], #[5, 11, 24, 13, 5, 11, 24, 13], #[5, 24, 12, 13, 5, 24, 12, 13], #[27, 25, 4, 27, 27, 25, 4, 27], #[4, 4, 4, 28, 4, 28, 28, 29], #[4, 34, 30, 13, 10, 36, 32, 13], #[4, 42, 30, 13, 16, 42, 32, 13], #[27, 25, 16, 27, 31, 25, 23, 31]],
  #[#[40, 42, 26, 13, 41, 43, 12, 13], #[33, 4, 26, 33, 33, 4, 26, 33], #[4, 34, 42, 13, 15, 36, 42, 13], #[33, 15, 26, 33, 35, 22, 26, 35], #[37, 25, 42, 13, 38, 11, 43, 13], #[37, 25, 4, 27, 38, 11, 3, 27], #[5, 11, 7, 27, 5, 11, 9, 31], #[3, 4, 4, 28, 2, 39, 39, 29], #[40, 4, 26, 33, 41, 3, 12, 33], #[5, 6, 12, 33, 5, 8, 12, 35], #[4, 42, 42, 13, 4, 42, 42, 13], #[3, 42, 42, 13, 2, 43, 43, 13]]]

def outputs : Array Bool := #[true, false, true, false, true, true, false, false, true, true, true, true, true, true, false, true, true, true, false, true, true, true, false, false, false, false, false, true, true, true, true, true, false, true, true, true, false, false, true, false, false, true, true, false]

def lit (q : ℕ) := outputs[q]?.getD false

def code (t x y : Bool) := 4*t.toNat+2*x.toNat+y.toNat

def go (q : ℕ) (t x y : Bool) : ℕ :=
  (((transitions[q/16]?.getD #[])[q%16]?.getD #[])[code t x y]?).getD 0

def digit (n : ℕ) (b : Bool) : ℕ := 2*n+b.toNat

def prev (n : ℕ) : ℕ := if n=0 then 1 else n-1

lemma digit_half (n : ℕ) (b : Bool) : digit n b / 2 = n := by
  cases b <;> simp [digit] <;> omega

lemma digit_parity (n : ℕ) (b : Bool) : (digit n b % 2 == 1) = b := by
  cases b <;> simp [digit] <;> omega

lemma digit_zero (n : ℕ) (b : Bool) : (digit n b == 0) = ((n == 0) && !b) := by
  cases b <;> simp [digit]

lemma digit_next (n : ℕ) (b : Bool) :
    digit n b + 1 = digit (if b then n+1 else n) (!b) := by
  cases b <;> simp [digit] <;> omega

lemma digit_prev (n : ℕ) (b : Bool) :
    prev (digit n b) = digit (if b || (n == 0) then n else prev n) (!b) := by
  cases n <;> cases b <;> simp [digit,prev] <;> omega

def address : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | w+1,t,x,y => go (address w (t/2) (x/2) (y/2)) (t%2==1) (x%2==1) (y%2==1)

lemma address_digit (w t x y : ℕ) (bt bx by' : Bool) :
    address (w+1) (digit t bt) (digit x bx) (digit y by') =
      go (address w t x y) bt bx by' := by
  simp only [address, digit_half, digit_parity]

structure Local where
  c : ℕ
  next : ℕ
  left : ℕ
  right : ℕ
  down : ℕ
  up : ℕ
  zx : Bool
  zy : Bool
  zt : Bool
  deriving DecidableEq, Inhabited

def position (w t x y : ℕ) : Local :=
  ⟨address (w+1) t x y, address (w+1) (t+1) x y,
   address (w+1) t (prev x) y, address (w+1) t (x+1) y,
   address (w+1) t x (prev y), address (w+1) t x (y+1), x==0,y==0,t==0⟩

def descend (g : Local) (t x y : Bool) : Local :=
  ⟨go g.c t x y, go (if t then g.next else g.c) (!t) x y,
   go (if x || g.zx then g.c else g.left) t (!x) y,
   go (if x then g.right else g.c) t (!x) y,
   go (if y || g.zy then g.c else g.down) t x (!y),
   go (if y then g.up else g.c) t x (!y),
   g.zx && !x, g.zy && !y, g.zt && !t⟩

lemma position_digit (w t x y : ℕ) (bt bx by' : Bool) :
    position (w+1) (digit t bt) (digit x bx) (digit y by') =
      descend (position w t x y) bt bx by' := by
  simp only [position, descend, digit_next, digit_prev, digit_zero, address_digit]
  cases bt <;> cases bx <;> cases by' <;> by_cases hx : x=0 <;> by_cases hy : y=0 <;>
    simp [hx, hy]

def localRule (r : ℕ) (c l h d u : Bool) : Bool :=
  r.testBit (c.toNat + 2*(l.toNat+h.toNat+d.toNat+u.toNat))

def valid (s : Local) : Prop :=
  (s.zt = true → lit s.c = (s.zx && s.zy)) ∧
  lit s.next = localRule 619 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up) ∧
  lit s.next = localRule 635 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up)

instance (s : Local) : Decidable (valid s) := by unfold valid; infer_instance

def L (c nx l r d u : ℕ) (zx zy zt : Bool) : Local := ⟨c, nx, l, r, d, u, zx, zy, zt⟩

def windows : Array (Array (Local)) := #[
  #[L 0 2 1 1 1 1 true true true, L 1 3 1 1 0 1 true false true, L 1 3 0 1 1 1 false true true, L 1 4 1 1 1 1 false false true, L 2 5 3 3 3 3 true true false, L 3 6 4 4 2 4 true false false, L 3 7 2 4 4 4 false true false, L 4 4 3 4 3 4 false false false, L 1 4 1 1 1 1 true false true, L 4 3 4 4 3 4 true false false, L 4 4 4 4 4 4 true false false, L 4 4 4 4 4 4 false false false, L 1 4 1 1 1 1 false true true, L 4 3 3 4 4 4 false true false, L 4 4 4 4 4 4 false true false, L 5 5 7 7 6 6 true true false],
  #[L 6 8 4 4 5 3 true false false, L 7 9 5 3 4 4 false true false, L 4 10 6 4 7 4 false false false, L 5 5 9 9 8 8 true true false, L 8 11 10 10 5 2 true false false, L 9 12 5 2 10 10 false true false, L 10 13 8 3 9 3 false false false, L 3 2 4 4 6 4 true false false, L 4 3 3 4 4 4 false false false, L 2 5 3 3 8 3 true false false, L 3 14 2 4 10 4 false false false, L 3 2 7 4 4 4 false true false, L 4 3 4 4 3 4 false false false, L 2 5 9 3 3 3 false true false, L 3 14 10 4 2 4 false false false, L 5 5 12 12 11 11 true true false],
  #[L 11 11 13 13 5 5 true false false, L 12 12 5 5 13 13 false true false, L 13 13 11 14 12 14 false false false, L 5 5 14 14 11 6 true false false, L 14 14 5 4 13 4 false false false, L 4 15 6 4 14 4 false false false, L 5 5 14 14 11 8 true false false, L 8 11 15 15 5 2 true false false, L 14 14 5 4 13 15 false false false, L 15 17 8 4 14 3 false false false, L 5 5 12 7 14 14 false true false, L 14 14 13 4 5 4 false false false, L 4 16 14 4 7 4 false false false, L 5 5 12 9 14 14 false true false, L 14 14 13 16 5 4 false false false, L 9 12 5 2 16 16 false true false],
  #[L 16 20 14 3 9 4 false false false, L 4 4 14 4 14 4 false false false, L 4 15 15 4 4 4 false false false, L 4 16 4 4 16 4 false false false, L 13 13 11 18 12 18 false false false, L 5 5 14 14 11 11 true false false, L 11 11 17 17 5 5 true false false, L 14 18 5 4 13 17 false false false, L 17 19 11 15 14 7 false false false, L 5 5 18 18 11 11 true false false, L 11 11 19 19 5 5 true false false, L 18 24 5 10 13 19 false false false, L 19 13 11 22 18 9 false false false, L 5 5 12 12 14 14 false true false, L 14 18 13 20 5 4 false false false, L 12 12 5 5 20 20 false true false],
  #[L 20 21 14 6 12 16 false false false, L 5 5 12 12 18 18 false true false, L 18 24 13 21 5 10 false false false, L 12 12 5 5 21 21 false true false, L 21 13 18 8 12 23 false false false, L 4 10 14 16 14 15 false false false, L 15 22 17 4 4 3 false false false, L 16 23 4 3 20 4 false false false, L 4 10 15 4 16 4 false false false, L 10 13 18 23 18 22 false false false, L 22 25 19 10 10 2 false false false, L 23 26 10 2 21 10 false false false, L 10 13 22 3 23 3 false false false, L 3 7 2 4 15 4 false false false, L 5 5 7 7 11 6 true false false, L 7 9 5 3 17 4 false false false],
  #[L 5 5 9 9 11 8 true false false, L 9 12 5 2 19 10 false false false, L 3 2 7 4 15 4 false false false, L 2 5 9 3 22 3 false false false, L 3 6 16 4 2 4 false false false, L 5 5 12 7 6 6 false true false, L 6 8 20 4 5 3 false false false, L 5 5 12 9 8 8 false true false, L 8 11 21 10 5 2 false false false, L 3 2 16 4 6 4 false false false, L 2 5 23 3 8 3 false false false, L 13 13 11 24 12 24 false false false, L 5 5 24 24 11 11 true false false, L 24 24 5 13 13 13 false false false, L 13 13 11 25 24 12 false false false, L 5 5 12 12 24 24 false true false],
  #[L 24 24 13 13 5 13 false false false, L 13 13 24 11 12 26 false false false, L 13 13 24 26 24 25 false false false, L 25 25 13 13 13 5 false false false, L 26 26 13 5 13 13 false false false, L 13 13 25 14 26 14 false false false, L 5 5 12 12 11 11 true false false, L 12 12 5 5 13 13 false false false, L 5 5 12 14 25 14 false false false, L 13 13 11 14 12 18 false false false, L 18 24 5 15 13 19 false false false, L 14 14 13 4 5 15 false false false, L 4 15 14 4 14 15 false false false, L 15 27 18 4 14 22 false false false, L 22 25 19 15 15 2 false false false, L 4 4 15 4 4 15 false false false],
  #[L 15 17 22 4 4 3 false false false, L 5 5 12 12 11 11 false true false, L 11 11 13 13 5 5 false false false, L 5 5 26 14 11 14 false false false, L 13 13 11 18 12 14 false false false, L 14 14 5 16 13 4 false false false, L 18 24 13 21 5 16 false false false, L 4 16 14 16 14 4 false false false, L 16 33 14 23 18 4 false false false, L 4 4 4 16 16 4 false false false, L 23 26 16 2 21 16 false false false, L 16 20 4 3 23 4 false false false, L 13 13 25 18 26 18 false false false, L 13 13 11 14 12 24 false false false, L 24 24 5 27 13 13 false false false, L 14 14 13 4 5 27 false false false],
  #[L 4 28 14 4 14 28 false false false, L 27 27 24 4 14 25 false false false, L 25 25 13 17 27 5 false false false, L 4 28 27 4 4 17 false false false, L 17 19 25 15 4 7 false false false, L 27 27 24 28 14 25 false false false, L 25 25 13 19 27 5 false false false, L 28 30 27 15 4 19 false false false, L 19 13 25 22 28 9 false false false, L 13 13 11 18 12 24 false false false, L 24 24 5 31 13 13 false false false, L 14 18 13 28 5 27 false false false, L 14 18 5 4 13 28 false false false, L 28 29 14 15 14 30 false false false, L 5 5 12 18 25 18 false false false, L 18 24 13 29 5 31 false false false],
  #[L 18 24 5 10 13 29 false false false, L 29 13 18 22 18 32 false false false, L 27 31 24 30 14 25 false false false, L 25 25 13 13 27 5 false false false, L 30 32 27 37 28 13 false false false, L 13 13 25 25 30 12 false false false, L 31 13 24 32 18 25 false false false, L 25 25 13 13 31 5 false false false, L 32 26 31 38 29 13 false false false, L 13 13 25 11 32 12 false false false, L 13 13 11 24 12 14 false false false, L 14 14 5 33 13 4 false false false, L 4 28 14 28 14 4 false false false, L 24 24 13 13 5 33 false false false, L 33 33 14 26 24 4 false false false, L 4 28 4 20 33 4 false false false],
  #[L 26 26 33 5 13 20 false false false, L 20 21 4 6 26 16 false false false, L 33 33 14 26 24 28 false false false, L 28 34 4 21 33 16 false false false, L 26 26 33 5 13 21 false false false, L 21 13 28 8 26 23 false false false, L 13 13 11 24 12 18 false false false, L 14 18 13 28 5 4 false false false, L 14 18 5 33 13 28 false false false, L 28 29 14 34 14 16 false false false, L 5 5 26 18 11 18 false false false, L 18 24 13 29 5 10 false false false, L 18 24 5 35 13 29 false false false, L 29 13 18 36 18 23 false false false, L 24 24 13 13 5 35 false false false, L 33 35 14 26 24 34 false false false],
  #[L 34 36 28 13 33 40 false false false, L 26 26 33 5 13 13 false false false, L 13 13 34 11 26 26 false false false, L 35 13 18 26 24 36 false false false, L 36 25 29 13 35 41 false false false, L 26 26 35 5 13 13 false false false, L 13 13 36 11 26 12 false false false, L 4 15 4 4 4 15 false false false, L 4 16 4 16 4 4 false false false, L 15 37 28 4 4 22 false false false, L 16 40 4 23 28 4 false false false, L 15 22 28 4 4 37 false false false, L 16 23 4 40 28 4 false false false, L 22 25 29 10 10 38 false false false, L 23 26 10 41 29 10 false false false, L 10 13 22 39 23 39 false false false],
  #[L 37 38 30 4 15 25 false false false, L 25 11 13 17 37 5 false false false, L 4 39 37 4 4 17 false false false, L 38 5 32 39 22 11 false false false, L 11 11 13 19 38 5 false false false, L 39 24 38 10 10 19 false false false, L 19 13 11 22 39 9 false false false, L 40 41 16 26 34 4 false false false, L 4 39 4 20 40 4 false false false, L 26 12 40 5 13 20 false false false, L 41 5 23 12 36 39 false false false, L 39 24 10 21 41 10 false false false, L 12 12 41 5 13 21 false false false, L 21 13 39 8 12 23 false false false, L 4 10 4 16 4 15 false false false, L 10 13 39 23 39 22 false false false],
  #[L 5 5 12 7 25 14 false false false, L 5 5 12 9 25 14 false false false, L 9 12 5 2 19 16 false false false, L 5 5 12 12 25 14 false false false, L 12 12 5 5 13 20 false false false, L 5 5 12 12 25 18 false false false, L 12 12 5 5 13 21 false false false, L 5 5 12 7 25 6 false false false, L 5 5 12 9 11 8 false false false, L 5 5 26 14 11 6 false false false, L 5 5 26 14 11 8 false false false, L 8 11 21 15 5 2 false false false, L 5 5 26 14 11 11 false false false, L 11 11 13 17 5 5 false false false, L 5 5 26 18 11 11 false false false, L 11 11 13 19 5 5 false false false],
  #[L 5 5 26 7 11 6 false false false, L 13 13 25 24 26 24 false false false, L 5 5 12 24 25 24 false false false, L 13 13 24 25 24 26 false false false, L 13 13 25 11 26 12 false false false, L 5 5 26 24 11 24 false false false, L 5 5 26 24 25 11 false false false, L 5 5 26 12 25 24 false false false, L 5 5 12 12 25 24 false false false, L 5 5 12 12 11 11 false false false, L 13 13 25 14 26 18 false false false, L 18 24 5 15 13 29 false false false, L 22 25 29 15 15 38 false false false, L 15 27 22 4 4 39 false false false, L 39 24 38 15 15 19 false false false, L 15 27 39 4 4 22 false false false],
  #[L 5 5 26 24 11 11 false false false, L 13 13 25 18 26 14 false false false, L 18 24 13 29 5 16 false false false, L 23 26 16 41 29 16 false false false, L 16 33 4 39 23 4 false false false, L 39 24 16 21 41 16 false false false, L 16 33 4 23 39 4 false false false, L 13 13 25 14 26 24 false false false, L 4 28 4 4 4 28 false false false, L 25 25 13 27 27 5 false false false, L 4 4 27 4 4 27 false false false, L 27 27 25 4 4 24 false false false, L 24 24 5 27 27 13 false false false, L 27 27 24 4 4 25 false false false, L 27 27 24 28 4 25 false false false, L 27 27 25 28 4 24 false false false],
  #[L 24 24 5 31 27 13 false false false, L 4 28 27 28 4 27 false false false, L 28 29 4 15 4 30 false false false, L 4 4 4 28 4 28 false false false, L 28 42 27 29 4 31 false false false, L 28 30 4 15 4 29 false false false, L 29 13 28 22 28 32 false false false, L 27 31 24 30 4 25 false false false, L 31 13 24 32 28 25 false false false, L 13 13 25 18 26 24 false false false, L 4 28 4 28 4 4 false false false, L 4 4 14 28 14 28 false false false, L 28 34 4 29 4 16 false false false, L 4 10 14 30 14 34 false false false, L 34 36 28 13 4 40 false false false, L 30 32 4 37 28 13 false false false],
  #[L 13 13 34 25 30 26 false false false, L 10 13 18 32 18 36 false false false, L 36 25 29 13 10 41 false false false, L 32 26 10 38 29 13 false false false, L 13 13 36 11 32 12 false false false, L 27 27 25 42 4 24 false false false, L 4 16 27 16 4 27 false false false, L 24 24 5 13 27 13 false false false, L 4 16 4 30 4 42 false false false, L 42 42 27 13 4 13 false false false, L 13 13 42 25 30 26 false false false, L 16 40 4 32 28 42 false false false, L 42 42 27 13 16 13 false false false, L 32 26 16 38 29 13 false false false, L 13 13 42 11 32 26 false false false, L 13 13 24 26 42 25 false false false],
  #[L 27 31 24 16 14 25 false false false, L 16 23 27 40 28 27 false false false, L 27 31 25 42 16 24 false false false, L 31 13 24 23 18 25 false false false, L 25 25 13 31 31 5 false false false, L 23 26 31 41 29 31 false false false, L 31 13 25 43 23 24 false false false, L 24 24 5 13 31 13 false false false, L 40 41 16 26 34 42 false false false, L 42 43 27 13 40 13 false false false, L 26 12 40 5 13 13 false false false, L 13 13 42 11 26 26 false false false, L 41 5 23 12 36 43 false false false, L 43 24 31 13 41 13 false false false, L 12 12 41 5 13 13 false false false, L 13 13 43 11 12 26 false false false],
  #[L 13 13 24 26 43 25 false false false, L 13 13 25 24 26 14 false false false, L 4 4 4 33 33 4 false false false, L 26 26 33 5 13 33 false false false, L 33 33 4 24 26 4 false false false, L 24 24 33 13 5 33 false false false, L 33 33 4 26 24 4 false false false, L 33 33 4 26 24 28 false false false, L 33 33 4 24 26 28 false false false, L 4 28 4 33 33 28 false false false, L 28 29 4 34 4 16 false false false, L 28 42 4 35 33 29 false false false, L 29 13 28 36 28 23 false false false, L 24 24 33 13 5 35 false false false, L 33 35 4 26 24 34 false false false, L 35 13 28 26 24 36 false false false],
  #[L 13 13 25 24 26 18 false false false, L 33 33 4 24 26 42 false false false, L 4 15 4 33 33 15 false false false, L 4 15 4 42 4 34 false false false, L 42 42 4 13 33 13 false false false, L 13 13 34 25 42 26 false false false, L 15 37 28 42 4 36 false false false, L 36 25 29 13 15 41 false false false, L 42 42 15 13 33 13 false false false, L 13 13 36 25 42 12 false false false, L 24 24 33 13 5 13 false false false, L 13 13 42 26 24 25 false false false, L 33 35 14 26 24 15 false false false, L 15 22 28 33 33 37 false false false, L 33 35 15 24 26 42 false false false, L 35 13 18 26 24 22 false false false],
  #[L 22 25 29 35 35 38 false false false, L 26 26 35 5 13 35 false false false, L 35 13 22 24 26 43 false false false, L 37 38 30 42 15 25 false false false, L 25 11 13 13 37 5 false false false, L 42 43 37 13 33 13 false false false, L 13 13 25 25 42 12 false false false, L 38 5 32 43 22 11 false false false, L 11 11 13 13 38 5 false false false, L 43 24 38 13 35 13 false false false, L 13 13 11 25 43 12 false false false, L 24 24 35 13 5 13 false false false, L 13 13 43 26 24 25 false false false, L 25 11 13 27 37 5 false false false, L 4 3 37 4 4 27 false false false, L 38 5 32 3 22 11 false false false],
  #[L 11 11 13 27 38 5 false false false, L 3 7 38 4 15 27 false false false, L 27 27 11 4 3 24 false false false, L 5 5 26 7 25 11 false false false, L 11 11 13 27 5 5 false false false, L 7 9 5 3 17 27 false false false, L 27 31 11 4 7 24 false false false, L 5 5 12 9 11 11 false false false, L 11 11 13 31 5 5 false false false, L 9 12 5 2 19 31 false false false, L 31 13 11 39 9 24 false false false, L 24 24 5 31 31 13 false false false, L 4 39 27 28 3 27 false false false, L 4 39 3 4 4 28 false false false, L 2 5 9 39 22 39 false false false, L 39 24 31 29 2 31 false false false],
  #[L 39 24 2 10 10 29 false false false, L 29 13 39 22 39 32 false false false, L 31 13 24 32 39 25 false false false, L 4 3 4 33 40 4 false false false, L 26 12 40 5 13 33 false false false, L 41 5 23 12 36 3 false false false, L 3 6 16 33 41 4 false false false, L 12 12 41 5 13 33 false false false, L 33 33 3 24 12 4 false false false, L 5 5 26 12 25 6 false false false, L 6 8 20 33 5 3 false false false, L 12 12 5 5 13 33 false false false, L 33 35 6 24 12 4 false false false, L 5 5 12 12 11 8 false false false, L 8 11 21 35 5 2 false false false, L 12 12 5 5 13 35 false false false],
  #[L 35 13 8 24 12 39 false false false, L 4 39 4 28 3 4 false false false, L 4 39 3 33 33 28 false false false, L 2 5 23 39 8 39 false false false, L 39 24 10 29 2 10 false false false, L 39 24 2 35 35 29 false false false, L 29 13 39 36 39 23 false false false, L 24 24 35 13 5 35 false false false, L 35 13 39 26 24 36 false false false, L 39 24 2 15 15 29 false false false, L 39 24 16 29 2 16 false false false, L 28 42 4 10 4 29 false false false, L 28 42 4 29 4 10 false false false, L 4 10 4 30 4 34 false false false, L 10 13 28 32 28 36 false false false, L 27 31 24 16 4 25 false false false],
  #[L 31 13 24 23 28 25 false false false, L 4 4 4 42 4 42 false false false, L 42 42 4 13 4 13 false false false, L 42 42 15 13 4 13 false false false, L 42 42 4 13 16 13 false false false, L 13 13 42 26 42 25 false false false, L 4 10 15 42 16 42 false false false, L 10 13 22 43 23 43 false false false, L 42 43 37 13 4 13 false false false, L 43 24 38 13 10 13 false false false, L 42 43 4 13 40 13 false false false, L 43 24 10 13 41 13 false false false, L 13 13 43 26 43 25 false false false, L 13 13 42 25 42 26 false false false, L 4 16 4 42 16 42 false false false, L 16 33 4 43 23 42 false false false],
  #[L 43 24 16 13 41 13 false false false, L 13 13 42 26 43 25 false false false, L 4 4 27 16 16 27 false false false, L 4 16 27 4 16 27 false false false, L 27 31 25 4 16 24 false false false, L 31 13 25 39 23 24 false false false, L 4 39 27 20 40 27 false false false, L 39 24 31 21 41 31 false false false, L 16 23 27 3 20 27 false false false, L 31 13 24 23 39 25 false false false, L 23 26 31 2 21 31 false false false, L 33 33 3 24 12 42 false false false, L 4 3 4 42 3 42 false false false, L 33 35 6 24 12 42 false false false, L 35 13 8 24 12 43 false false false, L 3 2 16 42 6 42 false false false],
  #[L 42 43 27 13 3 13 false false false, L 42 43 3 13 33 13 false false false, L 2 5 23 43 8 43 false false false, L 43 24 31 13 2 13 false false false, L 43 24 2 13 35 13 false false false, L 13 13 43 25 43 26 false false false, L 33 35 4 26 24 15 false false false, L 35 13 28 26 24 22 false false false, L 4 15 15 42 4 42 false false false, L 15 27 22 42 4 43 false false false, L 43 24 38 13 15 13 false false false, L 13 13 43 26 42 25 false false false, L 4 4 15 33 33 15 false false false, L 4 15 15 33 33 4 false false false, L 33 35 15 24 26 4 false false false, L 35 13 22 24 26 39 false false false],
  #[L 4 39 37 33 33 17 false false false, L 39 24 38 35 35 19 false false false, L 15 22 17 33 33 3 false false false, L 35 13 39 26 24 22 false false false, L 22 25 19 35 35 2 false false false, L 27 27 11 42 3 24 false false false, L 4 3 3 42 4 42 false false false, L 27 31 11 42 7 24 false false false, L 31 13 11 43 9 24 false false false, L 3 2 7 42 15 42 false false false, L 2 5 9 43 22 43 false false false, L 31 13 11 3 9 24 false false false, L 24 24 5 27 31 13 false false false, L 4 3 27 4 3 27 false false false, L 3 14 31 4 2 27 false false false, L 27 27 24 4 3 25 false false false],
  #[L 14 14 13 16 5 27 false false false, L 14 18 13 20 5 27 false false false, L 18 24 13 21 5 31 false false false, L 10 13 8 39 9 39 false false false, L 10 13 39 32 39 36 false false false, L 35 13 8 24 12 3 false false false, L 4 3 3 33 33 4 false false false, L 3 14 2 33 35 4 false false false, L 24 24 35 13 5 33 false false false, L 33 33 3 26 24 4 false false false, L 14 14 5 33 13 15 false false false, L 14 18 5 33 13 17 false false false, L 18 24 5 35 13 19 false false false, L 10 13 28 23 28 22 false false false, L 42 43 3 13 4 13 false false false, L 43 24 2 13 10 13 false false false],
  #[L 42 43 4 13 3 13 false false false, L 43 24 10 13 2 13 false false false, L 43 24 16 13 2 13 false false false, L 4 4 3 42 3 42 false false false, L 4 10 6 42 7 42 false false false, L 10 13 8 43 9 43 false false false, L 43 24 2 13 15 13 false false false, L 31 13 25 3 23 24 false false false, L 35 13 22 24 26 3 false false false]]

def links : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 2, 3, 4, 5, 6, 7], #[8, 8, 3, 3, 9, 10, 11, 11], #[12, 3, 12, 3, 13, 11, 14, 11], #[3, 3, 3, 3, 11, 11, 11, 11], #[15, 16, 17, 18, 19, 20, 21, 22], #[23, 9, 24, 11, 25, 5, 26, 7], #[27, 28, 13, 11, 29, 30, 6, 7], #[11, 11, 11, 11, 7, 11, 11, 11], #[8, 8, 3, 3, 10, 10, 11, 11], #[10, 10, 11, 11, 9, 10, 11, 11], #[10, 10, 11, 11, 10, 10, 11, 11], #[11, 11, 11, 11, 11, 11, 11, 11], #[12, 3, 12, 3, 14, 11, 14, 11], #[14, 11, 14, 11, 13, 11, 14, 11], #[14, 11, 14, 11, 14, 11, 14, 11], #[31, 32, 33, 34, 31, 32, 33, 34]],
  #[#[35, 16, 36, 37, 38, 39, 40, 41], #[42, 43, 17, 44, 45, 46, 47, 48], #[49, 11, 11, 11, 49, 50, 51, 11], #[31, 32, 33, 34, 31, 32, 33, 52], #[53, 54, 55, 56, 57, 58, 59, 60], #[61, 62, 63, 64, 65, 66, 67, 68], #[69, 70, 71, 72, 73, 74, 75, 76], #[23, 9, 24, 11, 25, 5, 77, 7], #[11, 11, 11, 11, 24, 11, 11, 11], #[78, 16, 79, 18, 80, 20, 81, 22], #[82, 28, 24, 11, 83, 30, 26, 7], #[27, 28, 13, 11, 29, 84, 6, 7], #[11, 11, 11, 11, 28, 11, 11, 11], #[85, 86, 17, 18, 87, 88, 21, 22], #[89, 28, 24, 11, 90, 30, 26, 7], #[31, 32, 33, 91, 31, 32, 33, 91]],
  #[#[92, 32, 93, 94, 92, 32, 93, 94], #[95, 96, 33, 97, 95, 96, 33, 97], #[98, 99, 100, 101, 98, 99, 100, 101], #[102, 32, 103, 34, 102, 32, 103, 34], #[104, 43, 36, 49, 104, 43, 36, 49], #[49, 11, 11, 11, 49, 50, 11, 11], #[102, 32, 103, 34, 102, 32, 103, 105], #[53, 54, 55, 56, 57, 58, 106, 60], #[104, 43, 36, 49, 104, 107, 36, 49], #[108, 70, 11, 50, 109, 110, 111, 112], #[113, 114, 33, 34, 113, 114, 33, 34], #[115, 43, 36, 49, 115, 43, 36, 49], #[49, 11, 11, 11, 49, 11, 51, 11], #[113, 114, 33, 34, 113, 114, 33, 116], #[115, 43, 36, 49, 115, 43, 117, 49], #[61, 62, 63, 64, 65, 118, 67, 68]],
  #[#[119, 11, 71, 51, 120, 121, 122, 123], #[49, 11, 11, 11, 49, 11, 11, 11], #[11, 11, 11, 11, 11, 50, 11, 11], #[11, 11, 11, 11, 11, 11, 51, 11], #[98, 99, 100, 101, 98, 99, 100, 124], #[102, 32, 103, 125, 102, 32, 103, 125], #[92, 32, 126, 94, 92, 32, 126, 94], #[104, 127, 36, 49, 104, 127, 36, 128], #[129, 130, 131, 132, 133, 134, 135, 136], #[102, 32, 103, 125, 102, 32, 103, 137], #[92, 32, 126, 94, 92, 32, 138, 94], #[104, 139, 140, 141, 142, 143, 144, 145], #[146, 147, 148, 149, 150, 151, 152, 153], #[113, 114, 33, 154, 113, 114, 33, 154], #[115, 43, 155, 49, 115, 43, 155, 156], #[95, 157, 33, 97, 95, 157, 33, 97]],
  #[#[158, 159, 160, 161, 162, 163, 164, 165], #[113, 114, 33, 154, 113, 114, 33, 166], #[115, 167, 168, 169, 170, 171, 172, 173], #[95, 157, 33, 97, 95, 174, 33, 97], #[175, 176, 177, 178, 179, 180, 181, 182], #[49, 11, 11, 11, 49, 183, 184, 11], #[183, 70, 11, 50, 185, 110, 111, 112], #[184, 11, 71, 51, 186, 121, 122, 123], #[11, 11, 11, 11, 11, 50, 51, 11], #[69, 187, 188, 72, 73, 189, 190, 191], #[192, 193, 194, 132, 195, 196, 197, 198], #[199, 200, 201, 161, 202, 203, 204, 205], #[206, 70, 71, 72, 207, 74, 75, 76], #[82, 28, 24, 11, 83, 30, 77, 7], #[102, 32, 103, 34, 102, 32, 103, 34], #[208, 43, 79, 44, 209, 46, 210, 48]],
  #[#[102, 32, 103, 34, 102, 32, 103, 52], #[211, 62, 212, 64, 213, 66, 214, 68], #[82, 28, 24, 11, 83, 84, 77, 7], #[215, 86, 79, 18, 216, 88, 81, 22], #[89, 28, 24, 11, 90, 84, 26, 7], #[113, 114, 33, 34, 113, 114, 33, 34], #[217, 86, 36, 37, 218, 219, 40, 41], #[113, 114, 33, 34, 113, 114, 33, 52], #[220, 221, 55, 56, 222, 223, 59, 60], #[89, 28, 24, 11, 90, 84, 77, 7], #[224, 86, 79, 18, 216, 88, 81, 22], #[98, 99, 100, 225, 98, 99, 100, 225], #[102, 32, 103, 91, 102, 32, 103, 91], #[226, 96, 93, 227, 226, 96, 93, 227], #[98, 99, 100, 228, 98, 99, 100, 228], #[113, 114, 33, 91, 113, 114, 33, 91]],
  #[#[229, 96, 93, 227, 229, 96, 93, 227], #[98, 99, 100, 228, 98, 99, 100, 228], #[98, 99, 100, 225, 98, 99, 100, 225], #[230, 114, 93, 94, 230, 114, 93, 94], #[231, 96, 103, 97, 231, 96, 103, 97], #[98, 99, 100, 101, 98, 99, 100, 101], #[102, 32, 103, 91, 102, 32, 103, 91], #[232, 96, 103, 97, 232, 96, 103, 97], #[233, 114, 103, 34, 233, 114, 103, 34], #[98, 99, 100, 101, 98, 99, 100, 234], #[104, 139, 140, 141, 142, 143, 235, 145], #[115, 43, 36, 49, 115, 107, 36, 49], #[49, 11, 11, 11, 49, 183, 11, 11], #[108, 187, 11, 50, 109, 236, 111, 237], #[192, 193, 194, 132, 195, 196, 238, 198], #[11, 11, 11, 11, 11, 111, 11, 11]],
  #[#[183, 70, 11, 50, 239, 110, 111, 112], #[113, 114, 33, 91, 113, 114, 33, 91], #[240, 114, 93, 94, 240, 114, 93, 94], #[233, 114, 103, 34, 233, 114, 103, 34], #[98, 99, 100, 101, 98, 99, 100, 241], #[104, 43, 36, 49, 104, 43, 117, 49], #[115, 167, 168, 169, 170, 242, 172, 173], #[49, 11, 11, 11, 49, 11, 184, 11], #[119, 11, 188, 51, 120, 121, 243, 244], #[11, 11, 11, 11, 11, 11, 121, 11], #[199, 200, 201, 161, 202, 245, 204, 205], #[184, 11, 71, 51, 246, 121, 122, 123], #[98, 99, 100, 101, 98, 99, 100, 124], #[98, 99, 100, 247, 98, 99, 100, 247], #[226, 96, 126, 227, 226, 96, 126, 227], #[115, 127, 36, 49, 115, 127, 36, 49]],
  #[#[49, 11, 11, 11, 49, 11, 11, 248], #[129, 249, 250, 251, 129, 249, 250, 251], #[230, 114, 252, 94, 230, 114, 252, 94], #[11, 250, 11, 11, 11, 250, 11, 248], #[253, 130, 131, 132, 254, 134, 135, 136], #[129, 249, 250, 251, 129, 249, 250, 255], #[230, 114, 252, 94, 230, 114, 256, 94], #[11, 257, 248, 258, 259, 260, 261, 262], #[263, 147, 148, 149, 264, 151, 152, 153], #[98, 99, 100, 247, 98, 99, 100, 265], #[226, 96, 126, 227, 226, 96, 138, 227], #[115, 127, 36, 49, 115, 127, 36, 156], #[104, 43, 36, 49, 104, 43, 36, 128], #[49, 266, 248, 258, 267, 268, 261, 262], #[233, 114, 103, 34, 233, 114, 103, 52], #[115, 139, 140, 169, 170, 143, 144, 173]],
  #[#[104, 167, 140, 141, 142, 171, 144, 145], #[269, 270, 271, 272, 273, 274, 275, 276], #[129, 249, 250, 277, 129, 249, 278, 277], #[230, 114, 279, 94, 230, 114, 279, 94], #[280, 281, 271, 282, 283, 284, 285, 286], #[287, 99, 100, 228, 287, 99, 100, 228], #[288, 249, 289, 290, 291, 292, 293, 294], #[230, 114, 279, 94, 230, 114, 295, 94], #[296, 297, 298, 299, 300, 301, 302, 303], #[287, 99, 100, 228, 304, 99, 100, 228], #[98, 99, 100, 305, 98, 99, 100, 305], #[104, 43, 155, 49, 104, 43, 155, 49], #[49, 11, 11, 11, 49, 11, 11, 266], #[229, 157, 93, 227, 229, 157, 93, 227], #[158, 306, 307, 308, 158, 306, 307, 308], #[11, 11, 306, 11, 11, 11, 306, 266]],
  #[#[231, 309, 103, 97, 231, 309, 103, 97], #[310, 159, 160, 161, 311, 163, 164, 165], #[158, 306, 307, 308, 158, 306, 307, 312], #[11, 266, 313, 314, 259, 268, 315, 316], #[231, 309, 103, 97, 231, 317, 103, 97], #[318, 176, 177, 178, 319, 180, 181, 182], #[98, 99, 100, 305, 98, 99, 100, 320], #[115, 43, 36, 49, 115, 43, 36, 156], #[104, 43, 155, 49, 104, 43, 155, 128], #[49, 266, 248, 314, 267, 268, 261, 316], #[233, 114, 103, 34, 233, 114, 103, 52], #[115, 167, 140, 169, 170, 171, 144, 173], #[104, 167, 168, 141, 142, 171, 172, 145], #[269, 270, 271, 272, 273, 274, 275, 276], #[229, 157, 93, 227, 229, 174, 93, 227], #[158, 306, 307, 321, 158, 322, 307, 321]],
  #[#[323, 270, 324, 325, 326, 327, 328, 329], #[231, 330, 103, 97, 231, 330, 103, 97], #[331, 99, 100, 228, 331, 99, 100, 228], #[332, 333, 307, 334, 335, 336, 337, 338], #[339, 340, 341, 342, 343, 344, 345, 346], #[231, 330, 103, 97, 231, 347, 103, 97], #[331, 99, 100, 228, 348, 99, 100, 228], #[11, 11, 11, 11, 11, 183, 11, 11], #[11, 11, 11, 11, 11, 11, 184, 11], #[183, 187, 11, 50, 185, 236, 111, 237], #[184, 11, 188, 51, 186, 121, 243, 244], #[183, 187, 11, 50, 185, 236, 111, 112], #[184, 11, 188, 51, 186, 121, 243, 123], #[192, 193, 194, 132, 195, 196, 197, 198], #[199, 200, 201, 161, 202, 203, 204, 205], #[206, 70, 71, 72, 207, 74, 75, 191]],
  #[#[192, 349, 350, 251, 351, 352, 353, 354], #[230, 114, 252, 94, 240, 114, 252, 94], #[11, 250, 11, 11, 24, 250, 11, 248], #[355, 356, 357, 358, 359, 360, 361, 362], #[240, 114, 252, 94, 240, 114, 363, 94], #[82, 364, 365, 258, 366, 367, 368, 369], #[263, 147, 148, 149, 370, 151, 152, 153], #[199, 371, 372, 308, 373, 374, 375, 376], #[11, 11, 306, 11, 28, 11, 306, 266], #[231, 309, 103, 97, 232, 309, 103, 97], #[377, 378, 379, 380, 381, 382, 383, 384], #[89, 385, 386, 314, 387, 388, 389, 390], #[232, 309, 103, 97, 232, 391, 103, 97], #[318, 176, 177, 178, 392, 180, 181, 182], #[11, 11, 11, 11, 11, 183, 184, 11], #[206, 187, 188, 72, 207, 189, 190, 191]],
  #[#[233, 114, 103, 34, 233, 114, 103, 34], #[233, 114, 103, 34, 233, 114, 103, 116], #[211, 62, 212, 64, 213, 118, 214, 68], #[233, 114, 103, 154, 233, 114, 103, 154], #[232, 157, 103, 97, 232, 157, 103, 97], #[233, 114, 103, 154, 233, 114, 103, 166], #[232, 157, 103, 97, 232, 174, 103, 97], #[233, 114, 103, 34, 233, 114, 103, 34], #[233, 114, 103, 34, 233, 114, 103, 52], #[233, 114, 103, 34, 233, 114, 103, 34], #[233, 114, 103, 34, 233, 114, 103, 105], #[220, 221, 55, 56, 222, 223, 106, 60], #[233, 114, 103, 125, 233, 114, 103, 125], #[240, 114, 126, 94, 240, 114, 126, 94], #[233, 114, 103, 125, 233, 114, 103, 137], #[240, 114, 126, 94, 240, 114, 138, 94]],
  #[#[233, 114, 103, 34, 233, 114, 103, 34], #[98, 99, 100, 225, 98, 99, 100, 225], #[233, 114, 103, 91, 233, 114, 103, 91], #[98, 99, 100, 228, 98, 99, 100, 228], #[98, 99, 100, 228, 98, 99, 100, 228], #[233, 114, 103, 91, 233, 114, 103, 91], #[233, 114, 103, 91, 233, 114, 103, 91], #[233, 114, 103, 91, 233, 114, 103, 91], #[233, 114, 103, 91, 233, 114, 103, 91], #[233, 114, 103, 91, 233, 114, 103, 91], #[98, 99, 100, 101, 98, 99, 100, 234], #[104, 167, 140, 141, 142, 171, 235, 145], #[192, 193, 194, 132, 195, 196, 238, 198], #[183, 70, 11, 50, 239, 110, 111, 237], #[82, 364, 365, 258, 366, 367, 393, 369], #[183, 187, 11, 50, 239, 236, 111, 237]],
  #[#[233, 114, 103, 91, 233, 114, 103, 91], #[98, 99, 100, 101, 98, 99, 100, 241], #[115, 167, 140, 169, 170, 242, 144, 173], #[199, 200, 201, 161, 202, 245, 204, 205], #[184, 11, 71, 51, 246, 121, 122, 244], #[89, 385, 386, 314, 387, 394, 389, 390], #[184, 11, 188, 51, 246, 121, 243, 244], #[98, 99, 100, 247, 98, 99, 100, 247], #[11, 11, 11, 11, 11, 11, 11, 248], #[230, 114, 252, 94, 230, 114, 252, 94], #[11, 250, 11, 11, 11, 250, 11, 11], #[253, 249, 250, 251, 253, 249, 250, 251], #[226, 96, 252, 227, 226, 96, 252, 227], #[253, 249, 250, 251, 253, 249, 250, 251], #[253, 249, 250, 251, 253, 249, 250, 255], #[253, 249, 250, 251, 253, 249, 250, 255]],
  #[#[226, 96, 252, 227, 226, 96, 256, 227], #[11, 250, 11, 11, 11, 250, 11, 266], #[11, 266, 248, 258, 259, 268, 261, 262], #[11, 11, 11, 11, 11, 11, 11, 259], #[11, 257, 248, 314, 259, 260, 395, 316], #[11, 266, 248, 258, 259, 396, 261, 262], #[397, 270, 271, 272, 398, 274, 275, 276], #[253, 249, 250, 277, 253, 249, 278, 277], #[399, 249, 289, 290, 400, 292, 293, 294], #[98, 99, 100, 247, 98, 99, 100, 265], #[11, 11, 11, 11, 11, 11, 11, 266], #[49, 11, 11, 11, 49, 11, 11, 259], #[11, 266, 248, 314, 259, 268, 395, 316], #[49, 11, 11, 401, 49, 183, 184, 401], #[323, 270, 402, 325, 326, 327, 403, 329], #[280, 402, 271, 282, 283, 404, 285, 286]],
  #[#[405, 99, 100, 228, 405, 99, 100, 228], #[69, 187, 188, 406, 73, 189, 190, 407], #[339, 340, 408, 342, 343, 344, 409, 346], #[296, 410, 298, 299, 300, 411, 302, 303], #[405, 99, 100, 228, 412, 99, 100, 228], #[253, 249, 250, 277, 253, 249, 250, 277], #[11, 250, 11, 11, 11, 250, 184, 11], #[226, 96, 279, 227, 226, 96, 279, 227], #[11, 11, 11, 401, 11, 11, 184, 401], #[401, 281, 402, 413, 401, 281, 402, 413], #[405, 99, 100, 228, 405, 99, 100, 228], #[184, 11, 188, 414, 186, 121, 243, 415], #[401, 281, 402, 413, 401, 281, 404, 413], #[296, 410, 298, 299, 300, 416, 302, 303], #[405, 99, 100, 228, 417, 99, 100, 228], #[287, 99, 100, 225, 287, 99, 100, 225]],
  #[#[129, 249, 250, 251, 129, 249, 278, 251], #[184, 250, 188, 51, 186, 418, 243, 123], #[253, 249, 250, 277, 253, 249, 419, 277], #[288, 249, 289, 420, 291, 292, 293, 421], #[230, 114, 252, 94, 230, 114, 363, 94], #[199, 422, 201, 161, 202, 423, 204, 205], #[399, 249, 424, 290, 425, 292, 426, 294], #[226, 96, 279, 227, 226, 96, 295, 227], #[199, 371, 372, 321, 373, 374, 375, 427], #[401, 281, 324, 413, 428, 281, 324, 413], #[231, 330, 103, 97, 232, 330, 103, 97], #[331, 99, 100, 228, 331, 99, 100, 228], #[377, 378, 379, 429, 381, 382, 383, 430], #[431, 432, 433, 413, 434, 435, 436, 437], #[232, 330, 103, 97, 232, 347, 103, 97], #[331, 99, 100, 228, 348, 99, 100, 228]],
  #[#[287, 99, 100, 225, 304, 99, 100, 225], #[98, 99, 100, 305, 98, 99, 100, 305], #[11, 11, 306, 11, 11, 11, 306, 11], #[231, 309, 103, 97, 231, 309, 103, 97], #[310, 306, 307, 308, 310, 306, 307, 308], #[229, 309, 93, 227, 229, 309, 93, 227], #[310, 306, 307, 308, 310, 306, 307, 308], #[310, 306, 307, 308, 310, 306, 307, 312], #[310, 306, 307, 308, 310, 306, 307, 312], #[11, 11, 306, 11, 11, 11, 306, 248], #[11, 266, 248, 314, 259, 268, 261, 316], #[11, 266, 313, 258, 259, 396, 315, 262], #[397, 270, 271, 272, 398, 274, 275, 276], #[229, 309, 93, 227, 229, 317, 93, 227], #[310, 306, 307, 321, 310, 322, 307, 321], #[438, 333, 307, 334, 439, 336, 337, 338]],
  #[#[98, 99, 100, 305, 98, 99, 100, 320], #[310, 306, 307, 321, 310, 306, 307, 321], #[11, 11, 306, 11, 11, 183, 306, 11], #[11, 11, 11, 401, 11, 183, 11, 401], #[401, 402, 324, 413, 401, 402, 324, 413], #[405, 99, 100, 228, 405, 99, 100, 228], #[183, 187, 11, 440, 185, 236, 111, 441], #[339, 340, 408, 342, 343, 344, 442, 346], #[401, 402, 324, 413, 401, 403, 324, 413], #[405, 99, 100, 228, 443, 99, 100, 228], #[229, 330, 93, 227, 229, 330, 93, 227], #[331, 99, 100, 225, 331, 99, 100, 225], #[158, 306, 307, 308, 158, 322, 307, 308], #[183, 187, 306, 50, 185, 236, 444, 112], #[310, 306, 307, 321, 310, 445, 307, 321], #[332, 333, 307, 446, 335, 336, 337, 447]],
  #[#[192, 193, 448, 132, 195, 196, 449, 198], #[231, 309, 103, 97, 231, 391, 103, 97], #[438, 450, 307, 334, 451, 452, 337, 338], #[192, 349, 350, 277, 351, 352, 353, 453], #[230, 114, 279, 94, 240, 114, 279, 94], #[401, 281, 324, 413, 454, 281, 324, 413], #[287, 99, 100, 228, 287, 99, 100, 228], #[355, 356, 357, 455, 359, 360, 361, 456], #[240, 114, 279, 94, 240, 114, 295, 94], #[457, 432, 433, 413, 458, 435, 436, 437], #[287, 99, 100, 228, 304, 99, 100, 228], #[229, 330, 93, 227, 229, 347, 93, 227], #[331, 99, 100, 225, 348, 99, 100, 225], #[230, 114, 252, 94, 240, 114, 252, 94], #[11, 250, 11, 11, 24, 250, 11, 11], #[355, 356, 357, 358, 359, 360, 361, 459]],
  #[#[240, 114, 252, 94, 240, 114, 460, 94], #[82, 461, 24, 11, 83, 462, 77, 7], #[253, 249, 250, 251, 463, 249, 250, 251], #[233, 114, 103, 125, 233, 114, 103, 125], #[240, 114, 126, 94, 240, 114, 126, 94], #[208, 127, 79, 44, 209, 464, 210, 48], #[129, 249, 250, 251, 129, 249, 419, 251], #[233, 114, 103, 125, 233, 114, 103, 137], #[240, 114, 126, 94, 240, 114, 138, 94], #[211, 465, 212, 64, 213, 466, 214, 68], #[288, 249, 424, 420, 291, 292, 426, 421], #[226, 96, 252, 227, 226, 96, 363, 227], #[11, 250, 11, 11, 28, 250, 11, 266], #[11, 11, 11, 11, 24, 11, 11, 248], #[215, 86, 79, 18, 216, 88, 81, 467], #[89, 364, 365, 314, 387, 367, 368, 390]],
  #[#[82, 385, 365, 258, 366, 388, 368, 369], #[397, 270, 271, 272, 468, 274, 275, 276], #[399, 249, 289, 290, 425, 292, 293, 294], #[11, 11, 306, 11, 28, 11, 306, 11], #[231, 309, 103, 97, 232, 309, 103, 97], #[377, 378, 379, 380, 381, 382, 383, 469], #[89, 28, 470, 11, 90, 84, 471, 7], #[232, 309, 103, 97, 232, 472, 103, 97], #[310, 306, 307, 308, 473, 306, 307, 308], #[233, 114, 103, 154, 233, 114, 103, 154], #[217, 86, 155, 37, 218, 219, 474, 41], #[232, 157, 103, 97, 232, 157, 103, 97], #[158, 306, 307, 308, 158, 445, 307, 308], #[233, 114, 103, 154, 233, 114, 103, 166], #[220, 221, 475, 56, 222, 223, 476, 60], #[232, 157, 103, 97, 232, 174, 103, 97]],
  #[#[332, 450, 307, 446, 335, 452, 337, 447], #[11, 11, 11, 11, 28, 11, 11, 266], #[11, 11, 306, 11, 24, 11, 306, 248], #[224, 86, 79, 18, 216, 88, 81, 467], #[89, 385, 365, 314, 387, 388, 368, 390], #[82, 385, 386, 258, 366, 388, 389, 369], #[397, 270, 271, 272, 468, 274, 275, 276], #[229, 309, 93, 227, 229, 391, 93, 227], #[438, 333, 307, 334, 451, 336, 337, 338], #[82, 385, 365, 258, 366, 388, 393, 369], #[89, 385, 365, 314, 387, 394, 368, 390], #[11, 266, 248, 258, 259, 396, 395, 262], #[11, 266, 248, 314, 259, 396, 395, 316], #[11, 11, 11, 401, 11, 183, 184, 401], #[206, 187, 188, 406, 477, 189, 190, 407], #[253, 249, 250, 251, 253, 249, 278, 251]],
  #[#[399, 249, 289, 420, 400, 292, 293, 421], #[11, 11, 11, 401, 11, 11, 11, 401], #[401, 402, 402, 413, 401, 402, 402, 413], #[401, 402, 402, 413, 401, 403, 402, 413], #[401, 402, 402, 413, 401, 402, 404, 413], #[405, 99, 100, 225, 405, 99, 100, 225], #[11, 11, 11, 401, 11, 50, 51, 401], #[206, 70, 71, 406, 207, 74, 75, 407], #[401, 281, 402, 413, 454, 281, 402, 413], #[457, 432, 478, 413, 458, 435, 479, 437], #[401, 402, 324, 413, 428, 402, 324, 413], #[431, 480, 433, 413, 434, 481, 436, 437], #[405, 99, 100, 225, 412, 99, 100, 225], #[405, 99, 100, 228, 405, 99, 100, 228], #[11, 11, 11, 401, 11, 11, 51, 401], #[184, 11, 71, 414, 246, 121, 122, 415]],
  #[#[431, 480, 433, 413, 434, 482, 436, 437], #[405, 99, 100, 225, 417, 99, 100, 225], #[11, 250, 11, 11, 11, 250, 121, 11], #[11, 250, 11, 11, 11, 250, 51, 11], #[253, 249, 250, 251, 253, 249, 419, 251], #[399, 249, 424, 420, 425, 292, 426, 421], #[11, 250, 306, 11, 28, 250, 306, 266], #[89, 364, 386, 314, 387, 367, 389, 390], #[184, 250, 71, 51, 186, 418, 122, 123], #[399, 249, 289, 420, 425, 292, 293, 421], #[199, 422, 201, 161, 202, 423, 204, 205], #[310, 306, 307, 321, 473, 306, 307, 321], #[11, 11, 11, 401, 28, 11, 11, 401], #[158, 306, 307, 321, 158, 445, 307, 321], #[332, 450, 307, 334, 335, 452, 337, 338], #[89, 28, 24, 401, 90, 84, 77, 483]],
  #[#[401, 281, 402, 413, 428, 281, 402, 413], #[401, 402, 324, 413, 454, 402, 324, 413], #[224, 86, 79, 484, 216, 88, 81, 485], #[431, 432, 478, 413, 434, 435, 479, 437], #[457, 480, 433, 413, 458, 481, 436, 437], #[405, 99, 100, 228, 412, 99, 100, 228], #[310, 306, 307, 308, 310, 322, 307, 308], #[438, 333, 307, 446, 439, 336, 337, 447], #[11, 11, 11, 401, 11, 50, 11, 401], #[183, 70, 11, 440, 239, 110, 111, 441], #[457, 432, 478, 413, 458, 435, 486, 437], #[405, 99, 100, 225, 443, 99, 100, 225], #[11, 11, 306, 11, 11, 111, 306, 11], #[11, 11, 306, 11, 11, 50, 306, 11], #[310, 306, 307, 308, 310, 445, 307, 308], #[438, 450, 307, 446, 451, 452, 337, 447]],
  #[#[11, 250, 306, 11, 24, 250, 306, 248], #[82, 364, 386, 258, 366, 367, 389, 369], #[183, 70, 306, 50, 185, 110, 444, 112], #[438, 333, 307, 446, 451, 336, 337, 447], #[192, 193, 448, 132, 195, 196, 449, 198], #[253, 249, 250, 277, 463, 249, 250, 277], #[11, 11, 11, 401, 24, 11, 11, 401], #[129, 249, 250, 277, 129, 249, 419, 277], #[288, 249, 424, 290, 291, 292, 426, 294], #[82, 28, 24, 401, 83, 84, 77, 483], #[215, 86, 79, 484, 216, 88, 81, 485], #[288, 249, 424, 420, 291, 292, 426, 487], #[226, 96, 252, 227, 226, 96, 460, 227], #[11, 250, 11, 11, 28, 250, 11, 11], #[89, 461, 24, 11, 90, 462, 26, 7], #[253, 249, 250, 251, 463, 249, 250, 251]],
  #[#[115, 127, 36, 49, 115, 127, 117, 49], #[115, 127, 155, 49, 115, 127, 155, 156], #[115, 139, 168, 169, 170, 143, 172, 173], #[69, 70, 71, 72, 73, 74, 75, 191], #[206, 187, 188, 406, 207, 189, 190, 407], #[332, 450, 307, 446, 335, 452, 337, 488], #[11, 11, 306, 11, 24, 11, 306, 11], #[82, 28, 470, 11, 83, 30, 471, 7], #[229, 309, 93, 227, 229, 472, 93, 227], #[310, 306, 307, 308, 473, 306, 307, 308], #[104, 43, 155, 49, 104, 107, 155, 49], #[104, 127, 155, 49, 104, 127, 155, 128], #[104, 139, 168, 141, 142, 143, 172, 145], #[206, 187, 188, 72, 477, 189, 190, 191], #[401, 402, 402, 413, 454, 402, 402, 413], #[457, 480, 478, 413, 458, 481, 479, 437]],
  #[#[401, 402, 402, 413, 428, 402, 402, 413], #[431, 480, 478, 413, 434, 481, 479, 437], #[431, 480, 478, 413, 434, 482, 479, 437], #[11, 11, 11, 401, 7, 11, 11, 401], #[49, 11, 11, 401, 49, 50, 51, 401], #[69, 70, 71, 406, 73, 74, 75, 407], #[457, 480, 478, 413, 458, 481, 486, 437], #[399, 249, 424, 420, 425, 292, 426, 487], #[438, 450, 307, 446, 451, 452, 337, 488]]]

abbrev Index := Fin 489

def window (i : Index) : Local := ((windows[i.val/16]?.getD #[])[i.val%16]?).getD default

def link (i : Index) (t x y : Bool) : Index :=
  ⟨((((links[i.val/16]?.getD #[])[i.val%16]?.getD #[])[code t x y]?).getD 0)%489,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certificate : ∀ i : Index, valid (window i) ∧
    ∀ t x y : Bool, window (link i t x y) = descend (window i) t x y := by
  decide +kernel

lemma at_origin : position 0 0 0 0 = window 0 := by decide

lemma decomposes (n : ℕ) : digit (n/2) (n%2==1) = n := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [digit,h] <;> omega

lemma covered (w t x y : ℕ) (ht : t<2^w) (hx : x<2^w) (hy : y<2^w) :
    ∃ i, position w t x y = window i := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    obtain rfl : t=0 := by omega
    obtain rfl : x=0 := by omega
    obtain rfl : y=0 := by omega
    exact ⟨0,at_origin⟩
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    obtain ⟨i,hi⟩ := ih (t/2) (x/2) (y/2) (by omega) (by omega) (by omega)
    refine ⟨link i (t%2==1) (x%2==1) (y%2==1), ?_⟩
    have h := position_digit w (t/2) (x/2) (y/2) (t%2==1) (x%2==1) (y%2==1)
    rw [decomposes,decomposes,decomposes,hi,← (certificate i).2] at h
    exact h

lemma address_stable (w t x y : ℕ) (ht : t<2^w) (hx : x<2^w) (hy : y<2^w) :
    address (w+1) t x y = address w t x y := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    have : t=0 := by omega
    have : x=0 := by omega
    have : y=0 := by omega
    subst_vars
    decide
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    change go (address (w+1) (t/2) (x/2) (y/2)) _ _ _ = go (address w _ _ _) _ _ _
    rw [ih (t/2) (x/2) (y/2) (by omega) (by omega) (by omega)]

lemma address_wider (w u t x y : ℕ) (hu : w ≤ u) (ht : t<2^w) (hx : x<2^w)
    (hy : y<2^w) : address u t x y = address w t x y := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hpow : 2^w ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
    rw [address_stable u t x y (by omega) (by omega) (by omega), ih]

def value (t x y : ℕ) := lit (address (t+x+y+1) t x y)

lemma at_width (w t x y : ℕ) (ht : t<2^w) (hx : x<2^w) (hy : y<2^w) :
    value t x y = lit (address w t x y) := by
  unfold value
  by_cases h : w ≤ t+x+y+1
  · rw [address_wider w _ _ _ _ h ht hx hy]
  · have hb := Nat.lt_two_pow_self (n := t+x+y+1)
    rw [address_wider (t+x+y+1) w _ _ _ (by omega) (by omega) (by omega) (by omega)]

lemma natural_law (r t x y : ℕ) (hr : r=619 ∨ r=635) :
    (t=0 → value t x y = decide (x=0 ∧ y=0)) ∧
    value (t+1) x y = localRule r (value t x y) (value t (prev x) y) (value t (x+1) y)
      (value t x (prev y)) (value t x (y+1)) := by
  let w := t+x+y+2
  have hw : t+x+y+2 < 2^w := Nat.lt_two_pow_self
  obtain ⟨i,hi⟩ := covered w t x y (by omega) (by omega) (by omega)
  have h := (certificate i).1
  rw [← hi] at h
  simp only [valid, position] at h
  have hpow : t+x+y+2 < 2^(w+1) := by rw [pow_succ]; omega
  have hpx : prev x ≤ x+1 := by unfold prev; split <;> omega
  have hpy : prev y ≤ y+1 := by unfold prev; split <;> omega
  rw [at_width (w+1) t x y (by omega) (by omega) (by omega),
    at_width (w+1) (t+1) x y (by omega) (by omega) (by omega),
    at_width (w+1) t (prev x) y (by omega) (by omega) (by omega),
    at_width (w+1) t (x+1) y (by omega) (by omega) (by omega),
    at_width (w+1) t x (prev y) (by omega) (by omega) (by omega),
    at_width (w+1) t x (y+1) (by omega) (by omega) (by omega)]
  constructor
  · intro ht
    have h0 := h.1 (by simp [ht])
    cases x <;> cases y <;> simpa using h0
  · rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2

def plane (t : ℕ) (x y : ℤ) := value t x.natAbs y.natAbs

lemma plane_zero (x y : ℤ) : plane 0 x y = decide (x=0 ∧ y=0) := by
  simpa [plane] using (natural_law 619 0 x.natAbs y.natAbs (Or.inl rfl)).1 rfl

lemma neighbors (x : ℤ) :
    ((x-1).natAbs = prev x.natAbs ∧ (x+1).natAbs = x.natAbs+1) ∨
    ((x+1).natAbs = prev x.natAbs ∧ (x-1).natAbs = x.natAbs+1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right
    have a := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have b := Int.ofNat_natAbs_of_nonpos (show x+1 ≤ 0 by omega)
    have c := Int.ofNat_natAbs_of_nonpos (show x-1 ≤ 0 by omega)
    unfold prev; split <;> omega
  · decide
  · left
    have a := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have b := Int.natAbs_of_nonneg (show 0 ≤ x+1 by omega)
    have c := Int.natAbs_of_nonneg (show 0 ≤ x-1 by omega)
    unfold prev; split <;> omega

lemma plane_step (r t : ℕ) (x y : ℤ) (hr : r=619 ∨ r=635) :
    plane (t+1) x y = localRule r (plane t x y) (plane t (x-1) y) (plane t (x+1) y)
      (plane t x (y-1)) (plane t x (y+1)) := by
  unfold plane
  rw [(natural_law r t x.natAbs y.natAbs hr).2]
  unfold localRule
  rcases neighbors x with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases neighbors y with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
    rw [h1,h2,h3,h4] <;> ac_rfl

def grid (t : ℕ) (f : ℤ → ℤ → Bool) :=
  (Array.range (2*t+1)).map fun (j : ℕ) =>
    (Array.range (2*t+1)).map fun (i : ℕ) => f ((i:ℤ)-t) ((j:ℤ)-t)

def background (r : ℕ) : ℕ → Bool
  | 0 => false
  | t+1 => r.testBit (9*(background r t).toNat)

lemma outside (r t : ℕ) (hr : r=619 ∨ r=635) (x y : ℤ)
    (h : x < -(t:ℤ) ∨ (t:ℤ) < x ∨ y < -(t:ℤ) ∨ (t:ℤ) < y) :
    plane t x y = background r t := by
  induction t generalizing x y with
  | zero => rw [plane_zero]; simp [background]; omega
  | succ t ih =>
    simp only [Nat.cast_succ] at h
    rw [plane_step r t x y hr, ih x y (by omega), ih (x-1) y (by omega),
      ih (x+1) y (by omega), ih x (y-1) (by omega), ih x (y+1) (by omega)]
    rw [background]
    unfold localRule
    congr 1
    omega

lemma cell_grid (t : ℕ) (f : ℤ → ℤ → Bool) (bg : Bool) (x y : ℤ)
    (outside' : ∀ u v, u < -(t:ℤ) ∨ (t:ℤ) < u ∨ v < -(t:ℤ) ∨ (t:ℤ) < v →
      f u v = bg) :
    cell ⟨bg,grid t f⟩ x y = f (x-t) (y-t) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [cell, hx, hy, and_self, ↓reduceIte, grid, Array.getElem?_map, Array.getElem?_range]
    by_cases hy' : y.toNat < 2*t+1
    · by_cases hx' : x.toNat < 2*t+1
      · simp [hy', hx', Array.getElem?_map, Array.getElem?_range,
          Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
      · simp [hy', hx', Array.getElem?_map, Array.getElem?_range]; symm; apply outside'; omega
    · simp [hy']; symm; apply outside'; omega
  all_goals simp [cell, hx, hy]; symm; apply outside'; omega

lemma stages (r t : ℕ) (hr : r=619 ∨ r=635) :
    stage r t = ⟨background r t,grid t (plane t)⟩ := by
  induction t with
  | zero =>
    change (Stage.mk false #[#[true]]) = ⟨false, grid 0 (plane 0)⟩
    congr 1
    decide +kernel
  | succ t ih =>
    rw [stage, ih, background]
    simp only [grid, Nat.mul_succ, Nat.add_assoc]
    congr 1
    apply congrArg (Array.map · _)
    funext j
    apply congrArg (Array.map · _)
    funext i
    have hc := cell_grid t (plane t) (background r t)
    simp only [grid] at hc
    simp only [hc _ _ (outside r t hr), Nat.cast_succ, plane_step r t _ _ hr, localRule]
    congr 2 <;> ring_nf

lemma fold_sum (α : Type) (size : ℕ) (f : ℕ → α) (act : ℤ → α → ℤ)
    (g : ℕ → ℤ) (h : ∀ z i, act z (f i) = z + g i) (z : ℤ) :
    ((Array.range size).map f).foldl act z = z + ∑ i ∈ Finset.range size, g i := by
  rw [← Array.foldl_toList]
  simp only [Array.toList_map, Array.toList_range]
  induction size with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, Finset.sum_range_succ, ih]
    simp [h, add_assoc]

lemma sum_grid (t : ℕ) (f : ℤ → ℤ → Bool) :
    (grid t f).foldl (fun (z : ℤ) row => row.foldl (fun s b => s + (b.toNat : ℤ)) z) 0 =
      ∑ j ∈ Finset.range (2*t+1), ∑ i ∈ Finset.range (2*t+1),
        ((f ((i:ℤ)-t) ((j:ℤ)-t)).toNat:ℤ) := by
  unfold grid
  rw [fold_sum _ _ _ _ (fun j => ∑ i ∈ Finset.range (2*t+1),
    ((f ((i:ℤ)-t) ((j:ℤ)-t)).toNat:ℤ)) (by
      intro z j; exact fold_sum Bool _ (fun i => f ((i:ℤ)-t) ((j:ℤ)-t))
        (fun (s:ℤ) (b:Bool) => s + (b.toNat:ℤ)) _ (fun _ _ => rfl) z)]
  simp

lemma reflect_sum (t : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2*t+1), f (((i:ℤ)-t).natAbs) =
      2 * (∑ i ∈ Finset.range (t+1), f i) - f 0 := by
  rw [show 2*t+1 = (t+1)+t by omega, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range (t+1), f (((i:ℤ)-t).natAbs) =
      ∑ i ∈ Finset.range (t+1), f i := by
    rw [← Finset.sum_range_reflect f (t+1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 1
    have := Int.ofNat_natAbs_of_nonpos (show (i:ℤ)-t ≤ 0 by omega)
    omega
  rw [h₁]
  have h₂ : ∑ i ∈ Finset.range t, f ((((t+1+i : ℕ):ℤ)-t).natAbs) =
      ∑ i ∈ Finset.range t, f (i+1) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    rw [show (t:ℤ)+1+i-t = ↑(i+1 : ℕ) by omega]
    rfl
  rw [h₂]
  have := Finset.sum_range_succ' f t
  omega

def span (b : Bool) (n : ℕ) := if b then 2^n else 1

def pick (b : Bool) (f : Bool → ℤ) := if b then f false + f true else f false

def mix (u v : Bool) (f : ℕ → ℤ) (q : ℕ) :=
  pick v fun y => pick u fun x => f (go q true x y)

def total (n : ℕ) (u v : Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
    f (address n (2^n-1) i j)

def weight (q : ℕ) : ℤ := (lit q).toNat

def count (n : ℕ) (u v : Bool) := total n u v weight

lemma paired (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2*k), f i =
      ∑ i ∈ Finset.range k, (f (2*i) + f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

lemma span_split (b : Bool) (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (span b (n+1)), f i =
      ∑ i ∈ Finset.range (span b n), pick b (fun bit => f (digit i bit)) := by
  cases b
  · simp [span, pick, digit]
  · simp only [span, ↓reduceIte, pick, digit, Bool.toNat_false,
      Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [Nat.mul_comm, paired]

lemma total_step (n : ℕ) (u v : Bool) (f : ℕ → ℤ) :
    total (n+1) u v f = total n u v (mix u v f) := by
  have ht : 2^(n+1)-1 = digit (2^n-1) true := by
    have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
    simp [digit,pow_succ]; omega
  unfold total
  rw [span_split v n]
  apply Finset.sum_congr rfl
  intro j _
  cases v <;> simp only [mix, pick, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    span_split u n, ht, address_digit]
  all_goals first | rfl | rw [Finset.sum_add_distrib]

lemma small_go : ∀ q : Fin 44, ∀ t x y : Bool, go q.val t x y < 44 := by decide +kernel

lemma small_address (w t x y : ℕ) : address w t x y < 44 := by
  induction w generalizing t x y with
  | zero => change 0 < 44; decide
  | succ w ih => exact small_go ⟨_,ih (t/2) (x/2) (y/2)⟩ _ _ _

def iterate (k : ℕ) (u v : Bool) : ℕ → ℤ :=
  match k with
  | 0 => weight
  | k+1 => mix u v (iterate k u v)

lemma shift_total (n k : ℕ) (u v : Bool) :
    count (n+k) u v = total n u v (iterate k u v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n+(k+1) = (n+1)+k by omega, ih, total_step]
    rfl

lemma four_digits : ∀ u v : Bool, ∀ q : Fin 44,
    iterate 4 u v q = 7*iterate 3 u v q - 14*iterate 2 u v q + 8*iterate 1 u v q := by
  decide +kernel

lemma count_rec (n : ℕ) (u v : Bool) :
    count (n+4) u v = 7*count (n+3) u v - 14*count (n+2) u v + 8*count (n+1) u v := by
  simp only [shift_total, total, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact four_digits u v ⟨_,small_address n _ x y⟩

lemma reflect_square (t : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range (2*t+1), ∑ i ∈ Finset.range (2*t+1),
      f (((i:ℤ)-t).natAbs) (((j:ℤ)-t).natAbs) =
    4*(∑ j ∈ Finset.range (t+1), ∑ i ∈ Finset.range (t+1), f i j) -
      2*(∑ j ∈ Finset.range (t+1), f 0 j) - 2*(∑ i ∈ Finset.range (t+1), f i 0) + f 0 0 := by
  rw [reflect_sum t (fun y => ∑ i ∈ Finset.range (2*t+1), f (((i:ℤ)-t).natAbs) y)]
  have inner (y : ℕ) := reflect_sum t (fun i => f i y)
  simp only [inner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma count_eq (n : ℕ) (u v : Bool) :
    count n u v = ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
      ((value (2^n-1) i j).toNat:ℤ) := by
  have hpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
  unfold count total weight
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  simp only [Finset.mem_range] at hi hj
  have hb (b : Bool) : span b n ≤ 2^n := by cases b <;> simp [span] <;> omega
  rw [at_width n _ _ _ (by omega) (lt_of_lt_of_le hi (hb u)) (lt_of_lt_of_le hj (hb v))]

lemma sampled_eq (n r : ℕ) (hr : r=619 ∨ r=635) : sampled r n =
    4*count n true true - 2*count n false true - 2*count n true false + count n false false := by
  have h : 0 < (2:ℕ)^n := pow_pos (by decide) _
  rw [sampled, stages r _ hr, sum_grid]
  unfold plane
  rw [reflect_square (2^n-1) (fun i j => ((value (2^n-1) i j).toNat:ℤ))]
  simp only [count_eq, span, ↓reduceIte, Bool.false_eq_true, Finset.sum_range_one,
    show (2:ℕ)^n-1+1 = 2^n by omega]

lemma a_rec (n : ℕ) : a (n+4) = 7*a (n+3) - 14*a (n+2) + 8*a (n+1) := by
  simp only [a, sampled_eq _ 619 (Or.inl rfl), count_rec n]
  ring

lemma recurrence (n : ℕ) (h : 3 < n) :
    a n = 7*a (n-1) - 14*a (n-2) + 8*a (n-3) := by
  simpa only [show n-4+4=n by omega, show n-4+3=n-1 by omega,
    show n-4+2=n-2 by omega, show n-4+1=n-3 by omega] using a_rec (n-4)

lemma initial (n : ℕ) (h : n < 4) :
    a n = ([1,5,37,181] : List ℤ)[n]?.getD 0 := by
  rw [a, sampled_eq _ 619 (Or.inl rfl)]
  interval_cases n <;> decide +kernel

lemma closed (n : ℕ) (hn : 0 < n) :
    (a n : ℚ) = (10 * 4^n - 12 * 2^n - 1)/3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · have hi := initial n h
      interval_cases n <;> norm_num at * <;> simp_all
    · let k := n-4
      have hk : n=k+4 := by dsimp [k]; omega
      have h1 := ih (k+1) (by omega) (by omega)
      have h2 := ih (k+2) (by omega) (by omega)
      have h3 := ih (k+3) (by omega) (by omega)
      have stepEq : (a (k+4):ℚ) = 7*a (k+3) - 14*a (k+2) + 8*a (k+1) := by
        exact_mod_cast a_rec k
      rw [hk, stepEq, h1, h2, h3]
      simp only [pow_add]
      ring

end Scale619

open Scale619

theorem OMA.solution : type_of% @OMA.S_oeis_a273251.main := by
  refine ⟨fun n => (sampled_eq n 619 (Or.inl rfl)).trans (sampled_eq n 635 (Or.inr rfl)).symm,
    closed, recurrence, ?_⟩
  have hd : mk a * ((1-X)*(1-2*X)*(1-4*X)) = mk a * X^0 +
      (-7:ℤ) • (mk a * X^1) + (14:ℤ) • (mk a * X^2) + (-8:ℤ) • (mk a * X^3) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hp : (1 - 2*X + 16*X^2 - 16*X^3 : PowerSeries ℤ) = X^0 +
      (-2:ℤ) • X^1 + (16:ℤ) • X^2 + (-16:ℤ) • X^3 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hd,hp]
  ext n
  simp only [map_add,map_zsmul,coeff_mul_X_pow',coeff_X_pow,coeff_mk]
  by_cases h : n < 4
  · have h0 := initial 0 (by decide)
    have h1 := initial 1 (by decide)
    have h2 := initial 2 (by decide)
    have h3 := initial 3 (by decide)
    norm_num at h0 h1 h2 h3
    interval_cases n <;> norm_num [zsmul_eq_mul,h0,h1,h2,h3]
  · have hr := recurrence n (by omega)
    simp only [if_pos (show 0 ≤ n by omega), Nat.sub_zero, zsmul_eq_mul,
      if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega)]
    norm_num
    linarith only [hr]
