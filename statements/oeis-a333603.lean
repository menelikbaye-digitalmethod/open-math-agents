import Mathlib

/-!
# The Hamiltonian path recurrence of OEIS A333603

Source: https://oeis.org/A333603 (Seiichi Manyama, 2020; recurrence conjectured by R. J. Mathar, 2023).

The first and last vertices are row 0 and row 6 of the left column of the
seven-row grid. Edge masks choose an undirected edge set exactly once. The
adjoined edge between the specified endpoints turns the path into a cycle.
Every selected edge requires its endpoints to have equal colors. The cycle is
connected exactly when every compatible binary coloring is constant.
-/

namespace OMA.S_oeis_a333603

abbrev Row := Fin 7
abbrev Vertical := Fin 64
abbrev Horizontal := Row → Bool
abbrev Column := Vertical × Horizontal
abbrev Config (k : ℕ) := Fin k → Column
abbrev Paint (k : ℕ) := Fin k → Row → Bool
abbrev State := List (Row × Row)

def initialPairs : State := [(0, 0), (0, 6), (6, 6)]

def verticalEdge (v : Vertical) (r s : Row) : Prop :=
  (r.val + 1 = s.val ∧ v.val.testBit r.val) ∨
  (s.val + 1 = r.val ∧ v.val.testBit s.val)

instance (v : Vertical) : DecidableRel (verticalEdge v) := fun r s => by
  unfold verticalEdge
  infer_instance

def maskBit (h : Horizontal) (r : Row) : Bool := h r

def pairEdge (p : State) (r s : Row) : Prop := (r, s) ∈ p ∨ (s, r) ∈ p

instance (p : State) : DecidableRel (pairEdge p) := fun r s => by
  unfold pairEdge
  infer_instance

def localDegree (p : Row → Bool) (v : Vertical) (h : Horizontal) : Prop :=
  ∀ r : Row, (p r).toNat + (Finset.univ.filter (verticalEdge v r)).card +
    (maskBit h r).toNat = 2

def active (p : State) (r : Row) : Bool := p.any fun (x, y) => x == r || y == r

def degrees : (k : ℕ) → (Row → Bool) → Config k → Prop
  | 0, incoming, _ => ∀ r, incoming r = false
  | k + 1, incoming, c => localDegree incoming (c 0).1 (c 0).2 ∧
      degrees k (maskBit (c 0).2) (fun i => c i.succ)

def respects (e : Row → Row → Prop) (paint : Row → Bool) : Prop :=
  ∀ r s, e r s → paint r = paint s

def joins (h : Horizontal) (paint next : Row → Bool) : Prop :=
  ∀ r, maskBit h r = true → paint r = next r

def gridColors : (k : ℕ) → Config k → Paint k → Prop
  | 0, _, _ => True
  | k + 1, c, p => respects (verticalEdge (c 0).1) (p 0) ∧
      (∀ j : Fin k, j.val = 0 → joins (c 0).2 (p 0) (p j.succ)) ∧
      gridColors k (fun i => c i.succ) (fun i => p i.succ)

def constantPaint (p : Paint k) : Prop := ∀ (i j : Fin k) (r s : Row), p i r = p j s

def connected (s : State) (c : Config (k + 1)) : Prop :=
  ∀ p : Paint (k + 1), respects (pairEdge s) (p 0) → gridColors (k + 1) c p → constantPaint p

abbrev completions (s : State) (k : ℕ) :=
  {c : Config (k + 1) // degrees (k + 1) (active s) c ∧ connected s c}

/-- Counts connected spanning degree-two edge sets after adding the edge joining the two fixed
endpoints. Cutting that distinguished edge and orienting from row 0 to row 6 recovers the path. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (completions initialPairs (2*n))

def coeffs : List ℤ := [85, -1932, 20403, -116734, 386724, -815141,
  1251439, -1690670, 2681994, -4008954, 3390877, -1036420,
  -178842, 92790, 17732, -5972, 1728, 144]

def lagTerms := coeffs.zipIdx

def Claim : Prop := ∀ n : ℕ, (a (n + 18) : ℤ) =
  (lagTerms.map fun (c, k) => c * (a (n + (17 - k)) : ℤ)).sum

theorem main : Claim := by
  sorry

end OMA.S_oeis_a333603
