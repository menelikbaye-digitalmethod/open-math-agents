import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finding a set of tree decompositions to cover all pairs of vertices

Source: https://mathoverflow.net/questions/45526

The vertices of the open square grid are numbered consecutively along each
row. A proper coloring assigns one of `q` colors to each vertex and assigns
different colors across each grid edge. With the uniform law on proper
colorings, the probability for an ordered pair is the number of proper
colorings agreeing at that pair divided by the total. The probability is
taken when the total is positive. The counts themselves include all `L`
and `q`, and the pair table includes the diagonal.

The algorithm tabulates a suffix-count table with `q^L` states, each storing
the last `L` colors in reverse order. It counts unrestricted colorings once
and counts colorings with both endpoints pinned to each common color to
obtain all the numerators. The work bound counts candidate-color summands
in these table updates. A family of at most `L^2` path decompositions, with
bags of size at most `L + 2`, covers all vertex pairs.
-/

namespace OMA.S_mo_45526

abbrev Vertex (L : ℕ) := Fin (L * L)
abbrev Coloring (L q : ℕ) := Vertex L → Fin q
abbrev State (L q : ℕ) := Fin L → Fin q

/-- The possible earlier neighbors in the row-by-row ordering. -/
def earlierNeighbor (L u v : ℕ) : Prop :=
  (v % L ≠ 0 ∧ u + 1 = v) ∨ (0 < L ∧ u + L = v)

/-- Adjacency in the open square grid. -/
def adjacent (L : ℕ) (u v : Vertex L) : Prop :=
  earlierNeighbor L u.val v.val ∨ earlierNeighbor L v.val u.val

def Proper {L q : ℕ} (f : Coloring L q) : Prop :=
  ∀ u v, adjacent L u v → f u ≠ f v

def push {L q : ℕ} (s : State L q) (c : Fin q) : State L q :=
  fun r => if h : r.val = 0 then c else s ⟨r.val - 1, by omega⟩

def stateIndex (q : ℕ) : (L : ℕ) → State L q ≃ Fin (q ^ L)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ r => r.elim0
      left_inv := fun _ => funext fun r => r.elim0
      right_inv := fun x => Fin.ext (by
        have hx : x.val < 1 := by simpa only [pow_zero] using x.isLt
        change 0 = x.val
        omega) }
  | L + 1 =>
    (Fin.consEquiv (fun _ : Fin (L + 1) => Fin q)).symm.trans
      (((Equiv.refl (Fin q)).prodCongr (stateIndex q L)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ']))))

/-- Check the unary constraint and the edges to the left and above, when present. -/
def gridTest {L q : ℕ} (allow : Vertex L → Fin q → Bool)
    (pos : ℕ) (s : State L q) (c : Fin q) : Bool :=
  if h : pos < L * L then
    (allow ⟨pos, h⟩ c &&
      (if pos % L ≠ 0 then
        if hL : 0 < L then decide (s ⟨0, hL⟩ ≠ c) else false
      else true)) &&
      (if hL : 0 < L ∧ L ≤ pos then decide (s ⟨L - 1, by omega⟩ ≠ c) else true)
  else false

/-- Build each suffix table once. A transition reads one entry of the next table. -/
def suffixTable {L q : ℕ} (test : ℕ → State L q → Fin q → Bool) :
    ℕ → ℕ → Vector ℕ (q ^ L)
  | _, 0 => Vector.replicate _ 1
  | pos, n + 1 =>
    let index := stateIndex q L
    let next := suffixTable test (pos + 1) n
    Vector.ofFn fun k =>
      let s := index.symm k
      ∑ c : Fin q, if test pos s c then next.get (index (push s c)) else 0

def gridCount (L q : ℕ) (allow : Vertex L → Fin q → Bool) : ℕ :=
  if hq : 0 < q then
    (suffixTable (gridTest allow) 0 (L * L)).get
      (stateIndex q L (fun _ => ⟨0, hq⟩))
  else if L = 0 then 1 else 0

def pinned {L q : ℕ} (i j : Vertex L) (a : Fin q) (v : Vertex L) (c : Fin q) : Bool :=
  !decide (v = i ∨ v = j) || decide (c = a)

def pairCounts (L q : ℕ) : ℕ × Vector (Vector ℕ (L * L)) (L * L) :=
  (gridCount L q (fun _ _ => true),
    Vector.ofFn fun i => Vector.ofFn fun j => ∑ a : Fin q, gridCount L q (pinned i j a))

open scoped Classical in
noncomputable def totalColorings (L q : ℕ) : ℕ :=
  Fintype.card {f : Coloring L q // Proper f}

open scoped Classical in
noncomputable def equalColorings (L q : ℕ) (i j : Vertex L) : ℕ :=
  Fintype.card {f : Coloring L q // Proper f ∧ f i = f j}

noncomputable def agreementProbability (L q : ℕ) (i j : Vertex L) : ℚ :=
  (equalColorings L q i j : ℚ) / totalColorings L q

def allPairProbabilities (L q : ℕ) : Option (Vector (Vector ℚ (L * L)) (L * L)) :=
  let counts := pairCounts L q
  if counts.1 = 0 then none else
    some (counts.2.map fun row => row.map fun (n : ℕ) => (n : ℚ) / counts.1)

/-- Each vertex appears in a nonempty interval of bags, and every edge fits in a bag. -/
def IsPathDecomposition (L : ℕ) (bags : Vertex L → Finset (Vertex L)) : Prop :=
  (∀ v, ∃ k, v ∈ bags k) ∧
  (∀ u v, adjacent L u v → ∃ k, u ∈ bags k ∧ v ∈ bags k) ∧
  (∀ v a b c, a ≤ b → b ≤ c → v ∈ bags a → v ∈ bags c → v ∈ bags b)

theorem main :
    (∀ L q, (pairCounts L q).1 = totalColorings L q ∧
      ∀ i j : Vertex L, ((pairCounts L q).2.get i).get j = equalColorings L q i j) ∧
    (∀ L q, allPairProbabilities L q =
      if totalColorings L q = 0 then none else
        some (Vector.ofFn fun i => Vector.ofFn fun j => agreementProbability L q i j)) ∧
    (∀ L, ∃ bags : Vertex L → Vertex L → Finset (Vertex L),
      (∀ i, IsPathDecomposition L (bags i)) ∧
      (∀ i k, (bags i k).card ≤ L + 2) ∧
      (∀ u v, ∃ i k, u ∈ bags i k ∧ v ∈ bags i k)) ∧
    (∀ L q,
      Fintype.card (Option (Vertex L × Vertex L × Fin q) × Vertex L × State L q × Fin q) =
        (1 + q * L ^ 4) * L ^ 2 * q ^ (L + 1)) := by
  sorry

end OMA.S_mo_45526
