import Mathlib

/-!
# OEIS A263104: The conjectured formula for optimal edge multiplicities

Sources: https://oeis.org/A263104 and https://oeis.org/A263103

For each total k of edges, consider loopless multigraphs on three vertices
with positive edge multiplicities between every pair. The sequence lists,
in ascending order, the multiplicities of the unique arrangement minimizing
the number of closed trails, counted up to rotation and reversal.
-/

namespace OMA.S_oeis_a263104

/-- A representation by the multiplicity assigned to each of the three vertex pairs.
For distinct vertices v and w, the pair is indexed by the sum of their indices. -/
def multiplicity (a b c : ℕ) (v w : Fin 3) : ℕ :=
  match v.val + w.val with
  | 1 => a
  | 2 => b
  | _ => c

/-- The vertex at the next position, following the last position cyclically
back to the first. This is only used on nonempty lists of vertices. -/
def nextIndex {len : ℕ} (i : Fin len) : Fin len :=
  ⟨(i.val + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A rooted oriented closed trail, represented by cyclic vertices and the tags
of edges connecting consecutive vertices. Tags are local to a vertex pair. -/
def IsTrail {len : ℕ} (a b c : ℕ) (vertices : Fin len → Fin 3)
    (tags : Fin len → Fin (a + b + c)) : Prop :=
  (∀ i, vertices i ≠ vertices (nextIndex i) ∧
    (tags i).val < multiplicity a b c (vertices i) (vertices (nextIndex i))) ∧
  Function.Injective fun i =>
    ((vertices i).val + (vertices (nextIndex i)).val, (tags i).val)

/-- Each unrooted unoriented trail of length len has 2*len presentations.
Closed trails of length one are impossible because there are no loops. -/
noncomputable def cycleCount (a b c : ℕ) : ℕ :=
  ∑ len ∈ Finset.Icc 2 (a + b + c),
    Set.ncard {trail : (Fin len → Fin 3) × (Fin len → Fin (a + b + c)) |
      IsTrail a b c trail.1 trail.2} / (2 * len)

def IsArrangement (k a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = k

def IsOptimal (k a b c : ℕ) : Prop :=
  IsArrangement k a b c ∧
  ∀ a' b' c', IsArrangement k a' b' c' → cycleCount a b c ≤ cycleCount a' b' c'

/-- The source formula evaluated at sequence index n. -/
def predicted (n : ℕ) : ℕ :=
  (n + 4 * (n % 3) - 1) / 9

theorem main : ∀ k : ℕ, 21 ≤ k →
    ∃ t : ℕ × ℕ × ℕ, IsOptimal k t.1 t.2.1 t.2.2 ∧
      (65 ≤ 3 * k → t.1 = predicted (3 * k)) ∧
      (65 ≤ 3 * k + 1 → t.2.1 = predicted (3 * k + 1)) ∧
      (65 ≤ 3 * k + 2 → t.2.2 = predicted (3 * k + 2)) ∧
      (∀ a b c, IsOptimal k a b c → (a, b, c) = t) := by
  sorry

end OMA.S_oeis_a263104
