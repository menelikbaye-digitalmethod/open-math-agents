import Mathlib

/-!
# Type-1 power sums for interval graphs

Source: https://arxiv.org/abs/2311.09685
Authors: Michele D'Adderio, Roberto Riccardi, Viola Siconolfi
Credit: @marcusbuffett

Conjectures 11.4 and 11.1, in monomial coefficients, grouped by the oriented
edges and by the blocks of the monomial composition. In a block with a fixed
orientation, the word with no graph descents is the least topological ordering.
It has no nontrivial left-to-right graph maximum exactly when the block has a
unique source. The denominators for the normalized type-1 power sums are the
products of the successive accumulated sizes within each block.
The original word and descent predicates are retained in the block sums.
-/

namespace OMA.S_arxiv_2311_09685

open Finset

/-- The interval property for the fixed labels, as in Section 2. -/
def IsInterval {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < k → k < j → G.Adj i j → G.Adj i k

/-- Acyclic orientations with arrows in order of appearance in a word. -/
def IsOrientation {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → Bool) : Prop :=
  ∃ r : Equiv.Perm (Fin n), ∀ x y, (D x y = true ↔ G.Adj x y ∧ r x < r y)

def IsSource {n : ℕ} (D : Fin n → Fin n → Bool) (s : Finset (Fin n)) (x : Fin n) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, D y x = false

def Respects {n : ℕ} (D : Fin n → Fin n → Bool) (w : List (Fin n)) : Prop :=
  w.Pairwise fun x y => D y x = false

def NoDescents {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) : Prop :=
  w.IsChain fun x y => x ≤ y ∨ G.Adj x y

def NoRecords {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) : Prop :=
  ∀ (l r : List (Fin n)) (x : Fin n), w = l ++ x :: r → l ≠ [] →
    ¬ (∀ y ∈ l, y < x ∧ ¬ G.Adj y x)

noncomputable def BlockWords {n : ℕ} (G : SimpleGraph (Fin n))
    (D : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Finset (List (Fin n)) := by
  classical
  exact (s.sort.permutations.toFinset).filter fun w => Respects D w ∧ NoDescents G w

def IsLastBlock {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → Bool)
    (s t : Finset (Fin n)) : Prop :=
  t.Nonempty ∧ (∀ x ∈ t, ∀ y ∈ s, D x y = true → y ∈ t) ∧
    ∃ w ∈ BlockWords G D t, NoRecords G w

/-- The sum of the type-1 weights over ordered pointed refinements of a block.
The last fine block is an upper set whose canonical word has no nontrivial
left-to-right graph maximum. Its prefix denominator
is the size of the current block, including all earlier fine blocks. -/
noncomputable def RefinementWeight {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → Bool) :
    ℕ → Finset (Fin n) → ℚ
  | 0, s => if s = ∅ then 1 else 0
  | fuel + 1, s => by
    classical
    exact if s = ∅ then 1 else
      ∑ t ∈ s.powerset.filter (IsLastBlock G D s), RefinementWeight G D fuel (s \ t) / (s.card : ℚ)

/-- A monomial composition is given by its positive part sizes in order. -/
def IsComposition {n k : ℕ} (β : Fin k → ℕ) : Prop :=
  (∀ i, 0 < β i) ∧ ∑ i, β i = n

noncomputable def CoarseColorings {n k : ℕ} (D : Fin n → Fin n → Bool) (β : Fin k → ℕ) :
    Finset (Fin n → Fin k) := by
  classical
  exact univ.filter fun c =>
    (∀ x y, D x y = true → c x ≤ c y) ∧
    ∀ i, (univ.filter fun x => c x = i).card = β i

noncomputable def LeftCoeff {n k : ℕ} (G : SimpleGraph (Fin n))
    (D : Fin n → Fin n → Bool) (β : Fin k → ℕ) : ℚ :=
  ∑ c ∈ CoarseColorings D β,
    ∏ i : Fin k, ((BlockWords G D (univ.filter fun x => c x = i)).card : ℚ)

noncomputable def RightCoeff {n k : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → Bool) (β : Fin k → ℕ) : ℚ :=
  ∑ c ∈ CoarseColorings D β,
    ∏ i : Fin k, RefinementWeight G D n (univ.filter fun x => c x = i)

def Inversions {n : ℕ} (D : Fin n → Fin n → Bool) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter fun e => e.2 < e.1 ∧ D e.1 e.2).card

noncomputable def Orientations {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n → Fin n → Bool) := by
  classical
  exact univ.filter (IsOrientation G)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsInterval G →
    ∀ (k : ℕ) (β : Fin k → ℕ), IsComposition (n := n) β →
      (∀ D, IsOrientation G D → LeftCoeff G D β = RightCoeff G D β) ∧
      ∀ e : ℕ,
        (∑ D ∈ (Orientations G).filter (fun D => Inversions D = e), LeftCoeff G D β) =
        ∑ D ∈ (Orientations G).filter (fun D => Inversions D = e), RightCoeff G D β := by
  sorry

end OMA.S_arxiv_2311_09685
