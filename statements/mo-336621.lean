import Mathlib

/-! # Toric Fan for the Du Val's singularities D_n and E_n
Source: https://mathoverflow.net/questions/336621

We formalize the essential toric obstruction: the exceptional graph of a
minimal resolution of a D or E Du Val singularity is a tripod, whereas the
exceptional curves in a subdivision of one two-dimensional cone form a chain.
-/
namespace OMA.S_mo_336621

abbrev Vertex (a b c : ℕ) := Option (Fin 3 × ℕ)

def armLength (a b c : ℕ) (i : Fin 3) : ℕ := ![a,b,c] i

def vertices (a b c : ℕ) : Set (Vertex a b c) :=
  {v | match v with
    | none => True
    | some (i,j) => j < armLength a b c i}

def adjacent {a b c : ℕ} (v w : Vertex a b c) : Prop :=
  match v, w with
  | none, some (_,j) | some (_,j), none => j = 0
  | some (i,j), some (k,l) => i = k ∧ (j+1=l ∨ l+1=j)
  | none, none => False

def HasResolutionFan (a b c : ℕ) : Prop :=
  ∃ (lo hi : ℚ) (rays : Finset ℚ), lo < hi ∧
    (∀ r ∈ rays, lo < r ∧ r < hi) ∧
    ∃ e : vertices a b c ≃ {r // r ∈ rays},
      ∀ v w, adjacent (a:=a) (b:=b) (c:=c) v.val w.val ↔
        v ≠ w ∧ ¬ ∃ r ∈ rays,
          (e v).val < r ∧ r < (e w).val ∨ (e w).val < r ∧ r < (e v).val

/-- The D and E exceptional graphs are tripods, hence cannot be the chain
of interior rays in a subdivision of a two-dimensional cone. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n → ¬ HasResolutionFan 1 1 (n-3)) ∧
    ¬ HasResolutionFan 1 2 2 ∧ ¬ HasResolutionFan 1 2 3 ∧ ¬ HasResolutionFan 1 2 4 := by sorry

end OMA.S_mo_336621
