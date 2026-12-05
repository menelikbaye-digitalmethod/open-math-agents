import Mathlib

namespace OMA.S_mo_68486

abbrev Row (b : ℕ) := Finset (Fin b)
abbrev Perm (b : ℕ) := Equiv.Perm (Fin b)

def block {b : ℕ} (base : List (Row b)) (p : Perm b) : List (Row b) :=
  base.map fun row => row.map p.toEmbedding

def rows {b : ℕ} (base : List (Row b)) (ps : List (Perm b)) : List (Row b) :=
  base ++ ps.flatMap (block base)

def compatible {b : ℕ} (r s : Row b) : Prop := (r ∩ s).card ≤ 1

instance {b : ℕ} (r s : Row b) : Decidable (compatible r s) :=
  inferInstanceAs (Decidable ((r ∩ s).card ≤ 1))

def search {b : ℕ} (base : List (Row b)) : ℕ → Finset (List (Perm b))
  | 0 => if base.Pairwise compatible then {[]} else ∅
  | k+1 => (search base k).biUnion fun ps =>
      (Finset.univ.filter fun p : Perm b =>
        (block base p).Pairwise compatible ∧
        ∀ r ∈ rows base ps, ∀ s ∈ block base p, compatible r s).image (fun p => ps ++ [p])

theorem main : ∀ (b : ℕ) (base : List (Row b)) (k : ℕ) (ps : List (Perm b)),
    ps ∈ search base k ↔ ps.length = k ∧ (rows base ps).Pairwise compatible := by sorry

end OMA.S_mo_68486
