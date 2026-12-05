import Mathlib

namespace OMA.S_mo_467344

abbrev Entry := ℕ × List ℕ

def includeItem (w : ℕ) (x : Entry) : Entry := (w+x.1, w::x.2)

def subsets : List ℕ → List Entry
  | [] => [(0, [])]
  | w::ws => let lower := subsets ws; lower ++ lower.map (includeItem w)

/-- At output tick i+j, the two cursors can read only lower-stage entries i and j.
Empty reads denote exhaustion of the lower row, whose length is known. -/
inductive MergeTrace (w : ℕ) (row : List Entry) : ℕ → ℕ → List Entry → Prop where
  | done {i j} : row[i]? = none → row[j]? = none → MergeTrace w row i j []
  | left {i j x xs} : row[i]? = some x →
      (∀ y, row[j]? = some y → x.1 ≤ w+y.1) →
      MergeTrace w row (i+1) j xs → MergeTrace w row i j (x::xs)
  | right {i j y ys} : row[j]? = some y →
      (∀ x, row[i]? = some x → w+y.1 < x.1) →
      MergeTrace w row i (j+1) ys → MergeTrace w row i j (includeItem w y::ys)

/-- Each tick visits unfinished stages from the empty-input stage up.
A stage emits one item per visit and caches it for the two cursors above. -/
inductive Network : List ℕ → List (List Entry) → Prop where
  | seed : Network [] [[(0, [])]]
  | stage {w ws hi lo earlier} : Network ws (lo::earlier) →
      MergeTrace w lo 0 0 hi → Network (w::ws) (hi::lo::earlier)

theorem main : ∀ ws : List ℕ, ws.Nodup → (∀ w ∈ ws, 0 < w) →
    ∃ out earlier, Network ws (out::earlier) ∧ out.Perm (subsets ws) ∧
      out.Pairwise (fun x y => x.1 ≤ y.1) ∧
      (∀ tick : ℕ, ((out::earlier).filter (fun row => tick < row.length)).length ≤ ws.length+1) ∧
      ((out::earlier).map List.length).sum = 2^(ws.length+1)-1 := by sorry

end OMA.S_mo_467344
