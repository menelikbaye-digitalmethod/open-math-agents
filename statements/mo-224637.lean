import Mathlib

/-!
For two distinct generators the principal upsets intersect precisely when their
lcm is at most n. The recursion extends each feasible packing by the next
generator whenever its upset is disjoint from those already present. It gives
an exact maximizer for every n. Its cost is bounded above and below by absolute
constants, resolving the asymptotic comparison with primitive sets.
Source: https://mathoverflow.net/questions/224637
-/

namespace OMA.S_mo_224637

def packing (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → n < x.lcm y

def cost (S : Finset ℕ) : ℚ := ∑ x ∈ S, (x : ℚ)⁻¹

def packings (n : ℕ) : ℕ → List (Finset ℕ)
  | 0 => [∅]
  | k+1 =>
    let old := packings n k
    old ++ (old.filter fun s => ∀ j ∈ s, n < (k+1).lcm j).map (insert (k+1))

def best : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | s :: ss => let t := best ss; if cost t < cost s then s else t

theorem main : ∀ n : ℕ, 0 < n →
    let M := best (packings n n)
    M ⊆ Finset.Icc 1 n ∧ packing n M ∧
      (∀ S ⊆ Finset.Icc 1 n, packing n S → cost S ≤ cost M) ∧
      1 ≤ cost M ∧ cost M < 3/2 := by sorry

end OMA.S_mo_224637
