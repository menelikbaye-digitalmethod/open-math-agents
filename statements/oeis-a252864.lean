import Mathlib

/-!
# Stoll's recurrence for A252864

Source: https://oeis.org/A252864
Conjecture: Michael Stoll (MathOverflow 195207, answer 195264)

A252864 counts the pairs in generation n of the tree T whose root is (0, 0) and in which every
node (j, k) has the two children (j, k+1) and (k, j+k); a pair enters the tree only at its first
occurrence, so a pair that already appeared, in an earlier generation or earlier in the same
generation, is discarded. Conjecture: |g(n)| = |g(n-1)| + |g(n-3)| for n >= 12.

`runL n` is the state after `n` generations: the pairs seen so far, generation `n`, and the list
of generation sizes. The children of each node of the current generation are added in order,
first `(j, k+1)` and then `(k, j+k)`, against one common set of pairs already seen, so repeats
inside a generation are discarded as well. `A n` is the size of generation `n`, with `A 0 = 1`
for the root, matching the offset 0 of the entry. The definitions follow the MIT formalization
of Rafał Wiktorowicz (github.com/braun-systems/oeis-lean, `A252864/src/TEZA.lean`).
-/

namespace OMA.S_oeis_a252864

/-- A node of the tree: an ordered pair of natural numbers. -/
abbrev Node := Nat × Nat

/-- The first rule: `(j, k) ↦ (j, k+1)`. -/
def childA (p : Node) : Node := (p.1, p.2 + 1)

/-- The second rule: `(j, k) ↦ (k, j+k)`. -/
def childB (p : Node) : Node := (p.2, p.1 + p.2)

/-- Add both children of `p` to the state (pairs seen, next generation), discarding every pair
that has already occurred. -/
def FL (st : List Node × List Node) (p : Node) : List Node × List Node :=
  let push := fun (st : List Node × List Node) (c : Node) =>
    if st.1.contains c then st else (c :: st.1, c :: st.2)
  push (push st (childA p)) (childB p)

/-- The whole next generation, with one common set of pairs seen. -/
def stepAllL (seen : List Node) (cur : List Node) : List Node × List Node :=
  cur.foldl FL (seen, [])

/-- The state after `n` generations: (pairs seen, generation `n`, sizes of generations 0..n). -/
def runL : Nat → List Node × List Node × List Nat
  | 0 => ([(0, 0)], [(0, 0)], [1])
  | n + 1 =>
    let (s, cur, sizes) := runL n
    let (s', nxt) := stepAllL s cur
    (s', nxt, sizes ++ [nxt.length])

/-- A252864: the number of pairs in generation `n` of the tree. -/
def A (n : Nat) : Nat := (runL n).2.1.length

/-- **Stoll's conjecture**: `a(n) = a(n-1) + a(n-3)` for all `n ≥ 12`. -/
theorem main : ∀ n : Nat, 12 ≤ n → A n = A (n - 1) + A (n - 3) := by
  sorry

end OMA.S_oeis_a252864
