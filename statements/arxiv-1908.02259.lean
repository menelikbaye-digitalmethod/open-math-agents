import Mathlib

/-!
# Height sequences of plane trees are in bijection with Dyck paths (height process ↔ contour process)

Source: https://arxiv.org/abs/1908.02259 (Luca Lionni, Jean-François Marckert, Iterated foldings of
discrete spaces and their limits: candidates for the role of Brownian map in higher dimensions,
Section 3.1, the lemma on the map Φ_n^{H→C} stated right after Lemma [lem:TtoC] and its proof)

> The map Φ_n^{H→C} : H_n → Dyck_{2n}, H[0,n] ↦ C[0,2n], which sends a height process H[0,n] (of a
> tree T) to the corresponding contour process (the one of the tree T) is a bijection.
> Proof. The bijection is simple: both processes start at 0, and the contour process ends at 0. The
> successive values in H[1,n] correspond to the first visit times of the nodes according to the
> lexicographical order. These heights are then the successive heights of the contour process C[0,2n]
> at the times t_i such that C_{t_i} = C_{t_i − 1} + 1, since the contour process increases every time a
> new node is visited.

with, in the paper,
H_n = {H([0,n]) : H_0 = 0, ΔH_i ≤ 1 and H_i > 0 for i ≥ 1} and
Dyck_{2n} = {S([0,2n]) : S_0 = S_{2n} = 0, ΔS_i ∈ {−1,1} and S_i ≥ 0 for all i ∈ [1,2n]}.

What is stated: the bijection H_n ↔ Dyck_{2n}, in the explicit form given by the paper's proof and
without mentioning trees: the map C ↦ (0, C_{t_1}, ..., C_{t_n}), where t_1 < ... < t_n are the times
of the up-steps of C (C_{t_i} = C_{t_i − 1} + 1), is a bijection from Dyck_{2n} onto H_n, for every
n ≥ 0. The paper's Φ_n^{H→C} is the inverse of this map (this is exactly the characterisation used in
its proof); the identification of H and C with the height and contour sequences of a plane tree
(the two other lemmas of that section) is not formalized here.

Conventions: a sequence X([0,m]) is the list [X_0, ..., X_m] of length m + 1. Values are in ℕ, which
is harmless since both sets only contain nonnegative sequences (so S_i ≥ 0 is automatic, and
ΔS_i ∈ {−1,1} reads S_{i+1} = S_i + 1 or S_i = S_{i+1} + 1). `List.IsChain r` states r between
consecutive entries; `H.tail` is (H_1, ..., H_n). `upHeights S` lists the values S_{i+1} at the up-steps
S_{i+1} = S_i + 1, in increasing order of i.
-/

namespace OMA.S_arxiv_1908_02259

/-- The heights reached by the up-steps of a path `[S_0, S_1, ...]`, in order. -/
def upHeights : List ℕ → List ℕ
  | a :: b :: t => if b = a + 1 then b :: upHeights (b :: t) else upHeights (b :: t)
  | _ => []

/-- The set `H_n` of height sequences: `H_0 = 0`, `H_{i+1} - H_i ≤ 1`, `H_i > 0` for `i ≥ 1`. -/
def HSet (n : ℕ) : Set (List ℕ) :=
  {H | H.length = n + 1 ∧ H.head? = some 0 ∧ H.IsChain (fun a b => b ≤ a + 1) ∧ ∀ x ∈ H.tail, 0 < x}

/-- The set `Dyck_{2n}` of Dyck paths with `2n` steps, as sequences of heights. -/
def Dyck (n : ℕ) : Set (List ℕ) :=
  {S | S.length = 2 * n + 1 ∧ S.head? = some 0 ∧ S.getLast? = some 0 ∧
    S.IsChain (fun a b => b = a + 1 ∨ a = b + 1)}

theorem main : ∀ n : ℕ, Set.BijOn (fun S => 0 :: upHeights S) (Dyck n) (HSet n) := by
  sorry

end OMA.S_arxiv_1908_02259
