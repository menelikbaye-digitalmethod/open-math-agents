import Mathlib
/-! # Derivative with multiple summation operators
https://mathoverflow.net/questions/291466

The coordinate derivatives are for the real extension, not a first-order test for the binary problem. For the binary problem one can instead enumerate feasible assignments and maximize a product of gains. `side` allows additional retrieval restrictions (e.g. the neighborhood relation).
-/
namespace OMA.S_mo_291466
variable {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V] [DecidableEq O]
noncomputable def gain (w : V → O → ℝ) (l : V → V → ℝ) (u : V → ℝ) (x : V → O → ℝ) (y : V → V → O → ℝ) (i : V) :=
 (∑ k, w i k * x i k) + (∑ k, ∑ j, (w i k / l i j) * y i j k) - u i
noncomputable def utility (w : V → O → ℝ) (l : V → V → ℝ) (u : V → ℝ) (x : V → O → ℝ) (y : V → V → O → ℝ) := ∑ i, -Real.log (gain w l u x y i)
abbrev Plan (V O : Type*) := (V → O → Bool) × (V → V → O → Bool)
def cache (p : Plan V O) (i : V) (k : O) : ℝ := if p.1 i k then 1 else 0
def fetch (p : Plan V O) (i j : V) (k : O) : ℝ := if p.2 i j k then 1 else 0
variable (w : V → O → ℝ) (l : V → V → ℝ) (u C : V → ℝ) (side : Plan V O → Prop)
noncomputable def feasible : Finset (Plan V O) := by
 classical
 exact Finset.univ.filter fun p => (∀ i, (∑ k, cache p i k) ≤ C i) ∧ (∀ i k, (∑ j, fetch p i j k) ≤ 1) ∧ (∀ i j k, fetch p i j k ≤ cache p j k) ∧ (∀ i, 0 < gain w l u (cache p) (fetch p) i) ∧ side p
variable (x : V → O → ℝ) (y : V → V → O → ℝ) (a b : V) (c : O)
theorem main :
 ((∀ i, 0 < gain w l u x y i) →
 HasDerivAt (fun t => utility w l u (fun i k => x i k + (if i = a then if k = c then 1 else 0 else 0) * t) y) (-(w a c / gain w l u x y a)) 0 ∧
 HasDerivAt (fun t => utility w l u x (fun i j k => y i j k + (if i = a then if j = b then if k = c then 1 else 0 else 0 else 0) * t)) (-((w a c / l a b) / gain w l u x y a)) 0) ∧
 (let F := feasible w l u C side
  let P := fun p : Plan V O => ∏ i, gain w l u (cache p) (fetch p) i
  ∀ hF : F.Nonempty, ∃ p ∈ F, utility w l u (cache p) (fetch p) = -Real.log ((F.image P).max' (hF.image P)) ∧ ∀ q ∈ F, utility w l u (cache p) (fetch p) ≤ utility w l u (cache q) (fetch q)) := by sorry
end OMA.S_mo_291466
