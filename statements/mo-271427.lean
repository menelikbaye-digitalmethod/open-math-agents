import Mathlib
/-! # Questions about cluster X-varieties and amalgamation
https://mathoverflow.net/questions/271427

Finite-rank amalgamation on positive X-coordinates. S and T are the embedded
index sets, F contains their frozen overlap, c is the amalgamated matrix.
-/
namespace OMA.S_mo_271427
def Supported {K : Type*} (S : Set K) (a : K → K → ℚ) := ∀ i j, i ∉ S ∨ j ∉ S → a i j = 0
def mutate {K : Type*} [DecidableEq K] (a : K → K → ℚ) (k i j : K) := if i = k ∨ j = k then -a i j else a i j + (|a i k| * a k j + a i k * |a k j|) / 2
noncomputable def xm {K : Type*} [DecidableEq K] (a : K → K → ℚ) (x : K → ℝ) (k i : K) := if i = k then (x k)⁻¹ else x i * (1 + (x k) ^ (-(SignType.sign (a i k) : ℤ))) ^ (-(a i k : ℝ))
theorem main : ∀ {K : Type} [Fintype K] [DecidableEq K] (S T F : Set K) (_ : S ∪ T = Set.univ) (_ : S ∩ T ⊆ F) (a b : K → K → ℚ) (_ : Supported S a) (_ : Supported T b) (d : K → ℚ) (_ : ∀ i, 0 < d i) (_ : ∀ i j, a i j / d j = -(a j i / d i)) (_ : ∀ i j, b i j / d j = -(b j i / d i)) (x y : K → ℝ) (_ : ∀ i, 0 < x i ∧ 0 < y i) (_ : ∀ i, i ∉ S → x i = 1) (_ : ∀ i, i ∉ T → y i = 1),
 let c := fun i j => a i j + b i j
 let z := fun i => x i * y i
 (∀ i j, c i j / d j = a i j / d j + b i j / d j) ∧
 (∀ k, k ∈ S → k ∉ F → (∀ i j, mutate c k i j = mutate a k i j + b i j) ∧ (∀ i, xm c z k i = xm a x k i * y i)) ∧
 (∀ k, k ∈ T → k ∉ F → (∀ i j, mutate c k i j = a i j + mutate b k i j) ∧ (∀ i, xm c z k i = x i * xm b y k i)) := by sorry
end OMA.S_mo_271427
