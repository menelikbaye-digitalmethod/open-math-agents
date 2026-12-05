import Mathlib

/-! # Calculating non-polynomial spline functions
https://mathoverflow.net/questions/402016

Explicit reduction to a finite linear solve, given evaluations of the basis functions
and their required endpoint jets. There are `n+1` nondegenerate intervals. -/
namespace OMA.S_mo_402016

abbrev Col (n k : ℕ) := Fin (n+1) × Fin k
abbrev Row {n : ℕ} (r : Fin n → ℕ) := (Fin (n+1) × Bool) ⊕ (Σ i : Fin n, Fin (r i + 1))

def endpoint {n} (i : Fin (n+1)) (b : Bool) : Fin (n+2) := if b then i.succ else i.castSucc

def seg {n} (x : Fin (n+2) → ℝ) (i : Fin (n+1)) := Set.Icc (x i.castSucc) (x i.succ)

noncomputable def piece {n k} (f : Fin (n+1) → Fin k → ℝ → ℝ) (c : Col n k → ℝ) (i : Fin (n+1)) : ℝ → ℝ := ∑ j, fun t => c (i,j) * f i j t

noncomputable def block {n k} (i : Fin (n+1)) (v : Fin k → ℝ) (p : Col n k) : ℝ := if p.1 = i then v p.2 else 0

noncomputable def matrix {n k} (x : Fin (n+2) → ℝ) (f : Fin (n+1) → Fin k → ℝ → ℝ) (r : Fin n → ℕ) : Matrix (Row r) (Col n k) ℝ
  | .inl (i,b) => block i (fun j => f i j (x (endpoint i b)))
  | .inr ⟨i,d⟩ => fun p => block i.castSucc (fun j => iteratedDerivWithin d.val (f i.castSucc j) (seg x i.castSucc) (x i.succ.castSucc)) p - block i.succ (fun j => iteratedDerivWithin d.val (f i.succ j) (seg x i.succ) (x i.succ.castSucc)) p

def rhs {n} (y : Fin (n+2) → ℝ) (r : Fin n → ℕ) : Row r → ℝ
  | .inl (i,b) => y (endpoint i b)
  | .inr _ => 0

theorem main : ∀ {n k : ℕ} (_ : 0 < k) (x y : Fin (n+2) → ℝ) (_ : StrictMono x)
    (f : Fin (n+1) → Fin k → ℝ → ℝ) (r : Fin n → ℕ)
    (_ : ∀ (i : Fin n) (d : Fin (r i+1)) (a : Fin (n+1)), a = i.castSucc ∨ a = i.succ → ∀ j, ContDiffWithinAt ℝ (d.val : ℕ) (f a j) (seg x a) (x i.succ.castSucc))
    (c : Col n k → ℝ), (matrix x f r).mulVec c = rhs y r ↔
    (∀ i b, piece f c i (x (endpoint i b)) = y (endpoint i b)) ∧
    (∀ (i : Fin n) (d : Fin (r i+1)), iteratedDerivWithin d.val (piece f c i.castSucc) (seg x i.castSucc) (x i.succ.castSucc) = iteratedDerivWithin d.val (piece f c i.succ) (seg x i.succ) (x i.succ.castSucc)) := by sorry

end OMA.S_mo_402016
