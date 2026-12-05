import Mathlib

/-! # What is the underlying graphical calculus of the Interactions-Round-a-Face lattice model?
Source: https://mathoverflow.net/questions/21164 -/

namespace OMA.S_mo_21164

abbrev Site (m n : ℕ) := Fin m × Fin n

def corner {m n : ℕ} [NeZero m] [NeZero n] (f : Site m n) (k : Fin 4) : Site m n :=
  if k = 0 then f else if k = 1 then (f.1, f.2 + 1)
  else if k = 2 then (f.1 + 1, f.2 + 1) else (f.1 + 1, f.2)

abbrev Leg (m n : ℕ) := Site m n × Fin 4

def copyLeg {A : Type*} [DecidableEq A] (a b : A) : ℝ := if a = b then 1 else 0

abbrev Row (n : ℕ) (A : Type) := Fin n → A

def transfer {n : ℕ} [NeZero n] {A : Type} (W : (Fin 4 → A) → ℝ) : Matrix (Row n A) (Row n A) ℝ :=
  fun u v => ∏ j : Fin n, W ![u j, u (j+1), v (j+1), v j]

/-- Product of all local weights down a cylinder, for fixed exterior and interior rows. -/
def path {R : Type} (T : Matrix R R ℝ) (u : R) : List R → R → ℝ
  | [], v => T u v
  | r :: rs, v => T u r * path T r rs v

/-- Closed tensor contraction; evaluation of an open strip by matrix composition;
and closing the strip by trace. -/
theorem main : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (A : Type) [Fintype A] [DecidableEq A] (W : (Fin 4 → A) → ℝ),
    ((∑ s : Site m n → A, ∏ f : Site m n, W (fun k => s (corner f k))) =
    ∑ x : Leg m n → A,
      (∏ f : Site m n, W (fun k => x (f, k))) *
      ∏ v : Site m n, (∑ a : A,
        ∏ l ∈ Finset.univ.filter (fun l : Leg m n => corner l.1 l.2 = v),
          copyLeg a (x l))) ∧
    let T := transfer (n := n) W
    (∀ k (u v : Row n A), (∑ t : Fin k → Row n A, path T u (List.ofFn t) v) = (T ^ (k+1)) u v) ∧
    (∀ k, (∑ u : Row n A, ∑ t : Fin k → Row n A, path T u (List.ofFn t) u) = (T ^ (k+1)).trace) := by sorry

end OMA.S_mo_21164
