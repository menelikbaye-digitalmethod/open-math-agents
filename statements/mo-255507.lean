import Mathlib
/-! # Efficient algorithm for rearranging a warehouse?
https://mathoverflow.net/questions/255507

Hamiltonian-path reduction for the decision version. Each vertex has a pickup
and a delivery shelf (the optional buffer is a third shelf). Unit articles,
unit capacities, and a depot. Distances between distinct locations are 1 or 2.
-/
namespace OMA.S_mo_255507
abbrev Loc (n : ℕ) := Option (Fin n × Fin 3)
def dist {n} (g : Fin n → Fin n → Bool) (x y : Loc n) : ℕ :=
  if x = y then 0 else match x,y with
  | some (i,_), some (j,_) => if i = j || g i j then 1 else 2
  | _,_ => 1
structure Move (n : ℕ) where
  item : Fin n
  dest : Fin 3
def run {n} (g : Fin n → Fin n → Bool) (p : Fin n → Fin 3) (x : Loc n) : List (Move n) → Option ℕ
  | [] => if ∀ i, p i = 1 then some 0 else none
  | m :: ms => if p m.item = m.dest then none else
    (run g (Function.update p m.item m.dest) (some (m.item,m.dest)) ms).map
      (fun k => 1 + dist g x (some (m.item,p m.item)) + dist g (some (m.item,p m.item)) (some (m.item,m.dest)) + k)
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ g : Fin n → Fin n → Bool, (∀ i j, g i j = g j i) →
  ((∃ l : List (Fin n), l.Perm (List.finRange n) ∧ l.IsChain (fun i j => g i j = true)) ↔
  ∃ ms : List (Move n), ∃ k ≤ 3*n, run g (fun _ => 0) none ms = some k) := by sorry
end OMA.S_mo_255507
