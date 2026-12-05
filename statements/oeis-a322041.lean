import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Sloane's coordination shells for the quotient triangular grid
Source: https://oeis.org/A322041
Credit: @NOELOO6

In the Eisenstein basis 1,ω the six lattice neighbors have differences
±(1,0), ±(0,1), ±(1,1). Coordinates are residues modulo m+1, covering
every positive modulus. The entry is the number of vertices at simple
graph distance k from zero.
-/
namespace OMA.S_oeis_a322041
open Finset
abbrev V (m : ℕ) := Fin (m+1) × Fin (m+1)
def inc {m : ℕ} (a : Fin (m+1)) : Fin (m+1) := ⟨if a.val=m then 0 else a.val+1,by split <;> omega⟩
def posStep {m : ℕ} (p q : V m) : Prop :=
  q=(inc p.1,p.2) ∨ q=(p.1,inc p.2) ∨ q=(inc p.1,inc p.2)
def G (m : ℕ) : SimpleGraph (V m) where
  Adj p q := p≠q ∧ (posStep p q ∨ posStep q p)
  symm := by constructor; rintro p q ⟨ne,h⟩; exact ⟨ne.symm,h.symm⟩
  loopless := by constructor; simp
noncomputable def T (m k : ℕ) : ℕ := by
  classical exact ((univ : Finset (V m)).filter fun p => (G m).dist (0,0) p=k).card
def predicted (n k : ℕ) :=
  if k=0 then 1 else if 2*k<n then 6*k else if 2*k=n then 6*k-3
  else if 3*k<2*n then 6*(2*n-3*k) else if 3*k=2*n then 2 else 0

theorem main : (∀ m k, T m k=predicted (m+1) k) ∧
    (∀ m k, 0<k → (T m k=6*k ↔ 2*k<m+1)) ∧
    (∀ m k, 0<T m k ↔ k≤2*(m+1)/3) ∧
    (∀ m, m-2*(m+1)/3=m/3) := by
  sorry

end OMA.S_oeis_a322041
