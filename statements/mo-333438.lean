import Mathlib

/-!
# Certifying recognition of circle graphs
The source requests an implementation that returns a double-occurrence word or a
negative answer. This executable reference search has the stated output semantics.
It does not claim the running time of the published split-decomposition algorithms.

Source: https://mathoverflow.net/questions/333438
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_333438

def base (n : ℕ) := List.finRange n ++ List.finRange n

def crosses {n : ℕ} (w : List (Fin n)) (x y : Fin n) : Bool :=
  let p := w.filter (fun z => z == x || z == y)
  x != y && (p == [x,y,x,y] || p == [y,x,y,x])

def verify {n : ℕ} (g : Fin n → Fin n → Bool) (w : List (Fin n)) : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v => crosses w u v == g u v

def recognize {n : ℕ} (g : Fin n → Fin n → Bool) :=
  (base n).permutations.find? (verify g)

def representation {n : ℕ} (g : Fin n → Fin n → Bool) (w : List (Fin n)) :=
  w.Perm (base n) ∧ ∀ u v, crosses w u v = g u v

theorem main : ∀ {n : ℕ} (g : Fin n → Fin n → Bool),
    (∀ w, recognize g = some w → representation g w) ∧
    (recognize g = none ↔ ¬ ∃ w, representation g w) := by
  sorry

end OMA.S_mo_333438
