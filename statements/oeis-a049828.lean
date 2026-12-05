import Mathlib

/-!
# OEIS A049828: Triangular array T given by rows: T(n,k)=sum of remainders when Euclidean algorithm acts on n,k; for k=1,2,...,n; n >= 1.

Source: https://oeis.org/A049828

Conjecture (formalized part): T(n,n) = 0 for every n.
-/

namespace OMA.S_oeis_a049828

def euclAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, a, b => if b = 0 then 0 else a % b + euclAux f b (a % b)

def eucl (a b : ℕ) : ℕ := euclAux b a b

def a049828 (m : ℕ) : ℕ :=
  ((List.range (m+1)).flatMap
    (fun n => (List.range (n+1)).map (fun k => eucl (n+1) (k+1)))).getD (m-1) 0

theorem main : ∀ n : ℕ, eucl n n = 0 := by
  sorry

end OMA.S_oeis_a049828
