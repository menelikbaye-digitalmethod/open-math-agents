import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Wechsler's least-unused-bit walk and the skew-binary carry
Source: https://oeis.org/A339451
Credit: @NOELOO6

At move n the walk leaves a(n). Its outgoing button is the least
bit that has never been used on a previous departure from this same
vertex. Knuth's mergesort counter in A182105 uses the largest power
of two dividing its positive row number as its stop value. Its output
and its base-two logarithm (A215020) are indexed from one in OEIS.
The first move thus corresponds to their first terms. The canonical
skew-binary weights are 2^(i+1)−1.
-/
namespace OMA.S_oeis_a339451
open Finset

def Used (a b : ℕ → ℕ) (n k : ℕ) := ∃ u,u<n ∧ a u=a n ∧ b u=k
def Greedy (a b : ℕ → ℕ) := a 0=0 ∧ ∀ n,
  a (n+1)=a n ^^^ 2^b n ∧ ¬Used a b n (b n) ∧ ∀ k<b n,Used a b n k

def level (j : ℕ) := j.factorization 2
def merge : ℕ → ℕ×ℕ
  | 0 => (1,1)
  | n+1 => let p:=merge n
           if p.2=2^level p.1 then (p.1+1,1) else (p.1,2*p.2)

def canonical (d : ℕ → ℕ → ℕ) := (∀ i,d 0 i=0) ∧
  (∀ n i,d n i≤2) ∧ (∀ n i j,d n i=2 → j < i → d n j=0) ∧
  (∀ n i j,d n i=2 → d n j=2 → i=j) ∧
  ∀ n N,n≤N → ∑ i∈range N,d n i*(2^(i+1)-1)=n

def updateDigit (d : ℕ → ℕ) (k i : ℕ) := if i=k then d i+1 else if i+1=k then 0 else d i

theorem main : (∃ a b,Greedy a b) ∧ ∀ a b,Greedy a b →
    (∀ n,b n=(merge n).2.log2 ∧ ((a (n+1):ℤ)-(a n:ℤ)).natAbs=(merge n).2) ∧
    ∃ d : ℕ → ℕ → ℕ,canonical d ∧ ∀ n,
      d (n+1) (b n)=d n (b n)+1 ∧
      (∀ i,b n < i → d (n+1) i=d n i) ∧
      (∀ i,d n i=2 ↔ i+1=b n) ∧
      ∀ i,d (n+1) i=updateDigit (d n) (b n) i := by
  sorry

end OMA.S_oeis_a339451
