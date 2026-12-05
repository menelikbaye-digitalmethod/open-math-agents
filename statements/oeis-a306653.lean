import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Tactic

/-!
# Granvik's shifted Möbius sum and its Dirichlet generating function
Source: https://oeis.org/A306653
Credit: @NOELOO6

The sequence table and the programs divide the headline double sum
by n. Both conventions are explicit below. Index i runs from zero
through n−1, so i+1 runs through the original representatives 1..n.
The membership in A056911 is exactly the odd squarefree condition.
The prime product and both forms of the correction hold on Re(s)>1.
-/
namespace OMA.S_oeis_a306653
open Finset ArithmeticFunction Complex

def headline (p n : ℕ) : ℤ := ∑ i∈range n,∑ k∈n.divisors,
  if n/k∣i+1 ∧ k∣i+1+2^p then moebius (n/k)*(n/k:ℕ)*moebius k*k else 0
def a (p n : ℕ) : ℤ := headline p n/(n:ℤ)
noncomputable def summand (p : ℕ) (s : ℂ) (n : ℕ) := (a p n:ℂ)*(n:ℂ)^(-s)
noncomputable def factor (s : ℂ) (q : Nat.Primes) := 1-2*(q.val:ℂ)^(-s)

theorem main : (∀ p, 0<p → ∀ n, headline p n=(n:ℤ)*a p n ∧
      3*a p n=(n.divisors.card:ℤ)*(3*moebius n+
        if 4∣n ∧ ¬2∣n/4 ∧ Squarefree (n/4) then 2*liouville n else 0)) ∧
    (∀ p q, 0<p → 0<q → ∀ n, a p n=a q n) ∧
    (∀ p, 0<p → ∀ s : ℂ, 1<s.re →
      Summable (fun n => ‖summand p s n‖) ∧ Multipliable (factor s) ∧
      (∑' n,summand p s n)=(∏' q,factor s q)*(1+(2:ℂ)^(1-s)/(2^s-2)) ∧
      HasSum (fun j : ℕ => 1/(2*((2:ℂ)^(s-1))^(j+2))) ((2:ℂ)^(1-s)/(2^s-2))) := by
  sorry

end OMA.S_oeis_a306653
