import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Curtz's inverse polynomial triangle and its Euler twin
Source: https://oeis.org/A133135 and https://oeis.org/A102055
Credit: @NOELOO6

The original matrix consists of the coefficients of the given
polynomials. The inverse is the ordinary rational matrix inverse at
every finite truncation. The auxiliary matrix is A060083, the
coefficients of the even Euler polynomials with their forced zeros
removed. Its inverse has first nonconstant column A102055.
The odd-index sign in the 2022 comment is shifted by one. Some entries
of the columns containing fractions are integers, including 66.
-/
namespace OMA.S_oeis_a133135
open Polynomial Matrix Finset
noncomputable section

def P : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => C (1/2:ℚ)*(1+X)*((1+X)^n+X^n)
def M (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i k => (P i).coeff k
def b (n k : ℕ) : ℚ := if h : k≤n then (M (n+1))⁻¹ ⟨n,by omega⟩ ⟨k,by omega⟩ else 0
def sums (n : ℕ) := ∑ k∈range (n+1),b n k
def a (n : ℕ) := b (n+2) 2

def E (n : ℕ) : ℚ[X] :=
  X^n-C (1/2:ℚ)*∑ j : Fin n,C (n.choose j:ℚ)*E j
termination_by n

def T (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i k =>
  if i=k then 1 else (E (2*i.val)).coeff (2*k.val+1)
def twin (n : ℕ) := (T (n+2))⁻¹ ⟨n+1,by omega⟩ ⟨1,by omega⟩

theorem main : (∀ N, M N*(M N)⁻¹=1 ∧ ∀ i j : Fin N, (M N)⁻¹ i j=b i j) ∧
    (∀ n k, k≤n → n%2≠k%2 → b (n+1) k= -b n k) ∧
    (∀ n j, ∃ z : ℤ, (z:ℚ)=b n (2*j)) ∧
    (∀ j, ¬∃ z : ℤ, (z:ℚ)=b (2*j+2) (2*j+1)) ∧
    b 10 3=66 ∧ (∀ j, 0<j → sums (2*j+1)= -sums (2*j)) ∧
    (∀ n, (E n).comp (X+1)+E n=2*X^n) ∧
    (∀ N (i k : Fin N), (T N)⁻¹ i k=b (2*i.val) (2*k.val)) ∧
    (∀ n, a (2*n)=twin n ∧ a (2*n+1)= -a (2*n+2)) ∧
    a 1≠ -a 0 := by
  sorry

end
end OMA.S_oeis_a133135
