import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
# The proposed generating function for Colmenarejo's fourth row
OEIS A282044, https://oeis.org/A282044. The sequence is the stable Kronecker
coefficient for (k,k), (k+4,k), (k). We use the ordinary Schur coefficient in
Brion's reduced Cauchy identity (Briand, Rattan and Rosas, Eq. (10)).
In two variables an irreducible has highest-weight difference p. The function
couple gives its Clebsch-Gordan multiplicity, and triple counts intermediate
highest weights when taking three tensor factors. Degrees fix determinant twists.
-/
namespace OMA.S_oeis_a282044

def couple (x y h : ℕ) : Bool :=
  decide (x ≤ y+h ∧ y ≤ x+h ∧ h ≤ x+y ∧ (x+y+h)%2 = 0)

def triple (x y z h : ℕ) : ℕ :=
  ((List.range (min (x+y) (z+h)+1)).filter (fun j =>
    couple x y j && couple j z h)).length

/-- The coefficient of s_(lambda1,lambda2) s_(mu1,mu2) z^k
in sigma[XY] sigma[zXY] sigma[zX] sigma[zY], for two-variable X and Y. -/
def stableOneRow (l₁ l₂ m₁ m₂ k : ℕ) : ℕ :=
  ((List.range (k+1)).map (fun a =>
    let dl := l₁+l₂
    let dm := m₁+m₂
    let b := dm+a-dl
    let u := k-a-b
    let v := dl-u-a
    if dl+b=dm+a ∧ a+b≤k ∧ u+a≤dl then
      ((List.range (v/2+1)).map (fun i =>
        ((List.range (u/2+1)).map (fun j =>
          triple (v-2*i) (u-2*j) a (l₁-l₂) *
          triple (v-2*i) (u-2*j) b (m₁-m₂))).sum)).sum
    else 0)).sum

def a (k : ℕ) : ℤ := stableOneRow k k (k+4) k k

def back (n j : ℕ) : ℤ := if j ≤ n then a (n-j) else 0

theorem main : ∀ n : ℕ, a n - 2*back n 1 + back n 3 + 3*back n 5 - 4*back n 6 =
    (if n = 4 then 1 else 0) + (if n = 6 then 1 else 0) := by
  sorry

end OMA.S_oeis_a282044

