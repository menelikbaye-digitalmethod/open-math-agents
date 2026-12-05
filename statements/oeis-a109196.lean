import Mathlib

/-!
# Returns from above in grand Motzkin paths

Sources: https://oeis.org/A109196, https://oeis.org/A103872 and https://oeis.org/A025565.

The two counters are the number of completions of a walk to height zero and
the total number of downsteps from one to zero in those completions.
Grand paths may visit negative heights. Horizontal, up and down steps
are allowed everywhere. A downstep from one contributes one return in
each of its completions. The bridge counts from zero are the central
trinomial coefficients.

The first auxiliary sequence is three adjacent central coefficients
minus the next one, with its published shift. A025565 has offset one
and generating function x*sqrt((1+x)/(1-3*x)): at indices n>=2 its
values are the sum of the central trinomial coefficients at n-1,n-2.
At index one the value is one.

The hypergeometric parameters are rational. Each series terminates by
term n and the denominators of the finite terms are nonzero for n>=2.
The factor oddProduct n is (2n-1)!!, with empty product one.
All three equalities in the source formula use the same n.
-/

namespace OMA.S_oeis_a109196

def walks : ℕ → ℤ → ℕ × ℕ
  | 0,h => (if h=0 then 1 else 0, 0)
  | n+1,h =>
    let d := walks n (h-1)
    let s := walks n h
    let u := walks n (h+1)
    (d.1+s.1+u.1, d.2+s.2+u.2+(if h=1 then d.1 else 0))

def a (n : ℕ) : ℕ := (walks n 0).2
def central (n : ℕ) : ℕ := (walks n 0).1
def b103872 (r : ℕ) : ℤ := 3*(central (r+1):ℤ)-central (r+2)
def b025565 (n : ℕ) : ℕ :=
  if n=0 then 0 else if n=1 then 1 else central (n-1)+central (n-2)

def poch (v : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => poch v j * (v+j)

def oddProduct : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1)*oddProduct n

def gauss (n : ℕ) (u v w : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n+1), poch u j * poch v j /
    (poch w j * j.factorial) * (1/4)^j

def A (n : ℕ) : ℚ := gauss n (1-n) (-(n:ℚ)) (1/2-n)
def B (n : ℕ) : ℚ := gauss n (-(n:ℚ)) (-(n:ℚ)) (1/2-n)
def AB (n : ℕ) : ℚ := 2^n * oddProduct n * (3*A n - 4*B n) / n.factorial

def hyperC (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n+1),
    poch (1-n) j * poch ((1-n)/2) j * poch (-(n:ℚ)/2) j /
       (poch 2 j * poch (-(n:ℚ)-1) j * j.factorial) * 4^j

theorem main : ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = (2*(-1:ℚ)^n + 2*3^n + AB n - 3*(n+1:ℚ)*hyperC n)/8 ∧
    AB n = (b103872 (n-2) : ℚ) ∧ hyperC n = (b025565 n : ℚ)/n := by
  sorry

end OMA.S_oeis_a109196
