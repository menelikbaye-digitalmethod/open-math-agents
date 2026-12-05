import Mathlib

/-!
# Zeros of nearby bivariate polynomials and closure of the marked zero locus

Source: https://mathoverflow.net/questions/135623
Credit: @joaonevess

Question 1: Given $(f,x_0,y_0)\in\mathbb C^{m*}\times\mathbb C^2$ such that
$\psi(f,x_0,y_0)=0$ and a polynomial $f_t$ that is sufficiently close to $f$,
does there exist a point $x_t,y_t$ close to $x_0,y_0$ such that
$\psi(f_t,x_t,y_t)=0$?

Question 2: Let $\mathcal S$ be a dense subspace of $\mathbb C^{m*}$. Define
$\mathcal F=\{(f,x,y)\in\mathcal S\times\mathbb C^2:\psi(f,x,y)=0\}$.
Is it true that $\overline{\mathcal F}=\{(f,x,y)\in\mathbb C^{m*}\times
\mathbb C^2:\psi(f,x,y)=0\}$, where $\overline{\mathcal F}$ denotes the closure
of $\mathcal F$ inside $\mathbb C^{m*}\times\mathbb C^2$?

The answer beginning with the affirmative answer to (1) restricts to a line
on which the polynomial is nonzero and uses persistence of its roots. Here
the line argument uses an estimate from the factorization into roots. The
density and continuity argument in the question then gives (2).

The coefficient indices give precisely the monomials of total degree at most
$d$. The nonzero subtype carries the coefficient topology. Sufficient
closeness of the polynomial is a neighborhood condition at $f$ for each
prescribed positive radius about the marked point. The dense subspace is a
subset with its subspace topology. The product and its closure use the topology
of the nonzero coefficient space times the two complex coordinates. There is
no numerical data to check.
-/

namespace OMA.S_mo_135623

open scoped BigOperators Topology
open Filter

abbrev Exponents (d : ℕ) := {a : Fin (d + 1) × Fin (d + 1) //
  (a.1 : ℕ) + (a.2 : ℕ) ≤ d}

abbrev Coefficients (d : ℕ) := Exponents d → ℂ

abbrev NonzeroPolynomials (d : ℕ) := {f : Coefficients d // f ≠ 0}

def evaluate {d : ℕ} (f : NonzeroPolynomials d) (z : ℂ × ℂ) : ℂ :=
  ∑ a : Exponents d, f.val a * z.1 ^ (a.val.1 : ℕ) * z.2 ^ (a.val.2 : ℕ)

def StableZeros (d : ℕ) : Prop :=
  ∀ (f : NonzeroPolynomials d) (z : ℂ × ℂ), evaluate f z = 0 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 f, ∃ w : ℂ × ℂ, dist w z < ε ∧ evaluate g w = 0

def ZeroLocus {d : ℕ} (S : Set (NonzeroPolynomials d)) :
    Set (NonzeroPolynomials d × (ℂ × ℂ)) :=
  {p | p.1 ∈ S ∧ evaluate p.1 p.2 = 0}

theorem main : ∀ d : ℕ, StableZeros d ∧
    ∀ S : Set (NonzeroPolynomials d), Dense S →
      closure (ZeroLocus S) = ZeroLocus Set.univ := by
  sorry

end OMA.S_mo_135623
