import Mathlib

/-! # The number of collected terms in Γ⁽ⁿ⁾(1), OEIS A038348

David Ulgenes's fourth-derivative example counts the fifth displayed term
of a sequence with offset zero. Thus the index in the Euler product is n.
The ordinary expansion of log Γ(1+x) uses (-1)^j ζ(j)/j for j ≥ 2
and -γ for j = 1. Euler's even-zeta formula collects ζ(2j) into a rational
multiple of π^(2j). Expanding the exponential gives one summand per partition.
The symbolic generators are γ, π², ζ(3), ζ(5), …, as in the OEIS example.

Sources: https://oeis.org/A038348, https://dlmf.nist.gov/5.7.E3 and
https://dlmf.nist.gov/25.6.E2.
-/

namespace OMA.S_oeis_a038348

/-- In the collected monomial, label 1 is Euler's constant, label 2 is π²,
and each odd label k ≥ 3 is ζ(k). -/
def atoms (j : Nat) : Multiset Nat :=
  if j%2=0 then Multiset.replicate (j/2) 2 else {j}

def collect (m : Multiset Nat) := m.bind atoms

/-- The positive scalar multiplying the formal symbol for ζ(j). For even
j ≥ 2 this is ζ(j)/π^j, with its defining Dirichlet series split at 1. -/
noncomputable def scalar (j : Nat) : ℝ :=
  if j%2=0 then (1 + ∑' m : Nat, (((m:ℝ)+2)^j)⁻¹)/Real.pi^j else 1

/-- Magnitude of one partition contribution to the complete Bell polynomial
for the nth derivative. Its sign is always (-1)^n. -/
noncomputable def contribution {n : Nat} (p : Nat.Partition n) : ℝ :=
  (n.factorial : ℝ) * (p.parts.map (fun j => scalar j/(j:ℝ))).prod /
    ∏ j ∈ p.parts.toFinset, ((p.parts.count j).factorial : ℝ)

/-- Coefficient after expanding exp(log Γ(1+x)) and collecting like products. -/
noncomputable def coefficient (n : Nat) (m : Multiset Nat) : ℝ :=
  (-1:ℝ)^n * ∑ p : Nat.Partition n, if collect p.parts=m then contribution p else 0

/-- All candidate monomials obtained by expanding the exponential; zero
coefficients are removed after collecting. -/
noncomputable def terms (n : Nat) : Finset (Multiset Nat) := by
  classical
  exact ((Finset.univ : Finset (Nat.Partition n)).image (fun p => collect p.parts)).filter
    (fun m => coefficient n m ≠ 0)

def allowed (j : Nat) : Prop := j=2 ∨ j%2=1
instance : DecidablePred allowed := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Coefficient of the Euler product with permitted parts 2 and all odd
positive integers, the zero-based definition of A038348. -/
noncomputable def a (n : Nat) := (Nat.Partition.restricted n allowed).card

theorem main : ∀ n : Nat, (terms n).card=a n := by
  sorry

end OMA.S_oeis_a038348
