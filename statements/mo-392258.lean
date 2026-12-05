import Mathlib
/-! # Construction of genus class fields
https://mathoverflow.net/questions/392258

The proposed construction is not independent of the choice of the cyclic
extensions ramified at the specified primes. We test its necessary consequence
in the quadratic, single-prime case. For a squarefree radicand d ≠ 1,
`disc d` is the quadratic field discriminant, whose prime divisors are exactly
the ramified finite primes. `quad d` is that quadratic field inside ℂ.
If the proposed field were the genus class field, it would be uniquely
associated to K, so different permitted choices would have to give the same
field. The following statement is this necessary consequence for one prime;
we will disprove it using Q(√2) and Q(i).
-/
namespace OMA.S_mo_392258
noncomputable def disc (d : ℤ) := if d % 4 = 1 then d else 4*d
noncomputable def quad (d : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z : ℂ | z^2 = (d : ℂ)}
noncomputable def single (d : ℤ) (p : ℕ) : Prop := Squarefree d ∧ d ≠ 1 ∧ p.Prime ∧
  ∀ q : ℕ, q.Prime → ((q : ℤ) ∣ disc d ↔ q = p)
theorem main : ∀ (d : ℤ) (p : ℕ), single d p →
  ∀ e : ℤ, single e p → quad d = quad e := by sorry
end OMA.S_mo_392258
