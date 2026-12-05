import Mathlib

/-!
# Min max of a quadratic form of plus-minus ones

Source: https://mathoverflow.net/questions/413935

Credit: @max-otc

The claim: the limit as n → ∞ of n^(-3/2) * min over signs a_ij of max over signs x_j of
|∑_{i<j} a_ij x_i x_j| exists (as a real number).
Conventions: signs are encoded by Bool (true = 1, false = -1); a is a Bool matrix of which
only entries with i < j are used. The minimum is taken as sInf over a nonempty set of naturals.
The question is stated in the direction 'the limit exists', since the asker states no expectation.
-/

namespace OMA.S_mo_413935

/-- Sign of a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The quadratic form `∑_{i<j} a_ij x_i x_j`. -/
def val (n : ℕ) (a : Fin n → Fin n → Bool) (x : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then sgn (a i j) * sgn (x i) * sgn (x j) else 0

/-- `min_a max_x |∑_{i<j} a_ij x_i x_j|`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf (Set.range fun a : Fin n → Fin n → Bool =>
    Finset.univ.sup fun x : Fin n → Bool => (val n a x).natAbs)

theorem main : ∃ L : ℝ, Filter.Tendsto
    (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) * (f n : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_413935
