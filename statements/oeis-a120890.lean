import Mathlib

namespace OMA.S_oeis_a120890

/-- A primitive triple is parametrized by two positive, odd, coprime
integers d<e, obtained as u-v and u+v in Euclid's formula. Its odd
leg is d*e and its even leg is (e^2-d^2)/2. Each pair supplies one
entry, including when different pairs give the same leg. -/
def leg (oddLeg : Bool) (d e : ℕ) : ℕ :=
  if oddLeg then d*e else (e^2-d^2)/2

def legsThrough (oddLeg : Bool) (x : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (x+1)).product (Finset.range (x+1))).filter
    fun (d,e) => 0 < d ∧ d < e ∧ d%2 = 1 ∧ e%2 = 1 ∧ d.Coprime e ∧ leg oddLeg d e ≤ x

/-- Both sequences start at index one. For either leg, the two parameters
are bounded by the leg, so the finite count through x includes all entries. -/
noncomputable def nthLeg (oddLeg : Bool) (n : ℕ) : ℕ :=
  sInf {x : ℕ | n ≤ (legsThrough oddLeg x).card}

theorem main :
    Filter.Tendsto (fun n : ℕ => (nthLeg true n : ℝ)/n) Filter.atTop (nhds (1/Real.pi)) ∧
    Filter.Tendsto (fun n : ℕ => (nthLeg false n : ℝ)/n) Filter.atTop (nhds (1/Real.pi)) := by
  sorry

end OMA.S_oeis_a120890
