import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-!
MathOverflow 484075 asks for a closed evaluation of a two-variable Kummer series.
We give a finite expression for each Kummer factor, a certified truncation of the
original double sum, and three divergent terms with a uniformly bounded remainder.
See https://mathoverflow.net/questions/484075/.
-/

namespace OMA.S_mo_484075

noncomputable def normalizer (p q : ℕ) : ℝ :=
  ((p+q+1).factorial : ℝ) / ((p.factorial:ℝ)*(q.factorial:ℝ))

noncomputable def momentFactor (p q k : ℕ) : ℝ :=
  (((p+k).factorial:ℝ)*((p+q+1).factorial:ℝ)) /
    ((p.factorial:ℝ)*((p+q+k+1).factorial:ℝ))

noncomputable def kummer (p q : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, momentFactor p q k * (z^k/(k.factorial:ℝ))

noncomputable def block (n : ℕ) (r : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (n+1), kummer p (n-p) (r^2) / kummer p (n-p) 1

noncomputable def geomWeight (n : ℕ) (r : ℝ) : ℝ := ((n:ℝ)+1)*r^n

noncomputable def layer (n : ℕ) (r : ℝ) : ℝ := geomWeight n r * block n r

noncomputable def value (r : ℝ) : ℝ := ∑' n : ℕ, layer n r

noncomputable def polynomialApprox (r : ℝ) : ℝ :=
  let δ := 1-r^2
  (1-δ/2+δ^2/6)*(1+r)/(1-r)^3 - (δ/6)*r/(1-r)^2

noncomputable def singularPart (r : ℝ) : ℝ := 2/(1-r)^3-3/(1-r)^2+3/(1-r)

noncomputable def truncation (r : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, layer n r

noncomputable def tailBound (r : ℝ) (N : ℕ) : ℝ :=
  r^N*((1+r)/(1-r)^3 + 2*(N:ℝ)/(1-r)^2 + (N:ℝ)^2/(1-r))

noncomputable def originalTerm (r : ℝ) (p q : ℕ) : ℝ :=
  geomWeight (p+q) r * (kummer p q (r^2) / kummer p q 1)

noncomputable def originalValue (r : ℝ) : ℝ :=
  ∑' p : ℕ, ∑' q : ℕ, originalTerm r p q

noncomputable def elementaryMoment (z : ℝ) : ℕ → ℝ
  | 0 => if z=0 then 1 else (Real.exp z-1)/z
  | k+1 => if z=0 then 1/((k:ℝ)+2) else (Real.exp z-((k:ℝ)+1)*elementaryMoment z k)/z

noncomputable def elementaryKummer (p q : ℕ) (z : ℝ) : ℝ :=
  normalizer p q * ∑ j ∈ Finset.range (q+1),
    (q.choose j:ℝ)*(-1:ℝ)^j*elementaryMoment z (p+j)

theorem main :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2) ∧
      originalValue r = value r ∧
      |originalValue r - singularPart r| ≤ 24 ∧
      (∀ N : ℕ, 0 ≤ originalValue r - truncation r N ∧
        originalValue r - truncation r N ≤ tailBound r N) ∧
      (∀ (p q : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → kummer p q z = elementaryKummer p q z) := by
  sorry

end OMA.S_mo_484075
