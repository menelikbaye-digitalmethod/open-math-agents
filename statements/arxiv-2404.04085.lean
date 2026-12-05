import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.S_arxiv_2404_04085

abbrev QSeries := PowerSeries ℚ

def divisorPowerSum (r n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (d : ℚ) ^ r

noncomputable def phiZero : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else
    24 * (divisorPowerSum 1 n - if n % 2 = 0 then 2 * divisorPowerSum 1 (n / 2) else 0)

noncomputable def eisensteinFour : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * divisorPowerSum 3 n

noncomputable def eisensteinSix : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else -504 * divisorPowerSum 5 n

/-- The eta quotient q times the infinite product of (1+q^m)^24. -/
noncomputable def hauptmodul : QSeries :=
  PowerSeries.mk fun n => PowerSeries.coeff n
    ((PowerSeries.X : QSeries) *
      ∏ m ∈ Finset.range n, (1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24)

noncomputable def candidateFour : QSeries :=
  hauptmodul * (4 * phiZero ^ 2 - eisensteinFour) * (3 * (1 + 64 * hauptmodul))⁻¹

noncomputable def candidateSixA : QSeries :=
  hauptmodul * (5 + 1408 * hauptmodul + 20480 * hauptmodul ^ 2) *
    (8 * phiZero ^ 3 + eisensteinSix) * (9 * (1 - 64 * hauptmodul) ^ 3)⁻¹

noncomputable def candidateSixB : QSeries :=
  hauptmodul * (1 - 64 * hauptmodul) * (8 * phiZero ^ 3 + eisensteinSix) *
    (9 * (1 + 64 * hauptmodul) ^ 2)⁻¹

def HasMagneticDepth (d : ℕ) (f : QSeries) : Prop :=
  PowerSeries.coeff 0 f = 0 ∧
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∃ a : ℤ, (D : ℚ) * PowerSeries.coeff n f = (a : ℚ) * (n : ℚ) ^ d

/-- The three proposed magnetic modular forms for Gamma-zero of level two. -/
theorem main :
    HasMagneticDepth 1 candidateFour ∧
    HasMagneticDepth 2 candidateSixA ∧ HasMagneticDepth 2 candidateSixB := by
  sorry

end OMA.S_arxiv_2404_04085
