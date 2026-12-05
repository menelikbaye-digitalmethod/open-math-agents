import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace OMA.S_arxiv_2509_20144

/-- The monic irreducible local factors index the places above p. -/
abbrev LocalFactor (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) :=
  {f : Polynomial ℚ_[p] // f.Monic ∧ Irreducible f ∧ f ∣ g.map (algebraMap ℚ ℚ_[p])}

/-- A unit of the localization of the integer ring at p. -/
def IsPUnit (p : ℕ) {g : Polynomial ℚ} (x : AdjoinRoot g) : Prop :=
  ∃ y : AdjoinRoot g, x * y = 1 ∧
    (∃ m : ℕ, IsIntegral ℤ ((p : AdjoinRoot g) ^ m * x)) ∧
    (∃ m : ℕ, IsIntegral ℤ ((p : AdjoinRoot g) ^ m * y))

/-- The Iwasawa logarithm on nonzero p-adic numbers, normalized by log(p) = 0. -/
noncomputable def iwasawaLog (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  let u := x * (p : ℚ_[p]) ^ (-x.valuation)
  let h := u ^ (p - 1) - 1
  (∑' k : ℕ, (-1 : ℚ_[p]) ^ k * h ^ (k + 1) / ((k : ℚ_[p]) + 1)) /
    ((p - 1 : ℕ) : ℚ_[p])

/-- The local evaluation of x and its log norm, in the factor model
of the p-adic completion. -/
noncomputable def logNorm (p : ℕ) [Fact p.Prime] {g : Polynomial ℚ}
    (hg : g.Monic) (x : AdjoinRoot g) (f : LocalFactor p g) : ℚ_[p] :=
  let localValue : AdjoinRoot f.val :=
    ((AdjoinRoot.modByMonicHom hg x).map (algebraMap ℚ ℚ_[p])).eval₂
      (algebraMap ℚ_[p] (AdjoinRoot f.val)) (AdjoinRoot.root f.val)
  show ℚ_[p] from -(iwasawaLog p (Algebra.norm ℚ_[p] localValue))

/-- Gross–Kuz’min, in its equivalent Gross regulator form. The span of the
log-norm vectors has the dimension of the sum-zero hyperplane. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) (hg : g.Monic), Irreducible g →
      Module.finrank ℚ_[p]
        (Submodule.span ℚ_[p] {v : LocalFactor p g → ℚ_[p] |
          ∃ x : AdjoinRoot g, IsPUnit p x ∧ v = logNorm p hg x}) + 1 =
        Nat.card (LocalFactor p g) := by
  sorry

end OMA.S_arxiv_2509_20144
