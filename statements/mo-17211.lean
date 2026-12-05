import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic

/-!
# To what extent does Spec R determine Spec of the Witt vector ring over R?

Source: https://mathoverflow.net/questions/17211
Credit: @yhay81

For a perfect `𝔽_p`-algebra `R` with ring of `p`-typical Witt vectors `W(R)`, the question body
asserts two facts before asking its question:

* if `R` is a field, then "it's not hard to see that `W(R)` is a DVR";
* for a general `R` and a prime `𝔭` of `R`, the surjection `R → R/𝔭` lifts to a surjection
  `W(R) → W(R/𝔭)`, and `W(R/𝔭)` is a domain (this gives a copy of `Spec R` in `Spec W(R)`).

Both are stated here. A comment on the question objected to the first fact with `R = 𝔽_p`
("the Witt ring is finite, so certainly not a DVR"); its author then said he had the Witt ring
of quadratic forms in mind. The third part records that the ring of Witt vectors `W(𝔽_p)`
is indeed infinite.

Not stated here: the actual question (how much of `Spec W(R)` is determined by `Spec R`, and
the extra primes for `R` the perfection of `𝒪_{ℂ_p}/p`).
-/

namespace OMA.S_mo_17211

/-- `W(k)` is a DVR for a perfect field `k` of characteristic `p`; `R → R/𝔭` lifts to a
surjection `W(R) → W(R/𝔭)` onto a domain for every prime `𝔭` of a perfect `𝔽_p`-algebra `R`;
and `W(𝔽_p)` is infinite. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
      IsDiscreteValuationRing (WittVector p k)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] [PerfectRing R p]
      (P : Ideal R), P.IsPrime →
        Function.Surjective (WittVector.map (p := p) (Ideal.Quotient.mk P)) ∧
          IsDomain (WittVector p (R ⧸ P))) ∧
    (∀ (p : ℕ) [Fact p.Prime], Infinite (WittVector p (ZMod p))) := by
  sorry

end OMA.S_mo_17211
