import Mathlib

/-!
# NIP local rings are henselian

Source: https://arxiv.org/abs/2504.10927
Credit: @journeyseeker29-dotcom

From the abstract (Translating between NIP integral domains and topological fields):
using these techniques, we give some reformulations of the conjecture that NIP local rings
are henselian. We state that conjecture.

## Formalization notes

* A commutative local ring `R` is viewed as a first-order structure in the language of rings
  `FirstOrder.Language.ring` (symbols `+`, `*`, `-`, `0`, `1`), via Mathlib's
  `FirstOrder.Ring.compatibleRingOfRing`. NIP refers to this pure ring structure (the reading
  used for NIP rings in the source; expansions are not considered).
* NIP: a partitioned formula `φ(x; y)` (with `x` an `m`-tuple and `y` a `k`-tuple of variables)
  has the independence property in `R` if for every `n` there are `a₀, …, a_{n-1}` and, for each
  subset `S` of `{0, …, n-1}`, a tuple `b_S` with `R ⊨ φ(aᵢ; b_S)` iff `i ∈ S`. The structure is
  NIP if no formula has the independence property. By compactness this is equivalent to the
  complete theory of `R` being NIP, which is the usual definition.
* Henselian: Mathlib's `HenselianLocalRing` (Hensel's lemma for monic polynomials and simple
  roots modulo the maximal ideal).
-/

namespace OMA.S_arxiv_2504_10927

open FirstOrder FirstOrder.Language

/-- The formula `φ(x; y)` has the independence property in the `L`-structure `M`: every finite
pattern of membership `i ∈ S` is realised by parameters in `M`. -/
def HasIP {L : Language} (M : Type) [L.Structure M] {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) : Prop :=
  ∀ n : ℕ, ∃ (a : Fin n → Fin m → M) (b : Finset (Fin n) → Fin k → M),
    ∀ (i : Fin n) (S : Finset (Fin n)), φ.Realize (Sum.elim (a i) (b S)) ↔ i ∈ S

/-- The `L`-structure `M` is NIP: no partitioned formula has the independence property. -/
def IsNIP (L : Language) (M : Type) [L.Structure M] : Prop :=
  ∀ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), ¬ HasIP M φ

/-- Conjecture: every NIP commutative local ring is henselian. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      (letI := FirstOrder.Ring.compatibleRingOfRing R; IsNIP Language.ring R) →
      HenselianLocalRing R := by
  sorry

end OMA.S_arxiv_2504_10927
