import Mathlib

/-!
# Fixed small sets in partition-large families

Source: https://mathoverflow.net/questions/350802/small-set-in-partition-large-class

The first question takes N through multiples of the fixed positive k so the
uniform N/k-element sample is defined. We round δN down to a whole number
of elements. The chosen set can depend on the family and N. It is fixed
before sampling. Colour classes of a partition may be empty, which gives
the same hypothesis for upward-closed families when N ≥ k.

The second question asks for the analogous fixed-coordinate agreement
property for arbitrary families of positive density in the full powerset.
-/

namespace OMA.S_mo_350802

def PartitionLarge {N : ℕ} (k : ℕ) (A : Set (Finset (Fin N))) : Prop :=
  ∀ f : Fin N → Fin k, ∃ i, Finset.univ.filter (fun x => f x = i) ∈ A

def UpwardClosed {N : ℕ} (A : Set (Finset (Fin N))) : Prop :=
  ∀ ⦃S T⦄, S ⊆ T → S ∈ A → T ∈ A

noncomputable def fraction {N : ℕ} (samples : Finset (Finset (Fin N)))
    (good : Finset (Fin N) → Prop) : ℝ := by
  classical
  exact ((samples.filter good).card : ℝ) / samples.card

def PartitionQuestion : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < k → 0 < δ → δ < 1 / 2 →
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ A : Set (Finset (Fin (k * n))), PartitionLarge k A → UpwardClosed A →
        ∃ T : Finset (Fin (k * n)), T.card = ⌊δ * ((k * n : ℕ) : ℝ)⌋₊ ∧
          1 - ε ≤ fraction (Finset.univ.powersetCard n) (fun S => S ∪ T ∈ A)

def AgreementQuestion : Prop :=
  ∀ c δ ε : ℝ, 0 < c → 0 < δ → 0 < ε →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Set (Finset (Fin N)),
      c ≤ fraction Finset.univ (fun S => S ∈ A) →
      ∃ T : Finset (Fin N), (T.card : ℝ) < δ * (N : ℝ) ∧
        1 - ε ≤ fraction Finset.univ
          (fun S => ∃ U ∈ A, S \ T = U \ T)

theorem main : PartitionQuestion ∧ AgreementQuestion := by
  sorry

end OMA.S_mo_350802
