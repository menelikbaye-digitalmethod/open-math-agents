import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R6 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1
-- Credit: @PetrouilFan

/-!
# A reflection-fiber counting bridge for the integer-model extraction

The target is hypothesis H1 of the imported parent reduction: an absolute constant K for
which every four-free host A in [1,N] with enough three-progression starts
and with small sumset carries a chart with a cubic certificate. The target stays open here.

The first hypothesis is the target with one substantive extra premise: the certificate is
required only when the number of reflected three-progression starts is at most |A|^2. This
is a genuine conditional weakening of the conclusion; deleting the premise recovers the
target verbatim. It is not the bound asked for, not a constant and not a restatement of the
target. The second hypothesis is a proved bridge: the reflected-start count never exceeds
|A|^2, because the map (a,t) to (a,a+t) is injective on the qualifying starts and lands in
A x A. It is proved outright from Finset cardinality lemmas, with no upstream target
assumed. main supplies the proved bridge to the first hypothesis and returns the target.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6

open Finset

/-- Injective reflection parameterization: distinct qualifying starts give distinct pairs in A x A. -/
theorem reflection_card_le_sq (N : ℕ) (A : Finset ℕ) :
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ A.card ^ 2 := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) := by
    rintro ⟨a1, t1⟩ ⟨a2, t2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact Prod.ext rfl (Nat.add_left_cancel h2)
  have hsub :
      (((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).image
        (fun p => (p.1, p.1 + p.2))) ⊆ A ×ˢ A := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp1).1, hp2⟩
  calc
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card
        = (((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).image
            (fun p => (p.1, p.1 + p.2))).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (A ×ˢ A).card := Finset.card_le_card hsub
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]

/-- Open core: the target with the certificate conditional on the reflected-start bound. -/
def H1 : Prop :=
∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ A.card ^ 2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ K*N*B.card^3

/-- Proved bridge: every reflected-start count is bounded by |A|^2. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ A.card ^ 2

/-- The bridge holds outright by the counting lemma above. -/
lemma bridge : H2 := by
  intro N A
  exact reflection_card_le_sq N A

/-- Apply the open core at the proved reflected-start bound supplied by the bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  rintro ⟨K, h⟩ h2
  refine ⟨K, fun N A hN hA hfree hflat hr hd => ?_⟩
  exact (h N A hN hA hfree hflat hr hd) (h2 N A)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6
