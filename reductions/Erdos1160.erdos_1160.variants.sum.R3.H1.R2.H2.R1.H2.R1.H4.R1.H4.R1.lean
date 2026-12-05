import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard

/-!
Decompose the even-order simple group multiplicity bound for `s > 168` (`4 ∣ s`)
(`R3.H1.R2.H2.R1.H2.R1.H4.R1.H4`) into:
* `H1`: Brauer-Fowler proper subgroup index bound (`H.index ≤ |C_S(t₀)| ^ 2` with `2 * |S| ∣ H.index!`).
* `H2`: Non-existence of finite nonabelian simple groups of order `168 < |S| < 360` divisible by `4`.
* `H3`: Uniqueness up to isomorphism of finite nonabelian simple groups of order `360` (`PSL_2(9) ≅ A_6`).
* `H4`: Multiplicity `≤ 2` for multiples of `4` strictly greater than `360`, given Brauer-Fowler (`H1`).
-/

open CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1

/-- Brauer-Fowler Theorem: every involution `t₀` in a finite nonabelian simple group `S` yields
a proper subgroup `H ≠ ⊤` of index at most `|C_S(t₀)| ^ 2` with `2 * |S| ∣ H.index!`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∀ t₀ : S, orderOf t₀ = 2 →
      ∃ H : Subgroup S, H ≠ ⊤ ∧
        H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set S)) ^ 2 ∧
        2 * Nat.card S ∣ H.index.factorial

/-- No finite nonabelian simple group has order divisible by `4` strictly between `168` and `360`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    4 ∣ Nat.card S → 168 < Nat.card S → Nat.card S < 360 → False

/-- Any two finite nonabelian simple groups of order `360` are isomorphic. -/
def H3 : Prop :=
  ∀ (S₁ S₂ : Type) [Group S₁] [Finite S₁] [IsSimpleGroup S₁]
    [Group S₂] [Finite S₂] [IsSimpleGroup S₂],
    ¬ IsMulCommutative S₁ → ¬ IsMulCommutative S₂ →
    Nat.card S₁ = 360 → Nat.card S₂ = 360 → Nonempty (S₁ ≃* S₂)

/-- Assuming Brauer-Fowler, at most two nonisomorphic finite nonabelian simple groups
share any order `> 360` divisible by `4`. -/
def H4 : Prop :=
  (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
    ∀ t₀ : G, orderOf t₀ = 2 →
      ∃ H : Subgroup G, H ≠ ⊤ ∧
        H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set G)) ^ 2 ∧
        2 * Nat.card G ∣ H.index.factorial) →
  ∀ s : ℕ, 360 < s → 4 ∣ s →
    Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 s hgt168 hdvd4
  let Dom := {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  change Nat.card Dom ≤ 2
  by_cases hlt360 : s < 360
  · have hemp : IsEmpty Dom := ⟨fun z => by
      let _ : IsSimpleGroup z.1.property.choose := z.2.1
      have hc : Nat.card (z.1.property.choose : Type) = s := z.1.property.choose_spec.1
      exact h2 (z.1.property.choose : Type) z.2.2 (hc.symm ▸ hdvd4)
        (hc.symm ▸ hgt168) (hc.symm ▸ hlt360)⟩
    rw [(@Nat.card_eq_zero Dom).mpr (Or.inl hemp)]
    decide
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt360) with rfl | hgt360
    · let _ : Finite Dom :=
        OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1.orderClasses_finite 360
      have hsub : Subsingleton Dom := ⟨fun z₁ z₂ => by
        let G₁ : FiniteGrp.{0} := z₁.1.property.choose
        let G₂ : FiniteGrp.{0} := z₂.1.property.choose
        let _ : IsSimpleGroup G₁ := z₁.2.1
        let _ : IsSimpleGroup G₂ := z₂.2.1
        obtain ⟨f⟩ := h3 G₁ G₂ z₁.2.2 z₂.2.2
          z₁.1.property.choose_spec.1 z₂.1.property.choose_spec.1
        apply Subtype.ext; apply Subtype.ext
        rw [← z₁.1.property.choose_spec.2, ← z₂.1.property.choose_spec.2]
        exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
          (MulEquiv.toGrpIso (X := G₁.toGrp) (Y := G₂.toGrp) f)⟩⟩
      exact (Finite.card_le_one_iff_subsingleton.mpr hsub).trans (by decide)
    · exact h4 h1 s hgt360 hdvd4

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1
