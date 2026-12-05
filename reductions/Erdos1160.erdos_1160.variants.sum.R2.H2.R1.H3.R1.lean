import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1
import Mathlib.GroupTheory.Solvable

-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1
-- Splits the non-nilpotent group count into solvable non-nilpotent groups (H1,
-- amenable to chief-series and 2-group automorphism bounds without CFSG) and
-- non-solvable groups (H2, requiring simple-group / Pyber bounds).

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1

/-- Solvable non-nilpotent groups of non-power-of-two order below 2^m. -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2^m),
  (¬ ∃ k : ℕ, n = 2^k) →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsNilpotent G ∧ Group.IsSolvable G}).ncard ≤
    2^(m-3)*g (2^(m-2))

/-- Non-solvable groups of non-power-of-two order below 2^m. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2^m),
  (¬ ∃ k : ℕ, n = 2^k) →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsSolvable G}).ncard ≤
    2^(m-3)*g (2^(m-2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1.H3 := by
  intro hsolv hnonsolv
  filter_upwards [hsolv, hnonsolv, eventually_ge_atTop 3] with m hs hns hm
  intro n hn hnp
  classical
  let A := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsNilpotent G ∧ Group.IsSolvable G}
  let B := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsSolvable G}
  have hsub : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsNilpotent G} ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hnn⟩, rfl⟩
    by_cases h : Group.IsSolvable G
    · exact Or.inl ⟨G, ⟨hG, hnn, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hfin : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
    let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}
    have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = n := by
      rintro ⟨_, G, hG, rfl⟩
      obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
      let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
        Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
      exact (Nat.card_congr e.toEquiv).trans hG
    let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
      (Finite.equivFin _).trans (finCongr (hcard x))
    let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
    have hinj : Function.Injective tab := by
      intro x y hxy
      let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
        { toEquiv := (e x).trans (e y).symm
          map_mul' := fun a b => by
            have h := congrFun (congrFun hxy (e x a)) (e x b)
            simp only [tab, Equiv.symm_apply_apply] at h
            show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
            rw [h, Equiv.symm_apply_apply] }
      apply Subtype.ext
      calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
            (Quotient.out_eq _).symm
        _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
            Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
              (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
        _ = y.1 := Quotient.out_eq _
    have : Finite S := Finite.of_injective tab hinj
    exact Set.toFinite S
  have hfinAB : (A ∪ B).Finite := by
    refine hfin.subset ?_
    rintro _ (⟨G, ⟨hG, _⟩, rfl⟩ | ⟨G, ⟨hG, _⟩, rfl⟩) <;> exact ⟨G, hG, rfl⟩
  calc
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsNilpotent G}).ncard
      ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub hfinAB
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ 2^(m-3)*g (2^(m-2)) + 2^(m-3)*g (2^(m-2)) :=
        Nat.add_le_add (hs n hn hnp) (hns n hn hnp)
    _ = 2^(m-2)*g (2^(m-2)) := by
        rw [← Nat.two_mul, ← Nat.mul_assoc, ← pow_succ', show m - 3 + 1 = m - 2 by omega]

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1
