import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Reduce the abelian-minimal-normal non-solvable prescribed-Sylow bound
`R3.H1.R1.H3.R3.H2.R1.H1` to:
* `H1`, `H2`: the two minimal simple-group inputs (2-generation of finite nonabelian simple
  groups and at most two nonisomorphic finite nonabelian simple groups of any given order,
  identical to `R3.H1.R1.H3.R2.H1` and `H2`).
* `H3`: Pyber's prescribed-Sylow assembly conditional on polynomial bounds for the count and
  automorphism group size of finite nonabelian simple groups.
-/

open CategoryTheory Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R1

/-- Every finite nonabelian simple group is 2-generated. -/
def H1 : Prop := ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
  ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤

/-- At most two nonisomorphic finite nonabelian simple groups have any given order. -/
def H2 : Prop := ∀ s : ℕ,
  Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

/-- Conditional prescribed-Sylow assembly for all finite groups of order `n < 2^m`. -/
def H3 : Prop :=
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  (∀ s : ℕ, Nat.card (simples s) ≤ s ^ 2) →
  (∀ (s : ℕ) (z : simples s), Nat.card (MulAut z.val.property.choose) ≤ s ^ 2) →
  ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
    g n ≤ 2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

lemma aut_card_of_generating_pair {S : Type*} [Group S] [Finite S] {u v : S}
    (hgen : Subgroup.closure ({u, v} : Set S) = ⊤) : Nat.card (MulAut S) ≤ Nat.card S ^ 2 := by
  let code (a : MulAut S) := (a u, a v)
  have inj : Function.Injective code := by
    intro a b he
    have eq : a.toMonoidHom = b.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      rcases hx with rfl | hx
      · exact congrArg Prod.fst he
      · obtain rfl : x = v := hx
        exact congrArg Prod.snd he
    ext x
    exact DFunLike.congr_fun eq x
  simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective code inj

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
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

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1.H1 := by
  classical
  intro pair types assembly
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  have census (s : ℕ) : Nat.card (simples s) ≤ s ^ 2 := by
    by_cases small : s < 2
    · have : IsEmpty (simples s) := by
        constructor
        intro z
        have := z.property.1
        have h : 1 < Nat.card z.val.property.choose := Finite.one_lt_card
        rw [z.val.property.choose_spec.1] at h
        omega
      simp
    · have : 2 ≤ s := by omega
      exact (types s).trans (by nlinarith)
  have aut (s : ℕ) (z : simples s) : Nat.card (MulAut z.val.property.choose) ≤ s ^ 2 := by
    have := z.property.1
    obtain ⟨u, v, huv⟩ := pair z.val.property.choose z.property.2
    have cardEq : Nat.card (z.val.property.choose : FiniteGrp.{0}) = s :=
      z.val.property.choose_spec.1
    exact (aut_card_of_generating_pair huv).trans_eq (congrArg (fun x : ℕ => x ^ 2) cardEq)
  obtain ⟨E, upper⟩ := assembly census aut
  refine ⟨E, fun n m hn hlt => ?_⟩
  have hsub :
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
          ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
            (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
            IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : N, x ^ p = 1} ⊆
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n} := by
    rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
    exact ⟨G, hG, rfl⟩
  exact (Set.ncard_le_ncard hsub (classes_finite n)).trans (upper n m hn hlt)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R1
