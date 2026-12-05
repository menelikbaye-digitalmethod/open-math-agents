import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
Split the solvable prescribed-Sylow bound `R3.H1.R1.H2.R1.H3.R1.H2` (Pyber 1993,
Section 2) into:
* `H1` (Fitting faithfulness): every finite solvable group admits a normal nilpotent
  subgroup `F` containing its own centralizer (`C_G(F) ≤ F`), so conjugation embeds
  `G ⧸ C_G(F)` faithfully into `MulAut F` while `C_G(F)` is abelian.
* `H2` (Self-centralizing nilpotent-radical enumeration): among finite solvable
  groups admitting a self-centralizing normal nilpotent subgroup `F`, the number of
  isomorphism classes of order `n` is at most `n^(C * μ(n) + D)` times the product of
  the Sylow prime-power counts.
-/

open Finset Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1

/-- Every finite solvable group admits a normal nilpotent subgroup containing its own centralizer. -/
def H1 : Prop :=
  ∀ G : FiniteGrp.{0}, Group.IsSolvable G →
    ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧ Subgroup.centralizer (F : Set G) ≤ F

/-- Prescribed-Sylow enumeration for finite solvable groups equipped with a self-centralizing
normal nilpotent subgroup. -/
def H2 : Prop :=
  ∃ C D : ℕ, ∀ n : ℕ, 0 < n →
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G ∧
        ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
          Subgroup.centralizer (F : Set G) ≤ F}).ncard ≤
    n^(C*(n.primeFactors.sup n.factorization)+D) *
      ∏ p ∈ n.primeFactors, g (p^n.factorization p)

lemma centralizer_comm_of_le {G : Type*} [Group G] {F : Subgroup G}
    (hle : Subgroup.centralizer (F : Set G) ≤ F) :
    IsMulCommutative (Subgroup.centralizer (F : Set G)) :=
  ⟨⟨fun a b => Subtype.ext (b.2 a.1 (hle a.2))⟩⟩

lemma quotient_centralizer_card_le_aut {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] :
    Nat.card (G ⧸ Subgroup.centralizer (F : Set G)) ≤ Nat.card (MulAut F) := by
  let φ : G →* MulAut F := MulAut.conjNormal
  have hker : Subgroup.centralizer (F : Set G) = φ.ker := by
    ext g
    simp only [Subgroup.mem_centralizer_iff, MonoidHom.mem_ker, MulEquiv.ext_iff]
    constructor
    · intro hg x
      apply Subtype.ext
      change g * x.1 * g⁻¹ = x.1
      rw [← hg x.1 x.2, mul_inv_cancel_right]
    · intro hg x hx
      have h := congrArg Subtype.val (hg ⟨x, hx⟩)
      change g * x * g⁻¹ = x at h
      calc x * g = (g * x * g⁻¹) * g := by rw [h]
        _ = g * x := by group
  haveI : (Subgroup.centralizer (F : Set G)).Normal := by
    rw [hker]; infer_instance
  let ψ : (G ⧸ Subgroup.centralizer (F : Set G)) →* MulAut F :=
    QuotientGroup.lift (Subgroup.centralizer (F : Set G)) φ (by rw [hker])
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext q
    refine QuotientGroup.induction_on q (fun g => ?_)
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    change φ g = 1 ↔ g ∈ Subgroup.centralizer (F : Set G)
    rw [hker, MonoidHom.mem_ker]
  exact Nat.card_le_card_of_injective ψ hinj

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1.H2 := by
  rintro hfit ⟨C, D, hcount⟩
  refine ⟨C, D, fun n hn => ?_⟩
  have hset :
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G} =
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G ∧
        ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
          Subgroup.centralizer (F : Set G) ≤ F} := by
    ext G
    exact ⟨fun ⟨hc, hs⟩ => ⟨hc, hs, hfit G hs⟩, fun ⟨hc, hs, _⟩ => ⟨hc, hs⟩⟩
  rw [hset]
  exact hcount n hn

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1
