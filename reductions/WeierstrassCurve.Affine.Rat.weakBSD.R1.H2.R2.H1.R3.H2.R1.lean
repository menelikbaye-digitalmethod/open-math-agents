import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3
import Mathlib

-- Credit: @LiJiaHua1024

/-! Decouple cocycle-level dyadic growth from the Tate-Shafarevich group.
H1 asks only for finiteness of 2-torsion principal cocycles (coboundaries),
which yields an automatic C^n upper bound on all 2^n-torsion coboundaries
via multiplication by 2. H2 asks purely for one dyadic level where the
2^n-torsion of Sha is finite and strictly smaller than 2^n. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1
open WeierstrassCurve ContinuousCohomology

private lemma card_fiber_le_mul {α β κ : Type*} [Finite β] [Finite κ]
    (proj : α → β) (diff : α → α → κ)
    (hdiff_inj : ∀ a₀ a₁ a₂, proj a₁ = proj a₀ → proj a₂ = proj a₀ →
      diff a₁ a₀ = diff a₂ a₀ → a₁ = a₂) :
    Finite α ∧ Nat.card α ≤ Nat.card β * Nat.card κ := by
  classical
  let f : α → β × κ := fun a =>
    (proj a, diff a (Classical.choose (⟨a, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a)))
  have hf : Function.Injective f := by
    intro a₁ a₂ h
    have hp : proj a₁ = proj a₂ := congrArg Prod.«fst» h
    have hd : diff a₁ (Classical.choose (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁)) =
        diff a₂ (Classical.choose (⟨a₂, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₂)) :=
      congrArg Prod.snd h
    have hch : Classical.choose (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁) =
        Classical.choose (⟨a₂, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₂) := by
      congr 1; ext a₀; rw [hp]
    rw [← hch] at hd
    set a₀ := Classical.choose (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁)
    have ha₀ : proj a₀ = proj a₁ := Classical.choose_spec (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁)
    exact hdiff_inj a₀ a₁ a₂ ha₀.symm (hp.symm.trans ha₀.symm) hd
  refine ⟨Finite.«of_injective» f hf, ?_⟩
  calc Nat.card α ≤ Nat.card (β × κ) := Nat.card_le_card_of_injective f hf
    _ = Nat.card β * Nat.card κ := Nat.card_prod β κ

private lemma dyadic_torsion_le_pow {K : Type*} [AddCommGroup K]
    (hfin2 : Finite {z : K // (2 : ℕ) • z = 0}) :
    ∀ n : ℕ, Finite {z : K // (2 ^ n : ℕ) • z = 0} ∧
      Nat.card {z : K // (2 ^ n : ℕ) • z = 0} ≤
        (Nat.card {z : K // (2 : ℕ) • z = 0}) ^ n := by
  intro n
  induction n with
  | zero =>
    have : Unique {z : K // (2 ^ 0 : ℕ) • z = 0} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨z, hz⟩ => by
          apply Subtype.ext
          simpa using hz }
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    classical
    obtain ⟨hfin_n, hcard_n⟩ := ih
    have : Finite {z : K // (2 ^ n : ℕ) • z = 0} := hfin_n
    have : Finite {z : K // (2 : ℕ) • z = 0} := hfin2
    let proj : {z : K // (2 ^ (n + 1) : ℕ) • z = 0} → {z : K // (2 ^ n : ℕ) • z = 0} :=
      fun z => ⟨(2 : ℕ) • z.1, by
        rw [← mul_nsmul', ← pow_succ]
        exact z.2⟩
    let diff : {z : K // (2 ^ (n + 1) : ℕ) • z = 0} →
        {z : K // (2 ^ (n + 1) : ℕ) • z = 0} → {z : K // (2 : ℕ) • z = 0} :=
      fun z₁ z₂ =>
        if h : proj z₁ = proj z₂ then
          ⟨z₁.1 - z₂.1, by
            have h2 : (2 : ℕ) • z₁.1 = (2 : ℕ) • z₂.1 := congrArg Subtype.val h
            rw [smul_sub, h2, sub_self]⟩
        else
          ⟨0, by simp⟩
    have hstep := card_fiber_le_mul proj diff (by
      intro a₀ a₁ a₂ h₁ h₂ hd
      simp only [diff, h₁, h₂, ↓reduceDIte] at hd
      have hv : a₁.1 - a₀.1 = a₂.1 - a₀.1 := congrArg Subtype.val hd
      exact Subtype.ext (sub_left_inj.«mp» hv))
    refine ⟨hstep.1, ?_⟩
    calc Nat.card {z : K // (2 ^ (n + 1) : ℕ) • z = 0}
        ≤ Nat.card {z : K // (2 ^ n : ℕ) • z = 0} * Nat.card {z : K // (2 : ℕ) • z = 0} :=
          hstep.2
      _ ≤ (Nat.card {z : K // (2 : ℕ) • z = 0}) ^ n * Nat.card {z : K // (2 : ℕ) • z = 0} :=
          Nat.mul_le_mul_right _ hcard_n
      _ = (Nat.card {z : K // (2 : ℕ) • z = 0}) ^ (n + 1) := by rw [pow_succ]

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    let X := E.galoisRepresentation
    Finite {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ n : ℕ, Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ∧
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} < 2 ^ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3.H2 := by
  intro hfin_cob hsha E hE
  classical
  let X := E.galoisRepresentation
  have hK_add : ∀ a b : cocycles X 1, π X 1 a = 0 → π X 1 b = 0 → π X 1 (a + b) = 0 := by
    intro a b ha hb; rw [map_add, ha, hb, add_zero]
  let Ksub : AddSubgroup (cocycles X 1) :=
    { carrier := {z : cocycles X 1 | π X 1 z = 0}
      zero_mem' := map_zero _
      add_mem' := fun ha hb => hK_add _ _ ha hb
      neg_mem' := fun {a} ha => by
        change π X 1 (-a) = 0
        rw [map_neg, ha, neg_zero] }
  let e2 : {z : Ksub // (2 : ℕ) • z = 0} ≃
      {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, congrArg Subtype.val z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin2_raw : Finite {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} := hfin_cob E
  have : Finite {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} := hfin2_raw
  have hfin2 : Finite {z : Ksub // (2 : ℕ) • z = 0} := Finite.«of_equiv» _ e2.symm
  obtain ⟨n, hfin_sha, hlt_sha⟩ := hsha E
  obtain ⟨hfin_Kn, hcard_Kn⟩ := dyadic_torsion_le_pow hfin2 n
  let en : {z : Ksub // (2 ^ n : ℕ) • z = 0} ≃
      {z : cocycles X 1 // π X 1 z = 0 ∧ (2 ^ n : ℕ) • z = 0} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, congrArg Subtype.val z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite {z : Ksub // (2 ^ n : ℕ) • z = 0} := hfin_Kn
  have : Finite {z : cocycles X 1 // π X 1 z = 0 ∧ (2 ^ n : ℕ) • z = 0} :=
    Finite.«of_equiv» _ en
  have : Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} := hfin_sha
  let proj : {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0} →
      {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} :=
    fun z => ⟨⟨π X 1 z.1, z.2.1⟩, Subtype.ext (by
      change (2 ^ n : ℕ) • π X 1 z.1 = 0
      rw [← map_nsmul, z.2.2, map_zero])⟩
  let diff : {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0} →
      {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0} →
      {z : cocycles X 1 // π X 1 z = 0 ∧ (2 ^ n : ℕ) • z = 0} :=
    fun z₁ z₂ =>
      if h : proj z₁ = proj z₂ then
        ⟨z₁.1 - z₂.1, by
          have hp : π X 1 z₁.1 = π X 1 z₂.1 :=
            congrArg (fun x => x.1.1) h
          exact ⟨by rw [map_sub, hp, sub_self], by rw [smul_sub, z₁.2.2, z₂.2.2, sub_self]⟩⟩
      else
        ⟨0, ⟨map_zero _, smul_zero _⟩⟩
  have hS := card_fiber_le_mul proj diff (by
    intro a₀ a₁ a₂ h₁ h₂ hd
    simp only [diff, h₁, h₂, ↓reduceDIte] at hd
    have hv : a₁.1 - a₀.1 = a₂.1 - a₀.1 := congrArg Subtype.val hd
    exact Subtype.ext (sub_left_inj.«mp» hv))
  have hC_pos : 0 < Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} := by
    have : Nonempty {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} :=
      ⟨⟨0, ⟨map_zero _, smul_zero _⟩⟩⟩
    exact Nat.card_pos
  have hKn_eq : Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 ^ n : ℕ) • z = 0} =
      Nat.card {z : Ksub // (2 ^ n : ℕ) • z = 0} := Nat.card_congr en.symm
  have hK2_eq : Nat.card {z : Ksub // (2 : ℕ) • z = 0} =
      Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} := Nat.card_congr e2
  refine ⟨n, ?_⟩
  dsimp only
  calc Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
      ≤ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} *
          Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 ^ n : ℕ) • z = 0} := hS.2
    _ ≤ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} *
          (Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}) ^ n := by
        rw [hKn_eq, ← hK2_eq]
        exact Nat.mul_le_mul_left _ hcard_Kn
    _ < 2 ^ n * (Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}) ^ n :=
        Nat.mul_lt_mul_of_pos_right hlt_sha (pow_pos hC_pos n)
    _ = (Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0} * 2) ^ n := by
        rw [mul_comm, mul_pow]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1
