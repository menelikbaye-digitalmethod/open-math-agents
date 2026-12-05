import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2
import Mathlib

-- Reduction of WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3
-- Credit: @perturbedmuffin

/-! The rational rank comparison implies the dyadic cardinality formula when
the 2-primary Tate–Shafarevich group has bounded exponent. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R3

private theorem point_quotient_card (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    let U := (nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
    Nat.card (A ⧸ U) = 2 ^ Module.finrank ℤ A := by
  classical
  intro U
  let T := Submodule.torsion ℤ A
  let I := Fin (Module.finrank ℤ A)
  let e : (A ⧸ T) ≃ₗ[ℤ] (I → ℤ) :=
    (Module.finBasisOfFinrankEq ℤ (A ⧸ T)
      (finrank_quotient_eq_of_le_torsion (M' := T) le_rfl)).equivFun
  let g : A →ₗ[ℤ] (I → ℤ) := e.toLinearMap.comp T.mkQ
  have hg : Function.Surjective g := e.surjective.comp T.mkQ_surjective
  have hg_zero (x : A) : g x = 0 ↔ x ∈ T := by
    change e (T.mkQ x) = 0 ↔ x ∈ T
    rw [← e.map_zero, e.injective.eq_iff]
    exact Submodule.Quotient.mk_eq_zero T
  have hT : T.toAddSubgroup ≤ U := by
    intro x hx
    rw [Submodule.torsion_int] at hx
    have ht : IsOfFinAddOrder x := hx
    obtain ⟨n, m, hm, hnm⟩ :=
      Nat.exists_eq_two_pow_mul_odd (addOrderOf_pos_iff.mpr ht).ne'
    obtain ⟨j, hj⟩ := hm
    apply AddSubgroup.mem_sup.mpr
    refine ⟨(2 : ℕ) • ((j + 1) • x), ⟨(j + 1) • x, rfl⟩, -(m • x), ?_, ?_⟩
    · apply (le_iSup (fun k : ℕ => (nsmulAddMonoidHom (α := A) (2 ^ k)).ker) n)
      apply AddSubgroup.neg_mem
      change (2 ^ n : ℕ) • (m • x) = 0
      rw [← mul_smul, ← hnm, addOrderOf_nsmul_eq_zero]
    · rw [← mul_smul, show 2 * (j + 1) = m + 1 by omega, add_smul, one_nsmul]
      abel
  let f : A →+ (I → ZMod 2) :=
    { toFun := fun x i => (g x i : ZMod 2)
      map_zero' := by ext i; simp [g]
      map_add' := by intro x y; ext i; simp }
  have hf : Function.Surjective f := by
    intro v
    choose w hw using fun i : I => ZMod.intCast_surjective (v i)
    obtain ⟨x, hx⟩ := hg w
    refine ⟨x, funext fun i => ?_⟩
    change (g x i : ZMod 2) = v i
    rw [hx, hw]
  have hker : f.ker = U := by
    apply le_antisymm
    · intro x hx
      have hcoord (i : I) : (2 : ℤ) ∣ g x i := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (g x i) 2).mp
        exact congrFun (AddMonoidHom.mem_ker.mp hx) i
      choose w hw using hcoord
      obtain ⟨y, hy⟩ := hg w
      have hxy : g (x - (2 : ℕ) • y) = 0 := by
        rw [map_sub, map_nsmul]
        ext i
        change g x i - (2 : ℕ) • g y i = 0
        rw [hy, hw i, two_nsmul, two_mul, sub_self]
      have hz : x - (2 : ℕ) • y ∈ T := (hg_zero _).mp hxy
      have hR : (nsmulAddMonoidHom (α := A) 2).range ≤ U := le_sup_left
      have hyU : (2 : ℕ) • y ∈ U := hR ⟨y, rfl⟩
      simpa using U.add_mem (hT hz) hyU
    · apply sup_le
      · rintro x ⟨y, rfl⟩
        change f ((2 : ℕ) • y) = 0
        rw [map_nsmul]
        ext i
        change (2 : ℕ) • f y i = 0
        rw [nsmul_eq_mul, ZMod.natCast_self 2, zero_mul]
      · apply iSup_le
        intro n x hx
        have hgx : g x = 0 := by
          change (2 ^ n : ℕ) • x = 0 at hx
          have h := congrArg g hx
          rw [map_nsmul, map_zero] at h
          ext i
          have hi := congrFun h i
          change (2 ^ n : ℕ) • g x i = 0 at hi
          rw [nsmul_eq_mul] at hi
          exact (mul_eq_zero.mp hi).resolve_left (by positivity)
        apply AddMonoidHom.mem_ker.mpr
        ext i
        change (g x i : ZMod 2) = 0
        simp [hgx]
  rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  simp [Nat.card_eq_fintype_card, I]

private theorem sha_layer_card (S : Type*) [AddCommGroup S]
    (bound : ∃ b : ℕ, ∀ x : S, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0) :
    let V := (nsmulAddMonoidHom (α := S) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := S) (2 ^ n)).range
    Nat.card V = 1 := by
  intro V
  obtain ⟨b, hb⟩ := bound
  have hV : V = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y, hy⟩ := (iInf_le
      (fun n : ℕ => (nsmulAddMonoidHom (α := S) (2 ^ n)).range) b) hx.2
    change (2 ^ b : ℕ) • y = x at hy
    have hx₂ : (2 : ℕ) • x = 0 := hx.1
    have hy₂ : (2 ^ (b + 1) : ℕ) • y = 0 := by
      rw [pow_succ', mul_smul, hy, hx₂]
    exact AddSubgroup.mem_bot.mpr (hy.symm.trans (hb y ⟨b + 1, hy₂⟩))
  rw [hV]
  exact Nat.card_unique

/-- Mordell–Weil finite generation for the rational point group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Bounded exponent of the 2-primary Tate–Shafarevich group. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

/-- The ordinary rank comparison for a coefficient-matched weight-two cusp form. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let r := Module.finrank ℤ E.Point
    (∀ j < r, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
    iteratedDeriv r (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H3 := by
  intro finite_points bounded_sha rank_comparison E hE N hN f coeff
  let _ := finite_points E
  obtain ⟨lower, nonzero⟩ := rank_comparison E N f coeff
  refine ⟨Module.finrank ℤ E.Point, lower, nonzero, ?_⟩
  rw [point_quotient_card E.Point, sha_layer_card E.tateShafarevich (bounded_sha E), mul_one]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R3
