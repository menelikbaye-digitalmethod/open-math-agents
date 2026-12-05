import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1
import Mathlib

/-! The upper rank bound follows from finite-depth independent Sha classes.
Their lifts and the classes themselves can depend on the depth. Finiteness of
Sha[2] makes the descending subgroups stabilize, so no compatibility of the
witnesses is required. Orders up to Mordell–Weil rank plus one need no classes. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R1

open UpperHalfPlane

-- The quotient computation follows the proof by @perturbedmuffin in
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R3.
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

private lemma finite_depth_suffices {S : Type*} [AddCommGroup S]
    [Finite {x : S // (2 : ℕ) • x = 0}] (k : ℕ)
    (h : ∀ n : ℕ, ∃ g : (Fin k → ZMod 2) →+ S,
      Function.Injective g ∧ g.range ≤ (nsmulAddMonoidHom (α := S) (2 ^ n)).range) :
    2 ^ k ≤ Nat.card ((nsmulAddMonoidHom (α := S) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := S) (2 ^ n)).range : AddSubgroup S) := by
  let K (n : ℕ) := (nsmulAddMonoidHom (α := S) 2).ker ⊓
    (nsmulAddMonoidHom (α := S) (2 ^ n)).range
  have hanti : Antitone K := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨hx, y, hy⟩
    refine ⟨hx, ⟨(2 : ℕ) • y, ?_⟩⟩
    change (2 ^ n : ℕ) • ((2 : ℕ) • y) = x
    rw [← mul_smul, ← pow_succ]
    exact hy
  have hfinite (n : ℕ) : Finite (K n) :=
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : {y : S // (2 : ℕ) • y = 0}))
      (fun _ _ he ↦ Subtype.ext (congrArg (fun z : {y : S // (2 : ℕ) • y = 0} ↦ z.val) he))
  let c (n : ℕ) := Nat.card (K n)
  obtain ⟨n, hn⟩ := Nat.sInf_mem (Set.range_nonempty c)
  have hstable {m : ℕ} (hm : n ≤ m) : K m = K n :=
    AddSubgroup.eq_of_le_of_card_ge (hanti hm) (hn.trans_le (Nat.sInf_le ⟨m, rfl⟩))
  have hlim : K n = ⨅ m, K m :=
    le_antisymm (le_iInf fun m ↦ (hstable (le_max_left n m)).symm.le.trans
      (hanti (le_max_right n m))) (iInf_le K n)
  obtain ⟨g, hgi, hg⟩ := h n
  have hmem (x : Fin k → ZMod 2) : g x ∈ K n := by
    refine ⟨?_, hg ⟨x, rfl⟩⟩
    change (2 : ℕ) • g x = 0
    have hx : (2 : ℕ) • x = 0 := by
      ext i
      change (2 : ℕ) • x i = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← map_nsmul, hx, map_zero]
  have hc := Nat.card_le_card_of_injective (fun x ↦ (⟨g x, hmem x⟩ : K n))
    (fun x y he ↦ hgi (congrArg Subtype.val he))
  rw [hlim] at hc
  simpa [K, ← inf_iInf, Nat.card_eq_fintype_card] using hc

/-- Mordell–Weil finite generation over the rationals. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Finiteness at the single level Sha[2], not finiteness of the 2-primary group. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- If the central order exceeds rank plus one by k, find k independent 2-torsion
classes in the image of multiplication by 2^n for each finite depth n. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
    let r := Module.finrank ℤ E.Point
    r + 1 < a → ∀ n : ℕ,
      ∃ g : (Fin (a - (r + 1)) → ZMod 2) →+ E.tateShafarevich,
        Function.Injective g ∧
        g.range ≤ (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1.H2 := by
  intro mw sha lifts E hE N hN f hcoeff U V M a ha
  let r := Module.finrank ℤ E.Point
  let _ := mw E
  let _ := sha E
  have hU : Nat.card (E.Point ⧸ U) = 2 ^ r := point_quotient_card E.Point
  have hcard : 2 ^ (a - (r + 1)) ≤ Nat.card V := by
    by_cases h : r + 1 < a
    · exact finite_depth_suffices _ (lifts E N f hcoeff a ha h)
    · let cut (x : V) : {y : E.tateShafarevich // (2 : ℕ) • y = 0} := ⟨x.1, x.2.1⟩
      have : Finite V := Finite.of_injective cut
        (fun _ _ he ↦ Subtype.ext (congrArg (fun z : {y : E.tateShafarevich // (2 : ℕ) • y = 0} ↦ z.val) he))
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), pow_zero]
      exact Nat.card_pos
  change 2 ^ a ≤ 2 * (Nat.card (E.Point ⧸ U) * Nat.card V)
  rw [hU]
  calc
    2 ^ a ≤ 2 ^ ((r + 1) + (a - (r + 1))) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 * (2 ^ r * 2 ^ (a - (r + 1))) := by rw [pow_add, pow_succ']; ac_rfl
    _ ≤ 2 * (2 ^ r * Nat.card V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R1
