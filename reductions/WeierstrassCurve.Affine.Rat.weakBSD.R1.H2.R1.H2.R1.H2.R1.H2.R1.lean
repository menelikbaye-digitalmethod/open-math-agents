import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! A lower bound on Selmer growth and bounded dyadic Sha imply a lower bound
on the free rank. The finite torsion group of rational points only contributes
a constant factor to the quotient counts. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @theopavlove

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The free-by-finite decomposition supplied by Mordell–Weil. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ (r : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Fintype T),
      Nonempty (E.Point ≃+ ((Fin r → ℤ) × T))

/-- For curves of higher analytic order, dyadic Sha torsion contributes only a constant. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ B : ℕ, ∀ n : ℕ, Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} ≤ B

/-- The finite-level Kummer count grows at least as fast as expected from the analytic order
along arbitrarily large levels. The positive lower bound also forces finite cardinalities. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C : ℕ, ∀ b : ℕ, ∃ n ≥ b,
      (2^n : ℕ)^a ≤ C *
        (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0})

theorem quotient_count_le {A T : Type*} [AddCommGroup A] [AddCommGroup T] [Fintype T]
    {r m : ℕ} [NeZero m] (e : A ≃+ ((Fin r → ℤ) × T)) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) m).range) ≤ m^r * Nat.card T := by
  let N := (nsmulAddMonoidHom (α := A) m).range
  let f : ((Fin r → ZMod m) × T) → A ⧸ N := fun u ↦
    QuotientAddGroup.mk (e.symm ((fun i ↦ ((u.1 i).val : ℤ)), u.2))
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨((fun i ↦ ((e x).1 i : ZMod m)), (e x).2), ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hdiv (i : Fin r) : (m : ℤ) ∣ ((((e x).1 i : ZMod m).val : ℕ) : ℤ) - (e x).1 i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (by simp)
    choose c hc using hdiv
    refine ⟨e.symm (c, 0), e.injective ?_⟩
    change e (m • e.symm (c, 0)) =
      e (e.symm ((fun i ↦ (((e x).1 i : ZMod m).val : ℤ)), (e x).2) - x)
    rw [map_nsmul, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      simpa [nsmul_eq_mul] using (hc i).symm
    · simp
  simpa [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card] using
    (Nat.card_le_card_of_surjective f hs)

theorem free_projection {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    {r a : ℕ} (e : A ≃+ ((Fin r → ℤ) × T)) (h : a ≤ r) :
    ∃ f : A →+ (Fin a → ℤ), Function.Surjective f := by
  classical
  let f : A →+ (Fin a → ℤ) :=
    { toFun := fun x i ↦ (e x).1 (Fin.castLE h i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  refine ⟨f, fun x ↦ ?_⟩
  let y : Fin r → ℤ := fun i ↦ if hi : i.val < a then x ⟨i.val, hi⟩ else 0
  refine ⟨e.symm (y, 0), ?_⟩
  funext i
  change (e (e.symm (y, 0))).1 (Fin.castLE h i) = x i
  rw [AddEquiv.apply_symm_apply]
  simp [y, i.isLt]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro decomposition sha growth E _ L a hL ha hhigh
  obtain ⟨r, T, _, _, ⟨e⟩⟩ := decomposition E
  obtain ⟨B, hB⟩ := sha E L a hL ha hhigh
  obtain ⟨C, hC⟩ := growth E L a hL ha hhigh
  refine free_projection e ?_
  by_contra! h
  obtain ⟨n, hn, hlow⟩ := hC (C * (Nat.card T * B))
  let m : ℕ := 2^n
  have hm : 0 < m := by dsimp [m]; positivity
  let _ : NeZero m := ⟨hm.ne'⟩
  have hsmall : C * (Nat.card T * B) < m := hn.trans_lt Nat.lt_two_pow_self
  have hbound := quotient_count_le (m := m) e
  have hc := calc
    m^r * m = m^(r+1) := (pow_succ _ _).symm
    _ ≤ m^a := Nat.pow_le_pow_right hm (Nat.succ_le_of_lt h)
    _ ≤ _ := hlow
    _ ≤ C * ((m^r * Nat.card T) * B) := Nat.mul_le_mul_left C (Nat.mul_le_mul hbound (hB n))
    _ = m^r * (C * (Nat.card T * B)) := by ac_rfl
  exact hsmall.not_ge (Nat.le_of_mul_le_mul_left hc (pow_pos hm _))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R1
