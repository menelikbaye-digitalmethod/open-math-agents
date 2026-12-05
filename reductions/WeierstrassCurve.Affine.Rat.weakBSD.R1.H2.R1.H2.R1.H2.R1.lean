import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

/-! A comparison of finite-level descent growth with the rank of the rational points. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2
-- Credit: @perturbedmuffin


namespace BSDRankBounds

theorem quotient_card_lower_bound {A : Type*} [AddCommGroup A] {a : ℕ}
    (f : A →+ (Fin a → ℤ)) (hf : Function.Surjective f) (n : ℕ)
    (hcard : 0 < Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range)) :
    2 ^ (a * n) ≤ Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  classical
  let m := 2 ^ n
  have : NeZero m := ⟨by dsimp [m]; positivity⟩
  let N := (nsmulAddMonoidHom m : A →+ A).range
  have : Finite (A ⧸ N) := (Nat.card_ne_zero.mp (Nat.ne_of_gt hcard)).2
  let g : A →+ (Fin a → ZMod m) :=
    { toFun := fun x i => (f x i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  have hker : N ≤ g.ker := by
    rintro x ⟨y, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    ext i
    change ((f (m • y) i : ℤ) : ZMod m) = 0
    simp [map_nsmul, Pi.smul_apply]
  let lift := QuotientAddGroup.lift N g hker
  have honto : Function.Surjective lift := by
    intro v
    choose w hw using fun i => ZMod.intCast_surjective (v i)
    obtain ⟨x, hx⟩ := hf w
    refine ⟨QuotientAddGroup.mk x, ?_⟩
    change g x = v
    ext i
    change (f x i : ZMod m) = v i
    rw [hx, hw]
  have bound := Nat.card_le_card_of_surjective lift honto
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, m, ← pow_mul,
    Nat.mul_comm n a] using bound

end BSDRankBounds

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1

/-- An analytic upper bound for the finite-level descent count along
unboundedly many levels. In the classical Kummer exact sequence this product
is the size of the Selmer group. Positivity expresses actual finite counts. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    ∃ (L : ℂ → ℂ) (a C : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ ∀ B : ℕ, ∃ n ≥ B,
        let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
        let s := Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
        0 < D*s ∧ D*s ≤ C * 2^(a*n)

/-- The rational points admit a free abelian quotient of rank at least the
analytic order. Only orders at least two enter this step. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ f : E.Point →+ (Fin a → ℤ), Function.Surjective f

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H2 := by
  intro hupper hrank E _ hhigh
  obtain ⟨L,a,C,hL,ha,hsample⟩ := hupper E hhigh
  have htwo : 2 ≤ a := by
    by_contra! hlt
    have h : a = 0 ∨ a = 1 := by omega
    rcases h with h | h
    · exact hhigh ⟨L, hL, Or.inl (by simpa [h] using ha)⟩
    · exact hhigh ⟨L, hL, Or.inr (by simpa [h] using ha)⟩
  obtain ⟨f,hf⟩ := hrank E L a hL ha htwo
  obtain ⟨n,hn,hpos,hup⟩ := hsample C
  let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)
  let s := Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  change 0 < D*s at hpos
  change D*s ≤ C*2^(a*n) at hup
  have hD : 0 < D := Nat.pos_of_mul_pos_right hpos
  have hs : 0 < s := Nat.pos_of_mul_pos_left hpos
  have hlo := BSDRankBounds.quotient_card_lower_bound f hf n hD
  refine ⟨n, ?_⟩
  change ¬2^n ∣ s
  intro hd
  have hlarge := Nat.mul_le_mul hlo (Nat.le_of_dvd hs hd)
  have hC : C < 2^n := hn.trans_lt n.lt_two_pow_self
  have hstrict := Nat.mul_lt_mul_of_pos_left hC (show 0 < 2^(a*n) by positivity)
  rw [Nat.mul_comm C] at hup
  exact (hup.trans_lt hstrict).not_ge hlarge

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1
