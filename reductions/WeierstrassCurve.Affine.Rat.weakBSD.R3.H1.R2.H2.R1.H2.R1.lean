import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.NumberTheory.ModularForms.QExpansion

-- Reduction of the j = 1728 family through weight-two Gaussian theta series.
-- H1 is the arithmetic input: a periodic Gaussian weight, its Euler identities,
-- and the trace formula only at split primes. H2 is independent of elliptic
-- curves. Inert primes are handled here by the odd cubic's character sum.

open scoped BigOperators MatrixGroups CongruenceSubgroup

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1

/-- The inverse quartic-residue Hecke character supplies this arithmetic data. -/
def H1 : Prop := ∀ A : ℤ, A ≠ 0 →
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧ ∃ w : ZMod m → ZMod m → ℂ,
      (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
        w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) ∧
      let N := 4 * m ^ 2
      let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
      let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
        if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
          w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
      b 1 = 1 ∧ (∀ u v : ℕ, u.Coprime v → b (u * v) = b u * b v) ∧
      (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
        b (p ^ (r + 2)) = b p * b (p ^ (r + 1)) - p * b (p ^ r)) ∧
      (∀ p r : ℕ, p.Prime → p ∣ N → b (p ^ (r + 2)) = b p * b (p ^ (r + 1))) ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ N →
        b p = (((Nat.card (ZMod p) : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

/-- Modularity of a periodic weighted theta series with harmonic polynomial x + i y.
The scalar character cancels the discriminant character of the binary lattice. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → ∀ w : ZMod m → ZMod m → ℂ,
    (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
      w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) →
    let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
      if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
        w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (4 * m ^ 2)) 2,
      ∀ τ : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ b n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ)

lemma inert_short_count (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (A : ZMod p)
    (hΔ : (⟨0, 0, 0, A, 0⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0) :
    Nat.card (⟨0, 0, 0, A, 0⟩ : WeierstrassCurve (ZMod p)).toAffine.Point = p + 1 := by
  classical
  let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, 0⟩
  let g (x : ZMod p) : ZMod p := x ^ 3 + A * x
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have e : W.toAffine.Point ≃ Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = g xy.1} :=
    W.toAffine.nonsingularPointEquiv.trans <|
      (Equiv.subtypeEquivProp <| by
        funext xy
        apply propext
        rw [← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, W.toAffine.equation_iff]
        simp [W, g]).optionCongr
  have hcount : Nat.card W.toAffine.Point = (∑ x : ZMod p, Nat.card {y // y ^ 2 = g x}) + 1 := by
    rw [Nat.card_congr e, Finite.card_option,
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ y ^ 2 = g x), Nat.card_sigma]
  have hsqrt (x : ZMod p) : (Nat.card {y // y ^ 2 = g x} : ℤ) = quadraticChar (ZMod p) (g x) + 1 := by
    have h := quadraticChar_card_sqrts hchar (g x)
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at h
    exact h
  have hneg : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) hp)
  have hg (x : ZMod p) : g (-x) = (-1) * g x := by dsimp [g]; ring
  have hsum : (∑ x : ZMod p, quadraticChar (ZMod p) (g x)) = 0 := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x ↦ quadraticChar (ZMod p) (g x))
    change (∑ x : ZMod p, quadraticChar (ZMod p) (g (-x))) = _ at h
    simp_rw [hg, map_mul, hneg, neg_one_mul, Finset.sum_neg_distrib] at h
    omega
  suffices (Nat.card W.toAffine.Point : ℤ) = (p : ℤ) + 1 by exact_mod_cast this
  rw [hcount]
  push_cast
  simp_rw [hsqrt]
  rw [Finset.sum_add_distrib, hsum]
  simp [ZMod.card]

lemma inert_short_trace (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (A : ℤ)
    (hgood : ¬ (p : ℤ) ∣ (⟨0, 0, 0, A, 0⟩ : WeierstrassCurve ℤ).Δ) :
    (Nat.card (ZMod p) : ℤ) + 1 -
      (Nat.card ((⟨0, 0, 0, A, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 0 := by
  let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
  have hm : W.map (Int.castRingHom (ZMod p)) = (⟨0, 0, 0, (A : ZMod p), 0⟩ : WeierstrassCurve (ZMod p)) := by
    simp [W, WeierstrassCurve.map]
  have hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).not.mpr hgood
  change (Nat.card (ZMod p) : ℤ) + 1 - (Nat.card (W.map _).toAffine.Point : ℤ) = 0
  rw [hm, inert_short_count p hp (A : ZMod p) (hm ▸ hΔ), Nat.card_eq_fintype_card, ZMod.card]
  push_cast
  simp

lemma no_norm_at_inert {p : ℕ} (hp : p % 4 = 3) (xy : ℤ × ℤ) :
    xy.1 ^ 2 + xy.2 ^ 2 ≠ (p : ℤ) := by
  have hsmall : ∀ u v : ZMod 4, u ^ 2 + v ^ 2 ≠ 3 := by decide
  have hc : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, hp]; rfl
  intro h
  apply hsmall (xy.1 : ZMod 4) (xy.2 : ZMod 4)
  simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hc] using
    congrArg (fun a : ℤ ↦ (a : ZMod 4)) h

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H2 := by
  intro hAr hTh A hA
  obtain ⟨m, hm, h4, w, hw, hone, hcop, hrec, hbad, htrace⟩ := hAr A hA
  obtain ⟨f, hsum⟩ := hTh m hm h4 w hw
  let N := 4 * m ^ 2
  let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
    if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
      w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
  let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
  have ha (n : ℕ) : (UpperHalfPlane.qExpansion 1 f).coeff n = b n :=
    (ModularFormClass.qExpansion_coeff_unique (h := 1) (f := f) zero_lt_one
      (by simp [CongruenceSubgroup.strictPeriods_Gamma0]) hsum n).symm
  refine ⟨W, ⟨1, one_smul _ _⟩, N, by dsimp [N]; positivity, f, ?_, ?_⟩
  · dsimp only
    simp_rw [ha]
    exact ⟨hone, hcop, hrec, hbad⟩
  · intro p hp hgood hlev
    dsimp only
    rw [ha]
    have hp2 : p ≠ 2 := fun e ↦ hlev (e ▸ (show 2 ∣ N from dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _))
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    by_cases hp1 : p % 4 = 1
    · exact htrace p hp hp1 hgood hlev
    · have hp3 : p % 4 = 3 := by omega
      have hb0 : b p = 0 := by simp [b, no_norm_at_inert hp3]
      rw [hb0, @inert_short_trace p ⟨hp⟩ hp3 A hgood]
      simp

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1
