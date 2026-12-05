import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3
-- Credit: @brennanmceachran

/-! A simple zero over Q is transferred to an imaginary quadratic field in which
the possible bad primes of the given model split. The lower bound uses a
nontorsion trace and the upper bound uses the finite index of a cyclic subgroup
over that field. For an upstairs annihilator D, the proof constructs the
downstairs modulus 2D+1. See Darmon, Rational Points on Modular Elliptic Curves,
Chapter 3, Theorems 3.21 and 3.22, for the classical Heegner-point inputs. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R1

def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : DecidableEq K), Module.finrank ℚ K = 2 ∧
      IsEmpty (K →+* ℝ) ∧ (∀ (p : ℕ) [Fact p.Prime],
      p ∣ E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * E.Δ.num.natAbs →
      Nonempty (K →ₐ[ℚ] ℚ_[p])) ∧ ∃ (F : ℂ → ℂ), HasseWeil.HasAnalyticContinuation (E.baseChange K) F ∧
      F 1 = 0 ∧ deriv F 1 ≠ 0 ∧
      ∃ (res : E.Point →+ (E.baseChange K).toAffine.Point)
        (tr : (E.baseChange K).toAffine.Point →+ E.Point) (y : (E.baseChange K).toAffine.Point),
        (∀ a, tr (res a) = 2 • a) ∧ Function.Injective (zmultiplesHom E.Point (tr y))

def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [DecidableEq K], Module.finrank ℚ K = 2 → IsEmpty (K →+* ℝ) → (∀ (p : ℕ) [Fact p.Prime],
      p ∣ E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * E.Δ.num.natAbs →
      Nonempty (K →ₐ[ℚ] ℚ_[p])) →
    ∀ (F : ℂ → ℂ), HasseWeil.HasAnalyticContinuation (E.baseChange K) F →
    F 1 = 0 → deriv F 1 ≠ 0 → ∀ y : (E.baseChange K).toAffine.Point,
    Function.Injective (zmultiplesHom _ y) →
    ∃ D : ℕ, 0 < D ∧ ∀ b : (E.baseChange K).toAffine.Point, ∃ k : ℤ, D • b = k • y

theorem descend {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (res : A →+ B) (tr : B →+ A) (h : ∀ a, tr (res a) = 2 • a)
    (D : ℕ) (y : B) (hy : ∀ b : B, ∃ z : ℤ, D • b = z • y) (a : A) :
    ∃ z : ℤ, (2*D) • a = z • tr y := by
  obtain ⟨z,hz⟩ := hy (res a)
  refine ⟨z, ?_⟩
  simpa [map_nsmul, map_zsmul, h, ← mul_smul, Nat.mul_comm] using congrArg tr hz


theorem exact_counts {A : Type*} [AddCommGroup A] (t : A)
    (ht : Function.Injective (zmultiplesHom A t))
    (c : ℕ) (hc : ∀ a : A, ∃ k : ℤ, c • a = k • t) :
    Nat.card {a : A // (c+1) • a = 0} = 1 ∧
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (c+1)).range) = c+1 := by
  classical
  let m := c+1
  let S := (nsmulAddMonoidHom (α := A) m).range
  let q := QuotientAddGroup.mk' S
  have cm (a : A) : c • a + a = m • a := (succ_nsmul _ _).symm
  have qm (a : A) : q (m • a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a,rfl⟩
  have hcoeff (z : ℤ) (a : A) (ha : z • t = m • a) : (m : ℤ) ∣ z := by
    obtain ⟨k,hk⟩ := hc a
    have he : (c : ℤ)*z = (m : ℤ)*k := by
      apply ht
      simp only [zmultiplesHom_apply, mul_smul, natCast_zsmul]
      rw [ha, smul_comm, hk]
    refine ⟨z-k, ?_⟩
    dsimp [m] at he ⊢
    nlinarith
  constructor
  · have hzero (a : A) (ha : m • a = 0) : a = 0 := by
      obtain ⟨k,hk⟩ := hc a
      have he : (m : ℤ)*k = 0 := by
        apply ht
        simp only [zmultiplesHom_apply, mul_smul, natCast_zsmul, zero_zsmul]
        rw [← hk, smul_comm, ha, smul_zero]
      have hm : (m : ℤ) ≠ 0 := by dsimp [m]; omega
      have hk0 := (mul_eq_zero.mp he).resolve_left hm
      rw [hk0, zero_zsmul] at hk
      simpa [hk,ha] using cm a
    let : Unique {a : A // m • a = 0} :=
      { default := ⟨0,smul_zero _⟩, uniq := fun a => Subtype.ext (hzero a a.2) }
    exact Nat.card_unique
  · let f : ℤ →+ A ⧸ S := q.comp (zmultiplesHom A t)
    have hf : f m = 0 := by simpa [f] using qm t
    let g := ZMod.lift m ⟨f,hf⟩
    have hi : Function.Injective g := by
      apply (ZMod.lift_injective m).2
      intro z hz
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hcoeff z a ha.symm)
    have hs : Function.Surjective g := by
      intro b
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective S b
      obtain ⟨k,hk⟩ := hc a
      refine ⟨((-k : ℤ) : ZMod m), ?_⟩
      have he := congrArg q (cm a)
      rw [map_add, hk, qm] at he
      change ZMod.lift m ⟨f,hf⟩ ((-k : ℤ) : ZMod m) = q a
      rw [ZMod.lift_coe]
      change q ((-k) • t) = q a
      rw [neg_zsmul, map_neg]
      exact neg_eq_of_add_eq_zero_right he
    exact (Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩).symm).trans (Nat.card_zmod _)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H3 := by
  intro hchoose hindex E he L hL hzero hd
  obtain ⟨K, iF, iN, iEq, hquad, himag, hsplit, F, hF, hF0, hFd, res, tr, y, htr, ht⟩ :=
    hchoose E L hL hzero hd
  have hy : Function.Injective (zmultiplesHom _ y) := by
    intro a b hab
    apply ht
    simpa using congrArg tr hab
  obtain ⟨D,hD,hgen⟩ := hindex E K hquad himag hsplit F hF hF0 hFd y hy
  obtain ⟨htor,hquot⟩ := exact_counts (tr y) ht (2*D) (descend res tr htr D y hgen)
  refine ⟨2*D+1, by omega, ?_, ?_⟩
  · rw [hquot, htor, Nat.mul_one]
  · rw [hquot, htor, Nat.mul_one]
    nlinarith

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R1
