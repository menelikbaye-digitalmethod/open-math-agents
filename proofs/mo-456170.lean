import OMAStatements.S_mo_456170
import Mathlib

def OMA.mulAutOf (k kinv : ZMod 11) (h : kinv * k = 1) (h' : k * kinv = 1) :
    MulAut (Multiplicative (ZMod 11)) where
  toFun x := Multiplicative.ofAdd (k * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (kinv * Multiplicative.toAdd x)
  left_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc, h, one_mul, ofAdd_toAdd]
  right_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc, h', one_mul, ofAdd_toAdd]
  map_mul' x y := by
    simp only [toAdd_mul, mul_add, ofAdd_add]

def OMA.u3 : MulAut (Multiplicative (ZMod 11)) := OMA.mulAutOf 3 4 (by decide) (by decide)
def OMA.u9 : MulAut (Multiplicative (ZMod 11)) := OMA.mulAutOf 9 5 (by decide) (by decide)

theorem OMA.u3_sq : OMA.u3 ^ 2 = OMA.u9 := by
  ext x
  show Multiplicative.ofAdd (3 * Multiplicative.toAdd (Multiplicative.ofAdd
    (3 * Multiplicative.toAdd x))) = Multiplicative.ofAdd (9 * Multiplicative.toAdd x)
  rw [toAdd_ofAdd]
  congr 1
  generalize Multiplicative.toAdd x = w
  revert w; decide

theorem OMA.u9_cube : OMA.u9 ^ 3 = OMA.u3 := by
  ext x
  show Multiplicative.ofAdd (9 * Multiplicative.toAdd (Multiplicative.ofAdd (9 *
    Multiplicative.toAdd (Multiplicative.ofAdd (9 * Multiplicative.toAdd x))))) =
      Multiplicative.ofAdd (3 * Multiplicative.toAdd x)
  rw [toAdd_ofAdd, toAdd_ofAdd]
  congr 1
  generalize Multiplicative.toAdd x = w
  revert w; decide

def OMA.φ3 : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 11)) := zpowersHom _ OMA.u3
def OMA.φ9 : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 11)) := zpowersHom _ OMA.u9

theorem OMA.φ3_sq (g : Multiplicative ℤ) : OMA.φ3 (g ^ 2) = OMA.φ9 g := by
  rw [map_pow]
  simp only [OMA.φ3, OMA.φ9, zpowersHom_apply]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, OMA.u3_sq]

theorem OMA.φ9_cube (g : Multiplicative ℤ) : OMA.φ9 (g ^ 3) = OMA.φ3 g := by
  rw [map_pow]
  simp only [OMA.φ3, OMA.φ9, zpowersHom_apply]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, OMA.u9_cube]

theorem OMA.isZS_sdp (φ : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 11))) :
    OMA.S_mo_456170.IsZS ((MulAut.toPerm (Multiplicative (ZMod 11))).comp φ) 1
      (SemidirectProduct.inl : Multiplicative (ZMod 11) →*
        (Multiplicative (ZMod 11)) ⋊[φ] (Multiplicative ℤ))
      SemidirectProduct.inr := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, g⟩ ⟨a', g'⟩ h
    have h1 := congrArg SemidirectProduct.left h
    have h2 := congrArg SemidirectProduct.right h
    simp at h1 h2
    exact Prod.ext h1 h2
  · intro x
    exact ⟨(x.left, x.right), SemidirectProduct.inl_left_mul_inr_right x⟩
  · intro g a
    ext <;> simp <;> rfl

theorem OMA.not_iso : ¬ Nonempty ((Multiplicative (ZMod 11)) ⋊[OMA.φ3] (Multiplicative ℤ) ≃*
    (Multiplicative (ZMod 11)) ⋊[OMA.φ9] (Multiplicative ℤ)) := by
  rintro ⟨f⟩
  have tf : ∀ x : Multiplicative ℤ, x ^ 11 = 1 → x = 1 := by
    intro x hx
    have h := congrArg Multiplicative.toAdd hx
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at h
    have : Multiplicative.toAdd x = 0 := by omega
    rw [← ofAdd_toAdd x, this, ofAdd_zero]
  have h11 : ∀ n : Multiplicative (ZMod 11), n ^ 11 = 1 := by decide
  let ρ := (SemidirectProduct.rightHom).comp f.toMonoidHom
  have hρ : ∀ x, ρ x = (f x).right := fun x => rfl
  have hA : ∀ n : Multiplicative (ZMod 11), ρ (SemidirectProduct.inl n) = 1 := by
    intro n
    apply tf
    rw [← map_pow, ← map_pow, h11, map_one, map_one]
  let t : (Multiplicative (ZMod 11)) ⋊[OMA.φ3] (Multiplicative ℤ) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (1:ℤ))
  have hs : ρ t = Multiplicative.ofAdd 1 ∨ ρ t = Multiplicative.ofAdd (-1) := by
    obtain ⟨h, hh⟩ := f.surjective (SemidirectProduct.inr (Multiplicative.ofAdd (1:ℤ)))
    have hdecomp : h = SemidirectProduct.inl h.left * t ^ (Multiplicative.toAdd h.right) := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right h]
      congr 1
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    have h1 : ρ h = Multiplicative.ofAdd 1 := by rw [hρ, hh]; rfl
    rw [hdecomp, map_mul, map_zpow, hA, one_mul] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h2
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨_, h3⟩ | ⟨_, h3⟩
    · left; rw [← h3, ofAdd_toAdd]
    · right; rw [← h3, ofAdd_toAdd]
  let g0 : Multiplicative (ZMod 11) := Multiplicative.ofAdd 1
  let z := (f (SemidirectProduct.inl g0)).left
  have hx : f (SemidirectProduct.inl g0) = SemidirectProduct.inl z := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (f (SemidirectProduct.inl g0))]
    have : (f (SemidirectProduct.inl g0)).right = 1 := hA g0
    rw [this, map_one, mul_one]
  have hz1 : z ≠ 1 := by
    intro hz1
    have h1 : f (SemidirectProduct.inl g0) = 1 := by rw [hx, hz1, map_one]
    rw [map_eq_one_iff f f.injective] at h1
    have h2 : g0 = 1 := by
      rw [← map_one (SemidirectProduct.inl :
        Multiplicative (ZMod 11) →* (Multiplicative (ZMod 11)) ⋊[OMA.φ3] (Multiplicative ℤ))] at h1
      exact SemidirectProduct.inl_injective h1
    exact absurd h2 (by decide)
  have hu3 : OMA.φ3 (Multiplicative.ofAdd 1) = OMA.u3 := by
    simp only [OMA.φ3, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have hrel : t * SemidirectProduct.inl g0 * t⁻¹ = SemidirectProduct.inl g0 ^ 3 := by
    rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_pow, hu3]
    congr 1
  have hrel' := congrArg f hrel
  rw [map_mul, map_mul, map_inv, map_pow, hx] at hrel'
  set s := (f t).right with hsdef
  set m := (f t).left with hmdef
  have hft : f t = SemidirectProduct.inl m * SemidirectProduct.inr s :=
    (SemidirectProduct.inl_left_mul_inr_right (f t)).symm
  rw [hft] at hrel'
  have hconj : SemidirectProduct.inl m * SemidirectProduct.inr s * SemidirectProduct.inl z *
      (SemidirectProduct.inl m * SemidirectProduct.inr s)⁻¹ =
      (SemidirectProduct.inl (OMA.φ9 s z) :
        (Multiplicative (ZMod 11)) ⋊[OMA.φ9] (Multiplicative ℤ)) := by
    rw [SemidirectProduct.inl_aut, mul_inv_rev, ← map_inv, ← map_inv]
    have : (SemidirectProduct.inl m : (Multiplicative (ZMod 11)) ⋊[OMA.φ9] (Multiplicative ℤ)) *
        SemidirectProduct.inr s * SemidirectProduct.inl z *
        (SemidirectProduct.inr s⁻¹ * SemidirectProduct.inl m⁻¹) =
        SemidirectProduct.inl m * (SemidirectProduct.inr s * SemidirectProduct.inl z *
        SemidirectProduct.inr s⁻¹) * SemidirectProduct.inl m⁻¹ := by group
    rw [this, ← SemidirectProduct.inl_aut, ← map_mul, ← map_mul, mul_comm m (OMA.φ9 s z),
      mul_inv_cancel_right]
  rw [hconj, ← map_pow] at hrel'
  have hkey : OMA.φ9 s z = z ^ 3 := SemidirectProduct.inl_injective hrel'
  have hsρ : ρ t = s := hρ t
  rw [hsρ] at hs
  have c1 : ∀ w : Multiplicative (ZMod 11), OMA.u9 w = w ^ 3 → w = 1 := by decide
  have c2 : ∀ w : Multiplicative (ZMod 11), OMA.u9⁻¹ w = w ^ 3 → w = 1 := by decide
  rcases hs with hs | hs
  · rw [hs] at hkey
    have : OMA.φ9 (Multiplicative.ofAdd 1) = OMA.u9 := by
      simp only [OMA.φ9, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rw [this] at hkey
    exact hz1 (c1 z hkey)
  · rw [hs] at hkey
    have : OMA.φ9 (Multiplicative.ofAdd (-1)) = OMA.u9⁻¹ := by
      simp only [OMA.φ9, zpowersHom_apply, toAdd_ofAdd, zpow_neg, zpow_one]
    rw [this] at hkey
    exact hz1 (c2 z hkey)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456170.main) := by
  intro h
  have hα : ∃ φ : MulAut (Multiplicative (ZMod 11)), ∀ p : Equiv.Perm (Multiplicative (ZMod 11)),
      p ∈ ((MulAut.toPerm (Multiplicative (ZMod 11))).comp OMA.φ3).range ↔
        MulAut.toPerm (Multiplicative (ZMod 11)) φ * p *
          (MulAut.toPerm (Multiplicative (ZMod 11)) φ)⁻¹ ∈
          ((MulAut.toPerm (Multiplicative (ZMod 11))).comp OMA.φ9).range := by
    refine ⟨1, fun p => ?_⟩
    simp only [map_one, one_mul, inv_one, mul_one]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g ^ 3, by simp only [MonoidHom.comp_apply, OMA.φ9_cube]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g ^ 2, by simp only [MonoidHom.comp_apply, OMA.φ3_sq]⟩
  have hβ : ∃ ψ : MulAut (Multiplicative ℤ), ∀ q : Equiv.Perm (Multiplicative ℤ),
      q ∈ (1 : Multiplicative (ZMod 11) →* Equiv.Perm (Multiplicative ℤ)).range ↔
        MulAut.toPerm (Multiplicative ℤ) ψ * q * (MulAut.toPerm (Multiplicative ℤ) ψ)⁻¹ ∈
          (1 : Multiplicative (ZMod 11) →* Equiv.Perm (Multiplicative ℤ)).range := by
    refine ⟨1, fun q => ?_⟩
    simp only [map_one, one_mul, inv_one, mul_one]
  exact OMA.not_iso (h (Multiplicative (ZMod 11)) (Multiplicative ℤ)
    ((Multiplicative (ZMod 11)) ⋊[OMA.φ3] (Multiplicative ℤ))
    ((Multiplicative (ZMod 11)) ⋊[OMA.φ9] (Multiplicative ℤ))
    ((MulAut.toPerm (Multiplicative (ZMod 11))).comp OMA.φ3)
    ((MulAut.toPerm (Multiplicative (ZMod 11))).comp OMA.φ9) 1 1
    SemidirectProduct.inl SemidirectProduct.inr SemidirectProduct.inl SemidirectProduct.inr
    (OMA.isZS_sdp OMA.φ3) (OMA.isZS_sdp OMA.φ9) hα hβ)
