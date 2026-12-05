import OMAStatements.S_mo_24066
import Mathlib

namespace OMA.P_mo_24066

variable {U : Type} [CommRing U] [IsLocalRing U]

/-- a square root of a natural number is sent to equal or opposite elements -/
lemma pm (f g : ℝ →+* U) (r : ℝ) (hr0 : r ≠ 0) (n : ℕ) (hr : r * r = n) :
    f r = g r ∨ f r = - g r := by
  have h1 : f r * f r = g r * g r := by
    rw [← map_mul, ← map_mul, hr, map_natCast, map_natCast]
  have h2 : (f r - g r) * (f r + g r) = 0 := by linear_combination h1
  have hu : IsUnit ((f r - g r) + (f r + g r)) := by
    have : (f r - g r) + (f r + g r) = f (2 * r) := by
      rw [map_mul, map_ofNat]; ring
    rw [this]
    exact (IsUnit.mk0 (2 * r) (by simpa using hr0)).map f
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
  · right
    have := (h.mul_right_eq_zero).mp h2
    linear_combination this
  · left
    have := (h.mul_left_eq_zero).mp h2
    linear_combination this

lemma not_sq (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 6) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  have : r < 3 := by rcases hn with h | h | h <;> nlinarith
  interval_cases r <;> omega

lemma exists_irr (f g : ℝ →+* U) : ∃ x : ℝ, Irrational x ∧ f x = g x := by
  have i2 : Irrational (√((2 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr (not_sq 2 (by simp))
  have i3 : Irrational (√((3 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr (not_sq 3 (by simp))
  have i6 : Irrational (√((6 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr (not_sq 6 (by simp))
  have s2 : √((2 : ℕ) : ℝ) * √((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have s3 : √((3 : ℕ) : ℝ) * √((3 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have s6 : √((6 : ℕ) : ℝ) = √((2 : ℕ) : ℝ) * √((3 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  rcases pm f g _ i2.ne_zero 2 s2 with h2 | h2
  · exact ⟨_, i2, h2⟩
  rcases pm f g _ i3.ne_zero 3 s3 with h3 | h3
  · exact ⟨_, i3, h3⟩
  refine ⟨_, i6, ?_⟩
  rw [s6, map_mul, map_mul, h2, h3]
  ring

omit [IsLocalRing U] in
lemma inv_mem (f g : ℝ →+* U) (x : ℝ) (hx0 : x ≠ 0) (he : f x = g x) :
    f x⁻¹ = g x⁻¹ := by
  have h1 : f x * f x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have h2 : g x * g x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  linear_combination (g x⁻¹) * h1 - (f x⁻¹) * h2 - (f x⁻¹ * g x⁻¹) * he

lemma unit_E (f g : ℝ →+* U) (a : RingHom.eqLocus f g) (ha : (a : ℝ) ≠ 0) : IsUnit a := by
  refine IsUnit.of_mul_eq_one (⟨(a : ℝ)⁻¹, inv_mem f g a ha a.2⟩ : RingHom.eqLocus f g) ?_
  apply Subtype.ext
  simp [mul_inv_cancel₀ ha]

lemma local_E (f g : ℝ →+* U) : IsLocalRing (RingHom.eqLocus f g) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases ha : (a : ℝ) = 0
  · right
    have : a = 0 := Subtype.ext ha
    simp [this]
  · exact Or.inl (unit_E f g a ha)

lemma localHom_E (f g : ℝ →+* U) : IsLocalHom (RingHom.eqLocus f g).subtype := by
  constructor
  intro a ha
  exact unit_E f g a (by simpa using ha.ne_zero)

end OMA.P_mo_24066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24066.main) := by
  intro H
  have hloc : IsLocalHom (algebraMap ℚ ℝ) := by
    constructor
    intro a ha
    have : a ≠ 0 := by
      rintro rfl
      simp at ha
    exact IsUnit.mk0 a this
  obtain ⟨U, f, g, hU, -, -, -, huniv⟩ := H (CommRingCat.of ℚ) (CommRingCat.of ℝ)
    (inferInstanceAs (IsLocalRing ℚ)) (inferInstanceAs (IsLocalRing ℝ)) (algebraMap ℚ ℝ) hloc
    (by
      intro T _ a b _ _ hab
      ext x
      exact (algebraMap ℚ ℝ).injective (DFunLike.congr_fun hab x))
  obtain ⟨k, ⟨-, hik⟩, -⟩ := huniv (CommRingCat.of (RingHom.eqLocus f g))
    (OMA.P_mo_24066.local_E f g) (RingHom.eqLocus f g).subtype
    (OMA.P_mo_24066.localHom_E f g)
    (by
      ext x
      exact x.2)
  obtain ⟨x, hirr, hx⟩ := OMA.P_mo_24066.exists_irr f g
  have h := DFunLike.congr_fun hik ⟨x, hx⟩
  apply hirr
  refine ⟨k ⟨x, hx⟩, ?_⟩
  rw [← eq_ratCast (algebraMap ℚ ℝ)]
  exact h
