import OMAStatements.S_mo_195653
import Mathlib

namespace OMA.P_mo_195653

open Polynomial QuadraticAlgebra

noncomputable section

variable {k : Type} [Field k]

/-- the image of T in the rational function field -/
def tt (k : Type) [Field k] : RatFunc k := algebraMap k[X] (RatFunc k) X

lemma hX : algebraMap k[X] (RatFunc k) X = tt k := rfl

lemma hX2 : (RatFunc.X : RatFunc k) = tt k := RatFunc.algebraMap_X.symm

/-- the quadratic algebra k(T)[w], w^2 = T + T w -/
abbrev KK (k : Type) [Field k] : Type := QuadraticAlgebra (RatFunc k) (tt k) (tt k)

lemma inj : Function.Injective (algebraMap k[X] (RatFunc k)) :=
  IsFractionRing.injective k[X] (RatFunc k)

lemma tt_ne : tt k ≠ 0 :=
  (map_ne_zero_iff _ inj).mpr X_ne_zero

lemma int_of_quad {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) (p q : R)
    (h : x ^ 2 + algebraMap R S p * x + algebraMap R S q = 0) : IsIntegral R x := by
  refine ⟨X ^ 2 + (C p * X + C q), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    compute_degree
    norm_num
  · rw [← h]
    simp [add_assoc]

lemma mem_A {x : RatFunc k} (h : IsIntegral k[X] x) :
    ∃ d : k[X], algebraMap k[X] (RatFunc k) d = x :=
  IsIntegrallyClosed.isIntegral_iff.mp h

lemma X_dvd_of_sq {d : k[X]} (h : (X : k[X]) ∣ d ^ 2) : (X : k[X]) ∣ d :=
  Polynomial.prime_X.dvd_of_dvd_pow h

lemma fact_irr : ∀ r : RatFunc k, r ^ 2 ≠ tt k + tt k * r := by
  intro r hr
  obtain ⟨d, rfl⟩ := mem_A (int_of_quad r (-X) (-X) (by
    rw [map_neg, hX, hr]; ring))
  have hd : d ^ 2 = X + X * d := by
    apply inj
    rw [map_pow, map_add, map_mul, hX]
    exact hr
  obtain ⟨e, rfl⟩ := X_dvd_of_sq ⟨1 + d, by rw [hd]; ring⟩
  have h2 : (X : k[X]) * (e ^ 2 - e) = 1 := by
    have h3 : (X : k[X]) * (X * (e ^ 2 - e) - 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h X_ne_zero
    · linear_combination h
  exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one _ h2)

lemma algMap_eq (p : k[X]) :
    algebraMap k[X] (KK k) p = ⟨algebraMap k[X] (RatFunc k) p, 0⟩ := rfl

lemma int_omega : IsIntegral k[X] (omega : KK k) := by
  apply int_of_quad _ (-X) (-X)
  rw [algMap_eq, pow_two, map_neg, hX]
  ext <;> simp

lemma int_mk (p q : k[X]) :
    IsIntegral k[X] (⟨algebraMap k[X] (RatFunc k) p, algebraMap k[X] (RatFunc k) q⟩ : KK k) := by
  have h : (⟨algebraMap k[X] (RatFunc k) p, algebraMap k[X] (RatFunc k) q⟩ : KK k)
      = algebraMap k[X] (KK k) p + algebraMap k[X] (KK k) q * omega := by
    rw [algMap_eq, algMap_eq]
    ext <;> simp
  rw [h]
  exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul int_omega)

/-- conjugation as an algebra map over the polynomial ring -/
def starA : KK k →ₐ[k[X]] KK k where
  toFun := star
  map_one' := star_one _
  map_mul' x y := by rw [star_mul, mul_comm]
  map_zero' := star_zero _
  map_add' := star_add
  commutes' p := by
    rw [algMap_eq]
    ext <;> simp

lemma two_zero [CharP k 2] : (2 : RatFunc k) = 0 := by
  have : CharP (RatFunc k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (RatFunc k)).injective 2
  exact CharTwo.two_eq_zero

lemma int_coords [CharP k 2] (α : KK k) (h : IsIntegral k[X] α) :
    ∃ a b : k[X], α = ⟨algebraMap k[X] (RatFunc k) a, algebraMap k[X] (RatFunc k) b⟩ := by
  have hs : IsIntegral k[X] (star α) := h.map starA
  have htr : IsIntegral k[X] (algebraMap (RatFunc k) (KK k) (trace α)) := by
    rw [algebraMap_trace_eq_add_star]; exact h.add hs
  have hn : IsIntegral k[X] (algebraMap (RatFunc k) (KK k) (norm α)) := by
    rw [algebraMap_norm_eq_mul_star]; exact h.mul hs
  rw [isIntegral_algebraMap_iff QuadraticAlgebra.algebraMap_injective] at htr hn
  obtain ⟨c, hc⟩ := mem_A htr
  obtain ⟨n, hn⟩ := mem_A hn
  rw [trace_def, two_zero, zero_mul, zero_add] at hc
  rw [norm_def] at hn
  obtain ⟨d, hd⟩ := mem_A (int_of_quad (tt k * α.re) (X * c) (-(X ^ 2 * n + X * c ^ 2)) (by
    simp only [map_neg, map_add, map_mul, map_pow, hX, hc, hn]; ring))
  have e1 : d ^ 2 + X * c * d - (X ^ 2 * n + X * c ^ 2) = 0 := by
    apply inj
    simp only [map_sub, map_add, map_mul, map_pow, hX, hd, hc, hn, map_zero]
    ring
  obtain ⟨a, rfl⟩ := X_dvd_of_sq (d := d) ⟨X * n + c ^ 2 - c * d, by linear_combination e1⟩
  have e2 : c ^ 2 = X * (a ^ 2 + c * a - n) := by
    have h3 : (X : k[X]) * (c ^ 2 - X * (a ^ 2 + c * a - n)) = 0 := by linear_combination -e1
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h X_ne_zero
    · linear_combination h
  obtain ⟨b, rfl⟩ := X_dvd_of_sq ⟨_, e2⟩
  refine ⟨a, b, ?_⟩
  rw [map_mul, hX] at hd hc
  ext
  · exact (mul_left_cancel₀ tt_ne hd).symm
  · exact (mul_left_cancel₀ tt_ne hc).symm

/-- the ring of integers: integral closure of the polynomial ring -/
abbrev OO (k : Type) [Field k] : Type := integralClosure k[X] (KK k)

/-- the generator w of the ramified prime -/
def zO : OO k := ⟨omega, int_omega⟩

lemma coe_coords [CharP k 2] (x : OO k) :
    ∃ a b : k[X], (x : KK k) = ⟨algebraMap k[X] (RatFunc k) a, algebraMap k[X] (RatFunc k) b⟩ :=
  int_coords _ x.2

lemma dvd_iff [CharP k 2] (x : OO k) :
    zO ∣ x ↔ ∃ a : k[X], (x : KK k).re = tt k * algebraMap k[X] (RatFunc k) a := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨a, b, hw⟩ := coe_coords w
    refine ⟨b, ?_⟩
    have h : ((zO * w : OO k) : KK k) = omega * (w : KK k) := rfl
    rw [h, hw]
    simp
  · rintro ⟨a, ha⟩
    obtain ⟨p, q, hx⟩ := coe_coords x
    rw [hx] at ha
    simp only at ha
    refine ⟨⟨⟨algebraMap k[X] (RatFunc k) (q - X * a), algebraMap k[X] (RatFunc k) a⟩,
      int_mk _ _⟩, Subtype.ext ?_⟩
    have h : (x : KK k) = (omega : KK k) *
        ⟨algebraMap k[X] (RatFunc k) (q - X * a), algebraMap k[X] (RatFunc k) a⟩ := by
      rw [hx]
      ext
      · simp [ha]
      · simp
        rw [hX2]
        ring
    exact h

lemma mem_P [CharP k 2] (x : OO k) :
    x ∈ Ideal.span {(zO : OO k)} ↔
      ∃ a : k[X], (x : KK k).re = tt k * algebraMap k[X] (RatFunc k) a := by
  rw [Ideal.mem_span_singleton]
  exact dvd_iff x

lemma P_prime [CharP k 2] : (Ideal.span {(zO : OO k)}).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_P]
    rintro ⟨a, ha⟩
    have h1 : ((1 : OO k) : KK k).re = 1 := rfl
    rw [h1, ← hX, ← map_mul, ← map_one (algebraMap k[X] (RatFunc k))] at ha
    exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one _ (inj ha).symm)
  · intro x y hxy
    rw [mem_P] at hxy
    rw [mem_P, mem_P]
    obtain ⟨a, ha⟩ := hxy
    obtain ⟨p1, q1, hx⟩ := coe_coords x
    obtain ⟨p2, q2, hy⟩ := coe_coords y
    have h : ((x * y : OO k) : KK k) = (x : KK k) * (y : KK k) := rfl
    rw [h, hx, hy] at ha
    simp only [re_mul] at ha
    have hd : (X : k[X]) ∣ p1 * p2 := by
      refine ⟨a - q1 * q2, inj ?_⟩
      simp only [map_mul, map_sub, hX]
      linear_combination ha
    rcases Polynomial.prime_X.dvd_or_dvd hd with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · left
      exact ⟨c, by rw [hx, map_mul, hX]⟩
    · right
      exact ⟨c, by rw [hy, map_mul, hX]⟩

lemma P_under [CharP k 2] :
    (Ideal.span {(zO : OO k)}).under k[X] = Ideal.span {(X : k[X])} := by
  ext p
  rw [Ideal.under_def, Ideal.mem_comap, mem_P, Ideal.mem_span_singleton]
  have h : ((algebraMap k[X] (OO k) p : OO k) : KK k).re = algebraMap k[X] (RatFunc k) p := rfl
  rw [h]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, inj (by rw [map_mul, hX]; exact ha)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [map_mul, hX]⟩

lemma ram [CharP k 2] :
    1 < (Ideal.span {(X : k[X])}).ramificationIdx' (Ideal.span {(zO : OO k)}) := by
  have h2 : (Ideal.span {(X : k[X])}).ramificationIdx' (Ideal.span {(zO : OO k)}) = 2 := by
    apply Ideal.ramificationIdx'_spec
    · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_span_singleton]
      refine ⟨⟨⟨algebraMap k[X] (RatFunc k) (1 + X), algebraMap k[X] (RatFunc k) (-1)⟩,
        int_mk _ _⟩, Subtype.ext ?_⟩
      have h : algebraMap k[X] (KK k) X = (omega : KK k) ^ 2 *
          ⟨algebraMap k[X] (RatFunc k) (1 + X), algebraMap k[X] (RatFunc k) (-1)⟩ := by
        rw [algMap_eq, pow_two, hX]
        ext
        · simp
          rw [hX2]
          ring
        · simp
          rw [hX2]
          ring
      exact h
    · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_span_singleton]
      rintro ⟨w, hw⟩
      obtain ⟨a, b, hab⟩ := coe_coords w
      have h1 : algebraMap k[X] (KK k) X = (omega : KK k) ^ 3 * (w : KK k) :=
        congrArg Subtype.val hw
      have h3 := congrArg QuadraticAlgebra.norm h1
      rw [map_mul, map_pow, algMap_eq, hab, norm_def, norm_def, norm_def, hX] at h3
      simp only [omega_re, omega_im] at h3
      have h4 : (X : k[X]) * (-(a ^ 2 + X * a * b - X * b ^ 2)) = 1 := by
        apply inj
        simp only [map_mul, map_neg, map_sub, map_add, map_pow, hX, map_one]
        apply mul_left_cancel₀ (pow_ne_zero 2 (tt_ne (k := k)))
        linear_combination -h3
      exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one _ h4)
  rw [h2]
  norm_num

end

end OMA.P_mo_195653

open Polynomial QuadraticAlgebra OMA.P_mo_195653 in
theorem OMA.solution : type_of% @OMA.S_mo_195653.main := by
  intro k _ _ _
  have : Fact (∀ r : RatFunc k, r ^ 2 ≠ tt k + tt k * r) := ⟨fact_irr⟩
  refine ⟨KK k, inferInstance, inferInstance, inferInstance, inferInstance, (tt k)⁻¹,
    ⟨0, (tt k)⁻¹⟩, QuadraticAlgebra.finrank_eq_two _ _, ?_, ?_, X, Ideal.span {(zO : OO k)},
    Polynomial.irreducible_X, P_prime, ⟨⟨zO, rfl⟩⟩, P_under, ram⟩
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have h : (⟨a, b⟩ : KK k) = algebraMap (RatFunc k) (KK k) a +
        algebraMap (RatFunc k) (KK k) (b * tt k) * ⟨0, (tt k)⁻¹⟩ := by
      ext
      · simp
      · simp [tt_ne]
    rw [h]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))
  · ext
    · simp [pow_two, tt_ne]
    · simp [pow_two, tt_ne]
      linear_combination (tt k)⁻¹ * two_zero (k := k)
