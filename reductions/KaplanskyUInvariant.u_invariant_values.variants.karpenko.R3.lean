import FormalConjectures.Paper.KaplanskyUInvariant
import Mathlib

/-!
# Reduction R3 of Karpenko's Theorem on Values of the u-Invariant

This reduction eliminates all infinite field towers, Cantor dovetailing, direct limits, and
`IsUInvariant` assertions from the hypotheses, reducing Karpenko's theorem (every positive
integer `n` with `2 ^ r ≠ n + 1` and `2 ^ r ≠ n + 3` is the u-invariant of a field of
characteristic not `2`) to three standalone finite-stage algebraic and algebraic-geometric inputs:

1. `H1` (Merkurjev 1991 multi-quaternion division algebra seed, `r ≥ 1`): existence of a
   countable field `K` of characteristic not `2` carrying a finite-dimensional division `K`-algebra
   `D` of dimension `4 ^ r` equipped with `2 * r + 1` pairwise anticommuting elements `g_i` whose
   squares are nonzero scalars `c_i : K`.
2. `H2` (Merkurjev 1991 division-algebra preservation over an odd-dimensional affine quadric
   function field, `r ≥ 1`): for any finite-dimensional division `K`-algebra `A` with
   `finrank K A < 2 ^ (2 * r + 2)` and any anisotropic diagonal `(2 * r + 3)`-form `b` over `K`,
   `Q ⊗[K] A` has no zero divisors over the explicit affine quadric function field
   `Q = QuadraticAlgebra (FractionRing (MvPolynomial (Fin (2 * r + 1)) K)) δ(b) 0`.
3. `H3` (Karpenko 2026, Proposition 3.1 + Theorem 7.2, finite quadric-tower anisotropy for
   admissible odd dimensions `n = m + 2 ≥ 9`): for every odd `m ≥ 7` with `m + 3` and `m + 5`
   not powers of `2`, along any finite sequence of field extensions starting from
   `ℚ(X_0, ..., X_{m+1})` in which each step is either an isomorphism or isomorphic over the
   current stage to the explicit affine quadric function field of an anisotropic diagonal
   `(m + 3)`-form, the generic diagonal `(m + 2)`-form `⟨X_0, ..., X_{m+1}⟩` remains anisotropic.

In `main` and its supporting lemmas, this file proves completely from scratch:
- exclusion of `n ∈ {0, 1, 3, 5, 7}` from `h₁` and `h₃`;
- `IsUInvariant 2` unconditionally over `ZMod 3`;
- eigencharacter linear independence (`independent_of_profiles`, `independent_frame`),
  anticommuting-frame diagonal anisotropy (`frame_anisotropic`), and scalar-extension persistence
  (`frame_diagonal_over`);
- polynomial non-squareness (`poly_not_sq_of_quad`), general-dimension affine quadric radicand
  non-squareness (`quadric_radicand_not_sq_gen`, giving `Field Q` and `NeZero (2 : Q)`),
  explicit nonzero isotropic points (`quadric_isotropic_point_gen`), and countability of
  multivariate polynomial rings, fraction fields, and quadratic algebras;
- a unified general-dimension Cantor-dovetailing explicit-quadric tower
  (`exists_scheduled_quadric_tower`) and colimit field wrapper (`exists_direct_limit_of_steps`);
- base-change division-algebra induction for even dimensions `2 * r + 2 ≥ 4` (`even_branch_of_H1_H2`),
  finite-prefix quadric-tower verification for admissible odd dimensions `m + 2 ≥ 9`
  (`odd_branch_of_H3`), and orthogonal-diagonalization / coordinate-restriction assembly of
  `IsGreatest (anisotropicDims F) d` (`isGreatest_anisotropicDims_of_forms`).
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3

open KaplanskyUInvariant QuadraticForm
open scoped BigOperators TensorProduct

def H1 : Prop :=
  ∀ (r : ℕ), 0 < r →
    ∃ (K : Type) (_ : Field K) (_ : NeZero (2 : K)) (_ : Countable K)
      (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
      (_ : FiniteDimensional K D) (_ : NoZeroDivisors D)
      (c : Fin (2 * r + 1) → K) (g : Fin (2 * r + 1) → D),
      Module.finrank K D = 4 ^ r ∧
      (∀ i : Fin (2 * r + 1), c i ≠ 0) ∧
      (∀ i : Fin (2 * r + 1), g i ^ 2 = algebraMap K D (c i)) ∧
      (∀ i j : Fin (2 * r + 1), i ≠ j → g i * g j = - (g j * g i))

def H2 : Prop :=
  ∀ (r : ℕ), 0 < r →
    ∀ (K A : Type) [Field K] [NeZero (2 : K)] [Ring A] [Nontrivial A]
      [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A],
      Module.finrank K A < 2 ^ (2 * r + 2) →
      ∀ (b : Fin (2 * r + 3) → K),
        (∀ y : Fin (2 * r + 3) → K, (∑ j : Fin (2 * r + 3), b j * y j ^ 2) = 0 → y = 0) →
        let R := MvPolynomial (Fin (2 * r + 1)) K
        let L := FractionRing R
        let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (2 * r + 1)))))⁻¹ *
          (algebraMap K L (b (Fin.last (2 * r + 2))) +
            ∑ k : Fin (2 * r + 1), algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        NoZeroDivisors (Q ⊗[K] A)

def H3 : Prop :=
  ∀ (m : ℕ), Odd m → 7 ≤ m →
    (∀ r : ℕ, 2 ^ r ≠ m + 3) → (∀ r : ℕ, 2 ^ r ≠ m + 5) →
    ∀ (s : ℕ) (K : Fin (s + 1) → Type) [∀ i : Fin (s + 1), Field (K i)]
      (e₀ : FractionRing (MvPolynomial (Fin (m + 2)) ℚ) ≃+* K 0)
      (f : ∀ t : Fin s, K t.castSucc →+* K t.succ)
      (a : ∀ i : Fin (s + 1), Fin (m + 2) → K i),
      (∀ j : Fin (m + 2),
        a 0 j = e₀ (algebraMap (MvPolynomial (Fin (m + 2)) ℚ)
          (FractionRing (MvPolynomial (Fin (m + 2)) ℚ)) (MvPolynomial.X j))) →
      (∀ (t : Fin s) (j : Fin (m + 2)), a t.succ j = f t (a t.castSucc j)) →
      (∀ t : Fin s,
        Function.Bijective (f t) ∨
        ∃ (b : Fin (m + 3) → K t.castSucc),
          (∀ y : Fin (m + 3) → K t.castSucc,
            (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (m + 1)) (K t.castSucc)
          let L := FractionRing R
          let δ : L := - (algebraMap (K t.castSucc) L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
            (algebraMap (K t.castSucc) L (b (Fin.last (m + 2))) +
              ∑ k : Fin (m + 1), algebraMap (K t.castSucc) L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K t.succ ≃+* Q,
            ∀ x : K t.castSucc, e (f t x) = algebraMap (K t.castSucc) Q x) →
      ∀ x : Fin (m + 2) → K (Fin.last s),
        (∑ j : Fin (m + 2), a (Fin.last s) j * x j ^ 2) = 0 → x = 0

lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

lemma countable_quadraticAlgebra (L : Type*) [CommRing L] [Countable L] (a b : L) :
    Countable (QuadraticAlgebra L a b) := by
  have hinj : Function.Injective (fun x : QuadraticAlgebra L a b => (x.re, x.im)) := by
    intro x y h
    ext
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  exact hinj.countable

lemma anisotropic_coeff_ne_zero {d : ℕ} {K : Type*} [Field K] (b : Fin d → K)
    (hb : ∀ y : Fin d → K, (∑ j : Fin d, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin d, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e0 : Fin d → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin d, b j * (e0 j) ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e0, hj₀]
    · intro j _ hne
      simp [e0, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 := congrFun (hb e0 hsum) j₀
  simp [e0] at h0

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq_gen (m : ℕ) {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin (m + 3) → K) (hb : ∀ j : Fin (m + 3), b j ≠ 0) :
    let R := MvPolynomial (Fin (m + 1)) K
    let L := FractionRing R
    let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K L (b (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin (m + 1)) K
  set L := FractionRing R
  let idx1 : Fin (m + 3) := Fin.castSucc (Fin.last (m + 1))
  let idx2 : Fin (m + 3) := Fin.last (m + 2)
  intro r hr
  rw [zero_mul, add_zero, ← map_inv₀] at hr
  let P : R := MvPolynomial.C (- (b idx1)⁻¹ * b idx2) +
    ∑ k : Fin (m + 1), MvPolynomial.C (- (b idx1)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b idx1)⁻¹ *
      (algebraMap K L (b idx2) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let Rm := MvPolynomial (Fin m) K
  let Em := FractionRing Rm
  have _ : NeZero (2 : Em) := NeZero.nat_of_injective (n := 2) (algebraMap K Em).injective
  let φ : R →+* Polynomial Em :=
    (Polynomial.mapRingHom (algebraMap Rm Em)).comp (MvPolynomial.finSuccEquiv K m).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective Rm Em)).comp
      (MvPolynomial.finSuccEquiv K m).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let Pm : Rm := MvPolynomial.C (- (b idx1)⁻¹ * b idx2) +
    ∑ i : Fin m, MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hPm_ne : Pm ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin m → K)) h0
    simp only [Pm, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb idx1))) (hb idx2) hev
  let u : Em := algebraMap Rm Em Pm
  let v : Em := algebraMap K Em (- (b idx1)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hPm_ne (IsFractionRing.injective Rm Em (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb idx1))) (hb 0)
      ((algebraMap K Em).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K m) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K m).commutes c
  have hzero_idx : ((0 : Fin (m + 1)).castSucc.castSucc : Fin (m + 3)) = 0 := rfl
  have hfin : (MvPolynomial.finSuccEquiv K m) P =
      Polynomial.C Pm + Polynomial.C (MvPolynomial.C (- (b idx1)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b idx1)⁻¹ * b idx2) +
        (MvPolynomial.C (- (b idx1)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin m, MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b idx1)⁻¹ * b idx2),
      _root_.map_mul (MvPolynomial.finSuccEquiv K m)
        (MvPolynomial.C (- (b idx1)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2),
      map_pow, hfin_C (- (b idx1)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum_m : (MvPolynomial.finSuccEquiv K m)
          (∑ i : Fin m, MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin m,
          MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum_m]
    dsimp [Pm]
    rw [Polynomial.C_add]
    ring
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap Rm Em) ((MvPolynomial.finSuccEquiv K m) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

lemma quadric_isotropic_point_gen (m : ℕ) {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin (m + 3) → K) (hb : ∀ j : Fin (m + 3), b j ≠ 0) :
    let R := MvPolynomial (Fin (m + 1)) K
    let L := FractionRing R
    let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K L (b (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ y : Fin (m + 3) → Q, y ≠ 0 ∧ (∑ j : Fin (m + 3), algebraMap K Q (b j) * y j ^ 2) = 0 := by
  dsimp only
  set R := MvPolynomial (Fin (m + 1)) K
  set L := FractionRing R
  let idx1 : Fin (m + 3) := Fin.castSucc (Fin.last (m + 1))
  let idx2 : Fin (m + 3) := Fin.last (m + 2)
  set δ : L := - (algebraMap K L (b idx1))⁻¹ *
      (algebraMap K L (b idx2) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  let y : Fin (m + 3) → Q := fun j =>
    if hm : j.val < m + 1 then
      algebraMap L Q (algebraMap R L (MvPolynomial.X ⟨j.val, hm⟩))
    else if j.val = m + 1 then
      QuadraticAlgebra.omega
    else
      1
  have hy1 : y idx1 = QuadraticAlgebra.omega := by
    dsimp [y, idx1]
    rw [dif_neg (Nat.lt_irrefl (m + 1)), if_pos rfl]
  have hy2 : y idx2 = 1 := by
    dsimp [y, idx2]
    rw [dif_neg (by omega), if_neg (by omega)]
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    exact one_ne_zero (hy2.symm.trans (congrFun hy0 idx2))
  · have hsum_split : (∑ j : Fin (m + 3), algebraMap K Q (b j) * y j ^ 2) =
        (∑ k : Fin (m + 1), algebraMap K Q (b k.castSucc.castSucc) * y k.castSucc.castSucc ^ 2) +
          algebraMap K Q (b idx1) * y idx1 ^ 2 + algebraMap K Q (b idx2) * y idx2 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [hsum_split]
    have hyk : ∀ k : Fin (m + 1), y k.castSucc.castSucc =
        algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := by
      intro k
      dsimp [y]
      rw [if_pos k.isLt]
    have homega_sq : (QuadraticAlgebra.omega : Q) ^ 2 = algebraMap L Q δ := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δ) (b := (0 : L)))
    have halg : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun _ => rfl
    simp only [hy1, hy2, hyk, homega_sq, one_pow, mul_one, halg]
    have hpull :
        (∑ k : Fin (m + 1), algebraMap L Q (algebraMap K L (b k.castSucc.castSucc)) *
            algebraMap L Q (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap L Q (algebraMap K L (b idx1)) * algebraMap L Q δ +
          algebraMap L Q (algebraMap K L (b idx2)) =
        algebraMap L Q
          ((∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            algebraMap K L (b idx1) * δ + algebraMap K L (b idx2)) := by
      simp only [map_add, map_sum, map_mul, map_pow]
    rw [hpull]
    have hb1_ne : algebraMap K L (b idx1) ≠ 0 :=
      fun h => hb idx1 ((algebraMap K L).injective (h.trans (map_zero _).symm))
    have hinner :
        (∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap K L (b idx1) * δ + algebraMap K L (b idx2) = 0 := by
      dsimp [δ]
      have hmul : algebraMap K L (b idx1) * (- (algebraMap K L (b idx1))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb1_ne]
      linear_combination
        ((algebraMap K L (b idx2) +
          ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)) * hmul
    rw [hinner, map_zero]

lemma independent_of_profiles {K A I J : Type*} [Field K] [AddCommGroup A] [Module K A]
    (v : I → A) (nz : ∀ i, v i ≠ 0) (T : J → A →ₗ[K] A) (χ : I → J → K)
    (eig : ∀ i j, T j (v i) = χ i j • v i)
    (sep : ∀ {i i'}, i ≠ i' → ∃ j, χ i j ≠ χ i' j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c zero i hi
    by_cases possible : ∃ b ∈ S, b ≠ i
    · obtain ⟨b, hb, ne⟩ := possible
      obtain ⟨j, dist⟩ := sep ne.symm
      let U : A →ₗ[K] A := T j - χ b j • LinearMap.id
      have action (a : I) : U (v a) = (χ a j - χ b j) • v a := by
        simp [U, eig, sub_smul]
      have rel := congrArg U zero
      simp only [map_sum, map_smul, action, smul_smul, map_zero] at rel
      have erased : ∑ a ∈ S.erase b, (c a * (χ a j - χ b j)) • v a = 0 := by
        rwa [← Finset.sum_erase_add _ _ hb, sub_self, mul_zero, zero_smul, add_zero] at rel
      exact (mul_eq_zero.mp (ih (S.erase b) (Finset.erase_ssubset hb) _ erased i
        (Finset.mem_erase.mpr ⟨ne.symm, hi⟩))).resolve_right (sub_ne_zero.mpr dist)
    · have single : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun b hb => by by_contra bad; exact possible ⟨b, hb, bad⟩⟩
      rw [single, Finset.sum_singleton] at zero
      exact (smul_eq_zero.mp zero).resolve_right (nz i)

lemma independent_frame {K A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [NeZero (2 : K)] {m : ℕ} (two : 2 ≤ m) (g : Fin m → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * (g j : A) = - ((g j : A) * (g i : A))) :
    LinearIndependent K (Fin.cons (1 : A) (fun i => (g i : A))) := by
  classical
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr two
  let T (k : Fin m) : A →ₗ[K] A :=
    { toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
      map_add' := fun _ _ => by simp [mul_add, add_mul]
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let χ (i : Fin (m + 1)) (k : Fin m) : K :=
    Fin.cases 1 (fun j => if j = k then 1 else -1) i
  have diff : (-1 : K) ≠ 1 := by
    intro bad
    exact NeZero.ne (2 : K) (by linear_combination -bad)
  refine independent_of_profiles _ ?_ T χ ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact one_ne_zero
    · exact (g j).ne_zero
  · intro i k
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [T, χ]
    · by_cases eq : j = k
      · subst j
        simp [T, χ, mul_assoc]
      · change (g k : A) * (g j : A) * ((g k)⁻¹ : Aˣ) = _
        rw [anti k j (Ne.symm eq)]
        simp [χ, eq, neg_mul, mul_assoc]
  · intro i j ne
    revert ne
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b _ => ?_) j
      · simp
      · obtain ⟨k, hk⟩ := exists_ne b
        exact ⟨k, by simpa [χ, hk.symm] using diff.symm⟩
    · refine Fin.cases ?_ (fun b ne => ?_) j
      · intro _
        obtain ⟨k, hk⟩ := exists_ne a
        exact ⟨k, by simpa [χ, hk.symm] using diff⟩
      · have ab : a ≠ b := fun h => ne (congrArg Fin.succ h)
        exact ⟨a, by simpa [χ, ab.symm] using diff.symm⟩

lemma frame_sum_square {ι A : Type*} [Ring A] (f : ι → A)
    (anti : ∀ i j, i ≠ j → f i * f j = - (f j * f i)) (S : Finset ι) :
    (∑ i ∈ S, f i) ^ 2 = ∑ i ∈ S, (f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s outside ih =>
    rw [Finset.sum_insert outside, Finset.sum_insert outside, pow_two, add_mul, mul_add, mul_add]
    have cross : f i * (∑ j ∈ s, f j) = - ((∑ j ∈ s, f j) * f i) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j hj => anti i j (fun eq => outside (eq ▸ hj)))
    rw [cross, ← pow_two, ← pow_two, ih]
    abel

lemma frame_anisotropic {K A : Type*} [Field K] [Ring A] [Nontrivial A] [NoZeroDivisors A]
    [Algebra K A] [NeZero (2 : K)] {m : ℕ} (two : 2 ≤ m) (c : Fin m → K)
    (nz : ∀ i, c i ≠ 0) (g : Fin m → A)
    (hsq : ∀ i, g i ^ 2 = algebraMap K A (c i))
    (anti : ∀ i j, i ≠ j → g i * g j = - (g j * g i))
    (x : K) (v : Fin m → K) (eq : x ^ 2 = ∑ i, c i * (v i) ^ 2) :
    x = 0 ∧ v = 0 := by
  classical
  have units (i : Fin m) : IsUnit (g i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [hsq]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map _
  let V : Fin (m + 1) → A := Fin.cons (1 : A) g
  have ind : LinearIndependent K V := by
    simpa only [IsUnit.unit_spec, V] using independent_frame (K := K) two
      (fun i => (units i).unit) (by simpa only [IsUnit.unit_spec] using anti)
  let z := ∑ i, v i • g i
  have square : z ^ 2 = algebraMap K A (x ^ 2) := by
    rw [eq, map_sum]
    apply (frame_sum_square (fun i => v i • g i) ?_ Finset.univ).trans
    · apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, (show Commute (algebraMap K A (v i)) (g i)
        from Algebra.commutes _ _).mul_pow, hsq, mul_comm (c i), map_mul, map_pow]
    · intro i j ne
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, anti i j ne, mul_comm (v i)]
  have commute := Algebra.commutes (R := K) (A := A) x z
  have zero : (algebraMap K A x - z) * (algebraMap K A x + z) = 0 := by
    rw [sub_mul, mul_add, mul_add, ← pow_two, ← pow_two, square, map_pow, commute]
    abel
  have no_relation (s : K) (e : s • (1 : A) + z = 0) : s = 0 ∧ v = 0 := by
    let coeff : Fin (m + 1) → K := Fin.cons s v
    have zz : ∑ i, coeff i • V i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [coeff, V, z] using e
    have zeroes := Fintype.linearIndependent_iff.mp ind coeff zz
    exact ⟨zeroes 0, funext fun i => zeroes i.succ⟩
  rcases eq_zero_or_eq_zero_of_mul_eq_zero zero with h | h
  · have e : (-x) • (1 : A) + z = 0 := by
      simpa [Algebra.smul_def, neg_add_rev, sub_eq_add_neg, add_comm] using congrArg Neg.neg h
    obtain ⟨ne, y⟩ := no_relation (-x) e
    exact ⟨neg_eq_zero.mp ne, y⟩
  · exact no_relation x (by simpa [Algebra.smul_def] using h)

lemma frame_diagonal_over {K A L : Type*} [Field K] [Ring A] [Algebra K A] [Field L]
    [Algebra K L] [NeZero (2 : L)] [Nontrivial (L ⊗[K] A)] [NoZeroDivisors (L ⊗[K] A)]
    {m : ℕ} (two : 2 ≤ m) (c : Fin m → K) (nonzero : ∀ i, c i ≠ 0)
    (g : Fin m → A) (hsq : ∀ i, g i ^ 2 = algebraMap K A (c i))
    (anti : ∀ i j, i ≠ j → g i * g j = - (g j * g i))
    (v : Fin (m + 1) → L)
    (h : ∑ i, algebraMap K L (Fin.cons (α := fun _ => K) 1 (fun j => - (c j)) i) * v i ^ 2 = 0) :
    v = 0 := by
  let gL : Fin m → L ⊗[K] A := fun i => (1 : L) ⊗ₜ[K] g i
  have hsqL : ∀ i, gL i ^ 2 = algebraMap L (L ⊗[K] A) (algebraMap K L (c i)) := by
    intro i
    rw [sq]
    change ((1 : L) ⊗ₜ[K] g i) * ((1 : L) ⊗ₜ[K] g i) = (algebraMap K L (c i)) ⊗ₜ[K] (1 : A)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← sq, hsq i, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  have antiL : ∀ i j, i ≠ j → gL i * gL j = - (gL j * gL i) := by
    intro i j hij
    change ((1 : L) ⊗ₜ[K] g i) * ((1 : L) ⊗ₜ[K] g j) =
      - (((1 : L) ⊗ₜ[K] g j) * ((1 : L) ⊗ₜ[K] g i))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      anti i j hij, TensorProduct.tmul_neg]
  rw [Fin.sum_univ_succ, Fin.cons_zero, map_one, one_mul] at h
  simp only [Fin.cons_succ, map_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  obtain ⟨v0, vs⟩ := frame_anisotropic two (fun i => algebraMap K L (c i))
    (fun i => (map_ne_zero (algebraMap K L)).mpr (nonzero i)) gL hsqL antiL _ _ (sub_eq_zero.mp h)
  funext i
  exact Fin.cases v0 (fun j => congrFun vs j) i

lemma not_mem_anisotropicDims_of_ge {F : Type} [Field F] [NeZero (2 : F)] {k n : ℕ}
    (split : ∀ w : Fin k → F, ∃ v : Fin k → F, v ≠ 0 ∧ (∑ i, w i * v i ^ 2) = 0)
    (hn : k ≤ n) : n ∉ anisotropicDims F := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  rintro hmem
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmem
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hW : (QuadraticMap.weightedSumSquares F w).Anisotropic := by
    intro v hv
    have h0 : Q (e.symm v) = 0 := by
      rw [← e.map_app (e.symm v)]
      simpa using hv
    simpa using hQ _ h0
  have hm : Module.finrank F (Fin (k + s) → F) = k + s := by simp
  generalize Module.finrank F (Fin (k + s) → F) = N at w hW hm
  subst N
  obtain ⟨v, hne, hz⟩ := split (fun i => w (i.castAdd s))
  let u : Fin (k + s) → F := Fin.append v (fun _ : Fin s => 0)
  have hu : QuadraticMap.weightedSumSquares F w u = 0 := by
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Fin.sum_univ_add,
      u, Fin.append_left, Fin.append_right, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, ← _root_.sq] using hz
  have zero := hW u hu
  apply hne
  funext i
  simpa [u] using congr_fun zero (i.castAdd s)

lemma isGreatest_anisotropicDims_of_forms {d : ℕ} (F : Type) [Field F] [NeZero (2 : F)]
    (a : Fin d → F)
    (ha : ∀ x : Fin d → F, (∑ i : Fin d, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin (d + 1) → F, ∃ y : Fin (d + 1) → F, y ≠ 0 ∧ (∑ j : Fin (d + 1), b j * y j ^ 2) = 0) :
    IsGreatest (anisotropicDims F) d := by
  refine ⟨?_, ?_⟩
  · refine mem_anisotropicDims_iff.mpr ⟨QuadraticMap.weightedSumSquares F a, ?_⟩
    intro x hx
    exact ha x (by simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, ← _root_.sq] using hx)
  · intro s hs
    by_contra hlt
    exact not_mem_anisotropicDims_of_ge hb (by omega : d + 1 ≤ s) hs

lemma isUInvariant_two : IsUInvariant 2 := by
  let _ : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have ha : ∀ x : Fin 2 → ZMod 3, (∑ i : Fin 2, (1 : ZMod 3) * x i ^ 2) = 0 → x = 0 := by
    decide
  have hb : ∀ b : Fin 3 → ZMod 3, ∃ y : Fin 3 → ZMod 3,
      y ≠ 0 ∧ (∑ j : Fin 3, b j * y j ^ 2) = 0 := by
    decide
  exact ⟨ZMod 3, inferInstance, inferInstance,
    isGreatest_anisotropicDims_of_forms (ZMod 3) (fun _ => 1) ha hb⟩

lemma exists_trans_maps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n,
      (∀ (m : ℕ) (x : K m), trans m m le_rfl x = x) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (x : K m),
        trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x)) ∧
      (∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
        trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x) := by
  let trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n := fun m =>
    Nat.rec
      (fun h => by
        have hm : m = 0 := Nat.eq_zero_of_le_zero h
        subst hm
        exact RingHom.id (K 0))
      (fun n ih h =>
        if hlt : m ≤ n then (step n).comp (ih hlt)
        else by
          have hm : m = n + 1 := by omega
          subst hm
          exact RingHom.id (K (n + 1)))
  have trans_self : ∀ (m : ℕ) (x : K m), trans m m le_rfl x = x := by
    intro m x
    cases m with
    | zero => rfl
    | succ n =>
      dsimp only [trans]
      split_ifs with hlt
      · exact absurd hlt (Nat.not_succ_le_self n)
      · rfl
  have trans_succ : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x) := by
    intro m n h x
    dsimp only [trans]
    split_ifs
    rfl
  have trans_comp : ∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
      trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x := by
    intro l m n
    induction n with
    | zero =>
      intro h₁ h₂ x
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
      rfl
    | succ n ih =>
      intro h₁ h₂ x
      by_cases hmn : m ≤ n
      · have hln : l ≤ n := le_trans h₁ hmn
        rw [trans_succ hmn, trans_succ hln, ih h₁ hmn x]
      · have hm : m = n + 1 := by omega
        subst hm
        exact trans_self (n + 1) (trans l (n + 1) h₁ x)
  exact ⟨trans, trans_self, trans_succ, trans_comp⟩

lemma exists_direct_limit_of_steps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ (F : Type) (_ : Field F) (emb : ∀ n, K n →+* F),
      (∀ n (x : K n), emb (n + 1) (step n x) = emb n x) ∧
      (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N), ∀ i : Fin d, v i = emb N (w i)) := by
  obtain ⟨trans, trans_self, trans_succ, trans_comp⟩ := exists_trans_maps K step
  let _ : DirectedSystem K (fun i j h => trans i j h) :=
    { map_self := fun i x => trans_self i x
      map_map := fun i j k hij hjk x => trans_comp hij hjk x }
  let F : Type := DirectLimit K trans
  let emb : ∀ n, K n →+* F := fun n => DirectLimit.Ring.of K trans n
  refine ⟨F, inferInstance, emb, ?_, ?_⟩
  · intro n x
    have h1 : emb (n + 1) (trans n (n + 1) (Nat.le_succ n) x) = emb n x :=
      DirectLimit.Ring.of_f (G := K) (f := trans) (Nat.le_succ n) x
    rwa [trans_succ le_rfl x, trans_self n x] at h1
  · intro d v
    choose j w hw using fun r : Fin d => DirectLimit.exists_eq_mk trans (v r)
    let N : ℕ := Finset.univ.sup j
    refine ⟨N, fun r => trans (j r) N (Finset.le_sup (Finset.mem_univ r)) (w r), ?_⟩
    intro r
    symm
    change DirectLimit.Ring.of K trans N _ = v r
    rw [DirectLimit.Ring.of_f]
    exact (hw r).symm

lemma exists_scheduled_quadric_tower (m : ℕ) (K₀ : Type) [Field K₀] [NeZero (2 : K₀)]
    [Countable K₀] :
    ∃ (K : ℕ → Type) (_ : ∀ t, Field (K t))
      (_ : K₀ ≃+* K 0)
      (step : ∀ t, K t →+* K (t + 1)),
      (∀ t : ℕ,
        Function.Bijective (step t) ∨
        ∃ (b : Fin (m + 3) → K t),
          (∀ y : Fin (m + 3) → K t, (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (m + 1)) (K t)
          let L := FractionRing R
          let δ : L := - (algebraMap (K t) L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
            (algebraMap (K t) L (b (Fin.last (m + 2))) +
              ∑ k : Fin (m + 1), algebraMap (K t) L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K (t + 1) ≃+* Q,
            ∀ x : K t, e (step t x) = algebraMap (K t) Q x) ∧
      (∀ (F : Type) [Field F] (emb : ∀ t, K t →+* F),
        (∀ t (x : K t), emb (t + 1) (step t x) = emb t x) →
        (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N), ∀ i : Fin d, v i = emb N (w i)) →
        ∀ w : Fin (m + 3) → F, ∃ y : Fin (m + 3) → F,
          y ≠ 0 ∧ (∑ j : Fin (m + 3), w j * y j ^ 2) = 0) := by
  classical
  let StageInv : ∀ (Kt : Type) [Field Kt], Prop := fun Kt _ => NeZero (2 : Kt) ∧ Countable Kt
  let StepOk : ∀ (Kt Kt' : Type) [Field Kt] [Field Kt'], (Kt →+* Kt') → Prop :=
    fun Kt Kt' _ _ f =>
      Function.Bijective f ∨
      ∃ (b : Fin (m + 3) → Kt),
        (∀ y : Fin (m + 3) → Kt, (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0) ∧
        let R := MvPolynomial (Fin (m + 1)) Kt
        let L := FractionRing R
        let δ : L := - (algebraMap Kt L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
          (algebraMap Kt L (b (Fin.last (m + 2))) +
            ∑ k : Fin (m + 1), algebraMap Kt L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        ∃ e : Kt' ≃+* Q, ∀ x : Kt, e (f x) = algebraMap Kt Q x
  let StepKill : ∀ (Kt Kt' : Type) [Field Kt] [Field Kt'],
      (Kt →+* Kt') → (Fin (m + 3) → Kt) → Prop :=
    fun Kt Kt' _ _ f b =>
      ∃ y : Fin (m + 3) → Kt', y ≠ 0 ∧ (∑ j : Fin (m + 3), f (b j) * y j ^ 2) = 0
  let StepHom : ∀ (Kt Kt' : Type) [Field Kt] [Field Kt'], Type :=
    fun Kt Kt' _ _ => Kt →+* Kt'
  let Stage : Type 1 :=
    Σ (Kt : Type) (hF : Field Kt), PLift (@StageInv Kt hF) × (ℕ → ℕ → (Fin (m + 3) → Kt))
  have hex_enum : ∀ (Kt : Type) [Field Kt] [Countable Kt],
      ∃ e : ℕ → (Fin (m + 3) → Kt), Function.Surjective e := by
    intro Kt _ _
    have : Nonempty (Fin (m + 3) → Kt) := ⟨0⟩
    exact exists_surjective_nat (Fin (m + 3) → Kt)
  let enum₀ : ℕ → (Fin (m + 3) → K₀) := Classical.choose (hex_enum K₀)
  have henum₀ : Function.Surjective enum₀ := Classical.choose_spec (hex_enum K₀)
  let base : Stage := ⟨K₀, inferInstance, ⟨⟨inferInstance, inferInstance⟩⟩, fun _ j => enum₀ j⟩
  have hadv : ∀ (t : ℕ) (st : Stage),
      ∃ (st' : Stage) (f : @StepHom st.1 st'.1 st.2.1 st'.2.1),
        @StepOk st.1 st'.1 st.2.1 st'.2.1 f ∧
        @StepKill st.1 st'.1 st.2.1 st'.2.1 f (st.2.2.2 (Nat.unpair t).1 (Nat.unpair t).2) ∧
        Function.Surjective (st'.2.2.2 (t + 1)) ∧
        (∀ r idx j, r ≠ t + 1 → st'.2.2.2 r idx j =
          @DFunLike.coe (@StepHom st.1 st'.1 st.2.1 st'.2.1) st.1 (fun _ => st'.1) _ f (st.2.2.2 r idx j)) := by
    intro t ⟨Kt, hF, ⟨⟨h2, hC⟩⟩, S⟩
    let _ : Field Kt := hF
    have _ : NeZero (2 : Kt) := h2
    have _ : Countable Kt := hC
    let b : Fin (m + 3) → Kt := S (Nat.unpair t).1 (Nat.unpair t).2
    by_cases hb_an : ∀ y : Fin (m + 3) → Kt, (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0
    · have hb_nz : ∀ j : Fin (m + 3), b j ≠ 0 := anisotropic_coeff_ne_zero b hb_an
      let R := MvPolynomial (Fin (m + 1)) Kt
      let L := FractionRing R
      let δ : L := - (algebraMap Kt L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
        (algebraMap Kt L (b (Fin.last (m + 2))) +
          ∑ k : Fin (m + 1), algebraMap Kt L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      have _ : Countable R := countable_mvPolynomial_fin (m + 1) Kt
      have _ : Countable L := countable_fractionRing R
      have hCQ : Countable Q := countable_quadraticAlgebra L δ 0
      have _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨quadric_radicand_not_sq_gen m b hb_nz⟩
      let hFQ : Field Q := inferInstance
      let f : Kt →+* Q := algebraMap Kt Q
      have h2Q : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) f.injective
      obtain ⟨e', he'⟩ := hex_enum Q
      let S' : ℕ → ℕ → (Fin (m + 3) → Q) := fun r idx =>
        if r = t + 1 then e' idx else fun j => f (S r idx j)
      let st' : Stage := ⟨Q, hFQ, ⟨⟨h2Q, hCQ⟩⟩, S'⟩
      refine ⟨st', f, Or.inr ⟨b, hb_an, RingEquiv.refl Q, fun _ => rfl⟩,
        quadric_isotropic_point_gen m b hb_nz, ?_, ?_⟩
      · intro w
        obtain ⟨idx, hidx⟩ := he' w
        exact ⟨idx, by change S' (t + 1) idx = w; simp [S', hidx]⟩
      · intro r idx j hr
        change S' r idx j = f (S r idx j)
        simp [S', hr]
    · push Not at hb_an
      obtain ⟨y, hy_eq, hy_ne⟩ := hb_an
      obtain ⟨e', he'⟩ := hex_enum Kt
      let S' : ℕ → ℕ → (Fin (m + 3) → Kt) := fun r idx =>
        if r = t + 1 then e' idx else S r idx
      let st' : Stage := ⟨Kt, hF, ⟨⟨h2, hC⟩⟩, S'⟩
      refine ⟨st', RingHom.id Kt, Or.inl Function.bijective_id, ⟨y, hy_ne, hy_eq⟩, ?_, ?_⟩
      · intro w
        obtain ⟨idx, hidx⟩ := he' w
        exact ⟨idx, by change S' (t + 1) idx = w; simp [S', hidx]⟩
      · intro r idx j hr
        change S' r idx j = S r idx j
        simp [S', hr]
  let Equiv0 : ∀ (Kt : Type) [Field Kt], Type := fun Kt _ => K₀ ≃+* Kt
  have htower_ex : ∃ (tower : ℕ → Stage),
      Nonempty (@Equiv0 (tower 0).1 (tower 0).2.1) ∧
      Function.Surjective ((tower 0).2.2.2 0) ∧
      ∀ t : ℕ,
        ∃ (f : @StepHom (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1),
          @StepOk (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1 f ∧
          @StepKill (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1 f
            ((tower t).2.2.2 (Nat.unpair t).1 (Nat.unpair t).2) ∧
          Function.Surjective ((tower (t + 1)).2.2.2 (t + 1)) ∧
          (∀ r idx j, r ≠ t + 1 → (tower (t + 1)).2.2.2 r idx j =
            @DFunLike.coe (@StepHom (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1)
              (tower t).1 (fun _ => (tower (t + 1)).1) _ f ((tower t).2.2.2 r idx j)) :=
    ⟨Nat.rec base fun t st => Classical.choose (hadv t st), ⟨RingEquiv.refl K₀⟩, henum₀,
      fun t => Classical.choose_spec (hadv t _)⟩
  obtain ⟨tower, ⟨e₀⟩, hsurj0, hstep_ex⟩ := htower_ex
  let K : ℕ → Type := fun t => (tower t).1
  let hFK : ∀ t, Field (K t) := fun t => (tower t).2.1
  let _ : ∀ t, Field (K t) := hFK
  let step : ∀ t, K t →+* K (t + 1) := fun t => Classical.choose (hstep_ex t)
  have hstep_kill : ∀ t, ∃ y : Fin (m + 3) → K (t + 1), y ≠ 0 ∧
      (∑ j : Fin (m + 3), step t ((tower t).2.2.2 (Nat.unpair t).1 (Nat.unpair t).2 j) * y j ^ 2) = 0 :=
    fun t => (Classical.choose_spec (hstep_ex t)).2.1
  have hstep_surj : ∀ r : ℕ, Function.Surjective ((tower r).2.2.2 r) := by
    intro r
    cases r with
    | zero => exact hsurj0
    | succ t => exact (Classical.choose_spec (hstep_ex t)).2.2.1
  have hstep_S : ∀ t r idx j, r ≠ t + 1 →
      (tower (t + 1)).2.2.2 r idx j = step t ((tower t).2.2.2 r idx j) :=
    fun t => (Classical.choose_spec (hstep_ex t)).2.2.2
  refine ⟨K, hFK, e₀, step, fun t => (Classical.choose_spec (hstep_ex t)).1, ?_⟩
  intro F _ emb hemb_step hlift w
  have hemb_S : ∀ {r t : ℕ} (h : r ≤ t) (idx : ℕ) (j : Fin (m + 3)),
      emb t ((tower t).2.2.2 r idx j) = emb r ((tower r).2.2.2 r idx j) := by
    intro r t
    induction t with
    | zero =>
      intro h idx j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      rfl
    | succ t ih =>
      intro h idx j
      by_cases hrt : r ≤ t
      · have hne : r ≠ t + 1 := by omega
        rw [hstep_S t r idx j hne, hemb_step t, ih hrt idx j]
      · have hr : r = t + 1 := by omega
        subst hr
        rfl
  obtain ⟨r, wr, hwr⟩ := hlift (m + 3) w
  obtain ⟨idx, hidx⟩ := hstep_surj r wr
  let n := Nat.pair r idx
  have hunp : Nat.unpair n = (r, idx) := Nat.unpair_pair r idx
  have hrn : r ≤ n := Nat.left_le_pair r idx
  obtain ⟨y, hy_ne, hy_eq⟩ := hstep_kill n
  refine ⟨fun j => emb (n + 1) (y j), ?_, ?_⟩
  · intro hy0
    apply hy_ne
    funext j
    exact (emb (n + 1)).injective (by simpa using congrFun hy0 j)
  · have hmap := congrArg (emb (n + 1)) hy_eq
    rw [map_sum, map_zero] at hmap
    have hterm : ∀ j : Fin (m + 3),
        emb (n + 1) (step n ((tower n).2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) =
          w j * (emb (n + 1) (y j)) ^ 2 := by
      intro j
      rw [map_mul, map_pow, hemb_step n, hunp, hemb_S hrn idx j]
      have hj : (tower r).2.2.2 r idx j = wr j := congrFun hidx j
      rw [hj, ← hwr j]
    simpa only [hterm] using hmap

lemma even_branch_of_H1_H2 (hH1 : H1) (hH2 : H2) (r : ℕ) (hr : 0 < r) :
    IsUInvariant (2 * r + 2) := by
  obtain ⟨K₀, hF₀, h2₀, hC₀, D, hRD, hNTD, hAlgD, hFDD, hNZDD, c, g,
    hrankD, hc_nz, hg_sq, hg_anti⟩ := hH1 r hr
  let _ : Field K₀ := hF₀
  have _ : NeZero (2 : K₀) := h2₀
  have _ : Countable K₀ := hC₀
  let _ : Ring D := hRD
  have _ : Nontrivial D := hNTD
  let _ : Algebra K₀ D := hAlgD
  have _ : FiniteDimensional K₀ D := hFDD
  have _ : NoZeroDivisors D := hNZDD
  obtain ⟨K, hFK, e₀, step, hstep_kind, hsplit⟩ := exists_scheduled_quadric_tower (2 * r) K₀
  let _ : ∀ t, Field (K t) := hFK
  obtain ⟨trans, trans_self, trans_succ, _⟩ := exists_trans_maps K step
  let baseMap : ∀ t : ℕ, K₀ →+* K t := fun t => (trans 0 t (Nat.zero_le t)).comp e₀.toRingHom
  have hbase_succ : ∀ (t : ℕ) (x : K₀), baseMap (t + 1) x = step t (baseMap t x) := by
    intro t x
    exact trans_succ (Nat.zero_le t) (e₀ x)
  have hdim_bound : 4 ^ r < 2 ^ (2 * r + 2) := by
    rw [pow_add, pow_mul]
    change 4 ^ r < 4 ^ r * 4
    have hp : 0 < 4 ^ r := pow_pos (by decide) r
    omega
  have hnzd : ∀ t : ℕ,
      let _ : Algebra K₀ (K t) := (baseMap t).toAlgebra
      NoZeroDivisors (K t ⊗[K₀] D) := by
    intro t
    induction t with
    | zero =>
      let _ : Algebra K₀ (K 0) := (baseMap 0).toAlgebra
      let e₀_alg : K₀ ≃ₐ[K₀] K 0 :=
        { e₀ with
          commutes' := fun x => by
            change e₀ x = trans 0 0 le_rfl (e₀ x)
            exact (trans_self 0 (e₀ x)).symm }
      let eT : K 0 ⊗[K₀] D ≃ₐ[K₀] D :=
        (Algebra.TensorProduct.congr e₀_alg.symm (AlgEquiv.refl : D ≃ₐ[K₀] D)).trans
          (Algebra.TensorProduct.lid K₀ D)
      exact Function.Injective.noZeroDivisors eT eT.injective (map_zero eT) (map_mul eT)
    | succ t ih =>
      let _ : Algebra K₀ (K t) := (baseMap t).toAlgebra
      let _ : Algebra K₀ (K (t + 1)) := (baseMap (t + 1)).toAlgebra
      rcases hstep_kind t with hbij | ⟨b, hb_an, eQ, heQ⟩
      · let eStep : K t ≃+* K (t + 1) := RingEquiv.ofBijective (step t) hbij
        let eAlg : K (t + 1) ≃ₐ[K₀] K t :=
          { eStep.symm with
            commutes' := fun x => by
              apply eStep.injective
              change eStep (eStep.symm (baseMap (t + 1) x)) = eStep (baseMap t x)
              rw [RingEquiv.apply_symm_apply, hbase_succ t x]
              rfl }
        let eT : K (t + 1) ⊗[K₀] D ≃ₐ[K₀] K t ⊗[K₀] D :=
          Algebra.TensorProduct.congr eAlg (AlgEquiv.refl : D ≃ₐ[K₀] D)
        exact Function.Injective.noZeroDivisors eT eT.injective (map_zero eT) (map_mul eT)
      · let A := K t ⊗[K₀] D
        have _ : NeZero (2 : K t) := NeZero.nat_of_injective (n := 2) (baseMap t).injective
        have hrankA : Module.finrank (K t) A = 4 ^ r := by
          dsimp [A]
          rw [Module.finrank_baseChange, hrankD]
        have hposA : 0 < Module.finrank (K t) A := by
          rw [hrankA]
          positivity
        have _ : Nontrivial A := Module.nontrivial_of_finrank_pos hposA
        have _ : FiniteDimensional (K t) A := Module.finite_of_finrank_pos hposA
        have _ : NoZeroDivisors A := ih
        let R := MvPolynomial (Fin (2 * r + 1)) (K t)
        let L := FractionRing R
        let δ : L := - (algebraMap (K t) L (b (Fin.castSucc (Fin.last (2 * r + 1)))))⁻¹ *
          (algebraMap (K t) L (b (Fin.last (2 * r + 2))) +
            ∑ k : Fin (2 * r + 1), algebraMap (K t) L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        have hnzdQ : NoZeroDivisors (Q ⊗[K t] A) :=
          hH2 r hr (K t) A (by rw [hrankA]; exact hdim_bound) b hb_an
        have _ : IsScalarTower K₀ (K t) Q := inferInstance
        let eCancel : Q ⊗[K₀] D ≃ₐ[Q] Q ⊗[K t] A :=
          AlgEquiv.ofLinearEquiv
            (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K₀ (K t) Q Q D).symm
            (by simp [A, Algebra.TensorProduct.one_def])
            (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp [A])
        have _ : NoZeroDivisors (Q ⊗[K₀] D) :=
          Function.Injective.noZeroDivisors eCancel eCancel.injective
            (map_zero eCancel) (map_mul eCancel)
        let eQ_alg : K (t + 1) ≃ₐ[K₀] Q :=
          { eQ with
            commutes' := fun x => by
              change eQ (baseMap (t + 1) x) = algebraMap K₀ Q x
              rw [hbase_succ t x, heQ (baseMap t x), IsScalarTower.algebraMap_apply K₀ (K t) Q]
              rfl }
        let eFinal : K (t + 1) ⊗[K₀] D ≃ₐ[K₀] Q ⊗[K₀] D :=
          Algebra.TensorProduct.congr eQ_alg (AlgEquiv.refl : D ≃ₐ[K₀] D)
        exact Function.Injective.noZeroDivisors eFinal eFinal.injective
          (map_zero eFinal) (map_mul eFinal)
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ := exists_direct_limit_of_steps K step
  let _ : Field F := hFieldF
  have _ : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) ((emb 0).comp (baseMap 0)).injective
  have hemb_base : ∀ (t : ℕ) (x : K₀), emb t (baseMap t x) = emb 0 (baseMap 0 x) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro x
      rw [hbase_succ t x, hemb_step t, ih x]
  let a₀ : Fin (2 * r + 2) → K₀ := Fin.cons 1 (fun i => - (c i))
  let aF : Fin (2 * r + 2) → F := fun i => emb 0 (baseMap 0 (a₀ i))
  have haF : ∀ x : Fin (2 * r + 2) → F, (∑ i : Fin (2 * r + 2), aF i * x i ^ 2) = 0 → x = 0 := by
    intro x hx
    obtain ⟨N, w, hw⟩ := hlift (2 * r + 2) x
    have hsumN : (∑ i : Fin (2 * r + 2), baseMap N (a₀ i) * w i ^ 2) = 0 := by
      apply (emb N).injective
      rw [map_sum, map_zero]
      have hterm : ∀ i : Fin (2 * r + 2),
          emb N (baseMap N (a₀ i) * w i ^ 2) = aF i * x i ^ 2 := by
        intro i
        rw [map_mul, map_pow, hemb_base N (a₀ i), ← hw i]
      simpa only [hterm] using hx
    let _ : Algebra K₀ (K N) := (baseMap N).toAlgebra
    have _ : NeZero (2 : K N) := NeZero.nat_of_injective (n := 2) (baseMap N).injective
    have _ : NoZeroDivisors (K N ⊗[K₀] D) := hnzd N
    have _ : Nontrivial (K N ⊗[K₀] D) :=
      Module.nontrivial_of_finrank_pos (R := K N) (by
        rw [Module.finrank_baseChange, hrankD]; positivity)
    have hw0 : w = 0 := frame_diagonal_over (K := K₀) (A := D) (L := K N)
      (by omega : 2 ≤ 2 * r + 1) c hc_nz g hg_sq hg_anti w hsumN
    funext i
    simp [hw i, hw0]
  have hbF := hsplit F emb hemb_step hlift
  exact ⟨F, hFieldF, inferInstance, isGreatest_anisotropicDims_of_forms F aF haF hbF⟩

lemma odd_branch_of_H3 (hH3 : H3) (m : ℕ) (hm_odd : Odd m) (hm_ge : 7 ≤ m)
    (hm3 : ∀ r : ℕ, 2 ^ r ≠ m + 3) (hm5 : ∀ r : ℕ, 2 ^ r ≠ m + 5) :
    IsUInvariant (m + 2) := by
  let R₀ := MvPolynomial (Fin (m + 2)) ℚ
  let K₀ := FractionRing R₀
  have _ : Countable R₀ := countable_mvPolynomial_fin (m + 2) ℚ
  have _ : Countable K₀ := countable_fractionRing R₀
  have _ : NeZero (2 : K₀) := NeZero.nat_of_injective (n := 2) (algebraMap ℚ K₀).injective
  obtain ⟨K, hFK, e₀, step, hstep_kind, hsplit⟩ := exists_scheduled_quadric_tower m K₀
  let _ : ∀ t, Field (K t) := hFK
  obtain ⟨trans, trans_self, trans_succ, _⟩ := exists_trans_maps K step
  let aStage : ∀ t : ℕ, Fin (m + 2) → K t :=
    fun t j => trans 0 t (Nat.zero_le t) (e₀ (algebraMap R₀ K₀ (MvPolynomial.X j)))
  have ha0 : ∀ j : Fin (m + 2), aStage 0 j = e₀ (algebraMap R₀ K₀ (MvPolynomial.X j)) :=
    fun j => trans_self 0 _
  have ha_succ : ∀ (t : ℕ) (j : Fin (m + 2)), aStage (t + 1) j = step t (aStage t j) :=
    fun t j => trans_succ (Nat.zero_le t) _
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ := exists_direct_limit_of_steps K step
  let _ : Field F := hFieldF
  have _ : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) ((emb 0).comp e₀.toRingHom).injective
  have hemb_a : ∀ (t : ℕ) (j : Fin (m + 2)), emb t (aStage t j) = emb 0 (aStage 0 j) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro j
      rw [ha_succ t j, hemb_step t, ih j]
  let aF : Fin (m + 2) → F := fun j => emb 0 (aStage 0 j)
  have haF : ∀ x : Fin (m + 2) → F, (∑ j : Fin (m + 2), aF j * x j ^ 2) = 0 → x = 0 := by
    intro x hx
    obtain ⟨N, w, hw⟩ := hlift (m + 2) x
    have hsumN : (∑ j : Fin (m + 2), aStage N j * w j ^ 2) = 0 := by
      apply (emb N).injective
      rw [map_sum, map_zero]
      have hterm : ∀ j : Fin (m + 2), emb N (aStage N j * w j ^ 2) = aF j * x j ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_a N j, ← hw j]
      simpa only [hterm] using hx
    have hw0 : w = 0 := hH3 m hm_odd hm_ge hm3 hm5 N
      (fun i : Fin (N + 1) => K i.val) e₀
      (fun t : Fin N => step t.val)
      (fun i : Fin (N + 1) => aStage i.val)
      ha0 (fun t j => ha_succ t.val j)
      (fun t => hstep_kind t.val)
      w hsumN
    funext j
    simp [hw j, hw0]
  have hbF := hsplit F emb hemb_step hlift
  exact ⟨F, hFieldF, inferInstance, isGreatest_anisotropicDims_of_forms F aF haF hbF⟩

theorem main : H1 → H2 → H3 →
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.karpenko := by
  intro h1 h2 h3 n hn1 hn3
  have hn0 : n ≠ 0 := fun h0 => hn1 0 (by omega)
  rcases Nat.even_or_odd n with heven | hodd
  · by_cases htwo : n = 2
    · exact htwo ▸ isUInvariant_two
    · rcases heven with ⟨k, rfl⟩
      let r := k - 1
      have hr : 0 < r := by dsimp [r]; omega
      have heq : k + k = 2 * r + 2 := by dsimp [r]; omega
      rw [heq]
      exact even_branch_of_H1_H2 h1 h2 r hr
  · rcases hodd with ⟨k, rfl⟩
    have hk_ge : 4 ≤ k := by
      by_contra hlt
      push Not at hlt
      interval_cases k
      · exact hn1 1 (by norm_num)
      · exact hn1 2 (by norm_num)
      · exact hn3 3 (by norm_num)
      · exact hn1 3 (by norm_num)
    let m := 2 * k - 1
    have hm_odd : Odd m := ⟨k - 1, by dsimp [m]; omega⟩
    have hm_ge : 7 ≤ m := by dsimp [m]; omega
    have heq : 2 * k + 1 = m + 2 := by dsimp [m]; omega
    rw [heq]
    exact odd_branch_of_H3 h3 m hm_odd hm_ge
      (fun r hr => hn1 r (by omega))
      (fun r hr => hn3 r (by omega))

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3
