import OMAStatements.S_mo_42775
import Mathlib

/-!
# Disproof for mo-42775: the base-changed map is open

The note quoted in the question claims that `i' : Spec(Â ⊗_A Â) → Spec(Â)` is not open, where
`A = k[T]_(T)` and `Â = k[[T]]`. We show that `i'` is open, so the claim is false (for every
field `k`; the disproof only needs one field, and we use `ℚ`). The argument is the flatness
argument sketched in a comment on the page.

1. The map `A → k[[T]]` is injective (both `k[T] → A` and `k[T] → k[[T]]` are injective), and
   `k[[T]]` is a domain, so `k[[T]]` is a torsion-free `A`-module.
2. `A` is the localization of the principal ideal domain `k[T]` at the nonzero prime `(T)`, so it
   is a discrete valuation ring, in particular a Dedekind domain; torsion-free modules over it
   are flat. Hence `k[[T]]` is flat over `A`.
3. Write `B = Â ⊗_A Â` and `t = T ⊗ 1` in `B`. Multiplication by `t` on `B` is the map
   `(T ·) ⊗ id`, and `T ·` is injective on `Â`; flatness of the second factor makes `(T ·) ⊗ id`
   injective. So `t` (and every power of `t`) is a nonzerodivisor of `B`.
4. `Â = k[[T]]` is a discrete valuation ring, so its primes are `0` and the maximal ideal `(T)`.
   A set of primes that contains `0` is open: it is either everything or exactly the basic open
   set `D(T) = {0}`.
5. Let `U` be a nonempty open set of `Spec B`. It contains a nonempty basic open set `D(g)`, so
   `g` is not nilpotent. Then `g t` is not nilpotent either: `(g t)^n = 0` gives `t^n g^n = 0`,
   hence `g^n = 0` by step 3. So some prime `p` of `B` avoids `g t`; it lies in `D(g) ⊆ U` and does
   not contain `t`. Its image in `Spec Â` is a prime not containing `T`, which is `0`. So the image
   of `U` contains `0` and is open by step 4. The image of the empty set is empty, hence open.
-/

namespace OMA.P42775

open OMA.S_mo_42775
open scoped Polynomial
open Polynomial (X X_ne_zero)

universe v

variable (k : Type v) [Field k]
lemma toPowerSeries_injective : Function.Injective (S_mo_42775.toPowerSeries k) := by
  unfold S_mo_42775.toPowerSeries
  rw [IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap k[X] (A k)) :=
    IsLocalization.injective (A k) (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(X : k[X])}))
  have h2 : Function.Injective
      (Polynomial.coeToPowerSeries.ringHom : k[X] →+* PowerSeries k) :=
    Polynomial.coe_injective k
  rw [h1.eq_iff, h2.eq_iff]

instance : Module.IsTorsionFree (A k) (PowerSeries k) :=
  Module.IsTorsionFree.comap (S_mo_42775.toPowerSeries k)
    (fun r hr => by
      have : r ≠ 0 := hr.ne_zero
      rw [isRegular_iff_ne_zero]
      exact (map_ne_zero_iff _ (toPowerSeries_injective k)).mpr this)
    (fun r m => by rw [Algebra.smul_def]; rfl)

instance : IsDiscreteValuationRing (A k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X]
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact X_ne_zero) (A k)



/-- The ring `Â ⊗_A Â`. -/
abbrev B : Type v := TensorProduct (A k) (PowerSeries k) (PowerSeries k)

lemma mul_eq_rTensor (b : B k) :
    algebraMap (PowerSeries k) (B k) PowerSeries.X * b =
      LinearMap.rTensor (PowerSeries k)
        (LinearMap.mulLeft (A k) (PowerSeries.X : PowerSeries k)) b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => rw [mul_add, map_add, hx, hy]

lemma X_mul_cancel (b : B k) (hb : algebraMap (PowerSeries k) (B k) PowerSeries.X * b = 0) :
    b = 0 := by
  have hinj : Function.Injective (LinearMap.rTensor (PowerSeries k)
      (LinearMap.mulLeft (A k) (PowerSeries.X : PowerSeries k))) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (by
      intro a c h
      exact mul_left_cancel₀ PowerSeries.X_ne_zero h)
  apply hinj
  rw [← mul_eq_rTensor, hb, map_zero]

lemma X_pow_mul_cancel (n : ℕ) (b : B k)
    (hb : algebraMap (PowerSeries k) (B k) PowerSeries.X ^ n * b = 0) : b = 0 := by
  induction n generalizing b with
  | zero => simpa using hb
  | succ n ih =>
    apply ih
    apply X_mul_cancel
    rw [← mul_assoc, ← pow_succ']
    exact hb

lemma prime_cases (p : PrimeSpectrum (PowerSeries k)) :
    p.asIdeal = ⊥ ∨ p.asIdeal = IsLocalRing.maximalIdeal (PowerSeries k) := by
  by_cases h : p.asIdeal = ⊥
  · exact Or.inl h
  · right
    have := p.isPrime
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal h)

lemma X_mem_maximalIdeal : (PowerSeries.X : PowerSeries k) ∈ IsLocalRing.maximalIdeal _ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

lemma isOpen_of_bot_mem (S : Set (PrimeSpectrum (PowerSeries k)))
    (hS : ∃ q ∈ S, q.asIdeal = ⊥) : IsOpen S := by
  obtain ⟨q, hqS, hq⟩ := hS
  by_cases hm : ∃ m ∈ S, m.asIdeal ≠ ⊥
  · obtain ⟨m, hmS, hm⟩ := hm
    have hm' : m.asIdeal = IsLocalRing.maximalIdeal _ := (prime_cases k m).resolve_left hm
    have : S = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      rcases prime_cases k x with hx | hx
      · have : x = q := PrimeSpectrum.ext (hx.trans hq.symm)
        rw [this]; exact hqS
      · have : x = m := PrimeSpectrum.ext (hx.trans hm'.symm)
        rw [this]; exact hmS
    rw [this]; exact isOpen_univ
  · push Not at hm
    have : S = (PrimeSpectrum.basicOpen (PowerSeries.X : PowerSeries k) : Set _) := by
      ext x
      simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      constructor
      · intro hx hX
        rw [hm x hx] at hX
        exact PowerSeries.X_ne_zero ((Submodule.mem_bot _).mp hX)
      · intro hX
        rcases prime_cases k x with hx | hx
        · have : x = q := PrimeSpectrum.ext (hx.trans hq.symm)
          rw [this]; exact hqS
        · exact absurd (hx ▸ X_mem_maximalIdeal k) hX
    rw [this]; exact (PrimeSpectrum.basicOpen _).isOpen

theorem isOpenMap_comap :
    IsOpenMap (PrimeSpectrum.comap (algebraMap (PowerSeries k) (B k))) := by
  intro U hU
  rcases U.eq_empty_or_nonempty with hne | ⟨q, hq⟩
  · rw [hne, Set.image_empty]; exact isOpen_empty
  obtain ⟨_, ⟨g, rfl⟩, hqg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU q hq
  set t := algebraMap (PowerSeries k) (B k) PowerSeries.X with ht
  have hnil : ¬ IsNilpotent (g * t) := by
    rintro ⟨n, hn⟩
    rw [mul_pow, mul_comm] at hn
    have h0 : g ^ n = 0 := X_pow_mul_cancel k n _ hn
    have : g ∈ q.asIdeal := q.isPrime.mem_of_pow_mem n (h0 ▸ q.asIdeal.zero_mem)
    exact hqg this
  have hne : PrimeSpectrum.basicOpen (g * t) ≠ ⊥ := by
    rwa [Ne, PrimeSpectrum.basicOpen_eq_bot_iff]
  obtain ⟨p, hp⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
  have hp' : g * t ∉ p.asIdeal := hp
  have hgp : g ∉ p.asIdeal := fun h => hp' (p.asIdeal.mul_mem_right t h)
  have htp : t ∉ p.asIdeal := fun h => hp' (p.asIdeal.mul_mem_left g h)
  apply isOpen_of_bot_mem
  refine ⟨PrimeSpectrum.comap (algebraMap (PowerSeries k) (B k)) p, ⟨p, hgU hgp, rfl⟩, ?_⟩
  rcases prime_cases k (PrimeSpectrum.comap (algebraMap (PowerSeries k) (B k)) p) with h | h
  · exact h
  · exfalso
    have hX := X_mem_maximalIdeal k
    rw [← h] at hX
    exact htp hX

end OMA.P42775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42775.main) :=
  fun h => h (ULift ℚ) (OMA.P42775.isOpenMap_comap (ULift ℚ))
