import OMAStatements.S_mo_217910
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Ideal

open CategoryTheory Abelian
open scoped DualNumber

namespace OMA.S_mo_217910

noncomputable section

universe u

-- Localizing at the origin preserves each evaluation along a line through the origin.
private abbrev B := PowerSeries (ULift.{u} ℚ)

private def evaluation (n : ℕ) : Polynomial B.{u} →+* B.{u} :=
  Polynomial.evalRingHom (n • PowerSeries.X)

private def origin : Polynomial B.{u} →+* ULift.{u} ℚ :=
  PowerSeries.constantCoeff.comp (evaluation 0)

private def originIdeal : Ideal (Polynomial B.{u}) := RingHom.ker origin

private instance : (originIdeal.{u}).IsPrime := RingHom.ker_isPrime origin

private abbrev A := Localization.AtPrime originIdeal.{u}

private lemma constant_evaluation (n : ℕ) (f : Polynomial B.{u}) :
    PowerSeries.constantCoeff (evaluation n f) = origin f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial k b =>
    simp [origin, evaluation]

private def localEvaluation (n : ℕ) : A.{u} →+* B.{u} :=
  IsLocalization.lift (M := originIdeal.primeCompl) (g := evaluation n) (fun s => by
    rw [PowerSeries.isUnit_iff_constantCoeff, constant_evaluation, isUnit_iff_ne_zero]
    exact s.2)

private abbrev D := A.{u}[ε]

private instance : IsLocalRing D.{u} :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun (x : D.{u}) => by
    simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one] using IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

private instance : IsNoetherianRing D.{u} := by
  let assemble : A.{u} × A.{u} →ₗ[A.{u}] D.{u} :=
    ((TrivSqZeroExt.inlAlgHom A.{u} A.{u} A.{u}).toLinearMap).coprod (TrivSqZeroExt.inrHom A.{u} A.{u})
  have : Module.Finite A.{u} D.{u} := Module.Finite.of_surjective assemble (by
    rintro ⟨a, b⟩
    exact ⟨(a, b), by apply TrivSqZeroExt.ext <;> simp [assemble]⟩)
  have : IsNoetherianRing A.{u} :=
    IsLocalization.isNoetherianRing originIdeal.primeCompl A.{u} Polynomial.isNoetherianRing
  exact IsNoetherianRing.of_finite A.{u} D.{u}

private def first : D.{u} →+* A.{u} := (TrivSqZeroExt.fstHom A.{u} A.{u} A.{u}).toRingHom

private def epsilonIdeal : Ideal D.{u} := RingHom.ker first

private def prime (n : ℕ) : Ideal D.{u} := RingHom.ker ((localEvaluation n).comp first)

private lemma prime_isPrime (n : ℕ) : (prime.{u} n).IsPrime :=
  RingHom.ker_isPrime ((localEvaluation n).comp first)

private lemma epsilonIdeal_le_prime (n : ℕ) : epsilonIdeal.{u} ≤ prime.{u} n := by
  intro r hr
  rw [epsilonIdeal, RingHom.mem_ker] at hr
  simp [prime, RingHom.mem_ker, hr]

private lemma test_evaluation (n m : ℕ) :
    (localEvaluation n).comp first
      (TrivSqZeroExt.inl (algebraMap (Polynomial B.{u}) A.{u}
        (Polynomial.X - Polynomial.C (m • PowerSeries.X)))) =
      n • (PowerSeries.X : B.{u}) - m • PowerSeries.X := by
  simp [first, localEvaluation, evaluation]

private lemma prime_injective : Function.Injective prime.{u} := by
  intro n m h
  let r : D.{u} := TrivSqZeroExt.inl (algebraMap (Polynomial B.{u}) A.{u}
    (Polynomial.X - Polynomial.C (m • PowerSeries.X)))
  have hm : r ∈ prime m := by
    change ((localEvaluation m).comp first) r = 0
    rw [test_evaluation, sub_self]
  rw [← h] at hm
  change ((localEvaluation n).comp first) r = 0 at hm
  rw [test_evaluation, sub_eq_zero] at hm
  have hc := congrArg (PowerSeries.coeff (R := ULift.{u} ℚ) 1) hm
  have hc' : (n : ULift.{u} ℚ) = (m : ULift.{u} ℚ) := by simpa using hc
  simpa using congrArg ULift.down hc'

private lemma epsilon_mem : (ε : D.{u}) ∈ epsilonIdeal := rfl

private lemma epsilonIdeal_nilpotent (r : D.{u}) (hr : r ∈ epsilonIdeal) : IsNilpotent r := by
  change r.fst = 0 at hr
  refine ⟨2, ?_⟩
  apply TrivSqZeroExt.ext <;> simp [pow_two, hr]

private lemma epsilon_kernel (r : D.{u}) (h : (ε : D.{u}) * r = 0) : r ∈ epsilonIdeal := by
  change r.fst = 0
  simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h

private lemma epsilon_annihilator (x : D.{u}) (hx : (ε : D.{u}) * x = 0) (hx0 : x ≠ 0) (r : D.{u}) :
    r * x = 0 ↔ r ∈ epsilonIdeal := by
  have hxf : x.fst = 0 := epsilon_kernel x hx
  have hxs : x.snd ≠ 0 := fun h => hx0 (TrivSqZeroExt.ext hxf h)
  change r * x = 0 ↔ r.fst = 0
  constructor
  · intro h
    have hs : r.fst * x.snd = 0 := by
      simpa [DualNumber.snd_mul, hxf] using congrArg TrivSqZeroExt.snd h
    exact (mul_eq_zero.mp hs).resolve_right hxs
  · intro h
    apply TrivSqZeroExt.ext <;> simp [h, hxf]

section Modules

variable {R : Type u} [CommRing R]
variable (I : Ideal R) (P : ℕ → Ideal R)

private abbrev ProductQuotients := (n : ℕ) → R ⧸ P n

private def quotientMap : (ℕ → R) →ₗ[R] ProductQuotients P :=
  LinearMap.pi fun n => ((Ideal.Quotient.mkₐ R (P n)).toLinearMap).comp (LinearMap.proj n)

private lemma quotientMap_apply (x : ℕ → R) (n : ℕ) :
    quotientMap P x n = Ideal.Quotient.mk (P n) (x n) := rfl

private lemma quotientMap_surjective : Function.Surjective (quotientMap P) := by
  intro y
  choose x hx using fun n => Ideal.Quotient.mk_surjective (y n)
  exact ⟨x, funext hx⟩

-- The kernel consists of sequences whose nth entry lies in the nth prime ideal.
private abbrev CounterexampleModule := LinearMap.ker (quotientMap P)

private lemma module_support (hnil : ∀ r ∈ I, IsNilpotent r) :
    Module.support R (CounterexampleModule P) ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
  intro Q _
  rw [PrimeSpectrum.mem_zeroLocus]
  intro r hr
  obtain ⟨n, hn⟩ := hnil r hr
  exact Q.isPrime.mem_of_pow_mem n (hn ▸ Q.asIdeal.zero_mem)

private lemma module_finite_associatedPrimes [IsNoetherianRing R]
    (e : R) (henil : IsNilpotent e)
    (hann : ∀ x : R, e * x = 0 → x ≠ 0 → ∀ r : R, r * x = 0 ↔ r ∈ I) :
    (associatedPrimes R (CounterexampleModule P)).Finite := by
  apply (Set.finite_singleton I).subset
  intro Q hQ
  obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp hQ
  have hx0 : x ≠ 0 := by
    intro h
    apply hp.ne_top
    rw [hx, h]
    exact SetLike.ext fun r => by simp [Submodule.mem_colon_singleton]
  obtain ⟨k, hk⟩ := henil
  have he : e ∈ Q := hp.mem_of_pow_mem k (hk ▸ Q.zero_mem)
  have hex : e • x = 0 := by
    rwa [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at he
  have hcoord (n : ℕ) : e * x.1 n = 0 :=
    congrFun (congrArg Subtype.val hex) n
  have hnonzero : ∃ n, x.1 n ≠ 0 := by
    by_contra! h
    exact hx0 (Subtype.ext (funext h))
  obtain ⟨n, hn⟩ := hnonzero
  apply Set.mem_singleton_iff.mpr
  apply SetLike.ext
  intro r
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
  constructor
  · intro h
    exact (hann _ (hcoord n) hn r).mp (congrFun (congrArg Subtype.val h) n)
  · intro hr
    apply Subtype.ext
    funext j
    change r * x.1 j = 0
    by_cases hj : x.1 j = 0
    · simp [hj]
    · exact (hann _ (hcoord j) hj r).mpr hr

private abbrev quotientSequence := (quotientMap P).shortComplexKer

private lemma quotientSequence_exact : (quotientSequence P).ShortExact :=
  LinearMap.shortExact_shortComplexKer (quotientMap_surjective P)

private abbrev quotientObject := ModuleCat.of R (R ⧸ I)

variable (hsub : ∀ n, I ≤ P n)

include hsub in
private lemma quotient_kills (r : R) (hr : r ∈ I) (y : ProductQuotients P) :
    r • y = 0 := by
  funext n
  change (Ideal.Quotient.mk (P n) r) * y n = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hsub n hr), zero_mul]

private def homOfElement : ProductQuotients P →ₗ[R] (quotientObject I ⟶ (quotientSequence P).X₃) where
  toFun y := ModuleCat.ofHom (Submodule.liftQ I (LinearMap.toSpanSingleton R _ y)
    (fun r hr => LinearMap.mem_ker.mpr (quotient_kills I P hsub r hr y)))
  map_add' x y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change r • (x + y) = r • x + r • y
    exact smul_add r x y
  map_smul' r y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    change s • (r • y) = r • (s • y)
    exact smul_comm s r y

private lemma homOfElement_injective : Function.Injective (homOfElement I P hsub) := by
  intro x y h
  have hv := congrArg (fun (f : quotientObject I ⟶ (quotientSequence P).X₃) =>
    f (Ideal.Quotient.mk I 1)) h
  change (1 : R) • x = (1 : R) • y at hv
  simpa using hv

include hsub in
private lemma quotient_postcompose_zero (e : R) (he : e ∈ I)
    (hker : ∀ r : R, e * r = 0 → r ∈ I) (f : quotientObject I ⟶ (quotientSequence P).X₂) :
    f ≫ (quotientSequence P).g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext n
  change quotientMap P (f z) n = 0
  rw [quotientMap_apply]
  have hez : e • z = 0 := by
    change Ideal.Quotient.mk I e * z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr he, zero_mul]
  have hef : e • f z = 0 := by rw [← map_smul, hez, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsub n (hker _ (congrFun hef n)))

-- The connecting homomorphism sends each element of the product to a class in Ext¹.
private def connectingMap : ProductQuotients P →ₗ[R] Ext (quotientObject I) (quotientSequence P).X₁ 1 :=
  ((quotientSequence_exact P).extClass.postcompOfLinear R (quotientObject I) (zero_add 1)).comp
    ((Ext.linearEquiv₀ (R := R)).symm.toLinearMap.comp (homOfElement I P hsub))

private lemma connectingMap_injective (e : R) (he : e ∈ I)
    (hker : ∀ r : R, e * r = 0 → r ∈ I) : Function.Injective (connectingMap I P hsub) := by
  apply (injective_iff_map_eq_zero (connectingMap I P hsub)).mpr
  intro y hy
  change (Ext.mk₀ (homOfElement I P hsub y)).comp (quotientSequence_exact P).extClass (zero_add 1) = 0 at hy
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ (quotientObject I) (quotientSequence_exact P)
    (Ext.mk₀ (homOfElement I P hsub y)) (zero_add 1) hy
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective a
  change (Ext.mk₀ f).comp (Ext.mk₀ (quotientSequence P).g) (add_zero 0) = _ at ha
  rw [Ext.mk₀_comp_mk₀, quotient_postcompose_zero I P hsub e he hker, Ext.mk₀_zero] at ha
  apply homOfElement_injective I P hsub
  apply Ext.homEquiv₀.symm.injective
  simpa using ha.symm

private lemma prime_associated_quotient [IsNoetherianRing R] (Q : Ideal R) (hQ : Q.IsPrime) :
    IsAssociatedPrime Q (R ⧸ Q) := by
  refine isAssociatedPrime_iff.mpr ⟨hQ, ⟨1, ?_⟩⟩
  apply SetLike.ext
  intro r
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change r ∈ Q ↔ Ideal.Quotient.mk Q r * 1 = 0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]

include hsub in
private lemma ext_associatedPrimes_infinite [IsNoetherianRing R]
    (hp : ∀ n, (P n).IsPrime) (hinj : Function.Injective P)
    (e : R) (he : e ∈ I) (hker : ∀ r : R, e * r = 0 → r ∈ I) :
    (associatedPrimes R (Ext (quotientObject I) (quotientSequence P).X₁ 1)).Infinite := by
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  refine (show IsAssociatedPrime (P n) (ProductQuotients P) from ?_).map_of_injective
    (connectingMap I P hsub) (connectingMap_injective I P hsub e he hker)
  exact (prime_associated_quotient (P n) (hp n)).map_of_injective
    (LinearMap.single R (fun j => R ⧸ P j) n)
    (by intro x y h; simpa using congrFun h n)

include hsub in
private theorem refute_of_family [IsNoetherianRing R] [IsLocalRing R]
    (hnil : ∀ r ∈ I, IsNilpotent r) (hp : ∀ n, (P n).IsPrime) (hinj : Function.Injective P)
    (e : R) (he : e ∈ I) (hker : ∀ r : R, e * r = 0 → r ∈ I)
    (hann : ∀ x : R, e * x = 0 → x ≠ 0 → ∀ r : R, r * x = 0 ↔ r ∈ I) :
    ¬ (type_of% @OMA.S_mo_217910.main.{u}) := by
  intro h
  exact (ext_associatedPrimes_infinite I P hsub hp hinj e he hker)
    (h R I (CounterexampleModule P) (module_support I P hnil)
      (module_finite_associatedPrimes I P e (hnil e he) hann) 1 Nat.zero_lt_one)

end Modules

private theorem negate_main : ¬ (type_of% @OMA.S_mo_217910.main.{u}) :=
  refute_of_family (R := D.{u}) epsilonIdeal.{u} prime.{u} epsilonIdeal_le_prime.{u}
    epsilonIdeal_nilpotent.{u} prime_isPrime.{u} prime_injective.{u} (ε : D.{u})
    epsilon_mem.{u} epsilon_kernel.{u} epsilon_annihilator.{u}

end

end OMA.S_mo_217910

open OMA.S_mo_217910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217910.main) := negate_main
