import OMAReductions.R_wp_bass_quillen_conjecture_R1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- Credit: @wesleyfei1

/-!
The local Bass–Quillen conjecture reduces to factoriality of regular local rings
and the positive-variable case of generic rank at least two. A projective module
of generic rank one over a factorial domain is free: in a split embedding into
a finite free module, divide a nonzero vector by the gcd of its coordinates.
This gives a primitive vector, and the split projection fixes that vector.
-/

namespace OMA.R_wp_bass_quillen_conjecture_R1_H1_R2

open scoped TensorProduct

private theorem free_of_generic_rank_one {S P : Type} [CommRing S] [IsDomain S]
    [NormalizedGCDMonoid S] [AddCommGroup P] [Module S P]
    [Module.Finite S P] [Module.Projective S P]
    (hr : Module.rankAtStalk P ⟨(⊥ : Ideal S), inferInstance⟩ = 1) :
    Module.Free S P := by
  classical
  let K := Localization.AtPrime (⊥ : Ideal S)
  have : IsFractionRing S K := by
    simpa [K, Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal S).primeCompl)
  let : Field K := IsFractionRing.toField S
  have hrank : Module.finrank K (K ⊗[S] P) = 1 :=
    (Module.rankAtStalk_eq_finrank_tensorProduct (M := P) ⟨(⊥ : Ideal S), inferInstance⟩).symm.trans hr
  obtain ⟨z, _, hz⟩ := finrank_eq_one_iff'.mp hrank
  obtain ⟨n, f, g, _, hgi, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective S P
  have hfg' (x : P) : f (g x) = x := LinearMap.congr_fun hfg x
  let coord (i : Fin n) : P →ₗ[S] S := (LinearMap.proj i).comp g
  let coordK (i : Fin n) : K ⊗[S] P →ₗ[K] K :=
    (TensorProduct.AlgebraTensorModule.rid S K K).toLinearMap.comp ((coord i).baseChange K)
  have hcoordK (i : Fin n) (y : P) :
      coordK i ((1 : K) ⊗ₜ[S] y) = algebraMap S K (g y i) := by
    simp [coordK, coord, Algebra.smul_def]
  have hminor (x y : P) (i j : Fin n) : g x i * g y j = g y i * g x j := by
    obtain ⟨a, ha⟩ := hz ((1 : K) ⊗ₜ[S] x)
    obtain ⟨b, hb⟩ := hz ((1 : K) ⊗ₜ[S] y)
    apply IsFractionRing.injective S K
    simp only [map_mul, ← hcoordK, ← ha, ← hb, map_smul, smul_eq_mul]
    ring
  by_cases hsub : Subsingleton P
  · have : Subsingleton P := hsub
    infer_instance
  obtain ⟨x, hx⟩ := nontrivial_iff_exists_ne (0 : P) |>.mp (not_subsingleton_iff_nontrivial.mp hsub)
  have hnonzero : ∃ i : Fin n, g x i ≠ 0 := by
    by_contra! h
    apply hx
    apply hgi
    funext j
    simpa using h j
  obtain ⟨i, hi⟩ := hnonzero
  let d := Finset.univ.gcd (g x)
  obtain ⟨v, hv, hvGcd⟩ := Finset.extract_gcd (g x) (Finset.univ_nonempty_iff.mpr ⟨i⟩)
  have hcoeff (j : Fin n) : g x j = d * v j := hv j (Finset.mem_univ j)
  have hd : d ≠ 0 := by
    intro hd0
    exact hi (by simp [hcoeff, hd0])
  have hvi : v i ≠ 0 := by
    intro hvi0
    exact hi (by simp [hcoeff, hvi0])
  have hgv : g x = d • v := funext hcoeff
  have hxv : x = d • f v := by
    rw [← map_smul, ← hgv, hfg']
  have hgfv (j : Fin n) : g (f v) j = v j := by
    apply mul_left_cancel₀ hd
    change (d • g (f v)) j = _
    rw [← map_smul, ← hxv, hcoeff]
  have hv_span (y : P) : ∃ c : S, c • f v = y := by
    let w := g y
    have hline (j : Fin n) : v i * w j = w i * v j := by
      apply mul_left_cancel₀ hd
      calc
        d * (v i * w j) = g x i * w j := by rw [hcoeff i, mul_assoc]
        _ = w i * g x j := hminor x y i j
        _ = d * (w i * v j) := by rw [hcoeff j]; ring
    have hEq : (fun j => v i * w j) = fun j => w i * v j := funext hline
    have hGcd : Associated (v i * Finset.univ.gcd w) (w i) := by
      have h1 := Finset.gcd_mul_left' (s := Finset.univ) (f := w) (v i)
      have h2 := Finset.gcd_mul_left' (s := Finset.univ) (f := v) (w i)
      rw [hEq] at h1
      simpa [hvGcd] using h1.symm.trans h2
    obtain ⟨c, hc⟩ := (dvd_mul_right (v i) (Finset.univ.gcd w)).trans hGcd.dvd
    refine ⟨c, hgi ?_⟩
    funext j
    rw [map_smul]
    change c * g (f v) j = w j
    rw [hgfv]
    apply mul_left_cancel₀ hvi
    rw [hline, hc, mul_assoc]
  have hinj : Function.Injective (LinearMap.toSpanSingleton S P (f v)) := by
    intro a b hab
    have h := congrArg (fun y => g y i) hab
    simp only [LinearMap.toSpanSingleton_apply, map_smul] at h
    change a * g (f v) i = b * g (f v) i at h
    rw [hgfv] at h
    exact mul_right_cancel₀ hvi h
  exact Module.Free.of_equiv (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton S P (f v)) ⟨hinj, hv_span⟩)

/-- Auslander–Buchsbaum factoriality for regular local rings
(https://doi.org/10.1073/pnas.45.5.733). -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ UniqueFactorizationMonoid R

/-- The local conjecture for modules of generic rank at least two in a positive
number of variables. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    (n : ℕ) (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P]
    [Module.Finite (MvPolynomial (Fin n) R) P]
    [Module.Projective (MvPolynomial (Fin n) R) P], 0 < n →
    2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin n) R)), inferInstance⟩ →
    Module.Free (MvPolynomial (Fin n) R) P

theorem main : H1 → H2 → OMA.R_wp_bass_quillen_conjecture_R1.H1 := by
  intro hFactor hLarge R _ _ n P _ _ _ _
  cases n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
    let _ : Module R P := Module.compHom P e.toRingHom
    have : Module.Finite R P :=
      OMA.R_wp_bass_quillen_conjecture_R1.moduleFinite_compHom e P
    have : Module.Projective R P :=
      OMA.R_wp_bass_quillen_conjecture_R1.moduleProjective_compHom e P
    apply OMA.R_wp_bass_quillen_conjecture_R1.moduleFree_of_compHom e P
    exact Module.free_of_flat_of_isLocalRing
  | succ n =>
    have hR := hFactor R
    have : IsDomain R := hR.1
    have : UniqueFactorizationMonoid R := hR.2
    let S := MvPolynomial (Fin (n + 1)) R
    let q : PrimeSpectrum S := ⟨⊥, inferInstance⟩
    by_cases hr0 : Module.rankAtStalk P q = 0
    · have hzero : Module.rankAtStalk (R := S) P = 0 := by
        funext p
        have hqp : q ≤ p := by change (⊥ : Ideal S) ≤ p.asIdeal; exact bot_le
        rw [← Module.rankAtStalk_eq_of_le_of_finite_of_flat P hqp]
        exact hr0
      have : Subsingleton P := Module.rankAtStalk_eq_zero_iff_subsingleton.mp hzero
      infer_instance
    by_cases hr1 : Module.rankAtStalk P q = 1
    · let : StrongNormalizationMonoid S := UniqueFactorizationMonoid.strongNormalizationMonoid (α := S)
      let : NormalizedGCDMonoid S := UniqueFactorizationMonoid.toNormalizedGCDMonoid S
      exact free_of_generic_rank_one hr1
    exact hLarge R (n + 1) P (Nat.succ_pos n) (by
      change 2 ≤ Module.rankAtStalk P q
      omega)

end OMA.R_wp_bass_quillen_conjecture_R1_H1_R2
