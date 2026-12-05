import OMAStatements.S_mo_470348
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Interval
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Noetherian.Basic

/-!
The counterexample to the filtered-colimit question is the integral form of
Paul Roberts' seven-variable example for Hilbert's fourteenth problem. See
Shigeru Kuroda, A generalization of Roberts' counterexample to the fourteenth
problem of Hilbert, Tohoku Math. J. 56 (2004), 501–522, Corollary 1.5.

The proof derives non-Noetherianity directly by constructing invariants of
unbounded degree after specialization. Two relatively prime denominators
then force any proposed filtered diagram to have a localized stage mapping
onto the whole invariant ring.
-/

namespace TwoCharts

/-- After localizing the intermediate stage at the preimage of the units,
two relatively prime denominators suffice to lift every element. -/
theorem stage_surjective {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [IsDomain B] [UniqueFactorizationMonoid B] [IsDomain R]
    (i : A →+* B) (f : B →+* R) (j : A →+* R) (comm : f.comp i = j)
    (inj : Function.Injective j) (x y : A) (hx : j x ≠ 0)
    (rel : IsRelPrime (j x) (j y)) (units : ∀ b, IsUnit (f b) → IsUnit b)
    (charts : ∀ r : R, ∃ (m n : ℕ) (a b : A),
      j a = j x ^ m * r ∧ j b = j y ^ n * r) : Function.Surjective f := by
  have comp (a : A) : f (i a) = j a := DFunLike.congr_fun comm a
  have hrel : IsRelPrime (i x) (i y) := by
    intro d dx dy
    apply units
    apply rel
    · simpa only [comp] using map_dvd f dx
    · simpa only [comp] using map_dvd f dy
  intro r
  obtain ⟨m, n, a, b, ha, hb⟩ := charts r
  have cross : a * y ^ n = x ^ m * b := by
    apply inj
    simp only [map_mul, map_pow, ha, hb]
    rw [mul_assoc, mul_comm r (j y ^ n)]
  have div : i x ^ m ∣ i a * i y ^ n := by
    use i b
    simpa only [map_mul, map_pow] using congrArg i cross
  obtain ⟨c, hc⟩ := hrel.pow.dvd_of_dvd_mul_right div
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m hx)
  calc
    j x ^ m * f c = f (i x ^ m * c) := by simp only [map_mul, map_pow, comp]
    _ = j a := by rw [← hc, comp]
    _ = j x ^ m * r := ha

/-- If the two-chart subring factors through a Noetherian UFD, its target is Noetherian. -/
theorem noetherian_of_factorization {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [IsDomain B] [UniqueFactorizationMonoid B] [IsNoetherianRing B] [IsDomain R]
    (i : A →+* B) (f : B →+* R) (j : A →+* R) (comm : f.comp i = j)
    (inj : Function.Injective j) (x y : A) (hx : j x ≠ 0)
    (rel : IsRelPrime (j x) (j y))
    (charts : ∀ r : R, ∃ (m n : ℕ) (a b : A),
      j a = j x ^ m * r ∧ j b = j y ^ n * r) : IsNoetherianRing R := by
  let S : Submonoid B :=
    { carrier := {b | IsUnit (f b)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change IsUnit (f (a * b))
        simpa only [map_mul] using ha.mul hb }
  have hS (s : S) : IsUnit (f s) := s.property
  let C := Localization S
  let g : C →+* R := IsLocalization.lift hS
  have hg (b : B) : g (algebraMap B C b) = f b := IsLocalization.lift_eq hS b
  have : IsDomain C := IsLocalization.isDomain_localization
    (le_nonZeroDivisors_of_noZeroDivisors fun h ↦ (hS ⟨0, h⟩).ne_zero (map_zero f))
  have units (c : C) (hc : IsUnit (g c)) : IsUnit c := by
    obtain ⟨⟨b, s⟩, eq⟩ := IsLocalization.surj S c
    have image := congrArg g eq
    simp only [map_mul, hg] at image
    have hb : IsUnit (f b) := image ▸ hc.mul (hS s)
    have hu := IsLocalization.map_units C (⟨b, hb⟩ : S)
    apply isUnit_of_mul_isUnit_left (y := algebraMap B C s)
    rw [eq]
    exact hu
  apply isNoetherianRing_of_surjective C R g
  apply stage_surjective ((algebraMap B C).comp i) g j _ inj x y hx rel units charts
  ext1 a
  exact (hg (i a)).trans (DFunLike.congr_fun comm a)

open CategoryTheory CategoryTheory.Limits

universe u

/-- A finitely presented ring of numerators and two relatively prime denominators
obstruct a presentation of a non-Noetherian domain by Noetherian UFDs. -/
theorem noetherian_of_filtered_colimit
    {A R : Type u} [CommRing A] [CommRing R] [IsDomain R]
    (fp : (CommRingCat.isInitial.to (CommRingCat.of A)).hom.FinitePresentation)
    (j : A →+* R) (inj : Function.Injective j) (x y : A) (hx : j x ≠ 0)
    (rel : IsRelPrime (j x) (j y))
    (charts : ∀ r : R, ∃ (m n : ℕ) (a b : A),
      j a = j x ^ m * r ∧ j b = j y ^ n * r)
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{u})
    (c : Cocone F) (hc : IsColimit c) (e : c.pt ≅ CommRingCat.of R)
    (stages : ∀ k, IsDomain (F.obj k) ∧ UniqueFactorizationMonoid (F.obj k) ∧
      IsNoetherianRing (F.obj k)) : IsNoetherianRing R := by
  let Z := CommRingCat.of (ULift.{u} ℤ)
  let α : (Functor.const J).obj Z ⟶ F :=
    { app := fun k ↦ CommRingCat.isInitial.to (F.obj k)
      naturality := fun _ _ _ ↦ CommRingCat.isInitial.hom_ext _ _ }
  let g := CommRingCat.ofHom j ≫ e.inv
  obtain ⟨k, i, _, hi⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    Z F α _ c hc fp g (fun _ ↦ CommRingCat.isInitial.hom_ext _ _)
  obtain ⟨hd, hu, hn⟩ := stages k
  apply noetherian_of_factorization i.hom (c.ι.app k ≫ e.hom).hom j _ inj x y hx rel charts
  have heq : i ≫ c.ι.app k ≫ e.hom = CommRingCat.ofHom j := by
    rw [← Category.assoc, ← hi]
    simp [g]
  exact congrArg CommRingCat.Hom.hom heq

end TwoCharts

namespace Roberts

/-- In a finite box of monomials, the commutator of differentiation and the
raising operator is the scalar N - 2d on degree d. This gives a rational
primitive without choosing an inner product or extending the base field. -/
theorem primitive_of_commutator {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : ℕ → Submodule ℚ V) (D L : V →ₗ[ℚ] V) (N : ℚ)
    (lower : ∀ k, ∀ p ∈ H (k+1), D p ∈ H k)
    (base : ∀ p ∈ H 0, D p = 0)
    (raise : ∀ k, ∀ p ∈ H k, L p ∈ H (k+1))
    (comm : ∀ k, ∀ p ∈ H k, D (L p) = (N - 2*k) • p + L (D p))
    (d : ℕ) (hd : 0 < N - 2*d) (p : V) (hp : p ∈ H d) :
    ∃ q ∈ H (d+1), D q = p := by
  have solve (k : ℕ) (hk : 0 < N - 2*k) (c : ℚ) (hc : 0 < c)
      (v : V) (hv : v ∈ H k) : ∃ z ∈ H k, c • z + L (D z) = v := by
    induction k generalizing c v with
    | zero =>
      refine ⟨c⁻¹ • v, (H 0).smul_mem _ hv, ?_⟩
      simp [map_smul, base v hv, smul_smul, hc.ne']
    | succ k ih =>
      have hk' : 0 < N - 2*k := by push_cast at hk; linarith
      obtain ⟨w, hw, he⟩ := ih hk' (c + (N - 2*k)) (add_pos hc hk') (D v) (lower k v hv)
      refine ⟨c⁻¹ • (v - L w), (H (k+1)).smul_mem _ ((H (k+1)).sub_mem hv (raise k w hw)), ?_⟩
      have hDw : D v - D (L w) = c • w := by
        rw [← he, comm k w hw, add_smul]
        abel
      have hz : D (v - L w) = c • w := by rw [map_sub, hDw]
      simp [map_smul, hz, smul_smul, hc.ne']
  obtain ⟨z, hz, he⟩ := solve d hd (N - 2*d) hd p hp
  exact ⟨L z, raise d z hz, (comm d z hz).trans he⟩

abbrev Coefficients := ℤ → ℤ → ℤ → ℚ

def lowerCoeffs (p : Coefficients) : Coefficients := fun a b c ↦
  ((a+1 : ℤ) : ℚ) * p (a+1) b c + ((b+1 : ℤ) : ℚ) * p a (b+1) c +
    ((c+1 : ℤ) : ℚ) * p a b (c+1)

def raiseCoeffs (A B C : ℤ) (p : Coefficients) : Coefficients := fun a b c ↦
  ((A-a+1 : ℤ) : ℚ) * p (a-1) b c + ((B-b+1 : ℤ) : ℚ) * p a (b-1) c +
    ((C-c+1 : ℤ) : ℚ) * p a b (c-1)

def boxLower : Coefficients →ₗ[ℚ] Coefficients where
  toFun := lowerCoeffs
  map_add' p q := by ext a b c; dsimp [lowerCoeffs]; ring
  map_smul' t p := by ext a b c; dsimp [lowerCoeffs]; ring

def boxRaise (A B C : ℤ) : Coefficients →ₗ[ℚ] Coefficients where
  toFun := raiseCoeffs A B C
  map_add' p q := by ext a b c; dsimp [raiseCoeffs]; ring
  map_smul' t p := by ext a b c; dsimp [raiseCoeffs]; ring

def InBox (A B C : ℤ) (d : ℕ) (a b c : ℤ) : Prop :=
  0 ≤ a ∧ a ≤ A ∧ 0 ≤ b ∧ b ≤ B ∧ 0 ≤ c ∧ c ≤ C ∧ a+b+c = d

def boxSpace (A B C : ℤ) (d : ℕ) : Submodule ℚ Coefficients where
  carrier := {p | ∀ a b c, ¬ InBox A B C d a b c → p a b c = 0}
  zero_mem' := by intro a b c h; rfl
  add_mem' := by
    intro p q hp hq a b c h
    change p a b c + q a b c = 0
    rw [hp a b c h, hq a b c h, add_zero]
  smul_mem' := by
    intro t p hp a b c h
    change t * p a b c = 0
    rw [hp a b c h, mul_zero]

theorem box_commutator (A B C : ℤ) (d : ℕ) (p : Coefficients) (hp : p ∈ boxSpace A B C d) :
    boxLower (boxRaise A B C p) =
    ((A:ℚ)+B+C-2*d) • p + boxRaise A B C (boxLower p) := by
  funext a b c
  have diag : (((a:ℚ)+b+c)-d) * p a b c = 0 := by
    by_cases h : InBox A B C d a b c
    · have e : (a:ℚ)+b+c = d := by exact_mod_cast h.2.2.2.2.2.2
      rw [e, sub_self, zero_mul]
    · rw [hp a b c h, mul_zero]
  dsimp [boxLower, boxRaise, lowerCoeffs, raiseCoeffs]
  simp only [add_sub_cancel_right, sub_add_cancel, Int.cast_add, Int.cast_sub, Int.cast_one]
  linear_combination -2 * diag

theorem box_weight_zero {A B C : ℤ} {d : ℕ} {p : Coefficients} (hp : p ∈ boxSpace A B C d)
    (w a b c : ℤ) (h : InBox A B C d a b c → w = 0) : (w:ℚ) * p a b c = 0 := by
  by_cases inside : InBox A B C d a b c
  · simp [h inside]
  · rw [hp a b c inside, mul_zero]

theorem lower_in_box (A B C : ℤ) (k : ℕ) (p : Coefficients) (hp : p ∈ boxSpace A B C (k+1)) :
    boxLower p ∈ boxSpace A B C k := by
  intro a b c outside
  dsimp [boxLower, lowerCoeffs]
  have term := box_weight_zero hp
  rw [term (a+1) (a+1) b c (by unfold InBox at *; omega),
    term (b+1) a (b+1) c (by unfold InBox at *; omega),
    term (c+1) a b (c+1) (by unfold InBox at *; omega)]
  simp

theorem raise_in_box (A B C : ℤ) (k : ℕ) (p : Coefficients) (hp : p ∈ boxSpace A B C k) :
    boxRaise A B C p ∈ boxSpace A B C (k+1) := by
  intro a b c outside
  dsimp [boxRaise, raiseCoeffs]
  have term := box_weight_zero hp
  rw [term (A-a+1) (a-1) b c (by unfold InBox at *; omega),
    term (B-b+1) a (b-1) c (by unfold InBox at *; omega),
    term (C-c+1) a b (c-1) (by unfold InBox at *; omega)]
  simp

theorem lower_degree_zero (A B C : ℤ) (p : Coefficients) (hp : p ∈ boxSpace A B C 0) :
    boxLower p = 0 := by
  funext a b c
  dsimp [boxLower, lowerCoeffs]
  have term := box_weight_zero hp
  rw [term (a+1) (a+1) b c (by unfold InBox; omega),
    term (b+1) a (b+1) c (by unfold InBox; omega),
    term (c+1) a b (c+1) (by unfold InBox; omega)]
  simp

theorem box_primitive (A B C : ℤ) (d : ℕ) (bound : (d:ℤ)*2 < A+B+C)
    (p : Coefficients) (hp : p ∈ boxSpace A B C d) :
    ∃ q ∈ boxSpace A B C (d+1), boxLower q = p := by
  apply primitive_of_commutator (boxSpace A B C) boxLower (boxRaise A B C) ((A:ℚ)+B+C)
    (lower_in_box A B C) (lower_degree_zero A B C) (raise_in_box A B C) (box_commutator A B C)
    d _ p hp
  have h : (2:ℚ)*d < (A:ℚ)+B+C := by rw [mul_comm]; exact_mod_cast bound
  linarith

def boxA (k : ℕ) : ℤ := (2*(k:ℤ)+1)/3
def boxB (k : ℕ) : ℤ := (2*(k:ℤ))/3

abbrev Level (k : ℕ) := ↥(boxSpace (boxA k) (boxB k) (boxB k) k)

def seed : Level 0 :=
  ⟨fun a b c ↦ if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0, by
    intro a b c outside
    dsimp only
    split
    · obtain ⟨rfl,rfl,rfl⟩ := ‹_ ∧ _ ∧ _›
      exact False.elim (outside (by norm_num [InBox, boxA, boxB]))
    · rfl⟩

theorem next_level (k : ℕ) (p : Level k) : ∃ q : Level (k+1), boxLower q.val = p.val := by
  have bound : (k:ℤ)*2 < boxA (k+1) + boxB (k+1) + boxB (k+1) := by
    unfold boxA boxB
    omega
  have mem : p.val ∈ boxSpace (boxA (k+1)) (boxB (k+1)) (boxB (k+1)) k := by
    intro a b c outside
    apply p.property a b c
    unfold InBox boxA boxB at *
    omega
  obtain ⟨q,hq,eq⟩ := box_primitive _ _ _ k bound p.val mem
  exact ⟨⟨q,hq⟩,eq⟩

noncomputable def coefficients : (k : ℕ) → Level k
  | 0 => seed
  | k+1 => (next_level k (coefficients k)).choose

theorem lower_coefficients (k : ℕ) : boxLower (coefficients (k+1)).val = (coefficients k).val :=
  (next_level k (coefficients k)).choose_spec

end Roberts

namespace Roberts

theorem ufd_of_factor_closed {P : Type*} [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] (R : Subring P)
    (closed : ∀ a b : P, a * b ≠ 0 → a * b ∈ R → a ∈ R ∧ b ∈ R) :
    UniqueFactorizationMonoid R := by
  have units (a : R) (h : IsUnit (a : P)) : IsUnit a := by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have mem := (closed a b (hb ▸ one_ne_zero) (hb ▸ R.one_mem)).2
    exact isUnit_iff_exists_inv.mpr ⟨⟨b, mem⟩, Subtype.ext hb⟩
  have dvd (p a : R) (h : (p : P) ∣ (a : P)) : p ∣ a := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨b, hb⟩ := h
    have hne : (a : P) ≠ 0 := fun e ↦ ha (Subtype.ext e)
    have mem := (closed p b (hb ▸ hne) (hb ▸ a.property)).2
    exact ⟨⟨b, mem⟩, Subtype.ext hb⟩
  have wf : IsWellFounded R DvdNotUnit := by
    refine ⟨Subrelation.wf (r := InvImage DvdNotUnit ((↑) : R → P)) ?_
      (InvImage.wf _ (IsWellFounded.wf (α := P) (r := DvdNotUnit)))⟩
    rintro a b ⟨ha, c, hc, h⟩
    exact ⟨fun e ↦ ha (Subtype.ext e), (c : P), fun u ↦ hc (units c u),
      congrArg Subtype.val h⟩
  refine { toIsWellFounded := wf, irreducible_iff_prime := ?_ }
  · intro p
    refine ⟨fun hp ↦ ?_, Prime.irreducible⟩
    have ne : (p : P) ≠ 0 := fun e ↦ hp.ne_zero (Subtype.ext e)
    have irr : Irreducible (p : P) := by
      refine ⟨fun u ↦ hp.not_isUnit (units p u), ?_⟩
      intro a b e
      obtain ⟨ha, hb⟩ := closed a b (e ▸ ne) (e ▸ p.property)
      have h := hp.isUnit_or_isUnit (show p = (⟨a, ha⟩ : R) * ⟨b, hb⟩ from Subtype.ext e)
      exact h.imp (fun u ↦ u.map R.subtype) (fun u ↦ u.map R.subtype)
    refine ⟨hp.ne_zero, hp.not_isUnit, fun a b h ↦ ?_⟩
    exact (irr.prime.dvd_or_dvd (map_dvd R.subtype h)).imp (dvd p a) (dvd p b)

/-- Polynomial families specializing to the identity have a factorial ring of
invariants, since the parameter degrees of two nonzero factors add. -/
theorem ufd_of_polynomial_invariants {P : Type*} [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] (family : P →+* Polynomial P)
    (specialize : ∀ p, (family p).coeff 0 = p) :
    UniqueFactorizationMonoid (family.eqLocus Polynomial.C) := by
  apply ufd_of_factor_closed
  intro a b hn hm
  change family (a * b) = Polynomial.C (a * b) at hm
  have nz (p : P) (h : p ≠ 0) : family p ≠ 0 := by
    intro e
    apply h
    rw [← specialize p, e, Polynomial.coeff_zero]
  have deg := congrArg Polynomial.natDegree hm
  rw [map_mul, Polynomial.natDegree_mul (nz a (left_ne_zero_of_mul hn))
    (nz b (right_ne_zero_of_mul hn)), Polynomial.natDegree_C] at deg
  constructor
  · exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.add_eq_zero_iff.mp deg).1).trans
      (congrArg Polynomial.C (specialize a))
  · exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.add_eq_zero_iff.mp deg).2).trans
      (congrArg Polynomial.C (specialize b))

/-- Base variables are the three fixed coordinates. In the second polynomial
ring, `some i` denotes the moving coordinate yᵢ and `none` denotes v. -/
abbrev Base := MvPolynomial (Fin 3) ℤ
abbrev Ambient := MvPolynomial (Option (Fin 3)) Base

noncomputable def speed : Option (Fin 3) → Base
  | some i => MvPolynomial.X i ^ 3
  | none => (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ 2

noncomputable def translation : Ambient →+* Polynomial Ambient :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i ↦
    Polynomial.C (MvPolynomial.X i) +
      Polynomial.C (MvPolynomial.C (speed i)) * Polynomial.X)

theorem translation_at_zero (p : Ambient) : (translation p).coeff 0 = p := by
  have heq : (Polynomial.evalRingHom 0).comp translation = RingHom.id Ambient := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [translation]
    · intro i
      simp [translation]
  exact (Polynomial.coeff_zero_eq_eval_zero _).trans (DFunLike.congr_fun heq p)

noncomputable abbrev Invariants : Subring Ambient := translation.eqLocus Polynomial.C

theorem invariantRing_ufd : UniqueFactorizationMonoid Invariants :=
  ufd_of_polynomial_invariants translation translation_at_zero

noncomputable def fixed (i : Fin 3) : Invariants :=
  ⟨MvPolynomial.C (MvPolynomial.X i), by
    change translation _ = _
    simp [translation]⟩

theorem fixed_relPrime (i j : Fin 3) (h : i ≠ j) : IsRelPrime (fixed i) (fixed j) := by
  have hp : Prime ((fixed i : Invariants) : Ambient) :=
    (MvPolynomial.prime_C_iff (Option (Fin 3))).mpr MvPolynomial.X_prime
  have rel : IsRelPrime ((fixed i : Invariants) : Ambient) (fixed j : Ambient) := by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro d
    have hd := map_dvd (MvPolynomial.constantCoeff (σ := Option (Fin 3)) (R := Base)) d
    apply h
    simpa [fixed] using hd
  intro d hi hj
  have u := rel (map_dvd Invariants.subtype hi) (map_dvd Invariants.subtype hj)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp u
  have db : (d : Ambient) * b = 1 := hb
  have fixd : translation d = Polynomial.C (d : Ambient) := d.property
  have fixb : translation b = Polynomial.C b := by
    apply mul_left_cancel₀ (a := Polynomial.C (d : Ambient)) (Polynomial.C_ne_zero.mpr u.ne_zero)
    rw [← fixd, ← map_mul, db, map_one, fixd, ← map_mul, db, map_one]
  exact isUnit_iff_exists_inv.mpr ⟨⟨b, fixb⟩, Subtype.ext db⟩

/-- Numerators of the chart coordinates obtained by setting yᵢ to zero. -/
noncomputable def minor (i : Fin 3) (j : Option (Fin 3)) : Invariants :=
  ⟨MvPolynomial.C (speed (some i)) * MvPolynomial.X j -
    MvPolynomial.C (speed j) * MvPolynomial.X (some i), by
    change translation _ = _
    simp only [map_sub, map_mul, translation, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    ring⟩

abbrev Parameters := MvPolynomial (Fin 3 × Option (Fin 3)) Base

noncomputable def baseMap : Base →+* Invariants :=
  MvPolynomial.C.codRestrict Invariants (fun b ↦ by
    change translation (MvPolynomial.C b) = _
    simp [translation])

noncomputable def numerator : Parameters →+* Invariants :=
  MvPolynomial.eval₂Hom baseMap (fun ij ↦ minor ij.1 ij.2)

theorem chart (i : Fin 3) (r : Invariants) :
    ∃ (n : ℕ) (a : Parameters), numerator a = (fixed i) ^ n * r := by
  let K := FractionRing Ambient
  let ι := algebraMap Ambient K
  let s : Ambient := MvPolynomial.C (speed (some i))
  let d : Parameters := MvPolynomial.C (speed (some i))
  let ρ := ι.comp (Invariants.subtype.comp numerator)
  let t := -(ι (MvPolynomial.X (some i))) / ι s
  let ev := Polynomial.eval₂RingHom ι t
  let g := ev.comp translation
  have hs : ι s ≠ 0 := by
    rw [← map_zero ι]
    apply (IsFractionRing.injective Ambient K).ne
    simp [s, speed]
  have hd : ρ d = ι s := by simp [ρ, d, numerator, baseMap, s]
  have var (j) : g (MvPolynomial.X j) * ι s = ρ (MvPolynomial.X (i,j)) := by
    have rhs : ρ (MvPolynomial.X (i,j)) =
        ι s * ι (MvPolynomial.X j) - ι (MvPolynomial.C (speed j)) * ι (MvPolynomial.X (some i)) := by
      simp [ρ, numerator, minor, s]
    rw [rhs]
    have lhs : g (MvPolynomial.X j) = ι (MvPolynomial.X j) + ι (MvPolynomial.C (speed j)) * t := by
      simp [g, ev, translation]
    rw [lhs]
    dsimp only [t]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hs]
    ring
  have clear (p : Ambient) : ∃ (n : ℕ) (a : Parameters), ρ a = (ι s)^n * g p := by
    induction p using MvPolynomial.induction_on with
    | C b =>
      exact ⟨0, MvPolynomial.C b, by simp [g, ev, translation, ρ, numerator, baseMap]⟩
    | add p q hp hq =>
      obtain ⟨n,a,ha⟩ := hp
      obtain ⟨m,b,hb⟩ := hq
      exact ⟨n+m, a*d^m + b*d^n, by simp only [map_add,map_mul,map_pow,ha,hb,hd,pow_add]; ring⟩
    | mul_X p j hp =>
      obtain ⟨n,a,ha⟩ := hp
      exact ⟨n+1, a * MvPolynomial.X (i,j), by
        simp only [map_mul, ha, ← var, pow_succ]; ring⟩
  obtain ⟨n,a,ha⟩ := clear (r : Ambient)
  have gr : g (r : Ambient) = ι (r : Ambient) := by
    change ev (translation (r : Ambient)) = _
    rw [show translation (r : Ambient) = Polynomial.C (r : Ambient) from r.property]
    simp [ev]
  refine ⟨3*n, a, Subtype.ext ((IsFractionRing.injective Ambient K) ?_)⟩
  rw [gr] at ha
  simpa [ρ, s, speed, fixed, pow_mul] using ha

theorem numerator_finiteType : (algebraMap ℤ numerator.range).FiniteType := by
  have h : (algebraMap ℤ Parameters).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have e : numerator.rangeRestrict.comp (algebraMap ℤ Parameters) = algebraMap ℤ numerator.range :=
    RingHom.ext_int _ _
  rw [← e]
  exact h.comp_surjective numerator.rangeRestrict_surjective

end Roberts

namespace Roberts

/-- Coefficient of vᵗ in the normalized degree-n invariant, before inserting
the powers of the fixed variables. -/
noncomputable def table (k : ℕ) : Coefficients := (coefficients k).val

noncomputable def layer (n t : ℕ) : Coefficients :=
  if t ≤ n then
    ((-1 : ℚ) ^ (n-t) * (n.descFactorial (n-t) : ℚ)) • table (n-t)
  else 0

theorem layer_top (n : ℕ) : layer n n = seed.val := by
  simp [layer]; rfl

theorem layer_mem (n t : ℕ) : layer n t ∈ boxSpace (boxA (n-t)) (boxB (n-t)) (boxB (n-t)) (n-t) := by
  unfold layer
  split
  · exact Submodule.smul_mem _ _ (coefficients _).property
  · exact Submodule.zero_mem _

theorem layer_recurrence (n t : ℕ) : boxLower (layer n t) + (t+1 : ℚ) • layer n (t+1) = 0 := by
  by_cases h : t < n
  · have h₁ : t ≤ n := h.le
    have h₂ : t+1 ≤ n := h
    have diff : n-t = (n-(t+1))+1 := by omega
    have rem : n-(n-(t+1)) = t+1 := by omega
    have lower (k : ℕ) : boxLower (table (k+1)) = table k := lower_coefficients k
    simp only [layer, if_pos h₁, if_pos h₂, diff, map_smul, lower,
      pow_succ, Nat.descFactorial_succ, rem, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      smul_smul, ← add_smul]
    convert zero_smul ℚ (table (n-(t+1))) using 2 <;> ring
  · by_cases heq : n = t
    · subst n
      rw [layer_top, lower_degree_zero _ _ _ _ seed.property]
      simp [layer]
    · have h₁ : ¬t ≤ n := by omega
      have h₂ : ¬t+1 ≤ n := by omega
      simp [layer, h₁, h₂]

abbrev MovingExponent := Option (Fin 3) →₀ ℕ

noncomputable def weight (n : ℕ) (m : MovingExponent) : ℚ :=
  layer n (m none) (m (some 0)) (m (some 1)) (m (some 2))

theorem weight_support {n : ℕ} {m : MovingExponent} (h : weight n m ≠ 0) :
    m none ≤ n ∧ InBox (boxA (n-m none)) (boxB (n-m none)) (boxB (n-m none)) (n-m none)
      (m (some 0)) (m (some 1)) (m (some 2)) := by
  constructor
  · by_contra outside
    exact h (by simp [weight, layer, outside])
  · by_contra outside
    exact h (layer_mem n (m none) _ _ _ outside)

noncomputable def weightPolynomial (n : ℕ) : MvPolynomial (Option (Fin 3)) ℚ := by
  classical
  let bound : MovingExponent := Finsupp.equivFunOnFinite.symm (fun _ ↦ n)
  refine AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (Finset.Icc 0 bound) (weight n) ?_)
  intro m hm
  obtain ⟨ht, _, _, _, _, _, _, hd⟩ := weight_support hm
  refine Finset.mem_Icc.mpr ⟨bot_le, fun i ↦ ?_⟩
  change m i ≤ n
  cases i with
  | none => exact ht
  | some j =>
    fin_cases j
    · change m (some 0) ≤ n; omega
    · change m (some 1) ≤ n; omega
    · change m (some 2) ≤ n; omega

theorem weight_coeff (n : ℕ) (m : MovingExponent) :
    (weightPolynomial n).coeff m = weight n m := rfl

theorem weight_balance (n : ℕ) (m : MovingExponent) :
    ∑ j : Option (Fin 3), weight n (m + Finsupp.single j 1) * ((m j : ℚ)+1) = 0 := by
  classical
  have eq := congrFun (congrFun (congrFun (layer_recurrence n (m none)) (m (some 0)))
    (m (some 1))) (m (some 2))
  dsimp [boxLower, lowerCoeffs] at eq
  simp [weight, Fintype.sum_option, Fin.sum_univ_three, Finsupp.single_apply]
  push_cast at eq
  linear_combination eq

end Roberts

namespace Roberts

/-- A single denominator can be cleared for all coefficients of a
fixed witness. The resulting nonzero integer is enough for the ideal chain. -/
theorem integer_weights (n : ℕ) :
    ∃ (d : ℤ) (w : MvPolynomial (Option (Fin 3)) ℤ), d ≠ 0 ∧
      ∀ m, ((w.coeff m : ℤ) : ℚ) = d * weight n m := by
  letI : Algebra (MvPolynomial (Option (Fin 3)) ℤ) (MvPolynomial (Option (Fin 3)) ℚ) :=
    MvPolynomial.algebraMvPolynomial
  let S := (nonZeroDivisors ℤ).map (MvPolynomial.C (σ := Option (Fin 3)))
  obtain ⟨⟨w, s⟩, he⟩ := IsLocalization.surj S (weightPolynomial n)
  obtain ⟨d, hd, heq⟩ := s.property
  refine ⟨d, w, nonZeroDivisors.ne_zero hd, fun m ↦ ?_⟩
  rw [← heq] at he
  have ec := congrArg (MvPolynomial.coeff m) he.symm
  change ((MvPolynomial.map (Int.castRingHom ℚ) w).coeff m) =
    (weightPolynomial n * MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C d)).coeff m at ec
  rw [MvPolynomial.coeff_map, MvPolynomial.map_C, mul_comm, MvPolynomial.coeff_C_mul,
    weight_coeff] at ec
  exact ec

def available (n : ℕ) (m : MovingExponent) (i : Fin 3) : ℕ :=
  2 * (n - m none) + if i = 0 then 1 else 0

noncomputable def residual (n : ℕ) (m : MovingExponent) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ available n m i - 3 * m (some i))

theorem weight_room {n : ℕ} {m : MovingExponent} (h : weight n m ≠ 0) (i : Fin 3) :
    3 * m (some i) ≤ available n m i := by
  obtain ⟨ht, box⟩ := weight_support h
  obtain ⟨_, ha, _, hb, _, hc, _⟩ := box
  unfold boxA at ha
  unfold boxB at hb hc
  fin_cases i
  · change 3 * m (some 0) ≤ 2 * (n - m none) + 1; omega
  · change 3 * m (some 1) ≤ 2 * (n - m none) + 0; omega
  · change 3 * m (some 2) ≤ 2 * (n - m none) + 0; omega

noncomputable def speedExponent : Option (Fin 3) → (Fin 3 →₀ ℕ)
  | some i => Finsupp.single i 3
  | none => Finsupp.equivFunOnFinite.symm (fun _ ↦ 2)

theorem residual_step {n : ℕ} (m : MovingExponent) (j : Option (Fin 3))
    (h : weight n (m + Finsupp.single j 1) ≠ 0) :
    speedExponent j + residual n (m + Finsupp.single j 1) = residual n m := by
  ext i
  have room := weight_room h i
  have ht := (weight_support h).1
  cases j with
  | none =>
    change 2 + (available n _ i - 3 * _) = available n m i - 3 * _
    simp [available, Finsupp.single_apply] at room ht ⊢
    omega
  | some l =>
    by_cases hl : l = i
    · subst l
      simp [speedExponent, residual, available, Finsupp.single_apply] at room ⊢
      omega
    · simp [speedExponent, residual, available, Finsupp.single_apply, hl, Ne.symm hl] at *

end Roberts

namespace Roberts

noncomputable def velocity : Derivation Base Ambient Ambient :=
  MvPolynomial.mkDerivation Base (fun i ↦ MvPolynomial.C (speed i))

theorem derivative_translation (p : Ambient) :
    (translation p).derivative = translation (velocity p) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    simp [translation, MvPolynomial.derivation_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hv : velocity (MvPolynomial.X j) = MvPolynomial.C (speed j) :=
      MvPolynomial.mkDerivation_X Base _ j
    have ht : (translation (MvPolynomial.X j)).derivative =
        translation (MvPolynomial.C (speed j)) := by simp [translation]
    rw [map_mul, Polynomial.derivative_mul, hp, ht, velocity.leibniz, hv]
    simp only [smul_eq_mul, map_add, map_mul]
    ring

theorem mem_invariants_iff_velocity (p : Ambient) : p ∈ Invariants ↔ velocity p = 0 := by
  change translation p = Polynomial.C p ↔ _
  constructor
  · intro h
    have hz := derivative_translation p
    rw [h, Polynomial.derivative_C] at hz
    simpa [translation_at_zero] using congrArg (fun P : Polynomial Ambient ↦ P.coeff 0) hz.symm
  · intro h
    have hz : (translation p).derivative = 0 := by rw [derivative_translation, h, map_zero]
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp [translation_at_zero]
    | succ n =>
      have h' := congrArg (fun Q : Polynomial Ambient ↦ Q.coeff n) hz
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h'
      have hn : (n : Ambient)+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa using (mul_eq_zero.mp h').resolve_right hn

theorem velocity_eq_sum (p : Ambient) :
    velocity p = ∑ i, MvPolynomial.C (speed i) * MvPolynomial.pderiv i p := by
  classical
  have h : velocity = ∑ i, (MvPolynomial.C (speed i) : Ambient) • MvPolynomial.pderiv i := by
    apply MvPolynomial.derivation_ext
    intro j
    cases j with
    | none => simp [velocity, MvPolynomial.mkDerivation_X, Fintype.sum_option, Fin.sum_univ_three, Pi.single_apply]
    | some i => fin_cases i <;> simp +decide [velocity, MvPolynomial.mkDerivation_X, Fintype.sum_option,
        Fin.sum_univ_three, Pi.single_apply]
  rw [h]
  simp [Fintype.sum_option, Fin.sum_univ_three]

noncomputable def testExponent : Fin 3 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2

theorem speed_coeff (j : Option (Fin 3)) (p : Base) :
    (speed j * p).coeff testExponent = if j = none then p.coeff 0 else 0 := by
  classical
  cases j with
  | none =>
    have h : speed none = MvPolynomial.monomial testExponent 1 := by
      unfold speed testExponent
      rw [mul_pow, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp
    simp [h, MvPolynomial.coeff_monomial_mul']
  | some i =>
    have hn : ¬ Finsupp.single i 3 ≤ testExponent := by
      intro h
      have h' := h i
      fin_cases i <;> simp +decide [testExponent, Finsupp.single_apply] at h'
    simp [speed, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', hn]

theorem pure_power_coeff_zero (p : Invariants) (n : ℕ) :
    (((p : Ambient).coeff (Finsupp.single none (n+1))).coeff 0) = 0 := by
  classical
  have h := (mem_invariants_iff_velocity _).mp p.property
  rw [velocity_eq_sum, Fintype.sum_option] at h
  have h' := congrArg (fun q : Ambient ↦ (q.coeff (Finsupp.single none n)).coeff testExponent) h
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    speed_coeff, reduceIte, Option.some_ne_none, if_false, Finset.sum_const_zero, add_zero,
    MvPolynomial.coeff_zero] at h'
  rw [MvPolynomial.coeff_pderiv, ← Finsupp.single_add, Finsupp.single_eq_same] at h'
  have e : ((n : Base)+1) = MvPolynomial.C ((n : ℤ)+1) := by simp
  rw [e, mul_comm, MvPolynomial.coeff_C_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left (by omega)

end Roberts

namespace Roberts

open Polynomial

/-- Bounds on the coefficient of x give an increasing chain of ideals as soon
as every specialized constant coefficient is a scalar in the v-coordinate. -/
theorem not_noetherian_of_specialization {R : Type*} [CommRing R]
    (f : R →+* Polynomial (Polynomial ℤ))
    (scalar : ∀ r, ∃ a : ℤ, (f r).coeff 0 = C a)
    (unbounded : ∀ n : ℕ, ∃ r, (f r).coeff 0 = 0 ∧ n < ((f r).coeff 1).natDegree) :
    ¬ IsNoetherianRing R := by
  let ideals (n : ℕ) : Ideal R :=
    { carrier := {r | (f r).coeff 0 = 0 ∧ ((f r).coeff 1).natDegree ≤ n}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change _ = _ ∧ _ ≤ _
        rw [map_add, coeff_add, coeff_add, ha.1, hb.1, add_zero]
        exact ⟨rfl, natDegree_add_le_of_degree_le ha.2 hb.2⟩
      smul_mem' := by
        intro a b hb
        obtain ⟨t, ht⟩ := scalar a
        change (f (a*b)).coeff 0 = 0 ∧ ((f (a*b)).coeff 1).natDegree ≤ n
        rw [map_mul, mul_coeff_zero, mul_coeff_one, ht, hb.1, mul_zero, mul_zero, add_zero]
        exact ⟨rfl, (natDegree_C_mul_le ..).trans hb.2⟩ }
  let chain : ℕ →o Ideal R := ⟨ideals, fun _ _ h _ hr ↦ ⟨hr.1, hr.2.trans h⟩⟩
  intro h
  obtain ⟨n, stable⟩ := monotone_stabilizes_iff_noetherian.mpr h chain
  obtain ⟨r, hz, hd⟩ := unbounded n
  have hr : r ∈ chain ((f r).coeff 1).natDegree := ⟨hz, le_rfl⟩
  rw [← stable _ hd.le] at hr
  exact hd.not_ge hr.2

end Roberts

namespace Roberts

noncomputable def projectY : Ambient →+* Polynomial Base :=
  (Polynomial.mapRingHom MvPolynomial.constantCoeff).comp
    (MvPolynomial.optionEquivLeft Base (Fin 3)).toRingEquiv.toRingHom

theorem projectY_coeff (p : Ambient) (n : ℕ) :
    (projectY p).coeff n = p.coeff (Finsupp.single none n) := by
  change ((MvPolynomial.optionEquivLeft Base (Fin 3) p).map MvPolynomial.constantCoeff).coeff n = _
  rw [Polynomial.coeff_map]
  change MvPolynomial.coeff 0 _ = _
  rw [MvPolynomial.optionEquivLeft_coeff_coeff]
  congr 1

noncomputable def xAxis : Base →+* Polynomial (Polynomial ℤ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i ↦ if i = 0 then Polynomial.X else 0)

noncomputable def specialize : Ambient →+* Polynomial (Polynomial ℤ) :=
  (Polynomial.eval₂RingHom xAxis (Polynomial.C Polynomial.X)).comp projectY

theorem origin_identity :
    Polynomial.constantCoeff.comp specialize =
      ((Polynomial.mapRingHom MvPolynomial.constantCoeff).comp projectY) := by
  have hx : Polynomial.constantCoeff.comp xAxis =
      Polynomial.C.comp (MvPolynomial.constantCoeff (σ := Fin 3) (R := ℤ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [xAxis]
    · intro i; by_cases h : i = 0 <;> simp [xAxis, h]
  have h : Polynomial.constantCoeff.comp (Polynomial.eval₂RingHom xAxis
      (Polynomial.C Polynomial.X)) = Polynomial.mapRingHom MvPolynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa using DFunLike.congr_fun hx a
    · simp
  exact congrArg (fun f ↦ f.comp projectY) h

theorem specialize_scalar (p : Invariants) :
    ∃ z : ℤ, (specialize (p : Ambient)).coeff 0 = Polynomial.C z := by
  let q := (projectY (p : Ambient)).map (MvPolynomial.constantCoeff (σ := Fin 3) (R := ℤ))
  have h : (specialize (p : Ambient)).coeff 0 = q := DFunLike.congr_fun origin_identity (p : Ambient)
  refine ⟨q.coeff 0, h.trans (Polynomial.ext fun n ↦ ?_)⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
    simpa [q, projectY_coeff, MvPolynomial.constantCoeff_eq] using pure_power_coeff_zero p n

end Roberts

open CategoryTheory CategoryTheory.Limits

namespace Roberts

universe u

/-- For the explicit ring of invariants the existence of the diagram in the
question forces Noetherianity, even after lifting the example to any universe. -/
theorem noetherian_of_diagram
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{u})
    (c : Cocone F) (hc : IsColimit c) (e : c.pt ≅ CommRingCat.of (ULift.{u} Invariants))
    (stages : ∀ k, IsDomain (F.obj k) ∧ UniqueFactorizationMonoid (F.obj k) ∧
      IsNoetherianRing (F.obj k)) : IsNoetherianRing Invariants := by
  let A := ULift.{u} numerator.range
  let R := ULift.{u} Invariants
  let ea : A ≃+* numerator.range := ULift.ringEquiv
  let er : R ≃+* Invariants := ULift.ringEquiv
  have : IsDomain R := er.injective.isDomain er.toRingHom
  let j := er.symm.toRingHom.comp (numerator.range.subtype.comp ea.toRingHom)
  let x (i : Fin 3) : A := ea.symm ⟨fixed i, MvPolynomial.C (MvPolynomial.X i), by
    simp [numerator, fixed, baseMap]; rfl⟩
  have hx (i) : er (j (x i)) = fixed i := rfl
  have fi := (RingHom.FiniteType.of_surjective ea.symm.toRingHom ea.symm.surjective).comp
    (numerator_finiteType.comp (RingHom.FiniteType.of_surjective
      (ULift.ringEquiv.{0,u} (R := ℤ)).toRingHom ULift.ringEquiv.surjective))
  have fpeq : ea.symm.toRingHom.comp ((algebraMap ℤ numerator.range).comp
      (ULift.ringEquiv.{0,u} (R := ℤ)).toRingHom) =
      (CommRingCat.isInitial.to (CommRingCat.of A)).hom :=
    congrArg CommRingCat.Hom.hom (CommRingCat.isInitial.hom_ext (CommRingCat.ofHom _) _)
  rw [fpeq] at fi
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have hcharts (i : Fin 3) (r : R) : ∃ (n : ℕ) (a : A), j a = j (x i) ^ n * r := by
    obtain ⟨n, p, hp⟩ := chart i (er r)
    refine ⟨n, ea.symm (numerator.rangeRestrict p), er.injective ?_⟩
    rw [map_mul, map_pow, hx]
    exact hp
  have : IsNoetherianRing R := by
    apply TwoCharts.noetherian_of_filtered_colimit (RingHom.FinitePresentation.of_finiteType.mp fi)
      j (er.symm.injective.comp (Subtype.val_injective.comp ea.injective)) (x 0) (x 1)
      _ _ _ F c hc e stages
    · intro h
      have h' := congrArg (fun z ↦ (er z : Ambient)) h
      simpa [hx, fixed] using h'
    · intro d hd₁ hd₂
      have u := fixed_relPrime 0 1 (by decide) (hx 0 ▸ map_dvd er hd₁) (hx 1 ▸ map_dvd er hd₂)
      exact (isUnit_map_iff er d).mp u
    · intro r
      obtain ⟨m,a,ha⟩ := hcharts 0 r
      obtain ⟨n,b,hb⟩ := hcharts 1 r
      exact ⟨m,n,a,b,ha,hb⟩
  exact isNoetherianRing_of_ringEquiv R er

end Roberts

namespace Roberts

noncomputable def weightedWitness (n : ℕ) (w : MvPolynomial (Option (Fin 3)) ℤ) : Ambient := by
  classical
  refine AddMonoidAlgebra.ofCoeff (Finsupp.onFinset w.support
    (fun m ↦ MvPolynomial.monomial (residual n m) (w.coeff m)) ?_)
  intro m h
  exact MvPolynomial.mem_support_iff.mpr (fun hz ↦ h (by simp [hz]))

theorem witness_coeff (n : ℕ) (w : MvPolynomial (Option (Fin 3)) ℤ) (m : MovingExponent) :
    (weightedWitness n w).coeff m = MvPolynomial.monomial (residual n m) (w.coeff m) := rfl

theorem speed_as_monomial (j : Option (Fin 3)) :
    speed j = MvPolynomial.monomial (speedExponent j) 1 := by
  cases j with
  | some i => exact MvPolynomial.X_pow_eq_monomial
  | none =>
    have eq : speedExponent none = testExponent := by
      ext i
      fin_cases i <;> simp +decide [speedExponent, testExponent]
    simp [eq, speed, testExponent, mul_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul]

theorem witness_invariant (n : ℕ) (d : ℤ) (w : MvPolynomial (Option (Fin 3)) ℤ)
    (hw : ∀ m, ((w.coeff m : ℤ) : ℚ) = d * weight n m) :
    weightedWitness n w ∈ Invariants := by
  classical
  apply (mem_invariants_iff_velocity _).mpr
  apply MvPolynomial.ext
  intro m
  rw [velocity_eq_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero]
  have balance : ∑ j : Option (Fin 3), w.coeff (m + Finsupp.single j 1) * ((m j : ℤ)+1) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hw, mul_assoc]
    rw [← Finset.mul_sum, weight_balance, mul_zero]
  have term (j : Option (Fin 3)) :
      (MvPolynomial.C (speed j) * MvPolynomial.pderiv j (weightedWitness n w)).coeff m =
      MvPolynomial.monomial (residual n m) (w.coeff (m + Finsupp.single j 1) * ((m j : ℤ)+1)) := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv, witness_coeff]
    by_cases hz : weight n (m + Finsupp.single j 1) = 0
    · have hwz : w.coeff (m + Finsupp.single j 1) = 0 := by
        exact_mod_cast (show ((w.coeff (m + Finsupp.single j 1) : ℤ) : ℚ) = 0 by rw [hw, hz, mul_zero])
      simp [hwz]
    · have ec : ((m j : Base)+1) = MvPolynomial.C ((m j : ℤ)+1) := by simp
      rw [← mul_assoc, speed_as_monomial, MvPolynomial.monomial_mul, one_mul, residual_step m j hz,
        ec, mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
  simp_rw [term]
  rw [← map_sum, balance, map_zero]

theorem weight_on_axis (n t : ℕ) :
    weight n (Finsupp.single none t) = if t = n then 1 else 0 := by
  classical
  by_cases ht : t = n
  · subst t
    simp [weight, layer_top, seed, Finsupp.single_apply]
  · rw [if_neg ht]
    by_contra hn
    obtain ⟨hle, box⟩ := weight_support hn
    have hd := box.2.2.2.2.2.2
    simp [Finsupp.single_apply] at hle hd
    omega

theorem witness_axis (n : ℕ) (d : ℤ) (w : MvPolynomial (Option (Fin 3)) ℤ)
    (hw : ∀ m, ((w.coeff m : ℤ) : ℚ) = d * weight n m) :
    projectY (weightedWitness n w) = Polynomial.monomial n (MvPolynomial.C d * MvPolynomial.X 0) := by
  classical
  apply Polynomial.ext
  intro t
  rw [projectY_coeff, witness_coeff, Polynomial.coeff_monomial]
  have ht := hw (Finsupp.single none t)
  rw [weight_on_axis] at ht
  by_cases eq : t = n
  · subst t
    have hd : w.coeff (Finsupp.single none n) = d := by exact_mod_cast (show
      ((w.coeff (Finsupp.single none n) : ℤ) : ℚ) = d by simpa using ht)
    have ex : residual n (Finsupp.single none n) = Finsupp.single 0 1 := by
      ext i
      by_cases hi : i = 0 <;> simp [residual, available, Finsupp.single_apply, hi, Ne.symm, eq_comm]
    simp only [hd, ex, if_true, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  · have hz : w.coeff (Finsupp.single none t) = 0 := by exact_mod_cast (show
      ((w.coeff (Finsupp.single none t) : ℤ) : ℚ) = 0 by simpa [eq] using ht)
    simp [eq, Ne.symm eq, hz]

theorem invariantRing_not_noetherian : ¬ IsNoetherianRing Invariants := by
  apply not_noetherian_of_specialization (specialize.comp Invariants.subtype) specialize_scalar
  intro k
  obtain ⟨d,w,hd,hw⟩ := integer_weights (k+1)
  refine ⟨⟨_, witness_invariant (k+1) d w hw⟩, ?_⟩
  change (specialize (weightedWitness (k+1) w)).coeff 0 = 0 ∧
    k < ((specialize (weightedWitness (k+1) w)).coeff 1).natDegree
  have eq : specialize (weightedWitness (k+1) w) =
      Polynomial.C (Polynomial.C d * Polynomial.X^(k+1)) * Polynomial.X := by
    simp [specialize, witness_axis _ _ _ hw, Polynomial.eval₂_monomial, xAxis, map_pow, map_mul]
    ring
  rw [eq]
  simp only [Polynomial.coeff_C_mul_X, if_neg Nat.zero_ne_one, if_true,
    Polynomial.natDegree_C_mul_X_pow _ _ hd, Nat.lt_succ_self, and_self]

end Roberts

open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470348.main) := by
  intro all
  specialize all (ULift Roberts.Invariants)
  have presentation := all (ULift.ringEquiv.injective.isDomain ULift.ringEquiv.toRingHom)
    (ULift.ringEquiv.symm.toMulEquiv.uniqueFactorizationMonoid Roberts.invariantRing_ufd)
    (fun h ↦ Roberts.invariantRing_not_noetherian
      (isNoetherianRing_of_ringEquiv _ ULift.ringEquiv))
  obtain ⟨J,cat,filt,F,c,stages,⟨hc⟩,⟨iso⟩⟩ := presentation
  exact Roberts.invariantRing_not_noetherian (Roberts.noetherian_of_diagram F c hc iso stages)
