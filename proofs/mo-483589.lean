import OMAStatements.S_mo_483589
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ULift

open Matrix Module Module.End Polynomial Filter Matrix.SpecialLinearGroup
open scoped MatrixGroups Kronecker Topology

namespace OMA.MO483589

-- A nonidentity operator of prime order in cross characteristic has a primitive eigenvalue.
lemma exists_nontrivial_eigenvalue {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {p : ℕ} (hp : (p : K) ≠ 0) (f : End K V) (hpow : f ^ p = 1) (hne : f ≠ 1) :
    ∃ a : K, f.HasEigenvalue a ∧ a ≠ 1 := by
  have hf : f.IsSemisimple := isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (1 : K) hp one_ne_zero).squarefree (by simp [hpow])
  by_contra! h
  apply hne
  have hs : (f - 1).IsSemisimple := by
    simpa using (isSemisimple_sub_algebraMap_iff (f := f) (μ := (1 : K))).2 hf
  apply sub_eq_zero.mp
  apply hs.eq_zero_iff_forall_eigenvalue.mpr
  intro a ha
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨he, hv0⟩ := hasEigenvector_iff.mp hv
  replace he := mem_eigenspace_iff.mp he
  have hfv : f.HasEigenvalue (a + 1) := hasEigenvalue_of_hasEigenvector
    (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (by
      simpa [sub_eq_iff_eq_add, add_smul] using he), hv0⟩)
  exact add_right_cancel (by simpa using h (a + 1) hfv : a + 1 = 0 + 1)

lemma pow_eigenvector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : End K V} {a : K} {v : V} (hv : f v = a • v) (n : ℕ) :
    (f ^ n) v = a ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]

lemma many_eigenvalues {K V H : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group H]
    {p : ℕ} [Fact p.Prime] (hp : (p : K) ≠ 0) {m : ℕ}
    (e : Fin m → ℕ) (he : Function.Injective e) (hep : ∀ i, e i < p)
    (ρ : H →* (End K V)ˣ) (x : H) (hx : x ^ p = 1)
    (t : Fin m → H) (ht : ∀ i, x * t i = t i * x ^ e i)
    (hne : ρ x ≠ 1) : m ≤ finrank K V := by
  let f : End K V := (ρ x).val
  have hunit : ρ x ^ p = 1 := by rw [← map_pow, hx, map_one]
  have hpow : f ^ p = 1 := by simpa [f] using congrArg Units.val hunit
  have hfn : f ≠ 1 := fun h => hne (Units.ext h)
  obtain ⟨a, ha, ha1⟩ := exists_nontrivial_eigenvalue hp f hpow hfn
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨heig, hv0⟩ := hasEigenvector_iff.mp hv
  replace heig := mem_eigenspace_iff.mp heig
  have hap : a ^ p = 1 := by
    have h := pow_eigenvector heig p
    rw [hpow, Module.End.one_apply] at h
    apply smul_left_injective K hv0
    simpa using h.symm
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, (Fact.out : p.Prime).ne_zero] at hap
  let au : Kˣ := Units.mk0 a ha0
  have hau : orderOf au = p := orderOf_eq_prime (Units.ext (by simpa [au] using hap))
    (fun h => ha1 (congrArg Units.val h))
  have hinj : Function.Injective fun i => a ^ e i := by
    intro i j hij
    have hi : au ^ e i = au ^ e j := Units.ext hij
    have hmod := (pow_eq_pow_iff_modEq.mp hi)
    rw [hau] at hmod
    exact he (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (hep i), Nat.mod_eq_of_lt (hep j)] using hmod)
  let w : Fin m → V := fun i => (ρ (t i)).val v
  have hw : ∀ i, f.HasEigenvector (a ^ e i) (w i) := by
    intro i
    have h := congrArg (fun b : H => (ρ b).val v) (ht i)
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Module.End.mul_apply] at h
    change f (w i) = (ρ (t i)).val ((f ^ e i) v) at h
    rw [pow_eigenvector heig, map_smul] at h
    refine hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr h, ?_⟩
    intro hz
    apply hv0
    have hc := congrArg (fun z : V => (ρ (t i))⁻¹ |>.val z) hz
    simpa [w, ← Module.End.mul_apply, ← Units.val_mul] using hc
  simpa using (f.eigenvectors_linearIndependent' _ hinj w hw).fintype_card_le_finrank

-- Matrix identities in the two special linear groups.
def upper {F : Type*} [CommRing F] (a : F) : SL(2, F) :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

def turn {F : Type*} [CommRing F] : SL(2, F) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

def centerInvolution {F : Type*} [CommRing F] : SL(2, F) :=
  ⟨scalar _ (-1), by simp [Matrix.scalar_apply, Matrix.det_diagonal]⟩

lemma upper_mul {F : Type*} [CommRing F] (a b : F) :
    upper a * upper b = upper (a + b) := by
  apply Subtype.ext
  change !![1, a; 0, 1] * !![1, b; 0, 1] = !![1, a + b; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma upper_pow {F : Type*} [CommRing F] (a : F) (n : ℕ) :
    upper a ^ n = upper ((n : F) * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_one, upper]
  | succ n ih => rw [pow_succ, ih, upper_mul, Nat.cast_succ, add_mul, one_mul]

lemma upper_diag {F : Type*} [Field F] (a : F) (ha : a ≠ 0) :
    upper (1 : F) * diag2 a⁻¹ (inv_ne_zero ha) =
      diag2 a⁻¹ (inv_ne_zero ha) * upper (a ^ 2) := by
  apply Subtype.ext
  change !![1, 1; 0, 1] * (diag2 a⁻¹ (inv_ne_zero ha)).val =
    (diag2 a⁻¹ (inv_ne_zero ha)).val * !![1, a ^ 2; 0, 1]
  rw [diag2_coe']
  ext i j; fin_cases i <;> fin_cases j
  <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, ← mul_assoc, ha]

lemma centerInvolution_central {F : Type*} [CommRing F] :
    (centerInvolution : SL(2,F)) ∈ Subgroup.center SL(2,F) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact (Matrix.scalar_commute (-1) (Commute.all _) _).eq.symm

lemma centerInvolution_sq {F : Type*} [CommRing F] :
    (centerInvolution : SL(2,F)) ^ 2 = 1 := by
  apply Subtype.ext
  change (Matrix.scalar (Fin 2) (-1 : F)) ^ 2 = 1
  rw [← map_pow, neg_sq, one_pow, map_one]

lemma centerInvolution_ne {F : Type*} [CommRing F] (h : (-1 : F) ≠ 1) :
    (centerInvolution : SL(2,F)) ≠ 1 := by
  intro he
  apply h
  simpa [centerInvolution, Matrix.scalar_apply, Matrix.one_apply] using
    congrArg (fun g : SL(2,F) => g.val 0 0) he

lemma center_killed {F H : Type*} [CommRing F] [Group H] (ρ : SL(2,F) →* H)
    (h : ρ (upper 1) = 1) : ρ centerInvolution = 1 := by
  have hmat : (upper (1 : F) * (turn * upper 1 * turn⁻¹) * upper 1) ^ 2 =
      centerInvolution := by
    have hturn : (turn : SL(2,F))⁻¹ = ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩ := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change !![0, -1; 1, 0] * !![0, 1; -1, 0] = (1 : Matrix (Fin 2) (Fin 2) F)
      ext i j; fin_cases i <;> fin_cases j
      <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hturn, pow_two]
    apply Subtype.ext
    change (!![(1 : F), 1; 0, 1] * (!![0, -1; 1, 0] * !![1, 1; 0, 1] * !![0, 1; -1, 0]) *
      !![1, 1; 0, 1]) * (!![1, 1; 0, 1] * (!![0, -1; 1, 0] * !![1, 1; 0, 1] *
      !![0, 1; -1, 0]) * !![1, 1; 0, 1]) = Matrix.scalar (Fin 2) (-1)
    ext i j; fin_cases i <;> fin_cases j
    <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  rw [← hmat]
  simp [h]

-- The Kronecker product encodes conjugation on the space of square matrices.
def adjointMatrix (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    GL n R →* Matrix (n × n) (n × n) R where
  toFun g := g⁻¹.val.transpose ⊗ₖ g.val
  map_one' := by
    change (1 : Matrix n n R).transpose ⊗ₖ (1 : Matrix n n R) = 1
    rw [transpose_one, one_kronecker_one]
  map_mul' g h := by
    change ((g * h)⁻¹ : GL n R).val.transpose ⊗ₖ (g.val * h.val) =
      (g⁻¹.val.transpose ⊗ₖ g.val) * (h⁻¹.val.transpose ⊗ₖ h.val)
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul, mul_kronecker_mul]

def adjointGL (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    GL n R →* GL (n × n) R := (adjointMatrix n R).toHomUnits

lemma adjointGL_eq_one_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : GL n R) : adjointGL n R g = 1 ↔ g ∈ Subgroup.center (GL n R) := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff]
    intro k
    have h := congrArg (fun U : GL (n × n) R => U.val *ᵥ k.val.vec) hg
    change (g⁻¹.val.transpose ⊗ₖ g.val) *ᵥ k.val.vec = (1 : Matrix _ _ R) *ᵥ k.val.vec at h
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, Matrix.one_mulVec] at h
    have h' := congrArg (fun X : Matrix n n R => X * g.val) (Matrix.vec_inj.mp h)
    apply Units.ext
    change g.val * k.val * g⁻¹.val * g.val = k.val * g.val at h'
    have hcancel : g⁻¹.val * g.val = 1 := g.inv_val
    rw [Matrix.mul_assoc (g.val * k.val), hcancel, Matrix.mul_one] at h'
    exact h'.symm
  · intro hg
    rw [GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨r, rfl⟩ := hg
    apply Units.ext
    change ((GeneralLinearGroup.scalar n r)⁻¹).val.transpose ⊗ₖ
      (GeneralLinearGroup.scalar n r).val = 1
    rw [← map_inv, GeneralLinearGroup.coe_scalar, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
    simp [Matrix.scalar_apply, Matrix.diagonal_kronecker_diagonal,
      ← Units.val_mul]

def adjointPGL (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    PGL(n,R) →* GL (n × n) R :=
  ProjGenLinGroup.lift (adjointGL n R) (by
    apply MonoidHom.ext
    intro r
    change adjointGL n R (GeneralLinearGroup.scalar n r) = 1
    apply (adjointGL_eq_one_iff _).2
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨r, rfl⟩)

lemma adjointPGL_injective {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    Function.Injective (adjointPGL n R) := by
  apply (injective_iff_map_eq_one _).2
  intro g
  refine ProjGenLinGroup.induction_on g fun k hk => ?_
  exact ProjGenLinGroup.mk_eq_one.2 ((adjointGL_eq_one_iff k).1 hk)

-- An operator of invertible finite order cannot first become trivial in the residue field.
lemma torsion_lift {R n : Type*} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]
    (p : ℕ) (hp : (p : IsLocalRing.ResidueField R) ≠ 0) (A : GL n R)
    (hpow : A ^ p = 1) (hred : GeneralLinearGroup.map (IsLocalRing.residue R) A = 1) :
    A = 1 := by
  let f := IsLocalRing.residue R
  have hA : f.mapMatrix A.val = 1 := congrArg Units.val hred
  have hpow' : A.val ^ p = 1 := by simpa using congrArg Units.val hpow
  let B := ∑ i ∈ Finset.range p, A.val ^ i
  have hB : f.mapMatrix B = (p : IsLocalRing.ResidueField R) • (1 : Matrix n n _) := by
    dsimp only [B]
    rw [map_sum]
    simp only [map_pow, hA, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hdet : IsUnit B.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit B.det).mp
    change f B.det ≠ 0
    rw [RingHom.map_det, hB, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hp
  have hgeom : B * (A.val - 1) = 0 := by
    simpa [B, hpow'] using geom_sum_mul A.val p
  obtain ⟨u, hu⟩ := (B.isUnit_iff_isUnit_det).2 hdet
  rw [← hu] at hgeom
  have hz := congrArg (fun X : Matrix n n R => (↑u⁻¹ : Matrix n n R) * X) hgeom
  apply Units.ext
  exact sub_eq_zero.mp (by simpa [← Matrix.mul_assoc, ← Units.val_mul] using hz)

lemma eq_of_localizations {R : Type*} [CommRing R] {a b : R}
    (h : ∀ (P : Ideal R) [P.IsPrime],
      algebraMap R (Localization.AtPrime P) a = algebraMap R (Localization.AtPrime P) b) :
    a = b := by
  by_contra hn
  have hnon : Ideal.torsionOf R R (a - b) ≠ ⊤ :=
    fun ht => hn (sub_eq_zero.mp ((Ideal.torsionOf_eq_top_iff R _).mp ht))
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hnon
  letI : P.IsMaximal := hP
  have hzero : algebraMap R (Localization.AtPrime P) (a - b) = 0 := by
    rw [map_sub, h P, sub_self]
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp hzero
  exact s.property (hle ((Ideal.mem_torsionOf_iff _ _).mpr (by simpa [smul_eq_mul] using hs)))

lemma gl_eq_one_of_localizations {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : GL n R) (h : ∀ (P : Ideal R) [P.IsPrime],
      GeneralLinearGroup.map (algebraMap R (Localization.AtPrime P)) A = 1) : A = 1 := by
  apply Units.ext
  ext i j
  apply eq_of_localizations
  intro P inst
  letI : P.IsPrime := inst
  let f := algebraMap R (Localization.AtPrime P)
  have h' : f.mapMatrix A.val = 1 := congrArg Units.val (h P)
  have h'' := congrArg (fun M : Matrix n n (Localization.AtPrime P) => M i j) (h'.trans (map_one f.mapMatrix).symm)
  exact h''

-- Any universal logarithmic bound eventually falls below the dimension obstruction.
lemma choose_large (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, 4 ≤ n ∧ (∀ (N d : ℕ), 2 ≤ N → N ≤ (4 * n) ^ 8 →
      (d : ℝ) ≤ C * Real.log (N : ℝ) → (d ^ 2 + 1) ^ 2 < n) := by
  let A := 16 * C + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have he := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show 0 < 1 / (2 * A ^ 4) by positivity)
  have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have hs := tendsto_natCast_atTop_atTop.eventually (he.and hlog)
  obtain ⟨n, hn, hest, hln⟩ := ((eventually_ge_atTop (4 : ℕ)).and hs).exists
  refine ⟨n, hn, ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h4n : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hln4 : Real.log 4 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h4n
  intro N d hN hbound hd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNle : (N : ℝ) ≤ (4 * (n : ℝ)) ^ 8 := by exact_mod_cast hbound
  have hNlog : Real.log (N : ℝ) ≤ 16 * Real.log n := by
    calc
      Real.log (N : ℝ) ≤ Real.log ((4 * (n : ℝ)) ^ 8) := Real.log_le_log hN0 hNle
      _ = 8 * (Real.log 4 + Real.log n) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) hn0.ne']
        norm_num
      _ ≤ 16 * Real.log n := by linarith
  have hd' : (d : ℝ) + 1 ≤ A * Real.log n := by
    have h := hd.trans (mul_le_mul_of_nonneg_left hNlog hC.le)
    dsimp [A]
    rw [add_mul, one_mul]
    linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := (by norm_num : (0 : ℝ) ≤ 1).trans hln
  have hest' : Real.log (n : ℝ) ^ 4 ≤ (1 / (2 * A ^ 4)) * n := by
    simpa [Real.norm_eq_abs, abs_of_pos hn0, abs_of_nonneg hlog0] using hest
  have hmul := mul_le_mul_of_nonneg_left hest' (show 0 ≤ A ^ 4 by positivity)
  have hhalf : A ^ 4 * Real.log (n : ℝ) ^ 4 ≤ n / 2 := by
    refine hmul.trans_eq ?_
    field_simp
  have hsmall : ((d : ℝ) ^ 2 + 1) ^ 2 < n := by
    calc
      ((d : ℝ) ^ 2 + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
        gcongr
        nlinarith
      _ ≤ (A * Real.log n) ^ 4 := by gcongr
      _ ≤ n / 2 := by rwa [mul_pow]
      _ < n := by linarith
  exact_mod_cast hsmall

lemma upper_order_bound (p : ℕ) [Fact p.Prime] :
    (upper (1 : ZMod p)) ^ p = 1 := by
  rw [upper_pow, CharP.cast_eq_zero, zero_mul]
  simpa using (upper_pow (1 : ZMod p) 0).symm

-- Each distinct square exponent supplies another eigenvalue of the transvection image.
lemma upper_cross_characteristic {p : ℕ} [Fact p.Prime] {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] (hp : (p : K) ≠ 0)
    (hsmall : (Fintype.card n + 1) ^ 2 < p) (ρ : SL(2, ZMod p) →* GL n K) :
    ρ (upper 1) = 1 := by
  by_contra hne
  let F := AlgebraicClosure K
  let f := algebraMap K F
  let ℓ := Matrix.toLinAlgEquiv (Pi.basisFun F n)
  let φ := (Units.map ℓ.toMonoidHom).comp (GeneralLinearGroup.map f)
  let ρ' := φ.comp ρ
  have hne' : ρ' (upper 1) ≠ 1 := by
    intro h
    apply hne
    have h' : φ (ρ (upper 1)) = φ 1 := h.trans (φ.map_one).symm
    apply Units.ext
    have hm : ℓ ((ρ (upper 1)).val.map f) = ℓ ((1 : GL n K).val.map f) :=
      congrArg Units.val h'
    have heq := ℓ.injective hm
    ext i j
    exact f.injective (congrArg (fun M : Matrix n n F => M i j) heq)
  have hp' : (p : F) ≠ 0 := by
    intro h
    exact hp (f.injective (by simpa using h : f (p : K) = f 0))
  let m := Fintype.card n + 1
  let e : Fin m → ℕ := fun i => (i.val + 1) ^ 2
  have he : Function.Injective e := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel ((Nat.pow_left_injective (by decide : 2 ≠ 0)) h))
  have hep (i : Fin m) : e i < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.succ_le_of_lt i.isLt) 2) hsmall
  let a : Fin m → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p)
  have ha (i : Fin m) : a i ≠ 0 := by
    have hle : i.val + 1 ≤ e i := by dsimp [e]; nlinarith
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hle (hep i)))
      ((CharP.cast_eq_zero_iff (ZMod p) p (i.val + 1)).mp h)
  let t : Fin m → SL(2, ZMod p) := fun i => diag2 (a i)⁻¹ (inv_ne_zero (ha i))
  have ht (i : Fin m) : upper 1 * t i = t i * upper 1 ^ e i := by
    rw [upper_pow, mul_one]
    simpa [e, a, t, Nat.cast_pow] using upper_diag (a i) (ha i)
  have hdim := many_eigenvalues hp' e he hep ρ' (upper 1) (upper_order_bound p) t ht hne'
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  exact Nat.not_succ_le_self _ hdim

lemma upper_local_trivial {p : ℕ} [Fact p.Prime] {R n : Type*} [CommRing R] [IsLocalRing R]
    [Fintype n] [DecidableEq n] (hp : (p : IsLocalRing.ResidueField R) ≠ 0)
    (hsmall : (Fintype.card n + 1) ^ 2 < p) (ρ : SL(2, ZMod p) →* GL n R) :
    ρ (upper 1) = 1 := by
  refine torsion_lift p hp _ (by rw [← map_pow, upper_order_bound, map_one]) ?_
  exact upper_cross_characteristic hp hsmall
    ((GeneralLinearGroup.map (IsLocalRing.residue R)).comp ρ)

-- Identify the two central involutions in the product.
def diagonalCenter (p q : ℕ) : Subgroup (SL(2,ZMod p) × SL(2,ZMod q)) :=
  Subgroup.zpowers (centerInvolution, centerInvolution)

instance diagonalCenter_normal (p q : ℕ) : (diagonalCenter p q).Normal where
  conj_mem z hz g := by
    have hle : diagonalCenter p q ≤ Subgroup.center (SL(2,ZMod p) × SL(2,ZMod q)) := by
      apply Subgroup.zpowers_le.mpr
      rw [Subgroup.mem_center_iff]
      intro x
      exact Prod.ext ((Subgroup.mem_center_iff.mp centerInvolution_central) x.1)
        ((Subgroup.mem_center_iff.mp centerInvolution_central) x.2)
    simpa [(Subgroup.mem_center_iff.mp (hle hz)) g] using hz

abbrev CentralProduct (p q : ℕ) := (SL(2,ZMod p) × SL(2,ZMod q)) ⧸ diagonalCenter p q

def leftFactor (p q : ℕ) : SL(2,ZMod p) →* CentralProduct p q :=
  (QuotientGroup.mk' (diagonalCenter p q)).comp (MonoidHom.inl _ _)

def rightFactor (p q : ℕ) : SL(2,ZMod q) →* CentralProduct p q :=
  (QuotientGroup.mk' (diagonalCenter p q)).comp (MonoidHom.inr _ _)

lemma shared_involution (p q : ℕ) :
    leftFactor p q centerInvolution = rightFactor p q centerInvolution := by
  apply (QuotientGroup.mk'_eq_mk' _).mpr
  refine ⟨(centerInvolution, centerInvolution), Subgroup.mem_zpowers _, ?_⟩
  apply Prod.ext
  · simpa [pow_two] using (centerInvolution_sq (F := ZMod p))
  · exact one_mul _

lemma shared_involution_ne_one {p q : ℕ} (hp : 2 < p) (hq : 2 < q) :
    leftFactor p q centerInvolution ≠ 1 := by
  haveI : Fact (2 < p) := ⟨hp⟩
  haveI : Fact (2 < q) := ⟨hq⟩
  have hpz : (centerInvolution : SL(2,ZMod p)) ≠ 1 := centerInvolution_ne ZMod.neg_one_ne_one
  have hqz : (centerInvolution : SL(2,ZMod q)) ≠ 1 := centerInvolution_ne ZMod.neg_one_ne_one
  intro h
  have hmem : ((centerInvolution, 1) : SL(2,ZMod p) × SL(2,ZMod q)) ∈ diagonalCenter p q :=
    (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hkq : (centerInvolution : SL(2,ZMod q)) ^ k = 1 := by
    have he := congrArg (MonoidHom.snd (SL(2,ZMod p)) (SL(2,ZMod q))) hk
    rw [map_zpow] at he
    exact he
  have hkp : (centerInvolution : SL(2,ZMod p)) ^ k = centerInvolution := by
    have he := congrArg (MonoidHom.fst (SL(2,ZMod p)) (SL(2,ZMod q))) hk
    rw [map_zpow] at he
    exact he
  have hpo : orderOf (centerInvolution : SL(2,ZMod p)) = 2 :=
    orderOf_eq_prime centerInvolution_sq hpz
  have hqo : orderOf (centerInvolution : SL(2,ZMod q)) = 2 :=
    orderOf_eq_prime centerInvolution_sq hqz
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hkq
  rw [hqo, ← hpo] at hd
  exact hpz (hkp.symm.trans (orderOf_dvd_iff_zpow_eq_one.mp hd))

lemma centralProduct_card {p q : ℕ} [NeZero p] [NeZero q] :
    Nat.card (CentralProduct p q) ≤ p ^ 4 * q ^ 4 := by
  have hs (r : ℕ) [NeZero r] : Nat.card (SL(2,ZMod r)) ≤ r ^ 4 := by
    calc
      _ ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod r)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = r ^ 4 := by
        change Nat.card (Fin 2 → Fin 2 → ZMod r) = r ^ 4
        simp [Nat.card_eq_fintype_card, ZMod.card, ← pow_mul]
  exact (Nat.card_le_card_of_surjective (QuotientGroup.mk' (diagonalCenter p q))
    (QuotientGroup.mk'_surjective _)).trans (by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul (hs p) (hs q))

-- At every prime, at least one factor is in cross characteristic and kills the shared element.
lemma no_small_centralProduct {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (hp : (Fintype.card n + 1)^2 < p) (hq : (Fintype.card n + 1)^2 < q)
    (ρ : CentralProduct p q →* GL n R) :
    ρ (leftFactor p q centerInvolution) = 1 := by
  apply gl_eq_one_of_localizations
  intro P hP
  letI : P.IsPrime := hP
  let S := Localization.AtPrime P
  let f : R →+* S := algebraMap R S
  let τ := (GeneralLinearGroup.map f).comp ρ
  change τ (leftFactor p q centerInvolution) = 1
  let K := IsLocalRing.ResidueField S
  have hcop : IsCoprime (p : K) (q : K) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h =>
      hpq (((Nat.dvd_prime (Fact.out : q.Prime)).mp h).resolve_left
        (Fact.out : p.Prime).ne_one)).cast
  by_cases hpc : (p : K) = 0
  · have hqc : (q : K) ≠ 0 := fun h => by simp [hpc, h] at hcop
    rw [shared_involution]
    exact center_killed (τ.comp (rightFactor p q))
      (upper_local_trivial hqc hq (τ.comp (rightFactor p q)))
  · exact center_killed (τ.comp (leftFactor p q))
      (upper_local_trivial hpc hp (τ.comp (leftFactor p q)))

end OMA.MO483589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483589.main) := by
  classical
  intro h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨n, hn, hlarge⟩ := OMA.MO483589.choose_large C hC
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  obtain ⟨q, hq, hnq, hqn⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * n) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  let G := ULift (OMA.MO483589.CentralProduct p q)
  let up : OMA.MO483589.CentralProduct p q ≃* G := MulEquiv.ulift.symm
  let z := OMA.MO483589.leftFactor p q OMA.MO483589.centerInvolution
  have hz : z ≠ 1 := OMA.MO483589.shared_involution_ne_one (by omega) (by omega)
  have hzne : up z ≠ 1 := fun h => hz (up.injective (h.trans up.map_one.symm))
  letI : Nontrivial G := nontrivial_of_ne _ _ hzne
  have hG2 : 2 ≤ Nat.card G := Finite.one_lt_card
  have hGle : Nat.card G ≤ (4 * n) ^ 8 := by
    rw [Nat.card_congr up.toEquiv.symm]
    calc
      _ ≤ p ^ 4 * q ^ 4 := OMA.MO483589.centralProduct_card
      _ ≤ (4 * n) ^ 4 * (4 * n) ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_add]
  obtain ⟨R, hR, d, -, hd, ρ, hρ⟩ := h G hG2
  letI : CommRing R := hR
  let τ := (OMA.MO483589.adjointPGL (Fin d) R).comp (ρ.comp up.toMonoidHom)
  have hsmall : (Fintype.card (Fin d × Fin d) + 1) ^ 2 < n := by
    simpa [Fintype.card_prod, pow_two] using hlarge (Nat.card G) d hG2 hGle hd
  have hzero : τ z = 1 :=
    OMA.MO483589.no_small_centralProduct (by omega) (hsmall.trans hnp)
      (hsmall.trans (by omega)) τ
  have hinj : Function.Injective τ :=
    OMA.MO483589.adjointPGL_injective.comp (hρ.comp up.injective)
  exact hz (hinj (hzero.trans τ.map_one.symm))
