import OMAStatements.S_mo_510731
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Coprime.Lemmas

namespace OMA.MO510731Proof

open OMA.S_mo_510731
open scoped Polynomial

/-! ### Step 1: Formal Derivation on `LaurentSeries ℂ` -/

/-- Formal differentiation `D : ℂ((z)) → ℂ((z))` given by `(D f)_n = (n + 1) f_{n+1}`. -/
noncomputable def D (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1)
  isPWO_support' := by
    refine (f.isPWO_support.image_of_monotone (f := fun k : ℤ => k - 1)
      (fun a b hab => sub_le_sub_right hab 1)).mono ?_
    intro n hn
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn
    exact ⟨n + 1, hn.2, add_sub_cancel_right n 1⟩

@[simp]
lemma D_coeff (f : LaurentSeries ℂ) (n : ℤ) :
    (D f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := rfl

lemma D_zero : D 0 = 0 := by
  ext n; simp

lemma D_add (f g : LaurentSeries ℂ) : D (f + g) = D f + D g := by
  ext n; simp [mul_add]

lemma D_neg (f : LaurentSeries ℂ) : D (-f) = -D f := by
  ext n; simp

lemma D_sub (f g : LaurentSeries ℂ) : D (f - g) = D f - D g := by
  ext n; simp [mul_sub]

lemma D_C (c : ℂ) : D (HahnSeries.C c) = 0 := by
  ext n
  simp only [D_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  by_cases h : n + 1 = 0
  · simp [h]
  · simp [h]

lemma D_one : D 1 = 0 := by
  simpa using D_C 1

/-- The indeterminate `z = HahnSeries.single 1 1` in `LaurentSeries ℂ`. -/
noncomputable def z : LaurentSeries ℂ := HahnSeries.single 1 1

lemma D_z : D z = 1 := by
  ext n
  simp only [D_coeff, z, HahnSeries.coeff_single, HahnSeries.coeff_one]
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

lemma D_mul (f g : LaurentSeries ℂ) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul]
  rw [Finset.mul_sum]
  have hsplit :
      ∑ x ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support (n + 1),
        ((n + 1 : ℤ) : ℂ) * (f.coeff x.1 * g.coeff x.2) =
      (∑ x ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support (n + 1),
        (x.1 : ℂ) * f.coeff x.1 * g.coeff x.2) +
      (∑ x ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support (n + 1),
        f.coeff x.1 * ((x.2 : ℂ) * g.coeff x.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxadd : x.1 + x.2 = n + 1 := (Finset.mem_antidiagonal.mp hx).2.2
    have hcast : ((n + 1 : ℤ) : ℂ) = (x.1 : ℂ) + (x.2 : ℂ) := by
      rw [← hxadd]; push_cast; ring
    rw [hcast]; ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1 - 1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx hne
      have hx' := Finset.mem_antidiagonal.mp hx
      refine Finset.mem_antidiagonal.mpr ⟨?_, hx'.2.1, by omega⟩
      simp only [HahnSeries.mem_support, D_coeff, sub_add_cancel]
      intro h0
      exact hne (by simp [h0])
    · rintro ⟨a₁, b₁⟩ _ _ ⟨a₂, b₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    · intro y hy hne
      have hy' := Finset.mem_antidiagonal.mp hy
      refine ⟨(y.1 + 1, y.2), ?_, ?_, by ext <;> simp⟩
      · refine Finset.mem_antidiagonal.mpr ⟨?_, hy'.2.1, by omega⟩
        have hy1 : (D f).coeff y.1 ≠ 0 := hy'.1
        simp only [D_coeff, ne_eq, mul_eq_zero, not_or] at hy1
        exact hy1.2
      · simpa [D_coeff] using hne
    · intro x _ _
      simp [sub_add_cancel]
  · refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1, x.2 - 1)) ?_ ?_ ?_ ?_
    · intro x hx hne
      have hx' := Finset.mem_antidiagonal.mp hx
      refine Finset.mem_antidiagonal.mpr ⟨hx'.1, ?_, by omega⟩
      simp only [HahnSeries.mem_support, D_coeff, sub_add_cancel]
      intro h0
      exact hne (by simp [h0])
    · rintro ⟨a₁, b₁⟩ _ _ ⟨a₂, b₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · intro y hy hne
      have hy' := Finset.mem_antidiagonal.mp hy
      refine ⟨(y.1, y.2 + 1), ?_, ?_, by ext <;> simp⟩
      · refine Finset.mem_antidiagonal.mpr ⟨hy'.1, ?_, by omega⟩
        have hy2 : (D g).coeff y.2 ≠ 0 := hy'.2.1
        simp only [D_coeff, ne_eq, mul_eq_zero, not_or] at hy2
        exact hy2.2
      · simpa [D_coeff] using hne
    · intro x _ _
      simp [sub_add_cancel]

lemma D_inv (g : LaurentSeries ℂ) : D g⁻¹ = -D g * (g⁻¹ * g⁻¹) := by
  by_cases hg : g = 0
  · subst hg; simp [D_zero]
  · have h1 : D (g * g⁻¹) = 0 := by rw [mul_inv_cancel₀ hg, D_one]
    rw [D_mul] at h1
    have h2 : g * D g⁻¹ = -(D g * g⁻¹) := eq_neg_of_add_eq_zero_right h1
    have h3 := congrArg (fun t => g⁻¹ * t) h2
    simp only [inv_mul_cancel_left₀ hg] at h3
    rw [h3]; ring

lemma D_pow_succ (f : LaurentSeries ℂ) :
    ∀ k : ℕ, D (f ^ (k + 1)) = ((k + 1 : ℕ) : LaurentSeries ℂ) * f ^ k * D f
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, D_mul, D_pow_succ f k]
    push_cast
    ring

lemma D_C_mul (c : ℂ) (f : LaurentSeries ℂ) : D (HahnSeries.C c * f) = HahnSeries.C c * D f := by
  rw [D_mul, D_C, zero_mul, zero_add]

lemma D_eq_zero_iff (f : LaurentSeries ℂ) : D f = 0 ↔ ∃ c : ℂ, f = HahnSeries.C c := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    ext k
    by_cases hk : k = 0
    · subst hk; simp [HahnSeries.C_apply]
    · have h0 : (D f).coeff (k - 1) = 0 := by rw [hf]; simp
      simp only [D_coeff, sub_add_cancel] at h0
      have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hfk : f.coeff k = 0 := (mul_eq_zero.mp h0).resolve_left hkc
      simp [HahnSeries.C_apply, hfk, hk]
  · rintro ⟨c, rfl⟩
    exact D_C c

/-! ### Step 2: `ratFuncSubfield` contains `ℂ`, `z`, and is closed under `D` -/

lemma ofPowerSeries_coeff_neg (x : PowerSeries ℂ) {k : ℤ} (hk : k < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ x).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨n, -, hn⟩
  have h0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hn' : (n : ℤ) = k := hn
  omega

noncomputable def ofPoly : ℂ[X] →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp Polynomial.coeToPowerSeries.ringHom

lemma ofPoly_coeff_nat (p : ℂ[X]) (n : ℕ) : (ofPoly p).coeff (n : ℤ) = p.coeff n := by
  simp [ofPoly, HahnSeries.ofPowerSeries_apply_coeff]

lemma ofPoly_coeff_neg (p : ℂ[X]) {k : ℤ} (hk : k < 0) : (ofPoly p).coeff k = 0 :=
  ofPowerSeries_coeff_neg (Polynomial.coeToPowerSeries.ringHom p) hk

lemma ofPoly_C (c : ℂ) : ofPoly (Polynomial.C c) = HahnSeries.C c := by
  simp [ofPoly]

lemma ofPoly_X : ofPoly Polynomial.X = z := by
  simp [ofPoly, z]

lemma C_mem_ratFuncSubfield (c : ℂ) : HahnSeries.C c ∈ ratFuncSubfield := by
  rw [← ofPoly_C]
  exact Subfield.subset_closure ⟨Polynomial.C c, rfl⟩

lemma z_mem_ratFuncSubfield : z ∈ ratFuncSubfield := by
  rw [← ofPoly_X]
  exact Subfield.subset_closure ⟨Polynomial.X, rfl⟩

lemma one_sub_z_mem_ratFuncSubfield : 1 - z ∈ ratFuncSubfield :=
  ratFuncSubfield.sub_mem ratFuncSubfield.one_mem z_mem_ratFuncSubfield

lemma z_ne_zero : z ≠ 0 := by
  intro h
  have h1 : z.coeff 1 = 0 := by rw [h]; simp
  simp [z] at h1

lemma one_sub_z_ne_zero : (1 - z : LaurentSeries ℂ) ≠ 0 := by
  intro h
  have h0 : (1 - z : LaurentSeries ℂ).coeff 0 = 0 := by rw [h]; simp
  simp [z] at h0

lemma D_ofPoly (p : ℂ[X]) : D (ofPoly p) = ofPoly p.derivative := by
  ext k
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [D_coeff, ofPoly_coeff_nat]
    have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hcast, ofPoly_coeff_nat, Polynomial.coeff_derivative]
    push_cast
    ring
  · rw [D_coeff, ofPoly_coeff_neg _ hk]
    by_cases h1 : k = -1
    · subst h1; simp
    · have hneg : k + 1 < 0 := by omega
      rw [ofPoly_coeff_neg _ hneg, mul_zero]

lemma D_mem_ratFuncSubfield : ∀ g ∈ ratFuncSubfield, D g ∈ ratFuncSubfield := by
  let T : Subfield (LaurentSeries ℂ) :=
    { carrier := { g | g ∈ ratFuncSubfield ∧ D g ∈ ratFuncSubfield }
      zero_mem' := ⟨ratFuncSubfield.zero_mem, by rw [D_zero]; exact ratFuncSubfield.zero_mem⟩
      one_mem' := ⟨ratFuncSubfield.one_mem, by rw [D_one]; exact ratFuncSubfield.zero_mem⟩
      add_mem' := fun {x y} hx hy =>
        ⟨ratFuncSubfield.add_mem hx.1 hy.1, by
          rw [D_add]; exact ratFuncSubfield.add_mem hx.2 hy.2⟩
      neg_mem' := fun {x} hx =>
        ⟨ratFuncSubfield.neg_mem hx.1, by rw [D_neg]; exact ratFuncSubfield.neg_mem hx.2⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨ratFuncSubfield.mul_mem hx.1 hy.1, by
          rw [D_mul]
          exact ratFuncSubfield.add_mem
            (ratFuncSubfield.mul_mem hx.2 hy.1)
            (ratFuncSubfield.mul_mem hx.1 hy.2)⟩
      inv_mem' := fun {x} hx =>
        ⟨ratFuncSubfield.inv_mem hx.1, by
          rw [D_inv]
          exact ratFuncSubfield.mul_mem (ratFuncSubfield.neg_mem hx.2)
            (ratFuncSubfield.mul_mem (ratFuncSubfield.inv_mem hx.1)
              (ratFuncSubfield.inv_mem hx.1))⟩ }
  have hle : ratFuncSubfield ≤ T := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨Subfield.subset_closure ⟨p, rfl⟩, ?_⟩
    change D (ofPoly p) ∈ ratFuncSubfield
    rw [D_ofPoly]
    exact Subfield.subset_closure ⟨p.derivative, rfl⟩
  exact fun g hg => (hle hg).2

/-! ### Step 3: Differential Equations for `mpl s` -/

lemma mpl_coeff_nat (s : List ℕ+) (n : ℕ) : (mpl s).coeff (n : ℤ) = mplCoeff s n := by
  simp [mpl, HahnSeries.ofPowerSeries_apply_coeff]

lemma mpl_coeff_neg (s : List ℕ+) {k : ℤ} (hk : k < 0) : (mpl s).coeff k = 0 :=
  ofPowerSeries_coeff_neg (PowerSeries.mk (mplCoeff s)) hk

lemma mpl_nil : mpl [] = 1 := by
  ext k
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [mpl_coeff_nat]
    cases k with
    | zero => simp [mplCoeff]
    | succ m =>
      simp only [mplCoeff, HahnSeries.coeff_one, Nat.cast_eq_zero, Nat.succ_ne_zero, ↓reduceIte]
  · rw [mpl_coeff_neg _ hk]
    have h0 : k ≠ 0 := ne_of_lt hk
    simp [HahnSeries.coeff_one, h0]

lemma z_mul_coeff (f : LaurentSeries ℂ) (k : ℤ) : (z * f).coeff k = f.coeff (k - 1) := by
  rw [z, HahnSeries.coeff_single_mul, one_mul]

lemma one_sub_z_mul_D_mpl_one (ss : List ℕ+) :
    (1 - z) * D (mpl (1 :: ss)) = mpl ss := by
  ext k
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, z_mul_coeff]
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    cases k with
    | zero =>
      rw [D_coeff, D_coeff]
      simp only [Nat.cast_zero, zero_add, zero_sub, neg_add_cancel, Int.cast_one, one_mul,
        Int.cast_zero, zero_mul, sub_zero]
      have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
      have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [h1, h0, mpl_coeff_nat, mpl_coeff_nat]
      simp [mplCoeff]
    | succ m =>
      rw [D_coeff, D_coeff, mpl_coeff_nat]
      have h1 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by omega
      have h2 : (((m + 1 : ℕ) : ℤ) - 1 + 1) = ((m + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, mpl_coeff_nat, mpl_coeff_nat]
      simp only [mplCoeff, PNat.val_ofNat, pow_one]
      have hc2 : (((m + 2 : ℕ) : ℤ) : ℂ) = (((m + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      have hc1 : (((m + 1 : ℕ) : ℤ) : ℂ) = ((m : ℂ) + 1) := by push_cast; ring
      have hne2 : (((m + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
        rw [← hc2]; exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hne1 : ((m : ℂ) + 1) ≠ 0 := by
        rw [← hc1]; exact_mod_cast Nat.succ_ne_zero m
      rw [hc2, hc1, ← mul_assoc, mul_inv_cancel₀ hne2, one_mul,
        ← mul_assoc, mul_inv_cancel₀ hne1, one_mul, Finset.sum_range_succ, add_sub_cancel_left]
  · rw [mpl_coeff_neg _ hk, D_coeff, D_coeff]
    have hlt2 : k - 1 + 1 < 0 := by omega
    rw [mpl_coeff_neg _ hlt2, mul_zero, sub_zero]
    by_cases h1 : k = -1
    · subst h1; simp
    · have hlt1 : k + 1 < 0 := by omega
      rw [mpl_coeff_neg _ hlt1, mul_zero]

lemma D_mpl_one (ss : List ℕ+) :
    D (mpl (1 :: ss)) = (1 - z)⁻¹ * mpl ss := by
  rw [← one_sub_z_mul_D_mpl_one ss, inv_mul_cancel_left₀ one_sub_z_ne_zero]

lemma z_mul_D_mpl_succ (k : ℕ) (ss : List ℕ+) :
    z * D (mpl (Nat.succPNat (k + 1) :: ss)) = mpl (Nat.succPNat k :: ss) := by
  ext m
  rw [z_mul_coeff, D_coeff, sub_add_cancel]
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    cases m with
    | zero =>
      have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [Nat.cast_zero, Int.cast_zero, zero_mul, h0, mpl_coeff_nat]
      simp [mplCoeff]
    | succ r =>
      rw [mpl_coeff_nat, mpl_coeff_nat]
      simp only [mplCoeff, Nat.succPNat_coe]
      have hr : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hcast : (((r + 1 : ℕ) : ℤ) : ℂ) = (r : ℂ) + 1 := by push_cast; ring
      rw [hcast, ← mul_assoc]
      congr 1
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm ((r : ℂ) + 1), mul_assoc,
        mul_inv_cancel₀ hr, mul_one]
  · rw [mpl_coeff_neg _ hm, mpl_coeff_neg _ hm, mul_zero]

lemma D_mpl_succ (k : ℕ) (ss : List ℕ+) :
    D (mpl (Nat.succPNat (k + 1) :: ss)) = z⁻¹ * mpl (Nat.succPNat k :: ss) := by
  rw [← z_mul_D_mpl_succ k ss, inv_mul_cancel_left₀ z_ne_zero]

/-! ### Step 4: Primitive Differential Extensions Preserve Algebraic Closure -/

section PrimitiveExtension

variable (K : Subfield (LaurentSeries ℂ))

/-- Coefficient-wise differentiation of polynomials over a `D`-closed subfield `K`. -/
noncomputable def polyD (hD : ∀ g ∈ K, D g ∈ K) (Q : Polynomial K) : Polynomial K :=
  Q.sum fun i a => Polynomial.monomial i ⟨D a.1, hD a.1 a.2⟩

@[simp]
lemma polyD_coeff (hD : ∀ g ∈ K, D g ∈ K) (Q : Polynomial K) (i : ℕ) :
    ((polyD K hD Q).coeff i : LaurentSeries ℂ) = D (Q.coeff i : LaurentSeries ℂ) := by
  rw [polyD, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hi : i ∈ Q.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · intro hni
      exact absurd hi hni
  · have hq0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [Finset.sum_eq_zero]
    · simp [hq0, D_zero]
    · intro b hb
      have hbi : b ≠ i := fun h => hi (h ▸ hb)
      simp [hbi]

lemma polyD_add (hD : ∀ g ∈ K, D g ∈ K) (P Q : Polynomial K) :
    polyD K hD (P + Q) = polyD K hD P + polyD K hD Q := by
  apply Polynomial.ext
  intro i
  apply Subtype.ext
  simp [D_add]

lemma polyD_monomial (hD : ∀ g ∈ K, D g ∈ K) (n : ℕ) (a : K) :
    polyD K hD (Polynomial.monomial n a) = Polynomial.monomial n ⟨D a.1, hD a.1 a.2⟩ := by
  apply Polynomial.ext
  intro i
  apply Subtype.ext
  by_cases hi : n = i
  · subst hi; simp
  · simp [Polynomial.coeff_monomial, hi, D_zero]

lemma D_aeval (hD : ∀ g ∈ K, D g ∈ K) (f : LaurentSeries ℂ) (Q : Polynomial K) :
    D (Polynomial.aeval f Q) =
      Polynomial.aeval f (polyD K hD Q) + Polynomial.aeval f Q.derivative * D f := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro P R hP hR
    rw [map_add, D_add, hP, hR, polyD_add, map_add, Polynomial.derivative_add, map_add]
    ring
  · intro n a
    rw [polyD_monomial, Polynomial.derivative_monomial]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hsmul : ∀ (x : K) (y : LaurentSeries ℂ), x • y = (x : LaurentSeries ℂ) * y :=
      fun _ _ => rfl
    simp only [hsmul, mul_one]
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [D_mul, D_pow_succ]
      have hnat : (((m + 1 : ℕ) : K) : LaurentSeries ℂ) = ((m + 1 : ℕ) : LaurentSeries ℂ) := by
        exact map_natCast (algebraMap K (LaurentSeries ℂ)) (m + 1)
      simp only [Subfield.coe_mul, Nat.add_sub_cancel, hnat]
      ring

lemma not_isAlgebraic_of_D_mem
    (hC : ∀ c : ℂ, HahnSeries.C c ∈ K)
    (hD : ∀ g ∈ K, D g ∈ K)
    {f : LaurentSeries ℂ} (hf : D f ∈ K) (hfK : f ∉ K) : ¬ IsAlgebraic K f := by
  intro halg
  have hint : IsIntegral K f := halg.isIntegral
  set P : Polynomial K := minpoly K f
  have hP_monic : P.Monic := minpoly.monic hint
  have hP_aeval : Polynomial.aeval f P = 0 := minpoly.aeval K f
  have hP_deg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint
  set d := P.natDegree
  set R : Polynomial K := polyD K hD P + Polynomial.C ⟨D f, hf⟩ * P.derivative
  have hR_aeval : Polynomial.aeval f R = 0 := by
    have h0 : D (Polynomial.aeval f P) = 0 := by rw [hP_aeval, D_zero]
    rw [D_aeval K hD f P] at h0
    simp only [R, map_add, map_mul, Polynomial.aeval_C]
    have hcoe : (algebraMap K (LaurentSeries ℂ)) ⟨D f, hf⟩ = D f := rfl
    rw [hcoe, mul_comm (D f)]
    exact h0
  have hR_coeff_ge : ∀ i ≥ d, R.coeff i = 0 := by
    intro i hi
    apply Subtype.ext
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      Subfield.coe_add, Subfield.coe_mul, ZeroMemClass.coe_zero, polyD_coeff]
    have h1 : D (P.coeff i : LaurentSeries ℂ) = 0 := by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · have hlead : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
        rw [hlead, OneMemClass.coe_one, D_one]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, ZeroMemClass.coe_zero, D_zero]
    have h2 : P.coeff (i + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, h2]
    simp
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_lt : R.natDegree < d := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne (hR_coeff_ge R.natDegree hge)
    have hPdvdR : P ∣ R := minpoly.dvd K f hR_aeval
    have hle : d ≤ R.natDegree := Polynomial.natDegree_le_of_dvd hPdvdR hR_ne
    omega
  have hcoeff : R.coeff (d - 1) = 0 := by rw [hR_zero]; simp
  have hcoeff_val := congrArg (fun x : K => (x : LaurentSeries ℂ)) hcoeff
  simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
    Subfield.coe_add, Subfield.coe_mul, ZeroMemClass.coe_zero, polyD_coeff] at hcoeff_val
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hP_deg_pos
  rw [hd_sub] at hcoeff_val
  have hlead : P.coeff d = 1 := hP_monic.leadingCoeff
  rw [hlead, OneMemClass.coe_one, one_mul] at hcoeff_val
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP_deg_pos)
  have hcast_d :
      (((d - 1 : ℕ) : K) : LaurentSeries ℂ) + 1 = HahnSeries.C (d : ℂ) := by
    have h1 : (((d - 1 : ℕ) : K) : LaurentSeries ℂ) = ((d - 1 : ℕ) : LaurentSeries ℂ) :=
      map_natCast (algebraMap K (LaurentSeries ℂ)) (d - 1)
    rw [h1]
    have h2 : ((d - 1 : ℕ) : LaurentSeries ℂ) + 1 = ((d : ℕ) : LaurentSeries ℂ) := by
      rw [← Nat.cast_add_one, hd_sub]
    rw [h2, map_natCast]
  rw [hcast_d] at hcoeff_val
  have hD_comb :
      D (f + HahnSeries.C (d : ℂ)⁻¹ * (P.coeff (d - 1) : LaurentSeries ℂ)) = 0 := by
    rw [D_add, D_C_mul]
    have hcancel :
        (HahnSeries.C (d : ℂ)⁻¹ : LaurentSeries ℂ) * HahnSeries.C (d : ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    calc D f + HahnSeries.C (d : ℂ)⁻¹ * D (P.coeff (d - 1) : LaurentSeries ℂ)
        = HahnSeries.C (d : ℂ)⁻¹ * (D (P.coeff (d - 1) : LaurentSeries ℂ) +
            D f * HahnSeries.C (d : ℂ)) := by
          rw [mul_add, mul_comm (D f), ← mul_assoc, hcancel, one_mul, add_comm]
      _ = HahnSeries.C (d : ℂ)⁻¹ * 0 := by rw [hcoeff_val]
      _ = 0 := mul_zero _
  rcases (D_eq_zero_iff _).mp hD_comb with ⟨c, hc⟩
  have hf_eq : f = HahnSeries.C c - HahnSeries.C (d : ℂ)⁻¹ * (P.coeff (d - 1) : LaurentSeries ℂ) :=
    eq_sub_of_add_eq hc
  apply hfK
  rw [hf_eq]
  exact K.sub_mem (hC c) (K.mul_mem (hC (d : ℂ)⁻¹) (P.coeff (d - 1)).2)

lemma alg_closed_of_transcendental {f : LaurentSeries ℂ}
    (htr : ¬ IsAlgebraic K f) :
    ∀ x ∈ K ⊔ Subfield.closure {f}, IsAlgebraic K x → x ∈ K := by
  classical
  have haeval_inj : Function.Injective (Polynomial.aeval (R := K) f) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact htr ⟨p, hp0, hp⟩
  have haeval_ne_zero : ∀ {q : Polynomial K}, q ≠ 0 → Polynomial.aeval f q ≠ 0 := by
    intro q hq h0
    exact hq (haeval_inj (by rw [h0, map_zero]))
  -- Subfield of rational expressions in `f` over `K`
  let S : Subfield (LaurentSeries ℂ) :=
    { carrier := { x | ∃ p q : Polynomial K, q ≠ 0 ∧
        x = Polynomial.aeval f p / Polynomial.aeval f q }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ (haeval_ne_zero hq₁) (haeval_ne_zero hq₂)]
        ring
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [map_neg]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hKS : K ⊔ Subfield.closure {f} ≤ S := by
    refine sup_le ?_ (Subfield.closure_le.mpr ?_)
    · intro g hg
      exact ⟨Polynomial.C ⟨g, hg⟩, 1, one_ne_zero, by simp; rfl⟩
    · rintro _ rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  intro x hx halg_x
  rcases hKS hx with ⟨p₀, q₀, hq₀, hx_eq⟩
  -- Reduce to coprime `p, q`
  set g : Polynomial K := EuclideanDomain.gcd p₀ q₀
  have hg_dvd_l : g ∣ p₀ := EuclideanDomain.gcd_dvd_left p₀ q₀
  have hg_dvd_r : g ∣ q₀ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_dvd_iff] at hg_dvd_r
    exact hq₀ hg_dvd_r
  rcases hg_dvd_l with ⟨p, hp₀⟩
  rcases hg_dvd_r with ⟨q, hq₀_eq⟩
  have hq : q ≠ 0 := by
    intro hq0; rw [hq0, mul_zero] at hq₀_eq; exact hq₀ hq₀_eq
  have hx_pq : x = Polynomial.aeval f p / Polynomial.aeval f q := by
    rw [hx_eq, hp₀, hq₀_eq, map_mul, map_mul,
      mul_div_mul_left _ _ (haeval_ne_zero hg_ne)]
  have hcop : IsCoprime p q := by
    set u₀ : Polynomial K := EuclideanDomain.gcdA p₀ q₀
    set v₀ : Polynomial K := EuclideanDomain.gcdB p₀ q₀
    have hbez : g = p₀ * u₀ + q₀ * v₀ := EuclideanDomain.gcd_eq_gcd_ab p₀ q₀
    rw [hp₀, hq₀_eq] at hbez
    have hbez' : g * 1 = g * (p * u₀ + q * v₀) := by
      calc g * 1 = g := mul_one g
        _ = g * p * u₀ + g * q * v₀ := hbez
        _ = g * (p * u₀ + q * v₀) := by ring
    have h1 : p * u₀ + q * v₀ = 1 := (mul_left_cancel₀ hg_ne hbez').symm
    exact ⟨u₀, v₀, by linear_combination h1⟩
  -- Use algebraic relation for `x`
  rcases halg_x with ⟨A, hA0, hAx⟩
  set m := A.natDegree
  have hAm : A.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hAC : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm_eq
    rw [hAC, Polynomial.aeval_C] at hAx
    have h0 : A.coeff 0 = 0 := Subtype.ext hAx
    rw [← hm_eq] at h0
    exact hAm h0
  -- Clear denominators
  have hfq_ne : Polynomial.aeval f q ≠ 0 := haeval_ne_zero hq
  have hclear :
      Polynomial.aeval f
        (∑ i ∈ Finset.range (m + 1), Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)) = 0 := by
    have hAx' : Polynomial.aeval x A * (Polynomial.aeval f q) ^ m = 0 := by
      rw [hAx, zero_mul]
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul] at hAx'
    rw [map_sum, ← hAx']
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, map_pow, Polynomial.aeval_C, hx_pq, div_pow, Algebra.smul_def]
    have hsplit_pow : (Polynomial.aeval f q) ^ m =
        (Polynomial.aeval f q) ^ i * (Polynomial.aeval f q) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le him]
    rw [hsplit_pow]
    have hqi : (Polynomial.aeval f q) ^ i ≠ 0 := pow_ne_zero i hfq_ne
    field_simp [hqi]
  have hpoly_eq :
      ∑ i ∈ Finset.range (m + 1), Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i) = 0 :=
    haeval_inj (by rw [hclear, map_zero])
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hpoly_eq
  -- Show `q` is a nonzero constant
  have hq_dvd_sum :
      q ∣ ∑ i ∈ Finset.range m, Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_right (dvd_pow_self q (Nat.sub_ne_zero_of_lt him)) _
  have hq_dvd_top : q ∣ Polynomial.C (A.coeff m) * p ^ m := by
    have heq : Polynomial.C (A.coeff m) * p ^ m =
        -(∑ i ∈ Finset.range m, Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)) :=
      eq_neg_of_add_eq_zero_right hpoly_eq
    rw [heq]
    exact dvd_neg.mpr hq_dvd_sum
  have hq_dvd_pm : q ∣ p ^ m := by
    rcases hq_dvd_top with ⟨r, hr⟩
    refine ⟨Polynomial.C (A.coeff m)⁻¹ * r, ?_⟩
    have h1 := congrArg (fun t => Polynomial.C (A.coeff m)⁻¹ * t) hr
    simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hAm, map_one, one_mul] at h1
    rw [h1]; ring
  have hq_unit : IsUnit q := by
    have hcop_pm : IsCoprime q (p ^ m) := hcop.symm.pow_right
    rcases hcop_pm with ⟨u, v, huv⟩
    rcases hq_dvd_pm with ⟨r, hr⟩
    refine isUnit_of_dvd_one ⟨u + v * r, ?_⟩
    calc (1 : Polynomial K) = u * q + v * p ^ m := huv.symm
      _ = u * q + v * (q * r) := by rw [hr]
      _ = q * (u + v * r) := by ring
  have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  -- Show `p` is also a constant
  have hp_deg : p.natDegree = 0 := by
    by_contra hp_ne
    have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hp_ne
    have heq : Polynomial.C (A.coeff m) * p ^ m =
        -(∑ i ∈ Finset.range m, Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)) :=
      eq_neg_of_add_eq_zero_right hpoly_eq
    have hlhs : (Polynomial.C (A.coeff m) * p ^ m).natDegree = m * p.natDegree := by
      rw [Polynomial.natDegree_C_mul hAm, Polynomial.natDegree_pow]
    have hsum_deg_le : ∀ (t : Finset ℕ),
        (∀ i ∈ t, (Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)).natDegree ≤
          (m - 1) * p.natDegree) →
        (∑ i ∈ t, Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)).natDegree ≤
          (m - 1) * p.natDegree := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t' ha ih =>
        intro h
        rw [Finset.sum_insert ha]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (h a (Finset.mem_insert_self a t'))
            (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    have hrhs_le :
        (-(∑ i ∈ Finset.range m, Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i))).natDegree ≤
          (m - 1) * p.natDegree := by
      rw [Polynomial.natDegree_neg]
      refine hsum_deg_le (Finset.range m) fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hterm : (Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)).natDegree ≤
          i * p.natDegree := by
        calc (Polynomial.C (A.coeff i) * p ^ i * q ^ (m - i)).natDegree
            ≤ (Polynomial.C (A.coeff i) * p ^ i).natDegree + (q ^ (m - i)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (Polynomial.C (A.coeff i)).natDegree + (p ^ i).natDegree +
                (m - i) * q.natDegree := by
              gcongr
              · exact Polynomial.natDegree_mul_le
              · exact Polynomial.natDegree_pow_le
          _ = i * p.natDegree := by
              rw [Polynomial.natDegree_C, hq_deg, mul_zero, zero_add, add_zero,
                Polynomial.natDegree_pow]
      exact hterm.trans (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt him))
    rw [heq] at hlhs
    have hlt : (m - 1) * p.natDegree < m * p.natDegree :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hm_pos Nat.one_pos) hp_pos
    omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
  rw [hx_pq, hpC, hqC, Polynomial.aeval_C, Polynomial.aeval_C]
  exact K.div_mem (p.coeff 0).2 (q.coeff 0).2

lemma primitive_extension_step
    (hC : ∀ c : ℂ, HahnSeries.C c ∈ K)
    (hD : ∀ g ∈ K, D g ∈ K)
    {f : LaurentSeries ℂ} (hf : D f ∈ K) :
    (∀ g ∈ K ⊔ Subfield.closure {f}, D g ∈ K ⊔ Subfield.closure {f}) ∧
    (∀ x ∈ K ⊔ Subfield.closure {f}, IsAlgebraic K x → x ∈ K) := by
  set K' := K ⊔ Subfield.closure {f}
  constructor
  · let T : Subfield (LaurentSeries ℂ) :=
      { carrier := { g | g ∈ K' ∧ D g ∈ K' }
        zero_mem' := ⟨K'.zero_mem, by rw [D_zero]; exact K'.zero_mem⟩
        one_mem' := ⟨K'.one_mem, by rw [D_one]; exact K'.zero_mem⟩
        add_mem' := fun {x y} hx hy =>
          ⟨K'.add_mem hx.1 hy.1, by rw [D_add]; exact K'.add_mem hx.2 hy.2⟩
        neg_mem' := fun {x} hx =>
          ⟨K'.neg_mem hx.1, by rw [D_neg]; exact K'.neg_mem hx.2⟩
        mul_mem' := fun {x y} hx hy =>
          ⟨K'.mul_mem hx.1 hy.1, by
            rw [D_mul]; exact K'.add_mem (K'.mul_mem hx.2 hy.1) (K'.mul_mem hx.1 hy.2)⟩
        inv_mem' := fun {x} hx =>
          ⟨K'.inv_mem hx.1, by
            rw [D_inv]
            exact K'.mul_mem (K'.neg_mem hx.2) (K'.mul_mem (K'.inv_mem hx.1) (K'.inv_mem hx.1))⟩ }
    have hK'T : K' ≤ T := by
      refine sup_le ?_ (Subfield.closure_le.mpr ?_)
      · intro g hg
        exact ⟨(le_sup_left : K ≤ K') hg, (le_sup_left : K ≤ K') (hD g hg)⟩
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨(le_sup_right : Subfield.closure {x} ≤ K')
            (Subfield.subset_closure (Set.mem_singleton x)),
          (le_sup_left : K ≤ K') hf⟩
    exact fun g hg => (hK'T hg).2
  · by_cases hfK : f ∈ K
    · have hK'eq : K' = K := sup_eq_left.mpr (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hfK))
      intro x hx _
      rwa [hK'eq] at hx
    · exact alg_closed_of_transcendental K (not_isAlgebraic_of_D_mem K hC hD hf hfK)

end PrimitiveExtension

/-! ### Step 5: Induction on Weight of Multiple Polylogarithms -/

/-- Total weight of a tuple of positive integers. -/
def weight (s : List ℕ+) : ℕ :=
  (s.map (fun a : ℕ+ => (a : ℕ))).sum

lemma weight_nil : weight [] = 0 := rfl

lemma weight_cons (a : ℕ+) (ss : List ℕ+) : weight (a :: ss) = (a : ℕ) + weight ss := rfl

lemma eq_nil_of_weight_eq_zero {s : List ℕ+} (h : weight s = 0) : s = [] := by
  cases s with
  | nil => rfl
  | cons a ss =>
    rw [weight_cons] at h
    have ha : 0 < (a : ℕ) := a.pos
    omega

/-- A finite superset of all tuples of weight `≤ w`. -/
def listsLeWeight : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | w + 1 =>
    insert [] ((Finset.range (w + 1)).biUnion fun k =>
      (listsLeWeight w).image fun ss => Nat.succPNat k :: ss)

lemma mem_listsLeWeight : ∀ {w : ℕ} {s : List ℕ+}, weight s ≤ w → s ∈ listsLeWeight w
  | 0, s, h => by
    have hs : s = [] := eq_nil_of_weight_eq_zero (Nat.eq_zero_of_le_zero h)
    subst hs; simp [listsLeWeight]
  | w + 1, [], _ => by simp [listsLeWeight]
  | w + 1, a :: ss, h => by
    rw [weight_cons] at h
    have ha_pos : 1 ≤ (a : ℕ) := a.pos
    simp only [listsLeWeight, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image]
    right
    refine ⟨(a : ℕ) - 1, by omega, ss, mem_listsLeWeight (by omega), ?_⟩
    congr 1
    apply PNat.eq
    simp only [Nat.succPNat_coe]
    omega

/-- The finite set of all tuples of exact weight `w`. -/
def listsOfWeight (w : ℕ) : Finset (List ℕ+) :=
  (listsLeWeight w).filter (fun s => weight s = w)

lemma mem_listsOfWeight {w : ℕ} {s : List ℕ+} :
    s ∈ listsOfWeight w ↔ weight s = w := by
  simp only [listsOfWeight, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_listsLeWeight (le_of_eq h)

/-- Subfield generated over `ℂ(z)` by all multiple polylogarithms of weight `≤ w`. -/
noncomputable def K_w (w : ℕ) : Subfield (LaurentSeries ℂ) :=
  ratFuncSubfield ⊔ Subfield.closure { f | ∃ s : List ℕ+, weight s ≤ w ∧ f = mpl s }

lemma ratFuncSubfield_le_K_w (w : ℕ) : ratFuncSubfield ≤ K_w w := le_sup_left

lemma isAlgebraic_of_le {L₁ L₂ : Subfield (LaurentSeries ℂ)} (hle : L₁ ≤ L₂)
    {x : LaurentSeries ℂ} (hx : IsAlgebraic L₁ x) : IsAlgebraic L₂ x := by
  rcases hx with ⟨p, hp0, hpx⟩
  let incl : L₁ →+* L₂ := Subfield.inclusion hle
  have hincl_inj : Function.Injective incl := fun a b hab =>
    Subtype.ext (congrArg (fun z : L₂ => (z : LaurentSeries ℂ)) hab)
  refine ⟨p.map incl, ?_, ?_⟩
  · intro h0
    apply hp0
    apply Polynomial.ext
    intro i
    have hi : (p.map incl).coeff i = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_map] at hi
    exact hincl_inj (hi.trans (map_zero incl).symm)
  · rw [← hpx]
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
    have hdeg : (p.map incl).natDegree = p.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hincl_inj p
    rw [hdeg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map]
    rfl

lemma adjoin_finset_step (L₀ : Subfield (LaurentSeries ℂ))
    (hL₀_rat : ratFuncSubfield ≤ L₀)
    (hL₀_D : ∀ g ∈ L₀, D g ∈ L₀)
    (hL₀_alg : ∀ x ∈ L₀, IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield)
    (F : Finset (List ℕ+))
    (hF : ∀ s ∈ F, D (mpl s) ∈ L₀) :
    (∀ g ∈ L₀ ⊔ Subfield.closure (mpl '' (F : Set (List ℕ+))),
      D g ∈ L₀ ⊔ Subfield.closure (mpl '' (F : Set (List ℕ+)))) ∧
    (∀ x ∈ L₀ ⊔ Subfield.closure (mpl '' (F : Set (List ℕ+))),
      IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using ⟨hL₀_D, hL₀_alg⟩
  | @insert s F' _ ih =>
    have hF' : ∀ t ∈ F', D (mpl t) ∈ L₀ := fun t ht => hF t (Finset.mem_insert_of_mem ht)
    obtain ⟨hL'_D, hL'_alg⟩ := ih hF'
    set L' := L₀ ⊔ Subfield.closure (mpl '' (F' : Set (List ℕ+)))
    have hL_eq : L₀ ⊔ Subfield.closure (mpl '' ((insert s F' : Finset (List ℕ+)) : Set (List ℕ+))) =
        L' ⊔ Subfield.closure {mpl s} := by
      have himg : mpl '' ((insert s F' : Finset (List ℕ+)) : Set (List ℕ+)) =
          {mpl s} ∪ mpl '' (F' : Set (List ℕ+)) := by
        rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq]
      rw [himg, Subfield.closure_union, sup_comm (Subfield.closure {mpl s}), ← sup_assoc]
    rw [hL_eq]
    have hL₀_le_L' : L₀ ≤ L' := le_sup_left
    have hC_L' : ∀ c : ℂ, HahnSeries.C c ∈ L' :=
      fun c => hL₀_le_L' (hL₀_rat (C_mem_ratFuncSubfield c))
    have hDs_L' : D (mpl s) ∈ L' :=
      hL₀_le_L' (hF s (Finset.mem_insert_self s F'))
    obtain ⟨hD_new, halg_new⟩ := primitive_extension_step L' hC_L' hL'_D hDs_L'
    refine ⟨hD_new, ?_⟩
    intro x hx halg_x
    have hx_L' : x ∈ L' :=
      halg_new x hx (isAlgebraic_of_le (hL₀_rat.trans hL₀_le_L') halg_x)
    exact hL'_alg x hx_L' halg_x

lemma K_w_zero : K_w 0 = ratFuncSubfield := by
  refine sup_eq_left.mpr (Subfield.closure_le.mpr ?_)
  rintro _ ⟨s, hs, rfl⟩
  rw [eq_nil_of_weight_eq_zero (Nat.eq_zero_of_le_zero hs), mpl_nil]
  exact ratFuncSubfield.one_mem

lemma K_w_succ (w : ℕ) :
    K_w (w + 1) = K_w w ⊔ Subfield.closure (mpl '' ((listsOfWeight (w + 1) : Finset (List ℕ+)) : Set (List ℕ+))) := by
  have hset : { f | ∃ s : List ℕ+, weight s ≤ w + 1 ∧ f = mpl s } =
      { f | ∃ s : List ℕ+, weight s ≤ w ∧ f = mpl s } ∪
      mpl '' ((listsOfWeight (w + 1) : Finset (List ℕ+)) : Set (List ℕ+)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.mem_coe, mem_listsOfWeight]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases Nat.le_succ_iff.mp hs with hle | heq
      · exact Or.inl ⟨s, hle, rfl⟩
      · exact Or.inr ⟨s, heq, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s, Nat.le_succ_of_le hs, rfl⟩
      · exact ⟨s, le_of_eq hs, rfl⟩
  simp only [K_w, hset, Subfield.closure_union, sup_assoc]

lemma K_w_props : ∀ w : ℕ,
    (∀ g ∈ K_w w, D g ∈ K_w w) ∧
    (∀ x ∈ K_w w, IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield)
  | 0 => by
    rw [K_w_zero]
    exact ⟨D_mem_ratFuncSubfield, fun _ hx _ => hx⟩
  | w + 1 => by
    obtain ⟨hKw_D, hKw_alg⟩ := K_w_props w
    rw [K_w_succ w]
    refine adjoin_finset_step (K_w w) (ratFuncSubfield_le_K_w w) hKw_D hKw_alg
      (listsOfWeight (w + 1)) ?_
    intro s hs
    have hws : weight s = w + 1 := mem_listsOfWeight.mp hs
    have hcl_le : Subfield.closure { f | ∃ t : List ℕ+, weight t ≤ w ∧ f = mpl t } ≤ K_w w :=
      le_sup_right
    cases s with
    | nil => simp [weight] at hws
    | cons a ss =>
      rw [weight_cons] at hws
      by_cases ha1 : a = 1
      · subst ha1
        rw [D_mpl_one]
        have hss : weight ss ≤ w := by
          simp only [PNat.val_ofNat] at hws
          omega
        exact (K_w w).mul_mem
          (ratFuncSubfield_le_K_w w (ratFuncSubfield.inv_mem one_sub_z_mem_ratFuncSubfield))
          (hcl_le (Subfield.subset_closure ⟨ss, hss, rfl⟩))
      · have ha_ge2 : 2 ≤ (a : ℕ) := by
          have ha_pos : 1 ≤ (a : ℕ) := a.pos
          have ha_ne1 : (a : ℕ) ≠ 1 := fun h => ha1 (PNat.eq h)
          omega
        set k := (a : ℕ) - 2
        have ha_eq : a = Nat.succPNat (k + 1) := by
          apply PNat.eq
          simp only [Nat.succPNat_coe]
          omega
        rw [ha_eq, D_mpl_succ]
        have hss : weight (Nat.succPNat k :: ss) ≤ w := by
          rw [weight_cons]
          simp only [Nat.succPNat_coe]
          omega
        exact (K_w w).mul_mem
          (ratFuncSubfield_le_K_w w (ratFuncSubfield.inv_mem z_mem_ratFuncSubfield))
          (hcl_le (Subfield.subset_closure ⟨Nat.succPNat k :: ss, hss, rfl⟩))

end OMA.MO510731Proof

theorem OMA.solution : type_of% @OMA.S_mo_510731.main := by
  intro n s x hx halg
  let W : ℕ := Finset.univ.sup (fun i : Fin n => OMA.MO510731Proof.weight (s i))
  have hle : OMA.S_mo_510731.mplExtension s ≤ OMA.MO510731Proof.K_w W := by
    refine sup_le le_sup_left (Subfield.closure_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hcl_le :
        Subfield.closure { f | ∃ t : List ℕ+, OMA.MO510731Proof.weight t ≤ W ∧ f = OMA.S_mo_510731.mpl t } ≤
          OMA.MO510731Proof.K_w W := le_sup_right
    exact hcl_le (Subfield.subset_closure
      ⟨s i, Finset.le_sup (f := fun j : Fin n => OMA.MO510731Proof.weight (s j))
        (Finset.mem_univ i), rfl⟩)
  exact (OMA.MO510731Proof.K_w_props W).2 x (hle hx) halg
