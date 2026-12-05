import OMAStatements.S_mo_423554

/-!
# Proof of MathOverflow #423554

We construct integral domains `R ⊆ S` inside `K = FractionRing (MvPolynomial (Fin 3) ℚ)` such that:
* `S = V₁ ∩ V₂` is the intersection of two independent valuation rings `V₁` (rank 2, value group
  `ℤ ×ₗ ℝ`, centered at `(1, 1, 1)` with weights `(1, 0), (0, 1), (0, √2)`) and `V₂` (rank 3,
  value group `ℤ ×ₗ ℤ ×ₗ ℤ`, centered at `(0, 0, 0)` with weights `(1, 0, 0), (0, 1, 0), (0, 0, 1)`),
  both having residue field `ℚ`.
* `PrimeSpectrum S` consists of exactly 6 prime ideals: two linearly ordered chains
  `⊥ < Q₁ < M₁` and `⊥ < P₁ < P₂ < M₂`, so `S` is catenary.
* `R = {s ∈ S | π₁ s = π₂ s}` glues `M₁` and `M₂` along their residue homomorphisms `π₁, π₂ : S → ℚ`.
  Since `ℚ ⊆ R` and `x = X 0 ∈ S` satisfies `π₁ x = 1, π₂ x = 0`, `S` is generated as an
  `R`-module by `{1, x}`, giving a finite monomorphism `R ↪ S`.
* By Lying-Over (`Algebra.IsIntegral.comap_surjective`), `PrimeSpectrum R` consists of exactly
  5 prime ideals `⊥, Q₁', P₁', P₂', M'`, forming two saturated prime chains from `⊥` to `M'` of
  lengths 3 and 4 (`[⊥, Q₁', M']` and `[⊥, P₁', P₂', M']`), so `R` is not catenary.
-/

noncomputable section

namespace OMA.Mo423554

open OMA.S_mo_423554

abbrev A : Type := MvPolynomial (Fin 3) ℚ
abbrev K : Type := FractionRing A

/-! ### 1. Generic injective weight valuation on `A = ℚ[X₀, X₁, X₂]` and `K = Frac(A)` -/

section WeightVal

variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ]

private def minDeg (φ : (Fin 3 →₀ ℕ) →+ Γ) (f : A) : Fin 3 →₀ ℕ :=
  if hf : f ≠ 0 then
    (Finset.exists_min_image f.support φ (MvPolynomial.support_nonempty.mpr hf)).choose
  else 0

private lemma minDeg_mem (φ : (Fin 3 →₀ ℕ) →+ Γ) {f : A} (hf : f ≠ 0) :
    minDeg φ f ∈ f.support := by
  simp only [minDeg, dif_pos hf]
  exact (Finset.exists_min_image f.support φ (MvPolynomial.support_nonempty.mpr hf)).choose_spec.1

private lemma minDeg_le (φ : (Fin 3 →₀ ℕ) →+ Γ) {f : A} (hf : f ≠ 0)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ f.support) : φ (minDeg φ f) ≤ φ d := by
  simp only [minDeg, dif_pos hf]
  exact (Finset.exists_min_image f.support φ (MvPolynomial.support_nonempty.mpr hf)).choose_spec.2
    d hd

private def w (φ : (Fin 3 →₀ ℕ) →+ Γ) (f : A) : Γ := φ (minDeg φ f)

private def lc (φ : (Fin 3 →₀ ℕ) →+ Γ) (f : A) : ℚ := MvPolynomial.coeff (minDeg φ f) f

private lemma lc_ne_zero (φ : (Fin 3 →₀ ℕ) →+ Γ) {f : A} (hf : f ≠ 0) : lc φ f ≠ 0 := by
  exact MvPolynomial.mem_support_iff.mp (minDeg_mem φ hf)

private lemma minDeg_eq_of {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f : A} (hf : f ≠ 0) {d : Fin 3 →₀ ℕ} (hd : d ∈ f.support)
    (hmin : ∀ e ∈ f.support, φ d ≤ φ e) : minDeg φ f = d :=
  hφ (le_antisymm (minDeg_le φ hf hd) (hmin _ (minDeg_mem φ hf)))

private lemma coeff_mul_minDeg [IsOrderedAddMonoid Γ] {φ : (Fin 3 →₀ ℕ) →+ Γ}
    (hφ : Function.Injective φ) {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) :
    MvPolynomial.coeff (minDeg φ f + minDeg φ g) (f * g) = lc φ f * lc φ g := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (minDeg φ f, minDeg φ g)]
  · rfl
  · intro x hx hne
    by_contra hnz
    have h1 : MvPolynomial.coeff x.1 f ≠ 0 := left_ne_zero_of_mul hnz
    have h2 : MvPolynomial.coeff x.2 g ≠ 0 := right_ne_zero_of_mul hnz
    have hx1 : φ (minDeg φ f) ≤ φ x.1 := minDeg_le φ hf (MvPolynomial.mem_support_iff.mpr h1)
    have hx2 : φ (minDeg φ g) ≤ φ x.2 := minDeg_le φ hg (MvPolynomial.mem_support_iff.mpr h2)
    have hsum : x.1 + x.2 = minDeg φ f + minDeg φ g :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hφsum : φ x.1 + φ x.2 = φ (minDeg φ f) + φ (minDeg φ g) := by
      rw [← map_add, ← map_add, hsum]
    have heq1 : φ x.1 = φ (minDeg φ f) := by
      by_contra h
      have hlt : φ (minDeg φ f) < φ x.1 := lt_of_le_of_ne hx1 (Ne.symm h)
      exact ne_of_gt (add_lt_add_of_lt_of_le hlt hx2) hφsum
    have heq2 : φ x.2 = φ (minDeg φ g) := by
      rw [heq1] at hφsum
      exact add_left_cancel hφsum
    exact hne (Prod.ext (hφ heq1) (hφ heq2))
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

private lemma minDeg_mul [IsOrderedAddMonoid Γ] {φ : (Fin 3 →₀ ℕ) →+ Γ}
    (hφ : Function.Injective φ) {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) :
    minDeg φ (f * g) = minDeg φ f + minDeg φ g := by
  have hcoeff : MvPolynomial.coeff (minDeg φ f + minDeg φ g) (f * g) ≠ 0 := by
    rw [coeff_mul_minDeg hφ hf hg]
    exact mul_ne_zero (lc_ne_zero φ hf) (lc_ne_zero φ hg)
  refine minDeg_eq_of hφ (mul_ne_zero hf hg) (MvPolynomial.mem_support_iff.mpr hcoeff) ?_
  intro e he
  have hce : MvPolynomial.coeff e (f * g) ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_mul] at hce
  obtain ⟨x, hx, hxz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hce
  have h1 : φ (minDeg φ f) ≤ φ x.1 :=
    minDeg_le φ hf (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxz))
  have h2 : φ (minDeg φ g) ≤ φ x.2 :=
    minDeg_le φ hg (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxz))
  rw [map_add, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, map_add]
  exact add_le_add h1 h2

private lemma w_mul [IsOrderedAddMonoid Γ] {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) : w φ (f * g) = w φ f + w φ g := by
  simp only [w, minDeg_mul hφ hf hg, map_add]

private lemma lc_mul [IsOrderedAddMonoid Γ] {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) : lc φ (f * g) = lc φ f * lc φ g := by
  simp only [lc, minDeg_mul hφ hf hg, coeff_mul_minDeg hφ hf hg]

private lemma minDeg_neg {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f : A} (hf : f ≠ 0) : minDeg φ (-f) = minDeg φ f := by
  have hsupp : (-f).support = f.support := by
    ext d
    simp [MvPolynomial.mem_support_iff]
  refine minDeg_eq_of hφ (neg_ne_zero.mpr hf) (hsupp ▸ minDeg_mem φ hf) ?_
  intro e he
  exact minDeg_le φ hf (hsupp ▸ he)

private lemma w_neg {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f : A} (hf : f ≠ 0) : w φ (-f) = w φ f := by
  simp only [w, minDeg_neg hφ hf]

private lemma lc_neg {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f : A} (hf : f ≠ 0) : lc φ (-f) = -lc φ f := by
  simp only [lc, minDeg_neg hφ hf, MvPolynomial.coeff_neg]

private lemma w_add_ge (φ : (Fin 3 →₀ ℕ) →+ Γ) {f g : A} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) : min (w φ f) (w φ g) ≤ w φ (f + g) := by
  have hmem : minDeg φ (f + g) ∈ (f + g).support := minDeg_mem φ hfg
  have hcoeff : MvPolynomial.coeff (minDeg φ (f + g)) f +
      MvPolynomial.coeff (minDeg φ (f + g)) g ≠ 0 := by
    rw [← MvPolynomial.coeff_add]
    exact MvPolynomial.mem_support_iff.mp hmem
  by_cases h1 : MvPolynomial.coeff (minDeg φ (f + g)) f ≠ 0
  · exact le_trans (min_le_left _ _) (minDeg_le φ hf (MvPolynomial.mem_support_iff.mpr h1))
  · push Not at h1
    rw [h1, zero_add] at hcoeff
    exact le_trans (min_le_right _ _) (minDeg_le φ hg (MvPolynomial.mem_support_iff.mpr hcoeff))

private lemma minDeg_add_of_lt {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (hlt : w φ f < w φ g) :
    f + g ≠ 0 ∧ minDeg φ (f + g) = minDeg φ f ∧ lc φ (f + g) = lc φ f := by
  have hg0 : MvPolynomial.coeff (minDeg φ f) g = 0 := by
    by_contra hne
    have hle := minDeg_le φ hg (MvPolynomial.mem_support_iff.mpr hne)
    exact not_lt_of_ge hle hlt
  have hcoeff : MvPolynomial.coeff (minDeg φ f) (f + g) = lc φ f := by
    rw [MvPolynomial.coeff_add, hg0, add_zero]; rfl
  have hmem : minDeg φ f ∈ (f + g).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact lc_ne_zero φ hf
  have hfg : f + g ≠ 0 := MvPolynomial.support_nonempty.mp ⟨minDeg φ f, hmem⟩
  have hmd : minDeg φ (f + g) = minDeg φ f := by
    refine minDeg_eq_of hφ hfg hmem ?_
    intro e he
    have hce : MvPolynomial.coeff e f + MvPolynomial.coeff e g ≠ 0 := by
      rw [← MvPolynomial.coeff_add]; exact MvPolynomial.mem_support_iff.mp he
    by_cases h1 : MvPolynomial.coeff e f ≠ 0
    · exact minDeg_le φ hf (MvPolynomial.mem_support_iff.mpr h1)
    · push Not at h1
      rw [h1, zero_add] at hce
      exact le_of_lt (lt_of_lt_of_le hlt (minDeg_le φ hg (MvPolynomial.mem_support_iff.mpr hce)))
  refine ⟨hfg, hmd, ?_⟩
  simp only [lc, hmd, hcoeff]

private lemma add_of_w_eq {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) (heq : w φ f = w φ g) :
    (lc φ f + lc φ g ≠ 0 → w φ (f + g) = w φ f ∧ lc φ (f + g) = lc φ f + lc φ g) ∧
    (lc φ f + lc φ g = 0 → w φ f < w φ (f + g)) := by
  have hd : minDeg φ g = minDeg φ f := hφ heq.symm
  have hcoeff : MvPolynomial.coeff (minDeg φ f) (f + g) = lc φ f + lc φ g := by
    rw [MvPolynomial.coeff_add]; simp only [lc, hd]
  constructor
  · intro hnz
    have hmem : minDeg φ f ∈ (f + g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact hnz
    have hmd : minDeg φ (f + g) = minDeg φ f := by
      refine minDeg_eq_of hφ hfg hmem ?_
      intro e he
      have hce : MvPolynomial.coeff e f + MvPolynomial.coeff e g ≠ 0 := by
        rw [← MvPolynomial.coeff_add]; exact MvPolynomial.mem_support_iff.mp he
      by_cases h1 : MvPolynomial.coeff e f ≠ 0
      · exact minDeg_le φ hf (MvPolynomial.mem_support_iff.mpr h1)
      · push Not at h1
        rw [h1, zero_add] at hce
        rw [← hd]
        exact minDeg_le φ hg (MvPolynomial.mem_support_iff.mpr hce)
    exact ⟨by simp [w, hmd], by simp [lc, hmd, hcoeff]⟩
  · intro hz
    have hle : w φ f ≤ w φ (f + g) := by
      have := w_add_ge φ hf hg hfg
      rwa [← heq, min_self] at this
    refine lt_of_le_of_ne hle ?_
    intro hweq
    have hmd : minDeg φ (f + g) = minDeg φ f := hφ hweq.symm
    have hnz := lc_ne_zero φ hfg
    rw [lc, hmd, hcoeff] at hnz
    exact hnz hz

private lemma minDeg_C {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {q : ℚ} (hq : q ≠ 0) :
    minDeg φ (MvPolynomial.C q : A) = 0 ∧ w φ (MvPolynomial.C q : A) = 0 ∧
    lc φ (MvPolynomial.C q : A) = q := by
  have hC : (MvPolynomial.C q : A) ≠ 0 := by
    intro h; exact hq (MvPolynomial.C_eq_zero.mp h)
  have hmem : (0 : Fin 3 →₀ ℕ) ∈ (MvPolynomial.C q : A).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C]; simp [hq]
  have hmd : minDeg φ (MvPolynomial.C q : A) = 0 := by
    refine minDeg_eq_of hφ hC hmem ?_
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at he
    split_ifs at he with h0
    · rw [← h0]
    · exact (he rfl).elim
  refine ⟨hmd, ?_, ?_⟩
  · simp [w, hmd]
  · simp [lc, hmd]

private lemma minDeg_X {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ) (i : Fin 3) :
    minDeg φ (MvPolynomial.X i : A) = Finsupp.single i 1 ∧
    w φ (MvPolynomial.X i : A) = φ (Finsupp.single i 1) ∧
    lc φ (MvPolynomial.X i : A) = 1 := by
  have hX : (MvPolynomial.X i : A) ≠ 0 := MvPolynomial.X_ne_zero i
  have hmem : Finsupp.single i 1 ∈ (MvPolynomial.X i : A).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X]; simp
  have hmd : minDeg φ (MvPolynomial.X i : A) = Finsupp.single i 1 := by
    refine minDeg_eq_of hφ hX hmem ?_
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at he
    split_ifs at he with h0
    · rw [← h0]
    · exact (he rfl).elim
  refine ⟨hmd, ?_, ?_⟩
  · simp [w, hmd]
  · simp [lc, hmd, MvPolynomial.coeff_X]

private lemma w_X_add_C {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    (i : Fin 3) {q : ℚ} (hq : q ≠ 0) (hpos : 0 < φ (Finsupp.single i 1)) :
    (MvPolynomial.X i + MvPolynomial.C q : A) ≠ 0 ∧
    w φ (MvPolynomial.X i + MvPolynomial.C q : A) = 0 ∧
    lc φ (MvPolynomial.X i + MvPolynomial.C q : A) = q := by
  have hC : (MvPolynomial.C q : A) ≠ 0 := fun h => hq (MvPolynomial.C_eq_zero.mp h)
  have hX : (MvPolynomial.X i : A) ≠ 0 := MvPolynomial.X_ne_zero i
  have hlt : w φ (MvPolynomial.C q : A) < w φ (MvPolynomial.X i : A) := by
    rw [(minDeg_C hφ hq).2.1, (minDeg_X hφ i).2.1]; exact hpos
  obtain ⟨hne, hmd, hlc⟩ := minDeg_add_of_lt hφ hC hX hlt
  rw [add_comm] at hne hmd hlc
  refine ⟨hne, ?_, ?_⟩
  · rw [w, hmd, (minDeg_C hφ hq).1, map_zero]
  · rw [hlc, (minDeg_C hφ hq).2.2]

/-! ### Extension of `w, lc` to `K = FractionRing A` -/

private lemma exists_frac (u : K) :
    ∃ a b : A, b ≠ 0 ∧ algebraMap A K a / algebraMap A K b = u := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := A) u
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab⟩

private def fracNum (u : K) : A := (exists_frac u).choose
private def fracDen (u : K) : A := (exists_frac u).choose_spec.choose

private lemma fracDen_ne_zero (u : K) : fracDen u ≠ 0 :=
  (exists_frac u).choose_spec.choose_spec.1

private lemma frac_eq (u : K) :
    algebraMap A K (fracNum u) / algebraMap A K (fracDen u) = u :=
  (exists_frac u).choose_spec.choose_spec.2

private lemma fracNum_ne_zero {u : K} (hu : u ≠ 0) : fracNum u ≠ 0 := by
  intro h
  apply hu
  rw [← frac_eq u, h, map_zero, zero_div]

private def val (φ : (Fin 3 →₀ ℕ) →+ Γ) (u : K) : Γ :=
  if u = 0 then 0 else w φ (fracNum u) - w φ (fracDen u)

private def res (φ : (Fin 3 →₀ ℕ) →+ Γ) (u : K) : ℚ :=
  if u = 0 then 0
  else if w φ (fracNum u) = w φ (fracDen u) then lc φ (fracNum u) / lc φ (fracDen u) else 0

private lemma res_zero (φ : (Fin 3 →₀ ℕ) →+ Γ) : res φ 0 = 0 := by
  simp [res]

variable [IsOrderedAddMonoid Γ]

private lemma val_div_of_ne_zero {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    val φ (algebraMap A K a / algebraMap A K b) = w φ a - w φ b := by
  have haK : algebraMap A K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr ha
  have hbK : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hb
  have hu : algebraMap A K a / algebraMap A K b ≠ 0 := div_ne_zero haK hbK
  simp only [val, if_neg hu]
  set u := algebraMap A K a / algebraMap A K b
  have hfdK : algebraMap A K (fracDen u) ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr (fracDen_ne_zero u)
  have hcrossK : algebraMap A K (a * fracDen u) = algebraMap A K (fracNum u * b) := by
    rw [map_mul, map_mul]
    have heq : algebraMap A K a / algebraMap A K b =
        algebraMap A K (fracNum u) / algebraMap A K (fracDen u) := (frac_eq u).symm
    exact (div_eq_div_iff hbK hfdK).mp heq
  have hcross : a * fracDen u = fracNum u * b := IsFractionRing.injective A K hcrossK
  have hw := congrArg (w φ) hcross
  rw [w_mul hφ ha (fracDen_ne_zero u), w_mul hφ (fracNum_ne_zero hu) hb] at hw
  exact sub_eq_sub_iff_add_eq_add.mpr hw.symm

private lemma res_div_of_ne_zero {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    res φ (algebraMap A K a / algebraMap A K b) =
      if w φ a = w φ b then lc φ a / lc φ b else 0 := by
  have haK : algebraMap A K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr ha
  have hbK : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hb
  have hu : algebraMap A K a / algebraMap A K b ≠ 0 := div_ne_zero haK hbK
  simp only [res, if_neg hu]
  set u := algebraMap A K a / algebraMap A K b
  have hfdK : algebraMap A K (fracDen u) ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr (fracDen_ne_zero u)
  have hcrossK : algebraMap A K (a * fracDen u) = algebraMap A K (fracNum u * b) := by
    rw [map_mul, map_mul]
    have heq : algebraMap A K a / algebraMap A K b =
        algebraMap A K (fracNum u) / algebraMap A K (fracDen u) := (frac_eq u).symm
    exact (div_eq_div_iff hbK hfdK).mp heq
  have hcross : a * fracDen u = fracNum u * b := IsFractionRing.injective A K hcrossK
  have hw : w φ (fracNum u) - w φ (fracDen u) = w φ a - w φ b := by
    have h := congrArg (w φ) hcross
    rw [w_mul hφ ha (fracDen_ne_zero u), w_mul hφ (fracNum_ne_zero hu) hb] at h
    exact sub_eq_sub_iff_add_eq_add.mpr h.symm
  have hiff : w φ (fracNum u) = w φ (fracDen u) ↔ w φ a = w φ b := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := w φ a), hw]
  split_ifs with h1 h2 h2
  · have hlc := congrArg (lc φ) hcross
    rw [lc_mul hφ ha (fracDen_ne_zero u), lc_mul hφ (fracNum_ne_zero hu) hb] at hlc
    exact (div_eq_div_iff (lc_ne_zero φ (fracDen_ne_zero u)) (lc_ne_zero φ hb)).mpr hlc.symm
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

private lemma val_algebraMap {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {a : A} (ha : a ≠ 0) : val φ (algebraMap A K a) = w φ a := by
  have h1 : (1 : A) ≠ 0 := one_ne_zero
  have heq : algebraMap A K a = algebraMap A K a / algebraMap A K 1 := by simp
  rw [heq, val_div_of_ne_zero hφ ha h1]
  have hw1 : w φ (1 : A) = 0 := by
    have := (minDeg_C hφ (one_ne_zero : (1 : ℚ) ≠ 0)).2.1
    simpa using this
  rw [hw1, sub_zero]

private lemma res_algebraMap {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {a : A} (ha : a ≠ 0) :
    res φ (algebraMap A K a) = if w φ a = 0 then lc φ a else 0 := by
  have h1 : (1 : A) ≠ 0 := one_ne_zero
  have heq : algebraMap A K a = algebraMap A K a / algebraMap A K 1 := by simp
  rw [heq, res_div_of_ne_zero hφ ha h1]
  have hC1 := minDeg_C hφ (one_ne_zero : (1 : ℚ) ≠ 0)
  have hw1 : w φ (1 : A) = 0 := by simpa using hC1.2.1
  have hlc1 : lc φ (1 : A) = 1 := by simpa using hC1.2.2
  simp [hw1, hlc1]

private lemma val_mul {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : val φ (u * v) = val φ u + val φ v := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac u
  obtain ⟨c, d, hd, rfl⟩ := exists_frac v
  have ha : a ≠ 0 := fun h => hu (by simp [h])
  have hc : c ≠ 0 := fun h => hv (by simp [h])
  have heq : (algebraMap A K a / algebraMap A K b) * (algebraMap A K c / algebraMap A K d) =
      algebraMap A K (a * c) / algebraMap A K (b * d) := by
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [heq, val_div_of_ne_zero hφ (mul_ne_zero ha hc) (mul_ne_zero hb hd),
      val_div_of_ne_zero hφ ha hb, val_div_of_ne_zero hφ hc hd,
      w_mul hφ ha hc, w_mul hφ hb hd]
  abel

private lemma val_one {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ) :
    val φ 1 = 0 := by
  have h := val_mul hφ (one_ne_zero : (1 : K) ≠ 0) (one_ne_zero : (1 : K) ≠ 0)
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero (val φ 1)).symm)

private lemma val_inv {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u : K} (hu : u ≠ 0) : val φ u⁻¹ = -val φ u := by
  have h := val_mul hφ hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, val_one hφ] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma val_div {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : val φ (u / v) = val φ u - val φ v := by
  rw [div_eq_mul_inv, val_mul hφ hu (inv_ne_zero hv), val_inv hφ hv, sub_eq_add_neg]

private lemma val_pow {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u : K} (hu : u ≠ 0) (n : ℕ) : val φ (u ^ n) = n • val φ u := by
  induction n with
  | zero => simp [val_one hφ]
  | succ n ih =>
    rw [pow_succ, val_mul hφ (pow_ne_zero n hu) hu, ih, succ_nsmul]

private lemma val_neg {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ) (u : K) :
    val φ (-u) = val φ u := by
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨a, b, hb, rfl⟩ := exists_frac u
    have ha : a ≠ 0 := fun h => hu (by simp [h])
    have heq : -(algebraMap A K a / algebraMap A K b) =
        algebraMap A K (-a) / algebraMap A K b := by rw [← neg_div, map_neg]
    rw [heq, val_div_of_ne_zero hφ (neg_ne_zero.mpr ha) hb,
        val_div_of_ne_zero hφ ha hb, w_neg hφ ha]

private lemma val_add_ge {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    min (val φ u) (val φ v) ≤ val φ (u + v) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac u
  obtain ⟨c, d, hd, rfl⟩ := exists_frac v
  have ha : a ≠ 0 := fun h => hu (by simp [h])
  have hc : c ≠ 0 := fun h => hv (by simp [h])
  have hbK : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hb
  have hdK : algebraMap A K d ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hd
  have hsum : algebraMap A K a / algebraMap A K b + algebraMap A K c / algebraMap A K d =
      algebraMap A K (a * d + c * b) / algebraMap A K (b * d) := by
    rw [div_add_div _ _ hbK hdK, map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap A K b)]
  have hadcb : a * d + c * b ≠ 0 := fun h => huv (by rw [hsum, h, map_zero, zero_div])
  rw [hsum, val_div_of_ne_zero hφ hadcb (mul_ne_zero hb hd),
      val_div_of_ne_zero hφ ha hb, val_div_of_ne_zero hφ hc hd]
  have hge := w_add_ge φ (mul_ne_zero ha hd) (mul_ne_zero hc hb) hadcb
  rw [w_mul hφ ha hd, w_mul hφ hc hb] at hge
  rw [w_mul hφ hb hd]
  have h1 : w φ a - w φ b = w φ a + w φ d - (w φ b + w φ d) := by abel
  have h2 : w φ c - w φ d = w φ c + w φ b - (w φ b + w φ d) := by abel
  rw [h1, h2]
  exact min_le_iff.mpr (by
    rcases le_total (w φ a + w φ d) (w φ c + w φ b) with h | h
    · left; exact sub_le_sub_right (le_trans (by rwa [min_eq_left h] at hge) le_rfl) _
    · right; exact sub_le_sub_right (le_trans (by rwa [min_eq_right h] at hge) le_rfl) _)

private lemma res_one {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ) : res φ 1 = 1 := by
  have heq : (1 : K) = algebraMap A K (1 : A) := by simp
  rw [heq, res_algebraMap hφ one_ne_zero]
  have hC1 := minDeg_C hφ (one_ne_zero : (1 : ℚ) ≠ 0)
  have hw1 : w φ (1 : A) = 0 := by simpa using hC1.2.1
  have hlc1 : lc φ (1 : A) = 1 := by simpa using hC1.2.2
  simp [hw1, hlc1]

private lemma res_algebraMap_C {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ) (q : ℚ) :
    res φ (algebraMap A K (MvPolynomial.C q)) = q := by
  by_cases hq : q = 0
  · subst hq; simp [res_zero]
  · have hC : (MvPolynomial.C q : A) ≠ 0 := fun h => hq (MvPolynomial.C_eq_zero.mp h)
    rw [res_algebraMap hφ hC, (minDeg_C hφ hq).2.1, if_pos rfl, (minDeg_C hφ hq).2.2]

private lemma res_eq_zero_iff {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u : K} (hu : u = 0 ∨ 0 ≤ val φ u) :
    res φ u = 0 ↔ u = 0 ∨ 0 < val φ u := by
  by_cases h0 : u = 0
  · subst h0; simp [res_zero]
  · obtain ⟨a, b, hb, rfl⟩ := exists_frac u
    have ha : a ≠ 0 := fun h => h0 (by simp [h])
    rw [val_div_of_ne_zero hφ ha hb] at hu
    rw [res_div_of_ne_zero hφ ha hb, val_div_of_ne_zero hφ ha hb]
    have hge : 0 ≤ w φ a - w φ b := hu.resolve_left h0
    simp only [h0, false_or]
    split_ifs with heq
    · constructor
      · intro hdiv
        exact (div_ne_zero (lc_ne_zero φ ha) (lc_ne_zero φ hb) hdiv).elim
      · intro hlt; rw [heq, sub_self] at hlt; exact (lt_irrefl _ hlt).elim
    · constructor
      · intro _; exact lt_of_le_of_ne hge (fun h => heq (sub_eq_zero.mp h.symm))
      · intro _; rfl

private lemma res_neg {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ) (u : K) :
    res φ (-u) = -res φ u := by
  by_cases hu : u = 0
  · subst hu; simp [res_zero]
  · obtain ⟨a, b, hb, rfl⟩ := exists_frac u
    have ha : a ≠ 0 := fun h => hu (by simp [h])
    have heq : -(algebraMap A K a / algebraMap A K b) =
        algebraMap A K (-a) / algebraMap A K b := by rw [← neg_div, map_neg]
    rw [heq, res_div_of_ne_zero hφ (neg_ne_zero.mpr ha) hb,
        res_div_of_ne_zero hφ ha hb, w_neg hφ ha, lc_neg hφ ha]
    split_ifs
    · rw [neg_div]
    · simp

private lemma res_mul {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u v : K} (hu : u = 0 ∨ 0 ≤ val φ u) (hv : v = 0 ∨ 0 ≤ val φ v) :
    res φ (u * v) = res φ u * res φ v := by
  by_cases hu0 : u = 0
  · subst hu0; simp [res_zero]
  by_cases hv0 : v = 0
  · subst hv0; simp [res_zero]
  obtain ⟨a, b, hb, rfl⟩ := exists_frac u
  obtain ⟨c, d, hd, rfl⟩ := exists_frac v
  have ha : a ≠ 0 := fun h => hu0 (by simp [h])
  have hc : c ≠ 0 := fun h => hv0 (by simp [h])
  have hu' : w φ b ≤ w φ a := sub_nonneg.mp (by
    have := hu.resolve_left hu0; rwa [val_div_of_ne_zero hφ ha hb] at this)
  have hv' : w φ d ≤ w φ c := sub_nonneg.mp (by
    have := hv.resolve_left hv0; rwa [val_div_of_ne_zero hφ hc hd] at this)
  have heq : (algebraMap A K a / algebraMap A K b) * (algebraMap A K c / algebraMap A K d) =
      algebraMap A K (a * c) / algebraMap A K (b * d) := by
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [heq, res_div_of_ne_zero hφ (mul_ne_zero ha hc) (mul_ne_zero hb hd),
      res_div_of_ne_zero hφ ha hb, res_div_of_ne_zero hφ hc hd,
      w_mul hφ ha hc, w_mul hφ hb hd, lc_mul hφ ha hc, lc_mul hφ hb hd]
  rcases eq_or_lt_of_le hu' with h1 | h1 <;> rcases eq_or_lt_of_le hv' with h2 | h2
  · rw [if_pos (by rw [h1, h2]), if_pos h1.symm, if_pos h2.symm, div_mul_div_comm]
  · rw [if_neg (ne_of_gt (add_lt_add_of_le_of_lt hu' h2)), if_pos h1.symm, if_neg (ne_of_gt h2),
        mul_zero]
  · rw [if_neg (ne_of_gt (add_lt_add_of_lt_of_le h1 hv')), if_neg (ne_of_gt h1), if_pos h2.symm,
        zero_mul]
  · rw [if_neg (ne_of_gt (add_lt_add h1 h2)), if_neg (ne_of_gt h1), if_neg (ne_of_gt h2),
        mul_zero]

private lemma res_add {φ : (Fin 3 →₀ ℕ) →+ Γ} (hφ : Function.Injective φ)
    {u v : K} (hu : u = 0 ∨ 0 ≤ val φ u) (hv : v = 0 ∨ 0 ≤ val φ v) :
    res φ (u + v) = res φ u + res φ v := by
  by_cases hu0 : u = 0
  · subst hu0; simp [res_zero]
  by_cases hv0 : v = 0
  · subst hv0; simp [res_zero]
  by_cases huv0 : u + v = 0
  · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv0
    rw [huv0, hv_eq, res_zero, res_neg hφ, add_neg_cancel]
  obtain ⟨a, b, hb, rfl⟩ := exists_frac u
  obtain ⟨c, d, hd, rfl⟩ := exists_frac v
  have ha : a ≠ 0 := fun h => hu0 (by simp [h])
  have hc : c ≠ 0 := fun h => hv0 (by simp [h])
  have hbK : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hb
  have hdK : algebraMap A K d ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hd
  set a' := a * d
  set c' := c * b
  set m := b * d
  have ha' : a' ≠ 0 := mul_ne_zero ha hd
  have hc' : c' ≠ 0 := mul_ne_zero hc hb
  have hm : m ≠ 0 := mul_ne_zero hb hd
  have hsum : algebraMap A K a / algebraMap A K b + algebraMap A K c / algebraMap A K d =
      algebraMap A K (a' + c') / algebraMap A K m := by
    rw [div_add_div _ _ hbK hdK]
    simp [a', c', m, map_add, map_mul, mul_comm (algebraMap A K b)]
  have hac' : a' + c' ≠ 0 := fun h => huv0 (by rw [hsum, h, map_zero, zero_div])
  have hu_eq : algebraMap A K a / algebraMap A K b = algebraMap A K a' / algebraMap A K m := by
    simp [a', m, map_mul, mul_div_mul_right _ _ hdK]
  have hv_eq : algebraMap A K c / algebraMap A K d = algebraMap A K c' / algebraMap A K m := by
    simp [c', m, map_mul, mul_div_mul_right _ _ hbK, mul_comm (algebraMap A K b)]
  have ha'm : w φ m ≤ w φ a' := sub_nonneg.mp (by
    have := hu.resolve_left hu0; rwa [hu_eq, val_div_of_ne_zero hφ ha' hm] at this)
  have hc'm : w φ m ≤ w φ c' := sub_nonneg.mp (by
    have := hv.resolve_left hv0; rwa [hv_eq, val_div_of_ne_zero hφ hc' hm] at this)
  rw [hsum, hu_eq, hv_eq, res_div_of_ne_zero hφ hac' hm,
      res_div_of_ne_zero hφ ha' hm, res_div_of_ne_zero hφ hc' hm]
  rcases eq_or_lt_of_le ha'm with h1 | h1 <;> rcases eq_or_lt_of_le hc'm with h2 | h2
  · have heq : w φ a' = w φ c' := h1.symm.trans h2
    have hspec := add_of_w_eq hφ ha' hc' hac' heq
    by_cases hlc0 : lc φ a' + lc φ c' = 0
    · have hgt : w φ a' < w φ (a' + c') := hspec.2 hlc0
      rw [if_neg (ne_of_gt (h1.trans_lt hgt)), if_pos h1.symm, if_pos h2.symm, ← add_div,
          hlc0, zero_div]
    · obtain ⟨hw, hlc⟩ := hspec.1 hlc0
      rw [if_pos (hw.trans h1.symm), if_pos h1.symm, if_pos h2.symm, hlc, add_div]
  · have hlt : w φ a' < w φ c' := h1.symm.trans_lt h2
    obtain ⟨_, hmd, hlc⟩ := minDeg_add_of_lt hφ ha' hc' hlt
    have hw : w φ (a' + c') = w φ m := by rw [w, hmd]; exact h1.symm
    rw [if_pos hw, if_pos h1.symm, if_neg (ne_of_gt h2), hlc, add_zero]
  · have hlt : w φ c' < w φ a' := h2.symm.trans_lt h1
    obtain ⟨_, hmd, hlc⟩ := minDeg_add_of_lt hφ hc' ha' hlt
    rw [add_comm] at hmd hlc
    have hw : w φ (a' + c') = w φ m := by rw [w, hmd]; exact h2.symm
    rw [if_pos hw, if_neg (ne_of_gt h1), if_pos h2.symm, hlc, zero_add]
  · have hgt : w φ m < w φ (a' + c') :=
      lt_of_lt_of_le (lt_min h1 h2) (w_add_ge φ ha' hc' hac')
    rw [if_neg (ne_of_gt hgt), if_neg (ne_of_gt h1), if_neg (ne_of_gt h2), add_zero]

end WeightVal

/-! ### 2. The two valuations `v₁` (rank 2) and `v₂` (rank 3) and the rings `S ⊇ R` -/

abbrev Γ₁ : Type := ℤ ×ₗ ℝ
abbrev Γ₂ : Type := ℤ ×ₗ (ℤ ×ₗ ℤ)

private def φ₁ : (Fin 3 →₀ ℕ) →+ Γ₁ where
  toFun d := toLex ((d 0 : ℤ), (d 1 : ℝ) + (d 2 : ℝ) * Real.sqrt 2)
  map_zero' := by simp
  map_add' d e := by
    apply (Equiv.apply_eq_iff_eq ofLex).mp
    ext
    · simp
    · simp; ring

private lemma φ₁_injective : Function.Injective φ₁ := by
  intro d e h
  have h1 : (ofLex (φ₁ d)).1 = (ofLex (φ₁ e)).1 := congrArg (fun x => (ofLex x).1) h
  have h2 : (ofLex (φ₁ d)).2 = (ofLex (φ₁ e)).2 := congrArg (fun x => (ofLex x).2) h
  simp only [φ₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofLex_toLex] at h1 h2
  have hd0 : d 0 = e 0 := Int.ofNat.inj h1
  have hd2 : d 2 = e 2 := by
    by_contra hne
    have hsub : ((d 2 : ℤ) - (e 2 : ℤ) : ℤ) ≠ 0 := by omega
    have hsubR : ((d 2 : ℝ) - (e 2 : ℝ)) ≠ 0 := by
      exact_mod_cast hsub
    have hsqrt : Real.sqrt 2 = (((e 1 : ℤ) - (d 1 : ℤ) : ℤ) : ℝ) /
        (((d 2 : ℤ) - (e 2 : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [eq_div_iff hsubR]
      linarith
    exact (irrational_iff_ne_rational _).mp irrational_sqrt_two
      ((e 1 : ℤ) - (d 1 : ℤ)) ((d 2 : ℤ) - (e 2 : ℤ)) hsub hsqrt
  have hd1 : d 1 = e 1 := by
    rw [hd2] at h2
    have h1R : (d 1 : ℝ) = (e 1 : ℝ) := by linarith
    exact_mod_cast h1R
  ext i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

private lemma φ₁_nonneg (d : Fin 3 →₀ ℕ) : 0 ≤ φ₁ d := by
  rw [Prod.Lex.le_iff]
  change (0 : ℤ) < (d 0 : ℤ) ∨ (0 : ℤ) = (d 0 : ℤ) ∧ (0 : ℝ) ≤ (d 1 : ℝ) + (d 2 : ℝ) * Real.sqrt 2
  by_cases h0 : d 0 = 0
  · right; refine ⟨by simp [h0], by positivity⟩
  · left; omega

private def φ₂ : (Fin 3 →₀ ℕ) →+ Γ₂ where
  toFun d := toLex ((d 0 : ℤ), toLex ((d 1 : ℤ), (d 2 : ℤ)))
  map_zero' := by simp
  map_add' d e := by
    apply (Equiv.apply_eq_iff_eq ofLex).mp
    ext
    · simp
    · apply (Equiv.apply_eq_iff_eq ofLex).mp
      ext <;> simp

private lemma φ₂_injective : Function.Injective φ₂ := by
  intro d e h
  have h1 : (ofLex (φ₂ d)).1 = (ofLex (φ₂ e)).1 := congrArg (fun x => (ofLex x).1) h
  have h2 : (ofLex (ofLex (φ₂ d)).2).1 = (ofLex (ofLex (φ₂ e)).2).1 :=
    congrArg (fun x => (ofLex (ofLex x).2).1) h
  have h3 : (ofLex (ofLex (φ₂ d)).2).2 = (ofLex (ofLex (φ₂ e)).2).2 :=
    congrArg (fun x => (ofLex (ofLex x).2).2) h
  simp only [φ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofLex_toLex] at h1 h2 h3
  ext i
  fin_cases i
  · exact Int.ofNat.inj h1
  · exact Int.ofNat.inj h2
  · exact Int.ofNat.inj h3

private lemma φ₂_nonneg (d : Fin 3 →₀ ℕ) : 0 ≤ φ₂ d := by
  rw [Prod.Lex.le_iff]
  change (0 : ℤ) < (d 0 : ℤ) ∨
    (0 : ℤ) = (d 0 : ℤ) ∧ (0 : ℤ ×ₗ ℤ) ≤ toLex ((d 1 : ℤ), (d 2 : ℤ))
  by_cases h0 : d 0 = 0
  · right
    refine ⟨by simp [h0], ?_⟩
    rw [Prod.Lex.le_iff]
    change (0 : ℤ) < (d 1 : ℤ) ∨ (0 : ℤ) = (d 1 : ℤ) ∧ (0 : ℤ) ≤ (d 2 : ℤ)
    by_cases h1 : d 1 = 0
    · right; exact ⟨by simp [h1], Int.natCast_nonneg _⟩
    · left; omega
  · left; omega

private def τ : A →+* A :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + 1)

private def τInv : A →+* A :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i - 1)

private lemma τInv_comp_τ : τInv.comp τ = RingHom.id A := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [τ, τInv]
  · intro i; simp [τ, τInv]

private lemma τ_injective : Function.Injective τ :=
  Function.LeftInverse.injective (fun f => by
    have := RingHom.congr_fun τInv_comp_τ f
    simpa using this)

private def τK : K →+* K :=
  IsFractionRing.lift (g := (algebraMap A K).comp τ)
    ((IsFractionRing.injective A K).comp τ_injective)

private lemma τK_algebraMap (f : A) : τK (algebraMap A K f) = algebraMap A K (τ f) :=
  IsFractionRing.lift_algebraMap _ f

private lemma τK_eq_zero_iff (u : K) : τK u = 0 ↔ u = 0 :=
  map_eq_zero_iff τK τK.injective

private def v₁ (u : K) : Γ₁ := val φ₁ (τK u)
private def v₂ (u : K) : Γ₂ := val φ₂ u
private def π₁ (u : K) : ℚ := res φ₁ (τK u)
private def π₂ (u : K) : ℚ := res φ₂ u

private lemma v₁_mul {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : v₁ (u * v) = v₁ u + v₁ v := by
  simp only [v₁, map_mul]
  exact val_mul φ₁_injective (by rwa [ne_eq, τK_eq_zero_iff]) (by rwa [ne_eq, τK_eq_zero_iff])

private lemma v₁_div {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : v₁ (u / v) = v₁ u - v₁ v := by
  simp only [v₁, map_div₀]
  exact val_div φ₁_injective (by rwa [ne_eq, τK_eq_zero_iff]) (by rwa [ne_eq, τK_eq_zero_iff])

private lemma v₁_inv {u : K} (hu : u ≠ 0) : v₁ u⁻¹ = -v₁ u := by
  simp only [v₁, map_inv₀]
  exact val_inv φ₁_injective (by rwa [ne_eq, τK_eq_zero_iff])

private lemma v₁_pow {u : K} (hu : u ≠ 0) (n : ℕ) : v₁ (u ^ n) = n • v₁ u := by
  simp only [v₁, map_pow]
  exact val_pow φ₁_injective (by rwa [ne_eq, τK_eq_zero_iff]) n

private lemma v₁_neg (u : K) : v₁ (-u) = v₁ u := by
  simp only [v₁, map_neg]
  exact val_neg φ₁_injective (τK u)

private lemma v₁_add_ge {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    min (v₁ u) (v₁ v) ≤ v₁ (u + v) := by
  simp only [v₁, map_add]
  exact val_add_ge φ₁_injective (by rwa [ne_eq, τK_eq_zero_iff])
    (by rwa [ne_eq, τK_eq_zero_iff]) (by rw [← map_add]; rwa [ne_eq, τK_eq_zero_iff])

private lemma v₂_mul {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : v₂ (u * v) = v₂ u + v₂ v :=
  val_mul φ₂_injective hu hv

private lemma v₂_div {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : v₂ (u / v) = v₂ u - v₂ v :=
  val_div φ₂_injective hu hv

private lemma v₂_inv {u : K} (hu : u ≠ 0) : v₂ u⁻¹ = -v₂ u :=
  val_inv φ₂_injective hu

private lemma v₂_pow {u : K} (hu : u ≠ 0) (n : ℕ) : v₂ (u ^ n) = n • v₂ u :=
  val_pow φ₂_injective hu n

private lemma v₂_add_ge {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    min (v₂ u) (v₂ v) ≤ v₂ (u + v) :=
  val_add_ge φ₂_injective hu hv huv

private lemma ofLex_nsmul_Γ₁ (n : ℕ) (g : Γ₁) :
    (ofLex (n • g)).1 = (n : ℤ) * (ofLex g).1 ∧ (ofLex (n • g)).2 = (n : ℝ) * (ofLex g).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    have h1 : (ofLex (n • g + g)).1 = (ofLex (n • g)).1 + (ofLex g).1 := rfl
    have h2 : (ofLex (n • g + g)).2 = (ofLex (n • g)).2 + (ofLex g).2 := rfl
    rw [h1, h2, ih.1, ih.2]
    push_cast
    exact ⟨by ring, by ring⟩

private def Ssub : Subring K where
  carrier := {u : K | (u = 0 ∨ 0 ≤ v₁ u) ∧ (u = 0 ∨ 0 ≤ v₂ u)}
  one_mem' := by
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · simp [v₁, val_one φ₁_injective]
    · simp [v₂, val_one φ₂_injective]
  zero_mem' := ⟨Or.inl rfl, Or.inl rfl⟩
  mul_mem' {u v} hu hv := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    by_cases hv0 : v = 0
    · subst hv0; simp
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [v₁_mul hu0 hv0]; exact add_nonneg (hu.1.resolve_left hu0) (hv.1.resolve_left hv0)
    · rw [v₂, val_mul φ₂_injective hu0 hv0]
      exact add_nonneg (hu.2.resolve_left hu0) (hv.2.resolve_left hv0)
  add_mem' {u v} hu hv := by
    by_cases hu0 : u = 0
    · subst hu0; simpa using hv
    by_cases hv0 : v = 0
    · subst hv0; simpa using hu
    by_cases huv0 : u + v = 0
    · rw [huv0]; exact ⟨Or.inl rfl, Or.inl rfl⟩
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · exact le_trans (le_min (hu.1.resolve_left hu0) (hv.1.resolve_left hv0))
        (v₁_add_ge hu0 hv0 huv0)
    · exact le_trans (le_min (hu.2.resolve_left hu0) (hv.2.resolve_left hv0))
        (val_add_ge φ₂_injective hu0 hv0 huv0)
  neg_mem' {u} hu := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [v₁_neg]; exact hu.1.resolve_left hu0
    · rw [v₂, val_neg φ₂_injective]; exact hu.2.resolve_left hu0

abbrev S : Type := ↥Ssub

private lemma π₁_mem_S (s : S) : τK s.1 = 0 ∨ 0 ≤ val φ₁ (τK s.1) := by
  rcases s.2.1 with h | h
  · left; simp [h]
  · right; exact h

private lemma π₂_mem_S (s : S) : s.1 = 0 ∨ 0 ≤ val φ₂ s.1 := s.2.2

private def Rsub : Subring S where
  carrier := {s : S | π₁ s.1 = π₂ s.1}
  one_mem' := by
    change π₁ 1 = π₂ 1
    simp only [π₁, π₂, map_one, res_one φ₁_injective, res_one φ₂_injective]
  zero_mem' := by
    change π₁ 0 = π₂ 0
    simp only [π₁, π₂, map_zero, res_zero]
  mul_mem' {a b} ha hb := by
    change π₁ (a.1 * b.1) = π₂ (a.1 * b.1)
    simp only [π₁, π₂, map_mul]
    rw [res_mul φ₁_injective (π₁_mem_S a) (π₁_mem_S b),
        res_mul φ₂_injective (π₂_mem_S a) (π₂_mem_S b)]
    exact congrArg₂ (· * ·) ha hb
  add_mem' {a b} ha hb := by
    change π₁ (a.1 + b.1) = π₂ (a.1 + b.1)
    simp only [π₁, π₂, map_add]
    rw [res_add φ₁_injective (π₁_mem_S a) (π₁_mem_S b),
        res_add φ₂_injective (π₂_mem_S a) (π₂_mem_S b)]
    exact congrArg₂ (· + ·) ha hb
  neg_mem' {a} ha := by
    change π₁ (-a.1) = π₂ (-a.1)
    simp only [π₁, π₂, map_neg]
    rw [res_neg φ₁_injective, res_neg φ₂_injective]
    exact congrArg (- ·) ha

abbrev R : Type := ↥Rsub

private def ofA (f : A) : S :=
  ⟨algebraMap A K f, by
    constructor
    · by_cases hf : f = 0
      · left; simp [hf]
      · right
        rw [v₁, τK_algebraMap, val_algebraMap φ₁_injective (by
          intro h; exact hf (τ_injective (by simpa using h)))]
        exact φ₁_nonneg _
    · by_cases hf : f = 0
      · left; simp [hf]
      · right
        rw [v₂, val_algebraMap φ₂_injective hf]
        exact φ₂_nonneg _⟩

private def xS : S := ofA (MvPolynomial.X 0)
private def yS : S := ofA (MvPolynomial.X 1)
private def zS : S := ofA (MvPolynomial.X 2)
private def XS : S := ofA (MvPolynomial.X 0 - 1)
private def YS : S := ofA (MvPolynomial.X 1 - 1)

private lemma xS_ne_zero : xS.1 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (MvPolynomial.X_ne_zero 0)

private lemma yS_ne_zero : yS.1 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (MvPolynomial.X_ne_zero 1)

private lemma zS_ne_zero : zS.1 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (MvPolynomial.X_ne_zero 2)

private lemma XS_ne_zero : XS.1 ≠ 0 := by
  have h : (MvPolynomial.X 0 - 1 : A) ≠ 0 := by
    have h0 := (w_X_add_C φ₂_injective 0 (q := -1) (by norm_num) (by
      rw [Prod.Lex.lt_iff]; left; simp [φ₂])).1
    simpa [sub_eq_add_neg] using h0
  exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h

private lemma YS_ne_zero : YS.1 ≠ 0 := by
  have h : (MvPolynomial.X 1 - 1 : A) ≠ 0 := by
    have h0 := (w_X_add_C φ₂_injective 1 (q := -1) (by norm_num) (by
      rw [Prod.Lex.lt_iff]; right; refine ⟨by simp [φ₂], ?_⟩
      rw [Prod.Lex.lt_iff]; left; simp [φ₂])).1
    simpa [sub_eq_add_neg] using h0
  exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h

private lemma v₁_xS : v₁ xS.1 = 0 := by
  change val φ₁ (τK (algebraMap A K (MvPolynomial.X 0))) = 0
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C 1 := by simp [τ]
  rw [hτ]
  have hpos : (0 : Γ₁) < φ₁ (Finsupp.single 0 1) := by
    rw [Prod.Lex.lt_iff]; left; simp [φ₁]
  have hw := w_X_add_C φ₁_injective 0 (one_ne_zero : (1 : ℚ) ≠ 0) hpos
  rw [val_algebraMap φ₁_injective hw.1, hw.2.1]

private lemma v₁_yS : v₁ yS.1 = 0 := by
  change val φ₁ (τK (algebraMap A K (MvPolynomial.X 1))) = 0
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C 1 := by simp [τ]
  rw [hτ]
  have hpos : (0 : Γ₁) < φ₁ (Finsupp.single 1 1) := by
    rw [Prod.Lex.lt_iff]; right; simp [φ₁]
  have hw := w_X_add_C φ₁_injective 1 (one_ne_zero : (1 : ℚ) ≠ 0) hpos
  rw [val_algebraMap φ₁_injective hw.1, hw.2.1]

private lemma v₁_zS : v₁ zS.1 = 0 := by
  change val φ₁ (τK (algebraMap A K (MvPolynomial.X 2))) = 0
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.X 2) = MvPolynomial.X 2 + MvPolynomial.C 1 := by simp [τ]
  rw [hτ]
  have hpos : (0 : Γ₁) < φ₁ (Finsupp.single 2 1) := by
    rw [Prod.Lex.lt_iff]; right; simp [φ₁]
  have hw := w_X_add_C φ₁_injective 2 (one_ne_zero : (1 : ℚ) ≠ 0) hpos
  rw [val_algebraMap φ₁_injective hw.1, hw.2.1]

private lemma π₁_xS : π₁ xS.1 = 1 := by
  change res φ₁ (τK (algebraMap A K (MvPolynomial.X 0))) = 1
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C 1 := by simp [τ]
  rw [hτ]
  have hpos : (0 : Γ₁) < φ₁ (Finsupp.single 0 1) := by
    rw [Prod.Lex.lt_iff]; left; simp [φ₁]
  have hw := w_X_add_C φ₁_injective 0 (one_ne_zero : (1 : ℚ) ≠ 0) hpos
  rw [res_algebraMap φ₁_injective hw.1, hw.2.1, if_pos rfl, hw.2.2]

private lemma v₁_XS : v₁ XS.1 = toLex ((1 : ℤ), (0 : ℝ)) := by
  change val φ₁ (τK (algebraMap A K (MvPolynomial.X 0 - 1))) = _
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.X 0 - 1) = MvPolynomial.X 0 := by simp [τ]
  rw [hτ, val_algebraMap φ₁_injective (MvPolynomial.X_ne_zero 0), (minDeg_X φ₁_injective 0).2.1]
  simp [φ₁]

private lemma v₁_YS : v₁ YS.1 = toLex ((0 : ℤ), (1 : ℝ)) := by
  change val φ₁ (τK (algebraMap A K (MvPolynomial.X 1 - 1))) = _
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.X 1 - 1) = MvPolynomial.X 1 := by simp [τ]
  rw [hτ, val_algebraMap φ₁_injective (MvPolynomial.X_ne_zero 1), (minDeg_X φ₁_injective 1).2.1]
  simp [φ₁]

private lemma v₂_xS : v₂ xS.1 = toLex ((1 : ℤ), toLex ((0 : ℤ), (0 : ℤ))) := by
  change val φ₂ (algebraMap A K (MvPolynomial.X 0)) = _
  rw [val_algebraMap φ₂_injective (MvPolynomial.X_ne_zero 0), (minDeg_X φ₂_injective 0).2.1]
  simp [φ₂]

private lemma v₂_yS : v₂ yS.1 = toLex ((0 : ℤ), toLex ((1 : ℤ), (0 : ℤ))) := by
  change val φ₂ (algebraMap A K (MvPolynomial.X 1)) = _
  rw [val_algebraMap φ₂_injective (MvPolynomial.X_ne_zero 1), (minDeg_X φ₂_injective 1).2.1]
  simp [φ₂]

private lemma v₂_zS : v₂ zS.1 = toLex ((0 : ℤ), toLex ((0 : ℤ), (1 : ℤ))) := by
  change val φ₂ (algebraMap A K (MvPolynomial.X 2)) = _
  rw [val_algebraMap φ₂_injective (MvPolynomial.X_ne_zero 2), (minDeg_X φ₂_injective 2).2.1]
  simp [φ₂]

private lemma π₂_xS : π₂ xS.1 = 0 := by
  rw [π₂, res_eq_zero_iff φ₂_injective (π₂_mem_S xS)]
  right
  change (0 : Γ₂) < v₂ xS.1
  rw [v₂_xS, Prod.Lex.lt_iff]; left; norm_num

private lemma v₂_XS : v₂ XS.1 = 0 := by
  change val φ₂ (algebraMap A K (MvPolynomial.X 0 - 1)) = 0
  have heq : (MvPolynomial.X 0 - 1 : A) = MvPolynomial.X 0 + MvPolynomial.C (-1) := by
    simp [sub_eq_add_neg]
  rw [heq]
  have hpos : (0 : Γ₂) < φ₂ (Finsupp.single 0 1) := by
    rw [Prod.Lex.lt_iff]; left; simp [φ₂]
  have hw := w_X_add_C φ₂_injective 0 (by norm_num : (-1 : ℚ) ≠ 0) hpos
  rw [val_algebraMap φ₂_injective hw.1, hw.2.1]

private lemma v₂_YS : v₂ YS.1 = 0 := by
  change val φ₂ (algebraMap A K (MvPolynomial.X 1 - 1)) = 0
  have heq : (MvPolynomial.X 1 - 1 : A) = MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    simp [sub_eq_add_neg]
  rw [heq]
  have hpos : (0 : Γ₂) < φ₂ (Finsupp.single 1 1) := by
    rw [Prod.Lex.lt_iff]; right; refine ⟨by simp [φ₂], ?_⟩
    rw [Prod.Lex.lt_iff]; left; simp [φ₂]
  have hw := w_X_add_C φ₂_injective 1 (by norm_num : (-1 : ℚ) ≠ 0) hpos
  rw [val_algebraMap φ₂_injective hw.1, hw.2.1]

/-! ### 3. `Module.Finite R S` -/

private def ofQ (q : ℚ) : R :=
  ⟨ofA (MvPolynomial.C q), by
    change π₁ (algebraMap A K (MvPolynomial.C q)) = π₂ (algebraMap A K (MvPolynomial.C q))
    rw [π₁, π₂, τK_algebraMap]
    have hτ : τ (MvPolynomial.C q) = MvPolynomial.C q := by simp [τ]
    rw [hτ, res_algebraMap_C φ₁_injective, res_algebraMap_C φ₂_injective]⟩

private lemma π₁_ofQ (q : ℚ) : π₁ (ofQ q).1.1 = q := by
  change res φ₁ (τK (algebraMap A K (MvPolynomial.C q))) = q
  rw [τK_algebraMap]
  have hτ : τ (MvPolynomial.C q) = MvPolynomial.C q := by simp [τ]
  rw [hτ, res_algebraMap_C φ₁_injective]

private lemma π₂_ofQ (q : ℚ) : π₂ (ofQ q).1.1 = q := by
  change res φ₂ (algebraMap A K (MvPolynomial.C q)) = q
  exact res_algebraMap_C φ₂_injective q

private lemma finite_R_S : Module.Finite R S := by
  refine ⟨⟨{1, xS}, ?_⟩⟩
  rw [eq_top_iff]
  intro s _
  let c : ℚ := π₁ s.1 - π₂ s.1
  let r₂ : R := ofQ c
  let r₁S : S := s - r₂.1 * xS
  have hr₁ : r₁S ∈ Rsub := by
    have hsub₁ : ∀ a b : S, π₁ (a - b).1 = π₁ a.1 - π₁ b.1 := fun a b => by
      change res φ₁ (τK (a.1 - b.1)) = res φ₁ (τK a.1) - res φ₁ (τK b.1)
      rw [sub_eq_add_neg, map_add, map_neg,
          res_add φ₁_injective (π₁_mem_S a) (by rw [← map_neg]; exact π₁_mem_S (-b)),
          res_neg φ₁_injective, ← sub_eq_add_neg]
    have hsub₂ : ∀ a b : S, π₂ (a - b).1 = π₂ a.1 - π₂ b.1 := fun a b => by
      change res φ₂ (a.1 - b.1) = res φ₂ a.1 - res φ₂ b.1
      rw [sub_eq_add_neg,
          res_add φ₂_injective (π₂_mem_S a) (show (-b.1) = 0 ∨ 0 ≤ val φ₂ (-b.1) from π₂_mem_S (-b)),
          res_neg φ₂_injective, ← sub_eq_add_neg]
    have hmul₁ : π₁ (r₂.1 * xS).1 = π₁ r₂.1.1 * π₁ xS.1 := by
      change res φ₁ (τK (r₂.1.1 * xS.1)) = res φ₁ (τK r₂.1.1) * res φ₁ (τK xS.1)
      rw [map_mul, res_mul φ₁_injective (π₁_mem_S r₂.1) (π₁_mem_S xS)]
    have hmul₂ : π₂ (r₂.1 * xS).1 = π₂ r₂.1.1 * π₂ xS.1 :=
      res_mul φ₂_injective (π₂_mem_S r₂.1) (π₂_mem_S xS)
    change π₁ (s - r₂.1 * xS).1 = π₂ (s - r₂.1 * xS).1
    rw [hsub₁ s (r₂.1 * xS), hsub₂ s (r₂.1 * xS), hmul₁, hmul₂,
        π₁_ofQ c, π₂_ofQ c, π₁_xS, π₂_xS]
    simp [c]
  let r₁ : R := ⟨r₁S, hr₁⟩
  have hs : s = r₁ • (1 : S) + r₂ • xS := by
    change s = r₁S * 1 + r₂.1 * xS
    simp [r₁S]
  rw [hs]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ r₁ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ r₂ (Submodule.subset_span (by simp)))

/-! ### 4. Complete classification of `PrimeSpectrum S` (6 primes) and `IsCatenary S` -/

private lemma lex1_add_pos_of_nonneg {a b : Γ₁} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < (ofLex (a + b)).1 ↔ 0 < (ofLex a).1 ∨ 0 < (ofLex b).1 := by
  have hz : (ofLex (0 : Γ₁)).1 = 0 := rfl
  have ha1 : 0 ≤ (ofLex a).1 := by
    rw [Prod.Lex.le_iff, hz] at ha; rcases ha with h | ⟨h, _⟩ <;> omega
  have hb1 : 0 ≤ (ofLex b).1 := by
    rw [Prod.Lex.le_iff, hz] at hb; rcases hb with h | ⟨h, _⟩ <;> omega
  have hadd : (ofLex (a + b)).1 = (ofLex a).1 + (ofLex b).1 := rfl
  rw [hadd]; omega

private lemma lex2_add_pos_of_nonneg {a b : Γ₂} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < (ofLex (a + b)).1 ↔ 0 < (ofLex a).1 ∨ 0 < (ofLex b).1 := by
  have hz : (ofLex (0 : Γ₂)).1 = 0 := rfl
  have ha1 : 0 ≤ (ofLex a).1 := by
    rw [Prod.Lex.le_iff, hz] at ha; rcases ha with h | ⟨h, _⟩ <;> omega
  have hb1 : 0 ≤ (ofLex b).1 := by
    rw [Prod.Lex.le_iff, hz] at hb; rcases hb with h | ⟨h, _⟩ <;> omega
  have hadd : (ofLex (a + b)).1 = (ofLex a).1 + (ofLex b).1 := rfl
  rw [hadd]; omega

private def Q₁ : Ideal S where
  carrier := {s : S | s = 0 ∨ 0 < (ofLex (v₁ s.1)).1}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab0 : a + b = 0
    · exact Or.inl hab0
    right
    have ha' : 0 < (ofLex (v₁ a.1)).1 := ha.resolve_left ha0
    have hb' : 0 < (ofLex (v₁ b.1)).1 := hb.resolve_left hb0
    have hge := v₁_add_ge (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0)
      (Subtype.coe_ne_coe.mpr hab0)
    have hmin : 0 < (ofLex (min (v₁ a.1) (v₁ b.1))).1 := by
      rcases le_total (v₁ a.1) (v₁ b.1) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    rw [Prod.Lex.le_iff] at hge
    change 0 < (ofLex (v₁ (a.1 + b.1))).1
    rcases hge with h | ⟨h, _⟩ <;> omega
  smul_mem' r {a} ha := by
    rw [smul_eq_mul]
    by_cases hr0 : r = 0
    · subst hr0; simp
    by_cases ha0 : a = 0
    · subst ha0; simp
    right
    have hmul : v₁ (r * a).1 = v₁ r.1 + v₁ a.1 :=
      v₁_mul (Subtype.coe_ne_coe.mpr hr0) (Subtype.coe_ne_coe.mpr ha0)
    rw [hmul, lex1_add_pos_of_nonneg (r.2.1.resolve_left (Subtype.coe_ne_coe.mpr hr0))
      (a.2.1.resolve_left (Subtype.coe_ne_coe.mpr ha0))]
    exact Or.inr (ha.resolve_left ha0)

private lemma Q₁_isPrime : Q₁.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : S) ∈ Q₁ := htop ▸ Submodule.mem_top
    rcases h1 with h | h
    · exact one_ne_zero h
    · have hv1 : v₁ (1 : S).1 = 0 := by simp [v₁, val_one φ₁_injective]
      rw [hv1] at h; exact lt_irrefl _ h
  · intro a b hab
    by_cases ha0 : a = 0
    · left; exact Or.inl ha0
    by_cases hb0 : b = 0
    · right; exact Or.inl hb0
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have hpos : 0 < (ofLex (v₁ (a * b).1)).1 := hab.resolve_left hab0
    rw [show (a * b).1 = a.1 * b.1 from rfl,
        v₁_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0),
        lex1_add_pos_of_nonneg (a.2.1.resolve_left (Subtype.coe_ne_coe.mpr ha0))
          (b.2.1.resolve_left (Subtype.coe_ne_coe.mpr hb0))] at hpos
    exact hpos.imp Or.inr Or.inr

private def M₁ : Ideal S where
  carrier := {s : S | s = 0 ∨ 0 < v₁ s.1}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab0 : a + b = 0
    · exact Or.inl hab0
    right
    exact lt_of_lt_of_le (lt_min (ha.resolve_left ha0) (hb.resolve_left hb0))
      (v₁_add_ge (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0)
        (Subtype.coe_ne_coe.mpr hab0))
  smul_mem' r {a} ha := by
    rw [smul_eq_mul]
    by_cases hr0 : r = 0
    · subst hr0; simp
    by_cases ha0 : a = 0
    · subst ha0; simp
    right
    rw [show (r * a).1 = r.1 * a.1 from rfl,
        v₁_mul (Subtype.coe_ne_coe.mpr hr0) (Subtype.coe_ne_coe.mpr ha0)]
    exact add_pos_of_nonneg_of_pos (r.2.1.resolve_left (Subtype.coe_ne_coe.mpr hr0))
      (ha.resolve_left ha0)

private lemma M₁_isPrime : M₁.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : S) ∈ M₁ := htop ▸ Submodule.mem_top
    rcases h1 with h | h
    · exact one_ne_zero h
    · have hv1 : v₁ (1 : S).1 = 0 := by simp [v₁, val_one φ₁_injective]
      rw [hv1] at h; exact lt_irrefl _ h
  · intro a b hab
    by_cases ha0 : a = 0
    · left; exact Or.inl ha0
    by_cases hb0 : b = 0
    · right; exact Or.inl hb0
    have hpos : 0 < v₁ (a * b).1 := hab.resolve_left (mul_ne_zero ha0 hb0)
    rw [show (a * b).1 = a.1 * b.1 from rfl,
        v₁_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0)] at hpos
    rcases eq_or_lt_of_le (a.2.1.resolve_left (Subtype.coe_ne_coe.mpr ha0)) with ha | ha
    · right; right; rwa [← ha, zero_add] at hpos
    · left; right; exact ha

private def P₁ : Ideal S where
  carrier := {s : S | s = 0 ∨ 0 < (ofLex (v₂ s.1)).1}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab0 : a + b = 0
    · exact Or.inl hab0
    right
    have ha' : 0 < (ofLex (v₂ a.1)).1 := ha.resolve_left ha0
    have hb' : 0 < (ofLex (v₂ b.1)).1 := hb.resolve_left hb0
    have hge := v₂_add_ge (Subtype.coe_ne_coe.mpr ha0)
      (Subtype.coe_ne_coe.mpr hb0) (Subtype.coe_ne_coe.mpr hab0)
    have hmin : 0 < (ofLex (min (v₂ a.1) (v₂ b.1))).1 := by
      rcases le_total (v₂ a.1) (v₂ b.1) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    rw [Prod.Lex.le_iff] at hge
    change 0 < (ofLex (v₂ (a.1 + b.1))).1
    rcases hge with h | ⟨h, _⟩ <;> omega
  smul_mem' r {a} ha := by
    rw [smul_eq_mul]
    by_cases hr0 : r = 0
    · subst hr0; simp
    by_cases ha0 : a = 0
    · subst ha0; simp
    right
    have hmul : v₂ (r * a).1 = v₂ r.1 + v₂ a.1 :=
      v₂_mul (Subtype.coe_ne_coe.mpr hr0) (Subtype.coe_ne_coe.mpr ha0)
    rw [hmul, lex2_add_pos_of_nonneg (r.2.2.resolve_left (Subtype.coe_ne_coe.mpr hr0))
      (a.2.2.resolve_left (Subtype.coe_ne_coe.mpr ha0))]
    exact Or.inr (ha.resolve_left ha0)

private lemma P₁_isPrime : P₁.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : S) ∈ P₁ := htop ▸ Submodule.mem_top
    rcases h1 with h | h
    · exact one_ne_zero h
    · have hv : v₂ (1 : S).1 = 0 := val_one φ₂_injective
      rw [hv] at h; exact lt_irrefl _ h
  · intro a b hab
    by_cases ha0 : a = 0
    · left; exact Or.inl ha0
    by_cases hb0 : b = 0
    · right; exact Or.inl hb0
    have hpos : 0 < (ofLex (v₂ (a * b).1)).1 := hab.resolve_left (mul_ne_zero ha0 hb0)
    rw [show (a * b).1 = a.1 * b.1 from rfl,
        v₂_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0),
        lex2_add_pos_of_nonneg (a.2.2.resolve_left (Subtype.coe_ne_coe.mpr ha0))
          (b.2.2.resolve_left (Subtype.coe_ne_coe.mpr hb0))] at hpos
    exact hpos.imp Or.inr Or.inr

private def p2Cond (g : Γ₂) : Prop :=
  0 < (ofLex g).1 ∨ ((ofLex g).1 = 0 ∧ 0 < (ofLex (ofLex g).2).1)

private lemma p2Cond_mono {a b : Γ₂} (ha : p2Cond a) (hab : a ≤ b) : p2Cond b := by
  rw [Prod.Lex.le_iff] at hab
  rcases ha with h1 | ⟨h1, h2⟩
  · rcases hab with h | ⟨h, _⟩
    · left; omega
    · left; omega
  · rcases hab with h | ⟨h, h'⟩
    · left; omega
    · rw [Prod.Lex.le_iff] at h'
      right; refine ⟨by omega, ?_⟩
      rcases h' with h'' | ⟨h'', _⟩ <;> omega

private lemma p2Cond_add_iff {a b : Γ₂} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p2Cond (a + b) ↔ p2Cond a ∨ p2Cond b := by
  have hz1 : (ofLex (0 : Γ₂)).1 = 0 := rfl
  have hz2 : (ofLex (ofLex (0 : Γ₂)).2).1 = 0 := rfl
  have ha1 : 0 ≤ (ofLex a).1 := by
    rw [Prod.Lex.le_iff, hz1] at ha; rcases ha with h | ⟨h, _⟩ <;> omega
  have hb1 : 0 ≤ (ofLex b).1 := by
    rw [Prod.Lex.le_iff, hz1] at hb; rcases hb with h | ⟨h, _⟩ <;> omega
  have ha2 : (ofLex a).1 = 0 → 0 ≤ (ofLex (ofLex a).2).1 := by
    intro h0; rw [Prod.Lex.le_iff, hz1] at ha
    rcases ha with h | ⟨_, h'⟩
    · omega
    · rw [Prod.Lex.le_iff, hz2] at h'; rcases h' with h | ⟨h, _⟩ <;> omega
  have hb2 : (ofLex b).1 = 0 → 0 ≤ (ofLex (ofLex b).2).1 := by
    intro h0; rw [Prod.Lex.le_iff, hz1] at hb
    rcases hb with h | ⟨_, h'⟩
    · omega
    · rw [Prod.Lex.le_iff, hz2] at h'; rcases h' with h | ⟨h, _⟩ <;> omega
  have h1 : (ofLex (a + b)).1 = (ofLex a).1 + (ofLex b).1 := rfl
  have h2 : (ofLex (ofLex (a + b)).2).1 = (ofLex (ofLex a).2).1 + (ofLex (ofLex b).2).1 := rfl
  simp only [p2Cond, h1, h2]
  constructor
  · rintro (h | ⟨hz, h⟩)
    · by_cases ha0 : (ofLex a).1 = 0
      · right; left; omega
      · left; left; omega
    · have ha0 : (ofLex a).1 = 0 := by omega
      have hb0 : (ofLex b).1 = 0 := by omega
      have := ha2 ha0; have := hb2 hb0
      by_cases h2a : (ofLex (ofLex a).2).1 = 0
      · right; right; exact ⟨hb0, by omega⟩
      · left; right; exact ⟨ha0, by omega⟩
  · rintro ((h | ⟨ha0, h⟩) | (h | ⟨hb0, h⟩))
    · left; omega
    · by_cases hb0 : (ofLex b).1 = 0
      · right; refine ⟨by omega, ?_⟩; have := hb2 hb0; omega
      · left; omega
    · left; omega
    · by_cases ha0 : (ofLex a).1 = 0
      · right; refine ⟨by omega, ?_⟩; have := ha2 ha0; omega
      · left; omega

private def P₂ : Ideal S where
  carrier := {s : S | s = 0 ∨ p2Cond (v₂ s.1)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab0 : a + b = 0
    · exact Or.inl hab0
    right
    have hmin : p2Cond (min (v₂ a.1) (v₂ b.1)) := by
      rcases le_total (v₂ a.1) (v₂ b.1) with h | h
      · rw [min_eq_left h]; exact ha.resolve_left ha0
      · rw [min_eq_right h]; exact hb.resolve_left hb0
    exact p2Cond_mono hmin (v₂_add_ge (Subtype.coe_ne_coe.mpr ha0)
      (Subtype.coe_ne_coe.mpr hb0) (Subtype.coe_ne_coe.mpr hab0))
  smul_mem' r {a} ha := by
    rw [smul_eq_mul]
    by_cases hr0 : r = 0
    · subst hr0; simp
    by_cases ha0 : a = 0
    · subst ha0; simp
    right
    rw [show (r * a).1 = r.1 * a.1 from rfl,
        v₂_mul (Subtype.coe_ne_coe.mpr hr0) (Subtype.coe_ne_coe.mpr ha0),
        p2Cond_add_iff (r.2.2.resolve_left (Subtype.coe_ne_coe.mpr hr0))
          (a.2.2.resolve_left (Subtype.coe_ne_coe.mpr ha0))]
    exact Or.inr (ha.resolve_left ha0)

private lemma P₂_isPrime : P₂.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : S) ∈ P₂ := htop ▸ Submodule.mem_top
    rcases h1 with h | h
    · exact one_ne_zero h
    · have hv : v₂ (1 : S).1 = 0 := val_one φ₂_injective
      rw [hv] at h; rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  · intro a b hab
    by_cases ha0 : a = 0
    · left; exact Or.inl ha0
    by_cases hb0 : b = 0
    · right; exact Or.inl hb0
    have hp : p2Cond (v₂ (a * b).1) := hab.resolve_left (mul_ne_zero ha0 hb0)
    rw [show (a * b).1 = a.1 * b.1 from rfl,
        v₂_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0),
        p2Cond_add_iff (a.2.2.resolve_left (Subtype.coe_ne_coe.mpr ha0))
          (b.2.2.resolve_left (Subtype.coe_ne_coe.mpr hb0))] at hp
    exact hp.imp Or.inr Or.inr

private def M₂ : Ideal S where
  carrier := {s : S | s = 0 ∨ 0 < v₂ s.1}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab0 : a + b = 0
    · exact Or.inl hab0
    right
    exact lt_of_lt_of_le (lt_min (ha.resolve_left ha0) (hb.resolve_left hb0))
      (v₂_add_ge (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0)
        (Subtype.coe_ne_coe.mpr hab0))
  smul_mem' r {a} ha := by
    rw [smul_eq_mul]
    by_cases hr0 : r = 0
    · subst hr0; simp
    by_cases ha0 : a = 0
    · subst ha0; simp
    right
    rw [show (r * a).1 = r.1 * a.1 from rfl,
        v₂_mul (Subtype.coe_ne_coe.mpr hr0) (Subtype.coe_ne_coe.mpr ha0)]
    exact add_pos_of_nonneg_of_pos (r.2.2.resolve_left (Subtype.coe_ne_coe.mpr hr0))
      (ha.resolve_left ha0)

private lemma M₂_isPrime : M₂.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : S) ∈ M₂ := htop ▸ Submodule.mem_top
    rcases h1 with h | h
    · exact one_ne_zero h
    · have hv : v₂ (1 : S).1 = 0 := val_one φ₂_injective
      rw [hv] at h; exact lt_irrefl _ h
  · intro a b hab
    by_cases ha0 : a = 0
    · left; exact Or.inl ha0
    by_cases hb0 : b = 0
    · right; exact Or.inl hb0
    have hpos : 0 < v₂ (a * b).1 := hab.resolve_left (mul_ne_zero ha0 hb0)
    rw [show (a * b).1 = a.1 * b.1 from rfl,
        v₂_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0)] at hpos
    rcases eq_or_lt_of_le (a.2.2.resolve_left (Subtype.coe_ne_coe.mpr ha0)) with ha | ha
    · right; right; rwa [← ha, zero_add] at hpos
    · left; right; exact ha

private lemma prime_le_M₁_or_M₂ (P : Ideal S) [hP : P.IsPrime] : P ≤ M₁ ∨ P ≤ M₂ := by
  have hsub : ∀ s ∈ P, s ∈ M₁ ∨ s ∈ M₂ := by
    intro s hs
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hs0 : s ≠ 0 := fun h => h1 (Or.inl h)
    have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
    have hv1 : v₁ s.1 = 0 :=
      le_antisymm (le_of_not_gt fun h => h1 (Or.inr h)) (s.2.1.resolve_left hsK)
    have hv2 : v₂ s.1 = 0 :=
      le_antisymm (le_of_not_gt fun h => h2 (Or.inr h)) (s.2.2.resolve_left hsK)
    have hinv : s.1⁻¹ ∈ Ssub := by
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · rw [v₁_inv hsK, hv1, neg_zero]
      · rw [v₂_inv hsK, hv2, neg_zero]
    have hunit : (⟨s.1⁻¹, hinv⟩ : S) * s = 1 := Subtype.ext (inv_mul_cancel₀ hsK)
    have h1P : (1 : S) ∈ P := hunit ▸ P.mul_mem_left _ hs
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  obtain ⟨a, haP, ha1⟩ := SetLike.not_le_iff_exists.mp h1
  obtain ⟨b, hbP, hb2⟩ := SetLike.not_le_iff_exists.mp h2
  have ha2 : a ∈ M₂ := (hsub a haP).resolve_left ha1
  have hb1 : b ∈ M₁ := (hsub b hbP).resolve_right hb2
  rcases hsub (a + b) (P.add_mem haP hbP) with hab1 | hab2
  · exact ha1 (by simpa using M₁.sub_mem hab1 hb1)
  · exact hb2 (by simpa using M₂.sub_mem hab2 ha2)

private lemma mem_prime_of_v₁_le {P : Ideal S} [hP : P.IsPrime] (hPM : P ≤ M₁)
    {s t : S} (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hle : v₁ s.1 ≤ v₁ t.1) (hsP : s ∈ P) : t ∈ P := by
  have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
  have htK : t.1 ≠ 0 := Subtype.coe_ne_coe.mpr ht0
  let N : ℕ := (1 - (ofLex (v₂ t.1 - v₂ s.1)).1).toNat
  let wS : S := xS ^ N
  have hwK : wS.1 ≠ 0 := by
    change xS.1 ^ N ≠ 0; exact pow_ne_zero N xS_ne_zero
  have hwv1 : v₁ wS.1 = 0 := by
    change v₁ (xS.1 ^ N) = 0
    rw [v₁_pow xS_ne_zero N, v₁_xS, nsmul_zero]
  have hw_not_P : wS ∉ P := fun h => by
    rcases hPM h with h0 | hlt
    · exact hwK (congrArg Subtype.val h0)
    · rw [hwv1] at hlt; exact lt_irrefl _ hlt
  have hu_mem : wS.1 * t.1 / s.1 ∈ Ssub := by
    have hwtK : wS.1 * t.1 ≠ 0 := mul_ne_zero hwK htK
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [v₁_div hwtK hsK, v₁_mul hwK htK, hwv1, zero_add]
      exact sub_nonneg.mpr hle
    · rw [v₂_div hwtK hsK, v₂_mul hwK htK]
      have hwv2 : v₂ wS.1 = toLex ((N : ℤ), toLex ((0 : ℤ), (0 : ℤ))) := by
        change v₂ (xS.1 ^ N) = _
        rw [v₂_pow xS_ne_zero N, v₂_xS]
        apply (Equiv.apply_eq_iff_eq ofLex).mp
        ext
        · simp
        · apply (Equiv.apply_eq_iff_eq ofLex).mp
          ext <;> simp
      rw [show v₂ wS.1 + v₂ t.1 - v₂ s.1 = v₂ wS.1 + (v₂ t.1 - v₂ s.1) by abel,
          hwv2, Prod.Lex.le_iff]
      left
      change (0 : ℤ) < (N : ℤ) + (ofLex (v₂ t.1 - v₂ s.1)).1
      omega
  let uS : S := ⟨wS.1 * t.1 / s.1, hu_mem⟩
  have heq : wS * t = uS * s := Subtype.ext (by simp [uS, div_mul_cancel₀ _ hsK])
  have hwtP : wS * t ∈ P := heq ▸ P.mul_mem_left uS hsP
  exact (hP.mem_or_mem hwtP).resolve_left hw_not_P

private lemma mem_prime_of_v₂_le {P : Ideal S} [hP : P.IsPrime] (hPM : P ≤ M₂)
    {s t : S} (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hle : v₂ s.1 ≤ v₂ t.1) (hsP : s ∈ P) : t ∈ P := by
  have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
  have htK : t.1 ≠ 0 := Subtype.coe_ne_coe.mpr ht0
  let N : ℕ := (1 - (ofLex (v₁ t.1 - v₁ s.1)).1).toNat
  let wS : S := XS ^ N
  have hwK : wS.1 ≠ 0 := by
    change XS.1 ^ N ≠ 0; exact pow_ne_zero N XS_ne_zero
  have hwv2 : v₂ wS.1 = 0 := by
    change v₂ (XS.1 ^ N) = 0
    rw [v₂_pow XS_ne_zero N, v₂_XS, nsmul_zero]
  have hw_not_P : wS ∉ P := fun h => by
    rcases hPM h with h0 | hlt
    · exact hwK (congrArg Subtype.val h0)
    · rw [hwv2] at hlt; exact lt_irrefl _ hlt
  have hu_mem : wS.1 * t.1 / s.1 ∈ Ssub := by
    have hwtK : wS.1 * t.1 ≠ 0 := mul_ne_zero hwK htK
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [v₁_div hwtK hsK, v₁_mul hwK htK]
      have hwv1 : v₁ wS.1 = toLex ((N : ℤ), (0 : ℝ)) := by
        change v₁ (XS.1 ^ N) = _
        rw [v₁_pow XS_ne_zero N, v₁_XS]
        apply (Equiv.apply_eq_iff_eq ofLex).mp
        ext <;> simp
      rw [show v₁ wS.1 + v₁ t.1 - v₁ s.1 = v₁ wS.1 + (v₁ t.1 - v₁ s.1) by abel,
          hwv1, Prod.Lex.le_iff]
      left
      change (0 : ℤ) < (N : ℤ) + (ofLex (v₁ t.1 - v₁ s.1)).1
      omega
    · rw [v₂, val_div φ₂_injective hwtK hsK, val_mul φ₂_injective hwK htK]
      change v₂ wS.1 + v₂ t.1 - v₂ s.1 ≥ 0
      rw [hwv2, zero_add]
      exact sub_nonneg.mpr hle
  let uS : S := ⟨wS.1 * t.1 / s.1, hu_mem⟩
  have heq : wS * t = uS * s := Subtype.ext (by simp [uS, div_mul_cancel₀ _ hsK])
  have hwtP : wS * t ∈ P := heq ▸ P.mul_mem_left uS hsP
  exact (hP.mem_or_mem hwtP).resolve_left hw_not_P

private lemma prime_le_M₁_cases {P : Ideal S} [hP : P.IsPrime] (hPM : P ≤ M₁) :
    P = ⊥ ∨ P = Q₁ ∨ P = M₁ := by
  have hXS0 : XS ≠ 0 := fun h => XS_ne_zero (congrArg Subtype.val h)
  have hYS0 : YS ≠ 0 := fun h => YS_ne_zero (congrArg Subtype.val h)
  have hmem_pos1 : ∀ {s : S}, s ≠ 0 → 0 < (ofLex (v₁ s.1)).1 → (s ∈ P ↔ XS ∈ P) := by
    intro s hs0 ha
    have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
    constructor
    · intro hsP
      let k : ℕ := ((ofLex (v₁ s.1)).1 + 1).toNat
      have hle : v₁ s.1 ≤ v₁ (XS ^ k).1 := by
        change v₁ s.1 ≤ v₁ (XS.1 ^ k)
        rw [v₁_pow XS_ne_zero k, v₁_XS, Prod.Lex.le_iff]
        left
        change (ofLex (v₁ s.1)).1 < (k : ℤ) * 1
        omega
      have hpow : XS ^ k ∈ P := mem_prime_of_v₁_le hPM hs0 (pow_ne_zero k hXS0) hle hsP
      exact hP.mem_of_pow_mem k hpow
    · intro hXP
      have hle : v₁ XS.1 ≤ v₁ (s ^ 2).1 := by
        change v₁ XS.1 ≤ v₁ (s.1 ^ 2)
        rw [v₁_pow hsK 2, v₁_XS, Prod.Lex.le_iff]
        left
        change (1 : ℤ) < 2 * (ofLex (v₁ s.1)).1
        omega
      have hpow : s ^ 2 ∈ P := mem_prime_of_v₁_le hPM hXS0 (pow_ne_zero 2 hs0) hle hXP
      exact hP.mem_of_pow_mem 2 hpow
  have hmem_pos2 : ∀ {s : S}, s ≠ 0 → (ofLex (v₁ s.1)).1 = 0 → 0 < (ofLex (v₁ s.1)).2 →
      (s ∈ P ↔ YS ∈ P) := by
    intro s hs0 ha hb
    have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
    constructor
    · intro hsP
      obtain ⟨m, hm⟩ := exists_nat_gt (ofLex (v₁ s.1)).2
      have hle : v₁ s.1 ≤ v₁ (YS ^ m).1 := by
        change v₁ s.1 ≤ v₁ (YS.1 ^ m)
        rw [v₁_pow YS_ne_zero m, v₁_YS, Prod.Lex.le_iff]
        right
        rw [(ofLex_nsmul_Γ₁ m (toLex ((0 : ℤ), (1 : ℝ)))).1,
            (ofLex_nsmul_Γ₁ m (toLex ((0 : ℤ), (1 : ℝ)))).2]
        simp only [ofLex_toLex, mul_zero, mul_one]
        exact ⟨ha, le_of_lt hm⟩
      have hpow : YS ^ m ∈ P := mem_prime_of_v₁_le hPM hs0 (pow_ne_zero m hYS0) hle hsP
      exact hP.mem_of_pow_mem m hpow
    · intro hYP
      obtain ⟨n, hn⟩ := exists_nat_gt ((ofLex (v₁ s.1)).2⁻¹)
      have hn' : (1 : ℝ) < (n : ℝ) * (ofLex (v₁ s.1)).2 := by
        have := mul_lt_mul_of_pos_right hn hb
        rwa [inv_mul_cancel₀ (ne_of_gt hb)] at this
      have hle : v₁ YS.1 ≤ v₁ (s ^ n).1 := by
        change v₁ YS.1 ≤ v₁ (s.1 ^ n)
        rw [v₁_pow hsK n, v₁_YS, Prod.Lex.le_iff]
        right
        rw [(ofLex_nsmul_Γ₁ n (v₁ s.1)).1, (ofLex_nsmul_Γ₁ n (v₁ s.1)).2]
        simp only [ofLex_toLex, ha, mul_zero]
        exact ⟨trivial, le_of_lt hn'⟩
      have hpow : s ^ n ∈ P := mem_prime_of_v₁_le hPM hYS0 (pow_ne_zero n hs0) hle hYP
      exact hP.mem_of_pow_mem n hpow
  have hYX : YS ∈ P → XS ∈ P := fun hYP => by
    have hle : v₁ YS.1 ≤ v₁ XS.1 := by
      rw [v₁_YS, v₁_XS, Prod.Lex.le_iff]; left; norm_num
    exact mem_prime_of_v₁_le hPM hYS0 hXS0 hle hYP
  by_cases hY : YS ∈ P
  · right; right
    ext s
    constructor
    · exact fun hs => hPM hs
    · intro hsM
      rcases hsM with rfl | hlt
      · exact P.zero_mem
      · have hs0 : s ≠ 0 := by
          intro h; subst h; simp [v₁, val] at hlt
        rw [Prod.Lex.lt_iff] at hlt
        rcases hlt with h1 | ⟨h1, h2⟩
        · exact (hmem_pos1 hs0 h1).mpr (hYX hY)
        · exact (hmem_pos2 hs0 h1.symm h2).mpr hY
  · by_cases hX : XS ∈ P
    · right; left
      ext s
      constructor
      · intro hsP
        by_cases hs0 : s = 0
        · exact Or.inl hs0
        · have hsM : 0 < v₁ s.1 := (hPM hsP).resolve_left hs0
          rw [Prod.Lex.lt_iff] at hsM
          rcases hsM with h1 | ⟨h1, h2⟩
          · exact Or.inr h1
          · exact (hY ((hmem_pos2 hs0 h1.symm h2).mp hsP)).elim
      · intro hsQ
        rcases hsQ with rfl | h1
        · exact P.zero_mem
        · have hs0 : s ≠ 0 := by
            intro h; subst h; simp [v₁, val] at h1
          exact (hmem_pos1 hs0 h1).mpr hX
    · left
      ext s
      simp only [Submodule.mem_bot]
      constructor
      · intro hsP
        by_contra hs0
        have hsM : 0 < v₁ s.1 := (hPM hsP).resolve_left hs0
        rw [Prod.Lex.lt_iff] at hsM
        rcases hsM with h1 | ⟨h1, h2⟩
        · exact hX ((hmem_pos1 hs0 h1).mp hsP)
        · exact hY ((hmem_pos2 hs0 h1.symm h2).mp hsP)
      · rintro rfl; exact P.zero_mem

private lemma prime_le_M₂_cases {P : Ideal S} [hP : P.IsPrime] (hPM : P ≤ M₂) :
    P = ⊥ ∨ P = P₁ ∨ P = P₂ ∨ P = M₂ := by
  have hx0 : xS ≠ 0 := fun h => xS_ne_zero (congrArg Subtype.val h)
  have hy0 : yS ≠ 0 := fun h => yS_ne_zero (congrArg Subtype.val h)
  have hz0 : zS ≠ 0 := fun h => zS_ne_zero (congrArg Subtype.val h)
  have hmem_pos1 : ∀ {s : S}, s ≠ 0 → 0 < (ofLex (v₂ s.1)).1 → (s ∈ P ↔ xS ∈ P) := by
    intro s hs0 ha
    have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
    constructor
    · intro hsP
      let k : ℕ := ((ofLex (v₂ s.1)).1 + 1).toNat
      have hle : v₂ s.1 ≤ v₂ (xS ^ k).1 := by
        change val φ₂ s.1 ≤ val φ₂ (xS.1 ^ k)
        rw [val_pow φ₂_injective xS_ne_zero k, show val φ₂ xS.1 = v₂ xS.1 from rfl, v₂_xS,
            Prod.Lex.le_iff]
        left
        change (ofLex (v₂ s.1)).1 < (k : ℤ) * 1
        omega
      exact hP.mem_of_pow_mem k (mem_prime_of_v₂_le hPM hs0 (pow_ne_zero k hx0) hle hsP)
    · intro hxP
      have hle : v₂ xS.1 ≤ v₂ (s ^ 2).1 := by
        change v₂ xS.1 ≤ val φ₂ (s.1 ^ 2)
        rw [val_pow φ₂_injective hsK 2, v₂_xS, Prod.Lex.le_iff]
        left
        change (1 : ℤ) < 2 * (ofLex (v₂ s.1)).1
        omega
      exact hP.mem_of_pow_mem 2 (mem_prime_of_v₂_le hPM hx0 (pow_ne_zero 2 hs0) hle hxP)
  have hmem_pos2 : ∀ {s : S}, s ≠ 0 → (ofLex (v₂ s.1)).1 = 0 →
      0 < (ofLex (ofLex (v₂ s.1)).2).1 → (s ∈ P ↔ yS ∈ P) := by
    intro s hs0 ha hb
    have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
    constructor
    · intro hsP
      let k : ℕ := ((ofLex (ofLex (v₂ s.1)).2).1 + 1).toNat
      have hle : v₂ s.1 ≤ v₂ (yS ^ k).1 := by
        change val φ₂ s.1 ≤ val φ₂ (yS.1 ^ k)
        rw [val_pow φ₂_injective yS_ne_zero k, show val φ₂ yS.1 = v₂ yS.1 from rfl, v₂_yS,
            Prod.Lex.le_iff]
        right
        refine ⟨?_, ?_⟩
        · change (ofLex (v₂ s.1)).1 = (k : ℤ) * 0; simp [ha]
        · rw [Prod.Lex.le_iff]; left
          change (ofLex (ofLex (v₂ s.1)).2).1 < (k : ℤ) * 1
          omega
      exact hP.mem_of_pow_mem k (mem_prime_of_v₂_le hPM hs0 (pow_ne_zero k hy0) hle hsP)
    · intro hyP
      have hle : v₂ yS.1 ≤ v₂ (s ^ 2).1 := by
        change v₂ yS.1 ≤ val φ₂ (s.1 ^ 2)
        rw [val_pow φ₂_injective hsK 2, v₂_yS, Prod.Lex.le_iff]
        right
        refine ⟨?_, ?_⟩
        · change (0 : ℤ) = 2 * (ofLex (v₂ s.1)).1; simp [ha]
        · rw [Prod.Lex.le_iff]; left
          change (1 : ℤ) < 2 * (ofLex (ofLex (v₂ s.1)).2).1
          omega
      exact hP.mem_of_pow_mem 2 (mem_prime_of_v₂_le hPM hy0 (pow_ne_zero 2 hs0) hle hyP)
  have hmem_pos3 : ∀ {s : S}, s ≠ 0 → (ofLex (v₂ s.1)).1 = 0 →
      (ofLex (ofLex (v₂ s.1)).2).1 = 0 → 0 < (ofLex (ofLex (v₂ s.1)).2).2 →
      (s ∈ P ↔ zS ∈ P) := by
    intro s hs0 ha hb hc
    have hsK : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs0
    constructor
    · intro hsP
      let k : ℕ := ((ofLex (ofLex (v₂ s.1)).2).2).toNat
      have hle : v₂ s.1 ≤ v₂ (zS ^ k).1 := by
        change val φ₂ s.1 ≤ val φ₂ (zS.1 ^ k)
        rw [val_pow φ₂_injective zS_ne_zero k, show val φ₂ zS.1 = v₂ zS.1 from rfl, v₂_zS,
            Prod.Lex.le_iff]
        right
        refine ⟨?_, ?_⟩
        · change (ofLex (v₂ s.1)).1 = (k : ℤ) * 0; simp [ha]
        · rw [Prod.Lex.le_iff]; right
          refine ⟨?_, ?_⟩
          · change (ofLex (ofLex (v₂ s.1)).2).1 = (k : ℤ) * 0; simp [hb]
          · change (ofLex (ofLex (v₂ s.1)).2).2 ≤ (k : ℤ) * 1; omega
      exact hP.mem_of_pow_mem k (mem_prime_of_v₂_le hPM hs0 (pow_ne_zero k hz0) hle hsP)
    · intro hzP
      have hle : v₂ zS.1 ≤ v₂ s.1 := by
        rw [v₂_zS, Prod.Lex.le_iff]; right
        refine ⟨by simpa using ha.symm, ?_⟩
        rw [Prod.Lex.le_iff]; right
        refine ⟨by simpa using hb.symm, ?_⟩
        change (1 : ℤ) ≤ (ofLex (ofLex (v₂ s.1)).2).2; omega
      exact mem_prime_of_v₂_le hPM hz0 hs0 hle hzP
  have hzy : zS ∈ P → yS ∈ P := fun hzP =>
    mem_prime_of_v₂_le hPM hz0 hy0 (by
      rw [v₂_zS, v₂_yS, Prod.Lex.le_iff]; right; refine ⟨rfl, ?_⟩
      rw [Prod.Lex.le_iff]; left; norm_num) hzP
  have hyx : yS ∈ P → xS ∈ P := fun hyP =>
    mem_prime_of_v₂_le hPM hy0 hx0 (by
      rw [v₂_yS, v₂_xS, Prod.Lex.le_iff]; left; norm_num) hyP
  by_cases hz : zS ∈ P
  · right; right; right
    ext s
    constructor
    · exact fun hs => hPM hs
    · intro hsM
      rcases hsM with rfl | hlt
      · exact P.zero_mem
      · have hs0 : s ≠ 0 := fun h => by subst h; simp [v₂, val] at hlt
        rw [Prod.Lex.lt_iff] at hlt
        rcases hlt with h1 | ⟨h1, hlt2⟩
        · exact (hmem_pos1 hs0 h1).mpr (hyx (hzy hz))
        · rw [Prod.Lex.lt_iff] at hlt2
          rcases hlt2 with h2 | ⟨h2, h3⟩
          · exact (hmem_pos2 hs0 h1.symm h2).mpr (hzy hz)
          · exact (hmem_pos3 hs0 h1.symm h2.symm h3).mpr hz
  · by_cases hy : yS ∈ P
    · right; right; left
      ext s
      constructor
      · intro hsP
        by_cases hs0 : s = 0
        · exact Or.inl hs0
        · have hsM : 0 < v₂ s.1 := (hPM hsP).resolve_left hs0
          rw [Prod.Lex.lt_iff] at hsM
          rcases hsM with h1 | ⟨h1, hlt2⟩
          · exact Or.inr (Or.inl h1)
          · rw [Prod.Lex.lt_iff] at hlt2
            rcases hlt2 with h2 | ⟨h2, h3⟩
            · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
            · exact (hz ((hmem_pos3 hs0 h1.symm h2.symm h3).mp hsP)).elim
      · intro hsP2
        rcases hsP2 with rfl | (h1 | ⟨h1, h2⟩)
        · exact P.zero_mem
        · have hs0 : s ≠ 0 := fun h => by subst h; simp [v₂, val] at h1
          exact (hmem_pos1 hs0 h1).mpr (hyx hy)
        · have hs0 : s ≠ 0 := fun h => by subst h; simp [v₂, val] at h2
          exact (hmem_pos2 hs0 h1 h2).mpr hy
    · by_cases hx : xS ∈ P
      · right; left
        ext s
        constructor
        · intro hsP
          by_cases hs0 : s = 0
          · exact Or.inl hs0
          · have hsM : 0 < v₂ s.1 := (hPM hsP).resolve_left hs0
            rw [Prod.Lex.lt_iff] at hsM
            rcases hsM with h1 | ⟨h1, hlt2⟩
            · exact Or.inr h1
            · rw [Prod.Lex.lt_iff] at hlt2
              rcases hlt2 with h2 | ⟨h2, h3⟩
              · exact (hy ((hmem_pos2 hs0 h1.symm h2).mp hsP)).elim
              · exact (hz ((hmem_pos3 hs0 h1.symm h2.symm h3).mp hsP)).elim
        · intro hsP1
          rcases hsP1 with rfl | h1
          · exact P.zero_mem
          · have hs0 : s ≠ 0 := fun h => by subst h; simp [v₂, val] at h1
            exact (hmem_pos1 hs0 h1).mpr hx
      · left
        ext s
        simp only [Submodule.mem_bot]
        constructor
        · intro hsP
          by_contra hs0
          have hsM : 0 < v₂ s.1 := (hPM hsP).resolve_left hs0
          rw [Prod.Lex.lt_iff] at hsM
          rcases hsM with h1 | ⟨h1, hlt2⟩
          · exact hx ((hmem_pos1 hs0 h1).mp hsP)
          · rw [Prod.Lex.lt_iff] at hlt2
            rcases hlt2 with h2 | ⟨h2, h3⟩
            · exact hy ((hmem_pos2 hs0 h1.symm h2).mp hsP)
            · exact hz ((hmem_pos3 hs0 h1.symm h2.symm h3).mp hsP)
        · rintro rfl; exact P.zero_mem

private lemma prime_eq_six (P : Ideal S) [P.IsPrime] :
    P = ⊥ ∨ P = Q₁ ∨ P = M₁ ∨ P = P₁ ∨ P = P₂ ∨ P = M₂ := by
  rcases prime_le_M₁_or_M₂ P with h | h
  · rcases prime_le_M₁_cases h with rfl | rfl | rfl <;> tauto
  · rcases prime_le_M₂_cases h with rfl | rfl | rfl | rfl <;> tauto

/-! ### Inclusions and non-inclusions among the 6 primes of `S` -/

private lemma XS_mem_Q₁ : XS ∈ Q₁ := Or.inr (by rw [v₁_XS]; norm_num)
private lemma XS_not_mem_M₂ : XS ∉ M₂ := by
  rintro (h | h)
  · exact XS_ne_zero (congrArg Subtype.val h)
  · rw [v₂_XS] at h; exact lt_irrefl _ h
private lemma YS_not_mem_Q₁ : YS ∉ Q₁ := by
  rintro (h | h)
  · exact YS_ne_zero (congrArg Subtype.val h)
  · rw [v₁_YS] at h; norm_num at h
private lemma YS_mem_M₁ : YS ∈ M₁ := Or.inr (by rw [v₁_YS, Prod.Lex.lt_iff]; right; norm_num)
private lemma xS_mem_P₁ : xS ∈ P₁ := Or.inr (by rw [v₂_xS]; norm_num)
private lemma xS_not_mem_M₁ : xS ∉ M₁ := by
  rintro (h | h)
  · exact xS_ne_zero (congrArg Subtype.val h)
  · rw [v₁_xS] at h; exact lt_irrefl _ h
private lemma yS_not_mem_P₁ : yS ∉ P₁ := by
  rintro (h | h)
  · exact yS_ne_zero (congrArg Subtype.val h)
  · rw [v₂_yS] at h; norm_num at h
private lemma yS_mem_P₂ : yS ∈ P₂ := Or.inr (Or.inr ⟨by rw [v₂_yS]; rfl, by rw [v₂_yS]; norm_num⟩)
private lemma zS_not_mem_P₂ : zS ∉ P₂ := by
  rintro (h | h | ⟨_, h⟩)
  · exact zS_ne_zero (congrArg Subtype.val h)
  · rw [v₂_zS] at h; norm_num at h
  · rw [v₂_zS] at h; norm_num at h
private lemma zS_mem_M₂ : zS ∈ M₂ := Or.inr (by
  rw [v₂_zS, Prod.Lex.lt_iff]; right; refine ⟨rfl, ?_⟩
  rw [Prod.Lex.lt_iff]; right; norm_num)

private lemma bot_lt_Q₁ : (⊥ : Ideal S) < Q₁ :=
  lt_of_le_of_ne bot_le fun h => XS_ne_zero (congrArg Subtype.val (Ideal.mem_bot.mp (h ▸ XS_mem_Q₁)))

private lemma Q₁_lt_M₁ : Q₁ < M₁ := by
  refine lt_of_le_of_ne (fun s hs => ?_) fun h => YS_not_mem_Q₁ (h.symm ▸ YS_mem_M₁)
  rcases hs with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (by rw [Prod.Lex.lt_iff]; left; exact h1)

private lemma bot_lt_P₁ : (⊥ : Ideal S) < P₁ :=
  lt_of_le_of_ne bot_le fun h => xS_ne_zero (congrArg Subtype.val (Ideal.mem_bot.mp (h ▸ xS_mem_P₁)))

private lemma P₁_lt_P₂ : P₁ < P₂ := by
  refine lt_of_le_of_ne (fun s hs => ?_) fun h => yS_not_mem_P₁ (h.symm ▸ yS_mem_P₂)
  rcases hs with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h1)

private lemma P₂_lt_M₂ : P₂ < M₂ := by
  refine lt_of_le_of_ne (fun s hs => ?_) fun h => zS_not_mem_P₂ (h.symm ▸ zS_mem_M₂)
  rcases hs with rfl | (h1 | ⟨h1, h2⟩)
  · exact Or.inl rfl
  · exact Or.inr (by rw [Prod.Lex.lt_iff]; left; exact h1)
  · exact Or.inr (by rw [Prod.Lex.lt_iff]; right; refine ⟨h1.symm, ?_⟩; rw [Prod.Lex.lt_iff]; left; exact h2)

private lemma not_Q₁_le_M₂ : ¬ Q₁ ≤ M₂ := fun h => XS_not_mem_M₂ (h XS_mem_Q₁)
private lemma not_P₁_le_M₁ : ¬ P₁ ≤ M₁ := fun h => xS_not_mem_M₁ (h xS_mem_P₁)

private def htS (I : Ideal S) : ℕ :=
  if I = ⊥ then 0
  else if I = Q₁ ∨ I = P₁ then 1
  else if I = M₁ ∨ I = P₂ then 2
  else 3

private lemma htS_bot : htS ⊥ = 0 := by simp [htS]
private lemma htS_Q₁ : htS Q₁ = 1 := by
  have h : Q₁ ≠ ⊥ := ne_of_gt bot_lt_Q₁
  simp [htS, h]
private lemma htS_P₁ : htS P₁ = 1 := by
  have h : P₁ ≠ ⊥ := ne_of_gt bot_lt_P₁
  simp [htS, h]
private lemma htS_M₁ : htS M₁ = 2 := by
  have h0 : M₁ ≠ ⊥ := ne_of_gt (bot_lt_Q₁.trans Q₁_lt_M₁)
  have h1 : M₁ ≠ Q₁ := ne_of_gt Q₁_lt_M₁
  have h2 : M₁ ≠ P₁ := fun h => not_P₁_le_M₁ h.symm.le
  simp [htS, h0, h1, h2]
private lemma htS_P₂ : htS P₂ = 2 := by
  have h0 : P₂ ≠ ⊥ := ne_of_gt (bot_lt_P₁.trans P₁_lt_P₂)
  have h1 : P₂ ≠ P₁ := ne_of_gt P₁_lt_P₂
  have h2 : P₂ ≠ Q₁ := fun h => not_Q₁_le_M₂ (h.symm.le.trans P₂_lt_M₂.le)
  simp [htS, h0, h1, h2]
private lemma htS_M₂ : htS M₂ = 3 := by
  have h0 : M₂ ≠ ⊥ := ne_of_gt ((bot_lt_P₁.trans P₁_lt_P₂).trans P₂_lt_M₂)
  have h1 : M₂ ≠ Q₁ := fun h => not_Q₁_le_M₂ h.symm.le
  have h2 : M₂ ≠ P₁ := ne_of_gt (P₁_lt_P₂.trans P₂_lt_M₂)
  have h3 : M₂ ≠ M₁ := fun h => not_Q₁_le_M₂ (Q₁_lt_M₁.le.trans h.symm.le)
  have h4 : M₂ ≠ P₂ := ne_of_gt P₂_lt_M₂
  simp [htS, h0, h1, h2, h3, h4]

private lemma htS_succ_of_sat {I J : Ideal S} [I.IsPrime] [J.IsPrime]
    (hIJ : I < J) (hsat : ∀ C : Ideal S, C.IsPrime → I < C → ¬ C < J) :
    htS J = htS I + 1 := by
  rcases prime_eq_six I with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases prime_eq_six J with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (lt_irrefl _ hIJ).elim
    · rw [htS_Q₁, htS_bot]
    · exact (hsat Q₁ Q₁_isPrime bot_lt_Q₁ Q₁_lt_M₁).elim
    · rw [htS_P₁, htS_bot]
    · exact (hsat P₁ P₁_isPrime bot_lt_P₁ P₁_lt_P₂).elim
    · exact (hsat P₁ P₁_isPrime bot_lt_P₁ (P₁_lt_P₂.trans P₂_lt_M₂)).elim
  · rcases prime_eq_six J with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_lt_of_ge bot_le hIJ).elim
    · exact (lt_irrefl _ hIJ).elim
    · rw [htS_M₁, htS_Q₁]
    · exact (not_Q₁_le_M₂ (hIJ.le.trans (P₁_lt_P₂.le.trans P₂_lt_M₂.le))).elim
    · exact (not_Q₁_le_M₂ (hIJ.le.trans P₂_lt_M₂.le)).elim
    · exact (not_Q₁_le_M₂ hIJ.le).elim
  · rcases prime_eq_six J with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_lt_of_ge bot_le hIJ).elim
    · exact (lt_asymm Q₁_lt_M₁ hIJ).elim
    · exact (lt_irrefl _ hIJ).elim
    · exact (not_Q₁_le_M₂ (Q₁_lt_M₁.le.trans (hIJ.le.trans (P₁_lt_P₂.le.trans P₂_lt_M₂.le)))).elim
    · exact (not_Q₁_le_M₂ (Q₁_lt_M₁.le.trans (hIJ.le.trans P₂_lt_M₂.le))).elim
    · exact (not_Q₁_le_M₂ (Q₁_lt_M₁.le.trans hIJ.le)).elim
  · rcases prime_eq_six J with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_lt_of_ge bot_le hIJ).elim
    · exact (not_P₁_le_M₁ (hIJ.le.trans Q₁_lt_M₁.le)).elim
    · exact (not_P₁_le_M₁ hIJ.le).elim
    · exact (lt_irrefl _ hIJ).elim
    · rw [htS_P₂, htS_P₁]
    · exact (hsat P₂ P₂_isPrime P₁_lt_P₂ P₂_lt_M₂).elim
  · rcases prime_eq_six J with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_lt_of_ge bot_le hIJ).elim
    · exact (not_P₁_le_M₁ (P₁_lt_P₂.le.trans (hIJ.le.trans Q₁_lt_M₁.le))).elim
    · exact (not_P₁_le_M₁ (P₁_lt_P₂.le.trans hIJ.le)).elim
    · exact (lt_asymm P₁_lt_P₂ hIJ).elim
    · exact (lt_irrefl _ hIJ).elim
    · rw [htS_M₂, htS_P₂]
  · rcases prime_eq_six J with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_lt_of_ge bot_le hIJ).elim
    · exact (not_P₁_le_M₁ ((P₁_lt_P₂.le.trans P₂_lt_M₂.le).trans (hIJ.le.trans Q₁_lt_M₁.le))).elim
    · exact (not_P₁_le_M₁ ((P₁_lt_P₂.le.trans P₂_lt_M₂.le).trans hIJ.le)).elim
    · exact (lt_asymm (P₁_lt_P₂.trans P₂_lt_M₂) hIJ).elim
    · exact (lt_asymm P₂_lt_M₂ hIJ).elim
    · exact (lt_irrefl _ hIJ).elim

private lemma chain_ht_eq {l : List (Ideal S)} (hl : IsSaturatedPrimeChain l) :
    ∀ (i : ℕ) (hi : i < l.length),
      htS l[i] = htS (l[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hl.1).ne')) + i := by
  intro i
  induction i with
  | zero => intro hi; simp
  | succ i ih =>
    intro hi
    have hi' : i < l.length := Nat.lt_of_succ_lt hi
    have : l[i].IsPrime := hl.2.1 _ (List.getElem_mem hi')
    have : l[i + 1].IsPrime := hl.2.1 _ (List.getElem_mem hi)
    rw [htS_succ_of_sat (hl.2.2.1 i hi) (hl.2.2.2 i hi), ih hi', add_assoc]

private lemma isCatenary_S : IsCatenary S := by
  intro c₁ c₂ h₁ h₂ hhead hlast
  have hlen₁ : 0 < c₁.length := List.length_pos_iff.mpr h₁.1
  have hlen₂ : 0 < c₂.length := List.length_pos_iff.mpr h₂.1
  have h0 : c₁[0] = c₂[0] := by
    have e1 : c₁.head? = some c₁[0] := List.head?_eq_some_iff.mpr ⟨c₁.tail, by
      cases c₁ with | nil => exact (h₁.1 rfl).elim | cons a t => rfl⟩
    have e2 : c₂.head? = some c₂[0] := List.head?_eq_some_iff.mpr ⟨c₂.tail, by
      cases c₂ with | nil => exact (h₂.1 rfl).elim | cons a t => rfl⟩
    rw [e1, e2] at hhead
    exact Option.some.inj hhead
  have hL : c₁[c₁.length - 1] = c₂[c₂.length - 1] := by
    have e1 : c₁.getLast? = some c₁[c₁.length - 1] := by
      rw [List.getLast?_eq_getElem?]; simp [Nat.sub_lt hlen₁ Nat.one_pos]
    have e2 : c₂.getLast? = some c₂[c₂.length - 1] := by
      rw [List.getLast?_eq_getElem?]; simp [Nat.sub_lt hlen₂ Nat.one_pos]
    rw [e1, e2] at hlast
    exact Option.some.inj hlast
  have hht₁ := chain_ht_eq h₁ (c₁.length - 1) (Nat.sub_lt hlen₁ Nat.one_pos)
  have hht₂ := chain_ht_eq h₂ (c₂.length - 1) (Nat.sub_lt hlen₂ Nat.one_pos)
  rw [h0, hL] at hht₁
  omega

/-! ### 5. Complete classification of `PrimeSpectrum R` (5 primes) and `¬ IsCatenary R` -/

private def Q₁' : Ideal R := Q₁.comap (algebraMap R S)
private def P₁' : Ideal R := P₁.comap (algebraMap R S)
private def P₂' : Ideal R := P₂.comap (algebraMap R S)
private def M' : Ideal R := M₁.comap (algebraMap R S)

private lemma Q₁'_isPrime : Q₁'.IsPrime := by
  have := Q₁_isPrime; exact Ideal.IsPrime.comap _
private lemma P₁'_isPrime : P₁'.IsPrime := by
  have := P₁_isPrime; exact Ideal.IsPrime.comap _
private lemma P₂'_isPrime : P₂'.IsPrime := by
  have := P₂_isPrime; exact Ideal.IsPrime.comap _
private lemma M'_isPrime : M'.IsPrime := by
  have := M₁_isPrime; exact Ideal.IsPrime.comap _

private lemma M₂_comap_eq_M' : M₂.comap (algebraMap R S) = M' := by
  ext r
  change (r.1 = 0 ∨ 0 < v₂ r.1.1) ↔ (r.1 = 0 ∨ 0 < v₁ r.1.1)
  have h1 : (r.1 = 0 ∨ 0 < v₁ r.1.1) ↔ π₁ r.1.1 = 0 := by
    rw [π₁, res_eq_zero_iff φ₁_injective (π₁_mem_S r.1), τK_eq_zero_iff]
    constructor
    · rintro (h | h)
      · left; exact congrArg Subtype.val h
      · right; exact h
    · rintro (h | h)
      · left; exact Subtype.ext h
      · right; exact h
  have h2 : (r.1 = 0 ∨ 0 < v₂ r.1.1) ↔ π₂ r.1.1 = 0 := by
    rw [π₂, res_eq_zero_iff φ₂_injective (π₂_mem_S r.1)]
    constructor
    · rintro (h | h)
      · left; exact congrArg Subtype.val h
      · right; exact h
    · rintro (h | h)
      · left; exact Subtype.ext h
      · right; exact h
  rw [h1, h2, r.2]

private lemma bot_comap_eq_bot : (⊥ : Ideal S).comap (algebraMap R S) = ⊥ := by
  ext r
  simp only [Ideal.mem_comap, Submodule.mem_bot]
  exact ⟨fun h => Subtype.ext h, fun h => by subst h; rfl⟩

private lemma primeR_eq_five (p : Ideal R) [p.IsPrime] :
    p = ⊥ ∨ p = Q₁' ∨ p = P₁' ∨ p = P₂' ∨ p = M' := by
  have : Module.Finite R S := finite_R_S
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr Subtype.val_injective
  obtain ⟨⟨Q, hQ⟩, hQeq⟩ := Algebra.IsIntegral.comap_surjective R S ⟨p, inferInstance⟩
  have hp : p = Q.comap (algebraMap R S) := (congrArg PrimeSpectrum.asIdeal hQeq).symm
  rw [hp]
  have : Q.IsPrime := hQ
  rcases prime_eq_six Q with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact bot_comap_eq_bot
  · right; left; rfl
  · right; right; right; right; rfl
  · right; right; left; rfl
  · right; right; right; left; rfl
  · right; right; right; right; exact M₂_comap_eq_M'

private lemma mkR_of_M₁_M₂ {s : S} (h1 : s ∈ M₁) (h2 : s ∈ M₂) : s ∈ Rsub := by
  change π₁ s.1 = π₂ s.1
  have hp1 : π₁ s.1 = 0 := by
    rw [π₁, res_eq_zero_iff φ₁_injective (π₁_mem_S s), τK_eq_zero_iff]
    exact h1.imp (congrArg Subtype.val) id
  have hp2 : π₂ s.1 = 0 := by
    rw [π₂, res_eq_zero_iff φ₂_injective (π₂_mem_S s)]
    exact h2.imp (congrArg Subtype.val) id
  rw [hp1, hp2]

private def e₁ : R := ⟨XS * zS, mkR_of_M₁_M₂
  (M₁.mul_mem_right zS (Q₁_lt_M₁.le XS_mem_Q₁)) (M₂.mul_mem_left XS zS_mem_M₂)⟩
private def e₂ : R := ⟨YS * zS, mkR_of_M₁_M₂
  (M₁.mul_mem_right zS YS_mem_M₁) (M₂.mul_mem_left YS zS_mem_M₂)⟩
private def e₃ : R := ⟨YS * xS, mkR_of_M₁_M₂
  (M₁.mul_mem_right xS YS_mem_M₁) (M₂.mul_mem_left YS ((P₁_lt_P₂.trans P₂_lt_M₂).le xS_mem_P₁))⟩
private def e₄ : R := ⟨YS * yS, mkR_of_M₁_M₂
  (M₁.mul_mem_right yS YS_mem_M₁) (M₂.mul_mem_left YS (P₂_lt_M₂.le yS_mem_P₂))⟩

private lemma e₁_ne_zero : e₁ ≠ 0 := fun h =>
  mul_ne_zero XS_ne_zero zS_ne_zero (congrArg (fun r : R => r.1.1) h)
private lemma e₂_ne_zero : e₂ ≠ 0 := fun h =>
  mul_ne_zero YS_ne_zero zS_ne_zero (congrArg (fun r : R => r.1.1) h)
private lemma e₃_ne_zero : e₃ ≠ 0 := fun h =>
  mul_ne_zero YS_ne_zero xS_ne_zero (congrArg (fun r : R => r.1.1) h)
private lemma e₄_ne_zero : e₄ ≠ 0 := fun h =>
  mul_ne_zero YS_ne_zero yS_ne_zero (congrArg (fun r : R => r.1.1) h)

private lemma e₁_mem_Q₁' : e₁ ∈ Q₁' := Q₁.mul_mem_right zS XS_mem_Q₁
private lemma e₁_not_mem_P₂' : e₁ ∉ P₂' := fun h => by
  rcases P₂_isPrime.mem_or_mem h with hX | hz
  · exact XS_not_mem_M₂ (P₂_lt_M₂.le hX)
  · exact zS_not_mem_P₂ hz

private lemma e₂_mem_M' : e₂ ∈ M' := M₁.mul_mem_right zS YS_mem_M₁
private lemma e₂_not_mem_Q₁' : e₂ ∉ Q₁' := fun h => by
  rcases Q₁_isPrime.mem_or_mem h with hY | hz
  · exact YS_not_mem_Q₁ hY
  · rcases hz with hz0 | hlt
    · exact zS_ne_zero (congrArg Subtype.val hz0)
    · rw [v₁_zS] at hlt; exact lt_irrefl _ hlt
private lemma e₂_not_mem_P₂' : e₂ ∉ P₂' := fun h => by
  rcases P₂_isPrime.mem_or_mem h with hY | hz
  · rcases P₂_lt_M₂.le hY with hY0 | hlt
    · exact YS_ne_zero (congrArg Subtype.val hY0)
    · rw [v₂_YS] at hlt; exact lt_irrefl _ hlt
  · exact zS_not_mem_P₂ hz

private lemma e₃_mem_P₁' : e₃ ∈ P₁' := P₁.mul_mem_left YS xS_mem_P₁
private lemma e₃_not_mem_Q₁' : e₃ ∉ Q₁' := fun h => by
  rcases Q₁_isPrime.mem_or_mem h with hY | hx
  · exact YS_not_mem_Q₁ hY
  · exact xS_not_mem_M₁ (Q₁_lt_M₁.le hx)

private lemma e₄_mem_P₂' : e₄ ∈ P₂' := P₂.mul_mem_left YS yS_mem_P₂
private lemma e₄_not_mem_P₁' : e₄ ∉ P₁' := fun h => by
  rcases P₁_isPrime.mem_or_mem h with hY | hy
  · rcases (P₁_lt_P₂.trans P₂_lt_M₂).le hY with hY0 | hlt
    · exact YS_ne_zero (congrArg Subtype.val hY0)
    · rw [v₂_YS] at hlt; exact lt_irrefl _ hlt
  · exact yS_not_mem_P₁ hy

private lemma bot_lt_Q₁' : (⊥ : Ideal R) < Q₁' :=
  lt_of_le_of_ne bot_le fun h => e₁_ne_zero (Ideal.mem_bot.mp (h ▸ e₁_mem_Q₁'))

private lemma Q₁'_lt_M' : Q₁' < M' :=
  lt_of_le_of_ne (Ideal.comap_mono Q₁_lt_M₁.le) fun h => e₂_not_mem_Q₁' (h.symm ▸ e₂_mem_M')

private lemma bot_lt_P₁' : (⊥ : Ideal R) < P₁' :=
  lt_of_le_of_ne bot_le fun h => e₃_ne_zero (Ideal.mem_bot.mp (h ▸ e₃_mem_P₁'))

private lemma P₁'_lt_P₂' : P₁' < P₂' :=
  lt_of_le_of_ne (Ideal.comap_mono P₁_lt_P₂.le) fun h => e₄_not_mem_P₁' (h.symm ▸ e₄_mem_P₂')

private lemma P₂'_lt_M' : P₂' < M' := by
  have hle : P₂' ≤ M' := by rw [← M₂_comap_eq_M']; exact Ideal.comap_mono P₂_lt_M₂.le
  exact lt_of_le_of_ne hle fun h => e₂_not_mem_P₂' (h.symm ▸ e₂_mem_M')

private lemma not_Q₁'_le_P₂' : ¬ Q₁' ≤ P₂' := fun h => e₁_not_mem_P₂' (h e₁_mem_Q₁')
private lemma not_P₁'_le_Q₁' : ¬ P₁' ≤ Q₁' := fun h => e₃_not_mem_Q₁' (h e₃_mem_P₁')

private lemma sat_c1 : IsSaturatedPrimeChain [⊥, Q₁', M'] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ideal.isPrime_bot
    · exact Q₁'_isPrime
    · exact M'_isPrime
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have hi' : i < 2 := by omega
    interval_cases i
    · exact bot_lt_Q₁'
    · exact Q₁'_lt_M'
  · intro i hi q hq hlt hlt2
    simp only [List.length_cons, List.length_nil] at hi
    have hi' : i < 2 := by omega
    have : q.IsPrime := hq
    interval_cases i
    · rcases primeR_eq_five q with rfl | rfl | rfl | rfl | rfl
      · exact lt_irrefl _ hlt
      · exact lt_irrefl _ hlt2
      · exact not_P₁'_le_Q₁' hlt2.le
      · exact not_P₁'_le_Q₁' (P₁'_lt_P₂'.le.trans hlt2.le)
      · exact lt_asymm Q₁'_lt_M' hlt2
    · rcases primeR_eq_five q with rfl | rfl | rfl | rfl | rfl
      · exact not_lt_of_ge bot_le hlt
      · exact lt_irrefl _ hlt
      · exact not_Q₁'_le_P₂' (hlt.le.trans P₁'_lt_P₂'.le)
      · exact not_Q₁'_le_P₂' hlt.le
      · exact lt_irrefl _ hlt2

private lemma sat_c2 : IsSaturatedPrimeChain [⊥, P₁', P₂', M'] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Ideal.isPrime_bot
    · exact P₁'_isPrime
    · exact P₂'_isPrime
    · exact M'_isPrime
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have hi' : i < 3 := by omega
    interval_cases i
    · exact bot_lt_P₁'
    · exact P₁'_lt_P₂'
    · exact P₂'_lt_M'
  · intro i hi q hq hlt hlt2
    simp only [List.length_cons, List.length_nil] at hi
    have hi' : i < 3 := by omega
    have : q.IsPrime := hq
    interval_cases i
    · rcases primeR_eq_five q with rfl | rfl | rfl | rfl | rfl
      · exact lt_irrefl _ hlt
      · exact not_Q₁'_le_P₂' (hlt2.le.trans P₁'_lt_P₂'.le)
      · exact lt_irrefl _ hlt2
      · exact lt_asymm P₁'_lt_P₂' hlt2
      · exact lt_asymm (P₁'_lt_P₂'.trans P₂'_lt_M') hlt2
    · rcases primeR_eq_five q with rfl | rfl | rfl | rfl | rfl
      · exact not_lt_of_ge bot_le hlt
      · exact not_P₁'_le_Q₁' hlt.le
      · exact lt_irrefl _ hlt
      · exact lt_irrefl _ hlt2
      · exact lt_asymm P₂'_lt_M' hlt2
    · rcases primeR_eq_five q with rfl | rfl | rfl | rfl | rfl
      · exact not_lt_of_ge bot_le hlt
      · exact not_P₁'_le_Q₁' (P₁'_lt_P₂'.le.trans hlt.le)
      · exact lt_asymm P₁'_lt_P₂' hlt
      · exact lt_irrefl _ hlt
      · exact lt_irrefl _ hlt2

private lemma not_isCatenary_R : ¬ IsCatenary R := by
  intro hcat
  have hlen := hcat [⊥, Q₁', M'] [⊥, P₁', P₂', M'] sat_c1 sat_c2 rfl rfl
  simp at hlen

end OMA.Mo423554

theorem OMA.solution : type_of% @OMA.S_mo_423554.main := by
  refine ⟨OMA.Mo423554.R, OMA.Mo423554.S, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Subtype.val_injective, OMA.Mo423554.finite_R_S,
    OMA.Mo423554.not_isCatenary_R, OMA.Mo423554.isCatenary_S⟩
