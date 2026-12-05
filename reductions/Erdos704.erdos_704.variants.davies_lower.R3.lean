import FormalConjectures.ErdosProblems.«704»
import Mathlib

-- Credit: @kasugan0-haruka
/-!
A measurable-colouring reduction of Davies's Theorem 1.4
(arXiv:2610.12301, Theorem 1.1 and Section 8).

The three inputs concern measurable colouring, the Fourier spectrum of a single
compact set, and the high-dimensional radial polynomial respectively. The
argument below passes from monomial moments to a summable polynomial test,
bounds the mass of every compact independent set, exhausts each measurable
colour class by compact sets and removes the padding of the period cell.
-/

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R3

open Filter MeasureTheory Set
open scoped Topology BigOperators

/-- The measurable-colouring transfer in dimensions at least five, in ordinary
product coordinates. The unit-distance relation uses the Euclidean norm. -/
def H1 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ k : ℕ, (Erdos704.unitDistanceGraph d).Colorable k →
    ∃ f : (Fin d → ℝ) → Fin k,
      (∀ i, MeasurableSet (f ⁻¹' {i})) ∧
      ∀ x y, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = 1 → f x ≠ f y

/-- Place a compact distance-avoiding set in a cube of side N, periodise with
period N + 2 and smooth within the distance gap. The zero-frequency weight is
the squared mean. Parseval controls the remaining mass. Spherical averaging of
successive Laplacians on the gap supplies the signed monomial moments. -/
def H2 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (N : ℕ) (K : Set (Fin d → ℝ)),
    IsCompact K → K ⊆ Icc 0 (fun _ => (N : ℝ)) →
    (∀ x ∈ K, ∀ y ∈ K, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≠ 1) →
    let δ : ℝ := volume.real K / ((N : ℝ) + 2) ^ d
    let Ω : ℝ → ℝ := fun t =>
      (∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * t * u) *
        (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))
    ∃ w s : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ s i) ∧ Summable w ∧
      (∑' i, w i) ≤ δ - δ ^ 2 ∧
      ∀ j : ℕ, HasSum
        (fun i => (w i * Ω (s i / (2 * Real.pi))) * (s i ^ 2) ^ j)
        (-(δ ^ 2) * (0 : ℝ) ^ j)

/-- The radial polynomial certificate of Section 8. This uses the normalization
of @tkaiman's merged reduction R1 so that its analytical input can be reused. -/
def H3 : Prop :=
  ∀ c ∈ Ioo (0 : ℝ) 2, ∀ᶠ d : ℕ in atTop,
    let Ω : ℝ → ℝ := fun t =>
      (∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * t * u) *
        (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))
    ∃ (P : Polynomial ℝ) (B : ℝ),
      P.eval 0 = 1 ∧ 0 < B ∧ c ^ d ≤ 1 + 1 / B ∧
      ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s ^ 2) * Ω (s / (2 * Real.pi))

/-- Extend all monomial moment identities to a polynomial by linearity of
unconditional summation. -/
lemma polynomial_moments (a t : ℕ → ℝ) (z : ℝ)
    (h : ∀ j : ℕ, HasSum (fun i => a i * t i ^ j) (z * (0 : ℝ) ^ j))
    (P : Polynomial ℝ) :
    HasSum (fun i => a i * P.eval (t i)) (z * P.eval 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [Polynomial.eval_add, mul_add] using hp.add hq
  | monomial j b =>
    simpa only [Polynomial.eval_monomial, mul_left_comm, mul_assoc, mul_comm] using
      (h j).mul_left b

/-- A polynomial test bounded below by -B limits the density to B/(1+B). -/
lemma density_of_moments (w s Ω : ℕ → ℝ) (P : Polynomial ℝ) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hB : 0 < B) (hP : P.eval 0 = 1)
    (hw : ∀ i, 0 ≤ w i) (hsum : Summable w) (hmass : (∑' i, w i) ≤ δ - δ ^ 2)
    (hmom : ∀ j : ℕ, HasSum (fun i => (w i * Ω i) * (s i ^ 2) ^ j)
      (-(δ ^ 2) * (0 : ℝ) ^ j))
    (hbound : ∀ i, -B ≤ P.eval (s i ^ 2) * Ω i) :
    δ ≤ B / (1 + B) := by
  have hpoly := polynomial_moments (fun i => w i * Ω i) (fun i => s i ^ 2)
    (-(δ ^ 2)) hmom P
  rw [hP, mul_one] at hpoly
  have hle : (-B) * (∑' i, w i) ≤ -(δ ^ 2) := by
    apply hasSum_le _ (hsum.hasSum.mul_left (-B)) hpoly
    intro i
    calc
      -B * w i ≤ (P.eval (s i ^ 2) * Ω i) * w i :=
        mul_le_mul_of_nonneg_right (hbound i) (hw i)
      _ = (w i * Ω i) * P.eval (s i ^ 2) := by ring
  have hquad := mul_le_mul_of_nonpos_left hmass (neg_nonpos.mpr hB.le)
  apply (le_div_iff₀ (by linarith : 0 < 1 + B)).2
  rcases hδ.eq_or_lt with hzero | hpos
  · simp [← hzero, hB.le]
  · apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith

/-- Uniform compact-set bounds extend to a measurable set of finite volume. -/
lemma measure_bound_of_compacts {d : ℕ} {A : Set (Fin d → ℝ)} {v : ℝ}
    (hm : MeasurableSet A) (hfin : volume A ≠ ⊤) (hv : 0 ≤ v)
    (h : ∀ K ⊆ A, IsCompact K → volume.real K ≤ v) : volume.real A ≤ v := by
  by_contra! hlt
  have hen : ENNReal.ofReal v < volume A := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mp
    simpa only [ENNReal.toReal_ofReal hv, measureReal_def] using hlt
  obtain ⟨K, hKA, hK, hk⟩ := hm.exists_lt_isCompact hen
  have hk' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hK.measure_lt_top.ne).mpr hk
  rw [ENNReal.toReal_ofReal hv] at hk'
  exact (not_lt_of_ge (h K hKA hK)) hk'

/-- Sum the compact-set estimates over the colours of a measurable colouring,
then send the side length to infinity to remove the padding. -/
lemma colouring_bound {d k : ℕ} (f : (Fin d → ℝ) → Fin k)
    (hmes : ∀ i, MeasurableSet (f ⁻¹' {i}))
    (hproper : ∀ x y, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = 1 → f x ≠ f y)
    {q : ℝ} (hq : 0 ≤ q)
    (hbox : ∀ (N : ℕ) (K : Set (Fin d → ℝ)), IsCompact K →
      K ⊆ Icc 0 (fun _ => (N : ℝ)) →
      (∀ x ∈ K, ∀ y ∈ K, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≠ 1) →
      volume.real K / ((N : ℝ) + 2) ^ d ≤ q) :
    1 ≤ (k : ℝ) * q := by
  classical
  have hN (N : ℕ) : ((N : ℝ) / (N + 2)) ^ d ≤ (k : ℝ) * q := by
    let Q : Set (Fin d → ℝ) := Icc 0 (fun _ => (N : ℝ))
    let A : Fin k → Set (Fin d → ℝ) := fun i => Q ∩ f ⁻¹' {i}
    have hcover : Q = ⋃ i, A i := by
      ext x
      simp [A]
    have hQ : volume.real Q = (N : ℝ) ^ d := by
      change (volume (Icc (0 : Fin d → ℝ) (fun _ => (N : ℝ)))).toReal = _
      rw [Real.volume_Icc_pi_toReal (by intro i; exact Nat.cast_nonneg N)]
      simp
    have hpos : 0 < ((N : ℝ) + 2) ^ d := by positivity
    have hA (i : Fin k) : volume.real (A i) ≤ q * ((N : ℝ) + 2) ^ d := by
      apply measure_bound_of_compacts (measurableSet_Icc.inter (hmes i))
        ((measure_mono (inter_subset_left (s := Q) (t := f ⁻¹' {i}))).trans_lt
          isCompact_Icc.measure_lt_top).ne (mul_nonneg hq hpos.le)
      intro K hKA hK
      apply (div_le_iff₀ hpos).mp
      apply hbox N K hK (fun x hx => (hKA hx).1)
      intro x hx y hy hd
      apply hproper x y hd
      exact ((hKA hx).2 : f x = i).trans ((hKA hy).2 : f y = i).symm
    have hv : (N : ℝ) ^ d ≤ (k : ℝ) * (q * ((N : ℝ) + 2) ^ d) := calc
      (N : ℝ) ^ d = volume.real (⋃ i, A i) := hQ.symm.trans (congrArg volume.real hcover)
      _ ≤ ∑ i, volume.real (A i) := measureReal_iUnion_fintype_le A
      _ ≤ ∑ _i : Fin k, q * ((N : ℝ) + 2) ^ d := Finset.sum_le_sum fun i _ => hA i
      _ = _ := by simp
    rw [div_pow, div_le_iff₀ hpos]
    simpa only [mul_assoc] using hv
  have ht := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 2).pow d
  simpa using le_of_tendsto ht (Eventually.of_forall hN)

theorem main : H1 → H2 → H3 → type_of% @Erdos704.erdos_704.variants.davies_lower := by
  intro transfer spectrum certificate c hc
  filter_upwards [certificate c hc, eventually_ge_atTop 5] with d hcert hd
  obtain ⟨P, B, hP, hB, hcB, hbound⟩ := hcert
  intro k hk
  obtain ⟨f, hmes, hproper⟩ := transfer d hd k hk
  have hqpos : 0 < 1 + B := by linarith
  have hkB : 1 ≤ (k : ℝ) * (B / (1 + B)) := by
    apply colouring_bound f hmes hproper (div_nonneg hB.le hqpos.le)
    intro N K hK hsub hind
    obtain ⟨w, s, hw, hs, hsum, hmass, hmom⟩ := spectrum d hd N K hK hsub hind
    exact density_of_moments w s _ P _ B (div_nonneg measureReal_nonneg (by positivity))
      hB hP hw hsum hmass hmom (fun i => hbound (s i) (hs i))
  apply hcB.trans
  rw [← mul_div_assoc, le_div_iff₀ hqpos] at hkB
  apply (le_of_sub_nonneg ?_ : 1 + 1 / B ≤ (k : ℝ))
  apply (mul_nonneg_iff_of_pos_right hB).mp
  field_simp
  linarith

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R3
