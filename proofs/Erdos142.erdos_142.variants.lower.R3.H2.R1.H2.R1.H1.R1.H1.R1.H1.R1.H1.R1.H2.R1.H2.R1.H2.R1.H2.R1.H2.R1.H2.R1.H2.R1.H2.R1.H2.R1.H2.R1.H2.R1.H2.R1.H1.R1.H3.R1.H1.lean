import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace QuadraticSmallExtraction

/-! Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

abbrev Circle := UnitAddCircle

def integerDistance (x : Circle) : ℝ := ‖x‖

@[simp]
theorem integerDistance_coe (x : ℝ) :
    integerDistance (x : Circle) = |x - round x| := by
  simp [integerDistance, UnitAddCircle.norm_eq]

def character (x : Circle) : ℂ := AddCircle.toCircle x

@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl

@[simp]
theorem character_nsmul (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl

@[simp]
theorem norm_character (x : Circle) : ‖character x‖ = 1 := by
  exact Circle.norm_coe _

end
end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped Real NNReal

noncomputable def characterLipConstant : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩

theorem character_coe_exp (r : ℝ) :
    character (r : Circle) = Complex.exp (Complex.I * (2 * Real.pi * r : ℝ)) := by
  unfold character
  rw [AddCircle.toCircle, Function.Periodic.lift_coe, _root_.Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem norm_character_sub_one_le (x : Circle) :
    ‖character x - 1‖ ≤ 2 * Real.pi * ‖x‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hry : (r : Circle) = (y : Circle) := by simp [y, sub_eq_add_neg]
  change ‖character (r : Circle) - 1‖ ≤ 2 * Real.pi * integerDistance (r : Circle)
  rw [integerDistance_coe]
  change ‖character (r : Circle) - 1‖ ≤ 2 * Real.pi * |y|
  rw [hry, character_coe_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : (2 * Real.pi * y) / 2 = Real.pi * y := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * |Real.pi * y| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

theorem character_lipschitz : LipschitzWith characterLipConstant character := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : character (x - y) * character y = character x := by
    rw [← character_add, sub_add_cancel]
  have heq : (character (x - y) - 1) * character y = character x - character y := by
    rw [sub_mul, one_mul, hxy]
  have hnorm : ‖character x - character y‖ = ‖character (x - y) - 1‖ := by
    rw [← heq, norm_mul, norm_character, mul_one]
  rw [dist_eq_norm, hnorm, dist_eq_norm]
  exact norm_character_sub_one_le (x - y)

end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

structure TriangularSlots (d : ℕ) where
  center : (Fin d → ℝ) → Fin d → ℝ
  lower : ∀ i x y, (∀ j, j < i → x j = y j) → center x i = center y i

namespace TriangularSlots

variable {d : ℕ}

def residual (A : TriangularSlots d) (b : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (b i : ℝ) - A.center (fun j => (b j : ℝ)) i

theorem integer_unique (A : TriangularSlots d) {b c : Fin d → ℤ} {r t : ℝ}
    (hgap : r + t < 1)
    (hb : ∀ i, |A.residual b i| ≤ r) (hc : ∀ i, |A.residual c i| ≤ t) : b = c := by
  have hall : ∀ n : ℕ, ∀ i : Fin d, i.val = n → b i = c i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have hcenter : A.center (fun j => (b j : ℝ)) i = A.center (fun j => (c j : ℝ)) i := by
        apply A.lower
        intro j hj
        have hjn : j.val < n := by simpa only [Fin.lt_def, ← hi] using hj
        rw [ih j.val hjn j rfl]
      have heq : ((b i - c i : ℤ) : ℝ) = A.residual b i - A.residual c i := by
        simp only [residual, Int.cast_sub, hcenter]
        ring
      have habs : |((b i - c i : ℤ) : ℝ)| < 1 := by
        rw [heq]
        exact (abs_sub _ _).trans_lt ((add_le_add (hb i) (hc i)).trans_lt hgap)
      have hl : (-1 : ℤ) < b i - c i := by exact_mod_cast (abs_lt.mp habs).1
      have hr : b i - c i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
  exact funext (fun i => hall i.val i rfl)

end TriangularSlots

structure PatchKernel (d : ℕ) where
  value : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  support : ∀ x, value x ≠ 0 → ∀ i, |x i| ≤ 1 / 4
  lip : ℝ≥0
  lipschitz : LipschitzWith lip value

namespace TriangularSlots

variable {d : ℕ} (A : TriangularSlots d) (Φ : PatchKernel d)

theorem contributing_unique {b c : Fin d → ℤ}
    (hb : Φ.value (A.residual b) ≠ 0) (hc : Φ.value (A.residual c) ≠ 0) : b = c :=
  A.integer_unique (by norm_num) (Φ.support _ hb) (Φ.support _ hc)

noncomputable def patchValue : ℝ := ∑' b : Fin d → ℤ, Φ.value (A.residual b)

theorem patchValue_eq_of_nonzero {b : Fin d → ℤ} (hb : Φ.value (A.residual b) ≠ 0) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.contributing_unique Φ hc hb)

theorem patchValue_eq_zero (h : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0) :
    A.patchValue Φ = 0 := by
  simp only [patchValue, h, tsum_zero]

theorem patchValue_mem_Icc : A.patchValue Φ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [A.patchValue_eq_of_nonzero Φ hb]
    exact ⟨Φ.nonneg _, Φ.le_one _⟩
  · have hz : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0 := by simpa using h
    rw [A.patchValue_eq_zero Φ hz]
    exact ⟨le_rfl, zero_le_one⟩

end TriangularSlots

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem expect_fin_cons {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]
    {n : ℕ} (F : (Fin (n + 1) → G) → M) :
    (𝔼 x, F x) = 𝔼 a : G, 𝔼 y : Fin n → G, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ G)).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset G)
        (Finset.univ : Finset (Fin n → G)) (fun a y ↦ F (Fin.cons a y)))

theorem prod_bool_tuple_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (F : (Fin (n + 1) → Bool) → M) :
    (∏ ω, F ω) =
      (∏ ω : Fin n → Bool, F (Fin.cons false ω)) *
        (∏ ω : Fin n → Bool, F (Fin.cons true ω)) := by
  calc
    (∏ ω, F ω) = ∏ q : Bool × (Fin n → Bool), F (Fin.cons q.1 q.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
      intro ω
      simp
    _ = _ := by rw [Fintype.prod_prod_type]; simp [mul_comm]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def fractionalPartBin (Q : ℕ) (hQ : 0 < Q) (x : ℝ) : Fin Q :=
  ⟨⌊(Q : ℝ) * Int.fract x⌋₊, by
    apply (Nat.floor_lt' hQ.ne').mpr
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hQR⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal BigOperators

def constantSlots {d : ℕ} (x : Fin d → ℝ) : TriangularSlots d where
  center _ := x
  lower _ _ _ _ := rfl

namespace PatchKernel

variable {d : ℕ} (Φ : PatchKernel d)

noncomputable def periodicValue (x : Fin d → ℝ) : ℝ := (constantSlots x).patchValue Φ

theorem periodicValue_mem_Icc (x : Fin d → ℝ) : Φ.periodicValue x ∈ Set.Icc (0 : ℝ) 1 :=
  (constantSlots x).patchValue_mem_Icc Φ

theorem kernel_le_periodicValue (x : Fin d → ℝ) (b : Fin d → ℤ) :
    Φ.value (fun i => (b i : ℝ) - x i) ≤ Φ.periodicValue x := by
  by_cases hb : Φ.value (fun i => (b i : ℝ) - x i) = 0
  · rw [hb]
    exact (Φ.periodicValue_mem_Icc x).1
  · exact le_of_eq ((constantSlots x).patchValue_eq_of_nonzero Φ hb).symm

theorem periodicValue_sub_le (x y : Fin d → ℝ) :
    Φ.periodicValue x - Φ.periodicValue y ≤ Φ.lip * dist x y := by
  by_cases hx : ∃ b : Fin d → ℤ, Φ.value (fun i => (b i : ℝ) - x i) ≠ 0
  · obtain ⟨b, hb⟩ := hx
    have heq := (constantSlots x).patchValue_eq_of_nonzero Φ hb
    have hle := Φ.kernel_le_periodicValue y b
    have hdist := Φ.lipschitz.dist_le_mul
      ((fun i => (b i : ℝ)) - x) ((fun i => (b i : ℝ)) - y)
    rw [dist_sub_left, Real.dist_eq] at hdist
    have habs := (le_abs_self
      (Φ.value (fun i => (b i : ℝ) - x i) - Φ.value (fun i => (b i : ℝ) - y i))).trans hdist
    change Φ.periodicValue x = Φ.value (fun i => (b i : ℝ) - x i) at heq
    linarith
  · have hz : Φ.periodicValue x = 0 := by
      apply (constantSlots x).patchValue_eq_zero Φ
      intro b
      exact not_ne_iff.mp (fun hb => hx ⟨b, hb⟩)
    have hy := (Φ.periodicValue_mem_Icc y).1
    have hnonneg : 0 ≤ (Φ.lip : ℝ) * dist x y := mul_nonneg Φ.lip.coe_nonneg dist_nonneg
    linarith

theorem periodicValue_lipschitz : LipschitzWith Φ.lip Φ.periodicValue := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  have hxy := Φ.periodicValue_sub_le x y
  have hyx := Φ.periodicValue_sub_le y x
  rw [dist_comm y x] at hyx
  constructor <;> linarith

theorem periodicValue_integer_periodic (x : Fin d → ℝ) (m : Fin d → ℤ) :
    Φ.periodicValue (fun i => x i + m i) = Φ.periodicValue x := by
  change (∑' b : Fin d → ℤ, Φ.value (fun i => (b i : ℝ) - (x i + m i))) =
    ∑' b : Fin d → ℤ, Φ.value (fun i => (b i : ℝ) - x i)
  have heq := (Equiv.addRight m).tsum_eq
    (fun b : Fin d → ℤ => Φ.value (fun i => (b i : ℝ) - (x i + m i)))
  refine heq.symm.trans (tsum_congr fun b => ?_)
  congr 1
  funext i
  change ((b i + m i : ℤ) : ℝ) - (x i + m i) = (b i : ℝ) - x i
  push_cast
  ring

end PatchKernel
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem abs_div_sub_div_bound {a b u v r D M E : ℝ} (hr : 0 < r)
    (hu : r ≤ u) (hv : r ≤ v) (hD : 0 ≤ D) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hab : |a - b| ≤ D) (hb : |b| ≤ M) (huv : |u - v| ≤ E) :
    |a / u - b / v| ≤ D / r + M * E / (r * r) := by
  have hu0 : 0 < u := hr.trans_le hu
  have hv0 : 0 < v := hr.trans_le hv
  have heq : a / u - b / v = (a - b) / u + b * (v - u) / (u * v) := by
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / u| + |b * (v - u) / (u * v)| := abs_add_le _ _
    _ = |a - b| / u + |b| * |u - v| / (u * v) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
    _ ≤ D / r + M * E / (r * r) :=
      add_le_add (div_le_div₀ hD hab hr hu)
        (div_le_div₀ (mul_nonneg hM hE) (mul_le_mul hb huv (abs_nonneg _) hM)
          (mul_pos hr hr) (mul_le_mul hu hv hr.le hu0.le))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.PatchKernel

open scoped NNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def translateSum (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ := ∑ i, Φ.periodicValue (x - c i)

theorem translateSum_nonneg (Φ : PatchKernel d) (c : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ Φ.translateSum c x := Finset.sum_nonneg (fun i _ => (Φ.periodicValue_mem_Icc (x - c i)).1)

theorem periodicValue_le_translateSum (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (i : ι) (x : Fin d → ℝ) : Φ.periodicValue (x - c i) ≤ Φ.translateSum c x := by
  exact Finset.single_le_sum (f := fun j => Φ.periodicValue (x - c j))
    (fun j _ => (Φ.periodicValue_mem_Icc (x - c j)).1) (Finset.mem_univ i)

theorem abs_translateSum_sub_le (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    |Φ.translateSum c x - Φ.translateSum c y| ≤ Fintype.card ι * Φ.lip * dist x y := by
  unfold translateSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Φ.periodicValue (x - c i) - Φ.periodicValue (y - c i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (Φ.lip : ℝ) * dist x y := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.dist_eq, dist_sub_right] using Φ.periodicValue_lipschitz.dist_le_mul
        (x - c i) (y - c i)
    _ = _ := by simp [mul_assoc]

theorem translateSum_integer_periodic (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (x : Fin d → ℝ) (m : Fin d → ℤ) :
    Φ.translateSum c (fun j => x j + m j) = Φ.translateSum c x := by
  apply Finset.sum_congr rfl
  intro i _
  have heq : (fun j => x j + (m j : ℝ)) - c i = fun j => (x - c i) j + m j := by
    funext j
    simp only [Pi.sub_apply]
    ring
  rw [heq, Φ.periodicValue_integer_periodic]

theorem kernel_le_translateSum (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (i : ι) (x : Fin d → ℝ) : Φ.value x ≤ Φ.translateSum c (c i - x) := by
  have hk := Φ.kernel_le_periodicValue (-x) 0
  have hs := Φ.periodicValue_le_translateSum c i (c i - x)
  have heq : c i - x - c i = -x := by abel
  rw [heq] at hs
  simpa only [Pi.zero_apply, Int.cast_zero, Pi.neg_apply, zero_sub, neg_neg] using hk.trans hs

noncomputable def normalizedTranslate (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hcover : ∀ x, (δ : ℝ) ≤ Φ.translateSum c x) (i : ι) :
    PatchKernel d where
  value x := Φ.value x / Φ.translateSum c (c i - x)
  nonneg x := div_nonneg (Φ.nonneg x) (Φ.translateSum_nonneg c _)
  le_one x := by
    apply (div_le_one ((show (0 : ℝ) < δ from hδ).trans_le (hcover (c i - x)))).mpr
    exact Φ.kernel_le_translateSum c i x
  support x hx := Φ.support x (fun h => hx (by simp only [h, zero_div]))
  lip := Φ.lip / δ + Fintype.card ι * Φ.lip / (δ * δ)
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hnum := Φ.lipschitz.dist_le_mul x y
    have hden := Φ.abs_translateSum_sub_le c (c i - x) (c i - y)
    rw [dist_sub_left] at hden
    have h := abs_div_sub_div_bound (show (0 : ℝ) < δ from hδ) (hcover _) (hcover _)
      (mul_nonneg Φ.lip.coe_nonneg dist_nonneg) zero_le_one
      (by positivity : 0 ≤ (Fintype.card ι : ℝ) * Φ.lip * dist x y)
      hnum (by rw [abs_of_nonneg (Φ.nonneg _)]; exact Φ.le_one _) hden
    apply h.trans_eq
    push_cast
    ring

theorem normalizedTranslate_periodicValue (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hcover : ∀ x, (δ : ℝ) ≤ Φ.translateSum c x)
    (i : ι) (x : Fin d → ℝ) :
    (Φ.normalizedTranslate c δ hδ hcover i).periodicValue (x - c i) =
      Φ.periodicValue (x - c i) / Φ.translateSum c x := by
  have hden (b : Fin d → ℤ) :
      Φ.translateSum c (c i - fun j => (b j : ℝ) - (x - c i) j) = Φ.translateSum c x := by
    have heq : c i - (fun j => (b j : ℝ) - (x - c i) j) = fun j => x j + ((-b j : ℤ) : ℝ) := by
      funext j
      simp only [Pi.sub_apply, Int.cast_neg]
      ring
    rw [heq, Φ.translateSum_integer_periodic]
  change (∑' b : Fin d → ℤ, Φ.value (fun j => (b j : ℝ) - (x - c i) j) /
    Φ.translateSum c (c i - fun j => (b j : ℝ) - (x - c i) j)) = _
  simp only [hden]
  exact tsum_div_const

theorem sum_normalizedTranslate_periodicValue (Φ : PatchKernel d) (c : ι → Fin d → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hcover : ∀ x, (δ : ℝ) ≤ Φ.translateSum c x)
    (x : Fin d → ℝ) :
    (∑ i, (Φ.normalizedTranslate c δ hδ hcover i).periodicValue (x - c i)) = 1 := by
  simp only [normalizedTranslate_periodicValue, ← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le hδ (hcover x)))

end Erdos3.PatchKernel

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Pointwise

variable {σ R : Type*} [CommRing R]

noncomputable def weightedSupportLE (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}

theorem weightedSupportLE_monomial (w : σ → ℕ) (α : σ →₀ ℕ) (r : R) :
    monomial α r ∈ weightedSupportLE w (Finsupp.weight w α) := by
  apply (monomial_mem_restrictSupport R).mpr
  left
  change Finsupp.weight w α ≤ Finsupp.weight w α
  exact le_rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))

theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def localTentKernel (d q : ℕ) (hq : 8 ≤ q) : PatchKernel d where
  value x := max 0 (1 - (q : ℝ) / 2 * dist x 0)
  nonneg x := le_max_left _ _
  le_one x := max_le zero_le_one (by
    have h : 0 ≤ (q : ℝ) / 2 * dist x 0 := by positivity
    linarith)
  support x hx i := by
    have hqR : (8 : ℝ) ≤ q := by exact_mod_cast hq
    have hsmall : (q : ℝ) / 2 * dist x 0 < 1 := by
      by_contra h
      exact hx (max_eq_left (by linarith))
    have hcoord : |x i| ≤ dist x 0 := by
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using dist_le_pi_dist x 0 i
    have hdist : 0 ≤ dist x 0 := dist_nonneg
    nlinarith [mul_le_mul_of_nonneg_right hqR hdist]
  lip := (q : ℝ≥0) / 2
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |max 0 (1 - (q : ℝ) / 2 * dist x 0) - max 0 (1 - (q : ℝ) / 2 * dist y 0)| ≤
      (q : ℝ) / 2 * dist x y
    calc
      _ ≤ |(1 - (q : ℝ) / 2 * dist x 0) - (1 - (q : ℝ) / 2 * dist y 0)| := by
        rw [max_comm 0 _, max_comm 0 _]
        exact abs_max_sub_max_le_abs _ _ _
      _ = (q : ℝ) / 2 * |dist x 0 - dist y 0| := by
        rw [show (1 - (q : ℝ) / 2 * dist x 0) - (1 - (q : ℝ) / 2 * dist y 0) =
          -((q : ℝ) / 2) * (dist x 0 - dist y 0) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_dist_sub_le x y 0) (by positivity)

theorem localTentKernel_ge_half {d q : ℕ} (hq : 8 ≤ q) (x : Fin d → ℝ)
    (hx : dist x 0 ≤ 1 / (q : ℝ)) : 1 / 2 ≤ (localTentKernel d q hq).value x := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmul : (q : ℝ) * dist x 0 ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ hqR).mp hx
  exact (by linarith : (1 : ℝ) / 2 ≤ 1 - (q : ℝ) / 2 * dist x 0).trans (le_max_right _ _)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def torusGridCenter {d : ℕ} (q : ℕ) (a : Fin d → Fin q) : Fin d → ℝ :=
  fun i => (a i).val / (q : ℝ)

theorem fractionalPartBin_center_error {q : ℕ} (hq : 0 < q) (x : ℝ) :
    |((fractionalPartBin q hq x).val : ℝ) / q - Int.fract x| ≤ 1 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((fractionalPartBin q hq x).val : ℝ) ≤ (q : ℝ) * Int.fract x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg x))
  have hhi : (q : ℝ) * Int.fract x < ((fractionalPartBin q hq x).val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : ((fractionalPartBin q hq x).val : ℝ) / q ≤ Int.fract x :=
    (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hlo)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  apply (le_div_iff₀ hqR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
  nlinarith

theorem torusGrid_coordinate_cover {d q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    ∃ (a : Fin d → Fin q) (b : Fin d → ℤ),
      ∀ i, |(b i : ℝ) - (x - torusGridCenter q a) i| ≤ 1 / (q : ℝ) := by
  let a := fun i => fractionalPartBin q hq (x i)
  let b := fun i => Int.floor (x i)
  refine ⟨a, b, ?_⟩
  intro i
  have heq : (b i : ℝ) - (x - torusGridCenter q a) i =
      ((fractionalPartBin q hq (x i)).val : ℝ) / q - Int.fract (x i) := by
    simp only [b, a, Pi.sub_apply, torusGridCenter, Int.fract]
    ring
  rw [heq]
  exact fractionalPartBin_center_error hq (x i)

theorem torusGrid_cover {d q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    ∃ (a : Fin d → Fin q) (b : Fin d → ℤ),
      dist (fun i => (b i : ℝ) - (x - torusGridCenter q a) i) 0 ≤ 1 / (q : ℝ) := by
  obtain ⟨a, b, hab⟩ := torusGrid_coordinate_cover hq x
  refine ⟨a, b, (dist_pi_le_iff (by positivity)).mpr ?_⟩
  intro i
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using hab i

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem localTent_translateSum_ge_half (d q : ℕ) (hq : 8 ≤ q) (x : Fin d → ℝ) :
    1 / 2 ≤ (localTentKernel d q hq).translateSum (torusGridCenter q) x := by
  obtain ⟨a, b, hab⟩ := torusGrid_cover (show 0 < q by omega) x
  exact (localTentKernel_ge_half hq _ hab).trans
    (((localTentKernel d q hq).kernel_le_periodicValue (x - torusGridCenter q a) b).trans
      ((localTentKernel d q hq).periodicValue_le_translateSum (torusGridCenter q) a x))

noncomputable def torusGridKernel (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) : PatchKernel d :=
  (localTentKernel d q hq).normalizedTranslate (torusGridCenter q) (1 / 2) (by norm_num)
    (fun x => by simpa using localTent_translateSum_ge_half d q hq x) a

theorem torusGridKernel_lip (d q : ℕ) (hq : 8 ≤ q) (a : Fin d → Fin q) :
    (torusGridKernel d q hq a).lip = (q : ℝ≥0) * (2 * (q : ℝ≥0) ^ d + 1) := by
  norm_num [torusGridKernel, PatchKernel.normalizedTranslate, localTentKernel]
  ring

theorem sum_torusGridKernel_periodicValue (d q : ℕ) (hq : 8 ≤ q) (x : Fin d → ℝ) :
    (∑ a : Fin d → Fin q, (torusGridKernel d q hq a).periodicValue (x - torusGridCenter q a)) = 1 :=
  (localTentKernel d q hq).sum_normalizedTranslate_periodicValue (torusGridCenter q)
    (1 / 2) (by norm_num) (fun x => by simpa using localTent_translateSum_ge_half d q hq x) x

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open AddChar Finset
open scoped BigOperators

namespace CyclicBohr

variable {N : ℕ} [NeZero N]

noncomputable def character (r : ZMod N) : AddChar (ZMod N) ℂ :=
  AddChar.zmodAddEquiv r

@[simp] lemma norm_character (r x : ZMod N) : ‖character r x‖ = 1 := by
  simp [character]

end CyclicBohr
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier

theorem exists_real_character_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, character (r : Circle) = z := by
  let c : _root_.Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
  rw [AddCircle.homeomorphCircle_apply] at ht
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨r, congrArg (fun c : _root_.Circle => (c : ℂ)) ht⟩

end Erdos3.CircleFourier

namespace Erdos3.CyclicBohr

variable {N : ℕ} [NeZero N]

theorem exists_real_frequency_phase (r : ZMod N) :
    ∃ theta : ℝ, ∀ x : ZMod N,
      CircleFourier.character (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) = character r x := by
  obtain ⟨theta, htheta⟩ := CircleFourier.exists_real_character_phase (norm_character r 1)
  refine ⟨theta, ?_⟩
  intro x
  have hphase : (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) =
      x.val • (theta : CircleFourier.Circle) := by
    simpa only [nsmul_eq_mul] using
      (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := x.val) (x := theta))
  rw [hphase, CircleFourier.character_nsmul, htheta]
  calc
    _ = character r (x.val • (1 : ZMod N)) := (AddChar.map_nsmul_eq_pow _ _ _).symm
    _ = character r x := by simp

end Erdos3.CyclicBohr

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

def complexMaskComponent (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

def complexMaskSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def complexPositiveMask (t : Bool × Bool) (z : ℂ) : ℝ :=
  (1 + complexMaskSign t.2 * complexMaskComponent t.1 z) / 2

def complexMaskCoefficient (t : Bool × Bool) : ℂ :=
  (complexMaskSign t.2 : ℂ) * (if t.1 then 1 else Complex.I)

theorem complexMaskComponent_abs_le (b : Bool) (z : ℂ) :
    |complexMaskComponent b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem complexPositiveMask_bounds (t : Bool × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ complexPositiveMask t z ∧ complexPositiveMask t z ≤ 1 := by
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have h : |complexMaskSign t.2 * complexMaskComponent t.1 z| ≤ 1 := by
    rw [abs_mul, hs, one_mul]
    exact (complexMaskComponent_abs_le t.1 z).trans hz
  obtain ⟨hl, hu⟩ := abs_le.mp h
  dsimp [complexPositiveMask]
  constructor <;> linarith

theorem complexPositiveMask_lipschitz (t : Bool × Bool) :
    LipschitzWith 1 (complexPositiveMask t) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have hc : complexMaskComponent t.1 (z - w) =
      complexMaskComponent t.1 z - complexMaskComponent t.1 w := by
    cases t.1 <;> rfl
  have he : complexPositiveMask t z - complexPositiveMask t w =
      complexMaskSign t.2 * complexMaskComponent t.1 (z - w) / 2 := by
    rw [hc]
    dsimp [complexPositiveMask]
    ring
  rw [NNReal.coe_one, one_mul, Real.dist_eq, he, abs_div, abs_mul, hs, one_mul]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num]
  rw [dist_eq_norm]
  linarith [complexMaskComponent_abs_le t.1 (z - w), norm_nonneg (z - w)]

theorem complexMaskCoefficient_norm (t : Bool × Bool) : ‖complexMaskCoefficient t‖ = 1 := by
  rcases t with ⟨b, c⟩
  cases b <;> cases c <;> norm_num [complexMaskCoefficient, complexMaskSign]

theorem complexPositiveMask_expansion (z : ℂ) :
    z = ∑ t : Bool × Bool, complexMaskCoefficient t * (complexPositiveMask t z : ℂ) := by
  apply Complex.ext <;>
    simp [Fintype.sum_prod_type, complexMaskCoefficient,
      complexPositiveMask, complexMaskSign, complexMaskComponent] <;> ring

end Erdos3

end

end OAI
end

section
/- The published torus-grid partition, localized against the four positive character masks for the degree-one R1 inverse. OpenAI mathematics; extraction and registry integration by Thomas Fredrickson with Codex. -/
namespace Erdos142Circle
open Real Set OAI.Erdos3
open scoped BigOperators NNReal
open CircleFourier (character characterLipConstant)
abbrev Index := Fin 1 → Fin 8
abbrev Space := Fin 1 → ℝ
noncomputable def center (a : Index) : Space := torusGridCenter 8 a
noncomputable def cell (a : Index) : PatchKernel 1 := torusGridKernel 1 8 (by decide) a
noncomputable def weight (t : Bool × Bool) (a : Index) (z : Space) : ℝ :=
  complexPositiveMask t (character (((center a 0-z 0 : ℝ) : CircleFourier.Circle)))
theorem weight_bounds (t : Bool × Bool) (a : Index) (z : Space) :
    weight t a z ∈ Icc 0 1 := complexPositiveMask_bounds t (CircleFourier.norm_character _).le
theorem weight_lip (t : Bool × Bool) (a : Index) :
    LipschitzWith characterLipConstant (weight t a) := by
  have quot : LipschitzWith 1 (fun x : ℝ => (x : CircleFourier.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← AddCircle.coe_sub,NNReal.coe_one,one_mul,dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  have lin : LipschitzWith 1 (fun z : Space => center a 0 - z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left,NNReal.coe_one,one_mul] using dist_le_pi_dist x y 0
  unfold Erdos142Circle.weight
  simpa only [Function.comp_def,one_mul,mul_one,weight] using
    (complexPositiveMask_lipschitz t).comp (CircleFourier.character_lipschitz.comp (quot.comp lin))

noncomputable def localized (t : Bool × Bool) (a : Index) : PatchKernel 1 where
  value z := (cell a).value z * weight t a z
  nonneg z := mul_nonneg ((cell a).nonneg z) (weight_bounds t a z).1
  le_one z := by simpa using mul_le_mul ((cell a).le_one z) (weight_bounds t a z).2 (weight_bounds t a z).1 zero_le_one
  support z h := (cell a).support z (left_ne_zero_of_mul h)
  lip := (cell a).lip + characterLipConstant
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let b := (cell a).value
    let v := weight t a
    change |b x*v x-b y*v y| ≤ _ 
    calc
      _ = |(b x-b y)*v x+b y*(v x-v y)| := by congr 1;ring
      _ ≤ |(b x-b y)*v x|+|b y*(v x-v y)| := abs_add_le _ _
      _ ≤ |b x-b y|+|v x-v y| := by
        simp only [abs_mul,abs_of_nonneg (weight_bounds t a x).1,abs_of_nonneg ((cell a).nonneg y),b,v]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (weight_bounds t a x).2)
          (mul_le_of_le_one_left (abs_nonneg _) ((cell a).le_one y))
      _ ≤ _ := by
        rw [NNReal.coe_add,add_mul]
        exact add_le_add ((cell a).lipschitz.dist_le_mul x y) ((weight_lip t a).dist_le_mul x y)

theorem int_zero (z : ℤ) : (((z:ℝ):CircleFourier.Circle))=0 := by
  have h := AddCircle.coe_zsmul (p := (1:ℝ)) (n := z) (x := (1:ℝ))
  simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using h

theorem localized_value (t : Bool × Bool) (a : Index) (v : ℝ) :
    (localized t a).periodicValue ((fun _ => v) - center a) =
    (cell a).periodicValue ((fun _ => v) - center a) * complexPositiveMask t (character (v : CircleFourier.Circle)) := by
  change (∑' z : Fin 1 → ℤ, (cell a).value (fun i => (z i:ℝ)-(v-center a i)) *
    weight t a (fun i => (z i:ℝ)-(v-center a i))) = (∑' z : Fin 1 → ℤ, (cell a).value (fun i => (z i:ℝ)-(v-center a i))) * _
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  have eq : center a 0 - ((z 0:ℝ)-(v-center a 0)) = v-(z 0:ℝ) := by ring
  simp only [weight,eq,AddCircle.coe_sub,int_zero,sub_zero]

theorem partition (t : Bool × Bool) (v : ℝ) :
    ∑ a : Index, (localized t a).periodicValue ((fun _ => v) - center a) =
    complexPositiveMask t (character (v : CircleFourier.Circle)) := by
  simp_rw [localized_value]
  rw [← Finset.sum_mul]
  exact congrArg (· * complexPositiveMask t (character (v:CircleFourier.Circle)))
    (sum_torusGridKernel_periodicValue 1 8 (by decide) (fun _ => v)) |>.trans (one_mul _)
end Erdos142Circle
end

section
/- Scalar tests given by triangular weighted polynomials on integer coordinates.
The bounds match the R1 shift’s chart. OpenAI mathematics, Thomas Fredrickson with Codex integration. -/
namespace Erdos142Scalar
open Real Set MvPolynomial
open scoped NNReal BigOperators
def family (n : ℕ) [NeZero n] (s : ℕ) (p : ℝ) : Set (ZMod n → ℂ) :=
  {g | ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧
      LipschitzWith L b ∧ d + log (2+L) ≤ p ∧
      ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i : ℝ) -
        aeval (Sum.elim (fun _ => (u.val : ℝ)) (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P i))) : ℝ)}
end Erdos142Scalar
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def multiplicativeDerivative (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))

noncomputable def gowersMoment : ℕ → (H → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | j + 1, f => 𝔼 h, gowersMoment j (multiplicativeDerivative f h)

omit [AddCommGroup H] in
theorem expect_star (f : H → ℂ) : (𝔼 x, star (f x)) = star (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem expect_re (f : H → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp [Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem expect_im (f : H → ℂ) : (𝔼 x, f x).im = 𝔼 x, (f x).im := by
  simp [Fintype.expect_eq_sum_div_card]

theorem expect_translate (f : H → ℂ) (x : H) : (𝔼 h, f (x + h)) = 𝔼 h, f h := by
  exact Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ ↦ rfl)

theorem gowersMoment_one (f : H → ℂ) :
    gowersMoment 1 f = (𝔼 x, f x) * star (𝔼 x, f x) := by
  change (𝔼 h, 𝔼 x, f x * star (f (x + h))) = _
  rw [Finset.expect_comm]
  calc
    (𝔼 x, 𝔼 h, f x * star (f (x + h))) =
        𝔼 x, f x * star (𝔼 h, f h) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [← Finset.mul_expect, expect_translate (fun h ↦ star (f h)), expect_star]
    _ = _ := (Finset.expect_mul _ _ _).symm

theorem gowersMoment_re_nonneg (j : ℕ) (f : H → ℂ) :
    0 ≤ (gowersMoment (j + 1) f).re := by
  induction j generalizing f with
  | zero =>
    rw [gowersMoment_one]
    change 0 ≤ ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ j ih =>
    rw [gowersMoment, expect_re]
    exact Finset.expect_nonneg (fun h _ ↦ ih (multiplicativeDerivative f h))

theorem gowersMoment_im_zero (j : ℕ) (f : H → ℂ) :
    (gowersMoment (j + 1) f).im = 0 := by
  induction j generalizing f with
  | zero =>
    rw [gowersMoment_one]
    change ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).im = 0
    rw [Complex.mul_conj, Complex.ofReal_im]
  | succ j ih =>
    rw [gowersMoment, expect_im]
    exact Finset.expect_eq_zero (fun h _ ↦ ih (multiplicativeDerivative f h))

noncomputable def gowersNorm (j : ℕ) (f : H → ℂ) : ℝ :=
  (gowersMoment j f).re ^ (((2 ^ j : ℕ) : ℝ)⁻¹)

theorem gowersNorm_pow (j : ℕ) (f : H → ℂ) :
    gowersNorm (j + 1) f ^ (2 ^ (j + 1)) = (gowersMoment (j + 1) f).re := by
  exact Real.rpow_inv_natCast_pow (n := 2 ^ (j + 1)) (gowersMoment_re_nonneg j f)
    (pow_ne_zero _ (by norm_num))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def conjugationPower : ℕ → (ℂ →+* ℂ)
  | 0 => RingHom.id ℂ
  | n + 1 => (starRingEnd ℂ).comp (conjugationPower n)

theorem conjugationPower_star (n : ℕ) (z : ℂ) :
    conjugationPower n (star z) = star (conjugationPower n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (conjugationPower n (star z)) = star (star (conjugationPower n z))
    exact congrArg star ih

variable {H : Type*} [AddCommGroup H]

variable [Fintype H]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def crossDerivative (f g : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (g (x + h))

omit [Fintype H] in
@[simp] theorem crossDerivative_self (f : H → ℂ) (h : H) :
    crossDerivative f f h = multiplicativeDerivative f h := rfl

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def mixedGowersMoment : (j : ℕ) → ((Fin j → Bool) → H → ℂ) → ℂ
  | 0, F => 𝔼 x, F default x
  | j + 1, F => 𝔼 h, mixedGowersMoment j
      (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h)

theorem mixedGowersMoment_const (j : ℕ) (f : H → ℂ) :
    mixedGowersMoment j (fun _ ↦ f) = gowersMoment j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [mixedGowersMoment, crossDerivative_self, ih, gowersMoment]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def booleanWeight {j : ℕ} (ω : Fin j → Bool) : ℕ :=
  ∑ i, if ω i then 1 else 0

@[simp] theorem booleanWeight_cons_false {j : ℕ} (ω : Fin j → Bool) :
    booleanWeight (Fin.cons false ω) = booleanWeight ω := by
  unfold booleanWeight
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem booleanWeight_cons_true {j : ℕ} (ω : Fin j → Bool) :
    booleanWeight (Fin.cons true ω) = booleanWeight ω + 1 := by
  unfold booleanWeight
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

variable {H : Type*} [AddCommGroup H]

def cubeShift {j : ℕ} (hs : Fin j → H) (ω : Fin j → Bool) : H :=
  ∑ i, if ω i then hs i else 0

@[simp] theorem cubeShift_cons_false {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons false ω) = cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

@[simp] theorem cubeShift_cons_true {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons true ω) = h + cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

def mixedCubeProduct {j : ℕ} (F : (Fin j → Bool) → H → ℂ) (hs : Fin j → H) (x : H) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (F ω (x + cubeShift hs ω))

@[simp] theorem mixedCubeProduct_zero (F : (Fin 0 → Bool) → H → ℂ)
    (hs : Fin 0 → H) (x : H) : mixedCubeProduct F hs x = F default x := by
  unfold mixedCubeProduct
  rw [Fintype.prod_subsingleton _ (default : Fin 0 → Bool)]
  simp [booleanWeight, cubeShift, conjugationPower]

theorem mixedCubeProduct_cons {j : ℕ} (F : (Fin (j + 1) → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct F (Fin.cons h hs) x =
      mixedCubeProduct (fun ω ↦ F (Fin.cons false ω)) hs x *
        star (mixedCubeProduct (fun ω ↦ F (Fin.cons true ω)) hs (x + h)) := by
  simp only [mixedCubeProduct]
  rw [prod_bool_tuple_succ]
  simp only [booleanWeight_cons_false, booleanWeight_cons_true,
    cubeShift_cons_false, cubeShift_cons_true, conjugationPower, RingHom.comp_apply,
    starRingEnd_apply, ← add_assoc]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  simp only [starRingEnd_apply]

theorem mixedCubeProduct_crossDerivative {j : ℕ} (F G : (Fin j → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct (fun ω ↦ crossDerivative (F ω) (G ω) h) hs x =
      mixedCubeProduct F hs x * star (mixedCubeProduct G hs (x + h)) := by
  simp only [mixedCubeProduct, crossDerivative, map_mul, conjugationPower_star,
    Finset.prod_mul_distrib]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro ω hω
  congr 3
  abel

variable [Fintype H]

theorem mixedGowersMoment_eq_expect_cube {j : ℕ} (F : (Fin j → Bool) → H → ℂ) :
    mixedGowersMoment j F = 𝔼 hs : Fin j → H, 𝔼 x, mixedCubeProduct F hs x := by
  induction j with
  | zero => simp [mixedGowersMoment]
  | succ j ih =>
    rw [mixedGowersMoment, expect_fin_cons]
    simp_rw [ih, mixedCubeProduct_crossDerivative, mixedCubeProduct_cons]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem norm_gowersMoment (j : ℕ) (f : H → ℂ) :
    ‖gowersMoment (j + 1) f‖ = (gowersMoment (j + 1) f).re := by
  have he : gowersMoment (j + 1) f = ((gowersMoment (j + 1) f).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [gowersMoment_im_zero, Complex.ofReal_im]
  conv_lhs => rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gowersMoment_re_nonneg j f)]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem norm_gowersMoment_le_mean_norm (j : ℕ) (f : H → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : ‖gowersMoment j f‖ ≤ 𝔼 x, ‖f x‖ := by
  induction j generalizing f with
  | zero => exact RCLike.norm_expect_le (K := ℂ)
  | succ j ih =>
    have hunit (h x : H) : ‖multiplicativeDerivative f h x‖ ≤ 1 := by
      simpa only [multiplicativeDerivative, norm_mul, norm_star, one_mul] using
        mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hnorm (h x : H) : ‖multiplicativeDerivative f h x‖ ≤ ‖f x‖ := by
      simpa only [multiplicativeDerivative, norm_mul, norm_star, mul_one] using
        mul_le_mul_of_nonneg_left (hf (x + h)) (norm_nonneg (f x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment j (multiplicativeDerivative f h)‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : H, 𝔼 x, ‖f x‖ := by
        apply Finset.expect_le_expect
        intro h _
        exact (ih _ (hunit h)).trans (Finset.expect_le_expect (fun x _ => hnorm h x))
      _ = _ := Fintype.expect_const _

theorem gowersNorm_pow_le_mean_norm (j : ℕ) (f : H → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    gowersNorm (j + 1) f ^ (2 ^ (j + 1)) ≤ 𝔼 x, ‖f x‖ := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_mean_norm (j + 1) f hf

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def finiteFourierCoeff (f : H → ℂ) (χ : AddChar H ℂ) : ℂ :=
  𝔼 x, f x * star (χ x)

theorem addChar_sub_star (χ : AddChar H ℂ) (x y : H) :
    χ (x - y) = χ x * star (χ y) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  rfl

theorem finiteFourier_inversion (f : H → ℂ) (x : H) :
    (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * χ x) = f x := by
  classical
  calc
    _ = 𝔼 y, f y * (∑ χ : AddChar H ℂ, χ (x - y)) := by
      simp only [finiteFourierCoeff, Finset.expect_mul]
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [addChar_sub_star]
      ring
    _ = 𝔼 y, if x = y then (Fintype.card H : ℂ) * f x else 0 := by
      apply Finset.expect_congr rfl
      intro y _
      rw [AddChar.sum_apply_eq_ite]
      by_cases hxy : x = y
      · subst y
        simp [mul_comm]
      · simp [sub_eq_zero, hxy]
    _ = _ := by
      have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single x]
      · simp [hc]
      · intro y _ hy
        simp only [if_neg (Ne.symm hy)]
      · simp

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem conjugationPower_eq_if_mod (n : ℕ) (z : ℂ) :
    conjugationPower n z = if n % 2 = 0 then z else star z := by
  induction n with
  | zero => simp [conjugationPower]
  | succ n ih =>
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;>
      simp [conjugationPower, ih, Nat.add_mod, hn]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem mean_norm_le_fourier_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) : (𝔼 x, ‖f x‖) ≤ ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ := by
  have hpoint (x : G) : ‖f x‖ ≤ ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ := by
    calc
      _ = ‖∑ χ : AddChar G ℂ, finiteFourierCoeff f χ * χ x‖ := by rw [finiteFourier_inversion]
      _ ≤ ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ * χ x‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, AddChar.norm_apply, mul_one]
  exact (Finset.expect_le_expect (fun x _ => hpoint x)).trans_eq (Fintype.expect_const _)

end Erdos3

end

end OAI
end

section
/- OpenAI’s cyclic inverse estimate, written using the Boolean cube and a specified class of bounded complex test functions. Thomas Fredrickson with Codex extracted this formulation for the rectangular R1 shift. -/
namespace Erdos142Cube
open Real
open scoped BigOperators
noncomputable def moment {n : ℕ} [NeZero n] (d : ℕ) (f : ZMod n → ℂ) : ℝ :=
  (𝔼 h : Fin d → ZMod n, 𝔼 x : ZMod n, ∏ v : Fin d → Bool,
    let z := f (x + ∑ i, if v i then h i else 0)
    if (∑ i, if v i then 1 else 0 : ℕ) % 2 = 0 then z else star z).re

end Erdos142Cube
end

section
/- The recovered inverse estimate and the bounded native class used by the actual R1 shift detector. -/
namespace Erdos142Cube
open Real OAI.Erdos3
open scoped BigOperators

theorem norm_pow_eq {n : ℕ} [NeZero n] (s : ℕ) (f : ZMod n → ℂ) :
    gowersNorm (s+1) f ^ (2^(s+1) : ℕ) = moment (s+1) f := by
  rw [gowersNorm_pow, ← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
  simp only [moment,mixedCubeProduct,conjugationPower_eq_if_mod,booleanWeight,cubeShift]

end Erdos142Cube
end

section
/- OpenAI’s four positive masks and finite polynomial chart partition, applied to a complex inverse witness. Registry extraction by Thomas Fredrickson with Codex. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3
open scoped TensorProduct BigOperators NNReal

theorem max_norm {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℂ) :
    ∃ i, ‖∑ j, z j‖ ≤ Fintype.card ι * ‖z i‖ := by
  classical
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖) Finset.univ_nonempty
  refine ⟨i,(norm_sum_le _ _).trans ?_⟩
  simpa using Finset.sum_le_sum (fun j (hj : j ∈ Finset.univ) => h j hj)

theorem chooseMask {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
    ∃ t, ‖𝔼 x, f x * star (g x)‖ ≤ 4 * ‖𝔼 x, f x*(complexPositiveMask t (g x) : ℂ)‖ := by
  classical
  let z := fun t : Bool × Bool => star (complexMaskCoefficient t) * (𝔼 x, f x*(complexPositiveMask t (g x) : ℂ))
  have eq : (𝔼 x, f x * star (g x)) = ∑ t, z t := by
    simp only [z,Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x hx
    calc
      f x * star (g x) = f x * star (∑ t, complexMaskCoefficient t * (complexPositiveMask t (g x) : ℂ)) :=
        congrArg (fun w => f x * star w) (complexPositiveMask_expansion _)
      _ = _ := by
        rw [star_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
        ring
  obtain ⟨t,h⟩ := max_norm z
  refine ⟨t,?_⟩
  rw [eq]
  simpa [z,norm_mul,complexMaskCoefficient_norm] using h
end Erdos142Scalar
end

section
/- OpenAI's degree-one Fourier character represented by eight scalar torus cells and four positive masks. Registry integration by Thomas Fredrickson with Codex. -/
namespace Erdos142Circle
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal

theorem char_phase {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    ∃ a : ℝ, ∀ x : ZMod n, CircleFourier.character (((x.val:ℝ)*a : ℝ) : CircleFourier.Circle) = χ x := by
  obtain ⟨r,hr⟩ := AddChar.zmodAddEquiv.surjective χ
  obtain ⟨a,ha⟩ := CyclicBohr.exists_real_frequency_phase r
  exact ⟨a,fun x => (ha x).trans (congrArg (fun ψ : AddChar (ZMod n) ℂ => ψ x) hr)⟩

noncomputable def chartFn {n : ℕ} [NeZero n] (θ : ℝ) (t : Bool × Bool) (a : Index) (x : ZMod n) : ℝ :=
  (localized t a).periodicValue ((fun _ => (x.val:ℝ)*θ) - center a)

theorem chart_member {n : ℕ} [NeZero n] (θ : ℝ) (t : Bool × Bool) (a : Index) {p : ℝ} (hp : 150 ≤ p) :
    (fun x : ZMod n => (chartFn θ t a x : ℂ)) ∈ Erdos142Scalar.family n 1 p := by
  let B := localized t a
  let P := fun i : Fin 1 => (θ • (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin i) ℝ)) - C (center a i)
  refine ⟨1,fun _ => 1,P,B.value,B.lip,monotone_const,fun _ => ⟨le_rfl,le_rfl⟩,?_,
    fun x => ⟨B.nonneg x,B.le_one x⟩,B.support,B.lipschitz,?_,?_⟩
  · intro i
    apply (weightedSupportLE _ _).sub_mem
    · exact (weightedSupportLE _ _).smul_mem θ (weightedSupportLE_X _ (Sum.inl ()))
    · exact weightedSupportLE_C _ _ _
  · have leLip : (B.lip:ℝ) ≤ 144 := by
      change ((torusGridKernel 1 8 (by decide) a).lip:ℝ) + 2*π ≤ 144
      rw [torusGridKernel_lip]
      norm_num
      linarith [pi_lt_four]
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < 2+(B.lip:ℝ))
    norm_num only [Nat.cast_one]
    linarith
  · intro x
    apply congrArg Complex.ofReal
    change (∑' z : Fin 1 → ℤ, B.value (fun i => (z i:ℝ)-((x.val:ℝ)*θ-center a i))) = _
    apply tsum_congr
    intro z
    apply congrArg B.value
    funext i
    simp [P,Algebra.smul_def,mul_comm]

theorem char_chart {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (χ : AddChar (ZMod n) ℂ) :
    ∃ (θ : ℝ) (t : Bool × Bool) (a : Index),
    ‖𝔼 x, f x * star (χ x)‖ ≤ 32*‖𝔼 x, f x*(chartFn θ t a x:ℂ)‖ := by
  obtain ⟨θ,phase⟩ := char_phase χ
  obtain ⟨t,ht⟩ := Erdos142Scalar.chooseMask f χ
  let z (a : Index) := 𝔼 x, f x*(chartFn θ t a x:ℂ)
  have eq : (𝔼 x, f x*(complexPositiveMask t (χ x):ℂ)) = ∑ a, z a := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.mul_sum,← Complex.ofReal_sum,← phase]
    exact congrArg (fun v : ℝ => f x*(v:ℂ)) (partition t ((x.val:ℝ)*θ)).symm
  obtain ⟨a,ha⟩ := Erdos142Scalar.max_norm z
  rw [← eq] at ha
  have hc : Fintype.card Index = 8 := by simp [Index]
  rw [hc] at ha
  refine ⟨θ,t,a,?_⟩
  change _ ≤ 32*‖z a‖
  push_cast at ha
  linarith only [ht,ha]

end Erdos142Circle
end

section
/- The Fourier small-modulus bound for the quadratic inverse. OpenAI mathematics, Thomas Fredrickson with Codex integration. -/
namespace Erdos142Quadratic
open Real Set OAI.Erdos3 Erdos142Circle Erdos142Scalar
open scoped BigOperators
theorem small : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1
  intro A n p hp f hf d m cube
  have mass : exp (-p)^8 ≤ ∑ c : AddChar (ZMod n) ℂ, ‖finiteFourierCoeff f c‖ := by
    calc
      _ ≤ gowersNorm 3 f^8 := cube.trans_eq (Erdos142Cube.norm_pow_eq 2 f).symm
      _ ≤ 𝔼 x, ‖f x‖ := gowersNorm_pow_le_mean_norm 2 f hf
      _ ≤ _ := mean_norm_le_fourier_sum f
  obtain ⟨χ,_,best⟩ := Finset.exists_max_image Finset.univ (fun c : AddChar (ZMod n) ℂ => ‖finiteFourierCoeff f c‖) Finset.univ_nonempty
  have peak : exp (-p)^8 ≤ (n:ℝ)*‖finiteFourierCoeff f χ‖ := mass.trans (by
    simpa using Finset.sum_le_sum (fun c (hc : c ∈ Finset.univ) => best c hc))
  obtain ⟨θ,t,a,det⟩ := char_chart f χ
  obtain ⟨D,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩ := chart_member (n := (n:ℕ)) θ t a (le_refl (150:ℝ))
  refine ⟨fun x => (chartFn θ t a x:ℂ),⟨D,w,P,b,L,mono,fun i => ⟨(weight i).1,(weight i).2.trans (by decide)⟩,
    deg,unitv,sup,lip,cost,val⟩,?_⟩
  simp only [Complex.star_def,Complex.conj_ofReal]
  change exp (-p)^8 ≤ 32*(n:ℝ)*‖𝔼 x, f x*(chartFn θ t a x:ℂ)‖
  exact (peak.trans (mul_le_mul_of_nonneg_left det (by positivity))).trans_eq (by ring)
end Erdos142Quadratic
end

end QuadraticSmallExtraction

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := QuadraticSmallExtraction.Erdos142Quadratic.small
