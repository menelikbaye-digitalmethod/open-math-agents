import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
/-! A finite chart partition for a periodic real observable, written by Thomas
Fredrickson with Codex for the character mask in OpenAI's density proof. -/
noncomputable section
open Real Set
open scoped BigOperators
namespace Erdos142Chart

def hat (x : ℝ) := max 0 (1-4*|x|)

theorem hat_far {x : ℝ} (hx : 1/4 ≤ |x|) : hat x = 0 := by
  exact max_eq_left (by linarith)

lemma hat_left {x : ℝ} (h : x ≤ -(1/4)) : hat x = 0 := hat_far (by linarith [neg_le_abs x])
lemma hat_right {x : ℝ} (h : 1/4 ≤ x) : hat x = 0 := hat_far (h.trans (le_abs_self x))
lemma hat_up {x : ℝ} (h : -(1/4) ≤ x) (h' : x ≤ 0) : hat x = 1+4*x := by
  rw [hat, abs_of_nonpos h', max_eq_right (by linarith)]; ring
lemma hat_down {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/4) : hat x = 1-4*x := by
  rw [hat,abs_of_nonneg h,max_eq_right (by linarith)]

theorem sum_shifts (x : ℝ) :
    ∑ j : Fin 4, (∑' k : ℤ, hat ((k : ℝ) + j.val/4 - x)) = 1 := by
  let m := ⌊x⌋
  let y := x-(m:ℝ)
  have hy : 0 ≤ y := sub_nonneg.mpr (Int.floor_le x)
  have hy' : y < 1 := Int.fract_lt_one x
  have localize (j : Fin 4) :
      (∑' k : ℤ, hat ((k : ℝ)+j.val/4-x)) =
        hat (j.val/4-y) + hat (1+j.val/4-y) := by
    rw [tsum_eq_sum (s := {m,m+1})]
    · have h : m ≠ m+1 := by omega
      simp only [Finset.sum_insert (show m ∉ ({m+1} : Finset ℤ) by simpa using h),Finset.sum_singleton]
      simp only [Int.cast_add,Int.cast_one]
      congr 2 <;> dsimp [y] <;> ring
    · intro k hk
      have h0 : k ≠ m := by intro h;apply hk;simp [h]
      have h1 : k ≠ m+1 := by intro h;apply hk;simp [h]
      have hj : (j.val:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
      have hx := Int.floor_le x
      have hx' := Int.lt_floor_add_one x
      change (m:ℝ) ≤ x at hx
      change x < (m:ℝ)+1 at hx'
      apply hat_far
      by_cases hk' : k < m
      · have ha : k+1 ≤ m := by omega
        have hb : (k:ℝ)+1 ≤ m := by exact_mod_cast ha
        exact (by linarith : 1/4 ≤ -((k:ℝ)+j.val/4-x)).trans (neg_le_abs _)
      · have ha : m+2 ≤ k := by omega
        have hb : (m:ℝ)+2 ≤ k := by exact_mod_cast ha
        exact (by linarith [Nat.cast_nonneg (α := ℝ) j.val] : 1/4 ≤ (k:ℝ)+j.val/4-x).trans (le_abs_self _)
  simp_rw [localize]
  rw [Fin.sum_univ_four]
  have hj (n : Fin 4) (m : ℕ) (h : n.val = m) : (n.val:ℝ) = m := by rw [h]
  rw [hj 0 0 rfl,hj 1 1 rfl,hj 2 2 rfl,hj 3 3 rfl]
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  rcases le_total y (1/4) with a|a
  · rw [hat_up (x := 0/4-y) (by linarith) (by linarith),
        hat_right (x := 1+0/4-y) (by linarith),
        hat_down (x := 1/4-y) (by linarith) (by linarith),
        hat_right (x := 1+1/4-y) (by linarith),
        hat_right (x := 2/4-y) (by linarith),
        hat_right (x := 1+2/4-y) (by linarith),
        hat_right (x := 3/4-y) (by linarith),
        hat_right (x := 1+3/4-y) (by linarith)]
    <;> ring
  rcases le_total y (1/2) with b|b
  · rw [hat_left (x := 0/4-y) (by linarith),
        hat_right (x := 1+0/4-y) (by linarith),
        hat_up (x := 1/4-y) (by linarith) (by linarith),
        hat_right (x := 1+1/4-y) (by linarith),
        hat_down (x := 2/4-y) (by linarith) (by linarith),
        hat_right (x := 1+2/4-y) (by linarith),
        hat_right (x := 3/4-y) (by linarith),
        hat_right (x := 1+3/4-y) (by linarith)]
    <;> ring
  rcases le_total y (3/4) with c|c
  · rw [hat_left (x := 0/4-y) (by linarith),
        hat_right (x := 1+0/4-y) (by linarith),
        hat_left (x := 1/4-y) (by linarith),
        hat_right (x := 1+1/4-y) (by linarith),
        hat_up (x := 2/4-y) (by linarith) (by linarith),
        hat_right (x := 1+2/4-y) (by linarith),
        hat_down (x := 3/4-y) (by linarith) (by linarith),
        hat_right (x := 1+3/4-y) (by linarith)]
    <;> ring
  · rw [hat_left (x := 0/4-y) (by linarith),
        hat_down (x := 1+0/4-y) (by linarith) (by linarith),
        hat_left (x := 1/4-y) (by linarith),
        hat_right (x := 1+1/4-y) (by linarith),
        hat_left (x := 2/4-y) (by linarith),
        hat_right (x := 1+2/4-y) (by linarith),
        hat_up (x := 3/4-y) (by linarith) (by linarith),
        hat_right (x := 1+3/4-y) (by linarith)]
    <;> ring

end Erdos142Chart
end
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

theorem weightedSupportLE_mul {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLE w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (hp hβ) (hq hγ))

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_mono {w : σ → ℕ} {d e : ℕ} {p : MvPolynomial σ R}
    (hde : d ≤ e) (hp : p ∈ weightedSupportLE w d) : p ∈ weightedSupportLE w e :=
  fun _ h => (hp h).trans hde

theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))

theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)

theorem weightedSupportLE_pow {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (n : ℕ) :
    p ^ n ∈ weightedSupportLE w (n * d) := by
  induction n with
  | zero => simpa using weightedSupportLE_C w 0 (1 : R)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using weightedSupportLE_mul ih hp

theorem weightedSupportLE_prod {ι : Type*} (s : Finset ι) (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightedSupportLE w (d i)) :
    (∏ i ∈ s, f i) ∈ weightedSupportLE w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSupportLE_C w 0 (1 : R)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedSupportLE_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem weightedSupportLE_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (α : σ →₀ ℕ) (r : R) :
    aeval (R := R) f (monomial α r) ∈ weightedSupportLE v (Finsupp.weight w α) := by
  classical
  rw [aeval_monomial]
  have hprod := weightedSupportLE_prod α.support v (fun i => f i ^ α i)
    (fun i => α i * w i) (fun i _ => weightedSupportLE_pow (hf i) (α i))
  have hweight : (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq, Finsupp.prod] using
    weightedSupportLE_mul (weightedSupportLE_C v 0 r) hprod

theorem weightedSupportLE_aeval (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    aeval (R := R) f p ∈ weightedSupportLE v d := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLE v d).sum_mem
  intro α hα
  exact weightedSupportLE_mono (hp hα) (weightedSupportLE_aeval_monomial w v f hf α _)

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

end Erdos3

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

end TriangularSlots

end Erdos3

end

section

namespace Erdos3

variable {D E : ℕ}

namespace TriangularSlots

end TriangularSlots

namespace PatchKernel

end PatchKernel

end Erdos3

end

section

namespace Erdos3

theorem stable_sort_symm_lt {n : ℕ} (w : Fin n → ℕ) {i j : Fin n}
    (hij : i < j) (hw : w i ≤ w j) :
    (Tuple.sort w).symm i < (Tuple.sort w).symm j := by
  by_contra h
  have hji : (Tuple.sort w).symm j < (Tuple.sort w).symm i :=
    lt_of_le_of_ne (le_of_not_gt h) (fun he => hij.ne ((Tuple.sort w).symm.injective he.symm))
  have hwji := Tuple.monotone_sort w hji.le
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hwji
  have htie := (Tuple.eq_sort_iff.mp (rfl : Tuple.sort w = Tuple.sort w)).2
    _ _ hji (by simpa only [Equiv.apply_symm_apply] using le_antisymm hwji hw)
  simp only [Equiv.apply_symm_apply] at htie
  exact (lt_asymm hij htie)

structure SlotInterleaving (D E : ℕ) where
  perm : Equiv.Perm (Fin (D + E))
  left_strictMono : StrictMono (fun i : Fin D => perm.symm (i.castAdd E))
  right_strictMono : StrictMono (fun i : Fin E => perm.symm (i.natAdd D))

namespace SlotInterleaving

variable {D E : ℕ}

def left (I : SlotInterleaving D E) (i : Fin D) : Fin (D + E) :=
  I.perm.symm (i.castAdd E)

def right (I : SlotInterleaving D E) (i : Fin E) : Fin (D + E) :=
  I.perm.symm (i.natAdd D)

def fill (I : SlotInterleaving D E) {R : Type*} (x : Fin D → R) (y : Fin E → R) :
    Fin (D + E) → R := fun k => Fin.append x y (I.perm k)

@[simp] theorem fill_left (I : SlotInterleaving D E) {R : Type*}
    (x : Fin D → R) (y : Fin E → R) (i : Fin D) : I.fill x y (I.left i) = x i := by
  simp [fill, left]

@[simp] theorem fill_right (I : SlotInterleaving D E) {R : Type*}
    (x : Fin D → R) (y : Fin E → R) (i : Fin E) : I.fill x y (I.right i) = y i := by
  simp [fill, right]

theorem cases (I : SlotInterleaving D E) {p : Fin (D + E) → Prop}
    (hl : ∀ i, p (I.left i)) (hr : ∀ i, p (I.right i)) (k : Fin (D + E)) : p k := by
  rw [← I.perm.symm_apply_apply k]
  exact Fin.addCases hl hr (I.perm k)

def sorted (w : Fin D → ℕ) (v : Fin E → ℕ) (hw : Monotone w) (hv : Monotone v) :
    SlotInterleaving D E where
  perm := Tuple.sort (Fin.append w v)
  left_strictMono i j hij := stable_sort_symm_lt _
    (by simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
    (by simpa using hw hij.le)
  right_strictMono i j hij := stable_sort_symm_lt _ (by simpa using hij)
    (by simpa using hv hij.le)

theorem sorted_weight_mono (w : Fin D → ℕ) (v : Fin E → ℕ)
    (hw : Monotone w) (hv : Monotone v) :
    Monotone ((sorted w v hw hv).fill w v) := Tuple.monotone_sort _

end SlotInterleaving

theorem dist_restrict_coordinates_le {d n : ℕ} (f : Fin d → Fin n)
    (x y : Fin n → ℝ) : dist (fun i => x (f i)) (fun i => y (f i)) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (f i)

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {D E d : ℕ}

theorem ext {A B : TriangularSlots d}
    (h : ∀ x i, A.center x i = B.center x i) : A = B := by
  have hc : A.center = B.center := funext (fun x => funext (h x))
  cases A
  cases B
  cases hc
  rfl

end Erdos3.TriangularSlots

end

section

namespace Erdos3

variable {D E : ℕ}

namespace TriangularSlots

def interleave (A : TriangularSlots D) (B : TriangularSlots E)
    (I : SlotInterleaving D E) : TriangularSlots (D + E) where
  center x := I.fill (A.center (fun i => x (I.left i)))
    (B.center (fun i => x (I.right i)))
  lower k x y h := by
    apply I.cases (p := fun k =>
      (∀ j, j < k → x j = y j) →
      I.fill (A.center (fun i => x (I.left i))) (B.center (fun i => x (I.right i))) k =
      I.fill (A.center (fun i => y (I.left i))) (B.center (fun i => y (I.right i))) k) _ _ k h
    · intro i hi
      simp only [SlotInterleaving.fill_left]
      exact A.lower i _ _ (fun j hj => hi _ (I.left_strictMono hj))
    · intro i hi
      simp only [SlotInterleaving.fill_right]
      exact B.lower i _ _ (fun j hj => hi _ (I.right_strictMono hj))

@[simp] theorem interleave_residual_left (A : TriangularSlots D) (B : TriangularSlots E)
    (I : SlotInterleaving D E) (z : Fin (D + E) → ℤ) (i : Fin D) :
    (A.interleave B I).residual z (I.left i) = A.residual (fun j => z (I.left j)) i := by
  simp [residual, interleave]

@[simp] theorem interleave_residual_right (A : TriangularSlots D) (B : TriangularSlots E)
    (I : SlotInterleaving D E) (z : Fin (D + E) → ℤ) (i : Fin E) :
    (A.interleave B I).residual z (I.right i) = B.residual (fun j => z (I.right j)) i := by
  simp [residual, interleave]

end TriangularSlots

namespace PatchKernel

def product (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E) :
    PatchKernel (D + E) where
  value x := Φ.value (fun i => x (I.left i)) * Ψ.value (fun i => x (I.right i))
  nonneg x := mul_nonneg (Φ.nonneg _) (Ψ.nonneg _)
  le_one x := (mul_le_of_le_one_left (Ψ.nonneg _) (Φ.le_one _)).trans (Ψ.le_one _)
  support x hx := by
    have hl := Φ.support _ (mul_ne_zero_iff.mp hx).1
    have hr := Ψ.support _ (mul_ne_zero_iff.mp hx).2
    exact I.cases hl hr
  lip := Φ.lip + Ψ.lip
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let x₁ := fun i => x (I.left i)
    let x₂ := fun i => x (I.right i)
    let y₁ := fun i => y (I.left i)
    let y₂ := fun i => y (I.right i)
    have hl : dist (Φ.value x₁) (Φ.value y₁) ≤ Φ.lip * dist x y :=
      (Φ.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_restrict_coordinates_le I.left x y) Φ.lip.coe_nonneg)
    have hr : dist (Ψ.value x₂) (Ψ.value y₂) ≤ Ψ.lip * dist x y :=
      (Ψ.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_restrict_coordinates_le I.right x y) Ψ.lip.coe_nonneg)
    have h₁ : dist (Φ.value x₁ * Ψ.value x₂) (Φ.value y₁ * Ψ.value x₂) ≤
        dist (Φ.value x₁) (Φ.value y₁) := by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (Ψ.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Ψ.le_one _)
    have h₂ : dist (Φ.value y₁ * Ψ.value x₂) (Φ.value y₁ * Ψ.value y₂) ≤
        dist (Ψ.value x₂) (Ψ.value y₂) := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Φ.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Φ.le_one _)
    exact (dist_triangle _ (Φ.value y₁ * Ψ.value x₂) _).trans
      ((add_le_add (h₁.trans hl) (h₂.trans hr)).trans_eq (by simp [add_mul]))

end PatchKernel

namespace TriangularSlots

theorem interleave_kernel_residual (A : TriangularSlots D) (B : TriangularSlots E)
    (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E)
    (z : Fin (D + E) → ℤ) :
    (Φ.product Ψ I).value ((A.interleave B I).residual z) =
      Φ.value (A.residual (fun j => z (I.left j))) *
      Ψ.value (B.residual (fun j => z (I.right j))) := by
  simp [PatchKernel.product]

theorem interleave_patchValue (A : TriangularSlots D) (B : TriangularSlots E)
    (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E) :
    (A.interleave B I).patchValue (Φ.product Ψ I) = A.patchValue Φ * B.patchValue Ψ := by
  classical
  by_cases hA : ∃ b, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := hA
    by_cases hB : ∃ c, Ψ.value (B.residual c) ≠ 0
    · obtain ⟨c, hc⟩ := hB
      have hz : (Φ.product Ψ I).value ((A.interleave B I).residual (I.fill b c)) ≠ 0 := by
        simpa [interleave_kernel_residual] using mul_ne_zero hb hc
      rw [(A.interleave B I).patchValue_eq_of_nonzero _ hz,
        A.patchValue_eq_of_nonzero _ hb, B.patchValue_eq_of_nonzero _ hc]
      simp [interleave_kernel_residual]
    · have hc : ∀ c, Ψ.value (B.residual c) = 0 := by simpa using hB
      rw [B.patchValue_eq_zero _ hc, mul_zero]
      apply patchValue_eq_zero
      intro z
      rw [interleave_kernel_residual, hc, mul_zero]
  · have hb : ∀ b, Φ.value (A.residual b) = 0 := by simpa using hA
    rw [A.patchValue_eq_zero _ hb, zero_mul]
    apply patchValue_eq_zero
    intro z
    rw [interleave_kernel_residual, hb, zero_mul]

end TriangularSlots

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def earlierSlot {d : ℕ} (i : Fin d) (j : Fin i.val) : Fin d :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

def patchVariableWeight {σ : Type*} {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    σ ⊕ Fin i.val → ℕ := Sum.elim (fun _ => 1) (fun j => w (earlierSlot i j))

structure PolynomialSlots (σ : Type*) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (patchVariableWeight w i) (w i)

namespace PolynomialSlots

variable {σ : Type*} {d D E : ℕ} {w : Fin d → ℕ}

noncomputable def slots (A : PolynomialSlots σ d w) (t : σ → ℝ) : TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) (by simpa only [Fin.lt_def, earlierSlot] using j.isLt)

end PolynomialSlots

structure PolynomialPatch (σ : Type*) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : PolynomialSlots σ d weight
  kernel : PatchKernel d

namespace PolynomialPatch

variable {σ : Type*} {s d D E : ℕ}

noncomputable def value (A : PolynomialPatch σ s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d n D E : ℕ}

noncomputable def placementSubstitution (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (σ ⊕ Fin k.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a)) (fun j =>
    if h : (f (earlierSlot i j)).val < k.val then X (Sum.inr ⟨_, h⟩) else 0)

theorem placementSubstitution_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (f : Fin d → Fin n) (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d)
    (a : σ ⊕ Fin i.val) :
    placementSubstitution f k i a ∈
      weightedSupportLE (patchVariableWeight v k) (patchVariableWeight w i a) := by
  cases a with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
    simp only [placementSubstitution, Sum.elim_inr]
    split_ifs with h
    · have hX := weightedSupportLE_X (R := ℝ) (patchVariableWeight (σ := σ) v k)
        (Sum.inr (⟨(f (earlierSlot i j)).val, h⟩ : Fin k.val))
      change _ ∈ weightedSupportLE _ (v (f (earlierSlot i j))) at hX
      rw [hweight] at hX
      exact hX
    · exact (weightedSupportLE _ _).zero_mem

noncomputable def placeCenter {w : Fin d → ℕ} (A : PolynomialSlots σ d w)
    (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    MvPolynomial (σ ⊕ Fin k.val) ℝ := aeval (placementSubstitution f k i) (A.center i)

theorem placeCenter_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (A : PolynomialSlots σ d w) (f : Fin d → Fin n)
    (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d) :
    A.placeCenter f k i ∈ weightedSupportLE (patchVariableWeight v k) (w i) :=
  weightedSupportLE_aeval _ _ _ (placementSubstitution_degree f hweight k i) (A.degree i)

theorem placeCenter_eval {w : Fin d → ℕ} (A : PolynomialSlots σ d w)
    (f : Fin d → Fin n) (hf : StrictMono f) (i : Fin d) (t : σ → ℝ) (x : Fin n → ℝ) :
    aeval (Sum.elim t (fun j => x (earlierSlot (f i) j))) (A.placeCenter f (f i) i) =
      (A.slots t).center (fun j => x (f j)) i := by
  simp only [placeCenter, MvPolynomial.comp_aeval_apply, slots]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext a
  cases a with
  | inl a => simp [placementSubstitution]
  | inr j =>
    have h : (f (earlierSlot i j)).val < (f i).val :=
      hf (show earlierSlot i j < i from j.isLt)
    simp only [placementSubstitution, Sum.elim_inr, dif_pos h, aeval_X]
    rfl

noncomputable def interleave {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E) :
    PolynomialSlots σ (D + E) (I.fill w v) where
  center k := Fin.addCases (A.placeCenter I.left k) (B.placeCenter I.right k) (I.perm k)
  degree k := by
    change Fin.addCases (A.placeCenter I.left k) (B.placeCenter I.right k) (I.perm k) ∈
      weightedSupportLE (patchVariableWeight (I.fill w v) k) (Fin.append w v (I.perm k))
    generalize I.perm k = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simpa only [Fin.addCases_left, Fin.append_left] using
        A.placeCenter_degree I.left (fun j => I.fill_left w v j) k i
    · simpa only [Fin.addCases_right, Fin.append_right] using
        B.placeCenter_degree I.right (fun j => I.fill_right w v j) k i

@[simp] theorem interleave_center_left {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E)
    (i : Fin D) : (A.interleave B I).center (I.left i) = A.placeCenter I.left (I.left i) i := by
  simp [interleave, SlotInterleaving.left]

@[simp] theorem interleave_center_right {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E)
    (i : Fin E) : (A.interleave B I).center (I.right i) = B.placeCenter I.right (I.right i) i := by
  simp [interleave, SlotInterleaving.right]

theorem interleave_slots {w : Fin D → ℕ} {v : Fin E → ℕ}
    (A : PolynomialSlots σ D w) (B : PolynomialSlots σ E v) (I : SlotInterleaving D E)
    (t : σ → ℝ) : (A.interleave B I).slots t = (A.slots t).interleave (B.slots t) I := by
  apply TriangularSlots.ext
  intro x k
  apply I.cases (p := fun k => ((A.interleave B I).slots t).center x k =
    ((A.slots t).interleave (B.slots t) I).center x k) _ _ k
  · intro i
    change aeval _ ((A.interleave B I).center (I.left i)) = _
    rw [interleave_center_left]
    simpa only [TriangularSlots.interleave, SlotInterleaving.fill_left] using
      A.placeCenter_eval I.left I.left_strictMono i t x
  · intro i
    change aeval _ ((A.interleave B I).center (I.right i)) = _
    rw [interleave_center_right]
    simpa only [TriangularSlots.interleave, SlotInterleaving.fill_right] using
      B.placeCenter_eval I.right I.right_strictMono i t x

end PolynomialSlots

end Erdos3

end

section

namespace Erdos3

namespace PolynomialPatch

variable {σ : Type*} {s D E : ℕ}

noncomputable def product (A : PolynomialPatch σ s D) (B : PolynomialPatch σ s E) :
    PolynomialPatch σ s (D + E) :=
  let I := SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono
  { weight := I.fill A.weight B.weight
    weight_pos := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_pos i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_pos i)
    weight_le := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_le i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_le i)
    weight_mono := SlotInterleaving.sorted_weight_mono _ _ _ _
    form := A.form.interleave B.form I
    kernel := A.kernel.product B.kernel I }

@[simp] theorem product_lip (A : PolynomialPatch σ s D) (B : PolynomialPatch σ s E) :
    (A.product B).kernel.lip = A.kernel.lip + B.kernel.lip := rfl

@[simp] theorem product_value (A : PolynomialPatch σ s D) (B : PolynomialPatch σ s E)
    (t : σ → ℝ) : (A.product B).value t = A.value t * B.value t := by
  let I := SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono
  change ((A.form.interleave B.form I).slots t).patchValue (A.kernel.product B.kernel I) = _
  rw [PolynomialSlots.interleave_slots, TriangularSlots.interleave_patchValue]
  rfl

end PolynomialPatch

end Erdos3

end

end OAI
end

section
/-! Thomas Fredrickson's scalar character-chart construction for the mask in
OpenAI's density argument. The patch product and the Fourier character facts
are from the published OpenAI formalization. -/
noncomputable section
namespace Erdos142Chart
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal

theorem mask_phase {N : ℕ} [NeZero N] (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) :
    ∃ (θ : ℝ) (f : ℝ → ℝ), Function.Periodic f 1 ∧ (∀ z, f z ∈ Icc 0 1) ∧
    LipschitzWith 8 f ∧ ∀ u, complexPositiveMask t (c u) = f (θ*(u.val:ℝ)) := by
  obtain ⟨r,hr⟩ := AddChar.zmodAddEquiv.surjective c
  obtain ⟨θ,hθ⟩ := CyclicBohr.exists_real_frequency_phase r
  let f := fun x : ℝ => complexPositiveMask t (CircleFourier.character (x : CircleFourier.Circle))
  refine ⟨θ,f,?_,?_,?_,?_⟩
  · intro x
    simp [f]
  · exact fun z => complexPositiveMask_bounds t (CircleFourier.norm_character _).le
  · have hquot : LipschitzWith 1 (fun x : ℝ => (x : CircleFourier.Circle)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← AddCircle.coe_sub, NNReal.coe_one, one_mul, dist_eq_norm]
      exact QuotientAddGroup.norm_mk_le_norm
    apply ((complexPositiveMask_lipschitz t).comp
      (CircleFourier.character_lipschitz.comp hquot)).weaken
    exact_mod_cast (show 1*(2*Real.pi*1) ≤ (8:ℝ) by linarith [Real.pi_lt_four])
  · intro u
    dsimp [f]
    rw [mul_comm, hθ]
    exact congrArg (complexPositiveMask t) (congrArg (fun χ : AddChar (ZMod N) ℂ => χ u) hr.symm)

def kernelPiece (f : ℝ → ℝ) (j : Fin 4) (x : ℝ) := hat x * f (j.val/4-x)

theorem piece_range {f : ℝ → ℝ} (hf : ∀ x, f x ∈ Icc 0 1) (j : Fin 4) (x : ℝ) :
    kernelPiece f j x ∈ Icc 0 1 := by
  have hh : hat x ∈ Icc 0 1 := ⟨le_max_left ..,max_le (by norm_num) (by linarith [abs_nonneg x])⟩
  exact ⟨mul_nonneg hh.1 (hf _).1,mul_le_one₀ hh.2 (hf _).1 (hf _).2⟩

theorem piece_lip {f : ℝ → ℝ} (hf : ∀ x, f x ∈ Icc 0 1) (hl : LipschitzWith 8 f) (j : Fin 4) :
    LipschitzWith 12 (kernelPiece f j) := by
  have hh : LipschitzWith 4 hat := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hmax := abs_max_sub_max_le_abs (1-4*|x|) (1-4*|y|) (0:ℝ)
    rw [Real.dist_eq,Real.dist_eq]
    calc
      _ ≤ |(1-4*|x|)-(1-4*|y|)| := by simpa only [hat,max_comm (0:ℝ)] using hmax
      _ = 4*abs (|x|-|y|) := by rw [show 1-4*|x|-(1-4*|y|) = -4*(|x|-|y|) by ring,abs_mul]; norm_num
      _ ≤ _ := by norm_num; linarith [abs_abs_sub_abs_le_abs_sub x y]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := f (j.val/4-x)
  let b := f (j.val/4-y)
  have h1 := hh.dist_le_mul x y
  have h2 := hl.dist_le_mul (j.val/4-x) (j.val/4-y)
  simp only [Real.dist_eq,NNReal.coe_ofNat] at h1 h2 ⊢
  have eq : (j.val/4-x)-(j.val/4-y) = -(x-y) := by ring
  rw [eq, abs_neg] at h2
  have ha : |a| ≤ 1 := (abs_of_nonneg (hf _).1).trans_le (hf _).2
  have hy : |hat y| ≤ 1 := by rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) (by linarith [abs_nonneg y])
  calc
    _ = |a*(hat x-hat y)+hat y*(a-b)| := by dsimp [kernelPiece,a,b];congr 1;ring
    _ ≤ |a| * |hat x-hat y|+|hat y| * |a-b| := by simpa only [abs_mul] using abs_add_le (a*(hat x-hat y)) (hat y*(a-b))
    _ ≤ 1*|hat x-hat y|+1*|a-b| := add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ ≤ _ := by dsimp [a,b];linarith

def rankOne {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f x ∈ Icc 0 1)
    (hl : LipschitzWith 8 f) (j : Fin 4) : PolynomialPatch Unit s 1 where
  weight := fun _ => 1
  weight_pos _ := le_rfl
  weight_le _ := hs
  weight_mono := monotone_const
  form := {
    center := fun _ => θ • X (Sum.inl ()) - C ((j.val:ℝ)/4)
    degree := by
      intro i
      apply Submodule.sub_mem
      · apply Submodule.smul_mem
        exact weightedSupportLE_X _ (Sum.inl ())
      · exact weightedSupportLE_C _ _ _
  }
  kernel := {
    value := fun z => kernelPiece f j (z 0)
    nonneg := fun z => (piece_range hf j _).1
    le_one := fun z => (piece_range hf j _).2
    support := by
      intro z hz i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      by_contra! h
      exact hz (by simp [kernelPiece,hat_far h.le])
    lip := 12
    lipschitz := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact ((piece_lip hf hl j).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) (by positivity))
  }

theorem chart_partition {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (f : ℝ → ℝ)
    (hp : Function.Periodic f 1) (hf : ∀ x, f x ∈ Icc 0 1) (hl : LipschitzWith 8 f) (u : Unit → ℝ) :
    ∑ j : Fin 4, (rankOne hs θ f hf hl j).value u = f (θ*u ()) := by
  have piece (j : Fin 4) : (rankOne hs θ f hf hl j).value u =
      (∑' k : ℤ, hat ((k:ℝ)+j.val/4-θ*u ())) * f (θ*u ()) := by
    let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
    rw [← tsum_mul_right]
    change (∑' z : Fin 1 → ℤ, kernelPiece f j ((z 0 : ℝ) - _)) = _
    rw [← e.tsum_eq]
    apply tsum_congr
    intro z
    change kernelPiece f j ((z 0:ℝ)-aeval _ (θ • X (Sum.inl ()) - C ((j.val:ℝ)/4))) =
      hat ((z 0:ℝ)+j.val/4-θ*u ()) * f (θ*u ())
    simp only [map_sub,map_smul,aeval_X,aeval_C,Algebra.algebraMap_self, RingHom.id_apply,smul_eq_mul,Sum.elim_inl]
    rw [kernelPiece,show (z 0:ℝ) - (θ*u ()-j.val/4) = (z 0:ℝ)+j.val/4-θ*u () by ring]
    congr 1
    rw [show (j.val:ℝ)/4-((z 0:ℝ)+j.val/4-θ*u ()) = θ*u () - ↑(z 0)*1 by ring]
    exact hp.sub_int_mul_eq (z 0)
  simp_rw [piece]
  rw [← Finset.sum_mul,sum_shifts,one_mul]
end Erdos142Chart
end
end

section
/-! OpenAI's patch product and scalar character facts specialized by
Thomas Fredrickson with Codex to the common chart obligation. -/
noncomputable section
namespace Erdos142Chart
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal
theorem fourCharts : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro N _ s hs A q g hg c t φ
  obtain ⟨d,w,P,b,L,hw,hi,hdeg,hb,hsup,hl,hcost,hg⟩ := hg
  let B : PolynomialPatch Unit s d :=
    ⟨w,fun i => (hi i).1,fun i => (hi i).2,hw,⟨P,hdeg⟩,
      ⟨b,fun z => (hb z).1,fun z => (hb z).2,hsup,L,hl⟩⟩
  obtain ⟨θ,f,hper,hf,hlip,phase⟩ := mask_phase c t
  let C := rankOne hs θ f hf hlip
  let Q := fun j => B.product (C j)
  refine ⟨fun j u => (Q j).value (fun _ => (u.val:ℝ)),?_,?_⟩
  · intro j
    refine ⟨d+1,(Q j).weight,(Q j).form.center,(Q j).kernel.value,(Q j).kernel.lip,
      (Q j).weight_mono,fun i => ⟨(Q j).weight_pos i,(Q j).weight_le i⟩,(Q j).form.degree,
      fun z => ⟨(Q j).kernel.nonneg z,(Q j).kernel.le_one z⟩,(Q j).kernel.support,
      (Q j).kernel.lipschitz,?_,fun _ => rfl⟩
    change ((d+1:ℕ):ℝ)+log (2+((B.product (C j)).kernel.lip:ℝ)) ≤ q+8
    rw [PolynomialPatch.product_lip,NNReal.coe_add,Nat.cast_add,Nat.cast_one]
    change (d:ℝ)+1+log (2+((L:ℝ)+12)) ≤ q+8
    have hpos : 0 < (2:ℝ)+L := by positivity
    have bound : log (2+((L:ℝ)+12)) ≤ log ((2+(L:ℝ))*7) :=
      log_le_log (by positivity) (by linarith [L.coe_nonneg])
    rw [log_mul hpos.ne' (by norm_num : (7:ℝ) ≠ 0)] at bound
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)]
  · intro u
    change g u*φ u = ∑ j, (B.product (C j)).value (fun _ => (u.val:ℝ))
    simp_rw [PolynomialPatch.product_value]
    rw [← Finset.mul_sum]
    have hbval : g u = B.value (fun _ => (u.val:ℝ)) := hg u
    rw [hbval,chart_partition hs θ f hper hf hlip]
    exact congrArg (B.value (fun _ => (u.val:ℝ)) * ·) (phase u)

end Erdos142Chart
end
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := Erdos142Chart.fourCharts
