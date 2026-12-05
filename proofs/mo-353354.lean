import OMAStatements.S_mo_353354
import Mathlib

/-!
# A counterexample to uniform vanishing for the Gaussian/Rademacher expectation

Clément C. asked whether this expectation goes to zero as n γ⁴ d goes to zero,
with d large and γ² d ≤ 1. The square is taken after the Rademacher average.
https://mathoverflow.net/q/353354

Take d=2b, m=b², n=4m and γ=1/b for every integer b≥2. The parameter n γ⁴ d
equals 8/b. The proof gives φ ≥ 1/4 for every b in this family.

In fact there is no finite uniform upper bound. Taking d=2s², n=4s⁵ and
γ=1/s² gives φ ≥ s/4 while n γ⁴ d = 8/s. The theorem
GaussianRoot.unbounded_at_small_parameter gives arbitrarily large φ for
any positive parameter cutoff and any minimum dimension.

The same failure occurs when n = d, the regime highlighted by Fedja in the
original discussion. For each fixed c in (0,1], put n=d=4m and γ²=c/(4m).
Then nγ²=dγ²=c and nγ⁴d=c² exactly, while φ is at least m c⁴/(4(c+4)²).
For an explicit family with vanishing parameters, take n=d=4s⁵ and γ=1/s³.
Then dγ²=4/s and nγ⁴d=16/s² while φ is at least s.
https://mathoverflow.net/questions/353354#comment889794_353354

Write P for the signed row product averaged over the signs and Q for the
likelihood ratio of the common-sign Gaussian shift, both relative to the
standard Gaussian density. Divide the sample rows into groups A, B, C, D
of m rows. Let A_i and B_j be sample means, and let Δ_t be row C_t minus
row D_t. Split the columns into halves I,J. The test statistic is

  T = (1/m) Σ_t (Σ_{i∈I} A_i Δ_{ti}) (Σ_{j∈J} B_j Δ_{tj}).

The signed expectation of T is −2/b². Under Q, the mean is zero and the second
moment is 16/b⁴. For F=1−b²T/8 this gives E[P F]=E[Q F²]=5/4. Integrating
the pointwise square inequality yields E[P²/Q] ≥ 5/4. Absolute integrability
follows from the Gaussian polynomial moments and the lower bound on cosh.

## Credits

Clément C. posed the question. Fedja's two-row calculation drew attention to
differences of rows. It treats a different parameter regime. @yizhizhangxiu
formalized the original statement for Left to Solve in PR #177163.
@follperson with OpenAI Codex (gpt-6.2-astra with gpt-6-luna collaborators)
developed the four-group counterexample and formalized and verified this proof
using Mathlib's Gaussian measure and finite product integration results.
The same team optimized the test coefficient to handle equal sample size and dimension.
https://mathoverflow.net/a/353655
https://github.com/lefttosolve2/open-math-agents/pull/177163
-/

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianRows
noncomputable section

def moment (a : ℝ) (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k ∂gaussianReal a 1

@[simp] theorem moment_zero (a : ℝ) : moment a 0 = 1 := by simp [moment]
@[simp] theorem moment_one (a : ℝ) : moment a 1 = a := by simp [moment]
@[simp] theorem moment_two (a : ℝ) : moment a 2 = 1 + a ^ 2 := by
  have h := variance_eq_sub (μ := gaussianReal a 1) (X := fun x : ℝ => x)
    (by change MemLp id 2 (gaussianReal a 1); exact_mod_cast (memLp_id_gaussianReal (μ := a) (v := 1) 2))
  simp only [variance_fun_id_gaussianReal, NNReal.coe_one, Pi.pow_apply, integral_id_gaussianReal] at h
  unfold moment
  linarith

theorem integrable_weighted_pow (a : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal a 1 x * x ^ k) := by
  have h : Integrable (fun x : ℝ => x ^ k) (gaussianReal a 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (by simp) k
  rw [gaussianReal_of_var_ne_zero a one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF a 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF, smul_eq_mul] using h

theorem integral_weighted_pow (a : ℝ) (k : ℕ) :
    (∫ x : ℝ, gaussianPDFReal a 1 x * x ^ k) = moment a k := by
  symm
  exact integral_gaussianReal_eq_integral_smul one_ne_zero

variable {ι : Type*} [Fintype ι]
def weight (a : ι → ℝ) (x : ι → ℝ) := ∏ i, gaussianPDFReal (a i) 1 (x i)
def mono (k : ι → ℕ) (x : ι → ℝ) := ∏ i, (x i) ^ k i
def mass (k : ι → ℕ) (a : ι → ℝ) := ∏ i, moment (a i) (k i)

theorem integrable_weight_mono (a : ι → ℝ) (k : ι → ℕ) :
    Integrable (fun x => weight a x * mono k x)
      (Measure.pi (fun _ : ι => (volume : Measure ℝ))) := by
  simpa only [weight, mono, ← Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun i => integrable_weighted_pow (a i) (k i)))

theorem integral_weight_mono (a : ι → ℝ) (k : ι → ℕ) :
    (∫ x, weight a x * mono k x ∂Measure.pi (fun _ : ι => (volume : Measure ℝ))) = mass k a := by
  unfold weight mono mass
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => gaussianPDFReal (a i) 1 x * x ^ k i)]
  simp only [integral_weighted_pow]

end
end GaussianRows
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GaussianRows
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bump (i j : ι) : ℕ := if j = i then 1 else 0

@[simp] lemma mono_bump (i : ι) (x : ι → ℝ) : mono (bump i) x = x i := by
  unfold mono bump
  have hh (j : ι) : x j ^ (if j = i then 1 else 0 : ℕ) = if j = i then x i else 1 := by
    split_ifs with h
    · simp [h]
    · simp
  simp_rw [hh]
  simp

omit [DecidableEq ι] in
@[simp] lemma mono_add (k l : ι → ℕ) (x : ι → ℝ) :
    mono (k+l) x = mono k x * mono l x := by simp [mono, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
@[simp] lemma mono_zero (x : ι → ℝ) : mono 0 x = 1 := by simp [mono]
omit [DecidableEq ι] in
@[simp] lemma mass_zero (a : ι → ℝ) : mass 0 a = 1 := by simp [mass]

def tilted (a : ι → ℝ) (x : ι → ℝ) := weight 0 x * (1 + ∑ i, a i * x i)
def tiltedMass (a : ι → ℝ) (k : ι → ℕ) := mass k 0 + ∑ i, a i * mass (k + bump i) 0

private theorem expand_tilted_mono (a : ι → ℝ) (k : ι → ℕ) (x : ι → ℝ) :
    tilted a x * mono k x = weight 0 x * mono k x +
      ∑ i, a i * (weight 0 x * mono (k + bump i) x) := by
  simp only [tilted, mono_add, mono_bump, mul_add, mul_one, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem integrable_tilted_mono (a : ι → ℝ) (k : ι → ℕ) :
    Integrable (fun x => tilted a x * mono k x)
      (Measure.pi (fun _ : ι => (volume : Measure ℝ))) := by
  simp_rw [expand_tilted_mono]
  exact (integrable_weight_mono 0 k).add (integrable_finsetSum _ (fun i _ =>
    (integrable_weight_mono 0 (k + bump i)).const_mul (a i)))

theorem integral_tilted_mono (a : ι → ℝ) (k : ι → ℕ) :
    (∫ x, tilted a x * mono k x ∂Measure.pi (fun _ : ι => (volume : Measure ℝ))) =
      tiltedMass a k := by
  simp_rw [expand_tilted_mono]
  have h (i : ι) := (integrable_weight_mono 0 (k + bump i)).const_mul (a i)
  rw [integral_add (integrable_weight_mono 0 k) (integrable_finsetSum _ (fun i _ => h i)),
    integral_finsetSum _ (fun i _ => h i)]
  simp only [integral_const_mul, integral_weight_mono, tiltedMass]

end
end GaussianRows
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GaussianRows
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] lemma mass_bump (a : ι → ℝ) (i : ι) : mass (bump i) a = a i := by
  have h (j : ι) : moment (a j) (bump i j) = if j = i then a i else 1 := by
    by_cases e : j = i <;> simp [bump, e]
  simp [mass, h]

lemma mass_pair (a : ι → ℝ) (i j : ι) :
    mass (bump i + bump j) a = a i * a j + if i = j then 1 else 0 := by
  by_cases eq : i = j
  · subst j
    have h (t : ι) : moment (a t) ((bump i + bump i) t) =
        if t = i then (1 + (a i)^2) else 1 := by
      by_cases e : t = i <;> simp [bump, e]
    unfold mass
    simp_rw [h]
    simp [pow_two, add_comm]
  · have h (t : ι) : moment (a t) ((bump i + bump j) t) =
        (if t = i then a i else 1) * (if t = j then a j else 1) := by
      by_cases hi : t = i <;> by_cases hj : t = j <;>
        first | (exfalso; exact eq (hi.symm.trans hj)) | simp [bump, hi, hj, eq, Ne.symm eq]
    unfold mass
    calc
      _ = ∏ t, (if t = i then a i else 1) * (if t = j then a j else 1) :=
        Finset.prod_congr rfl (fun t _ => h t)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [eq]

lemma centered_triple (i j t : ι) (hij : i ≠ j) :
    mass (bump i + bump j + bump t) (0 : ι → ℝ) = 0 := by
  unfold mass
  by_cases ht : t = i
  · subst t
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bump, Ne.symm hij])
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bump, hij, Ne.symm ht])

@[simp] lemma tiltedMass_zero (a : ι → ℝ) : tiltedMass a 0 = 1 := by simp [tiltedMass]
@[simp] lemma tiltedMass_single (a : ι → ℝ) (i : ι) : tiltedMass a (bump i) = a i := by
  simp [tiltedMass, mass_pair, mul_ite]
lemma tiltedMass_pair (a : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    tiltedMass a (bump i + bump j) = 0 := by
  simp [tiltedMass, mass_pair, hij, centered_triple i j _ hij]

end
end GaussianRows
end

section
namespace GaussianBlocks
noncomputable section
open scoped BigOperators

def rowA {m : ℕ} (t : Fin m) : Fin (4 * m) := ⟨t, by omega⟩
def rowB {m : ℕ} (t : Fin m) : Fin (4 * m) := ⟨m + t, by omega⟩
def rowC {m : ℕ} (t : Fin m) : Fin (4 * m) := ⟨2 * m + t, by omega⟩
def rowD {m : ℕ} (t : Fin m) : Fin (4 * m) := ⟨3 * m + t, by omega⟩
def left {b : ℕ} (i : Fin b) : Fin (2 * b) := ⟨i, by omega⟩
def right {b : ℕ} (i : Fin b) : Fin (2 * b) := ⟨b + i, by omega⟩

abbrev Samples (b m : ℕ) := Fin (4*m) → Fin (2*b) → ℝ

def mean {b m : ℕ} (r : Fin m → Fin (4*m)) (X : Samples b m) (i : Fin (2*b)) :=
  (m : ℝ)⁻¹ * ∑ t, X (r t) i

def delta {b m : ℕ} (X : Samples b m) (t : Fin m) (i : Fin (2*b)) :=
  X (rowC t) i - X (rowD t) i

def test {b m : ℕ} (X : Samples b m) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t : Fin m, (∑ i : Fin b, mean rowA X (left i) * delta X t (left i)) *
    (∑ j : Fin b, mean rowB X (right j) * delta X t (right j))

end
end GaussianBlocks
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GaussianRows
noncomputable section
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

abbrev baseMeasure (ρ ι : Type*) [Fintype ρ] [Fintype ι] :=
  Measure.pi (fun _ : ρ => Measure.pi (fun _ : ι => (volume : Measure ℝ)))

def prodMono (k : ρ → ι → ℕ) (x : ρ → ι → ℝ) := ∏ r, mono (k r) (x r)
def prodWeight (a : ι → ℝ) (x : ρ → ι → ℝ) := ∏ r, weight a (x r)
def prodTilted (a : ι → ℝ) (x : ρ → ι → ℝ) := ∏ r, tilted a (x r)

omit [DecidableEq ι] in
theorem integrable_joint_weight (a : ι → ℝ) (k : ρ → ι → ℕ) :
    Integrable (fun x => prodWeight a x * prodMono k x) (baseMeasure ρ ι) := by
  simpa only [prodWeight, prodMono, ← Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun r => integrable_weight_mono a (k r)))

omit [DecidableEq ι] in
theorem integral_joint_weight (a : ι → ℝ) (k : ρ → ι → ℕ) :
    (∫ x, prodWeight a x * prodMono k x ∂baseMeasure ρ ι) = ∏ r, mass (k r) a := by
  unfold prodWeight prodMono baseMeasure
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun r x => weight a x * mono (k r) x)]
  simp only [integral_weight_mono]

theorem integrable_joint_tilted (a : ι → ℝ) (k : ρ → ι → ℕ) :
    Integrable (fun x => prodTilted a x * prodMono k x) (baseMeasure ρ ι) := by
  simpa only [prodTilted, prodMono, ← Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun r => integrable_tilted_mono a (k r)))

theorem integral_joint_tilted (a : ι → ℝ) (k : ρ → ι → ℕ) :
    (∫ x, prodTilted a x * prodMono k x ∂baseMeasure ρ ι) = ∏ r, tiltedMass a (k r) := by
  unfold prodTilted prodMono baseMeasure
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun r x => tilted a x * mono (k r) x)]
  simp only [integral_tilted_mono]

variable [DecidableEq ρ]
def atom (r : ρ) (i : ι) (s : ρ) : ι → ℕ := if s = r then bump i else 0

@[simp] lemma prodMono_atom (r : ρ) (i : ι) (x : ρ → ι → ℝ) :
    prodMono (atom r i) x = x r i := by
  have h (s : ρ) : mono (atom r i s) (x s) = if s = r then x r i else 1 := by
    by_cases e : s = r <;> simp [atom, e]
  simp [prodMono, h]

omit [DecidableEq ι] [DecidableEq ρ] in
@[simp] lemma prodMono_add (k l : ρ → ι → ℕ) (x : ρ → ι → ℝ) :
    prodMono (k + l) x = prodMono k x * prodMono l x := by simp [prodMono, Finset.prod_mul_distrib]

end
end GaussianRows
end

section
open MeasureTheory
open scoped BigOperators
namespace GaussianRows
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {W f g : α → ℝ} {u v : ℝ}
structure Evaluates (μ : Measure α) (W f : α → ℝ) (u : ℝ) : Prop where
  integrable : Integrable (fun x => W x * f x) μ
  integral : (∫ x, W x * f x ∂μ) = u

namespace Evaluates

theorem congr (h : Evaluates μ W f u) {f' : α → ℝ} {u' : ℝ}
    (hf : ∀ x, f x = f' x) (hu : u = u') : Evaluates μ W f' u' := by
  rwa [← funext hf, ← hu]

theorem sum {ι : Type*} [Fintype ι] {fs : ι → α → ℝ} {us : ι → ℝ}
    (h : ∀ i, Evaluates μ W (fs i) (us i)) :
    Evaluates μ W (fun x => ∑ i, fs i x) (∑ i, us i) := by
  constructor
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => (h i).integrable)
  · simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
    simp_rw [fun i => (h i).integral]

theorem const_mul (h : Evaluates μ W f u) (c : ℝ) :
    Evaluates μ W (fun x => c * f x) (c * u) := by
  have eq (x : α) : W x * (c * f x) = c * (W x * f x) := by ring
  constructor
  · simp_rw [eq]
    exact h.integrable.const_mul c
  · simp_rw [eq]
    rw [integral_const_mul, h.integral]

theorem add (h : Evaluates μ W f u) (k : Evaluates μ W g v) :
    Evaluates μ W (fun x => f x + g x) (u + v) := by
  constructor
  · simp_rw [mul_add]
    exact h.integrable.add k.integrable
  · simp_rw [mul_add]
    rw [integral_add h.integrable k.integrable, h.integral, k.integral]

theorem sub (h : Evaluates μ W f u) (k : Evaluates μ W g v) :
    Evaluates μ W (fun x => f x - g x) (u - v) := by
  constructor
  · simp_rw [mul_sub]
    exact h.integrable.sub k.integrable
  · simp_rw [mul_sub]
    rw [integral_sub h.integrable k.integrable, h.integral, k.integral]
end Evaluates

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
theorem eval_tilted (a : ι → ℝ) (k : ρ → ι → ℕ) :
    Evaluates (baseMeasure ρ ι) (prodTilted a) (prodMono k) (∏ r, tiltedMass a (k r)) :=
  ⟨integrable_joint_tilted a k, integral_joint_tilted a k⟩

omit [DecidableEq ι] in
theorem eval_weight (a : ι → ℝ) (k : ρ → ι → ℕ) :
    Evaluates (baseMeasure ρ ι) (prodWeight a) (prodMono k) (∏ r, mass (k r) a) :=
  ⟨integrable_joint_weight a k, integral_joint_weight a k⟩

def rowsMass (f : (ι → ℕ) → ℝ) (k : ρ → ι → ℕ) := ∏ r, f (k r)

variable [DecidableEq ρ]
omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem rowsMass_split {f : (ι → ℕ) → ℝ} (h0 : f 0 = 1) {k l : ρ → ι → ℕ}
    (hd : ∀ r, k r = 0 ∨ l r = 0) :
    rowsMass f (k + l) = rowsMass f k * rowsMass f l := by
  unfold rowsMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rcases hd r with h | h <;> simp [h, h0]

def rowAt (r : ρ) (k : ι → ℕ) (s : ρ) : ι → ℕ := if s = r then k else 0

omit [Fintype ι] [DecidableEq ι] in
theorem rowsMass_at {f : (ι → ℕ) → ℝ} (h0 : f 0 = 1) (r : ρ) (k : ι → ℕ) :
    rowsMass f (rowAt r k) = f k := by
  have h (s : ρ) : f (rowAt r k s) = if s = r then f k else 1 := by
    by_cases hs : s = r <;> simp [rowAt, hs, h0]
  simp [rowsMass, h]

omit [Fintype ι] in
theorem rowsMass_atom {f : (ι → ℕ) → ℝ} (h0 : f 0 = 1) (r : ρ) (i : ι) :
    rowsMass f (atom r i) = f (bump i) := rowsMass_at h0 r (bump i)

omit [Fintype ι] in
theorem rowsMass_peel {f : (ι → ℕ) → ℝ} (h0 : f 0 = 1)
    (r : ρ) (i : ι) (k : ρ → ι → ℕ) (h : k r = 0) :
    rowsMass f (atom r i + k) = f (bump i) * rowsMass f k := by
  rw [rowsMass_split h0, rowsMass_atom h0]
  intro s
  by_cases hs : s = r
  · exact Or.inr (hs ▸ h)
  · exact Or.inl (by simp [atom, hs])

end
end GaussianRows
end

section
open MeasureTheory
open scoped BigOperators
namespace GaussianRows
noncomputable section
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ρ] [DecidableEq ι]

omit [Fintype ι] in
lemma rowsMass_pair {f : (ι → ℕ) → ℝ} (hf : f 0 = 1) (r s : ρ) (i j : ι) :
    rowsMass f (atom r i + atom s j) =
      if r = s then f (bump i + bump j) else f (bump i) * f (bump j) := by
  by_cases e : r = s
  · subst s
    have h : atom r i + atom r j = rowAt r (bump i + bump j) := by
      ext t l
      by_cases ht : t = r <;> simp [atom, rowAt, ht]
    rw [h, rowsMass_at hf, if_pos rfl]
  · rw [if_neg e, rowsMass_peel hf r i (atom s j) (by simp [atom, e]), rowsMass_atom hf]

theorem eval_four_tilted (a : ι → ℝ) (r s t v : ρ) (i j : ι)
    (hrs : r ≠ s) (hrt : r ≠ t) (hrv : r ≠ v) (hst : s ≠ t) (hsv : s ≠ v) (hij : i ≠ j) :
    Evaluates (baseMeasure ρ ι) (prodTilted a) (fun x =>
      x r i * x s j * x t i * x v j) (if t = v then 0 else a i ^ 2 * a j ^ 2) := by
  let k := atom r i + (atom s j + (atom t i + atom v j))
  apply (eval_tilted a k).congr
  · intro x
    simp only [k, prodMono_add, prodMono_atom]
    ring
  · change rowsMass (tiltedMass a) k = _
    unfold k
    rw [rowsMass_peel (tiltedMass_zero a) r i _ (by simp [atom, hrs, hrt, hrv]),
      rowsMass_peel (tiltedMass_zero a) s j _ (by simp [atom, hst, hsv]),
      rowsMass_pair (tiltedMass_zero a)]
    by_cases e : t = v <;> simp [e, tiltedMass_pair a hij]
    all_goals ring

open GaussianBlocks
theorem eval_block_atom {b m : ℕ} (a : Fin (2*b) → ℝ) (u v t : Fin m) (i j : Fin b) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodTilted a) (fun x =>
      x (rowA u) (left i) * x (rowB v) (right j) * delta x t (left i) * delta x t (right j))
        (-2 * (a (left i)) ^ 2 * (a (right j)) ^ 2) := by
  have hab : rowA u ≠ rowB v := by intro h; have := congrArg Fin.val h; simp [rowA, rowB] at this; omega
  have hac : rowA u ≠ rowC t := by intro h; have := congrArg Fin.val h; simp [rowA, rowC] at this; omega
  have had : rowA u ≠ rowD t := by intro h; have := congrArg Fin.val h; simp [rowA, rowD] at this; omega
  have hbc : rowB v ≠ rowC t := by intro h; have := congrArg Fin.val h; simp [rowB, rowC] at this; omega
  have hbd : rowB v ≠ rowD t := by intro h; have := congrArg Fin.val h; simp [rowB, rowD] at this; omega
  have hcd : rowC t ≠ rowD t := by intro h; have := congrArg Fin.val h; simp [rowC, rowD] at this; omega
  have hij : left i ≠ right j := by intro h; have := congrArg Fin.val h; simp [left, right] at this; omega
  have cc := eval_four_tilted a _ _ _ _ _ _ hab hac hac hbc hbc hij
  have cd := eval_four_tilted a _ _ _ _ _ _ hab hac had hbc hbd hij
  have dc := eval_four_tilted a _ _ _ _ _ _ hab had hac hbd hbc hij
  have dd := eval_four_tilted a _ _ _ _ _ _ hab had had hbd hbd hij
  apply (((cc.sub cd).sub dc).add dd).congr
  · intro x
    simp only [delta]
    ring
  · simp [hcd, Ne.symm hcd]
    ring

end
end GaussianRows
end

section
open GaussianRows GaussianBlocks MeasureTheory
open scoped BigOperators
namespace GaussianBlocks
noncomputable section

lemma sum_times_sum {I J : Type*} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem expanded_test {b m : ℕ} (x : Samples b m) :
    test x = (m : ℝ)⁻¹ * ∑ t : Fin m, ∑ i : Fin b, ∑ j : Fin b, ∑ u : Fin m, ∑ v : Fin m,
      (m : ℝ)⁻¹ ^ 2 * (x (rowA u) (left i) * x (rowB v) (right j) *
        delta x t (left i) * delta x t (right j)) := by
  unfold test
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_times_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold mean
  calc
    _ = ((m : ℝ)⁻¹ ^ 2 * (delta x t (left i) * delta x t (right j))) *
        ((∑ u, x (rowA u) (left i)) * (∑ v, x (rowB v) (right j))) := by ring
    _ = _ := by
      rw [sum_times_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))

theorem eval_tilted_test {b m : ℕ} (hm : 0 < m) (a : Fin (2*b) → ℝ) (g : ℝ)
    (ha : ∀ i, a i ^ 2 = g ^ 2) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodTilted a) test
      (-2 * (b : ℝ) ^ 2 * g ^ 4) := by
  have h (t u v : Fin m) (i j : Fin b) :=
    (eval_block_atom a u v t i j).const_mul ((m : ℝ)⁻¹ ^ 2)
  have hsum := (Evaluates.sum (fun t : Fin m => Evaluates.sum (fun i : Fin b =>
    Evaluates.sum (fun j : Fin b => Evaluates.sum (fun u : Fin m =>
      Evaluates.sum (fun v : Fin m => h t u v i j)))))).const_mul ((m : ℝ)⁻¹)
  apply hsum.congr
  · exact fun x => (expanded_test x).symm
  · simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

theorem eval_tilted_one {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    Evaluates (baseMeasure ρ ι) (prodTilted a) (fun _ => 1) 1 := by
  apply (eval_tilted a (0 : ρ → ι → ℕ)).congr <;> simp [prodMono]

end
end GaussianBlocks
end

section
namespace GaussianBlocks
noncomputable section

def term {b m : ℕ} (t : Fin m) (i j : Fin b) (u v : Fin m) (x : Samples b m) : ℝ :=
  x (rowA u) (left i) * x (rowB v) (right j) * delta x t (left i) * delta x t (right j)

abbrev Keys (b m : ℕ) := Fin m × Fin b × Fin b × Fin m × Fin m
def keyed {b m : ℕ} (p : Keys b m) := term p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem test_keyed {b m : ℕ} (x : Samples b m) :
    test x = (m : ℝ)⁻¹ ^ 3 * ∑ p : Keys b m, keyed p x := by
  rw [expanded_test]
  simp only [Keys, Fintype.sum_prod_type, keyed, term]
  simp_rw [← Finset.mul_sum]
  ring

end
end GaussianBlocks
end

section
open GaussianBlocks GaussianRows MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace GaussianMixture
noncomputable section

theorem eval_average {α I : Type*} [MeasurableSpace α] [Fintype I] [Nonempty I]
    (μ : Measure α) (w : I → α → ℝ) (W f : α → ℝ) (v : ℝ)
    (hw : ∀ x, W x = (∑ z, w z x) / Fintype.card I)
    (he : ∀ z, Evaluates μ (w z) f v) : Evaluates μ W f v := by
  have hx (x : α) : W x * f x =
      ((Fintype.card I : ℝ)⁻¹) * ∑ z, w z x * f x := by
    rw [hw, ← Finset.sum_mul]
    ring
  have hsum := integrable_finsetSum Finset.univ (fun z _ => (he z).integrable)
  constructor
  · simp_rw [hx]
    exact hsum.const_mul _
  · simp_rw [hx]
    rw [integral_const_mul, integral_finsetSum _ (fun z _ => (he z).integrable)]
    simp_rw [fun z => (he z).integral]
    have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hn]

open OMA.S_mo_353354
theorem centered_eq (x : ℝ) : gaussianPDFReal 0 1 x = Real.exp (-x^2/2) / Real.sqrt (2*Real.pi) := by
  simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]

def shift {d : ℕ} (g : ℝ) (z : Signs d) (i : Fin d) := g * sign (z i)
theorem shift_sq {d : ℕ} (g : ℝ) (z : Signs d) (i : Fin d) : shift g z i ^ 2 = g^2 := by
  cases e : z i <;> simp [shift, sign, e]

theorem prodTilted_component {n d : ℕ} (g : ℝ) (z : Signs d) (x : Sample n d) :
    prodTilted (shift g z) x = gaussianDensity x * ∏ r, (1 + g * ∑ i, x r i * sign (z i)) := by
  unfold prodTilted tilted weight gaussianDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  simp only [Pi.zero_apply, centered_eq, shift, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem signed_mixture {n d : ℕ} (g : ℝ) (x : Sample n d) :
    gaussianDensity x * rademacherMean g x =
      (∑ z : Signs d, prodTilted (shift g z) x) / Fintype.card (Signs d) := by
  simp only [prodTilted_component, ← Finset.mul_sum, rademacherMean]
  have hc : Fintype.card (Signs d) = 2 ^ d := by simp [Signs]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem eval_signed_one {n d : ℕ} (g : ℝ) :
    Evaluates (baseMeasure (Fin n) (Fin d)) (fun x => gaussianDensity x * rademacherMean g x)
      (fun _ => 1) 1 :=
  eval_average _ _ _ _ _ (signed_mixture g) (fun z => eval_tilted_one (shift g z))

theorem eval_signed_test {b m : ℕ} (hm : 0 < m) (g : ℝ) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (fun x => gaussianDensity x * rademacherMean g x)
      test (-2 * (b : ℝ)^2 * g^4) :=
  eval_average _ _ _ _ _ (signed_mixture g)
    (fun z => eval_tilted_test hm (shift g z) g (shift_sq g z))

end
end GaussianMixture
end

section
open MeasureTheory GaussianBlocks
open scoped BigOperators
namespace GaussianRows
noncomputable section
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]
abbrev Grid (ρ ι : Type*) := ρ → ι → ℝ

/-- Finite linear combination of monomials involving coordinates in S. -/
def PolyOn (S : Set (ρ × ι)) (f : Grid ρ ι → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (k : J → ρ → ι → ℕ),
    (∀ j r i, (r, i) ∉ S → k j r i = 0) ∧
    (∀ x, f x = ∑ j, c j * prodMono (k j) x)

namespace PolyOn
variable {S U : Set (ρ × ι)} {f g : Grid ρ ι → ℝ}

theorem coord [DecidableEq ρ] [DecidableEq ι] (r : ρ) (i : ι) (h : (r,i) ∈ S) :
    PolyOn S (fun x => x r i) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => atom r i, ?_, ?_⟩
  · intro _ s j hs
    by_cases e : s = r
    · subst s
      have hj : j ≠ i := by rintro rfl; exact hs h
      simp [atom, bump, hj]
    · simp [atom, e]
  · simp

theorem mono (hf : PolyOn S f) (h : S ⊆ U) : PolyOn U f := by
  obtain ⟨J, instJ, c, k, hk, hx⟩ := hf
  exact ⟨J, instJ, c, k, fun j r i hu => hk j r i (fun hs => hu (h hs)), hx⟩

theorem sub (hf : PolyOn S f) (hg : PolyOn S g) : PolyOn S (fun x => f x - g x) := by
  classical
  obtain ⟨J, instJ, c, k, hk, hx⟩ := hf
  obtain ⟨K, instK, d, l, hl, hy⟩ := hg
  refine ⟨J ⊕ K, inferInstance, Sum.elim c (fun j => -d j), Sum.elim k l, ?_, ?_⟩
  · rintro (j|j) r i hs
    · exact hk j r i hs
    · exact hl j r i hs
  · intro x
    change f x - g x = _
    rw [hx, hy, Fintype.sum_sum_type]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]

theorem mul (hf : PolyOn S f) (hg : PolyOn S g) : PolyOn S (fun x => f x * g x) := by
  classical
  obtain ⟨J, instJ, c, k, hk, hx⟩ := hf
  obtain ⟨K, instK, d, l, hl, hy⟩ := hg
  refine ⟨J × K, inferInstance, fun v => c v.1 * d v.2, fun v => k v.1 + l v.2, ?_, ?_⟩
  · rintro ⟨u,v⟩ r i hs
    simp [hk u r i hs, hl v r i hs]
  · intro x
    change f x * g x = _
    rw [hx, hy, sum_times_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => by simp only [prodMono_add]; ring))

def jointMass (a : ι → ℝ) (k : ρ → ι → ℕ) := ∏ r, mass (k r) a
theorem jointMass_split (a : ι → ℝ) (k l : ρ → ι → ℕ)
    (h : ∀ r i, k r i = 0 ∨ l r i = 0) :
    jointMass a (k+l) = jointMass a k * jointMass a l := by
  unfold jointMass mass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases h r i with h | h <;> simp [h]

private theorem expanded_eval {J : Type*} [Fintype J] (a : ι → ℝ)
    (c : J → ℝ) (k : J → ρ → ι → ℕ) (F : Grid ρ ι → ℝ)
    (hx : ∀ x, F x = ∑ j, c j * prodMono (k j) x) :
    Evaluates (baseMeasure ρ ι) (prodWeight a) F (∑ j, c j * jointMass a (k j)) := by
  apply (Evaluates.sum (fun j => (eval_weight a (k j)).const_mul (c j))).congr
  · exact fun x => (hx x).symm
  · rfl

theorem eval_mul_disjoint (a : ι → ℝ) (hf : PolyOn S f) (hg : PolyOn U g) (hSU : Disjoint S U)
    {u v : ℝ} (eu : Evaluates (baseMeasure ρ ι) (prodWeight a) f u)
    (ev : Evaluates (baseMeasure ρ ι) (prodWeight a) g v) :
    Evaluates (baseMeasure ρ ι) (prodWeight a) (fun x => f x * g x) (u*v) := by
  classical
  obtain ⟨J, instJ, c, k, hk, hx⟩ := hf
  obtain ⟨K, instK, d, l, hl, hy⟩ := hg
  have hu := eu.integral.symm.trans (expanded_eval a c k f hx).integral
  have hv := ev.integral.symm.trans (expanded_eval a d l g hy).integral
  have hmass (j : J) (v : K) := jointMass_split a (k j) (l v) (fun r i => by
    by_cases hs : (r,i) ∈ S
    · exact Or.inr (hl v r i (Set.disjoint_left.mp hSU hs))
    · exact Or.inl (hk j r i hs))
  have e (j : J) (v : K) := (eval_weight a (k j + l v)).const_mul (c j * d v)
  apply (Evaluates.sum (fun j : J => Evaluates.sum (fun v : K => e j v))).congr
  · intro x
    rw [hx, hy, sum_times_sum]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun v _ => by simp only [prodMono_add]; ring))
  · rw [hu, hv, sum_times_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    change c j * d v * jointMass a (k j + l v) = _
    rw [hmass]
    ring

end PolyOn
end
end GaussianRows
end

section
open GaussianRows GaussianBlocks MeasureTheory
open scoped BigOperators
namespace GaussianBlocks
noncomputable section

abbrev Position (b m : ℕ) := Fin (4*m) × Fin (2*b)
def region {b m : ℕ} (p : Position b m) : ℕ :=
  if p.1.val < m then 0 else if p.1.val < 2*m then 1 else if p.2.val < b then 2 else 3

abbrev regionSet (b m l : ℕ) : Set (Position b m) := {p | region p = l}

theorem coord_a_poly {b m : ℕ} (u : Fin m) (i : Fin b) :
    PolyOn (regionSet b m 0) (fun x : Samples b m => x (rowA u) (left i)) := by
  apply PolyOn.coord
  change region _ = _
  simp [region, rowA]

theorem coord_b_poly {b m : ℕ} (u : Fin m) (i : Fin b) :
    PolyOn (regionSet b m 1) (fun x : Samples b m => x (rowB u) (right i)) := by
  apply PolyOn.coord
  change region _ = _
  simp [region, rowB, show m + u.val < 2*m by omega]

private lemma region_last {b m : ℕ} (r : Fin (4*m)) (hr : 2*m ≤ r.val) (i : Fin (2*b)) :
    region (r,i) = if i.val < b then 2 else 3 := by
  simp [region, show ¬r.val < m by omega, show ¬r.val < 2*m by omega]

theorem delta_l_poly {b m : ℕ} (t : Fin m) (i : Fin b) :
    PolyOn (regionSet b m 2) (fun x : Samples b m => delta x t (left i)) := by
  apply PolyOn.sub <;> apply PolyOn.coord <;> change region _ = _ <;>
    rw [region_last] <;> first | exact if_pos i.isLt | (simp [rowC, rowD] <;> omega)

theorem delta_r_poly {b m : ℕ} (t : Fin m) (i : Fin b) :
    PolyOn (regionSet b m 3) (fun x : Samples b m => delta x t (right i)) := by
  apply PolyOn.sub <;> apply PolyOn.coord <;> change region _ = _ <;>
    rw [region_last] <;> first | (apply if_neg; simp [right]) | (simp [rowC, rowD] <;> omega)

theorem eval_regions {b m : ℕ} (a : Fin (2*b) → ℝ) {A B L R : Samples b m → ℝ}
    {va vb vl vr : ℝ}
    (hA : PolyOn (regionSet b m 0) A) (hB : PolyOn (regionSet b m 1) B)
    (hL : PolyOn (regionSet b m 2) L) (hR : PolyOn (regionSet b m 3) R)
    (eA : Evaluates (baseMeasure _ _) (prodWeight a) A va)
    (eB : Evaluates (baseMeasure _ _) (prodWeight a) B vb)
    (eL : Evaluates (baseMeasure _ _) (prodWeight a) L vl)
    (eR : Evaluates (baseMeasure _ _) (prodWeight a) R vr) :
    Evaluates (baseMeasure _ _) (prodWeight a) (fun x => (A x * B x) * (L x * R x))
      ((va*vb)*(vl*vr)) := by
  have d (i j : ℕ) (h : i ≠ j) : Disjoint (regionSet b m i) (regionSet b m j) :=
    Set.disjoint_left.mpr (fun _ hi hj => h (hi.symm.trans hj))
  have eAB := PolyOn.eval_mul_disjoint a hA hB (d _ _ (by decide)) eA eB
  have eLR := PolyOn.eval_mul_disjoint a hL hR (d _ _ (by decide)) eL eR
  let ab : Set (Position b m) := {p | region p ≤ 1}
  let lr : Set (Position b m) := {p | 2 ≤ region p}
  have hAB : PolyOn ab (fun x => A x * B x) :=
    (hA.mono (fun _ h => show _ ≤ 1 by rw [show region _ = 0 from h]; decide)).mul
    (hB.mono (fun _ h => show _ ≤ 1 by rw [show region _ = 1 from h]))
  have hLR : PolyOn lr (fun x => L x * R x) :=
    (hL.mono (fun _ h => show 2 ≤ _ by rw [show region _ = 2 from h])).mul
    (hR.mono (fun _ h => show 2 ≤ _ by rw [show region _ = 3 from h]; decide))
  exact PolyOn.eval_mul_disjoint a hAB hLR
    (Set.disjoint_left.mpr (fun p h0 h1 =>
      by have : region p ≤ 1 := h0; have : 2 ≤ region p := h1; omega)) eAB eLR

end
end GaussianBlocks
end

section
open MeasureTheory
open scoped BigOperators
namespace GaussianBlocks
noncomputable section

variable {b m : ℕ}

abbrev QMeasure := GaussianRows.baseMeasure (Fin (4*m)) (Fin (2*b))

def QWeight (a : Fin (2*b) → ℝ) : Samples b m → ℝ := GaussianRows.prodWeight a

lemma eval_coord (a : Fin (2*b) → ℝ) (r s : Fin (4*m)) (i j : Fin (2*b)) :
    GaussianRows.Evaluates (QMeasure (b:=b) (m:=m)) (QWeight a)
      (fun x : Samples b m => x r i * x s j)
      (∏ q : Fin (4*m), GaussianRows.mass ((GaussianRows.atom r i + GaussianRows.atom s j) q) a) := by
  let e : Fin (4*m) → Fin (2*b) → ℕ := GaussianRows.atom r i + GaussianRows.atom s j
  have h := GaussianRows.eval_weight (ρ := Fin (4*m)) (ι := Fin (2*b)) a e
  exact h.congr (fun x => by simp [e, GaussianRows.prodMono_add]) rfl

lemma eval_coord_pair (a : Fin (2*b) → ℝ) (r s : Fin (4*m)) (i j : Fin (2*b)) :
    GaussianRows.Evaluates (QMeasure (b:=b) (m:=m)) (QWeight a)
      (fun x : Samples b m => x r i * x s j)
      (a i * a j + if (r,i) = (s,j) then 1 else 0) := by
  have h := eval_coord (b:=b) (m:=m) a r s i j
  refine h.congr (fun x => rfl) ?_
  let e : Fin (4*m) → Fin (2*b) → ℕ := GaussianRows.atom r i + GaussianRows.atom s j
  change GaussianRows.rowsMass (GaussianRows.mass · a) e = _
  by_cases hrs : r = s
  · subst s
    have he : e = GaussianRows.rowAt r (GaussianRows.bump i + GaussianRows.bump j) := by
      funext q; by_cases hq : q = r <;> simp [e, GaussianRows.atom, GaussianRows.rowAt, hq]
    rw [he, GaussianRows.rowsMass_at (by simp [GaussianRows.mass_zero])]
    simp [GaussianRows.mass_pair]
  · have he : e = GaussianRows.atom r i + GaussianRows.atom s j := rfl
    rw [he, GaussianRows.rowsMass_split (by simp [GaussianRows.mass_zero])]
    · simp [GaussianRows.rowsMass_atom, GaussianRows.mass_bump, hrs, Prod.mk.injEq]
    · intro q
      by_cases hq : q = r
      · subst q
        exact Or.inr (by simp [GaussianRows.atom, hrs])
      · exact Or.inl (by simp [GaussianRows.atom, hq])

lemma eval_delta_pair (a : Fin (2*b) → ℝ) (t s : Fin m) (i j : Fin (2*b)) :
    GaussianRows.Evaluates (QMeasure (b:=b) (m:=m)) (QWeight a)
      (fun x : Samples b m => delta x t i * delta x s j)
      (if (t,i) = (s,j) then 2 else 0) := by
  have hcc := eval_coord_pair (b:=b) (m:=m) a (rowC t) (rowC s) i j
  have hcd := eval_coord_pair (b:=b) (m:=m) a (rowC t) (rowD s) i j
  have hdc := eval_coord_pair (b:=b) (m:=m) a (rowD t) (rowC s) i j
  have hdd := eval_coord_pair (b:=b) (m:=m) a (rowD t) (rowD s) i j
  have h := (hcc.sub hcd).sub (hdc.sub hdd)
  refine h.congr ?_ ?_
  · intro x
    simp only [delta]
    ring
  · have hcc : rowC t = rowC s ↔ t = s := by
      constructor
      · intro h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simpa [rowC] using hv
      · rintro rfl; rfl
    have hdd : rowD t = rowD s ↔ t = s := by
      constructor
      · intro h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simpa [rowD] using hv
      · rintro rfl; rfl
    have hcd : rowC t ≠ rowD s := by
      intro h
      have hv := congrArg Fin.val h
      simp [rowC, rowD] at hv
      omega
    have hdc : rowD t ≠ rowC s := by
      intro h
      have hv := congrArg Fin.val h
      simp [rowC, rowD] at hv
      omega
    simp only [Prod.mk.injEq, hcc, hdd, hcd, hdc]
    by_cases ht : t = s <;> by_cases hi : i = j <;> simp [ht, hi]
    all_goals norm_num

end
end GaussianBlocks
end

section
open GaussianRows MeasureTheory
open scoped BigOperators
namespace GaussianBlocks
noncomputable section

def pairValue {b m : ℕ} (g : ℝ) (p q : Keys b m) : ℝ :=
  if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 then
    4 * (g^2 + if p.2.2.2.1 = q.2.2.2.1 then 1 else 0) *
        (g^2 + if p.2.2.2.2 = q.2.2.2.2 then 1 else 0)
  else 0

lemma pairValue_sum {b m : ℕ} (g : ℝ) (p : Keys b m) :
    (∑ q : Keys b m, pairValue g p q) = 4 * ((m : ℝ)*g^2+1)^2 := by
  obtain ⟨t,i,j,u,v⟩ := p
  have twoSum : (∑ w : Fin m, ∑ y : Fin m,
      4 * (g^2 + if u = w then 1 else 0) * (g^2 + if v = y then 1 else 0)) =
      4 * ((m : ℝ)*g^2+1)^2 := by
    have hs (h : Fin m) : (∑ w : Fin m, (g^2 + if h = w then 1 else 0)) = (m : ℝ)*g^2 + 1 := by
      simp [Finset.sum_add_distrib]
    calc
      _ = 4 * ((∑ w : Fin m, (g^2 + if u = w then 1 else 0)) *
          (∑ y : Fin m, (g^2 + if v = y then 1 else 0))) := by
        rw [sum_times_sum]
        simp only [Finset.mul_sum, mul_assoc]
      _ = _ := by rw [hs, hs]; ring
  simp only [Keys, Fintype.sum_prod_type, pairValue]
  convert twoSum using 1
  simp only [ite_and]
  simp

theorem eval_weight_test_zero {b m : ℕ} (a : Fin (2*b) → ℝ)
    (h : ∀ (t : Fin m) (i j : Fin b) (u v : Fin m),
      Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a) (term t i j u v) 0) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a) test 0 := by
  have hh (k : Keys b m) : Evaluates _ (prodWeight a) (keyed k) 0 := h _ _ _ _ _
  apply ((Evaluates.sum hh).const_mul ((m : ℝ)⁻¹ ^ 3)).congr
  · exact fun x => (test_keyed x).symm
  · simp

theorem eval_weight_test_sq {b m : ℕ} (hm : 0 < m) (a : Fin (2*b) → ℝ) (g : ℝ)
    (h : ∀ p q : Keys b m, Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      (fun x => keyed p x * keyed q x) (pairValue g p q)) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a) (fun x => test x ^ 2)
      (4 / (m : ℝ) * (b : ℝ)^2 * (g^2 + (m : ℝ)⁻¹)^2) := by
  have hs := (Evaluates.sum (fun p : Keys b m => Evaluates.sum (fun q : Keys b m => h p q))).const_mul
    ((m : ℝ)⁻¹ ^ 6)
  apply hs.congr
  · intro x
    rw [test_keyed, mul_pow, pow_two (∑ p : Keys b m, keyed p x), sum_times_sum]
    ring
  · simp only [pairValue_sum, Finset.sum_const, Finset.card_univ, Keys, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

end
end GaussianBlocks
end

section
open MeasureTheory GaussianRows
open scoped BigOperators
namespace GaussianBlocks
noncomputable section

variable {b m : ℕ}

lemma eval_coord_single (a : Fin (2*b) → ℝ) (r : Fin (4*m)) (i : Fin (2*b)) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      (fun x : Samples b m => x r i) (a i) := by
  let e : Fin (4*m) → Fin (2*b) → ℕ := atom r i
  have h := eval_weight (ρ := Fin (4*m)) (ι := Fin (2*b)) a e
  have hh : rowsMass (mass · a) e = a i := by
    rw [show e = atom r i from rfl, rowsMass_atom (by simp [mass_zero])]
    simp [mass_bump]
  exact h.congr (fun x => by simp [e, prodMono_atom]) hh

lemma eval_delta_single (a : Fin (2*b) → ℝ) (t : Fin m) (i : Fin (2*b)) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      (fun x : Samples b m => delta x t i) 0 := by
  have hc := eval_coord_single (b:=b) (m:=m) a (rowC t) i
  have hd := eval_coord_single (b:=b) (m:=m) a (rowD t) i
  have h := hc.sub hd
  exact h.congr (fun x => rfl) (by ring)

lemma eval_weight_term_zero (a : Fin (2*b) → ℝ) (t : Fin m) (i j : Fin b)
    (u v : Fin m) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      (term t i j u v) 0 := by
  have hA := eval_coord_single (b:=b) (m:=m) a (rowA u) (left i)
  have hB := eval_coord_single (b:=b) (m:=m) a (rowB v) (right j)
  have hL := eval_delta_single (b:=b) (m:=m) a t (left i)
  have hR := eval_delta_single (b:=b) (m:=m) a t (right j)
  have h := eval_regions a (coord_a_poly u i) (coord_b_poly v j)
    (delta_l_poly t i) (delta_r_poly t j) hA hB hL hR
  apply h.congr
  · intro x
    simp only [term]
    ring
  · simp


theorem eval_Q_test_zero (a : Fin (2*b) → ℝ) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      test 0 := by
  exact GaussianBlocks.eval_weight_test_zero a (fun t i j u v =>
    eval_weight_term_zero a t i j u v)


theorem eval_weight_one (a : Fin (2*b) → ℝ) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      (fun _ : Samples b m => (1 : ℝ)) 1 := by
  let z : Fin (4*m) → Fin (2*b) → ℕ := 0
  have h := eval_weight (ρ := Fin (4*m)) (ι := Fin (2*b)) a z
  exact h.congr (by intro x; simp [z, prodMono]) (by simp [z, mass])

end
end GaussianBlocks
end

section
open GaussianRows MeasureTheory
open scoped BigOperators
namespace GaussianBlocks
noncomputable section

theorem eval_weight_key_pair {b m : ℕ} (a : Fin (2*b) → ℝ) (g : ℝ) (ha : ∀ i, a i ^2 = g^2)
    (p q : Keys b m) : Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a)
      (fun x => keyed p x * keyed q x) (pairValue g p q) := by
  obtain ⟨t,i,j,u,v⟩ := p
  obtain ⟨s,k,l,w,y⟩ := q
  have A := eval_coord_pair a (rowA u) (rowA w) (left i) (left k)
  have B := eval_coord_pair a (rowB v) (rowB y) (right j) (right l)
  have L := eval_delta_pair a t s (left i) (left k)
  have R := eval_delta_pair a t s (right j) (right l)
  have h := eval_regions a ((coord_a_poly u i).mul (coord_a_poly w k))
    ((coord_b_poly v j).mul (coord_b_poly y l)) ((delta_l_poly t i).mul (delta_l_poly s k))
    ((delta_r_poly t j).mul (delta_r_poly s l)) A B L R
  apply h.congr
  · intro x
    simp only [keyed, term]
    ring
  · have hil : left i = left k ↔ i = k := by
      constructor
      · exact fun h => Fin.ext (congrArg (fun f : Fin (2*b) => f.val) h)
      · rintro rfl; rfl
    have hjr : right j = right l ↔ j = l := by
      constructor
      · intro h
        apply Fin.ext
        simpa [right] using congrArg Fin.val h
      · rintro rfl; rfl
    have hur : rowA u = rowA w ↔ u = w := by
      constructor
      · exact fun h => Fin.ext (congrArg (fun f : Fin (4*m) => f.val) h)
      · rintro rfl; rfl
    have hvr : rowB v = rowB y ↔ v = y := by
      constructor
      · intro h
        apply Fin.ext
        simpa [rowB] using congrArg Fin.val h
      · rintro rfl; rfl
    simp only [Prod.mk.injEq, hil, hjr, hur, hvr, pairValue]
    by_cases ht : t = s <;> by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [ht, hi, hj, ← sq, ha]
    all_goals ring

theorem eval_weight_test_second {b m : ℕ} (hm : 0 < m) (a : Fin (2*b) → ℝ) (g : ℝ)
    (ha : ∀ i, a i ^ 2 = g^2) :
    Evaluates (baseMeasure (Fin (4*m)) (Fin (2*b))) (prodWeight a) (fun x => test x ^ 2)
      (4 / (m : ℝ) * (b : ℝ)^2 * (g^2 + (m : ℝ)⁻¹)^2) :=
  eval_weight_test_sq hm a g (eval_weight_key_pair a g ha)

end
end GaussianBlocks
end

section
open GaussianBlocks GaussianRows GaussianMixture
open OMA.S_mo_353354 MeasureTheory
open scoped BigOperators
namespace GaussianRoot
noncomputable section

def ratio {n d : ℕ} (g : ℝ) (X : Sample n d) : ℝ :=
  Real.exp (-((n:ℝ)*g^2*d/2)) * ∏ i, Real.cosh (g * ∑ j, X j i)

theorem ratio_pos {n d : ℕ} (g : ℝ) (X : Sample n d) : 0 < ratio g X :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos (fun _ _ => Real.cosh_pos _))

theorem base_nonneg {n d : ℕ} (X : Sample n d) : 0 ≤ gaussianDensity X := by
  unfold gaussianDensity
  exact Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

theorem phi_ratio {n d : ℕ} (g : ℝ) :
    phi g d n = -1 + ∫ x : Sample n d, gaussianDensity x * (rademacherMean g x)^2 /
      ratio g x ∂baseMeasure (Fin n) (Fin d) := by
  unfold phi baseMeasure
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold ratio
  simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end
end GaussianRoot
end

section
open MeasureTheory GaussianRows GaussianMixture
open scoped BigOperators
namespace GaussianRows.PolyOn
noncomputable section
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] {S : Set (ρ × ι)}
variable {f g : Grid ρ ι → ℝ}

theorem const (c : ℝ) : PolyOn S (fun _ => c) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => 0, ?_, ?_⟩ <;> simp [prodMono]

theorem add (hf : PolyOn S f) (hg : PolyOn S g) : PolyOn S (fun x => f x + g x) := by
  have t := hf.sub ((const (-1)).mul hg)
  simpa using t

theorem finSum {J : Type*} (s : Finset J) (fs : J → Grid ρ ι → ℝ)
    (hf : ∀ j, PolyOn S (fs j)) : PolyOn S (fun x => ∑ j ∈ s, fs j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S:=S) 0)
  | insert j s hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih

theorem finProd {J : Type*} (s : Finset J) (fs : J → Grid ρ ι → ℝ)
    (hf : ∀ j, PolyOn S (fs j)) : PolyOn S (fun x => ∏ j ∈ s, fs j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S:=S) 1)
  | insert j s hj ih => simpa [Finset.prod_insert hj] using (hf j).mul ih

theorem weighted_integrable (hf : PolyOn S f) (a : ι → ℝ) :
    Integrable (fun x => prodWeight a x * f x) (baseMeasure ρ ι) := by
  obtain ⟨J, instJ, c, k, _, hx⟩ := hf
  have ev := Evaluates.sum (fun j => (eval_weight a (k j)).const_mul (c j))
  exact (ev.congr (fun x => (hx x).symm) rfl).integrable
end
end GaussianRows.PolyOn

namespace GaussianRoot
noncomputable section
open OMA.S_mo_353354
theorem signed_poly {n d : ℕ} (g : ℝ) :
    PolyOn Set.univ (rademacherMean (n:=n) (d:=d) g) := by
  let S : Set (Fin n × Fin d) := Set.univ
  have h (z : Signs d) (r : Fin n) : PolyOn S
      (fun x : Sample n d => 1 + g * ∑ i, x r i * sign (z i)) :=
    (PolyOn.const 1).add ((PolyOn.const g).mul (PolyOn.finSum _ _ (fun i =>
      (PolyOn.coord r i (Set.mem_univ _)).mul (PolyOn.const (sign (z i))))))
  have hp (z : Signs d) := PolyOn.finProd Finset.univ _ (h z)
  have hs := (PolyOn.finSum Finset.univ _ hp).mul (PolyOn.const ((2:ℝ)^d)⁻¹)
  change PolyOn S (fun x : Sample n d => _ / (2:ℝ)^d)
  simpa only [div_eq_mul_inv] using hs

theorem integrable_numerator {n d : ℕ} (g : ℝ) :
    Integrable (fun x : Sample n d => gaussianDensity x * (rademacherMean g x)^2 /
      ratio g x) (baseMeasure (Fin n) (Fin d)) := by
  let c : ℝ := Real.exp (-((n:ℝ)*g^2*d/2))
  have hc : 0 < c := Real.exp_pos _
  have hp := ((signed_poly (n:=n) (d:=d) g).mul (signed_poly g)).weighted_integrable (0 : Fin d → ℝ)
  have hbase : Integrable (fun x : Sample n d => gaussianDensity x * (rademacherMean g x)^2)
      (baseMeasure (Fin n) (Fin d)) := by
    simpa only [prodWeight, weight, Pi.zero_apply, centered_eq, gaussianDensity, sq] using hp
  apply (hbase.const_mul c⁻¹).mono'
  · apply Measurable.aestronglyMeasurable
    unfold gaussianDensity rademacherMean ratio
    fun_prop
  · filter_upwards [] with x
    have hpos := mul_nonneg (base_nonneg x) (sq_nonneg (rademacherMean g x))
    have hcq : c ≤ ratio g x := by
      change c ≤ c * _
      apply le_mul_of_one_le_right hc.le
      exact Finset.one_le_prod (fun _ _ => Real.one_le_cosh _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos (ratio_pos g x).le)]
    calc
      _ ≤ (gaussianDensity x * rademacherMean g x^2) / c :=
        div_le_div_of_nonneg_left hpos hc hcq
      _ = _ := by ring
end
end GaussianRoot
end

section
open MeasureTheory
open scoped BigOperators
namespace OMA.MO353354.Variational
/-- Expanding a product of hyperbolic cosines gives the uniform average over signs. -/
lemma cosh_product_sign_average {d : ℕ} (g : ℝ) (s : Fin d → ℝ) :
    (∏ i, Real.cosh (g * s i)) =
      (∑ z : OMA.S_mo_353354.Signs d, ∏ i, Real.exp (g * OMA.S_mo_353354.sign (z i) * s i)) /
        (2 : ℝ) ^ d := by
  classical
  have hprod : (∏ i : Fin d, (Real.exp (g * s i) + Real.exp (-(g * s i)))) =
      ∑ z : OMA.S_mo_353354.Signs d,
        ∏ i, Real.exp (g * OMA.S_mo_353354.sign (z i) * s i) := by
    simpa [OMA.S_mo_353354.Signs, OMA.S_mo_353354.sign, mul_comm, mul_left_comm, mul_assoc] using
      (Fintype.prod_sum (f := fun i (b : Bool) =>
        Real.exp (if b then g * s i else -(g * s i))))
  simp_rw [Real.cosh_eq, div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, hprod]
  simp

/-- Completing the square identifies a shifted standard Gaussian density with its
likelihood ratio times the centered density. -/
lemma gaussian_shift_ratio (g z x : ℝ) (hz : z ^ 2 = 1) :
    ProbabilityTheory.gaussianPDFReal (g * z) 1 x =
      ProbabilityTheory.gaussianPDFReal 0 1 x * Real.exp (g * z * x - g ^ 2 / 2) := by
  simp only [ProbabilityTheory.gaussianPDFReal]
  norm_num only [NNReal.coe_one]
  have he : -(x - g * z) ^ 2 / 2 = -x ^ 2 / 2 + (g * z * x - g ^ 2 / 2) := by
    nlinarith [hz]
  rw [he, Real.exp_add]
  ring_nf

/-- The coordinate-product density under one fixed sign vector is the baseline density
multiplied by its likelihood ratio. -/
lemma product_shifted_gaussian {d : ℕ} (g : ℝ) (z : OMA.S_mo_353354.Signs d)
    (x : Fin d → ℝ) :
    (∏ i, ProbabilityTheory.gaussianPDFReal (g * OMA.S_mo_353354.sign (z i)) (1 : NNReal) (x i)) =
      (∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (x i)) *
        Real.exp (∑ i, (g * OMA.S_mo_353354.sign (z i) * x i - g ^ 2 / 2)) := by
  classical
  have hcoord : ∀ i, ProbabilityTheory.gaussianPDFReal (g * OMA.S_mo_353354.sign (z i)) (1 : NNReal) (x i) =
      ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (x i) *
        Real.exp (g * OMA.S_mo_353354.sign (z i) * x i - g ^ 2 / 2) := by
    intro i
    have hz : OMA.S_mo_353354.sign (z i) ^ 2 = 1 := by
      cases z i <;> norm_num [OMA.S_mo_353354.sign]
    exact gaussian_shift_ratio g (OMA.S_mo_353354.sign (z i)) (x i) hz
  simp_rw [hcoord]
  calc
    (∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (x i) *
        Real.exp (g * OMA.S_mo_353354.sign (z i) * x i - g ^ 2 / 2)) =
        (∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (x i)) *
          (∏ i, Real.exp (g * OMA.S_mo_353354.sign (z i) * x i - g ^ 2 / 2)) := by
            simpa using (Finset.prod_mul_distrib (s := Finset.univ)
              (f := fun i => ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (x i))
              (g := fun i => Real.exp (g * OMA.S_mo_353354.sign (z i) * x i - g ^ 2 / 2)))
    _ = (∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (x i)) *
          Real.exp (∑ i, (g * OMA.S_mo_353354.sign (z i) * x i - g ^ 2 / 2)) := by
            rw [← Real.exp_sum]


/-- Pulling a common exponential factor through a finite product. -/
lemma prod_mul_exp {ι : Type*} [Fintype ι] (a e : ι → ℝ) :
    (∏ i, a i * Real.exp (e i)) = (∏ i, a i) * Real.exp (∑ i, e i) := by
  calc
    (∏ i, a i * Real.exp (e i)) = (∏ i, a i) * (∏ i, Real.exp (e i)) := by
      simpa using (Finset.prod_mul_distrib (s := Finset.univ) (f := a) (g := fun i => Real.exp (e i)))
    _ = (∏ i, a i) * Real.exp (∑ i, e i) := by rw [← Real.exp_sum]

/-- A product of shifted standard densities factors into the centered product and a likelihood
ratio. -/
lemma product_shifted_rows {n d : ℕ} (g : ℝ) (z : OMA.S_mo_353354.Signs d)
    (X : OMA.S_mo_353354.Sample n d) :
    GaussianRows.prodWeight (GaussianMixture.shift g z) X =
      GaussianRows.prodWeight (fun _ => 0) X *
        Real.exp (∑ j, ∑ i,
          (g * OMA.S_mo_353354.sign (z i) * X j i - g ^ 2 / 2)) := by
  classical
  unfold GaussianRows.prodWeight GaussianRows.weight
  calc
    (∏ j, ∏ i, ProbabilityTheory.gaussianPDFReal
        (GaussianMixture.shift g z i) (1 : NNReal) (X j i)) =
      ∏ j, ((∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (X j i)) *
        Real.exp (∑ i, (g * OMA.S_mo_353354.sign (z i) * X j i - g ^ 2 / 2))) := by
          apply Finset.prod_congr rfl
          intro j hj
          simpa [GaussianMixture.shift] using product_shifted_gaussian g z (X j)
    _ = (∏ j, ∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (X j i)) *
        Real.exp (∑ j, ∑ i, (g * OMA.S_mo_353354.sign (z i) * X j i - g ^ 2 / 2)) := by
          exact prod_mul_exp (fun j => ∏ i, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) (X j i))
            (fun j => ∑ i, (g * OMA.S_mo_353354.sign (z i) * X j i - g ^ 2 / 2))

/-- The row and coordinate sums in the likelihood ratio regroup into the cosh arguments. -/
lemma exponent_rearrange {n d : ℕ} (g : ℝ) (z : OMA.S_mo_353354.Signs d)
    (X : OMA.S_mo_353354.Sample n d) :
    (∑ j, ∑ i, (g * OMA.S_mo_353354.sign (z i) * X j i - g ^ 2 / 2)) =
      -((n : ℝ) * g ^ 2 * d / 2) +
        ∑ i, (g * OMA.S_mo_353354.sign (z i) * ∑ j, X j i) := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j, (g * OMA.S_mo_353354.sign (z i) * X j i - g ^ 2 / 2)) =
        ∑ i, (g * OMA.S_mo_353354.sign (z i) * (∑ j, X j i) - (n : ℝ) * g ^ 2 / 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      norm_num
      ring
    _ = (∑ i, g * OMA.S_mo_353354.sign (z i) * (∑ j, X j i)) -
        ∑ i, ((n : ℝ) * g ^ 2 / 2) := by rw [Finset.sum_sub_distrib]
    _ = _ := by simp; ring

/-- Gaussian likelihood-ratio mixture is exactly the registered hyperbolic-cosine density.
The terms on the right are products of the per-coordinate N(g zᵢ,1) densities. -/
theorem gaussian_cosh_mixture {n d : ℕ} (g : ℝ) (X : OMA.S_mo_353354.Sample n d) :
    OMA.S_mo_353354.gaussianDensity X *
        (Real.exp (-((n : ℝ) * g ^ 2 * d / 2)) *
          ∏ i, Real.cosh (g * ∑ j, X j i)) =
      (∑ z : OMA.S_mo_353354.Signs d,
        GaussianRows.prodWeight (GaussianMixture.shift g z) X) /
          Fintype.card (OMA.S_mo_353354.Signs d) := by
  classical
  have hbase : OMA.S_mo_353354.gaussianDensity X = GaussianRows.prodWeight (fun _ => 0) X := by
    unfold OMA.S_mo_353354.gaussianDensity GaussianRows.prodWeight GaussianRows.weight
    simp_rw [GaussianMixture.centered_eq]
  have hterm (z : OMA.S_mo_353354.Signs d) :
      GaussianRows.prodWeight (GaussianMixture.shift g z) X =
        OMA.S_mo_353354.gaussianDensity X *
          Real.exp (-((n : ℝ) * g ^ 2 * d / 2) +
            ∑ i, (g * OMA.S_mo_353354.sign (z i) * ∑ j, X j i)) := by
    rw [product_shifted_rows, hbase, exponent_rearrange]
  have hcard : Fintype.card (OMA.S_mo_353354.Signs d) = 2 ^ d := by simp [OMA.S_mo_353354.Signs]
  rw [cosh_product_sign_average]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hterm, Real.exp_add, Real.exp_sum]
  simp_rw [← Finset.mul_sum]
  ring




end OMA.MO353354.Variational
end

section
open GaussianRows GaussianBlocks GaussianMixture OMA.S_mo_353354 MeasureTheory
open scoped BigOperators
namespace GaussianRoot
noncomputable section

theorem lower_from_moments {b m : ℕ} (hm : 0 < m) (g c : ℝ) :
    4*c*(b:ℝ)^2*g^4 - c^2*(4/(m:ℝ)*(b:ℝ)^2*(g^2+(m:ℝ)⁻¹)^2) ≤
      phi g (2*b) (4*m) := by
  let μ := baseMeasure (Fin (4*m)) (Fin (2*b))
  let F (x : Samples b m) := 1 - c * test x
  let P (x : Samples b m) := gaussianDensity x * rademacherMean g x
  let Q (x : Samples b m) := gaussianDensity x * ratio g x
  have mix (x : Samples b m) : Q x =
      (∑ z : Signs (2*b), prodWeight (shift g z) x) / Fintype.card (Signs (2*b)) :=
    OMA.MO353354.Variational.gaussian_cosh_mixture g x
  have p1 := eval_signed_one (n:=4*m) (d:=2*b) g
  have pt := eval_signed_test (b:=b) hm g
  have q1 := eval_average μ _ Q _ _ mix (fun z => eval_weight_one (m:=m) (shift g z))
  have qt := eval_average μ _ Q _ _ mix (fun z =>
    eval_weight_test_zero (m:=m) (shift g z) (eval_weight_term_zero (shift g z)))
  have qt2 := eval_average μ _ Q _ _ mix (fun z =>
    eval_weight_test_second (b:=b) hm (shift g z) g (shift_sq g z))
  have pF : Evaluates μ P F (1-c*(-2*(b:ℝ)^2*g^4)) := p1.sub (pt.const_mul c)
  have qF : Evaluates μ Q (fun x => F x^2)
      (1+c^2*(4/(m:ℝ)*(b:ℝ)^2*(g^2+(m:ℝ)⁻¹)^2)) := by
    apply ((q1.sub (qt.const_mul (2*c))).add (qt2.const_mul (c^2))).congr
    · intro x; dsimp [F]; ring
    · ring
  have hle (x : Samples b m) : 2*(P x*F x) - Q x*F x^2 ≤
      gaussianDensity x * (rademacherMean g x)^2 / ratio g x := by
    apply (le_div_iff₀ (ratio_pos g x)).2
    unfold P Q
    nlinarith [mul_nonneg (base_nonneg x) (sq_nonneg (rademacherMean g x - ratio g x * F x))]
  have hI := integral_mono ((pF.integrable.const_mul 2).sub qF.integrable)
    (integrable_numerator g) hle
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (pF.integrable.const_mul 2) qF.integrable, integral_const_mul,
    pF.integral, qF.integral] at hI
  rw [phi_ratio]
  dsimp [μ] at hI
  linarith

/-- The expectation diverges along the integer family d=2s², n=4s⁵, γ=1/s². -/
theorem divergence_family (s : ℕ) (hs : 1 ≤ s) :
    (s:ℝ) / 4 ≤ phi (1/(s:ℝ)^2) (2*s^2) (4*s^5) := by
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hn : 0 < s^5 := pow_pos hs _
  have h := lower_from_moments (b:=s^2) hn (1/(s:ℝ)^2) ((s:ℝ)^5/8)
  push_cast at h
  have he :
      4 * ((s:ℝ)^5/8) * ((s:ℝ)^2)^2 * (1/(s:ℝ)^2)^4 -
        ((s:ℝ)^5/8)^2 * (4/(s:ℝ)^5 * ((s:ℝ)^2)^2 * ((1/(s:ℝ)^2)^2 + ((s:ℝ)^5)⁻¹)^2)
      = (s:ℝ)/2 - ((s:ℝ)+1)^2/(16*s) := by
    field_simp
    ring
  rw [he] at h
  apply le_trans _ h
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hsR) (show 0 ≤ 3*(s:ℝ)+1 by positivity)]

theorem fixed_quarter (b : ℕ) (hb : 2 ≤ b) :
    (1/4 : ℝ) ≤ phi (1/(b:ℝ)) (2*b) (4*b^2) := by
  have hb' : 0 < b := by omega
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
  have h := lower_from_moments (b:=b) (pow_pos hb' 2) (1/(b:ℝ)) ((b:ℝ)^2/8)
  push_cast at h
  convert h using 1
  field_simp
  ring

theorem unbounded_at_small_parameter (M δ : ℝ) (hδ : 0 < δ) (D : ℕ) :
    ∃ (d n : ℕ) (g : ℝ), D ≤ d ∧ 0 < n ∧ 0 < g ∧ g ≤ 1 ∧ g^2*d ≤ 1 ∧
      (n:ℝ)*g^4*d < δ ∧ M < phi g d n := by
  obtain ⟨s, hs⟩ := exists_nat_gt (max (max (4*M) (8/δ)) (max (D:ℝ) 2))
  have hM : 4*M < s := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs
  have hS : 8/δ < s := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs
  have hD : (D:ℝ) < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
  have h2 : (2:ℝ) < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
  have hnat : 2 < s := by exact_mod_cast h2
  have hn : 0 < s := by omega
  have hr : (0:ℝ) < s := by linarith
  have hd : D < s := by exact_mod_cast hD
  refine ⟨2*s^2,4*s^5,1/(s:ℝ)^2, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.zero_le ((s-1)^2)]
  · apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith
  · push_cast
    field_simp
    nlinarith
  · have he : ((4*s^5 : ℕ):ℝ) * (1/(s:ℝ)^2)^4 * (2*s^2 : ℕ) = 8/(s:ℝ) := by
      push_cast
      field_simp
      norm_num
    rw [he]
    exact (div_lt_iff₀ hr).2 (by linarith [(div_lt_iff₀ hδ).1 hS])
  · exact (show M < (s:ℝ)/4 by linarith).trans_le (divergence_family s (by omega))

end
end GaussianRoot
end

open OMA.S_mo_353354

namespace GaussianRoot
noncomputable section

/-- Optimized lower bound obtained by maximizing the moment inequality in `c`. -/
theorem optimized_lower {b m : ℕ} (hm : 0 < m) (g : ℝ) :
    (m:ℝ) * (b:ℝ)^2 * g^8 / (g^2 + (m:ℝ)⁻¹)^2 ≤
      phi g (2*b) (4*m) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
  have hq : 0 < g^2 + (m:ℝ)⁻¹ := by positivity
  have hqne : g^2 + (m:ℝ)⁻¹ ≠ 0 := ne_of_gt hq
  let c : ℝ := (m:ℝ) * g^4 / (2 * (g^2 + (m:ℝ)⁻¹)^2)
  have h := lower_from_moments (b:=b) hm g c
  have he :
      4*c*(b:ℝ)^2*g^4 -
        c^2*(4/(m:ℝ)*(b:ℝ)^2*(g^2+(m:ℝ)⁻¹)^2) =
        (m:ℝ)*(b:ℝ)^2*g^8/(g^2+(m:ℝ)⁻¹)^2 := by
    dsimp [c]
    field_simp [hmne, hqne]
    ring
  rw [he] at h
  exact h

/-- Along n = d = 4m and d γ² = c, the expectation grows at least linearly in m. -/
theorem balanced_lower {m : ℕ} (hm : 0 < m) {g c : ℝ} (hc : 0 < c)
    (hscale : g^2 = c/(4*(m:ℝ))) :
    (m:ℝ)*c^4/(4*(c+4)^2) ≤ phi g (4*m) (4*m) := by
  have h := optimized_lower (b := 2*m) hm g
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : (c/(4*(m:ℝ)) + (m:ℝ)⁻¹) ≠ 0 := by positivity
  rw [show 2*(2*m)=4*m by omega, show g^8=(g^2)^4 by ring, hscale] at h
  push_cast at h
  convert h using 1
  field_simp
  ring

/-- Every fixed scale c in (0,1] has arbitrarily large expectations with n = d and d γ² = c. -/
theorem unbounded_on_balanced_level
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (M : ℝ) (D : ℕ) :
    ∃ (d : ℕ) (g : ℝ), D ≤ d ∧ 0 < d ∧ 0 < g ∧ g ≤ 1 ∧
      (d:ℝ)*g^2 = c ∧ (d:ℝ)*g^4*d = c^2 ∧ M < phi g d d := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (D:ℝ) 1) (M*(4*(c+4)^2)/c^4))
  have hmD : (D:ℝ) < m := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm
  have hm1 : (1:ℝ) < m := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm
  have hM := (le_max_right _ _).trans_lt hm
  have hmn : 0 < m := by exact_mod_cast (zero_lt_one.trans hm1)
  have hmDn : D < m := by exact_mod_cast hmD
  let g := Real.sqrt (c/(4*(m:ℝ)))
  have hg : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hg2 : g^2 = c/(4*(m:ℝ)) := Real.sq_sqrt (by positivity)
  have hscale : (4*(m:ℝ))*g^2 = c := by rw [hg2]; field_simp
  refine ⟨4*m, g, by omega, by positivity, hg, ?_, ?_, ?_, ?_⟩
  · have hle : c/(4*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  · push_cast
    exact hscale
  · push_cast
    rw [← hscale]
    ring
  · apply lt_of_lt_of_le _ (balanced_lower hmn hc hg2)
    apply (lt_div_iff₀ (by positivity)).2
    exact (div_lt_iff₀ (by positivity : 0 < c^4)).mp hM

/-- An explicit diagonal family with both scale parameters tending to zero. -/
theorem balanced_vanishing_scale
    (s : ℕ) (hs : 1 ≤ s) :
    (s:ℝ) ≤ phi (1/(s:ℝ)^3) (4*s^5) (4*s^5) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0:ℝ) < s := by linarith
  have hscale : (1/(s:ℝ)^3)^2 = (4/(s:ℝ))/(4*((s^5:ℕ):ℝ)) := by
    push_cast
    field_simp
  apply le_trans _ (balanced_lower (m:=s^5) (pow_pos hs 5) (by positivity) hscale)
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ (s:ℝ) by positivity)]

/-- The parameters for the equal-row, equal-column family of the preceding theorem. -/
theorem balanced_vanishing_parameters (s : ℕ) (hs : 1 ≤ s) :
    ((4*s^5 : ℕ):ℝ) * (1/(s:ℝ)^3)^2 = 4/(s:ℝ) ∧
    ((4*s^5 : ℕ):ℝ) * (1/(s:ℝ)^3)^4 * ((4*s^5 : ℕ):ℝ) = 16/(s:ℝ)^2 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  push_cast
  constructor
  · field_simp
  · field_simp
    ring

end
end GaussianRoot

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353354.main) := by
  intro h
  obtain ⟨δ, hδ, D, hD⟩ := h 1 zero_lt_one
  let c := min 1 (δ/2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos hδ)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hsmall : c^2 < δ :=
    calc
      c^2 ≤ c := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
      _ ≤ δ/2 := min_le_right _ _
      _ < δ := half_lt_self hδ
  obtain ⟨d,g,hd,hdpos,hg,hg1,hscale,hprod,hlarge⟩ :=
    GaussianRoot.unbounded_on_balanced_level hc hc1 1 D
  have hbound := hD d d g hd hdpos hg hg1 (by linarith only [hscale, hc1])
    (hprod.trans_lt hsmall)
  exact (not_lt_of_ge (hlarge.le.trans (le_abs_self _))) hbound
