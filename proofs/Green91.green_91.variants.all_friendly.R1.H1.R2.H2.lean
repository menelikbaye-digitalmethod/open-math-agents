import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2
import Mathlib

/-! If `dᵥ` counts the edits at vertex `v`, then `log (∑ v, 2 ^ dᵥ) - log n`
approximates `log 2` times the maximum count with an error at most `log n`.
Minimizing over a graph event gives a distance whose increase from an edge flip
is bounded by the normalized weights of its two endpoints at a minimizer.
Vertex symmetry controls the mean absolute flip differences and Boolean-cube
smoothing gives variance `o(n)`. -/

namespace OMA.Green91VertexEdits

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

noncomputable section

local instance (priority := 10000) (α : Type) : DecidableEq (Option α) := Classical.decEq _
local instance (priority := 10000) : DecidableEq PEmpty := Classical.decEq _

private abbrev Cube (ι : Type) := ι → Bool

private def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] private theorem sign_true : sign true = 1 := by simp [sign]
@[simp] private theorem sign_false : sign false = -1 := by simp [sign]

private def toggle {ι : Type} (i : ι) (x : Cube ι) : Cube ι :=
  Function.update x i (!x i)

private theorem toggle_involutive {ι : Type} (i : ι) :
    Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [toggle]
  · simp [toggle, h]

private def toggleEquiv {ι : Type} (i : ι) : Equiv.Perm (Cube ι) :=
  (toggle_involutive i).toPerm _

private def diff {ι : Type} (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :=
  f x - f (toggle i x)

private def kernel {ι : Type} [Fintype ι] (r : ℝ) (x y : Cube ι) :=
  ∏ i, (1 + r * sign (x i) * sign (y i))

private def noise {ι : Type} [Fintype ι] (r : ℝ) (f : Cube ι → ℝ) (x : Cube ι) :=
  𝔼 y, kernel r x y * f y

private theorem avg_congr {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x = g x) : (𝔼 x, f x) = 𝔼 x, g x :=
  expect_congr rfl fun x _ ↦ h x

private theorem avg_pi {ι : Type} [Fintype ι] (f : ι → Bool → ℝ) :
    (𝔼 x : Cube ι, ∏ i, f i (x i)) = ∏ i, 𝔼 b, f i b := by
  simp only [Finset.expect, NNRat.smul_def, card_univ, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, NNRat.cast_inv,
    Finset.prod_mul_distrib, Finset.prod_const]
  rw [← Fintype.prod_sum]
  simp [inv_pow]

private theorem avg_bool (f : Bool → ℝ) :
    (𝔼 b, f b) = (f true + f false) / 2 := by
  simp [Finset.expect, NNRat.smul_def, div_eq_mul_inv, mul_comm, add_mul]

private theorem kernel_mass {ι : Type} [Fintype ι] (r : ℝ) (x : Cube ι) :
    (𝔼 y, kernel r x y) = 1 := by
  simp only [kernel]
  rw [avg_pi (fun i b ↦ 1 + r * sign (x i) * sign b)]
  apply Finset.prod_eq_one
  intro i _
  rw [avg_bool]
  simp only [sign_true, sign_false]
  ring

private theorem kernel_symm {ι : Type} [Fintype ι] (r : ℝ) (x y : Cube ι) :
    kernel r x y = kernel r y x := by
  unfold kernel
  congr 1
  funext i
  ring

private theorem kernel_comp {ι : Type} [Fintype ι] (r s : ℝ) (x z : Cube ι) :
    (𝔼 y, kernel r x y * kernel s y z) = kernel (r * s) x z := by
  simp only [kernel, ← Finset.prod_mul_distrib]
  rw [avg_pi (fun i b ↦ (1 + r * sign (x i) * sign b) * (1 + s * sign b * sign (z i)))]
  simp only [avg_bool]
  apply Finset.prod_congr rfl
  intro i _
  simp only [sign_true, sign_false]
  ring

private theorem noise_comp {ι : Type} [Fintype ι] (r s : ℝ) (f : Cube ι → ℝ) :
    noise r (noise s f) = noise (r * s) f := by
  funext x
  unfold noise
  simp_rw [mul_expect, ← mul_assoc]
  rw [expect_comm]
  simp_rw [← expect_mul, kernel_comp]

private theorem noise_adj {ι : Type} [Fintype ι] (r : ℝ) (f g : Cube ι → ℝ) :
    (𝔼 x, f x * noise r g x) = 𝔼 x, noise r f x * g x := by
  unfold noise
  simp_rw [mul_expect, expect_mul]
  rw [expect_comm]
  apply avg_congr
  intro x
  apply avg_congr
  intro y
  rw [kernel_symm r x y]
  ring

private theorem kernel_toggle {ι : Type} [Fintype ι] (r : ℝ) (i : ι) (x y : Cube ι) :
    kernel r (toggle i x) y = kernel r x (toggle i y) := by
  unfold kernel
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    cases hx : x i <;> cases hy : y i <;> simp [toggle, sign, hx, hy]
  · simp [toggle, h]

private theorem noise_diff {ι : Type} [Fintype ι] (r : ℝ) (f : Cube ι → ℝ) (i : ι) :
    noise r (diff f i) = diff (noise r f) i := by
  funext x
  unfold noise diff
  simp only [mul_sub, expect_sub_distrib, kernel_toggle]
  congr 1
  apply Fintype.expect_equiv (toggleEquiv i)
  intro y
  change _ = kernel r x (toggle i (toggle i y)) * f (toggle i y)
  rw [toggle_involutive]

private def cons {ι : Type} (b : Bool) (x : Cube ι) : Cube (Option ι) :=
  fun i ↦ i.elim b x

private theorem avg_cons {ι : Type} [Fintype ι] (f : Cube (Option ι) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Cube ι, (f (cons true x) + f (cons false x)) / 2 := by
  let e : Cube (Option ι) ≃ Bool × Cube ι := Equiv.piOptionEquivProd
  rw [Fintype.expect_equiv e f (fun p ↦ f (cons p.1 p.2)) (by intro x; congr 1; funext i; cases i <;> rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product' univ univ (fun b x ↦ f (cons b x)),
    expect_comm]
  simp only [avg_bool]

private def evenPart {ι : Type} (f : Cube (Option ι) → ℝ) (x : Cube ι) :=
  (f (cons true x) + f (cons false x)) / 2

private def oddPart {ι : Type} (f : Cube (Option ι) → ℝ) (x : Cube ι) :=
  (f (cons true x) - f (cons false x)) / 2

private theorem noise_cons {ι : Type} [Fintype ι] (r : ℝ) (f : Cube (Option ι) → ℝ)
    (b : Bool) (x : Cube ι) :
    noise r f (cons b x) =
      noise r (evenPart f) x + r * sign b * noise r (oddPart f) x := by
  have hh := avg_cons (fun y ↦ kernel r (cons b x) y * f y)
  calc
    noise r f (cons b x) = 𝔼 y, (kernel r (cons b x) (cons true y) * f (cons true y) +
        kernel r (cons b x) (cons false y) * f (cons false y)) / 2 := hh
    _ = _ := by
      unfold noise
      rw [mul_expect, ← expect_add_distrib]
      apply avg_congr
      intro y
      simp only [kernel, Fintype.prod_option, cons, Option.elim_none, Option.elim_some,
        evenPart, oddPart, sign_true, sign_false]
      ring

private theorem noise_equiv {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (r : ℝ) (f : Cube κ → ℝ) (x : Cube ι) :
    noise r (fun y ↦ f (y ∘ e.symm)) x = noise r f (x ∘ e.symm) := by
  unfold noise
  apply Fintype.expect_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) e)
  intro y
  change kernel r x y * f (y ∘ e.symm) =
    kernel r (x ∘ e.symm) (y ∘ e.symm) * f (y ∘ e.symm)
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp

private theorem avg_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : Cube κ → ℝ) :
    (𝔼 x : Cube ι, f (x ∘ e.symm)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) e) _ _ fun _ ↦ rfl

private theorem noise_empty (r : ℝ) (f : Cube PEmpty → ℝ) (x : Cube PEmpty) :
    noise r f x = f x := by
  simp [noise, kernel]
  exact congrArg f (Subsingleton.elim _ _)

private theorem avg_square_cons {ι : Type} [Fintype ι] (f : Cube (Option ι) → ℝ) :
    (𝔼 x, f x ^ 2) = (𝔼 x, evenPart f x ^ 2) + (𝔼 x, oddPart f x ^ 2) := by
  rw [avg_cons (fun x ↦ f x ^ 2), ← expect_add_distrib]
  apply avg_congr
  intro x
  unfold evenPart oddPart
  ring

private theorem noise_square_cons {ι : Type} [Fintype ι] (r : ℝ) (f : Cube (Option ι) → ℝ) :
    (𝔼 x, noise r f x ^ 2) =
      (𝔼 x, noise r (evenPart f) x ^ 2) + r ^ 2 * (𝔼 x, noise r (oddPart f) x ^ 2) := by
  rw [avg_cons (fun x ↦ noise r f x ^ 2), mul_expect, ← expect_add_distrib]
  apply avg_congr
  intro x
  simp only [noise_cons]
  simp only [sign_true, sign_false]
  ring

/-- The two-point `L²` to `L⁴` estimate tensorizes over the cube. -/
private theorem noise_four {ι : Type} [Fintype ι] (f : Cube ι → ℝ) :
    (𝔼 x, noise (1 / 2) f x ^ 4) ≤ (𝔼 x, f x ^ 2) ^ 2 := by
  revert f
  refine Fintype.induction_empty_option
    (P := fun ι [_] ↦ ∀ f : Cube ι → ℝ, (𝔼 x, noise (1 / 2) f x ^ 4) ≤ (𝔼 x, f x ^ 2) ^ 2)
    ?_ ?_ ?_ ι
  · intro α β _ e ih f
    let : Fintype α := Fintype.ofEquiv β e.symm
    specialize ih (fun x ↦ f (x ∘ e.symm))
    simp_rw [noise_equiv] at ih
    rwa [avg_reindex e (fun x ↦ noise (1 / 2) f x ^ 4),
      avg_reindex e (fun x ↦ f x ^ 2)] at ih
  · intro f
    simp [noise_empty]
    rw [← pow_mul]
  · intro α _ ih f
    let a := evenPart f
    let b := oddPart f
    let A := noise (1 / 2) a
    let B := noise (1 / 2) b
    have hab := expect_mul_sq_le_sq_mul_sq univ (fun x ↦ A x ^ 2) (fun x ↦ B x ^ 2)
    have hA := ih a
    have hB := ih b
    change (𝔼 x, A x ^ 4) ≤ (𝔼 x, a x ^ 2)^2 at hA
    change (𝔼 x, B x ^ 4) ≤ (𝔼 x, b x ^ 2)^2 at hB
    have hBn : 0 ≤ 𝔼 x, B x ^ 4 := expect_nonneg fun _ _ ↦ by positivity
    have ha : 0 ≤ 𝔼 x, a x ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ 𝔼 x, b x ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
    have hc : (𝔼 x, A x ^ 2 * B x ^ 2) ≤ (𝔼 x, a x ^ 2) * (𝔼 x, b x ^ 2) := by
      have hab' : (𝔼 x, A x ^ 2 * B x ^ 2)^2 ≤
          (𝔼 x, A x ^ 4) * (𝔼 x, B x ^ 4) := by simpa only [← pow_mul] using hab
      have hh := hab'.trans (mul_le_mul hA hB hBn (sq_nonneg _))
      have hk : (𝔼 x, A x ^ 2 * B x ^ 2)^2 ≤ ((𝔼 x, a x ^ 2) * (𝔼 x, b x ^ 2))^2 := by
        simpa [mul_pow] using hh
      exact le_of_sq_le_sq hk (mul_nonneg ha hb)
    rw [avg_square_cons f, avg_cons (fun x ↦ noise (1 / 2) f x ^ 4)]
    have he (x : Cube α) :
        (noise (1 / 2) f (cons true x) ^ 4 + noise (1 / 2) f (cons false x) ^ 4) / 2 =
          A x ^ 4 + (3 / 2) * (A x ^ 2 * B x ^ 2) + (1 / 16) * B x ^ 4 := by
      simp only [noise_cons]
      change ( (A x + (1 / 2) * sign true * B x)^4 +
        (A x + (1 / 2) * sign false * B x)^4) / 2 = _
      simp only [sign_true, sign_false]
      ring
    simp_rw [he, expect_add_distrib, ← mul_expect]
    change _ ≤ ((𝔼 x, a x ^ 2) + (𝔼 x, b x ^ 2))^2
    nlinarith [mul_nonneg ha hb, sq_nonneg (𝔼 x, b x ^ 2)]

private theorem toggle_cons_some {ι : Type} (i : ι) (b : Bool) (x : Cube ι) :
    toggle (some i) (cons b x) = cons b (toggle i x) := by
  funext j
  cases j <;> simp [toggle, cons, Function.update_apply]

private theorem toggle_cons_none {ι : Type} (b : Bool) (x : Cube ι) :
    toggle none (cons b x) = cons (!b) x := by
  funext j
  cases j <;> simp [toggle, cons]

private theorem diff_square_cons {ι : Type} [Fintype ι] (f : Cube (Option ι) → ℝ) :
    (∑ i, 𝔼 x, diff f i x ^ 2) =
      (∑ i, 𝔼 x, diff (evenPart f) i x ^ 2) +
      (∑ i, 𝔼 x, diff (oddPart f) i x ^ 2) + 4 * (𝔼 x, oddPart f x ^ 2) := by
  rw [Fintype.sum_option]
  have h0 : (𝔼 x, diff f none x ^ 2) = 4 * (𝔼 x, oddPart f x ^ 2) := by
    rw [avg_cons (fun x ↦ diff f none x ^ 2), mul_expect]
    apply avg_congr
    intro x
    simp only [diff, toggle_cons_none, oddPart, Bool.not_true, Bool.not_false]
    ring
  have hs (i : ι) : (𝔼 x, diff f (some i) x ^ 2) =
      (𝔼 x, diff (evenPart f) i x ^ 2) + (𝔼 x, diff (oddPart f) i x ^ 2) := by
    rw [avg_cons (fun x ↦ diff f (some i) x ^ 2), ← expect_add_distrib]
    apply avg_congr
    intro x
    simp only [diff, toggle_cons_some, evenPart, oddPart]
    ring
  simp_rw [h0, hs, sum_add_distrib]
  ring

private theorem toggle_reindex {ι κ : Type} (e : ι ≃ κ) (i : ι) (x : Cube ι) :
    toggle i x ∘ e.symm = toggle (e i) (x ∘ e.symm) := by
  funext j
  simp [toggle, Function.update_apply, Equiv.symm_apply_eq]

/-- Smoothing removes at most `(1 - r²) / 4` times the sum of squared flip differences. -/
private theorem noise_loss {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (f : Cube ι → ℝ) :
    (𝔼 x, f x ^ 2) - (𝔼 x, noise r f x ^ 2) ≤
      ((1 - r ^ 2) / 4) * ∑ i, 𝔼 x, diff f i x ^ 2 := by
  revert f
  refine Fintype.induction_empty_option
    (P := fun ι [_] ↦ ∀ f : Cube ι → ℝ,
      (𝔼 x, f x ^ 2) - (𝔼 x, noise r f x ^ 2) ≤ ((1 - r ^ 2) / 4) * ∑ i, 𝔼 x, diff f i x ^ 2)
    ?_ ?_ ?_ ι
  · intro α β _ e ih f
    let : Fintype α := Fintype.ofEquiv β e.symm
    specialize ih (fun x ↦ f (x ∘ e.symm))
    simp_rw [noise_equiv] at ih
    rw [avg_reindex e (fun x ↦ f x ^ 2),
      avg_reindex e (fun x ↦ noise r f x ^ 2)] at ih
    have he (i : α) (x : Cube α) :
        diff (fun z ↦ f (z ∘ e.symm)) i x = diff f (e i) (x ∘ e.symm) := by
      simp [diff, toggle_reindex]
    simp_rw [he] at ih
    have hh (i : α) : (𝔼 x : Cube α, diff f (e i) (x ∘ e.symm) ^ 2) =
        𝔼 x, diff f (e i) x ^ 2 := avg_reindex e (fun x ↦ diff f (e i) x ^ 2)
    simp_rw [hh] at ih
    rwa [Fintype.sum_equiv e _ (fun i ↦ 𝔼 x, diff f i x ^ 2) (fun _ ↦ rfl)] at ih
  · intro f
    simp [noise_empty]
  · intro α _ ih f
    rw [avg_square_cons f, noise_square_cons r f, diff_square_cons f]
    let a := evenPart f
    let b := oddPart f
    have ha := ih a
    have hb := ih b
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have he : 0 ≤ ((1 - r ^ 2) / 4) * ∑ i, 𝔼 x, diff b i x ^ 2 :=
      mul_nonneg (by linarith) (sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _)
    have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg r)
    have hc := mul_le_of_le_one_left he hr2
    change (𝔼 x, a x ^ 2) + (𝔼 x, b x ^ 2) -
      ((𝔼 x, noise r a x ^ 2) + r ^ 2 * (𝔼 x, noise r b x ^ 2)) ≤
      ((1 - r ^ 2) / 4) * ((∑ i, 𝔼 x, diff a i x ^ 2) +
        (∑ i, 𝔼 x, diff b i x ^ 2) + 4 * (𝔼 x, b x ^ 2))
    linarith only [ha, hb', hc]

private def sqMean {ι : Type} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  𝔼 x, f x ^ 2

private theorem sqMean_nonneg {ι : Type} [Fintype ι] (f : Cube ι → ℝ) :
    0 ≤ sqMean f :=
  expect_nonneg fun _ _ ↦ sq_nonneg _

private def influence {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (i : ι) : ℝ :=
  𝔼 x, |diff f i x|

private theorem noise_zero {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    noise 0 f x = 𝔼 y, f y := by
  simp [noise, kernel]

private theorem mean_noise {ι : Type} [Fintype ι] (r : ℝ) (f : Cube ι → ℝ) :
    (𝔼 x, noise r f x) = 𝔼 x, f x := by
  have hn : noise r (fun _ : Cube ι ↦ 1) = fun _ ↦ 1 := by
    funext x
    unfold noise
    simp only [mul_one]
    exact kernel_mass r x
  simpa only [one_mul, mul_one, hn] using noise_adj r (fun _ ↦ 1) f

private theorem sqMean_noise {ι : Type} [Fintype ι] (r : ℝ) (f : Cube ι → ℝ) :
    sqMean (noise r f) = 𝔼 x, f x * noise (r * r) f x := by
  rw [← noise_comp, noise_adj]
  simp only [sqMean, pow_two]

private theorem sqMean_half_le {ι : Type} [Fintype ι] (f : Cube ι → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    sqMean (noise (1 / 2) f) ≤ (𝔼 x, |f x|) * Real.sqrt (𝔼 x, |f x|) := by
  let A := 𝔼 x, |f x|
  let B := sqMean (noise (1 / 2) f)
  let g := noise (1 / 2) (noise (1 / 2) f)
  let C := 𝔼 x, |f x| * g x ^ 2
  have hA : 0 ≤ A := expect_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := sqMean_nonneg _
  have hBg : B = 𝔼 x, f x * g x := by
    simp only [B, g, sqMean_noise, noise_comp]
  have hs : B ^ 2 ≤ A * C := by
    have he := expect_mul_sq_le_sq_mul_sq univ (fun x ↦ Real.sqrt |f x|)
      (fun x ↦ Real.sqrt |f x| * |g x|)
    have he' : (𝔼 x, |f x * g x|)^2 ≤ A * C := by
      simpa only [A, C, abs_mul, ← mul_assoc, ← pow_two, mul_pow,
        Real.sq_sqrt (abs_nonneg _), sq_abs] using he
    have hb := Finset.abs_expect_le univ (fun x ↦ f x * g x)
    rw [← hBg, abs_of_nonneg hB] at hb
    exact (pow_le_pow_left₀ hB hb 2).trans he'
  have hf₂ : (𝔼 x, |f x| ^ 2) ≤ A := by
    apply expect_le_expect
    intro x _
    have hh := mul_le_mul_of_nonneg_left (hf x) (abs_nonneg (f x))
    simpa [pow_two] using hh
  have hgg : (𝔼 x, g x ^ 4) ≤ B ^ 2 := noise_four (noise (1 / 2) f)
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun x ↦ |f x|) (fun x ↦ g x ^ 2)
  have hc' : C ^ 2 ≤ A * B ^ 2 := by
    simp only [← pow_mul] at hc
    have hn : 0 ≤ 𝔼 x, g x ^ 4 := expect_nonneg fun x _ ↦ by
      have hfour : g x ^ 4 = (g x ^ 2)^2 := by ring
      rw [hfour]
      exact sq_nonneg _
    exact hc.trans (mul_le_mul hf₂ hgg hn hA)
  have hb' : C ≤ Real.sqrt A * B := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
    simpa only [mul_pow, Real.sq_sqrt hA] using hc'
  change B ≤ A * Real.sqrt A
  rcases hB.eq_or_lt with h | h
  · rw [← h]
    positivity
  · have hh := hs.trans (mul_le_mul_of_nonneg_left hb' hA)
    apply le_of_mul_le_mul_right _ h
    simpa only [pow_two, mul_assoc] using hh

private theorem sqMean_r_le {ι : Type} [Fintype ι] (r : ℝ) (f : Cube ι → ℝ) :
    sqMean (noise r f) ^ 2 ≤ sqMean f * sqMean (noise (r * r) f) := by
  rw [sqMean_noise]
  exact expect_mul_sq_le_sq_mul_sq univ f _

private theorem sqMean_centered_le {ι : Type} [Fintype ι] (f : Cube ι → ℝ)
    (hf : (𝔼 x, f x) = 0) : sqMean f ≤ (1 / 4) * ∑ i, sqMean (diff f i) := by
  have h := noise_loss (r := 0) le_rfl zero_le_one f
  simpa [sqMean, noise_zero, hf] using h

private theorem sqMean_diff_le {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (i : ι)
    (hf : ∀ x, |diff f i x| ≤ 1) : sqMean (diff f i) ≤ influence f i := by
  apply expect_le_expect
  intro x _
  simpa only [sqMean, pow_two, abs_mul_abs_self, mul_one] using
    mul_le_mul_of_nonneg_left (hf x) (abs_nonneg (diff f i x))

private theorem sqMean_half_centered_le {ι : Type} [Fintype ι] (f : Cube ι → ℝ)
    (hf : (𝔼 x, f x) = 0) (hunit : ∀ i x, |diff f i x| ≤ 1)
    {b : ℝ} (hb : ∀ i, influence f i ≤ b) :
    sqMean (noise (1 / 2) f) ≤ (1 / 4) * ((∑ i, influence f i) * Real.sqrt b) := by
  refine (sqMean_centered_le _ ((mean_noise _ f).trans hf)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← noise_diff]
  exact (sqMean_half_le _ (hunit i)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb i))
      (expect_nonneg fun _ _ ↦ abs_nonneg _))

private def smoothingRadius : ℕ → ℝ
  | 0 => 1/2
  | k + 1 => Real.sqrt (smoothingRadius k)

private theorem smoothingRadius_bounds (k : ℕ) :
    1/2 ≤ smoothingRadius k ∧ smoothingRadius k ≤ 1 := by
  induction k with
  | zero => norm_num [smoothingRadius]
  | succ k ih =>
    have h := Real.sq_sqrt (show 0 ≤ smoothingRadius k by linarith [ih.1])
    have hn := Real.sqrt_nonneg (smoothingRadius k)
    constructor
    · change 1/2 ≤ Real.sqrt (smoothingRadius k)
      by_contra! hh
      nlinarith [ih.1]
    · change Real.sqrt (smoothingRadius k) ≤ 1
      by_contra! hh
      nlinarith [ih.2]

private theorem smoothingRadius_gap (k : ℕ) :
    1 - smoothingRadius k ≤ (2 / 3 : ℝ)^k / 2 := by
  induction k with
  | zero => norm_num [smoothingRadius]
  | succ k ih =>
    have hs := smoothingRadius_bounds (k + 1)
    have h := Real.sq_sqrt (show 0 ≤ smoothingRadius k by linarith [(smoothingRadius_bounds k).1])
    change (smoothingRadius (k + 1))^2 = smoothingRadius k at h
    have hk := mul_nonneg (show 0 ≤ 1 - smoothingRadius (k + 1) by linarith [hs.2])
      (show 0 ≤ smoothingRadius (k + 1) - 1/2 by linarith [hs.1])
    rw [pow_succ]
    nlinarith only [ih, h, hk]

private theorem cube_concentration {ι : ℕ → Type} [∀ m, Fintype (ι m)]
    (f : ∀ m, Cube (ι m) → ℝ)
    (hcenter : ∀ᶠ m in atTop, (𝔼 x, f m x) = 0)
    (hunit : ∀ᶠ m in atTop, ∀ i x, |diff (f m) i x| ≤ 1)
    (hsum : ∀ᶠ m in atTop, ∑ i, influence (f m) i ≤ 4 * (m : ℝ))
    (hsmall : ∀ᶠ m in atTop, ∀ i, influence (f m) i ≤ 8 / (m : ℝ)) :
    Tendsto (fun m ↦ sqMean (f m) / (m : ℝ)) atTop (𝓝 0) := by
  have hgrad : ∀ᶠ m in atTop, (∑ i, sqMean (diff (f m) i)) ≤ 4 * (m : ℝ) := by
    filter_upwards [hunit, hsum] with m hu hs
    exact (Finset.sum_le_sum fun i _ ↦ sqMean_diff_le _ i (hu i)).trans hs
  have hglobal : ∀ᶠ m in atTop, sqMean (f m) ≤ (m : ℝ) := by
    filter_upwards [hcenter, hgrad] with m hc hg
    linarith [sqMean_centered_le (f m) hc]
  have hsmooth (k : ℕ) :
      Tendsto (fun m ↦ sqMean (noise (smoothingRadius k) (f m)) / (m : ℝ)) atTop (𝓝 0) := by
    induction k with
    | zero =>
      have hz : Tendsto (fun m : ℕ ↦ Real.sqrt (8 / (m : ℝ))) atTop (𝓝 0) := by
        have h : Tendsto (fun m : ℕ ↦ (8 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using h.sqrt
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
      · exact Eventually.of_forall fun m ↦ div_nonneg (sqMean_nonneg _) (Nat.cast_nonneg _)
      · filter_upwards [hcenter, hunit, hsum, hsmall, eventually_ge_atTop (1 : ℕ)] with m
          hc hu hs hi hm
        have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
        apply (div_le_iff₀ hp).2
        have hb := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (8 / (m : ℝ)))
        change sqMean (noise (1 / 2) (f m)) ≤ _
        linarith [sqMean_half_centered_le (f m) hc hu hi]
    | succ k ih =>
      have h := ih.sqrt
      rw [Real.sqrt_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
      · exact Eventually.of_forall fun m ↦ div_nonneg (sqMean_nonneg _) (Nat.cast_nonneg _)
      · filter_upwards [hglobal, eventually_ge_atTop (1 : ℕ)] with m hg hm
        have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
        have hk : smoothingRadius (k + 1) * smoothingRadius (k + 1) = smoothingRadius k := by
          rw [← pow_two]
          exact Real.sq_sqrt (by linarith [(smoothingRadius_bounds k).1])
        have hsq := sqMean_r_le (smoothingRadius (k + 1)) (f m)
        rw [hk] at hsq
        have hh := hsq.trans (mul_le_mul_of_nonneg_right hg (sqMean_nonneg _))
        apply (le_abs_self _).trans
        apply Real.abs_le_sqrt
        rw [div_pow]
        refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
        field_simp
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall fun m ↦ hl.trans_le
      (div_nonneg (sqMean_nonneg _) (Nat.cast_nonneg _))
  · intro ε hε
    have hz : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hz).2 (ε / 2) (by positivity)).exists
    have hr := smoothingRadius_bounds k
    have hz' := (tendsto_order.1 (hsmooth k)).2 (ε / 2) (by positivity)
    filter_upwards [hz', hgrad, eventually_ge_atTop (1 : ℕ)] with m hm hg hmp
    have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hmp)
    have hcoef : 0 ≤ (1 - (smoothingRadius k)^2)/4 := by nlinarith [hr.1, hr.2]
    have hgap := smoothingRadius_gap k
    have hgap' : 1 - (smoothingRadius k)^2 ≤ (2 / 3 : ℝ)^k := by
      nlinarith only [hgap, sq_nonneg (1 - smoothingRadius k)]
    have hl := noise_loss (r := smoothingRadius k) (by linarith [hr.1]) hr.2 (f m)
    have hbb := hl.trans (mul_le_mul_of_nonneg_left hg hcoef)
    have hdiv : sqMean (f m) / (m : ℝ) ≤
        sqMean (noise (smoothingRadius k) (f m)) / (m : ℝ) +
          (1 - (smoothingRadius k)^2) := by
      apply (div_le_iff₀ hp).2
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      change sqMean (f m) - sqMean (noise (smoothingRadius k) (f m)) ≤ _ at hbb
      exact (sub_le_iff_le_add.mp hbb).trans_eq (by ring)
    exact hdiv.trans_lt (by linarith)

section Graphs

open Green91
open scoped Sym2

private abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

local instance (priority := 10000) (n : ℕ) : DecidableEq (Edge n) := Classical.decEq _

private def pair {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨s(u, v), fun hd ↦ h (Sym2.mk_isDiag_iff.mp hd)⟩

private theorem other_pair {n : ℕ} {u : Fin n} {e : Edge n} (h : u ∈ e.1) :
    ∃ hn : u ≠ (Sym2.Mem.other h), pair u (Sym2.Mem.other h) hn = e := by
  have he := Sym2.other_spec h
  have hn : u ≠ (Sym2.Mem.other h) := by
    intro heq
    exact e.property (he ▸ Sym2.mk_isDiag_iff.mpr heq)
  exact ⟨hn, Subtype.ext he⟩

-- The edge-coordinate equivalence and the uniform graph law use the counting
-- argument from proofs/Green91.green_91.lean and
-- proofs/Green91.green_91.variants.all_friendly.R1.H2.lean.
private def edgeCube (n : ℕ) : SimpleGraph (Fin n) ≃ Cube (Edge n) where
  toFun G e := decide (e.1 ∈ G.edgeSet)
  invFun x := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = true}
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, huv⟩, _⟩
      exact huv
    · intro huv
      exact ⟨⟨Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj huv), huv⟩, G.ne_of_adj huv⟩
  right_inv x := by
    funext ⟨e, he⟩
    have hnd : e ∉ (Sym2.diagSet : Set (Sym2 (Fin n))) := he
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      hnd, not_false_eq_true, and_true]
    cases hf : x ⟨e, he⟩ <;> simp [he, hf]

private theorem decode_adj {n : ℕ} (x : Cube (Edge n)) {u v : Fin n} (h : u ≠ v) :
    ((edgeCube n).symm x).Adj u v ↔ x (pair u v h) = true := by
  change SimpleGraph.Adj (SimpleGraph.fromEdgeSet _) u v ↔ _
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hx⟩, _⟩ ↦ hx, fun hx ↦ ⟨⟨(pair u v h).2, hx⟩, h⟩⟩

private theorem card_edges (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  have h := @Sym2.card_diagSet_compl (Fin n) _ _
  rw [Fintype.card_fin] at h
  exact h

private def graphDensity (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  𝔼 x : Cube (Edge n), if P ((edgeCube n).symm x) then (1 : ℝ) else 0

private theorem uniform_prob (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ENNReal.ofReal (graphDensity n P) := by
  unfold graphDensity
  let μ := SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
  let : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G ↦ by
    have h : ({G} : Set (SimpleGraph (Fin n))) = SimpleGraph.Adj ⁻¹' {G.Adj} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ SimpleGraph.ext h⟩
    rw [h]
    exact SimpleGraph.measurable_adj (measurableSet_singleton _)⟩
  have hsingle (G : SimpleGraph (Fin n)) : μ {G} = (2⁻¹ : ENNReal) ^ (n.choose 2) := by
    rw [SimpleGraph.binomialRandom_singleton]
    have hp : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2⁻¹ : NNReal) :=
      NNReal.eq (by show (1 / 2 : ℝ) = ((2⁻¹ : NNReal) : ℝ); push_cast; norm_num)
    have hq : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (2⁻¹ : NNReal) :=
      NNReal.eq (by show (1 - 1 / 2 : ℝ) = ((2⁻¹ : NNReal) : ℝ); push_cast; norm_num)
    rw [hp, hq, ENNReal.coe_inv two_ne_zero, ← pow_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hh := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at hh
      simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using hh
    rw [Nat.add_sub_of_le hle]
    norm_num
  have hset : {G | P G} = ((univ.filter P : Finset (SimpleGraph (Fin n))) : Set _) := by
    ext G
    simp
  change μ {G | P G} = _
  rw [hset, ← sum_measure_singleton]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
  have he : (𝔼 x : Cube (Edge n), if P ((edgeCube n).symm x) then (1 : ℝ) else 0) =
      𝔼 G : SimpleGraph (Fin n), if P G then (1 : ℝ) else 0 :=
    (Fintype.expect_equiv (edgeCube n) _ _ (by simp)).symm
  have hc : Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
    rw [Fintype.card_congr (edgeCube n), Fintype.card_fun, Fintype.card_bool, card_edges]
  rw [he, Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, hc, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private def row {n : ℕ} (x y : Cube (Edge n)) (v : Fin n) : ℕ :=
  (univ.filter fun e : Edge n ↦ v ∈ e.1 ∧ x e ≠ y e).card

private theorem row_eq {n : ℕ} (x y : Cube (Edge n)) (v : Fin n) :
    row x y v =
      (univ.filter fun w ↦ ¬ (((edgeCube n).symm x).Adj v w ↔
        ((edgeCube n).symm y).Adj v w)).card := by
  have hadj {w : Fin n} (h : v ≠ w) :
      (¬ (((edgeCube n).symm x).Adj v w ↔ ((edgeCube n).symm y).Adj v w)) ↔
        x (pair v w h) ≠ y (pair v w h) := by
    rw [decode_adj x h, decode_adj y h]
    cases x (pair v w h) <;> cases y (pair v w h) <;> simp
  symm
  unfold row
  have hn : ∀ w ∈ (univ.filter fun w ↦ ¬ (((edgeCube n).symm x).Adj v w ↔
    ((edgeCube n).symm y).Adj v w)), v ≠ w := by
    intro w hw h
    subst w
    simp at hw
  refine Finset.card_bij (fun w hw ↦ pair v w (hn w hw)) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, Sym2.mem_mk_left _ _,
      (hadj (hn w hw)).mp ((mem_filter.mp hw).2)⟩
  · intro w hw z hz he
    have hh := congrArg Subtype.val he
    simpa [pair, Sym2.mk_eq_mk_iff, hn w hw, hn z hz] using hh
  · intro e he
    have hv := (mem_filter.mp he).2.1
    obtain ⟨h, hh⟩ := other_pair hv
    have hxy : x (pair v (Sym2.Mem.other hv) h) ≠ y (pair v (Sym2.Mem.other hv) h) := by
      rw [hh]
      exact (mem_filter.mp he).2.2
    exact ⟨Sym2.Mem.other hv, mem_filter.mpr ⟨mem_univ _, (hadj h).mpr hxy⟩, hh⟩

private theorem card_star_le {n : ℕ} (v : Fin n) :
    (univ.filter fun e : Edge n ↦ v ∈ e.1).card ≤ n := by
  suffices (univ.filter fun e : Edge n ↦ v ∈ e.1).card ≤ (univ : Finset (Fin n)).card by
    simpa only [card_univ, Fintype.card_fin] using this
  refine Finset.card_le_card_of_injOn (fun e : Edge n ↦
    if h : v ∈ e.1 then (Sym2.Mem.other h) else v) (fun _ _ ↦ mem_univ _) ?_
  intro e he f hf h
  have hve := (mem_filter.mp he).2
  have hvf := (mem_filter.mp hf).2
  simp only [dif_pos hve, dif_pos hvf] at h
  obtain ⟨hne, he'⟩ := other_pair hve
  obtain ⟨hnf, hf'⟩ := other_pair hvf
  apply Subtype.ext
  rw [← he', ← hf']
  change s(v, (Sym2.Mem.other hve)) = s(v, (Sym2.Mem.other hvf))
  rw [h]

private theorem row_toggle_le {n : ℕ} (x y : Cube (Edge n)) (v : Fin n) (e : Edge n) :
    row (toggle e x) y v ≤ row x y v + if v ∈ e.1 then 1 else 0 := by
  unfold row
  by_cases hv : v ∈ e.1
  · rw [if_pos hv]
    refine (card_le_card (t := insert e (univ.filter fun d : Edge n ↦
      v ∈ d.1 ∧ x d ≠ y d)) ?_).trans (card_insert_le _ _)
    intro d hd
    by_cases h : d = e
    · simp [h]
    · have hmem := (mem_filter.mp hd).2
      have hxy : toggle e x d = x d := Function.update_of_ne h _ _
      rw [hxy] at hmem
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hmem⟩)
  · rw [if_neg hv, add_zero]
    apply card_le_card
    intro d hd
    have h : d ≠ e := fun he ↦ hv (he ▸ (mem_filter.mp hd).2.1)
    have hmem := (mem_filter.mp hd).2
    have hxy : toggle e x d = x d := Function.update_of_ne h _ _
    rw [hxy] at hmem
    exact mem_filter.mpr ⟨mem_univ _, hmem⟩

private def edgePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun e := ⟨e.1.map σ, fun h ↦ e.2 ((Sym2.isDiag_map σ.injective).mp h)⟩
  invFun e := ⟨e.1.map σ.symm, fun h ↦ e.2 ((Sym2.isDiag_map σ.symm.injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    change (e.1.map σ).map σ.symm = e.1
    obtain ⟨u, v, h⟩ := Sym2.exists.mp (show ∃ a : Sym2 (Fin n), a = e.1 from ⟨_, rfl⟩)
    rw [← h]
    simp
  right_inv e := by
    apply Subtype.ext
    change (e.1.map σ.symm).map σ = e.1
    obtain ⟨u, v, h⟩ := Sym2.exists.mp (show ∃ a : Sym2 (Fin n), a = e.1 from ⟨_, rfl⟩)
    rw [← h]
    simp

private def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n)) : Cube (Edge n) :=
  x ∘ (edgePerm σ).symm

private theorem relabel_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n)) :
    relabel σ.symm (relabel σ x) = x := by
  funext e
  change x ((edgePerm σ).symm (edgePerm σ e)) = x e
  simp

private theorem incident_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) (e : Edge n) :
    σ v ∈ (edgePerm σ e).1 ↔ v ∈ e.1 := by
  change σ v ∈ e.1.map σ ↔ _
  simp [Sym2.mem_map]

private theorem row_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Cube (Edge n))
    (v : Fin n) : row (relabel σ x) (relabel σ y) (σ v) = row x y v := by
  symm
  unfold row
  apply Finset.card_bijective (edgePerm σ) (edgePerm σ).bijective
  intro e
  rw [mem_filter, mem_filter, incident_relabel]
  simp [relabel]

private theorem edge_transitive {n : ℕ} (e f : Edge n) : ∃ σ, edgePerm σ e = f := by
  obtain ⟨u, v, he⟩ := Sym2.exists.mp (show ∃ a : Sym2 (Fin n), a = e.1 from ⟨_, rfl⟩)
  obtain ⟨w, z, hf⟩ := Sym2.exists.mp (show ∃ a : Sym2 (Fin n), a = f.1 from ⟨_, rfl⟩)
  have huv : u ≠ v := fun h ↦ e.2 (he ▸ Sym2.mk_isDiag_iff.mpr h)
  have hwz : w ≠ z := fun h ↦ f.2 (hf ▸ Sym2.mk_isDiag_iff.mpr h)
  let a := fun b : Bool ↦ if b then u else v
  let b := fun b : Bool ↦ if b then w else z
  have ha : Function.Injective a := by
    intro i j
    cases i <;> cases j <;> simp [a, huv, huv.symm]
  have hb : Function.Injective b := by
    intro i j
    cases i <;> cases j <;> simp [b, hwz, hwz.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  refine ⟨σ, Subtype.ext ?_⟩
  change e.1.map σ = f.1
  rw [← he, ← hf, Sym2.map_mk]
  have h1 : σ u = w := by simpa [a, b] using hσ true
  have h2 : σ v = z := by simpa [a, b] using hσ false
  rw [h1, h2]

private theorem decode_adj_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n))
    (v w : Fin n) :
    ((edgeCube n).symm (relabel σ x)).Adj (σ v) (σ w) ↔
      ((edgeCube n).symm x).Adj v w := by
  by_cases h : v = w
  · subst w
    simp
  · rw [decode_adj _ (σ.injective.ne h), decode_adj _ h]
    have he : edgePerm σ (pair v w h) = pair (σ v) (σ w) (σ.injective.ne h) := rfl
    simp [relabel, ← he]

private theorem friendliness_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n))
    (s : Finset (Fin n)) (v : Fin n) :
    friendliness ((edgeCube n).symm (relabel σ x)) (s.map σ.toEmbedding) (σ v) =
      friendliness ((edgeCube n).symm x) s v := by
  unfold friendliness
  congr 1 <;> (
    apply congrArg (fun k : ℕ ↦ (k : ℤ))
    symm
    apply Finset.card_bijective σ σ.bijective
    intro w
    simp [decode_adj_relabel])

private def weights {n : ℕ} (x y : Cube (Edge n)) : ℝ :=
  ∑ v : Fin n, (2 : ℝ) ^ row x y v

private def cost {n : ℕ} (x y : Cube (Edge n)) : ℝ :=
  Real.log (weights x y) - Real.log n

private def incidentWeight {n : ℕ} (x y : Cube (Edge n)) (e : Edge n) : ℝ :=
  ∑ v : Fin n, if v ∈ e.1 then (2 : ℝ) ^ row x y v else 0

private theorem le_weights {n : ℕ} (x y : Cube (Edge n)) :
    (n : ℝ) ≤ weights x y := by
  calc
    (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ one_le_pow₀ (by norm_num)

private theorem weights_pos {n : ℕ} (hn : 0 < n) (x y : Cube (Edge n)) :
    0 < weights x y := by
  exact (Nat.cast_pos.mpr hn).trans_le (le_weights x y)

private theorem cost_nonneg {n : ℕ} (hn : 0 < n) (x y : Cube (Edge n)) : 0 ≤ cost x y :=
  sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hn) (le_weights x y))

private theorem cost_self {n : ℕ} (x : Cube (Edge n)) : cost x x = 0 := by
  simp [cost, weights, row]

private theorem row_le_cost {n : ℕ} (x y : Cube (Edge n)) (v : Fin n) :
    (row x y v : ℝ) * Real.log 2 ≤ cost x y + Real.log n := by
  have hh : (2 : ℝ) ^ row x y v ≤ weights x y :=
    single_le_sum (f := fun w : Fin n ↦ (2 : ℝ) ^ row x y w)
      (fun _ _ ↦ by positivity) (mem_univ v)
  have he := Real.log_le_log (by positivity : 0 < (2 : ℝ)^row x y v) hh
  rw [Real.log_pow] at he
  simpa only [cost, sub_add_cancel] using he

private theorem incidentWeight_bounds {n : ℕ} (x y : Cube (Edge n)) (e : Edge n) :
    0 ≤ incidentWeight x y e ∧ incidentWeight x y e ≤ weights x y := by
  constructor
  · exact sum_nonneg fun v _ ↦ by split <;> positivity
  · exact sum_le_sum fun v _ ↦ by
      split
      · exact le_rfl
      · positivity

/-- Only the weights at the endpoints can increase when an edge is flipped. -/
private theorem cost_toggle {n : ℕ} (hn : 0 < n) (x y : Cube (Edge n)) (e : Edge n) :
    cost (toggle e x) y - cost x y ≤ incidentWeight x y e / weights x y := by
  have h := weights_pos hn x y
  have h' := weights_pos hn (toggle e x) y
  have hb : weights (toggle e x) y ≤ weights x y + incidentWeight x y e := by
    unfold weights incidentWeight
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hr := row_toggle_le x y v e
    by_cases hv : v ∈ e.1
    · simp only [if_pos hv] at hr ⊢
      calc
        (2 : ℝ) ^ row (toggle e x) y v ≤ 2 ^ (row x y v + 1) :=
          pow_le_pow_right₀ (by norm_num) hr
        _ = _ := by rw [pow_succ]; ring
    · simp only [if_neg hv, add_zero] at hr ⊢
      exact pow_le_pow_right₀ (by norm_num) hr
  have hlog := Real.log_le_sub_one_of_pos (div_pos h' h)
  rw [Real.log_div h'.ne' h.ne'] at hlog
  calc
    _ ≤ weights (toggle e x) y / weights x y - 1 := by unfold cost; linarith
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_right hb h.le
      rw [add_div, div_self h.ne'] at hh
      linarith

private theorem sum_incidentWeight_le {n : ℕ} (x y : Cube (Edge n)) :
    (∑ e : Edge n, incidentWeight x y e) ≤ n * weights x y := by
  unfold incidentWeight weights
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro v _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_star_le v) (by positivity)

private theorem cost_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Cube (Edge n)) :
    cost (relabel σ x) (relabel σ y) = cost x y := by
  unfold cost weights
  congr 2
  symm
  exact Fintype.sum_equiv σ _ _ fun v ↦ by rw [row_relabel]

private def distance {n : ℕ} (A : Cube (Edge n) → Prop) (x : Cube (Edge n)) : ℝ :=
  if h : (univ.filter A).Nonempty then (univ.filter A).inf' h (cost x) else 0

private theorem distance_le {n : ℕ} (A : Cube (Edge n) → Prop) (x y : Cube (Edge n))
    (hy : A y) : distance A x ≤ cost x y := by
  have hm : y ∈ univ.filter A := mem_filter.mpr ⟨mem_univ _, hy⟩
  rw [distance, dif_pos ⟨y, hm⟩]
  exact Finset.inf'_le _ hm

private theorem distance_attained {n : ℕ} (A : Cube (Edge n) → Prop) (x : Cube (Edge n))
    (hA : ∃ y, A y) : ∃ y, A y ∧ distance A x = cost x y := by
  have h : (univ.filter A).Nonempty := hA.imp fun _ hy ↦ mem_filter.mpr ⟨mem_univ _, hy⟩
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (cost x) h
  refine ⟨y, (mem_filter.mp hy).2, ?_⟩
  rw [distance, dif_pos h]
  exact le_antisymm (Finset.inf'_le _ hy) (Finset.le_inf' _ _ hmin)

private theorem distance_zero {n : ℕ} (hn : 0 < n) {A : Cube (Edge n) → Prop}
    (x : Cube (Edge n)) (hx : A x) : distance A x = 0 := by
  obtain ⟨y, _, hy⟩ := distance_attained A x ⟨x, hx⟩
  exact le_antisymm ((distance_le A x x hx).trans_eq (cost_self x))
    (hy.symm ▸ cost_nonneg hn x y)

private theorem distance_relabel {n : ℕ} {A : Cube (Edge n) → Prop}
    (hA : ∃ y, A y) (hinv : ∀ σ x, A x → A (relabel σ x))
    (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n)) :
    distance A (relabel σ x) = distance A x := by
  have hle (τ : Equiv.Perm (Fin n)) (z : Cube (Edge n)) :
      distance A (relabel τ z) ≤ distance A z := by
    obtain ⟨y, hy, he⟩ := distance_attained A z hA
    exact (distance_le A _ _ (hinv τ y hy)).trans_eq ((cost_relabel τ z y).trans he.symm)
  exact le_antisymm (hle σ x) (by simpa only [relabel_symm] using hle σ.symm (relabel σ x))

private def inc {ι : Type} (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :=
  max (f (toggle i x) - f x) 0

private theorem abs_diff_eq_inc {ι : Type} (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :
    |diff f i x| = inc f i x + inc f i (toggle i x) := by
  unfold inc diff
  rw [toggle_involutive]
  by_cases h : f x ≤ f (toggle i x)
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have hh := (lt_of_not_ge h).le
    rw [max_eq_right (sub_nonpos.mpr hh), max_eq_left (sub_nonneg.mpr hh),
      abs_of_nonneg (sub_nonneg.mpr hh), zero_add]

private theorem influence_eq_inc {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    influence f i = 2 * (𝔼 x, inc f i x) := by
  unfold influence
  simp_rw [abs_diff_eq_inc, expect_add_distrib]
  have h := Fintype.expect_equiv (toggleEquiv i) (fun x ↦ inc f i (toggle i x))
    (inc f i) (fun _ ↦ rfl)
  rw [h, two_mul]

private theorem inc_distance_le {n : ℕ} (hn : 0 < n) {A : Cube (Edge n) → Prop}
    {x y : Cube (Edge n)} (hy : A y) (he : distance A x = cost x y) (i : Edge n) :
    inc (distance A) i x ≤ incidentWeight x y i / weights x y := by
  apply max_le
  · rw [he]
    exact (sub_le_sub_right (distance_le A _ y hy) _).trans (cost_toggle hn x y i)
  · exact div_nonneg (incidentWeight_bounds x y i).1 (weights_pos hn x y).le

private theorem abs_diff_distance_le {n : ℕ} (hn : 0 < n) {A : Cube (Edge n) → Prop}
    (hA : ∃ y, A y) (i : Edge n) (x : Cube (Edge n)) :
    |diff (distance A) i x| ≤ 1 := by
  have hi (z : Cube (Edge n)) : inc (distance A) i z ≤ 1 := by
    obtain ⟨y, hy, he⟩ := distance_attained A z hA
    exact (inc_distance_le hn hy he i).trans
      ((div_le_one (weights_pos hn z y)).mpr (incidentWeight_bounds z y i).2)
  apply abs_le.mpr
  constructor
  · have h := (le_max_left _ _).trans (hi x)
    unfold diff
    change distance A (toggle i x) - distance A x ≤ 1 at h
    linarith
  · have h := (le_max_left _ _).trans (hi (toggle i x))
    change distance A (toggle i (toggle i x)) - distance A (toggle i x) ≤ 1 at h
    rwa [toggle_involutive] at h

private theorem sum_influence_distance {n : ℕ} (hn : 0 < n) {A : Cube (Edge n) → Prop}
    (hA : ∃ y, A y) :
    (∑ i, influence (distance A) i) ≤ 2 * (n : ℝ) := by
  simp_rw [influence_eq_inc, ← mul_sum, ← expect_sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply expect_le Finset.univ_nonempty
  intro x _
  obtain ⟨y, hy, he⟩ := distance_attained A x hA
  calc
    _ ≤ ∑ i, incidentWeight x y i / weights x y :=
      Finset.sum_le_sum fun i _ ↦ inc_distance_le hn hy he i
    _ ≤ _ := by
      rw [← sum_div, div_le_iff₀ (weights_pos hn x y)]
      exact sum_incidentWeight_le x y

private theorem influence_distance_le {n : ℕ} (hn : 2 ≤ n) {A : Cube (Edge n) → Prop}
    (hA : ∃ y, A y) (hinv : ∀ σ x, A x → A (relabel σ x)) (i : Edge n) :
    influence (distance A) i ≤ 8 / (n : ℝ) := by
  have he (j : Edge n) : influence (distance A) j = influence (distance A) i := by
    obtain ⟨σ, hσ⟩ := edge_transitive i j
    rw [← hσ]
    symm
    unfold influence
    apply Fintype.expect_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) (edgePerm σ))
    intro x
    change |distance A x - distance A (toggle i x)| =
      |distance A (relabel σ x) - distance A (toggle (edgePerm σ i) (relabel σ x))|
    rw [← show relabel σ (toggle i x) = toggle (edgePerm σ i) (relabel σ x) from
      toggle_reindex _ _ _, distance_relabel hA hinv, distance_relabel hA hinv]
  have hs := sum_influence_distance (lt_of_lt_of_le Nat.zero_lt_two hn) hA
  simp only [he, sum_const, nsmul_eq_mul, card_univ, card_edges, Nat.cast_choose_two] at hs
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : 0 ≤ influence (distance A) i := expect_nonneg fun _ _ ↦ abs_nonneg _
  apply (le_div_iff₀ (by linarith : 0 < (n : ℝ))).mpr
  have hh := mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hi
  have hq : (n : ℝ) * ((n : ℝ) * influence (distance A) i - 8) ≤ 0 := by nlinarith
  rw [mul_comm (influence (distance A) i)]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hq (by linarith : 0 < (n : ℝ)))

private theorem expansion : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2.H2 := by
  intro margin a ha hpositive
  obtain ⟨δ, hδ, hpositive⟩ := hpositive
  let good (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :=
    ∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ v, margin m ≤ (friendliness G s v : ℝ)
  let A (m : ℕ) (x : Cube (Edge (2 * m))) := good m ((edgeCube (2 * m)).symm x)
  let near (m : ℕ) (x : Cube (Edge (2 * m))) :=
    ∃ y, A m y ∧ ∀ v, (row x y v : ℝ) ≤ a * Real.sqrt m
  let nearGraph (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :=
    ∃ G', good m G' ∧
      ∀ v, ((univ.filter fun w ↦ ¬ (G.Adj v w ↔ G'.Adj v w)).card : ℝ) ≤
        a * Real.sqrt m
  let p (m : ℕ) := graphDensity (2 * m) (good m)
  let bad (m : ℕ) := 𝔼 x, if ¬ near m x then (1 : ℝ) else 0
  change (∀ᶠ m : ℕ in atTop, δ ≤ prob (2 * m) (good m)) at hpositive
  have hδfinite : δ ≠ ⊤ := by
    obtain ⟨m, hm⟩ := hpositive.exists
    exact (hm.trans_lt (prob_le_one.trans_lt ENNReal.one_lt_top)).ne
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδfinite
  have hp : ∀ᶠ m in atTop, δ.toReal ≤ p m := by
    filter_upwards [hpositive] with m hm
    rw [uniform_prob] at hm
    change δ ≤ ENNReal.ofReal (p m) at hm
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (show 0 ≤ p m from expect_nonneg fun x _ ↦ by
      split <;> norm_num)] at hh
    exact hh
  have hA : ∀ᶠ m in atTop, ∃ y, A m y := by
    filter_upwards [hp] with m hm
    by_contra! h
    have hg (x : Cube (Edge (2 * m))) : ¬good m ((edgeCube (2 * m)).symm x) := h x
    have hh : p m = 0 := by simp [p, graphDensity, hg]
    linarith
  have hinv (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (x : Cube (Edge (2 * m))) :
      A m x → A m (relabel σ x) := by
    rintro ⟨s, hs, hf⟩
    refine ⟨s.map σ.toEmbedding, by simpa only [Finset.card_map] using hs, ?_⟩
    intro v
    obtain ⟨w, rfl⟩ := σ.surjective v
    rw [friendliness_relabel]
    exact hf w
  let d (m : ℕ) := distance (A m)
  let μ (m : ℕ) := 𝔼 x, d m x
  let f (m : ℕ) (x : Cube (Edge (2 * m))) := d m x - μ m
  have hd (m) (i : Edge (2 * m)) (x : Cube (Edge (2 * m))) :
      diff (f m) i x = diff (d m) i x := by unfold diff f; ring
  have hi (m) (i : Edge (2 * m)) : influence (f m) i = influence (d m) i := by
    unfold influence
    simp_rw [hd]
  have hcenter (m : ℕ) : (𝔼 x, f m x) = 0 := by
    simp [f, μ, expect_sub_distrib]
  have hV : Tendsto (fun m ↦ sqMean (f m) / (m : ℝ)) atTop (𝓝 0) := by
    apply cube_concentration (ι := fun m ↦ Edge (2 * m)) f (Eventually.of_forall hcenter)
    · filter_upwards [hA, eventually_ge_atTop (1 : ℕ)] with m hAm hm
      have hn : 2 ≤ 2 * m := by simpa using Nat.mul_le_mul_left 2 hm
      intro i x
      rw [hd]
      exact abs_diff_distance_le (Nat.zero_lt_two.trans_le hn) hAm i x
    · filter_upwards [hA, eventually_ge_atTop (1 : ℕ)] with m hAm hm
      have hn : 2 ≤ 2 * m := by simpa using Nat.mul_le_mul_left 2 hm
      simp_rw [hi]
      have h := sum_influence_distance (Nat.zero_lt_two.trans_le hn) hAm
      push_cast at h
      linarith
    · filter_upwards [hA, eventually_ge_atTop (1 : ℕ)] with m hAm hm
      have hn : 2 ≤ 2 * m := by simpa using Nat.mul_le_mul_left 2 hm
      intro i
      rw [hi]
      refine (influence_distance_le hn hAm (hinv m) i).trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm))
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
  let b := a * Real.log 2 / 4
  let T (m : ℕ) := b * Real.sqrt m
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := div_pos (mul_pos ha hlog2) (by norm_num)
  have hT (m : ℕ) : 0 ≤ T m := mul_nonneg hb.le (Real.sqrt_nonneg _)
  have hT2 (m : ℕ) : T m ^ 2 = b ^ 2 * (m : ℝ) := by
    dsimp [T]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hncast : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun q ↦ ((tendsto_atTop.1
      (tendsto_natCast_atTop_atTop (R := ℝ))) q).mono fun m hm ↦ ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog : ∀ᶠ m : ℕ in atTop, Real.log ((2 * m : ℕ) : ℝ) ≤ 2 * T m := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound hb
    filter_upwards [hncast.eventually h] with m hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hm
    have hs : Real.sqrt ((2 * m : ℕ) : ℝ) ≤ 2 * Real.sqrt m := by
      push_cast
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right
        (by rw [Real.sqrt_le_iff]; norm_num) (Real.sqrt_nonneg _)
    exact (le_abs_self _).trans (hm.trans ((mul_le_mul_of_nonneg_left hs hb.le).trans_eq (by
      dsimp [T]
      ring)))
  have hbad : ∀ᶠ m in atTop, bad m ≤ (sqMean (f m) / (m : ℝ)) / b ^ 2 := by
    have hv := (tendsto_order.1 hV).2 (δ.toReal * b ^ 2) (mul_pos hδr (pow_pos hb _))
    filter_upwards [hA, hp, hlog, hv, eventually_ge_atTop (1 : ℕ)] with m hAm hpm hl hv' hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
    have hn : 0 < 2 * m := Nat.mul_pos Nat.zero_lt_two (Nat.succ_le_iff.mp hm)
    have hmass : p m * μ m ^ 2 ≤ sqMean (f m) := by
      unfold p graphDensity sqMean
      rw [expect_mul]
      apply expect_le_expect
      intro x _
      by_cases hx : good m ((edgeCube (2 * m)).symm x)
      · have hz : d m x = 0 := distance_zero hn x hx
        simp [hx, f, hz]
      · simpa only [if_neg hx, zero_mul] using sq_nonneg (f m x)
    have hmu : μ m ≤ T m := by
      apply le_of_sq_le_sq _ (hT m)
      apply le_of_mul_le_mul_left _ hδr
      rw [hT2]
      have h := ((mul_le_mul_of_nonneg_right hpm (sq_nonneg _)).trans hmass).trans
        ((div_lt_iff₀ hm').mp hv').le
      simpa only [mul_assoc] using h
    have hfar (x : Cube (Edge (2 * m))) (hx : ¬ near m x) : 2 * T m ≤ d m x := by
      obtain ⟨y, hy, he⟩ := distance_attained (A m) x hAm
      have hnot : ¬ ∀ v, (row x y v : ℝ) ≤ a * Real.sqrt m :=
        fun hall ↦ hx ⟨y, hy, hall⟩
      obtain ⟨v, hvi⟩ := not_forall.mp hnot
      have hvi' := mul_lt_mul_of_pos_right (lt_of_not_ge hvi) hlog2
      have hr := row_le_cost x y v
      change d m x = cost x y at he
      rw [← he] at hr
      have hb' : a * Real.sqrt m * Real.log 2 = 4 * T m := by dsimp [T, b]; ring
      rw [hb'] at hvi'
      linarith
    have hsq : bad m * T m ^ 2 ≤ sqMean (f m) := by
      unfold bad sqMean
      rw [expect_mul]
      apply expect_le_expect
      intro x _
      by_cases hx : near m x
      · simp only [if_neg (not_not_intro hx), zero_mul]
        exact sq_nonneg _
      · have hfx : T m ≤ f m x := by dsimp [f]; linarith [hfar x hx]
        simpa [hx] using pow_le_pow_left₀ (hT m) hfx 2
    apply (le_div_iff₀ (pow_pos hb 2)).mpr
    apply (le_div_iff₀ hm').mpr
    rw [hT2] at hsq
    simpa only [mul_assoc] using hsq
  have hbad0 : Tendsto bad atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hbad
    · simpa using hV.div_const (b ^ 2)
    · exact Eventually.of_forall fun m ↦ expect_nonneg fun x _ ↦ by
        by_cases hx : near m x <;> simp [hx]
  have hcompl (m : ℕ) :
      (𝔼 x, if near m x then (1 : ℝ) else 0) = 1 - bad m := by
    apply eq_sub_of_add_eq
    unfold bad
    rw [← expect_add_distrib]
    calc
      _ = 𝔼 _x : Cube (Edge (2 * m)), (1 : ℝ) := by
        apply avg_congr
        intro x
        by_cases hx : near m x <;> simp [hx]
      _ = 1 := Fintype.expect_const _
  have hprob (m : ℕ) : prob (2 * m) (nearGraph m) = ENNReal.ofReal (1 - bad m) := by
    rw [uniform_prob, ← hcompl]
    unfold graphDensity
    congr 1
    apply avg_congr
    intro x
    have hh : nearGraph m ((edgeCube (2 * m)).symm x) ↔ near m x := by
      constructor
      · rintro ⟨G', hG', ht⟩
        refine ⟨edgeCube (2 * m) G', ?_, fun v ↦ ?_⟩
        · simpa only [A, Equiv.symm_apply_apply] using hG'
        · simpa only [row_eq, Equiv.symm_apply_apply] using ht v
      · rintro ⟨y, hy, ht⟩
        exact ⟨(edgeCube (2 * m)).symm y, hy, fun v ↦ by simpa only [row_eq] using ht v⟩
    by_cases hx : near m x
    · rw [if_pos (hh.mpr hx), if_pos hx]
    · rw [if_neg (fun h ↦ hx (hh.mp h)), if_neg hx]
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht : Tendsto (fun m ↦ 1 - bad m) atTop (𝓝 1) := by
    simpa using hconst.sub hbad0
  have hfinal := (ENNReal.continuous_ofReal.tendsto 1).comp ht
  simp only [Function.comp_def, ENNReal.ofReal_one] at hfinal
  change Tendsto (fun m ↦ prob (2 * m) (nearGraph m)) atTop (𝓝 1)
  simpa only [hprob] using hfinal

end Graphs

end

end OMA.Green91VertexEdits

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2.H2 := by
  exact OMA.Green91VertexEdits.expansion
