import OMAReductions.R_arxiv_2603_15098_R1_H1_R1_H1_R1
import Mathlib

/-!
A relatively compact connected subdomain gives finitely many complementary components
covering the original omitted set. Each chosen component has connected exterior and
contains a neighborhood of a finite point. Its exterior Riemann chart, a local
homeomorphism extension at the chart center, and a radial deformation give Jordan disk
neighborhoods inside any prescribed open neighborhoods of the components.
-/

namespace OMA.JordanExhaustion

section RiemannMapping

/- The homological Riemann mapping argument is from GoodmanConjecture.goodman_conjecture.R1.H1. -/
open Complex Metric Set Filter Topology Finset BigOperators MeasureTheory Matrix
open scoped Real InnerProductSpace

private abbrev DOn (f : ℂ → ℂ) (s : Set ℂ) : Prop := DifferentiableOn ℂ f s
private lemma nR (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [norm_real, Real.norm_eq_abs]
private lemma mb0 {α : Type*} [SeminormedAddCommGroup α] {z : α} {r : ℝ} : z ∈ ball 0 r ↔ ‖z‖ < r := mem_ball_zero_iff
private lemma mcb0 {α : Type*} [SeminormedAddCommGroup α] {z : α} {r : ℝ} : z ∈ closedBall 0 r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff
private lemma dOnC {s : Set ℂ} (c : ℂ) : DOn (fun _ ↦ c) s := differentiableOn_const c
private lemma dOnI {s : Set ℂ} : DOn id s := differentiableOn_id
private lemma cOnC {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {s : Set α} {c : β} : ContinuousOn (fun _ ↦ c) s := continuousOn_const
private lemma csb {α : Type*} [PseudoMetricSpace α] {x : α} {r R : ℝ} (h : r < R) : closedBall x r ⊆ ball x R := closedBall_subset_ball h
private lemma bsb {α : Type*} [PseudoMetricSpace α] {x : α} {r R : ℝ} (h : r ≤ R) : ball x r ⊆ ball x R := ball_subset_ball h
private lemma bscb {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} : ball x r ⊆ closedBall x r := ball_subset_closedBall
private lemma mll {α : Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c : α} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma nnn {α : Type*} [SeminormedAddCommGroup α] (a : α) : 0 ≤ ‖a‖ := norm_nonneg a
private lemma aop {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a : α} (h : 0 < a) : |a| = a := abs_of_pos h
private lemma aonn {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a : α} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private lemma iob {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} : IsOpen (ball x r) := isOpen_ball
private lemma mbs {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} (h : 0 < r) : x ∈ ball x r := mem_ball_self h
private lemma sez {α : Type*} [AddGroup α] {a b : α} : a - b = 0 ↔ a = b := sub_eq_zero
private lemma zlt1 {α : Type*} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)] : (0 : α) < 1 := zero_lt_one
private lemma zle1 {α : Type*} [Zero α] [One α] [LE α] [ZeroLEOneClass α] : (0 : α) ≤ 1 := zero_le_one
private lemma lml {α : Type*} [LinearOrder α] (a b : α) : a ≤ max a b := le_max_left a b
private lemma lmr {α : Type*} [LinearOrder α] (a b : α) : b ≤ max a b := le_max_right a b
private lemma neom (x : ℝ) : ‖exp ((x : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I x
private lemma arln (z : ℂ) : |z.re| ≤ ‖z‖ := abs_re_le_norm z


private def sTr (a b : ℂ) : Set ℂ := (fun t : ℝ ↦ a + (t : ℂ) * (b - a)) '' Set.Icc (0 : ℝ) 1

private noncomputable def sInt (f : ℂ → ℂ) (a b : ℂ) : ℂ := (b - a) * ∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (b - a))

private lemma isCompact_segTrace (a b : ℂ) : IsCompact (sTr a b) :=
 isCompact_Icc.image (by fun_prop)

private lemma left_mem_segTrace (a b : ℂ) : a ∈ sTr a b :=
 ⟨0, left_mem_Icc.mpr zle1, by simp⟩

private lemma segTrace_subset_ball {c a b : ℂ} {r : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r) :
 sTr a b ⊆ ball c r := by
 rintro _ ⟨t, ht, rfl⟩; have hconv := convex_ball c r ha hb (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
 have heq : (1 - t) • a + t • b = a + (t : ℂ) * (b - a) := by simp only [real_smul]; push_cast; ring
 dsimp only; rwa [← heq]

private lemma segTrace_symm (a b : ℂ) : sTr b a = sTr a b := by
 ext z
 simp only [sTr, mem_image, Set.mem_Icc]; constructor
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring

private lemma segIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
 sInt (fun z ↦ c * f z) a b = c * sInt f a b := by
 simp only [sInt, intervalIntegral.integral_const_mul]; ring

private lemma segIntegral_add {f g : ℂ → ℂ} {a b : ℂ}
 (hf : ContinuousOn f (sTr a b)) (hg : ContinuousOn g (sTr a b)) :
 sInt (fun z ↦ f z + g z) a b = sInt f a b + sInt g a b := by
 have hfi : IntervalIntegrable (fun t : ℝ ↦ f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hf.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 have hgi : IntervalIntegrable (fun t : ℝ ↦ g (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hg.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 simp only [sInt, intervalIntegral.integral_add hfi hgi, mul_add]

private lemma segIntegral_sub {f g : ℂ → ℂ} {a b : ℂ}
 (hf : ContinuousOn f (sTr a b)) (hg : ContinuousOn g (sTr a b)) :
 sInt (fun z ↦ f z - g z) a b = sInt f a b - sInt g a b := by
 have hfi : IntervalIntegrable (fun t : ℝ ↦ f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hf.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 have hgi : IntervalIntegrable (fun t : ℝ ↦ g (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hg.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 rw [sInt, sInt, sInt, intervalIntegral.integral_sub hfi hgi, mul_sub]

private lemma segIntegral_reverse (f : ℂ → ℂ) (a b : ℂ) :
 sInt f b a = -sInt f a b := by
 simp only [sInt]
 have h1 : ∫ t in (0 : ℝ)..1, f (b + (t : ℂ) * (a - b)) = ∫ t in (0 : ℝ)..1, f (a + ((1 - t : ℝ) : ℂ) * (b - a)) := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1; push_cast; ring
 rw [h1, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ f (a + (s : ℂ) * (b - a))) 1]; simp only [sub_zero, sub_self]; ring

private lemma norm_segIntegral_le {f : ℂ → ℂ} {a b : ℂ} {M : ℝ}
 (hM : ∀ z ∈ sTr a b, ‖f z‖ ≤ M) :
 ‖sInt f a b‖ ≤ ‖b - a‖ * M := by
 rw [sInt, norm_mul]; refine mll ?_ (nnn _)
 have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
  (C := M) (f := fun t : ℝ ↦ f (a + (t : ℂ) * (b - a)))
  fun t ht ↦ hM _ ⟨t, by rw [uIoc_of_le zle1] at ht; exact ⟨ht.1.le, ht.2⟩, rfl⟩
 simpa using h

private lemma segIntegral_congr {f g : ℂ → ℂ} {a b : ℂ} (h : EqOn f g (sTr a b)) :
 sInt f a b = sInt g a b := by
 simp only [sInt]; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le zle1] at ht; exact h ⟨t, ht, rfl⟩

private def pTr : List ℂ → Set ℂ
 | [] => ∅
 | [_] => ∅
 | a :: b :: rest => sTr a b ∪ pTr (b :: rest)

private noncomputable def pInt (f : ℂ → ℂ) : List ℂ → ℂ
 | [] => 0
 | [_] => 0
 | a :: b :: rest => sInt f a b + pInt f (b :: rest)

private noncomputable def pLen : List ℂ → ℝ
 | [] => 0
 | [_] => 0
 | a :: b :: rest => ‖b - a‖ + pLen (b :: rest)

private lemma isCompact_polyTrace (l : List ℂ) : IsCompact (pTr l) := by
 induction l with
 | nil => exact isCompact_empty
 | cons a rest ih =>
  cases rest with
  | nil => exact isCompact_empty
  | cons b tail => exact (isCompact_segTrace a b).union ih

private lemma polyLength_nonneg (l : List ℂ) : 0 ≤ pLen l := by
 induction l with
 | nil => exact le_rfl
 | cons a rest ih =>
  cases rest with
  | nil => exact le_rfl
  | cons b tail => exact add_nonneg (nnn _) ih

private lemma polyIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (l : List ℂ) :
 pInt (fun z ↦ c * f z) l = c * pInt f l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pInt, segIntegral_const_mul, ih, mul_add]

private lemma polyIntegral_add {f g : ℂ → ℂ} {l : List ℂ}
 (hf : ContinuousOn f (pTr l)) (hg : ContinuousOn g (pTr l)) :
 pInt (fun z ↦ f z + g z) l = pInt f l + pInt g l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pTr] at hf hg; simp only [pInt, segIntegral_add (hf.mono subset_union_left) (hg.mono subset_union_left), ih (hf.mono subset_union_right) (hg.mono subset_union_right)]; ring

private lemma polyIntegral_sub {f g : ℂ → ℂ} {l : List ℂ}
 (hf : ContinuousOn f (pTr l)) (hg : ContinuousOn g (pTr l)) :
 pInt (fun z ↦ f z - g z) l = pInt f l - pInt g l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pTr] at hf hg; simp only [pInt, segIntegral_sub (hf.mono subset_union_left) (hg.mono subset_union_left), ih (hf.mono subset_union_right) (hg.mono subset_union_right)]; ring

private lemma polyIntegral_congr {f g : ℂ → ℂ} {l : List ℂ} (h : EqOn f g (pTr l)) :
 pInt f l = pInt g l := by
 induction l with
 | nil => rfl
 | cons a rest ih =>
  cases rest with
  | nil => rfl
  | cons b tail => simp only [pTr] at h; simp only [pInt, segIntegral_congr (h.mono subset_union_left), ih (h.mono subset_union_right)]

private lemma polyIntegral_zero (l : List ℂ) : pInt (fun _ ↦ 0) l = 0 := by
 induction l with
 | nil => rfl
 | cons a rest ih =>
  cases rest with
  | nil => rfl
  | cons b tail => simp [pInt, sInt, ih]

private lemma norm_polyIntegral_le {f : ℂ → ℂ} {l : List ℂ} {M : ℝ}
 (hM : ∀ z ∈ pTr l, ‖f z‖ ≤ M) :
 ‖pInt f l‖ ≤ pLen l * M := by
 induction l with
 | nil => simp [pInt, pLen]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt, pLen]
  | cons b tail =>
   simp only [pTr] at hM; simp only [pInt, pLen, add_mul]
   calc ‖sInt f a b + pInt f (b :: tail)‖
       ≤ ‖sInt f a b‖ + ‖pInt f (b :: tail)‖ := norm_add_le _ _
     _ ≤ ‖b - a‖ * M + pLen (b :: tail) * M :=
         add_le_add (norm_segIntegral_le fun z hz ↦ hM z (Or.inl hz))
           (ih fun z hz ↦ hM z (Or.inr hz))

private lemma polyIntegral_append_cons (f : ℂ → ℂ) (l₁ : List ℂ) (x : ℂ) (l₂ : List ℂ) :
 pInt f (l₁ ++ x :: l₂) =
  pInt f (l₁ ++ [x]) + pInt f (x :: l₂) := by
 induction l₁ with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => change sInt f a b + pInt f (b :: tail ++ x :: l₂) = sInt f a b + pInt f (b :: tail ++ [x]) + pInt f (x :: l₂); rw [ih]; ring

private lemma polyTrace_append_cons (l₁ : List ℂ) (x : ℂ) (l₂ : List ℂ) :
 pTr (l₁ ++ x :: l₂) = pTr (l₁ ++ [x]) ∪ pTr (x :: l₂) := by
 induction l₁ with
 | nil => simp [pTr]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pTr]
  | cons b tail => change sTr a b ∪ pTr (b :: tail ++ x :: l₂) = (sTr a b ∪ pTr (b :: tail ++ [x])) ∪ pTr (x :: l₂); rw [ih, union_assoc]

private lemma polyIntegral_reverse (f : ℂ → ℂ) (l : List ℂ) :
 pInt f l.reverse = -pInt f l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail =>
   have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
   rw [hrev, polyIntegral_append_cons]
   have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
   rw [h1, ih]; rw [pInt, pInt, pInt, add_zero, segIntegral_reverse]; ring

private lemma polyTrace_reverse (l : List ℂ) : pTr l.reverse = pTr l := by
 induction l with
 | nil => simp [pTr]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pTr]
  | cons b tail =>
   have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
   rw [hrev, polyTrace_append_cons]
   have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
   rw [h1, ih]; rw [pTr, pTr, pTr, Set.union_empty, segTrace_symm, Set.union_comm]

private lemma exp_neg_segIntegral_inv {a b w : ℂ} (hw : w ∉ sTr a b) :
 exp (-sInt (fun z ↦ (z - w)⁻¹) a b) * (b - w) = a - w := by
 let g : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a) - w
 have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by intro t ht h0; exact hw ⟨t, ht, sez.mp h0⟩
 have hg_cont : ContinuousOn (fun t : ℝ ↦ (g t)⁻¹) (Set.Icc 0 1) :=
  ContinuousOn.inv₀ (by fun_prop) h2
 let Φ : ℝ → ℂ := fun t ↦ exp (-(b - a) * ∫ s in (0 : ℝ)..t, (g s)⁻¹) * g t
 have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ 0 t := by
  intro t ht
  have hcont_at : ContinuousAt (fun s : ℝ ↦ (g s)⁻¹) t :=
   (Continuous.continuousAt (by fun_prop)).inv₀ (h2 t ht)
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (g s)⁻¹) (𝓝 t) volume :=
   ((by fun_prop : Continuous g).measurable.inv.stronglyMeasurable).stronglyMeasurableAtFilter
  have h3 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, (g s)⁻¹) (g t)⁻¹ t :=
   intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (by
     rw [Set.uIcc_of_le ht.1]
     exact hg_cont.mono (Icc_subset_Icc_right ht.2)))
    hmeas hcont_at
  have hexp_d : HasDerivAt (fun u : ℝ ↦ exp (-(b - a) * ∫ s in (0 : ℝ)..u, (g s)⁻¹))
   (exp (-(b - a) * ∫ s in (0 : ℝ)..t, (g s)⁻¹) * (-(b - a) * (g t)⁻¹)) t :=
   (h3.const_mul (-(b - a))).cexp
  have hg_d : HasDerivAt g (b - a) t := by
   have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (b - a)) (b - a) t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)
   simpa [g] using (h1.const_add a).sub_const w
  have hprod := hexp_d.fun_mul hg_d; refine hprod.congr_deriv ?_; have hne := h2 t ht; field_simp [hne]; ring
 have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc (0 : ℝ) 1)
  (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt)
  (fun t ht ↦ by
   have h := (hΦ_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1); rw [h.fderivWithin (uniqueDiffOn_Icc zlt1 t ht)]
   ext; simp)
  (left_mem_Icc.mpr zle1) (right_mem_Icc.mpr zle1)
 have h1 : Φ 1 = exp (-sInt (fun z ↦ (z - w)⁻¹) a b) * (b - w) := by
  dsimp only [Φ, g, sInt]; congr 1
  · congr 1; ring
  · simp
 have h0 : Φ 0 = a - w := by simp [Φ, g]
 rw [← h1, ← h0]; exact hconst.symm

private noncomputable def winding (l : List ℂ) (w : ℂ) : ℂ := (2 * π * I : ℂ)⁻¹ * pInt (fun z ↦ (z - w)⁻¹) l

private lemma exists_int_winding {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl)
 {w : ℂ} (hw : w ∉ pTr l) :
 ∃ n : ℤ, winding l w = (n : ℂ) := by
 have h2 : ∀ (m : List ℂ) (hm : m ≠ []), w ∉ pTr m → exp (-pInt (fun z ↦ (z - w)⁻¹) m) * (m.getLast hm - w) = m.head hm - w := by
  intro m
  induction m with
  | nil => intro hm; exact absurd rfl hm
  | cons a rest ih =>
   intro hm hw'; cases rest with
   | nil => simp [pInt]
   | cons b tail =>
    simp only [pTr] at hw'; have hw1 : w ∉ sTr a b := fun h ↦ hw' (Or.inl h); have hw2 : w ∉ pTr (b :: tail) := fun h ↦ hw' (Or.inr h); have hrec := ih (List.cons_ne_nil b tail) hw2
    simp only [List.head_cons] at hrec ⊢; have hlast : (a :: b :: tail).getLast hm = (b :: tail).getLast (List.cons_ne_nil b tail) := rfl; rw [hlast]; simp only [pInt, neg_add, exp_add, mul_assoc]
    rw [hrec, exp_neg_segIntegral_inv hw1]
 have heq := h2 l hl hw; rw [hclosed] at heq; cases l with
 | nil => exact absurd rfl hl
 | cons a rest =>
  cases rest with
  | nil => exact ⟨0, by simp [winding, pInt]⟩
  | cons b tail =>
   have h3 : a - w ≠ 0 := by intro h0; apply hw; have : w = a := (sez.mp h0).symm; rw [this]; exact Or.inl (left_mem_segTrace a b)
   have h1 : (a :: b :: tail).getLast hl = a := hclosed.symm; rw [h1] at heq
   have hexp1 : exp (-pInt (fun z ↦ (z - w)⁻¹) (a :: b :: tail)) = 1 :=
    mul_right_cancel₀ h3 (by simpa using heq)
   obtain ⟨n, hn⟩ := exp_eq_one_iff.mp hexp1; refine ⟨-n, ?_⟩; rw [winding]
   have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
   have hpi : pInt (fun z ↦ (z - w)⁻¹) (a :: b :: tail) = ((-n : ℤ) : ℂ) * (2 * π * I) := by push_cast; linear_combination -hn
   rw [hpi, ← mul_assoc, mul_comm (2 * π * I : ℂ)⁻¹ _, mul_assoc, inv_mul_cancel₀ h2pi_ne, mul_one]

private lemma continuousOn_intervalIntegral_param {α : Type*} [PseudoMetricSpace α] {S : Set α}
 (hS : IsCompact S) {c d : ℝ} {F : α → ℝ → ℂ}
 (hF : ContinuousOn (Function.uncurry F) (S ×ˢ uIcc c d)) :
 ContinuousOn (fun t ↦ ∫ x in c..d, F t x) S := by
 intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
 by_cases hcd : d = c
 · refine ⟨1, zlt1, fun t _ _ ↦ ?_⟩
   simp [hcd, hε]
 have hlen : 0 < |d - c| := abs_pos.mpr (sub_ne_zero.mpr hcd)
 have hcomp : IsCompact (S ×ˢ uIcc c d) := hS.prod isCompact_uIcc; have huc := hcomp.uniformContinuousOn_of_continuous hF
 rw [uniformContinuousOn_iff] at huc; obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / (2 * |d - c|)) (by positivity)
 refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
 have hint1 : IntervalIntegrable (F t) volume c d := ContinuousOn.intervalIntegrable (hF.comp (cOnC.prodMk continuousOn_id) (fun x hx ↦ ⟨ht, hx⟩))
 have h2 : IntervalIntegrable (F t₀) volume c d := ContinuousOn.intervalIntegrable (hF.comp (cOnC.prodMk continuousOn_id) (fun x hx ↦ ⟨ht₀, hx⟩)); rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 h2]
 have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
  (C := ε / (2 * |d - c|)) (f := fun x ↦ F t x - F t₀ x) fun x hx ↦ by
   have hx' : x ∈ uIcc c d := uIoc_subset_uIcc hx; have h1 := hδ_bound (t, x) ⟨ht, hx'⟩ (t₀, x) ⟨ht₀, hx'⟩ ?_
   · rw [dist_eq_norm] at h1; exact h1.le
   · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
 have hcalc : ε / (2 * |d - c|) * |d - c| = ε / 2 := by field_simp [hlen.ne']
 linarith

private lemma continuousOn_segIntegral_param {V : Set ℂ} (hV : IsOpen V) {a b : ℂ}
 {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (sTr a b ×ˢ V)) :
 ContinuousOn (fun w ↦ sInt (fun z ↦ K z w) a b) V := by
 intro w₀ hw₀; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV w₀ hw₀; have hcb : closedBall w₀ (r / 2) ⊆ V := (csb (by linarith)).trans hball
 have hcont_cb : ContinuousOn (fun w ↦ sInt (fun z ↦ K z w) a b) (closedBall w₀ (r / 2)) := by
  refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_closedBall w₀ (r / 2)) ?_)
  refine hK.comp (f := fun p : ℂ × ℝ ↦ (a + (p.2 : ℂ) * (b - a), p.1)) (by fun_prop) ?_
  rintro ⟨w, t⟩ ⟨hw, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨⟨t, ht, rfl⟩, hcb hw⟩
 exact (hcont_cb.continuousAt (closedBall_mem_nhds w₀ (half_pos hr))).continuousWithinAt

private lemma continuousOn_polyIntegral_param {V : Set ℂ} (hV : IsOpen V) {l : List ℂ}
 {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ V)) :
 ContinuousOn (fun w ↦ pInt (fun z ↦ K z w) l) V := by
 induction l with
 | nil => exact cOnC
 | cons a rest ih =>
  cases rest with
  | nil => exact cOnC
  | cons b tail =>
   simp only [pTr] at hK; simp only [pInt]
   exact (continuousOn_segIntegral_param hV (hK.mono (prod_mono subset_union_left Subset.rfl))).add
    (ih (hK.mono (prod_mono subset_union_right Subset.rfl)))

private lemma continuousOn_winding (l : List ℂ) : ContinuousOn (winding l) (pTr l)ᶜ := by
 have hopen : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl; refine cOnC.mul (continuousOn_polyIntegral_param hopen ?_); refine ContinuousOn.inv₀ (by fun_prop) ?_
 rintro ⟨z, w⟩ ⟨hz, hw⟩ h0; exact hw (sez.mp h0 ▸ hz)

private lemma winding_eq_zero_of_large {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) :
 ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → w ∉ pTr l ∧ winding l w = 0 := by
 obtain ⟨M, hM⟩ := (isCompact_polyTrace l).isBounded.subset_closedBall (0 : ℂ); let R : ℝ := max M 0 + pLen l + 1
 have hR : 0 < R := by linarith [polyLength_nonneg l, lmr M 0]
 refine ⟨R, hR, fun w hw ↦ ?_⟩
 have hnotmem : w ∉ pTr l := by intro hmem; have hle := mcb0.mp (hM hmem); linarith [polyLength_nonneg l, lml M 0]
 refine ⟨hnotmem, ?_⟩
 obtain ⟨n, hn⟩ := exists_int_winding hl hclosed hnotmem
 have hnorm : ‖winding l w‖ < 1 := by
  rw [winding, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
   show ‖(2 : ℂ)‖ = 2 by norm_num, nR,
   aop Real.pi_pos]
  have hbound : ‖pInt (fun z ↦ (z - w)⁻¹) l‖ ≤ pLen l * (pLen l + 1)⁻¹ := by
   refine norm_polyIntegral_le fun z hz ↦ ?_
   have hzM : ‖z‖ ≤ M := mcb0.mp (hM hz)
   have hzw : pLen l + 1 ≤ ‖z - w‖ := by have htri := norm_sub_norm_le w z; rw [norm_sub_rev]; linarith [lml M 0]
   rw [norm_inv]; exact inv_anti₀ (by linarith [polyLength_nonneg l]) hzw
  have hlt1 : pLen l * (pLen l + 1)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith [polyLength_nonneg l])]; linarith
  have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hinv : (2 * π)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2pi
  have h3 : 0 ≤ pLen l * (pLen l + 1)⁻¹ :=
   mul_nonneg (polyLength_nonneg l) (inv_nonneg.mpr (by linarith [polyLength_nonneg l]))
  calc (2 * π)⁻¹ * ‖pInt (fun z ↦ (z - w)⁻¹) l‖
      ≤ (2 * π)⁻¹ * (pLen l * (pLen l + 1)⁻¹) :=
        mll hbound (by positivity)
    _ ≤ 1 * (pLen l * (pLen l + 1)⁻¹) :=
        mul_le_mul_of_nonneg_right hinv.le h3
    _ < 1 := by linarith
 rw [hn, Complex.norm_intCast] at hnorm
 have hn0 : n = 0 := by
  have h1 : |(n : ℝ)| < 1 := hnorm
  have h2 : |n| < 1 := by exact_mod_cast h1
  rcases abs_lt.mp h2 with ⟨ha, hb⟩; omega
 rw [hn, hn0, Int.cast_zero]

private lemma winding_eq_zero_on_compl {U : Set ℂ} (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) (hlU : pTr l ⊆ U) :
 ∀ w ∈ Uᶜ, winding l w = 0 := by
 have hsub : Uᶜ ⊆ (pTr l)ᶜ := compl_subset_compl.mpr hlU; obtain ⟨R, _, hR⟩ := winding_eq_zero_of_large hl hclosed
 obtain ⟨w₀, hw₀U, hw₀R⟩ : ∃ w₀ ∈ Uᶜ, R ≤ ‖w₀‖ := by
  by_contra h
  push Not at h
  exact hUub (isBounded_closedBall.subset fun w hw ↦ mcb0.mpr (h w hw).le)
 have hw₀0 : winding l w₀ = 0 := (hR w₀ hw₀R).2; have hopen1 : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl
 have hcont1 : ContinuousOn (fun w ↦ ‖winding l w‖) (pTr l)ᶜ := continuous_norm.comp_continuousOn (continuousOn_winding l)
 have h2 : IsOpen {w : ℂ | w ∈ (pTr l)ᶜ ∧ ‖winding l w‖ < 1 / 2} := hcont1.isOpen_inter_preimage hopen1 isOpen_Iio
 have h3 : IsOpen {w : ℂ | w ∈ (pTr l)ᶜ ∧ 1 / 2 < ‖winding l w‖} := hcont1.isOpen_inter_preimage hopen1 isOpen_Ioi
 have hint : ∀ w ∈ Uᶜ, winding l w = 0 ∨ 1 ≤ ‖winding l w‖ := by
  intro w hw; obtain ⟨n, hn⟩ := exists_int_winding hl hclosed (hsub hw)
  by_cases hn0 : n = 0
  · left; rw [hn, hn0, Int.cast_zero]
  · right
    rw [hn, Complex.norm_intCast]; have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
 by_contra hnot
 push Not at hnot
 obtain ⟨w₁, hw₁U, hw₁_ne⟩ := hnot
 have hne := hUc.isPreconnected _ _ h2 h3
  (fun w hw ↦ by
   rcases hint w hw with h0 | h1
   · left; exact ⟨hsub hw, by rw [h0, norm_zero]; norm_num⟩
   · right; exact ⟨hsub hw, by linarith⟩)
  ⟨w₀, hw₀U, hsub hw₀U, by rw [hw₀0, norm_zero]; norm_num⟩
  ⟨w₁, hw₁U, hsub hw₁U, by
   rcases hint w₁ hw₁U with h0 | h1
   · exact absurd h0 hw₁_ne
   · linarith⟩
 obtain ⟨w, _, ⟨_, hlt⟩, ⟨_, hgt⟩⟩ := hne; linarith

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} {K : ℝ → ℝ → ℂ}
 (hK : ContinuousOn (Function.uncurry K) (uIcc a b ×ˢ uIcc c d)) :
 (∫ x in a..b, ∫ y in c..d, K x y) = ∫ y in c..d, ∫ x in a..b, K x y := by
 wlog hab : a ≤ b generalizing a b
 · have hba : b ≤ a := le_of_not_ge hab; rw [intervalIntegral.integral_symm b a]; simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]; congr 1; exact this (by rwa [Set.uIcc_comm a b] at hK) hba
 wlog hcd : c ≤ d generalizing c d
 · have hdc : d ≤ c := le_of_not_ge hcd; rw [intervalIntegral.integral_symm d c]; simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]; congr 1; exact this (by rwa [Set.uIcc_comm c d] at hK) hdc
 rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]; simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]; refine integral_integral_swap ?_
 have hint_icc : IntegrableOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
   (by rwa [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hK)
 have hprod_eq : (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)) = (volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc c d) := Measure.prod_restrict _ _; rw [hprod_eq]
 exact hint_icc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma wedgeIntegral_polyIntegral_swap {z w : ℂ} {l : List ℂ} {K : ℂ → ℂ → ℂ}
 (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ Rectangle z w)) :
 wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) l) =
  pInt (fun ζ ↦ wedgeIntegral z w (fun u ↦ K ζ u)) l := by
 have hseg : ∀ a b : ℂ,
  ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (sTr a b ×ˢ Rectangle z w) →
  wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) =
   sInt (fun ζ ↦ wedgeIntegral z w (fun u ↦ K ζ u)) a b := by
  intro a b hKs; simp only [wedgeIntegral, sInt, smul_eq_mul]
  have h5 : ContinuousOn
   (fun p : ℝ × ℝ ↦ K (a + (p.1 : ℂ) * (b - a)) (↑p.2 + ↑z.im * I))
   (Set.Icc 0 1 ×ˢ uIcc z.re w.re) := by
   refine hKs.comp
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (a + (p.1 : ℂ) * (b - a), ↑p.2 + ↑z.im * I)).continuousOn) ?_
   rintro ⟨t, x⟩ ⟨ht, hx⟩; exact ⟨⟨t, ht, rfl⟩, ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩⟩
  have h6 : ContinuousOn
   (fun p : ℝ × ℝ ↦ K (a + (p.1 : ℂ) * (b - a)) (↑w.re + ↑p.2 * I))
   (Set.Icc 0 1 ×ˢ uIcc z.im w.im) := by
   refine hKs.comp
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (a + (p.1 : ℂ) * (b - a), ↑w.re + ↑p.2 * I)).continuousOn) ?_
   rintro ⟨t, y⟩ ⟨ht, hy⟩; exact ⟨⟨t, ht, rfl⟩, ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩⟩
  have h3 :
   (∫ x in z.re..w.re, (b - a) * ∫ t in (0 : ℝ)..1, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I)) =
   (b - a) * ∫ t in (0 : ℝ)..1, ∫ x in z.re..w.re, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I) := by
   rw [intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral_swap_of_continuousOn ?_; refine h5.comp (continuous_snd.prodMk continuous_fst).continuousOn ?_
   rintro ⟨x, t⟩ ⟨hx, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨ht, hx⟩
  have h4 :
   (∫ y in z.im..w.im, (b - a) * ∫ t in (0 : ℝ)..1, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I)) =
   (b - a) * ∫ t in (0 : ℝ)..1, ∫ y in z.im..w.im, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I) := by
   rw [intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral_swap_of_continuousOn ?_; refine h6.comp (continuous_snd.prodMk continuous_fst).continuousOn ?_
   rintro ⟨y, t⟩ ⟨hy, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨ht, hy⟩
  have hint1 : IntervalIntegrable
   (fun t : ℝ ↦ ∫ x in z.re..w.re, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I)) volume 0 1 := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le zle1]; exact continuousOn_intervalIntegral_param isCompact_Icc h5
  have h7 : IntervalIntegrable
   (fun t : ℝ ↦ I * ∫ y in z.im..w.im, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I)) volume 0 1 := by
   refine (ContinuousOn.intervalIntegrable ?_).const_mul I
   rw [Set.uIcc_of_le zle1]; exact continuousOn_intervalIntegral_param isCompact_Icc h6
  rw [h3, h4, intervalIntegral.integral_add hint1 h7, intervalIntegral.integral_const_mul]; ring
 induction l with
 | nil => simp [pInt, wedgeIntegral]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt, wedgeIntegral]
  | cons b tail =>
   simp only [pTr] at hK; have hK1 := hK.mono (prod_mono subset_union_left Subset.rfl); have hK2 := hK.mono (prod_mono subset_union_right Subset.rfl)
   have h2 : ContinuousOn (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) (Rectangle z w) := by
    refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_uIcc.reProdIm isCompact_uIcc) ?_)
    refine hK1.comp (f := fun p : ℂ × ℝ ↦ (a + (p.2 : ℂ) * (b - a), p.1)) (by fun_prop) ?_
    rintro ⟨u, t⟩ ⟨hu, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨⟨t, ht, rfl⟩, hu⟩
   have h1 : ContinuousOn (fun u ↦ pInt (fun ζ ↦ K ζ u) (b :: tail)) (Rectangle z w) := by
    have haux : ∀ m : List ℂ,
     ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr m ×ˢ Rectangle z w) →
     ContinuousOn (fun u ↦ pInt (fun ζ ↦ K ζ u) m) (Rectangle z w) := by
     intro m
     induction m with
     | nil => intro _; exact cOnC
     | cons c r ihm =>
      cases r with
      | nil => intro _; exact cOnC
      | cons d t' =>
       intro hm; simp only [pTr] at hm; simp only [pInt]; refine ContinuousOn.add ?_ (ihm (hm.mono (prod_mono subset_union_right Subset.rfl)))
       refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_uIcc.reProdIm isCompact_uIcc) ?_)
       refine (hm.mono (prod_mono subset_union_left Subset.rfl)).comp
        (f := fun p : ℂ × ℝ ↦ (c + (p.2 : ℂ) * (d - c), p.1)) (by fun_prop) ?_
       rintro ⟨u, s⟩ ⟨hu, hs⟩; rw [Set.uIcc_of_le zle1] at hs; exact ⟨⟨s, hs, rfl⟩, hu⟩
    exact haux (b :: tail) hK2
   have hwad : wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b +
    pInt (fun ζ ↦ K ζ u) (b :: tail)) =
    wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) +
    wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) (b :: tail)) := by
    simp only [wedgeIntegral, smul_eq_mul]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ sInt (fun ζ ↦ K ζ (↑x + ↑z.im * I)) a b)
     volume z.re w.re := ContinuousOn.intervalIntegrable
     (h2.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ pInt (fun ζ ↦ K ζ (↑x + ↑z.im * I)) (b :: tail))
     volume z.re w.re := ContinuousOn.intervalIntegrable
     (h1.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
    have hj1 : IntervalIntegrable (fun y : ℝ ↦ sInt (fun ζ ↦ K ζ (↑w.re + ↑y * I)) a b)
     volume z.im w.im := ContinuousOn.intervalIntegrable
     (h2.comp (by fun_prop) fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
    have hj2 : IntervalIntegrable (fun y : ℝ ↦ pInt (fun ζ ↦ K ζ (↑w.re + ↑y * I)) (b :: tail))
     volume z.im w.im := ContinuousOn.intervalIntegrable
     (h1.comp (by fun_prop) fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hj1 hj2]; ring
   simp only [pInt]; rw [hwad, hseg a b hK1, ih hK2]

private lemma continuousOn_dslope_prod {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
 (hg : DOn g U) :
 ContinuousOn (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) (U ×ˢ U) := by
 have h1 : ContinuousOn (deriv g) U := (hg.analyticOnNhd hU).deriv.continuousOn; rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
 by_cases hzw : z₀ = w₀
 · subst hzw; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
   have h4 : ∀ p ∈ ball z₀ r ×ˢ ball z₀ r, dslope g p.2 p.1 = ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2)) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · subst h; simp [dslope_same]
    · rw [dslope_of_ne _ h, slope_def_field]
      have h5 : ∀ t ∈ uIcc (0 : ℝ) 1,
       HasDerivAt (fun s : ℝ ↦ g (w + (s : ℂ) * (z - w)))
        (deriv g (w + (t : ℂ) * (z - w)) * (z - w)) t := by
       intro t ht; rw [Set.uIcc_of_le zle1] at ht; have hmem : w + (t : ℂ) * (z - w) ∈ ball z₀ r := segTrace_subset_ball hw hz ⟨t, ht, rfl⟩
       have hg' : HasDerivAt g (deriv g (w + (t : ℂ) * (z - w))) (w + (t : ℂ) * (z - w)) := (hg.differentiableAt (hU.mem_nhds (hball hmem))).hasDerivAt
       have hlin : HasDerivAt (fun s : ℝ ↦ w + (s : ℂ) * (z - w)) (z - w) t := by simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).const_add w
       exact hg'.comp t hlin
      have hint : IntervalIntegrable
       (fun t : ℝ ↦ deriv g (w + (t : ℂ) * (z - w)) * (z - w)) volume 0 1 := by
       refine (ContinuousOn.intervalIntegrable ?_).mul_const (z - w)
       rw [Set.uIcc_of_le zle1]; exact h1.comp (by fun_prop) fun t ht ↦ hball (segTrace_subset_ball hw hz ⟨t, ht, rfl⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h5 hint; simp only [ofReal_one, one_mul, add_sub_cancel, ofReal_zero, zero_mul, add_zero] at hftc
      rw [intervalIntegral.integral_mul_const] at hftc; exact (eq_div_of_mul_eq (sub_ne_zero.mpr h) hftc).symm
   have h2 : ContinuousOn
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2)))
    (closedBall z₀ (r / 2) ×ˢ closedBall z₀ (r / 2)) := by
    refine continuousOn_intervalIntegral_param
     ((isCompact_closedBall z₀ (r / 2)).prod (isCompact_closedBall z₀ (r / 2))) ?_
    refine h1.comp (f := fun p : (ℂ × ℂ) × ℝ ↦ p.1.2 + (p.2 : ℂ) * (p.1.1 - p.1.2)) (by fun_prop) ?_
    rintro ⟨⟨z, w⟩, t⟩ ⟨⟨hz, hw⟩, ht⟩; rw [Set.uIcc_of_le zle1] at ht
    exact hball (segTrace_subset_ball
     (csb (by linarith) hw) (csb (by linarith) hz) ⟨t, ht, rfl⟩)
   have hnhds : closedBall z₀ (r / 2) ×ˢ closedBall z₀ (r / 2) ∈ 𝓝 (z₀, z₀) :=
    prod_mem_nhds (closedBall_mem_nhds z₀ (half_pos hr))
     (closedBall_mem_nhds z₀ (half_pos hr))
   have hcont_at : ContinuousAt
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2))) (z₀, z₀) :=
    h2.continuousAt hnhds
   have hev : (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) =ᶠ[𝓝 (z₀, z₀)]
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2))) := by
    filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hr) (ball_mem_nhds z₀ hr)] with p hp
    exact h4 p hp
   exact (hcont_at.congr hev.symm).continuousWithinAt
 · have h3 : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
   have hev : (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) =ᶠ[𝓝 (z₀, w₀)]
    (fun p : ℂ × ℂ ↦ (g p.1 - g p.2) / (p.1 - p.2)) := by
    filter_upwards [h3.mem_nhds hzw] with p hp
    rw [dslope_of_ne _ hp, slope_def_field]
   have hg1 : ContinuousAt (fun p : ℂ × ℂ ↦ g p.1) (z₀, w₀) := (hg.continuousOn.continuousAt (hU.mem_nhds hz₀)).comp continuous_fst.continuousAt
   have hg2 : ContinuousAt (fun p : ℂ × ℂ ↦ g p.2) (z₀, w₀) := (hg.continuousOn.continuousAt (hU.mem_nhds hw₀)).comp continuous_snd.continuousAt
   have hq : ContinuousAt (fun p : ℂ × ℂ ↦ (g p.1 - g p.2) / (p.1 - p.2)) (z₀, w₀) :=
    (hg1.sub hg2).div (continuous_fst.continuousAt.sub continuous_snd.continuousAt)
     (sub_ne_zero.mpr hzw)
   exact (hq.congr hev.symm).continuousWithinAt

/-- Dixon's homological Cauchy theorem gives zero integral along a closed polyline
in an open set with connected unbounded complement. -/
private theorem dixon_cauchy_theorem {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected Uᶜ)
 (hUub : ¬Bornology.IsBounded Uᶜ) {g : ℂ → ℂ} (hg : DOn g U)
 {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) (hlU : pTr l ⊆ U) :
 pInt g l = 0 := by
 classical
 have h16 : ∀ w ∈ Uᶜ, winding l w = 0 := winding_eq_zero_on_compl hUc hUub hl hclosed hlU; let Ω : Set ℂ := {w : ℂ | w ∉ pTr l ∧ winding l w = 0}
 have hΩ_open : IsOpen Ω := by
  have hopen1 : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl; have hcont1 : ContinuousOn (fun w ↦ ‖winding l w‖) (pTr l)ᶜ := continuous_norm.comp_continuousOn (continuousOn_winding l)
  have heq : Ω = {w : ℂ | w ∈ (pTr l)ᶜ ∧ ‖winding l w‖ < 1 / 2} := by
   ext w
   simp only [Ω, mem_ofPred_eq, mem_compl_iff]; constructor
   · rintro ⟨hw, h0⟩; exact ⟨hw, by rw [h0, norm_zero]; norm_num⟩
   · rintro ⟨hw, hlt⟩; refine ⟨hw, ?_⟩; obtain ⟨n, hn⟩ := exists_int_winding hl hclosed hw; rw [hn, Complex.norm_intCast] at hlt
     have hn0 : n = 0 := by
      have h1 : |n| < 1 := by exact_mod_cast (by linarith : |(n : ℝ)| < 1)
      rcases abs_lt.mp h1 with ⟨ha, hb⟩; omega
     rw [hn, hn0, Int.cast_zero]
  rw [heq]; exact hcont1.isOpen_inter_preimage hopen1 isOpen_Iio
 have h7 : ∀ z w : ℂ, Rectangle w z = Rectangle z w := fun z w ↦ by
  ext u; simp [Rectangle, Set.uIcc_comm]
 let h : ℂ → ℂ := fun w ↦
  if w ∈ U then pInt (fun z ↦ dslope g w z) l
  else pInt (fun z ↦ g z / (z - w)) l
 have hh_U : ∀ w ∈ U, h w = pInt (fun z ↦ dslope g w z) l := fun w hw ↦ if_pos hw
 have hh_Ω : ∀ w ∈ Ω, h w = pInt (fun z ↦ g z / (z - w)) l := by
  intro w hw
  by_cases hwU : w ∈ U
  · rw [hh_U w hwU]
    have hcongr : EqOn (fun z ↦ dslope g w z) (fun z ↦ g z / (z - w) - g w * (z - w)⁻¹) (pTr l) := by intro z hz; have hne : z ≠ w := fun heq ↦ hw.1 (heq ▸ hz); dsimp only; rw [dslope_of_ne _ hne, slope_def_field]; ring
    have h8 : ContinuousOn (fun z ↦ (z - w)⁻¹) (pTr l) :=
     ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ hw.1 (sez.mp h0 ▸ hz)
    have h15 : ContinuousOn (fun z ↦ g z / (z - w)) (pTr l) :=
     (hg.continuousOn.mono hlU).div (by fun_prop) fun z hz h0 ↦ hw.1 (sez.mp h0 ▸ hz)
    have h14 : ContinuousOn (fun z ↦ g w * (z - w)⁻¹) (pTr l) := cOnC.mul h8; rw [polyIntegral_congr hcongr, polyIntegral_sub h15 h14, polyIntegral_const_mul]
    have hzero : pInt (fun z ↦ (z - w)⁻¹) l = 0 := by
     have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
     have h := hw.2; rw [winding] at h; exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero h2pi_ne)
    rw [hzero, mul_zero, sub_zero]
  · exact if_neg hwU
 have h4 : ∀ {V : Set ℂ} {K : ℂ → ℂ → ℂ} {f_h : ℂ → ℂ},
  ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ V) →
  (∀ w ∈ V, f_h w = pInt (fun ζ ↦ K ζ w) l) →
  (∀ ζ ∈ pTr l, DOn (fun u ↦ K ζ u) V) →
  IsConservativeOn f_h V := by
  intro V K f_h h3 hf_eq hK_diff z w hrect
  have hrect' : Rectangle w z ⊆ V := by rwa [h7]
  have heq1 : wedgeIntegral z w f_h = wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) l) := by
   simp only [wedgeIntegral]; congr 1
   · refine intervalIntegral.integral_congr fun x hx ↦
      hf_eq _ (hrect ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
   · congr 1
     refine intervalIntegral.integral_congr fun y hy ↦
      hf_eq _ (hrect ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  have heq2 : wedgeIntegral w z f_h = wedgeIntegral w z (fun u ↦ pInt (fun ζ ↦ K ζ u) l) := by
   simp only [wedgeIntegral]; congr 1
   · refine intervalIntegral.integral_congr fun x hx ↦
      hf_eq _ (hrect' ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
   · congr 1
     refine intervalIntegral.integral_congr fun y hy ↦
      hf_eq _ (hrect' ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  rw [← add_eq_zero_iff_eq_neg, heq1, heq2, wedgeIntegral_polyIntegral_swap (h3.mono (prod_mono Subset.rfl hrect)), wedgeIntegral_polyIntegral_swap (h3.mono (prod_mono Subset.rfl hrect'))]
  have h0 : ∀ ζ ∈ pTr l,
   wedgeIntegral z w (fun u ↦ K ζ u) + wedgeIntegral w z (fun u ↦ K ζ u) = 0 :=
   fun ζ hζ ↦ add_eq_zero_iff_eq_neg.mpr ((hK_diff ζ hζ).isConservativeOn z w hrect)
  have h10 : ∀ a b : ℂ, Rectangle a b ⊆ V → ContinuousOn (fun ζ ↦ wedgeIntegral a b (fun u ↦ K ζ u)) (pTr l) := by
   intro a b hab; have hKab := h3.mono (prod_mono Subset.rfl hab)
   refine (continuousOn_intervalIntegral_param (isCompact_polyTrace l) ?_).add
    (cOnC.mul (continuousOn_intervalIntegral_param (isCompact_polyTrace l) ?_))
   · refine hKab.comp
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, ↑p.2 + ↑a.im * I)).continuousOn) ?_
     rintro ⟨ζ, x⟩ ⟨hζ, hx⟩; exact ⟨hζ, ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩⟩
   · refine hKab.comp
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, ↑b.re + ↑p.2 * I)).continuousOn) ?_
     rintro ⟨ζ, y⟩ ⟨hζ, hy⟩; exact ⟨hζ, ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩⟩
  rw [← polyIntegral_add (h10 z w hrect) (h10 w z hrect'), polyIntegral_congr (g := fun _ ↦ 0) h0, polyIntegral_zero]
 have h9 : DOn h U := by
  have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) (pTr l ×ˢ U) := (continuousOn_dslope_prod hU hg).mono (prod_mono hlU Subset.rfl)
  have hcont : ContinuousOn h U := (continuousOn_polyIntegral_param hU h3).congr hh_U
  have h13 : IsConservativeOn h U := h4 h3 hh_U fun ζ hζ ↦ by
   have hsymm : (fun u ↦ dslope g u ζ) = dslope g ζ := by
    ext u
    by_cases heq : u = ζ
    · subst heq; simp [dslope_same]
    · rw [dslope_of_ne _ heq, dslope_of_ne _ (Ne.symm heq), slope_def_field, slope_def_field]
      have h1 : g ζ - g u = -(g u - g ζ) := by ring
      have h2 : ζ - u = -(u - ζ) := by ring
      rw [h1, h2, neg_div_neg_eq]
   rw [hsymm]; exact (Complex.differentiableOn_dslope (hU.mem_nhds (hlU hζ))).mpr hg
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨h13, hcont⟩
 have hh_diff_Ω : DOn h Ω := by
  have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ g p.1 / (p.1 - p.2)) (pTr l ×ˢ Ω) := by
   refine ((hg.continuousOn.mono hlU).comp continuous_fst.continuousOn (fun p hp ↦ hp.1)).div
    (by fun_prop) ?_
   rintro ⟨z, w⟩ ⟨hz, hw⟩ h0; exact hw.1 (sez.mp h0 ▸ hz)
  have hcont : ContinuousOn h Ω := (continuousOn_polyIntegral_param hΩ_open h3).congr hh_Ω
  have h13 : IsConservativeOn h Ω := h4 h3 hh_Ω fun ζ hζ ↦
   (dOnC _).div ((dOnC _).sub dOnI)
    fun u hu h0 ↦ hu.1 (sez.mp h0 ▸ hζ)
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ_open).mp ⟨h13, hcont⟩
 have h5 : Differentiable ℂ h := by
  intro w
  by_cases hwU : w ∈ U
  · exact h9.differentiableAt (hU.mem_nhds hwU)
  · exact hh_diff_Ω.differentiableAt (hΩ_open.mem_nhds ⟨fun hmem ↦ hwU (hlU hmem), h16 w hwU⟩)
 obtain ⟨R₀, hR₀_pos, hR₀⟩ := winding_eq_zero_of_large hl hclosed; obtain ⟨M_tr, hM_tr⟩ := (isCompact_polyTrace l).isBounded.subset_closedBall (0 : ℂ)
 obtain ⟨M_g, hM_g⟩ : ∃ M_g ≥ 0, ∀ z ∈ pTr l, ‖g z‖ ≤ M_g := by
  by_cases hne : (pTr l).Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_polyTrace l).exists_isMaxOn hne
     (continuous_norm.comp_continuousOn (hg.continuousOn.mono hlU))
    exact ⟨‖g z₀‖, nnn _, fun z hz ↦ hmax hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun z hz ↦ by simp [hne] at hz⟩
 let R₁ : ℝ := max R₀ (max M_tr 0 + 1)
 have h6 : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖h w‖ ≤ pLen l * (M_g / (‖w‖ - max M_tr 0)) := by
  intro w hw; have hwR₀ : R₀ ≤ ‖w‖ := le_trans (lml _ _) hw; have hwΩ : w ∈ Ω := hR₀ w hwR₀; rw [hh_Ω w hwΩ]
  have hden_pos : 0 < ‖w‖ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
  refine norm_polyIntegral_le fun z hz ↦ ?_
  have hzM : ‖z‖ ≤ max M_tr 0 := le_trans (mcb0.mp (hM_tr hz)) (lml _ _)
  have hzw : ‖w‖ - max M_tr 0 ≤ ‖z - w‖ := by have htri := norm_sub_norm_le w z; rw [norm_sub_rev]; linarith
  rw [norm_div]; exact div_le_div₀ hM_g.1 (hM_g.2 z hz) hden_pos hzw
 have h17 : Bornology.IsBounded (Set.range h) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) R₁).image h5.continuous).isBounded.subset_closedBall (0 : ℂ); refine isBounded_closedBall (x := (0 : ℂ)) (r := max C (pLen l * M_g)) |>.subset ?_
  rintro _ ⟨w, rfl⟩; rw [mcb0]
  by_cases hw : ‖w‖ ≤ R₁
  · exact le_trans (mcb0.mp (hC ⟨w, mcb0.mpr hw, rfl⟩))
     (lml _ _)
  · have hw1 : R₁ ≤ ‖w‖ := le_of_not_ge hw
    have h19 : 1 ≤ ‖w‖ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
    have hle : ‖h w‖ ≤ pLen l * M_g := by
     calc ‖h w‖ ≤ pLen l * (M_g / (‖w‖ - max M_tr 0)) := h6 w hw1
       _ ≤ pLen l * (M_g / 1) :=
           mll (div_le_div_of_nonneg_left hM_g.1 zlt1 h19)
             (polyLength_nonneg l)
       _ = pLen l * M_g := by rw [div_one]
    exact le_trans hle (lmr _ _)
 have h12 : ∀ w : ℂ, h w = 0 := by
  intro w; have hconst : ∀ u : ℂ, h u = h w := fun u ↦ h5.apply_eq_apply_of_bounded h17 u w; by_contra hne
  have hpos : 0 < ‖h w‖ := norm_pos_iff.mpr hne; let R₂ : ℝ := max R₁ (max M_tr 0 + pLen l * M_g / ‖h w‖ + 1); have hR₂_ge : R₁ ≤ R₂ := lml _ _
  have hR₂_norm : ‖(R₂ : ℂ)‖ = R₂ := by rw [nR, aop (by linarith [lml R₀ (max M_tr 0 + 1)])]
  have hbd := h6 (R₂ : ℂ) (by rw [hR₂_norm]; exact hR₂_ge); rw [hconst (R₂ : ℂ), hR₂_norm] at hbd
  have hden_pos : 0 < R₂ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
  have hgt : pLen l * M_g / ‖h w‖ < R₂ - max M_tr 0 := by linarith [lmr R₁ (max M_tr 0 + pLen l * M_g / ‖h w‖ + 1)]
  have hlt : pLen l * (M_g / (R₂ - max M_tr 0)) < ‖h w‖ := by
   rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
   have h1 : pLen l * M_g < (R₂ - max M_tr 0) * ‖h w‖ := by rwa [div_lt_iff₀ hpos] at hgt
   linarith
  linarith
 by_contra hne
 have hpos : 0 < ‖pInt g l‖ := norm_pos_iff.mpr hne; let R₃ : ℝ := max R₁ (max M_tr 0 + pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ + 1); have hR₃_ge : R₁ ≤ R₃ := lml _ _
 have hR₃_norm : ‖(R₃ : ℂ)‖ = R₃ := by rw [nR, aop (by linarith [lml R₀ (max M_tr 0 + 1)])]
 have hwΩ : (R₃ : ℂ) ∈ Ω := hR₀ (R₃ : ℂ) (by rw [hR₃_norm]; exact le_trans (lml _ _) hR₃_ge)
 have h18 : (-(R₃ : ℂ)) * h (R₃ : ℂ) = 0 := by rw [h12, mul_zero]
 rw [hh_Ω (R₃ : ℂ) hwΩ, ← polyIntegral_const_mul] at h18
 have h11 : pInt g l = pInt (fun z ↦ g z - (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ)))) l := by
  have hc1 : ContinuousOn g (pTr l) := hg.continuousOn.mono hlU
  have hc2 : ContinuousOn (fun z ↦ (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ)))) (pTr l) :=
   cOnC.mul (hc1.div (by fun_prop) fun z hz h0 ↦ hwΩ.1 (sez.mp h0 ▸ hz))
  rw [polyIntegral_sub hc1 hc2, h18, sub_zero]
 have hden_pos : 0 < R₃ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
 have hbound : ‖pInt g l‖ ≤ pLen l * (M_g * max M_tr 0 / (R₃ - max M_tr 0)) := by
  rw [h11]; refine norm_polyIntegral_le fun z hz ↦ ?_; have hzne : z - (R₃ : ℂ) ≠ 0 := fun h0 ↦ hwΩ.1 (sez.mp h0 ▸ hz)
  have hsimp : g z - (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ))) = g z * z / (z - (R₃ : ℂ)) := by field_simp [hzne]; ring
  rw [hsimp, norm_div, norm_mul]; have hzM : ‖z‖ ≤ max M_tr 0 := le_trans (mcb0.mp (hM_tr hz)) (lml _ _)
  have hzw : R₃ - max M_tr 0 ≤ ‖z - (R₃ : ℂ)‖ := by have htri := norm_sub_norm_le (R₃ : ℂ) z; rw [hR₃_norm] at htri; rw [norm_sub_rev]; linarith
  refine div_le_div₀ (mul_nonneg hM_g.1 (lmr M_tr 0))
   (mul_le_mul (hM_g.2 z hz) hzM (nnn _) hM_g.1) hden_pos hzw
 have hgt : pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ < R₃ - max M_tr 0 := by linarith [lmr R₁ (max M_tr 0 + pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ + 1)]
 have hlt : pLen l * (M_g * max M_tr 0 / (R₃ - max M_tr 0)) < ‖pInt g l‖ := by
  rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
  have h1 : pLen l * (M_g * max M_tr 0) < (R₃ - max M_tr 0) * ‖pInt g l‖ := by rwa [div_lt_iff₀ hpos] at hgt
  linarith
 linarith

private theorem exists_primitive_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {g : ℂ → ℂ} (hg : DOn g U) :
 ∃ G : ℂ → ℂ, DOn G U ∧ ∀ z ∈ U, deriv G z = g z := by
 classical
 obtain ⟨z₀, hz₀⟩ := hUconn.nonempty; let R : Set ℂ := {z ∈ U | ∃ l : List ℂ, ∃ hl : l ≠ [], l.head hl = z₀ ∧ l.getLast hl = z ∧ pTr l ⊆ U}
 have hR_open : IsOpen R := by
  rw [Metric.isOpen_iff]; rintro z ⟨hzU, l, hl, hhead, hlast, hlU⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
  obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [z] := by
   refine ⟨l.dropLast, ?_⟩
   rw [← hlast]; exact (List.dropLast_append_getLast hl).symm
  let lw : List ℂ := l' ++ z :: [w]
  have hlw : lw ≠ [] := by simp [lw]
  have h14 : lw.head hlw = z₀ := by
   cases l' with
   | nil => simp [lw] at *; simpa [hl'] using hhead
   | cons a rest => simp [lw] at *; simpa [hl'] using hhead
  have h13 : lw.getLast hlw = w := by simp [lw]
  have h10 : pTr lw ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, union_empty]; exact (segTrace_subset_ball (mbs hr) hw).trans hball
  exact ⟨lw, hlw, h14, h13, h10⟩
 have h15 : IsOpen (U \ R) := by
  rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzR⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, fun hwR ↦ hzR ?_⟩⟩; obtain ⟨_, l, hl, hhead, hlast, hlU⟩ := hwR
  obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [w] := by
   refine ⟨l.dropLast, ?_⟩
   rw [← hlast]; exact (List.dropLast_append_getLast hl).symm
  let lz : List ℂ := l' ++ w :: [z]
  have hlz : lz ≠ [] := by simp [lz]
  have h12 : lz.head hlz = z₀ := by
   cases l' with
   | nil => simp [lz] at *; simpa [hl'] using hhead
   | cons a rest => simp [lz] at *; simpa [hl'] using hhead
  have h11 : lz.getLast hlz = z := by simp [lz]
  have h9 : pTr lz ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, union_empty]; exact (segTrace_subset_ball hw (mbs hr)).trans hball
  exact ⟨hzU, lz, hlz, h12, h11, h9⟩
 have hz₀R : z₀ ∈ R := ⟨hz₀, [z₀], List.cons_ne_nil _ _, rfl, rfl, by simp [pTr]⟩
 have h3 : U ⊆ R := by
  intro z hz; by_contra hzR
  have hne := hUconn.isPreconnected R (U \ R) hR_open h15
   (fun w hw ↦ by by_cases h : w ∈ R; exact Or.inl h; exact Or.inr ⟨hw, h⟩)
   ⟨z₀, hz₀, hz₀R⟩ ⟨z, hz, hz, hzR⟩
  obtain ⟨w, _, hwR, _, hwnR⟩ := hne; exact hwnR hwR
 have h16 : ∀ {z : ℂ} {l₁ l₂ : List ℂ} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
  l₁.head hl₁ = z₀ → l₁.getLast hl₁ = z → pTr l₁ ⊆ U →
  l₂.head hl₂ = z₀ → l₂.getLast hl₂ = z → pTr l₂ ⊆ U →
  pInt g l₁ = pInt g l₂ := by
  intro z l₁ l₂ hl₁ hl₂ hh₁ ht₁ hU₁ hh₂ ht₂ hU₂; obtain ⟨l₁', hl₁'⟩ : ∃ l₁', l₁ = l₁' ++ [z] := ⟨l₁.dropLast, by rw [← ht₁]; exact (List.dropLast_append_getLast hl₁).symm⟩
  obtain ⟨l₂', hl₂'⟩ : ∃ l₂', l₂.reverse = z :: l₂' := by
   have hne : l₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hl₂; refine ⟨l₂.reverse.tail, ?_⟩
   have hh : l₂.reverse.head hne = z := by rw [List.head_reverse]; exact ht₂
   rw [← hh]; exact (List.cons_head_tail hne).symm
  let loop : List ℂ := l₁' ++ z :: l₂'
  have h2 : loop ≠ [] := by simp [loop]
  have h7 : loop.head h2 = z₀ := by
   cases l₁' with
   | nil => simp [loop] at *; simpa [hl₁'] using hh₁
   | cons a rest => simp [loop] at *; simpa [hl₁'] using hh₁
  have h6 : loop.getLast h2 = z₀ := by
   have h4 : l₂.reverse.getLast (List.reverse_ne_nil_iff.mpr hl₂) = z₀ := by rw [List.getLast_reverse]; exact hh₂
   cases l₂' with
   | nil =>
    have : l₂.reverse = [z] := hl₂'
    have h17 : z = z₀ := by simpa [this] using h4
    simp [loop, h17]
   | cons a rest =>
    have h1 : (z :: a :: rest).getLast (List.cons_ne_nil _ _) = z₀ := by simpa [hl₂'] using h4
    simpa [loop] using h1
  have h5 : pTr loop ⊆ U := by rw [polyTrace_append_cons, ← hl₁', ← hl₂', polyTrace_reverse]; exact union_subset hU₁ hU₂
  have hzero := dixon_cauchy_theorem hU hUc hUub hg h2 (h7.trans h6.symm) h5; rw [polyIntegral_append_cons, ← hl₁', ← hl₂', polyIntegral_reverse] at hzero; exact sez.mp (by linear_combination hzero)
 let G : ℂ → ℂ := fun z ↦
  if hz : z ∈ U then pInt g (h3 hz).2.choose else 0
 have hG_eq : ∀ {z : ℂ} (l : List ℂ) (hl : l ≠ []),
  l.head hl = z₀ → l.getLast hl = z → pTr l ⊆ U → z ∈ U →
  G z = pInt g l := by
  intro z l hl hh ht hlU hzU; simp only [G, dif_pos hzU]; obtain ⟨hlc, hhc, htc, hUc'⟩ := (h3 hzU).2.choose_spec; exact h16 hlc hl hhc htc hUc' hh ht hlU
 have hG_deriv : ∀ z ∈ U, HasDerivAt G (g z) z := by
  intro z hz; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨_, l, hl, hh, ht, hlU⟩ := h3 hz; obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [z] := ⟨l.dropLast, by rw [← ht]; exact (List.dropLast_append_getLast hl).symm⟩
  have hG_diff : ∀ w ∈ ball z r, G w - G z = sInt g z w := by
   intro w hw; let lw : List ℂ := l' ++ z :: [w]
   have hlw : lw ≠ [] := by simp [lw]
   have h19 : lw.head hlw = z₀ := by
    cases l' with
    | nil => simp [lw] at *; simpa [hl'] using hh
    | cons a rest => simp [lw] at *; simpa [hl'] using hh
   have h18 : lw.getLast hlw = w := by simp [lw]
   have h20 : pTr lw ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, Set.union_empty]; exact (segTrace_subset_ball (mbs hr) hw).trans hball
   rw [hG_eq lw hlw h19 h18 h20 (hball hw), hG_eq l hl hh ht hlU hz, polyIntegral_append_cons, ← hl']; simp [pInt]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc; have hcont : ContinuousAt g z := hg.continuousOn.continuousAt (hU.mem_nhds hz); obtain ⟨δ, hδ, hδ_bound⟩ := continuousAt_iff.mp hcont c hc
  filter_upwards [ball_mem_nhds z (lt_min hr hδ)] with w hw
  have hw_r : w ∈ ball z r := bsb (min_le_left _ _) hw; have hw_δ : dist w z < δ := lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _); rw [hG_diff w hw_r]
  have h8 : (w - z) • g z = sInt (fun _ ↦ g z) z w := by simp [sInt, smul_eq_mul]
  rw [h8, ← segIntegral_sub (hg.continuousOn.mono ((segTrace_subset_ball (mbs hr) hw_r).trans hball)) cOnC]
  have hle : ‖sInt (fun u ↦ g u - g z) z w‖ ≤ ‖w - z‖ * c := by
   refine norm_segIntegral_le fun u hu ↦ ?_
   rcases hu with ⟨t, ⟨ht0, ht1⟩, rfl⟩
   have hdu : dist (z + (t : ℂ) * (w - z)) z < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, nR, aonn ht0]
    calc t * ‖w - z‖ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right ht1 (nnn _)
      _ = dist w z := by rw [one_mul, dist_eq_norm]
      _ < δ := hw_δ
   rw [← dist_eq_norm]; exact (hδ_bound hdu).le
  simpa [mul_comm] using hle
 exact ⟨G, fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ (hG_deriv z hz).deriv⟩

private theorem exists_holomorphic_log_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
 ∃ L : ℂ → ℂ, DOn L U ∧ ∀ z ∈ U, exp (L z) = f z := by
 have hdf : DOn (deriv f) U := (hf.analyticOnNhd hU).deriv.differentiableOn; have hq : DOn (fun z ↦ deriv f z / f z) U := hdf.div hf hf0
 obtain ⟨G, hG_diff, hG_deriv⟩ := exists_primitive_of_compl_connected_unbounded hU hUconn hUc hUub hq; let φ : ℂ → ℂ := fun z ↦ f z * exp (-G z)
 have hφ_deriv : ∀ z ∈ U, HasDerivAt φ 0 z := by
  intro z hz; have hf' : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hG' : HasDerivAt G (deriv f z / f z) z := by rw [← hG_deriv z hz]; exact (hG_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hexp' := hG'.neg.cexp; refine (hf'.fun_mul hexp').congr_deriv ?_; have hne := hf0 z hz; field_simp [hne]; ring
 obtain ⟨z₀, hz₀⟩ := hUconn.nonempty
 have hφ_const : ∀ z ∈ U, φ z = φ z₀ := by
  have hopen1 : IsOpen {z ∈ U | φ z = φ z₀} := by
   rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzeq⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
   have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball z r)
    (fun u hu ↦ (hφ_deriv u (hball hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
     have h := (hφ_deriv u (hball hu)).hasFDerivAt.hasFDerivWithinAt (s := ball z r); rw [h.fderivWithin (iob.uniqueDiffOn u hu)]
     ext; simp)
    (mbs hr) hw
   rw [← hconst, hzeq]
  have hφ_cont : ContinuousOn φ U := fun z hz ↦ (hφ_deriv z hz).differentiableAt.continuousAt.continuousWithinAt; have h3 : IsOpen {z ∈ U | φ z ≠ φ z₀} := hφ_cont.isOpen_inter_preimage hU isOpen_ne
  intro z hz; by_contra hne
  have hcap := hUconn.isPreconnected _ _ hopen1 h3
   (fun w hw ↦ by by_cases h : φ w = φ z₀; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
   ⟨z₀, hz₀, hz₀, rfl⟩ ⟨z, hz, hz, hne⟩
  obtain ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hcap; exact h2 h1
 have hφ0_ne : φ z₀ ≠ 0 := mul_ne_zero (hf0 z₀ hz₀) (exp_ne_zero _); refine ⟨fun z ↦ G z + log (φ z₀), hG_diff.add (dOnC _), fun z hz ↦ ?_⟩; rw [exp_add, exp_log hφ0_ne]; have h := hφ_const z hz; dsimp only [φ] at h
 calc exp (G z) * (f z₀ * exp (-G z₀))
     = exp (G z) * (f z * exp (-G z)) := by rw [← h]
   _ = f z * (exp (G z) * exp (-G z)) := by ring
   _ = f z := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

private theorem exists_holomorphic_sqrt_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
 ∃ s : ℂ → ℂ, DOn s U ∧ ∀ z ∈ U, s z ^ 2 = f z := by
 obtain ⟨L, hL_diff, hL_eq⟩ := exists_holomorphic_log_of_compl_connected_unbounded hU hUconn hUc hUub hf hf0; refine ⟨fun z ↦ exp (L z / 2), (hL_diff.div_const 2).cexp, fun z hz ↦ ?_⟩
 rw [sq, ← exp_add, add_halves, hL_eq z hz]

private lemma deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
 (hf : DOn f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
 deriv f z₀ ≠ 0 := by
 intro hderiv0; have hfan : AnalyticAt ℂ (fun z ↦ f z - f z₀) z₀ := (hf.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
 have h3 : ¬∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := by
  intro hev; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hU.mem_nhds hz₀))
  have hmem : z₀ + ((r / 2 : ℝ) : ℂ) ∈ ball z₀ r := by rw [mem_ball_iff_norm, add_sub_cancel_left, nR, aop (half_pos hr)]; linarith
  have ⟨hsub0, hz1U⟩ := hball _ hmem; have hEq := hinj hz1U hz₀ (sez.mp hsub0)
  have hne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
  exact hne (add_left_cancel (show z₀ + ((r / 2 : ℝ) : ℂ) = z₀ + 0 by simpa using hEq))
 obtain ⟨n, g, hg_an, hg0, heq⟩ := (hfan.exists_eventuallyEq_pow_smul_nonzero_iff).mpr h3
 have hn0 : n ≠ 0 := by intro h0; subst h0; have := heq.self_of_nhds; simp at this; exact hg0 this.symm
 have hn1 : n ≠ 1 := by
  intro h1; subst h1
  have hdg : HasDerivAt (fun z ↦ (z - z₀) ^ 1 • g z) (g z₀) z₀ := by
   have hsub : HasDerivAt (fun z ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀; have hmul := hsub.fun_mul hg_an.differentiableAt.hasDerivAt
   have hfun : (fun z : ℂ ↦ (z - z₀) ^ 1 • g z) = fun z ↦ (z - z₀) * g z := by ext z; simp [smul_eq_mul]
   rw [hfun]; exact hmul.congr_deriv (by simp)
  have hdf0 : HasDerivAt (fun z ↦ f z - f z₀) 0 z₀ := by simpa [hderiv0] using (hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.sub_const (f z₀)
  have h4 := hdf0.unique (hdg.congr_of_eventuallyEq heq); exact hg0 h4.symm
 have hn2 : 2 ≤ n := by omega
 have hg_cont : ContinuousAt g z₀ := hg_an.continuousAt
 have h8 : ∀ᶠ z in 𝓝 z₀, ‖g z / g z₀ - 1‖ < 1 / 2 := by
  have h1 : ContinuousAt (fun z ↦ ‖g z / g z₀ - 1‖) z₀ := continuous_norm.continuousAt.comp ((hg_cont.div_const (g z₀)).sub continuousAt_const)
  have h0 : ‖g z₀ / g z₀ - 1‖ < 1 / 2 := by rw [div_self hg0, sub_self, norm_zero]; norm_num
  exact h1.eventually (gt_mem_nhds h0)
 have hall : ∀ᶠ z in 𝓝 z₀, ((z ∈ U ∧ f z - f z₀ = (z - z₀) ^ n • g z) ∧ ‖g z / g z₀ - 1‖ < 1 / 2) ∧ AnalyticAt ℂ g z :=
  (((Filter.Eventually.and (hU.mem_nhds hz₀) heq).and h8).and ((isOpen_analyticAt ℂ g).mem_nhds hg_an))
 obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall; let c : ℂ := exp (log (g z₀) / (n : ℂ))
 have h12 : c ^ n = g z₀ := by
  dsimp only [c]; rw [← exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_div_cancel₀ _ hnc, exp_log hg0]
 have h16 : c ≠ 0 := exp_ne_zero _; let k : ℂ → ℂ := fun z ↦ c * exp (log (g z / g z₀) / (n : ℂ)); let φ : ℂ → ℂ := fun z ↦ (z - z₀) * k z
 have hslit : ∀ z ∈ ball z₀ r, g z / g z₀ ∈ slitPlane := by
  intro z hz; have hlt := (hball z hz).1.2
  have hre : 0 < (g z / g z₀).re := by
   have habs : |(g z / g z₀ - 1).re| ≤ ‖g z / g z₀ - 1‖ := arln _
   have hlo := (abs_le.mp habs).1; simp only [sub_re, one_re] at hlo; linarith
  exact mem_slitPlane_iff.mpr (Or.inl hre)
 have h10 : ∀ z ∈ ball z₀ r, k z ^ n = g z := by
  intro z hz; dsimp only [k]; rw [mul_pow, h12, ← exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_div_cancel₀ _ hnc, exp_log (slitPlane_ne_zero (hslit z hz))]; exact mul_div_cancel₀ (g z) hg0
 have hφ_pow : ∀ z ∈ ball z₀ r, φ z ^ n = f z - f z₀ := by intro z hz; dsimp only [φ]; rw [mul_pow, h10 z hz]; simpa [smul_eq_mul] using (hball z hz).1.1.2.symm
 have h7 : DifferentiableAt ℂ k z₀ := by
  have h1 : DifferentiableAt ℂ (fun z ↦ g z / g z₀) z₀ := hg_an.differentiableAt.div_const (g z₀)
  exact (differentiableAt_const c).mul
   (((h1.clog (hslit z₀ (mbs hr))).div_const (n : ℂ)).cexp)
 have hφ_strict : HasStrictDerivAt φ (k z₀) z₀ := by
  have h15 : AnalyticAt ℂ k z₀ := by
   have h5 : DOn k (ball z₀ r) := by
    intro z hz; have hg_d : DifferentiableAt ℂ g z := (hball z hz).2.differentiableAt; exact (((differentiableAt_const c).mul (((hg_d.div_const (g z₀)).clog (hslit z hz)).div_const (n : ℂ)).cexp)).differentiableWithinAt
   exact h5.analyticAt (ball_mem_nhds z₀ hr)
  have hφ_an : AnalyticAt ℂ φ z₀ := (analyticAt_id.sub analyticAt_const).mul h15
  have hφ_d : HasDerivAt φ (k z₀) z₀ := by have hmul := ((hasDerivAt_id z₀).sub_const z₀).fun_mul h7.hasDerivAt; exact hmul.congr_deriv (by simp)
  rw [← hφ_d.deriv]; exact hφ_an.hasStrictDerivAt
 have h11 : k z₀ ≠ 0 := mul_ne_zero h16 (exp_ne_zero _)
 have hnhds : φ '' ball z₀ r ∈ 𝓝 (0 : ℂ) := by
  have hφ0 : φ z₀ = 0 := by simp [φ]
  rw [← hφ0, ← hφ_strict.map_nhds_eq h11]; exact Filter.image_mem_map (ball_mem_nhds z₀ hr)
 obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds; let w₁ : ℂ := ((δ / 2 : ℝ) : ℂ); let ζ : ℂ := exp ((2 * π / (n : ℝ) : ℝ) * I); let w₂ : ℂ := w₁ * ζ
 have hw₁_mem : w₁ ∈ ball (0 : ℂ) δ := by rw [mb0, nR, aop (half_pos hδ)]; linarith
 have hw₂_mem : w₂ ∈ ball (0 : ℂ) δ := by rw [mb0, norm_mul, nR, aop (half_pos hδ), neom, mul_one]; linarith
 obtain ⟨z₁, hz₁, hφ₁⟩ := hδ_sub hw₁_mem; obtain ⟨z₂, hz₂, hφ₂⟩ := hδ_sub hw₂_mem
 have hζ_ne1 : ζ ≠ 1 := by
  intro h1; obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h1; have him := congr_arg Complex.im hm
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
   show (2 * π * I : ℂ).re = 0 by simp, show (2 * π * I : ℂ).im = 2 * π by simp] at him
  have h2pi_ne : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have hmn : (m : ℝ) * (n : ℝ) = 1 := by
   have hdiv : (2 * π) / (n : ℝ) = (m : ℝ) * (2 * π) := him
   have h6 : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
   field_simp [h6] at hdiv; linarith
  have hmnZ : m * (n : ℤ) = 1 := by exact_mod_cast hmn
  have hdvd : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩; have habs := Int.le_of_dvd zlt1 hdvd; omega
 have h14 : w₁ ≠ w₂ := by
  intro heq
  have h9 : w₁ ≠ 0 := by dsimp only [w₁]; exact_mod_cast (half_pos hδ).ne'
  exact hζ_ne1 (mul_left_cancel₀ h9 (by simpa [w₂] using heq.symm))
 have h13 : z₁ ≠ z₂ := fun h ↦ h14 (by rw [← hφ₁, ← hφ₂, h])
 have hζ_pow : ζ ^ n = 1 := by
  dsimp only [ζ]; rw [← exp_nat_mul]
  have h6 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have harg : (n : ℂ) * (((2 * π / (n : ℝ) : ℝ) : ℂ) * I) = 2 * π * I := by push_cast; field_simp [h6]
  rw [harg, Complex.exp_two_pi_mul_I]
 have hf_eq : f z₁ = f z₂ := by have h1 := hφ_pow z₁ hz₁; have h2 := hφ_pow z₂ hz₂; rw [hφ₁] at h1; rw [hφ₂, mul_pow, hζ_pow, mul_one] at h2; exact sub_left_inj.mp (h1.symm.trans h2)
 exact h13 (hinj (hball z₁ hz₁).1.1.1 (hball z₂ hz₂).1.1.1 hf_eq)

private lemma open_image_and_invFunOn_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
 (hf : DOn f U) (hinj : InjOn f U) :
 IsOpen (f '' U) ∧
 DOn (Function.invFunOn f U) (f '' U) ∧
 (∀ z ∈ U, deriv (Function.invFunOn f U) (f z) = (deriv f z)⁻¹) := by
 have hstrict : ∀ z ∈ U, HasStrictDerivAt f (deriv f z) z := fun z hz ↦ (hf.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt; have hne : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz ↦ deriv_ne_zero_of_injOn hU hf hinj hz
 have hopen : IsOpen (f '' U) := by rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩; rw [← (hstrict z hz).map_nhds_eq (hne z hz)]; exact Filter.image_mem_map (hU.mem_nhds hz)
 have hinv_d : ∀ z ∈ U, HasStrictDerivAt (Function.invFunOn f U) (deriv f z)⁻¹ (f z) := by
  intro z hz; refine (hstrict z hz).to_local_left_inverse (hne z hz) ?_; filter_upwards [hU.mem_nhds hz] with x hx; exact hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
 refine ⟨hopen, ?_, fun z hz ↦ (hinv_d z hz).hasDerivAt.deriv⟩
 rintro _ ⟨z, hz, rfl⟩; exact (hinv_d z hz).hasDerivAt.differentiableAt.differentiableWithinAt

private theorem montel_subseq {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
 (hF_diff : ∀ n, DOn (F n) U) (hF_bdd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ M) :
 ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ TendstoLocallyUniformlyOn (F ∘ φ) f atTop U := by
 classical
 obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℚ × ℚ); let q : ℕ → ℂ := fun k ↦ ((e k).1 : ℂ) + ((e k).2 : ℂ) * I
 have h11 : ∀ (z : ℂ) (ε : ℝ), 0 < ε → ∃ k : ℕ, q k ∈ ball z ε := by
  intro z ε hε; obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith); obtain ⟨k, hk⟩ := he_surj (a, b); refine ⟨k, ?_⟩; rw [mem_ball_iff_norm]
  have hre : (q k - z).re = (a : ℝ) - z.re := by simp [q, hk]
  have him : (q k - z).im = (b : ℝ) - z.im := by simp [q, hk]
  have h1 : |(q k - z).re| < ε / 2 := by rw [hre, abs_lt]; constructor <;> linarith
  have h2 : |(q k - z).im| < ε / 2 := by rw [him, abs_lt]; constructor <;> linarith
  have hle : ‖q k - z‖ ≤ |(q k - z).re| + |(q k - z).im| := Complex.norm_le_abs_re_add_abs_im _
  linarith
 have hstep : ∀ (k : ℕ) (s : {a : ℕ → ℕ // StrictMono a}), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (q k ∈ U → ∃ c : ℂ, Tendsto (fun n ↦ F (s.1 (ψ n)) (q k)) atTop (𝓝 c)) := by
  intro k s
  by_cases hqk : q k ∈ U
  · obtain ⟨c, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
     (x := fun n ↦ F (s.1 n) (q k)) fun n ↦ mcb0.mpr (hF_bdd (s.1 n) (q k) hqk)
    exact ⟨ψ, hψ_mono, fun _ ↦ ⟨c, hψ_tend⟩⟩
  · exact ⟨id, strictMono_id, fun h ↦ absurd h hqk⟩
 let sub : ℕ → {a : ℕ → ℕ // StrictMono a} :=
  Nat.rec ⟨id, strictMono_id⟩ fun k s ↦ ⟨s.1 ∘ (hstep k s).choose, s.2.comp (hstep k s).choose_spec.1⟩
 have h8 : ∀ k d : ℕ, ∃ α : ℕ → ℕ, StrictMono α ∧ (sub (k + d)).1 = (sub k).1 ∘ α := by
  intro k d
  induction d with
  | zero => exact ⟨id, strictMono_id, rfl⟩
  | succ d ih =>
   obtain ⟨α, hα_mono, hα_eq⟩ := ih; have h14 : (sub (k + (d + 1))).1 = (sub (k + d)).1 ∘ (hstep (k + d) (sub (k + d))).choose := rfl
   exact ⟨α ∘ (hstep (k + d) (sub (k + d))).choose, hα_mono.comp (hstep (k + d) (sub (k + d))).choose_spec.1,
    by rw [h14]; ext m; exact congr_fun hα_eq _⟩
 let φ : ℕ → ℕ := fun n ↦ (sub n).1 n
 have hφ_mono : StrictMono φ := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [φ]; have h14 : (sub (n + 1)).1 (n + 1) = (sub n).1 ((hstep n (sub n)).choose (n + 1)) := rfl; rw [h14]; apply (sub n).2
  have hge : n + 1 ≤ (hstep n (sub n)).choose (n + 1) := (hstep n (sub n)).choose_spec.1.id_le (n + 1); omega
 have hφ_conv_q : ∀ k : ℕ, q k ∈ U → ∃ c : ℂ, Tendsto (fun n ↦ F (φ n) (q k)) atTop (𝓝 c) := by
  intro k hqk; obtain ⟨c, hc⟩ := (hstep k (sub k)).choose_spec.2 hqk; refine ⟨c, ?_⟩; rw [Metric.tendsto_atTop] at hc ⊢; intro ε hε; obtain ⟨N, hN⟩ := hc ε hε; refine ⟨max N (k + 1), fun n hn ↦ ?_⟩
  have hnk : k + 1 ≤ n := le_of_max_le_right hn; obtain ⟨α, hα_mono, hα_eq⟩ := h8 (k + 1) (n - (k + 1))
  have hkn : k + 1 + (n - (k + 1)) = n := by omega
  rw [hkn] at hα_eq; have hφn : φ n = (sub (k + 1)).1 (α n) := congr_fun hα_eq n; rw [hφn]; have hgeN : N ≤ α n := le_trans (le_of_max_le_left hn) (hα_mono.id_le n); exact hN (α n) hgeN
 have hlip : ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z (2 * r) ⊆ U →
  ∀ (n : ℕ) (w₁ w₂ : ℂ), w₁ ∈ closedBall z r → w₂ ∈ closedBall z r →
   ‖F n w₁ - F n w₂‖ ≤ (M / r) * ‖w₁ - w₂‖ := by
  intro z r hr h2r n w₁ w₂ hw₁ hw₂
  have h10 : ∀ w ∈ closedBall z r, ‖deriv (F n) w‖ ≤ M / r := by
   intro w hw
   have h15 : closedBall w r ⊆ U := by
    refine Subset.trans ?_ h2r
    intro u hu; rw [mem_closedBall] at hw hu ⊢
    calc dist u z ≤ dist u w + dist w z := dist_triangle u w z
      _ ≤ r + r := add_le_add hu hw
      _ = 2 * r := by ring
   rw [← cderiv_eq_deriv hU (hF_diff n) hr h15]; exact norm_cderiv_le hr fun u hu ↦ hF_bdd n u (h15 (sphere_subset_closedBall hu))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f := F n) (f' := deriv (F n)) (s := closedBall z r) (C := M / r)
   (fun w hw ↦ ((hF_diff n).differentiableAt (hU.mem_nhds (h2r (closedBall_subset_closedBall (by linarith) hw)))).hasDerivAt.hasDerivWithinAt)
   h10 (convex_closedBall z r) hw₂ hw₁
  simpa [mul_comm] using h
 have h5 : ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z (2 * r) ⊆ U → UniformCauchySeqOn (F ∘ φ) atTop (closedBall z r) := by
  intro z r hr h2r; rw [Metric.uniformCauchySeqOn_iff]; intro ε hε; let L : ℝ := M / r + 1
  have hL_pos : 0 < L := by positivity
  let δ : ℝ := min (r / 2) (ε / (6 * L)); have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
  have h9 : ∀ x ∈ closedBall z r, ∃ k : ℕ, q k ∈ closedBall z r ∧ dist (q k) x < δ := by
   intro x hx; let θ : ℝ := min (1 / 2) (δ / (4 * r)); have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity); have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num); let x' : ℂ := x + (θ : ℂ) * (z - x)
   have hx'_dist_z : dist x' z ≤ (1 - θ) * r := by
    have hsub : x' - z = ((1 - θ : ℝ) : ℂ) * (x - z) := by dsimp only [x']; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, nR,
     aop (by linarith), ← dist_eq_norm]
    exact mll (mem_closedBall.mp hx) (by linarith)
   have hx'_dist_x : dist x' x ≤ δ / 4 := by
    have hsub : x' - x = (θ : ℂ) * (z - x) := by dsimp only [x']; ring
    rw [dist_eq_norm, hsub, norm_mul, nR, aop hθ0, norm_sub_rev, ← dist_eq_norm]; have hle1 : θ ≤ δ / (4 * r) := min_le_right _ _; have hle2 : dist x z ≤ r := mem_closedBall.mp hx
    calc θ * dist x z ≤ (δ / (4 * r)) * r := mul_le_mul hle1 hle2 dist_nonneg (by positivity)
      _ = δ / 4 := by field_simp [hr.ne']
   let ρ : ℝ := min (θ * r) (δ / 4); have hρ_pos : 0 < ρ := lt_min (mul_pos hθ0 hr) (by positivity); obtain ⟨k, hk⟩ := h11 x' ρ hρ_pos; refine ⟨k, ?_, ?_⟩
   · rw [mem_closedBall]; have h1 : dist (q k) z ≤ dist (q k) x' + dist x' z := dist_triangle _ _ _; have h2 : dist (q k) x' < ρ := mem_ball.mp hk; have h3 : ρ ≤ θ * r := min_le_left _ _; linarith
   · have h1 : dist (q k) x ≤ dist (q k) x' + dist x' x := dist_triangle _ _ _; have h2 : dist (q k) x' < ρ := mem_ball.mp hk; have h3 : ρ ≤ δ / 4 := min_le_right _ _; linarith
  obtain ⟨s_fin, hs_sub, hs_cov⟩ := (isCompact_closedBall z r).elim_nhds_subcover
   (fun x ↦ ball x (δ / 2)) (fun x _ ↦ ball_mem_nhds x (half_pos hδ_pos))
  choose k_of hk_mem hk_dist using fun x (hx : x ∈ s_fin) ↦ h9 x (hs_sub x hx)
  have h6 : ∀ x (hx : x ∈ s_fin), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖ < ε / 3 := by
   intro x hx; have hqU : q (k_of x hx) ∈ U := h2r (closedBall_subset_closedBall (by linarith) (hk_mem x hx)); obtain ⟨c, hc⟩ := hφ_conv_q (k_of x hx) hqU; rw [Metric.tendsto_atTop] at hc
   obtain ⟨N, hN⟩ := hc (ε / 6) (by positivity); refine ⟨N, fun m n hm hn ↦ ?_⟩; have h1 := hN m hm; have h2 := hN n hn; rw [dist_eq_norm] at h1 h2
   calc ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖
       ≤ ‖F (φ m) (q (k_of x hx)) - c‖ + ‖F (φ n) (q (k_of x hx)) - c‖ := by
         have := norm_sub_le (F (φ m) (q (k_of x hx)) - c) (F (φ n) (q (k_of x hx)) - c)
         simpa using this
     _ < ε / 6 + ε / 6 := add_lt_add h1 h2
     _ = ε / 3 := by ring
  choose N_of hN_of using h6
  let N : ℕ := s_fin.attach.sup fun x ↦ N_of x.1 x.2; refine ⟨N, fun m hm n hn w hw ↦ ?_⟩; have hcov := hs_cov hw; simp only [mem_iUnion] at hcov; obtain ⟨x, hx, hwx⟩ := hcov
  have h12 : ‖w - q (k_of x hx)‖ < 2 * δ := by
   rw [← dist_eq_norm]
   have hdx : dist x (q (k_of x hx)) < δ := by rw [dist_comm]; exact hk_dist x hx
   calc dist w (q (k_of x hx)) ≤ dist w x + dist x (q (k_of x hx)) := dist_triangle _ _ _
     _ < δ / 2 + δ := add_lt_add (mem_ball.mp hwx) hdx
     _ < 2 * δ := by linarith
  have h4 : (M / r) * ‖w - q (k_of x hx)‖ < ε / 3 := by
   have h1 : M / r < L := by dsimp only [L]; linarith
   have h2 : 2 * δ ≤ ε / (3 * L) := by
    have hmin : δ ≤ ε / (6 * L) := min_le_right _ _
    calc 2 * δ ≤ 2 * (ε / (6 * L)) := by linarith
      _ = ε / (3 * L) := by field_simp [hL_pos.ne']; ring
   calc (M / r) * ‖w - q (k_of x hx)‖
       ≤ L * ‖w - q (k_of x hx)‖ := mul_le_mul_of_nonneg_right h1.le (nnn _)
     _ < L * (2 * δ) := mul_lt_mul_of_pos_left h12 hL_pos
     _ ≤ L * (ε / (3 * L)) := mll h2 hL_pos.le
     _ = ε / 3 := by field_simp [hL_pos.ne']
  have h13 : N_of x hx ≤ N := le_sup (f := fun y : {y // y ∈ s_fin} ↦ N_of y.1 y.2)
   (mem_attach s_fin ⟨x, hx⟩)
  have hmid := hN_of x hx m n (le_trans h13 hm) (le_trans h13 hn); have hl1 := (hlip hr h2r (φ m) w (q (k_of x hx)) hw (hk_mem x hx)).trans_lt h4
  have hl2 := (hlip hr h2r (φ n) w (q (k_of x hx)) hw (hk_mem x hx)).trans_lt h4; rw [dist_eq_norm]
  have htri : ‖F (φ m) w - F (φ n) w‖ ≤
   ‖F (φ m) w - F (φ m) (q (k_of x hx))‖ +
   ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖ +
   ‖F (φ n) w - F (φ n) (q (k_of x hx))‖ := by
   calc ‖F (φ m) w - F (φ n) w‖
       = ‖(F (φ m) w - F (φ m) (q (k_of x hx))) +
           ((F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))) -
            (F (φ n) w - F (φ n) (q (k_of x hx))))‖ := by congr 1; ring
     _ ≤ ‖F (φ m) w - F (φ m) (q (k_of x hx))‖ +
           ‖(F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))) -
            (F (φ n) w - F (φ n) (q (k_of x hx)))‖ := norm_add_le _ _
     _ ≤ _ := by
         have := norm_sub_le (F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx)))
           (F (φ n) w - F (φ n) (q (k_of x hx)))
         linarith
  dsimp only [Function.comp_apply]; linarith
 let f : ℂ → ℂ := fun w ↦ limUnder atTop fun n ↦ F (φ n) w; refine ⟨φ, f, hφ_mono, ?_⟩; rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]; intro K hKU hK
 have hrad : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆ U := by intro z hz; obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU z (hKU hz); exact ⟨R / 3, by positivity, (csb (by linarith)).trans hRsub⟩
 choose r_of hr_pos hr_sub using hrad
 obtain ⟨s_fin, hs_sub, hs_cov⟩ := hK.elim_nhds_subcover
  (fun z ↦ if hz : z ∈ K then ball z (r_of z hz) else ∅)
  (fun z hz ↦ by simp only [dif_pos hz]; exact ball_mem_nhds z (hr_pos z hz))
 have h7 : ∀ z (hz : z ∈ K), TendstoUniformlyOn (F ∘ φ) f atTop (closedBall z (r_of z hz)) := by
  intro z hz; have hc := h5 (hr_pos z hz) (hr_sub z hz)
  have hpt : ∀ w ∈ closedBall z (r_of z hz), Tendsto (fun n ↦ F (φ n) w) atTop (𝓝 (f w)) := by
   intro w hw; obtain ⟨c, hc_t⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hw); have hfc : f w = c := hc_t.limUnder_eq; rwa [hfc]
  rw [tendstoUniformlyOn_iff]; intro ε hε; obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc (ε / 2) (half_pos hε); rw [Filter.eventually_atTop]; refine ⟨N, fun n hn w hw ↦ ?_⟩
  have hle : dist (f w) (F (φ n) w) ≤ ε / 2 := by
   rw [dist_comm]
   exact le_of_tendsto (tendsto_const_nhds.dist (hpt w hw))
    (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN n hn m hm w hw).le⟩)
  dsimp only [Function.comp_apply]; linarith
 rw [tendstoUniformlyOn_iff]; intro ε hε
 have h6 : ∀ z (hz : z ∈ s_fin), ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ closedBall z (r_of z (hs_sub z hz)), dist (f w) (F (φ n) w) < ε := by
  intro z hz; have h := tendstoUniformlyOn_iff.mp (h7 z (hs_sub z hz)) ε hε; rw [Filter.eventually_atTop] at h; exact h
 choose N_of hN_of using h6
 let N : ℕ := s_fin.attach.sup fun x ↦ N_of x.1 x.2; rw [Filter.eventually_atTop]; refine ⟨N, fun n hn w hw ↦ ?_⟩
 have hcov := hs_cov hw; simp only [mem_iUnion] at hcov; obtain ⟨z, hz, hwz⟩ := hcov; have hzK : z ∈ K := hs_sub z hz; simp only [dif_pos hzK] at hwz
 have h13 : N_of z hz ≤ N := le_sup (f := fun y : {y // y ∈ s_fin} ↦ N_of y.1 y.2)
  (mem_attach s_fin ⟨z, hz⟩)
 exact hN_of z hz n (le_trans h13 hn) w (bscb hwz)

private theorem hurwitz_injOn_or_const {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
 (hF_diff : ∀ n, DOn (F n) U) (hF_inj : ∀ n, InjOn (F n) U)
 (htend : TendstoLocallyUniformlyOn F f atTop U) :
 InjOn f U ∨ ∃ c : ℂ, ∀ z ∈ U, f z = c := by
 by_cases hconst : ∃ c : ℂ, ∀ z ∈ U, f z = c
 · exact Or.inr hconst
 left
 have hf_diff : DOn f U := htend.differentiableOn (Eventually.of_forall hF_diff) hU; have h13 : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU; intro z₁ hz₁ z₂ hz₂ hfeq; by_contra hne
 have h9 : ∀ᶠ z in 𝓝[≠] z₂, f z ≠ f z₁ := by
  by_contra hfreq
  rw [Filter.not_eventually] at hfreq
  have hfreq' : ∃ᶠ z in 𝓝[≠] z₂, f z = f z₁ := by simpa only [not_not] using hfreq
  have h11 := h13.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
   hUconn.isPreconnected hz₂ hfreq'
  exact hconst ⟨f z₁, fun z hz ↦ h11 hz⟩
 obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU z₂ hz₂; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h9; obtain ⟨r₁, hr₁, hball₁⟩ := h9; let r : ℝ := min (r₀ / 2) (min (r₁ / 2) (‖z₁ - z₂‖ / 2))
 have hr : 0 < r := lt_min (half_pos hr₀) (lt_min (half_pos hr₁) (half_pos (norm_sub_pos_iff.mpr hne))); have h5 : closedBall z₂ r ⊆ U := (csb (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))).trans hball₀
 have hz₁_notmem : z₁ ∉ closedBall z₂ r := by intro hmem; have h1 := mem_closedBall_iff_norm.mp hmem; have h2 : r ≤ ‖z₁ - z₂‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _); linarith [norm_sub_pos_iff.mpr hne]
 have h7 : ∀ z ∈ sphere z₂ r, f z ≠ f z₁ := by
  intro z hz
  have h1 : z ∈ ball z₂ r₁ := by rw [mem_ball, mem_sphere.mp hz]; exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₁)
  exact hball₁ z h1 (ne_of_mem_sphere hz hr.ne')
 obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere z₂ r).exists_isMinOn
  (NormedSpace.sphere_nonempty.mpr hr.le)
  (continuous_norm.comp_continuousOn ((hf_diff.continuousOn.mono (sphere_subset_closedBall.trans h5)).sub cOnC))
 let m : ℝ := ‖f z_min - f z₁‖; have hm : 0 < m := norm_sub_pos_iff.mpr (h7 z_min hz_min)
 have h8 := tendstoUniformlyOn_iff.mp
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp htend (closedBall z₂ r) h5 (isCompact_closedBall z₂ r))
  (m / 4) (by positivity)
 have ht1 := Metric.tendsto_atTop.mp (htend.tendsto_at hz₁) (m / 4) (by positivity); have ht2 := Metric.tendsto_atTop.mp (htend.tendsto_at hz₂) (m / 4) (by positivity)
 rw [Filter.eventually_atTop] at h8; obtain ⟨N₁, hN₁⟩ := h8; obtain ⟨N₂, hN₂⟩ := ht1; obtain ⟨N₃, hN₃⟩ := ht2
 let n : ℕ := max N₁ (max N₂ N₃); have h1 := hN₁ n (lml _ _); have h2 := hN₂ n (le_trans (lml _ _) (lmr _ _)); have h3 := hN₃ n (le_trans (lmr _ _) (lmr _ _))
 rw [dist_eq_norm] at h2 h3; have h6 : ∀ z ∈ closedBall z₂ r, F n z - F n z₁ ≠ 0 := fun z hz h0 ↦ hz₁_notmem (hF_inj n (h5 hz) hz₁ (sez.mp h0) ▸ hz)
 have h4 : DiffContOnCl ℂ (fun z ↦ (F n z - F n z₁)⁻¹) (ball z₂ r) := by
  have hd : DOn (fun z ↦ (F n z - F n z₁)⁻¹) (closedBall z₂ r) := (((hF_diff n).mono h5).sub (dOnC _)).inv h6; exact ⟨hd.mono bscb, by rw [closure_ball z₂ hr.ne']; exact hd.continuousOn⟩
 have h10 : ∀ z ∈ frontier (ball z₂ r), ‖(F n z - F n z₁)⁻¹‖ ≤ 2 / m := by
  intro z hz; rw [frontier_ball z₂ hr.ne'] at hz; have hfz : m ≤ ‖f z - f z₁‖ := hmin hz
  have hFnz : ‖f z - F n z‖ < m / 4 := by have := h1 z (sphere_subset_closedBall hz); rwa [dist_eq_norm] at this
  have hge : m / 2 ≤ ‖F n z - F n z₁‖ := by
   have htri : ‖f z - f z₁‖ ≤ ‖f z - F n z‖ + ‖F n z - F n z₁‖ + ‖F n z₁ - f z₁‖ := by
    calc ‖f z - f z₁‖ = ‖(f z - F n z) + ((F n z - F n z₁) + (F n z₁ - f z₁))‖ := by congr 1; ring
      _ ≤ ‖f z - F n z‖ + ‖(F n z - F n z₁) + (F n z₁ - f z₁)‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (F n z - F n z₁) (F n z₁ - f z₁)]
   linarith
  rw [norm_inv, show (2 : ℝ) / m = (m / 2)⁻¹ by field_simp [hm.ne']]; exact inv_anti₀ (by positivity) hge
 have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h4 h10
  (subset_closure (mbs hr))
 have hlt : ‖F n z₂ - F n z₁‖ < m / 2 := by
  calc ‖F n z₂ - F n z₁‖ = ‖(F n z₂ - f z₂) - (F n z₁ - f z₁)‖ := by rw [hfeq]; congr 1; ring
    _ ≤ ‖F n z₂ - f z₂‖ + ‖F n z₁ - f z₁‖ := norm_sub_le _ _
    _ < m / 4 + m / 4 := add_lt_add h3 h2
    _ = m / 2 := by ring
 have h12 : 0 < ‖F n z₂ - F n z₁‖ := norm_pos_iff.mpr (h6 z₂ (mem_closedBall_self hr.le)); rw [norm_inv, inv_le_iff_one_le_mul₀ h12] at hmax
 have hcontr : (1 : ℝ) < (2 / m) * (m / 2) := by
  have : (2 / m) * ‖F n z₂ - F n z₁‖ < (2 / m) * (m / 2) :=
   mul_lt_mul_of_pos_left hlt (by positivity)
  linarith
 have h1 : (2 / m) * (m / 2) = 1 := by field_simp [hm.ne']
 linarith

private noncomputable def dAut (a z : ℂ) : ℂ := (z - a) / (1 - starRingEnd ℂ a * z)

private lemma diskAut_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 1 - starRingEnd ℂ a * z ≠ 0 := by
 intro h0
 have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [← sez.mp h0, norm_one]
 rw [norm_mul, Complex.norm_conj] at h1; nlinarith [nnn a, nnn z]

private lemma diskAut_mapsTo {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (dAut a) (ball 0 1) (ball 0 1) := by
 intro z hz; rw [mb0] at hz ⊢; have hden := diskAut_den_ne_zero ha hz; have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr hden; rw [dAut, norm_div, div_lt_one hden_pos]
 have hsq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]; ring
 have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
  mul_pos (by nlinarith [nnn a]) (by nlinarith [nnn z])
 nlinarith [nnn (z - a), nnn (1 - starRingEnd ℂ a * z)]

private lemma diskAut_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 dAut (-a) (dAut a z) = z := by
 have h1 := diskAut_den_ne_zero ha hz; have ha1 : 1 - starRingEnd ℂ a * a ≠ 0 := diskAut_den_ne_zero ha ha; dsimp only [dAut]; rw [map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
 have hnum : (z - a) / (1 - starRingEnd ℂ a * z) + a = z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by rw [div_add' _ _ _ h1]; congr 1; ring
 have hden : 1 + starRingEnd ℂ a * ((z - a) / (1 - starRingEnd ℂ a * z)) = (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by rw [mul_div_assoc', add_div' _ _ _ h1]; congr 1; ring
 rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ z ha1]

private lemma diskAut_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (dAut a) (ball 0 1) := by intro z₁ hz₁ z₂ hz₂ heq; rw [mb0] at hz₁ hz₂; have h := congr_arg (dAut (-a)) heq; rwa [diskAut_inv ha hz₁, diskAut_inv ha hz₂] at h

private lemma diskAut_hasDerivAt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 HasDerivAt (dAut a) ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
 have hden := diskAut_den_ne_zero ha hz; have h1 : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
 have h2 : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-starRingEnd ℂ a) z := by simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub 1
 refine (h1.div h2 hden).congr_deriv ?_
 have hca : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ofReal_pow]
 congr 1
 linear_combination -hca

private lemma diskAut_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) :
 DOn (dAut a) (ball 0 1) :=
 fun _ hz ↦ (diskAut_hasDerivAt ha (mb0.mp hz)).differentiableAt.differentiableWithinAt

/-- An open connected plane set with connected unbounded complement admits a Riemann map
sending a given base point to zero with positive real derivative. -/
private theorem exists_riemann_map {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
 ∃ (ψ F : ℂ → ℂ),
  DOn ψ U ∧ MapsTo ψ U (ball 0 1) ∧ InjOn ψ U ∧
  ψ z₀ = 0 ∧ 0 < (deriv ψ z₀).re ∧ (deriv ψ z₀).im = 0 ∧
  DOn F (ball 0 1) ∧ MapsTo F (ball 0 1) U ∧ InjOn F (ball 0 1) ∧
  F 0 = z₀ ∧ 0 < (deriv F 0).re ∧ (deriv F 0).im = 0 ∧
  (∀ z ∈ U, F (ψ z) = z) ∧ (∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w) := by
 let ℱ : Set (ℂ → ℂ) := {f | DOn f U ∧ MapsTo f U (ball 0 1) ∧ InjOn f U ∧ f z₀ = 0}
 have hℱ_nonempty : ∃ φ₀ ∈ ℱ, deriv φ₀ z₀ ≠ 0 := by
  obtain ⟨a, ha⟩ := hUc.nonempty
  obtain ⟨s, hs_diff, hs_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded hU hUconn hUc hUub
   (f := fun z ↦ z - a) (dOnI.sub (dOnC a))
   fun z hz h0 ↦ ha (sez.mp h0 ▸ hz)
  have h8 : InjOn s U := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := hs_sq z₁ hz₁; have h2 := hs_sq z₂ hz₂; rw [heq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
  have h11 : IsOpen (s '' U) := (open_image_and_invFunOn_differentiableOn hU hs_diff h8).1; obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp h11 (s z₀) ⟨z₀, hz₀, rfl⟩
  have hdisj : ∀ z ∈ U, δ ≤ ‖s z + s z₀‖ := by
   intro z hz; by_contra hlt; push Not at hlt
   have hmem : -s z ∈ ball (s z₀) δ := by
    rw [mem_ball_iff_norm]
    have heq : -s z - s z₀ = -(s z + s z₀) := by ring
    rw [heq, norm_neg]; exact hlt
   obtain ⟨w, hw, hsw⟩ := hδ_sub hmem
   have h9 : w = z := by have h1 := hs_sq w hw; have h2 := hs_sq z hz; rw [hsw, neg_sq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
   rw [h9] at hsw
   have hsz0 : s z = 0 := by
    have : (2 : ℂ) * s z = 0 := by linear_combination hsw
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
   have hza : z - a = 0 := by rw [← hs_sq z hz, hsz0, zero_pow two_ne_zero]
   exact ha (sez.mp hza ▸ hz)
  let h : ℂ → ℂ := fun z ↦ ((δ / 2 : ℝ) : ℂ) / (s z + s z₀)
  have hh_diff : DOn h U :=
   (dOnC _).div (hs_diff.add (dOnC _)) fun z hz h0 ↦ by
    have := hdisj z hz; rw [h0, norm_zero] at this; linarith
  have h3 : MapsTo h U (ball 0 1) := by intro z hz; rw [mb0, norm_div, nR, aop (half_pos hδ)]; rw [div_lt_one (lt_of_lt_of_le hδ (hdisj z hz))]; linarith [hdisj z hz]
  have hh_inj : InjOn h U := by
   intro z₁ hz₁ z₂ hz₂ heq
   have hne1 : s z₁ + s z₀ ≠ 0 := fun h0 ↦ by have := hdisj z₁ hz₁; rw [h0, norm_zero] at this; linarith
   have hne2 : s z₂ + s z₀ ≠ 0 := fun h0 ↦ by have := hdisj z₂ hz₂; rw [h0, norm_zero] at this; linarith
   have hδc : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hδ).ne'
   have hinv := mul_left_cancel₀ hδc (by simpa [h, div_eq_mul_inv] using heq); exact h8 hz₁ hz₂ hinv
  let b := h z₀; have hb : ‖b‖ < 1 := mb0.mp (h3 hz₀); let φ₀ := dAut b ∘ h; have hφ₀_diff : DOn φ₀ U := (diskAut_differentiableOn hb).comp hh_diff h3
  have hφ₀_maps : MapsTo φ₀ U (ball 0 1) := (diskAut_mapsTo hb).comp h3; have hφ₀_inj : InjOn φ₀ U := (diskAut_injOn hb).comp hh_inj h3
  have hφ₀_0 : φ₀ z₀ = 0 := by simp [φ₀, dAut, b]
  exact ⟨φ₀, ⟨hφ₀_diff, hφ₀_maps, hφ₀_inj, hφ₀_0⟩, deriv_ne_zero_of_injOn hU hφ₀_diff hφ₀_inj hz₀⟩
 let S_set : Set ℝ := (fun f ↦ ‖deriv f z₀‖) '' ℱ
 have hS_ne : S_set.Nonempty := by obtain ⟨φ₀, hφ₀, _⟩ := hℱ_nonempty; exact ⟨‖deriv φ₀ z₀‖, φ₀, hφ₀, rfl⟩
 obtain ⟨r₀, hr₀, hcb₀⟩ := Metric.isOpen_iff.mp hU z₀ hz₀; have hcb_sub : closedBall z₀ (r₀ / 2) ⊆ U := (csb (half_lt_self hr₀)).trans hcb₀
 have hS_bdd : BddAbove S_set := by
  refine ⟨1 / (r₀ / 2), ?_⟩
  rintro _ ⟨f, ⟨hf_diff, hf_maps, _, _⟩, rfl⟩; dsimp only
  rw [← cderiv_eq_deriv hU hf_diff (half_pos hr₀) hcb_sub]; exact norm_cderiv_le (half_pos hr₀) fun w hw ↦ (mb0.mp (hf_maps (hcb_sub (sphere_subset_closedBall hw)))).le
 let S : ℝ := sSup S_set
 have hS_pos : 0 < S := by obtain ⟨φ₀, hφ₀, hne⟩ := hℱ_nonempty; exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (le_csSup hS_bdd ⟨φ₀, hφ₀, rfl⟩)
 have hseq : ∀ n : ℕ, ∃ f ∈ ℱ, S - 1 / ((n + 1 : ℕ) : ℝ) < ‖deriv f z₀‖ := by
  intro n
  have hlt : S - 1 / ((n + 1 : ℕ) : ℝ) < S := by
   have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
   linarith
  obtain ⟨x, ⟨f, hf, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact ⟨f, hf, hx⟩
 choose fn hfn_mem hfn_gt using hseq
 obtain ⟨φ, ψ₀, hφ_mono, hψ₀_tend⟩ := montel_subseq hU zle1
  (fun n ↦ (hfn_mem n).1) (fun n z hz ↦ (mb0.mp ((hfn_mem n).2.1 hz)).le)
 have hψ₀_diff : DOn ψ₀ U := hψ₀_tend.differentiableOn (Eventually.of_forall fun n ↦ (hfn_mem (φ n)).1) hU
 have hψ₀_0 : ψ₀ z₀ = 0 := by
  have ht : Tendsto (fun n ↦ fn (φ n) z₀) atTop (𝓝 (ψ₀ z₀)) := hψ₀_tend.tendsto_at hz₀
  have hconst0 : (fun n ↦ fn (φ n) z₀) = fun _ ↦ (0 : ℂ) := by ext n; exact (hfn_mem (φ n)).2.2.2
  rw [hconst0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
 have hψ₀_deriv_norm : ‖deriv ψ₀ z₀‖ = S := by
  have ht_d := (hψ₀_tend.deriv (Eventually.of_forall fun n ↦ (hfn_mem (φ n)).1) hU).tendsto_at hz₀
  have h10 : Tendsto (fun n ↦ ‖deriv (fn (φ n)) z₀‖) atTop (𝓝 ‖deriv ψ₀ z₀‖) := continuous_norm.continuousAt.tendsto.comp ht_d
  have ht_S : Tendsto (fun n ↦ ‖deriv (fn (φ n)) z₀‖) atTop (𝓝 S) := by
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ S - 1 / ((n + 1 : ℕ) : ℝ))
    (h := fun _ ↦ S) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ le_csSup hS_bdd ⟨fn (φ n), hfn_mem (φ n), rfl⟩)
   · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
     simpa using tendsto_const_nhds.sub h0
   · have h1 : (n + 1 : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) := by
      have := hφ_mono.id_le n; exact_mod_cast Nat.succ_le_succ this
     have h2 : 1 / ((φ n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1)
     linarith [hfn_gt (φ n)]
  exact tendsto_nhds_unique h10 ht_S
 have hψ₀_inj : InjOn ψ₀ U := by
  rcases hurwitz_injOn_or_const hU hUconn (fun n ↦ (hfn_mem (φ n)).1)
   (fun n ↦ (hfn_mem (φ n)).2.2.1) hψ₀_tend with hinj | ⟨c, hc⟩
  · exact hinj
  · exfalso
    have hd0 : deriv ψ₀ z₀ = 0 := by have hev : ψ₀ =ᶠ[𝓝 z₀] fun _ ↦ c := Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) hc; rw [hev.deriv_eq, deriv_const]
    rw [hd0, norm_zero] at hψ₀_deriv_norm; linarith
 have hψ₀_maps : MapsTo ψ₀ U (ball 0 1) := by
  have hcb : ∀ z ∈ U, ‖ψ₀ z‖ ≤ 1 := by
   intro z hz
   exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hψ₀_tend.tendsto_at hz))
    (Eventually.of_forall fun n ↦ (mb0.mp ((hfn_mem (φ n)).2.1 hz)).le)
  have h6 : IsOpen (ψ₀ '' U) := (open_image_and_invFunOn_differentiableOn hU hψ₀_diff hψ₀_inj).1; intro z hz
  have hsub : ψ₀ '' U ⊆ closedBall (0 : ℂ) 1 := by rintro _ ⟨w, hw, rfl⟩; exact mcb0.mpr (hcb w hw)
  have hint : ψ₀ z ∈ interior (closedBall (0 : ℂ) 1) := interior_maximal hsub h6 ⟨z, hz, rfl⟩; rw [interior_closedBall (0 : ℂ) one_ne_zero] at hint; exact hint
 have hψ₀_surj : ψ₀ '' U = ball (0 : ℂ) 1 := by
  refine Subset.antisymm hψ₀_maps.image_subset ?_
  intro α hα; by_contra hα_notmem; have hα_lt : ‖α‖ < 1 := mb0.mp hα; have hα_ne : α ≠ 0 := fun h0 ↦ hα_notmem ⟨z₀, hz₀, by rw [hψ₀_0, h0]⟩
  have hTαψ_ne : ∀ z ∈ U, dAut α (ψ₀ z) ≠ 0 := by
   intro z hz h0
   have h1 : ψ₀ z = α := by have hden := diskAut_den_ne_zero hα_lt (mb0.mp (hψ₀_maps hz)); exact sez.mp ((div_eq_zero_iff.mp h0).resolve_right hden)
   exact hα_notmem ⟨z, hz, h1⟩
  obtain ⟨g, hg_diff, hg_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded hU hUconn hUc hUub
   ((diskAut_differentiableOn hα_lt).comp hψ₀_diff hψ₀_maps) hTαψ_ne
  have h4 : MapsTo g U (ball 0 1) := by
   intro z hz; rw [mb0]
   have hsq : ‖g z‖ ^ 2 < 1 := by rw [← norm_pow, hg_sq z hz]; exact mb0.mp (diskAut_mapsTo hα_lt (hψ₀_maps hz))
   nlinarith [nnn (g z)]
  have hg_inj : InjOn g U := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := hg_sq z₁ hz₁; have h2 := hg_sq z₂ hz₂; rw [heq] at h1; exact hψ₀_inj hz₁ hz₂ (diskAut_injOn hα_lt (hψ₀_maps hz₁) (hψ₀_maps hz₂) (h1.symm.trans h2))
  let β : ℂ := g z₀; have hβ_lt : ‖β‖ < 1 := mb0.mp (h4 hz₀)
  have hβ_sq : β ^ 2 = -α := by have h := hg_sq z₀ hz₀; simp [dAut, hψ₀_0] at h; exact h
  have hβ_ne : β ≠ 0 := fun h0 ↦ hα_ne (by rw [h0, zero_pow two_ne_zero] at hβ_sq; exact neg_eq_zero.mp hβ_sq.symm); have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne; let ψ₁ : ℂ → ℂ := dAut β ∘ g
  have hψ₁_mem : ψ₁ ∈ ℱ :=
   ⟨(diskAut_differentiableOn hβ_lt).comp hg_diff h4, (diskAut_mapsTo hβ_lt).comp h4, (diskAut_injOn hβ_lt).comp hg_inj h4,
    by simp [ψ₁, dAut, β]⟩
  have h7 : 2 * β * deriv g z₀ = (1 - ((‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ₀ z₀ := by
   have h1 : HasDerivAt (fun z ↦ g z ^ 2) (2 * β * deriv g z₀) z₀ := by have hg' := (hg_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt; simpa [β, pow_one] using hg'.fun_pow 2
   have h2 : HasDerivAt (dAut α ∘ ψ₀) ((1 - ((‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ₀ z₀) z₀ := by
    have hT' := diskAut_hasDerivAt hα_lt (show ‖ψ₀ z₀‖ < 1 by rw [hψ₀_0, norm_zero]; exact zlt1); simp only [hψ₀_0, mul_zero, sub_zero, one_pow, div_one] at hT'
    rw [← hψ₀_0] at hT'; exact hT'.comp z₀ (hψ₀_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
   exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) fun z hz ↦ hg_sq z hz))
  have hderiv_ψ₁ : deriv ψ₁ z₀ = ((1 - ((‖β‖ ^ 2 : ℝ) : ℂ))⁻¹) * deriv g z₀ := by
   have hT' := diskAut_hasDerivAt hβ_lt hβ_lt
   have h12 : 1 - starRingEnd ℂ β * β = 1 - ((‖β‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ofReal_pow]
   rw [h12] at hT'
   have hne1 : 1 - ((‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by rw [← ofReal_one, ← ofReal_sub]; exact_mod_cast (show (1 : ℝ) - ‖β‖ ^ 2 ≠ 0 by nlinarith)
   have h13 : (1 - ((‖β‖ ^ 2 : ℝ) : ℂ)) / (1 - ((‖β‖ ^ 2 : ℝ) : ℂ)) ^ 2 = (1 - ((‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by field_simp [hne1]
   have hcomp := (hT'.congr_deriv h13).comp z₀
    (hg_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
   exact hcomp.deriv
  have hα_norm : ‖α‖ = ‖β‖ ^ 2 := by have h := congr_arg norm hβ_sq; simpa [norm_pow, norm_neg] using h.symm
  have hnorm_ψ₁ : ‖deriv ψ₁ z₀‖ = ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * S := by
   have h1 : 2 * ‖β‖ * ‖deriv g z₀‖ = (1 - ‖β‖ ^ 4) * S := by
    have hn := congr_arg norm h7; simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hψ₀_deriv_norm] at hn
    rw [← ofReal_one, ← ofReal_sub, nR,
     aop (by nlinarith [nnn α]), hα_norm] at hn
    have : (‖β‖ ^ 2) ^ 2 = ‖β‖ ^ 4 := by ring
    rwa [this] at hn
   have h2 : ‖deriv ψ₁ z₀‖ = (1 - ‖β‖ ^ 2)⁻¹ * ‖deriv g z₀‖ := by
    rw [hderiv_ψ₁, norm_mul, norm_inv, ← ofReal_one, ← ofReal_sub,
     nR, aop (by nlinarith)]
   have h1mb : 1 - ‖β‖ ^ 2 ≠ 0 := by nlinarith
   have h2b : 2 * ‖β‖ ≠ 0 := by positivity
   have hdg : ‖deriv g z₀‖ = (1 - ‖β‖ ^ 4) * S / (2 * ‖β‖) := eq_div_of_mul_eq h2b (by linarith); rw [h2, hdg]; field_simp [h1mb, h2b]; ring
  have hleS : ‖deriv ψ₁ z₀‖ ≤ S := le_csSup hS_bdd ⟨ψ₁, hψ₁_mem, rfl⟩; rw [hnorm_ψ₁] at hleS
  have hgt1 : 1 < (1 + ‖β‖ ^ 2) / (2 * ‖β‖) := by rw [one_lt_div (by positivity)]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hβ_lt.ne)]
  nlinarith
 have hd₀_ne : deriv ψ₀ z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hψ₀_deriv_norm; linarith
 let u : ℂ := ((‖deriv ψ₀ z₀‖ : ℝ) : ℂ) / deriv ψ₀ z₀
 have hu_norm : ‖u‖ = 1 := by rw [norm_div, nR, aop (norm_pos_iff.mpr hd₀_ne), div_self (norm_pos_iff.mpr hd₀_ne).ne']
 have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
 let ψ : ℂ → ℂ := fun z ↦ u * ψ₀ z; have hψ_diff : DOn ψ U := (dOnC u).mul hψ₀_diff
 have hψ_maps : MapsTo ψ U (ball 0 1) := fun z hz ↦ by
  rw [mb0, norm_mul, hu_norm, one_mul]; exact mb0.mp (hψ₀_maps hz)
 have hψ_inj : InjOn ψ U := fun z₁ hz₁ z₂ hz₂ h ↦ hψ₀_inj hz₁ hz₂ (mul_left_cancel₀ hu_ne h)
 have hψ_0 : ψ z₀ = 0 := by simp [ψ, hψ₀_0]
 have hψ_deriv : deriv ψ z₀ = (S : ℂ) := by have hd := ((hψ₀_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.const_mul u).deriv; dsimp only [ψ]; rw [hd]; dsimp only [u]; rw [div_mul_cancel₀ _ hd₀_ne, hψ₀_deriv_norm]
 have hψ_surj : ψ '' U = ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hψ_maps hz
  · intro hw
    have hw' : u⁻¹ * w ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_mul, norm_inv, hu_norm, inv_one, one_mul]; exact mb0.mp hw
    rw [← hψ₀_surj] at hw'; obtain ⟨z, hz, hzw⟩ := hw'; exact ⟨z, hz, by dsimp only [ψ]; rw [hzw, mul_inv_cancel_left₀ hu_ne]⟩
 let F : ℂ → ℂ := Function.invFunOn ψ U; obtain ⟨_, hF_diff_img, hF_deriv_img⟩ := open_image_and_invFunOn_differentiableOn hU hψ_diff hψ_inj
 rw [hψ_surj] at hF_diff_img; have hFψ : ∀ z ∈ U, F (ψ z) = z := fun z hz ↦ hψ_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
 have hψF : ∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w := fun w hw ↦ by
  rw [← hψ_surj] at hw; exact Function.invFunOn_eq hw
 have hF_maps : MapsTo F (ball 0 1) U := fun w hw ↦ by
  rw [← hψ_surj] at hw; exact Function.invFunOn_mem hw
 have hF_inj : InjOn F (ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
  have h := congr_arg ψ heq; rwa [hψF w₁ hw₁, hψF w₂ hw₂] at h
 have hF_0 : F 0 = z₀ := by rw [← hψ_0, hFψ z₀ hz₀]
 have h5 : deriv F 0 = ((S⁻¹ : ℝ) : ℂ) := by have h := hF_deriv_img z₀ hz₀; rw [hψ_0, hψ_deriv] at h; simpa using h
 refine ⟨ψ, F, hψ_diff, hψ_maps, hψ_inj, hψ_0,
  by rw [hψ_deriv, ofReal_re]; exact hS_pos,
  by rw [hψ_deriv, ofReal_im],
  hF_diff_img, hF_maps, hF_inj, hF_0,
  by rw [h5, ofReal_re]; exact inv_pos.mpr hS_pos,
  by rw [h5, ofReal_im],
  hFψ, hψF⟩

end RiemannMapping


open Set Metric Filter Topology
open OMA.S_arxiv_2603_15098
open scoped OnePoint NNReal

noncomputable section

private abbrev coeS : ℂ → Sphere := (↑)
private abbrev unitBall : Set ℂ := ball 0 1

private def sphereHomeo : Sphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

private instance : SecondCountableTopology Sphere :=
  sphereHomeo.isEmbedding.secondCountableTopology

/- The inversion chart is from arxiv-2603.15098.R1.H2. -/
namespace Inversion
private def inv (p : Sphere) : Sphere :=
  p.elim ((0:ℂ):Sphere) (fun z => if z=0 then ∞ else (z⁻¹:ℂ))

@[simp] lemma inv_infty : inv ∞ = ((0 : ℂ) : Sphere) := rfl
private lemma inv_coe {z : ℂ} (hz : z ≠ 0) : inv (z:Sphere)=(z⁻¹:ℂ) := by simp [inv,hz]

@[simp] lemma inv_zero : inv ((0:ℂ):Sphere)=∞ := by simp [inv]

private lemma continuous_inv : Continuous inv := by
  rw [OnePoint.continuous_iff]
  constructor
  · have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (coclosedCompact ℂ)
        (𝓝 ((0:ℂ):Sphere)) := by
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
        (tendsto_inv₀_cobounded : Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝 (0:ℂ)))
    apply ht.congr'
    have hn : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz
    exact (inv_coe hz).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z=0
    · subst z
      have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
        apply OnePoint.tendsto_coe_infty.comp
        simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
          (tendsto_inv₀_nhdsNE_zero : Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (Bornology.cobounded ℂ))
      have hcon : Tendsto (fun z : ℂ => inv (z:Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := ht.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => (inv_coe hz).symm))
      have hw : ContinuousWithinAt (fun z : ℂ => inv (z:Sphere)) (univ \ {0}) 0 := by
        simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inv_zero] using hcon
      exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact inv_coe hw

private lemma inv_involutive : Function.Involutive inv := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z=0
    · simp [hz]
    · rw [inv_coe hz,inv_coe (inv_ne_zero hz),inv_inv]

private def inversion : Sphere ≃ₜ Sphere where
  toFun := inv
  invFun := inv
  left_inv := inv_involutive
  right_inv := inv_involutive
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

end Inversion

private instance : LocallyConnectedSpace Sphere := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  have charted (f : ℂ → Sphere) (hf : IsOpenEmbedding f) (z : ℂ) (V : Set Sphere) (hV : V ∈ 𝓝 (f z)) :
      ∃ W ∈ 𝓝 (f z), IsPreconnected W ∧ W ⊆ V := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hf.continuous.continuousAt.preimage_mem_nhds hV)
    exact ⟨f '' ball z r, (hf.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem f (mem_ball_self hr)), (convex_ball z r).isPreconnected.image f hf.continuous.continuousOn,
      image_subset_iff.mpr hsub⟩
  intro p
  induction p using OnePoint.rec with
  | infty =>
    have h := charted (Inversion.inversion ∘ coeS)
      (Inversion.inversion.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe) 0
    have he : (Inversion.inversion ∘ coeS) 0 = ∞ := Inversion.inv_zero
    rw [he] at h
    exact h
  | coe z => exact charted coeS OnePoint.isOpenEmbedding_coe z

private theorem connected_open_between {U L : Set Sphere}
    (ho : IsOpen U) (hc : IsConnected U) (hi : ∞ ∈ U) (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ W, IsOpen W ∧ IsConnected W ∧ ∞ ∈ W ∧ L ⊆ W ∧ closure W ⊆ U := by
  classical
  let ι := {W : Set Sphere // IsOpen W ∧ IsConnected W ∧ ∞ ∈ W ∧ closure W ⊆ U}
  let localOpen (x : Sphere) (hx : x ∈ U) :
      ∃ V : Set Sphere, IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ closure V ⊆ U := by
    obtain ⟨O, hO, hxO, hOU, _⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton ho (singleton_subset_iff.mpr hx)
    have hmem : x ∈ O := hxO (mem_singleton x)
    exact ⟨connectedComponentIn O x, hO.connectedComponentIn,
      isConnected_connectedComponentIn_iff.mpr hmem, mem_connectedComponentIn hmem,
      (closure_mono (connectedComponentIn_subset O x)).trans hOU⟩
  obtain ⟨V, hVo, hVc, hiV, hVU⟩ := localOpen ∞ hi
  let center : ι := ⟨V, hVo, hVc, hiV, hVU⟩
  let _ : Nonempty ι := ⟨center⟩
  let R : Set Sphere := ⋃ i : ι, i.val
  have hRo : IsOpen R := isOpen_iUnion (fun i : ι => i.property.1)
  have hRU : R ⊆ U := iUnion_subset (fun i : ι => subset_closure.trans i.property.2.2.2)
  have hiR : ∞ ∈ R := mem_iUnion.mpr ⟨center, hiV⟩
  have hdiff : IsOpen (U \ R) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨B, hBo, hBc, hxB, hBU⟩ := localOpen x hx.1
    refine Filter.mem_of_superset (hBo.mem_nhds hxB) (fun y hy => ⟨hBU (subset_closure hy), ?_⟩)
    intro hyR
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hyR
    let j : ι := ⟨B ∪ i.val, hBo.union i.property.1, hBc.union ⟨y, hy, hyi⟩ i.property.2.1,
      Or.inr i.property.2.2.1, by rw [closure_union]; exact union_subset hBU i.property.2.2.2⟩
    exact hx.2 (mem_iUnion.mpr ⟨j, Or.inl hxB⟩)
  have hUR : U ⊆ R := by
    have hu : U ⊆ R ∪ (U \ R) := by
      intro x hx
      by_cases h : x ∈ R
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    rcases hc.isPreconnected.subset_or_subset hRo hdiff
      (disjoint_left.mpr fun _ hy hz => hz.2 hy) hu with h | h
    · exact h
    · exact (h hi).2 hiR |>.elim
  have hd : Directed (· ⊆ ·) (fun i : ι => i.val) := by
    intro i j
    refine ⟨⟨i.val ∪ j.val, i.property.1.union j.property.1,
      i.property.2.1.union ⟨∞, i.property.2.2.1, j.property.2.2.1⟩ j.property.2.1,
      Or.inl i.property.2.2.1,
      by rw [closure_union]; exact union_subset i.property.2.2.2 j.property.2.2.2⟩,
      subset_union_left, subset_union_right⟩
  obtain ⟨i, hLi⟩ := hL.elim_directed_cover (fun i : ι => i.val)
    (fun i => i.property.1) (hLU.trans hUR) hd
  exact ⟨i.val, i.property.1, i.property.2.1, i.property.2.2.1, hLi, i.property.2.2.2⟩

private theorem closed_component {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · have hsub : closure (connectedComponentIn F x) ⊆ F :=
      closure_minimal (connectedComponentIn_subset _ _) hF
    exact isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) hsub)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

private theorem disjoint_components {X : Type*} [TopologicalSpace X] {F : Set X} {p q : X}
    (hne : connectedComponentIn F p ≠ connectedComponentIn F q) :
    Disjoint (connectedComponentIn F p) (connectedComponentIn F q) :=
  disjoint_left.mpr fun _ h₁ h₂ =>
    hne ((connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm)

private theorem component_complement_connected {W : Set Sphere}
    (hW : IsOpen W) (hc : IsConnected W) {x : Sphere} (_hx : x ∈ Wᶜ) :
    IsConnected (connectedComponentIn Wᶜ x)ᶜ := by
  let C := connectedComponentIn Wᶜ x
  have hCc : IsOpen Cᶜ := (closed_component hW.isClosed_compl x).isOpen_compl
  obtain ⟨w, hw⟩ := hc.nonempty
  have hWC : W ⊆ Cᶜ := by
    intro z hz h
    exact connectedComponentIn_subset Wᶜ x h hz
  have heq : Cᶜ = connectedComponentIn Cᶜ w := by
    apply Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro z hz
    by_contra hn
    let D := connectedComponentIn Cᶜ z
    have hzD : z ∈ D := mem_connectedComponentIn hz
    have hd : Disjoint D (connectedComponentIn Cᶜ w) :=
      disjoint_components fun he => hn (he ▸ hzD)
    have hDW : D ⊆ Wᶜ := fun _ hy hyW =>
      disjoint_left.mp hd hy (hc.isPreconnected.subset_connectedComponentIn hw hWC hyW)
    have hclDW : closure D ⊆ Wᶜ := closure_minimal hDW hW.isClosed_compl
    have hDo : IsOpen D := hCc.connectedComponentIn
    have hwo : w ∉ D := fun h => hDW h hw
    have hnonclosed : ¬ IsClosed D := fun hDc => by
      rcases isClopen_iff.mp (show IsClopen D from ⟨hDc, hDo⟩) with he | he
      · simp [he] at hzD
      · simp [he] at hwo
    obtain ⟨v, hv, hvD⟩ : ∃ v ∈ closure D, v ∉ D := by
      by_contra! h
      exact hnonclosed (isClosed_of_closure_subset h)
    have hvC : v ∈ C := by
      by_contra hnC
      let E := connectedComponentIn Cᶜ v
      have hvE : v ∈ E := mem_connectedComponentIn hnC
      have hd' : Disjoint E D := disjoint_components fun he => hvD (show v ∈ connectedComponentIn Cᶜ z from he ▸ hvE)
      exact (mem_closure_iff_nhds.mp hv E (hCc.connectedComponentIn.mem_nhds hvE)).not_disjoint hd'
    have hclDC : closure D ⊆ C := by
      change closure D ⊆ connectedComponentIn Wᶜ x
      rw [connectedComponentIn_eq (show v ∈ connectedComponentIn Wᶜ x from hvC)]
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn hv hclDW
    exact hz (hclDC (subset_closure hzD))
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr (hWC hw)

private theorem separate_finite_family {X ι : Type*} [TopologicalSpace X] [NormalSpace X]
    [Finite ι] {C : ι → Set X} (hc : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) {N : Set X} (hN : IsOpen N)
    (hCN : ∀ i, C i ⊆ N) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i) ∧ C i ⊆ O i ∧ O i ⊆ N) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) := by
  classical
  have hp (i j : ι) : ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧
      C i ⊆ V ∧ C j ⊆ W ∧ (i ≠ j → Disjoint V W) := by
    by_cases h : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun hn => (hn h).elim⟩
    · obtain ⟨V, W, hV, hW, hi, hj, hd'⟩ := normal_separation (hc i) (hc j) (hd h)
      exact ⟨V, W, hV, hW, hi, hj, fun _ => hd'⟩
  choose V W hV hW hi hj hVW using hp
  let O := fun i => N ∩ (⋂ j, V i j) ∩ (⋂ j, W j i)
  refine ⟨O, fun i => ⟨(hN.inter (isOpen_iInter_of_finite (hV i))).inter
    (isOpen_iInter_of_finite (fun j => hW j i)),
    fun x hx => ⟨⟨hCN i hx, mem_iInter.mpr fun j => hi i j hx⟩, mem_iInter.mpr fun j => hj j i hx⟩,
    fun x hx => hx.1.1⟩, ?_⟩
  intro i j hij
  exact (hVW i j hij).mono (fun x hx => mem_iInter.mp hx.1.2 j) (fun x hx => mem_iInter.mp hx.2 i)

private theorem finite_full_components {U L : Set Sphere}
    (ho : IsOpen U) (hc : IsConnected U) (hi : ∞ ∈ U) (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ k : ℕ, ∃ C : Fin k → Set Sphere, ∃ O : Fin k → Set Sphere,
      (∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧ IsConnected (C i)ᶜ ∧ (interior (C i)).Nonempty ∧
        IsOpen (O i) ∧ C i ⊆ O i ∧ O i ⊆ (insert ∞ L)ᶜ) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) ∧ Uᶜ ⊆ ⋃ i, C i := by
  classical
  obtain ⟨W, hWo, hWc, hWi, hLW, hWU⟩ := connected_open_between ho hc hi hL hLU
  have hUF : Uᶜ ⊆ interior Wᶜ := by
    rw [interior_compl]
    exact compl_subset_compl.mpr hWU
  let B : ↥(Uᶜ) → Set Sphere := fun x => connectedComponentIn (interior Wᶜ) x
  have hB (x : ↥(Uᶜ)) : (x : Sphere) ∈ B x := mem_connectedComponentIn (hUF x.property)
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover B
    (fun _ => isOpen_interior.connectedComponentIn) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hB ⟨x, hx⟩⟩)
  let t := s.image (fun x : ↥(Uᶜ) => connectedComponentIn Wᶜ (x : Sphere))
  let k := t.card
  let e : (↑t : Type) ≃ Fin k := t.equivFin
  let C : Fin k → Set Sphere := fun i => (e.symm i).val
  have hC (i : Fin k) : ∃ x : ↥(Uᶜ), x ∈ s ∧ connectedComponentIn Wᶜ (x : Sphere) = C i :=
    (Finset.mem_image (f := fun x : ↥(Uᶜ) => connectedComponentIn Wᶜ (x : Sphere)) (s := s)).mp
      (show C i ∈ t from (e.symm i).property)
  have hh (i : Fin k) : IsCompact (C i) ∧ IsConnected (C i) ∧ IsConnected (C i)ᶜ ∧ (interior (C i)).Nonempty ∧
      C i ⊆ (insert ∞ L)ᶜ := by
    obtain ⟨x, _, he⟩ := hC i
    rw [← he]
    have hx : (x : Sphere) ∈ Wᶜ := interior_subset (hUF x.property)
    refine ⟨(closed_component hWo.isClosed_compl x).isCompact,
      isConnected_connectedComponentIn_iff.mpr hx, component_complement_connected hWo hWc hx,
      ⟨x, interior_maximal (connectedComponentIn_mono _ interior_subset)
        isOpen_interior.connectedComponentIn (hB x)⟩, ?_⟩
    exact (connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr (insert_subset hWi hLW))
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    obtain ⟨x, _, hx⟩ := hC i
    obtain ⟨y, _, hy⟩ := hC j
    rw [← hx, ← hy]
    exact disjoint_components (fun hc' => hij (e.symm.injective (Subtype.ext (hx.symm.trans (hc'.trans hy)))))
  obtain ⟨O, hO, hdO⟩ := separate_finite_family (fun i => (hh i).1.isClosed) hd
    (show IsClosed (insert ∞ L) by rw [insert_eq]; exact isClosed_singleton.union hL.isClosed).isOpen_compl (fun i => (hh i).2.2.2.2)
  refine ⟨k, C, O, fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1, (hh i).2.2.2.1, hO i⟩, hdO, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
  let a : (↑t : Type) := ⟨connectedComponentIn Wᶜ (y : Sphere), (Finset.mem_image (f := fun x : ↥(Uᶜ) => connectedComponentIn Wᶜ (x : Sphere)) (s := s)).mpr
    ⟨y, hy, rfl⟩⟩
  refine mem_iUnion.mpr ⟨e a, ?_⟩
  simpa [C, a] using connectedComponentIn_mono (y : Sphere) interior_subset hxy

/-- Removing an interior point with a connected punctured neighborhood preserves connectedness. -/
private theorem connected_sdiff_point {X : Type*} [TopologicalSpace X] [T1Space X]
    {C B : Set X} {p : X} (hc : IsConnected C) (hB : IsOpen B) (hBC : B ⊆ C)
    (hpB : p ∈ B) (hpunct : IsConnected (B \ {p})) : IsConnected (C \ {p}) := by
  refine ⟨hpunct.nonempty.mono (sdiff_subset_sdiff_left hBC), ?_⟩
  intro V W hV hW hcover hnV hnW
  by_contra! h
  have hdis : ∀ z ∈ C \ {p}, z ∈ V → z ∉ W :=
    fun z hz hzV hzW => notMem_empty z (h ▸ (show z ∈ (C \ {p}) ∩ (V ∩ W) from ⟨hz, hzV, hzW⟩))
  have hwlog : ∀ V W : Set X, IsOpen V → IsOpen W →
      (C \ {p}) ⊆ V ∪ W → ((C \ {p}) ∩ V).Nonempty → ((C \ {p}) ∩ W).Nonempty →
      (∀ z ∈ C \ {p}, z ∈ V → z ∉ W) → B \ {p} ⊆ V → False := by
    intro V₁ W₁ hV₁ hW₁ hcover₁ hnV₁ hnW₁ hdis₁ hBV₁
    have hcov' : C ⊆ (V₁ ∪ B) ∪ (W₁ \ {p}) := by
      intro z hz
      by_cases hp : z = p
      · exact Or.inl (Or.inr (hp.symm ▸ hpB))
      · rcases hcover₁ ⟨hz, hp⟩ with hv | hw
        · exact Or.inl (Or.inl hv)
        · exact Or.inr ⟨hw, hp⟩
    obtain ⟨z, hzC, hzV, hzW⟩ := hc.isPreconnected (V₁ ∪ B) (W₁ \ {p})
      (hV₁.union hB) (hW₁.sdiff isClosed_singleton) hcov'
      (hnV₁.mono fun _ hz => ⟨hz.1.1, Or.inl hz.2⟩)
      (hnW₁.mono fun _ hz => ⟨hz.1.1, hz.2, hz.1.2⟩)
    exact hdis₁ z ⟨hzC, hzW.2⟩ (hzV.elim id fun hzB => hBV₁ ⟨hzB, hzW.2⟩) hzW.1
  by_cases hBV : B \ {p} ⊆ V
  · exact hwlog V W hV hW hcover hnV hnW hdis hBV
  · obtain ⟨z, hzB, hzV⟩ := not_subset.mp hBV
    have hzW := (hcover ⟨hBC hzB.1, hzB.2⟩).resolve_left hzV
    have hBW : B \ {p} ⊆ W := by
      intro t ht
      by_contra htW
      have htV := (hcover ⟨hBC ht.1, ht.2⟩).resolve_right htW
      obtain ⟨u, hu, huV, huW⟩ := hpunct.isPreconnected V W hV hW
        (fun _ hx => hcover ⟨hBC hx.1, hx.2⟩) ⟨t, ht, htV⟩ ⟨z, hzB, hzW⟩
      exact hdis u ⟨hBC hu.1, hu.2⟩ huV huW
    exact hwlog W V hW hV (by rwa [union_comm]) hnW hnV
      (fun z hz hzW hzV => hdis z hz hzV hzW) hBW

private theorem punctured_ball_connected (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball a r \ {a}) := by
  have hSource : IsConnected (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) :=
    ((convex_Ioo 0 r).isConnected (nonempty_Ioo.mpr hr)).prod isConnected_univ
  let f : ℝ × ℝ → ℂ := fun p => a + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have he : f '' (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) = ball a r \ {a} := by
    ext z
    constructor
    · rintro ⟨⟨t, θ⟩, ht, rfl⟩
      have hnorm : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg ht.1.1.le, mul_one]
      refine ⟨?_, ?_⟩
      · simpa [f, mem_ball_iff_norm, hnorm, abs_of_pos ht.1.1] using (show t < r from ht.1.2)
      · simp [f, show (t : ℂ) ≠ 0 by exact_mod_cast ht.1.1.ne', Complex.exp_ne_zero]
    · rintro ⟨hz, hza⟩
      refine ⟨(‖z - a‖, (z - a).arg), ⟨⟨norm_pos_iff.mpr (sub_ne_zero.mpr hza),
        (mem_ball_iff_norm.mp hz)⟩, mem_univ _⟩, ?_⟩
      dsimp [f]
      rw [Complex.norm_mul_exp_arg_mul_I]
      abel
  rw [← he]
  exact hSource.image f (show Continuous f by dsimp [f]; fun_prop).continuousOn

private theorem complex_punctured_component_connected {C : Set Sphere} (hc : IsConnected C)
    {a : ℂ} (ha : coeS a ∈ interior C) : IsConnected (C \ {coeS a}) := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.preimage OnePoint.continuous_coe) a ha
  have hB' : coeS '' ball a r ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (show coeS z ∈ interior C from hB hz)
  refine connected_sdiff_point hc (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    hB' (mem_image_of_mem coeS (mem_ball_self hr)) ?_
  rw [← image_singleton, ← image_sdiff OnePoint.coe_injective]
  exact (punctured_ball_connected a hr).image coeS OnePoint.continuous_coe.continuousOn

private theorem holomorphic_local_extension {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitBall) (hderiv : deriv f 0 ≠ 0) :
    ∃ (g : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ r < 1 ∧ EqOn g f (closedBall 0 r) := by
  let e := (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv f 0) hderiv)).restrictScalars ℝ
  have h₀ : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have hd : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) 0 :=
    ((hf.analyticAt (isOpen_ball.mem_nhds h₀)).hasStrictDerivAt.hasStrictFDerivAt_equiv hderiv).restrictScalars ℝ
  let B : ℝ≥0 := lipschitzExtensionConstant ℂ
  let d : ℝ≥0 := ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹
  have hdpos : 0 < d := inv_pos.mpr
    (e.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton ℂ))
  let c : ℝ≥0 := d / (2 * (B + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hBc : B * c < d := by
    dsimp [c]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hlt : B < 2 * (B + 1) := by
      exact_mod_cast (show (B : ℝ) < 2 * ((B : ℝ) + 1) by linarith [B.prop])
    simpa [mul_comm] using mul_lt_mul_of_pos_right hlt hdpos
  obtain ⟨s, hs, hfs⟩ := hd.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨g, hg⟩ := hfs.exists_homeomorph_extension (Or.inr hBc)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let t := min r 1 / 2
  have htpos : 0 < t := half_pos (lt_min hr zero_lt_one)
  have htr : t < r := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_left _ _)
  have ht1 : t < 1 := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_right _ _)
  exact ⟨g, t, htpos, ht1, hg.symm.mono ((closedBall_subset_ball htr).trans hrs)⟩

section RadialCompression

/- Radial compression is from PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R1.H4.R2.H2. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A radial stretch with an unchanged central ball. -/
private def radialStretch (δ c : ℝ) (x : E) : E :=
  ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖) • x

private theorem radialStretch_of_norm_le {δ c : ℝ} (hδ : 0 < δ) {x : E}
    (hx : ‖x‖ ≤ δ) : radialStretch δ c x = x := by
  simp [radialStretch, max_eq_left hx, hδ.ne']

private theorem radialStretch_of_le_norm {δ c : ℝ} {x : E} (hx : δ ≤ ‖x‖) :
    radialStretch δ c x = ((δ + c * (‖x‖ - δ)) / ‖x‖) • x := by
  rw [radialStretch, max_eq_right hx]

private theorem continuous_radialStretch {δ c : ℝ} (hδ : 0 < δ) :
    Continuous (radialStretch δ c : E → E) := by
  apply Continuous.smul
  · exact (continuous_const.add (continuous_const.mul
      ((continuous_const.max continuous_norm).sub continuous_const))).div
      (continuous_const.max continuous_norm)
      (fun x => ne_of_gt (lt_of_lt_of_le hδ (le_max_left δ ‖x‖)))
  · exact continuous_id

private theorem norm_radialStretch_of_le_norm {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {x : E} (hx : δ ≤ ‖x‖) :
    ‖radialStretch δ c x‖ = δ + c * (‖x‖ - δ) := by
  have hn : 0 < ‖x‖ := hδ.trans_le hx
  have hp : 0 < δ + c * (‖x‖ - δ) := by positivity
  rw [radialStretch_of_le_norm hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact div_mul_cancel₀ _ hn.ne'

private theorem radialStretch_inverse {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (x : E) :
    radialStretch δ c⁻¹ (radialStretch δ c x) = x := by
  by_cases hx : ‖x‖ ≤ δ
  · rw [radialStretch_of_norm_le hδ hx, radialStretch_of_norm_le hδ hx]
  · have hx' : δ < ‖x‖ := lt_of_not_ge hx
    have hn : 0 < ‖x‖ := hδ.trans hx'
    have hp : 0 < δ + c * (‖x‖ - δ) := by positivity
    have hy : δ ≤ ‖radialStretch δ c x‖ := by
      rw [norm_radialStretch_of_le_norm hδ hc hx'.le]
      exact le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr hx'.le))
    rw [radialStretch_of_le_norm hy, norm_radialStretch_of_le_norm hδ hc hx'.le,
      radialStretch_of_le_norm hx'.le, smul_smul]
    have heq : (δ + c⁻¹ * (δ + c * (‖x‖ - δ) - δ)) /
        (δ + c * (‖x‖ - δ)) * ((δ + c * (‖x‖ - δ)) / ‖x‖) = 1 := by
      field_simp
      ring
    rw [heq, one_smul]

/-- The radial homeomorphism fixing radius `δ` and multiplying radial distances beyond it
by the positive factor `c`. -/
private def radialStretchHomeomorph (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) : E ≃ₜ E where
  toFun := radialStretch δ c
  invFun := radialStretch δ c⁻¹
  left_inv := radialStretch_inverse hδ hc
  right_inv x := by
    simpa using radialStretch_inverse hδ (inv_pos.mpr hc) x
  continuous_toFun := continuous_radialStretch hδ
  continuous_invFun := continuous_radialStretch hδ

/-- Radial compression can be confined to any larger ball. -/
private theorem exists_radial_compression_supported {δ ε R S : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hεR : ε < R) (hRS : R < S) :
    ∃ h : E ≃ₜ E,
      (∀ x, ‖x‖ ≤ δ → h x = x) ∧
      MapsTo h (closedBall 0 R) (ball 0 ε) ∧
      (∀ x, S ≤ ‖x‖ → h x = x) := by
  let η : ℝ := (δ + ε) / 2
  have hδη : δ < η := by dsimp [η]; linarith
  have hηε : η < ε := by dsimp [η]; linarith
  have hδR : δ < R := hδε.trans hεR
  have hηS : η < S := hηε.trans (hεR.trans hRS)
  have hη : 0 < η := hδ.trans hδη
  have hS : 0 < S := hη.trans hηS
  let c : ℝ := (η - δ) / (R - δ)
  let d : ℝ := (S - η) / (S - R)
  have hc : 0 < c := div_pos (sub_pos.mpr hδη) (sub_pos.mpr hδR)
  have hd : 0 < d := div_pos (sub_pos.mpr hηS) (sub_pos.mpr hRS)
  have hcR : c * (R - δ) = η - δ := div_mul_cancel₀ _ (sub_ne_zero.mpr hδR.ne')
  have hdS : d * (S - R) = S - η := div_mul_cancel₀ _ (sub_ne_zero.mpr hRS.ne')
  let h₁ : E ≃ₜ E := radialStretchHomeomorph δ c hδ hc
  let h₂ : E ≃ₜ E := radialStretchHomeomorph η (d / c) hη (div_pos hd hc)
  let h₃ : E ≃ₜ E := radialStretchHomeomorph S d⁻¹ hS (inv_pos.mpr hd)
  refine ⟨(h₁.trans h₂).trans h₃, ?_, ?_, ?_⟩
  · intro x hx
    change radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)) = x
    rw [radialStretch_of_norm_le hδ hx,
      radialStretch_of_norm_le hη (hx.trans hδη.le),
      radialStretch_of_norm_le hS ((hx.trans hδη.le).trans hηS.le)]
  · intro x hx
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hx₁ : ‖radialStretch δ c x‖ ≤ η := by
      by_cases hxδ : ‖x‖ ≤ δ
      · rw [radialStretch_of_norm_le hδ hxδ]
        exact hxδ.trans hδη.le
      · rw [norm_radialStretch_of_le_norm hδ hc (le_of_not_ge hxδ)]
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hxR δ) hc.le
        linarith [hcR]
    rw [mem_ball_zero_iff]
    change ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ < ε
    rw [radialStretch_of_norm_le hη hx₁,
      radialStretch_of_norm_le hS (hx₁.trans hηS.le)]
    exact hx₁.trans_lt hηε
  · intro x hx
    have hxδ : δ ≤ ‖x‖ := hδR.le.trans (hRS.le.trans hx)
    have hx₁η : η ≤ ‖radialStretch δ c x‖ := by
      rw [norm_radialStretch_of_le_norm hδ hc hxδ]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right (hRS.le.trans hx) δ) hc.le
      linarith [hcR]
    have heq : η + (d / c) * (δ + c * (‖x‖ - δ) - η) = η + d * (‖x‖ - R) := by
      have hηeq : η = δ + c * (R - δ) := by linarith [hcR]
      rw [hηeq]
      field_simp
      ring
    have hx₂ : ‖radialStretch η (d / c) (radialStretch δ c x)‖ =
        η + d * (‖x‖ - R) := by
      rw [norm_radialStretch_of_le_norm hη (div_pos hd hc) hx₁η,
        norm_radialStretch_of_le_norm hδ hc hxδ, heq]
    have hx₂S : S ≤ ‖radialStretch η (d / c) (radialStretch δ c x)‖ := by
      rw [hx₂]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hx R) hd.le
      linarith [hdS]
    have hn : 0 < ‖x‖ := hS.trans_le hx
    have hu : 0 < δ + c * (‖x‖ - δ) := by positivity
    have hv : 0 < η + d * (‖x‖ - R) := by
      have : 0 ≤ ‖x‖ - R := sub_nonneg.mpr (hRS.le.trans hx)
      positivity
    have hw : S + d⁻¹ * (η + d * (‖x‖ - R) - S) = ‖x‖ := by
      have hSeq : S = η + d * (S - R) := by linarith [hdS]
      calc
        _ = S + d⁻¹ * (d * (‖x‖ - S)) := by congr 2; nlinarith [hdS]
        _ = ‖x‖ := by field_simp; ring
    change radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)) = x
    rw [radialStretch_of_le_norm hx₂S, hx₂, hw,
      radialStretch_of_le_norm hx₁η, norm_radialStretch_of_le_norm hδ hc hxδ,
      heq, radialStretch_of_le_norm hxδ, smul_smul, smul_smul]
    have hscalar : (‖x‖ / (η + d * (‖x‖ - R))) *
        ((η + d * (‖x‖ - R)) / (δ + c * (‖x‖ - δ))) *
        ((δ + c * (‖x‖ - δ)) / ‖x‖) = 1 := by
      field_simp
    rw [hscalar, one_smul]

end RadialCompression

private def around (a : ℂ) : Sphere ≃ₜ Sphere :=
  (Homeomorph.addRight (-a)).onePointCongr.trans Inversion.inversion

@[simp] private theorem around_center (a : ℂ) : around a (coeS a) = ∞ := by
  change Inversion.inv (coeS (a + -a)) = ∞
  rw [add_neg_cancel]
  exact Inversion.inv_zero

@[simp] private theorem around_infty (a : ℂ) : around a ∞ = coeS 0 := rfl

private theorem around_symm_zero (a : ℂ) : (around a).symm (coeS 0) = ∞ :=
  (around a).symm_apply_eq.mpr (around_infty a).symm

/-- A compact full set with interior has a Riemann chart on its exterior in the sphere. -/
private theorem riemann_chart {C : Set Sphere} (hC : IsCompact C) (hCc : IsConnected Cᶜ)
    (hCi : (interior C).Nonempty) (hi : ∞ ∉ C)
    (hconn : IsConnected C) :
    ∃ (a : ℂ) (F : ℂ → ℂ) (j : ↥unitBall ≃ₜ ↥(Cᶜ)),
      F 0 = 0 ∧ DifferentiableOn ℂ F unitBall ∧ deriv F 0 ≠ 0 ∧
      ∀ z : ↥unitBall, (j z : Sphere) = (around a).symm (coeS (F z)) := by
  obtain ⟨p, hp⟩ := hCi
  have hpne : p ≠ ∞ := fun he => hi (he ▸ interior_subset hp)
  obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hpne
  let c : ℂ → Sphere := (around a).symm ∘ coeS
  have hco : IsOpenEmbedding c := (around a).symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hcr : ∀ p : Sphere, p ∈ range c ↔ p ≠ coeS a := by
    intro p
    have hc' : p ∈ range c ↔ around a p ∈ range coeS := by
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, (around a).apply_symm_apply _ |>.symm⟩
      · rintro ⟨z, hz⟩
        exact ⟨z, (around a).symm_apply_eq.mpr hz⟩
    rw [hc', ← not_iff_not, OnePoint.notMem_range_coe_iff, ← around_center a,
      (around a).injective.eq_iff, not_ne_iff]
  let T := c ⁻¹' Cᶜ
  have ho : IsOpen T := hC.isClosed.isOpen_compl.preimage hco.continuous
  have hsub : Cᶜ ⊆ range c := fun p hp' => (hcr p).mpr (fun he => hp' (he.symm ▸ interior_subset hp))
  have htc : IsConnected T := by
    let e := hco.isEmbedding.homeomorphOfSubsetRange hsub
    have : ConnectedSpace ↥(Cᶜ) := isConnected_iff_connectedSpace.mp hCc
    have : ConnectedSpace ↥T := e.symm.surjective.connectedSpace e.symm.continuous
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have htc' : IsConnected Tᶜ := by
    have hh : C \ {coeS a} ⊆ range c := fun p hp => (hcr p).mpr hp.2
    let e := hco.isEmbedding.homeomorphOfSubsetRange hh
    have : ConnectedSpace ↥(C \ {coeS a}) := isConnected_iff_connectedSpace.mp
      (complex_punctured_component_connected hconn hp)
    have : ConnectedSpace ↥(c ⁻¹' (C \ {coeS a})) := e.symm.surjective.connectedSpace e.symm.continuous
    have he : c ⁻¹' (C \ {coeS a}) = Tᶜ := by
      ext z
      have hh := (hcr (c z)).mp (mem_range_self z)
      simp [T, hh]
    rw [← he, isConnected_iff_connectedSpace]
    infer_instance
  have htun : ¬ Bornology.IsBounded Tᶜ := by
    intro hb
    have ht : Tendsto c (cocompact ℂ) (𝓝 (coeS a)) := by
      have h := (around a).symm.continuous.continuousAt.tendsto.comp
        (OnePoint.tendsto_coe_infty (X := ℂ))
      have he : (around a).symm ∞ = coeS a :=
        (around a).symm_apply_eq.mpr (around_center a).symm
      rw [← he]
      simpa only [c, coclosedCompact_eq_cocompact] using h
    have he₁ : ∀ᶠ z : ℂ in cocompact ℂ, c z ∈ interior C :=
      ht.eventually (isOpen_interior.mem_nhds hp)
    have he₂ : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ closure Tᶜ :=
      hb.isCompact_closure.compl_mem_cocompact
    obtain ⟨z, h₁, h₂⟩ := (he₁.and he₂).exists
    exact h₂ (subset_closure (show z ∈ Tᶜ by simpa [T] using interior_subset h₁))
  have h0 : (0 : ℂ) ∈ T := by change (around a).symm (coeS 0) ∉ C; rwa [around_symm_zero]
  obtain ⟨ψ, F, hψd, hψm, _, _, _, _, hFd, hFm, _, hF0, hF'pos, _, hFψ, hψF⟩ :=
    exists_riemann_map ho htc htc' htun h0
  let G : ↥unitBall ≃ₜ ↥T :=
    { toFun := fun z => ⟨F z, hFm z.property⟩
      invFun := fun z => ⟨ψ z, hψm z.property⟩
      left_inv := fun z => Subtype.ext (hψF z z.property)
      right_inv := fun z => Subtype.ext (hFψ z z.property)
      continuous_toFun := (hFd.continuousOn.comp_continuous continuous_subtype_val
        fun z => z.property).subtype_mk _
      continuous_invFun := (hψd.continuousOn.comp_continuous continuous_subtype_val
        fun z => z.property).subtype_mk _ }
  exact ⟨a, F, G.trans (hco.isEmbedding.homeomorphOfSubsetRange hsub),
    hF0, hFd, fun he => by simp [he] at hF'pos, fun _ => rfl⟩

private def supportedMap {X : Type*} [TopologicalSpace X] {V : Set X}
    (b : ↥V ≃ₜ ↥V) (p : X) : X := by
  classical
  exact if hp : p ∈ V then (b ⟨p, hp⟩).val else p

@[simp] private theorem supportedMap_mem {X : Type*} [TopologicalSpace X] {V : Set X}
    (b : ↥V ≃ₜ ↥V) {p : X} (hp : p ∈ V) :
    supportedMap b p = (b ⟨p, hp⟩).val := by
  classical
  simp [supportedMap, hp]

@[simp] private theorem supportedMap_notMem {X : Type*} [TopologicalSpace X] {V : Set X}
    (b : ↥V ≃ₜ ↥V) {p : X} (hp : p ∉ V) :
    supportedMap b p = p := by
  classical
  simp [supportedMap, hp]

private theorem continuous_supportedMap {X : Type*} [TopologicalSpace X] {V Q : Set X}
    (b : ↥V ≃ₜ ↥V) (hV : IsOpen V) (hQ : IsClosed Q) (hQV : Q ⊆ V)
    (hfix : ∀ z : ↥V, z.val ∉ Q → b z = z) : Continuous (supportedMap b) := by
  have h₁ : ContinuousOn (supportedMap b) V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : V.domRestrict (supportedMap b) = fun z => (b z).val := by
      funext z
      exact supportedMap_mem b z.property
    rw [h]
    exact continuous_subtype_val.comp b.continuous
  have h₂ : ContinuousOn (supportedMap b) Qᶜ := by
    apply continuous_id.continuousOn.congr
    intro p hp
    by_cases h : p ∈ V
    · rw [supportedMap_mem b h, hfix ⟨p, h⟩ hp]; rfl
    · exact supportedMap_notMem b h
  have he : V ∪ Qᶜ = univ := eq_univ_iff_forall.mpr fun p => by
    by_cases hp : p ∈ Q
    · exact Or.inl (hQV hp)
    · exact Or.inr hp
  exact continuousOn_univ.mp (he ▸ h₁.union_of_isOpen h₂ hV hQ.isOpen_compl)

private def extendSupported {X : Type*} [TopologicalSpace X] {V Q : Set X}
    (b : ↥V ≃ₜ ↥V) (hV : IsOpen V) (hQ : IsClosed Q) (hQV : Q ⊆ V)
    (hfix : ∀ z : ↥V, z.val ∉ Q → b z = z) : X ≃ₜ X where
  toFun := supportedMap b
  invFun := supportedMap b.symm
  left_inv p := by
    by_cases hp : p ∈ V
    · rw [supportedMap_mem b hp, supportedMap_mem b.symm (b ⟨p, hp⟩).property]
      exact congrArg Subtype.val (b.symm_apply_apply ⟨p, hp⟩)
    · rw [supportedMap_notMem b hp, supportedMap_notMem b.symm hp]
  right_inv p := by
    by_cases hp : p ∈ V
    · rw [supportedMap_mem b.symm hp, supportedMap_mem b (b.symm ⟨p, hp⟩).property]
      exact congrArg Subtype.val (b.apply_symm_apply ⟨p, hp⟩)
    · rw [supportedMap_notMem b.symm hp, supportedMap_notMem b hp]
  continuous_toFun := continuous_supportedMap b hV hQ hQV hfix
  continuous_invFun := continuous_supportedMap b.symm hV hQ hQV
    (fun z hz => b.symm_apply_eq.mpr (hfix z hz).symm)

private theorem inversion_disk :
    Inversion.inversion '' (coeS '' unitBall) = (coeS '' closedBall 0 1)ᶜ := by
  rw [Inversion.inversion.image_eq_preimage_symm]
  ext p
  have he : Inversion.inversion.symm p = Inversion.inv p := rfl
  change Inversion.inversion.symm p ∈ coeS '' unitBall ↔ p ∉ coeS '' closedBall 0 1
  rw [he]
  induction p using OnePoint.rec with
  | infty => simp [unitBall, coeS]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [Inversion.inv_zero, coeS]
    · rw [Inversion.inv_coe hz]
      have hcoe (w : ℂ) (D : Set ℂ) : coeS w ∈ coeS '' D ↔ w ∈ D := by
        change w ∈ coeS ⁻¹' (coeS '' D) ↔ w ∈ D
        rw [preimage_image_eq _ OnePoint.coe_injective]
      rw [hcoe, hcoe, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_inv, not_le,
        inv_lt_one₀ (norm_pos_iff.mpr hz)]

private theorem coe_interior_ball :
    interior (coeS '' closedBall (0 : ℂ) 1) = coeS '' unitBall := by
  refine Subset.antisymm ?_ (interior_maximal (image_mono ball_subset_closedBall)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball))
  intro p hp
  obtain ⟨z, _, rfl⟩ := interior_subset hp
  have he : coeS ⁻¹' interior (coeS '' closedBall (0 : ℂ) 1) = unitBall := by
    rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
      OnePoint.continuous_coe, preimage_image_eq _ OnePoint.coe_injective,
      interior_closedBall _ one_ne_zero]
  exact ⟨z, he ▸ (show z ∈ coeS ⁻¹' interior (coeS '' closedBall (0 : ℂ) 1) from hp), rfl⟩

private theorem coe_closure_image_ball (H : ℂ ≃ₜ ℂ) :
    coeS '' closure (H '' unitBall) = closure (coeS '' (H '' unitBall)) := by
  refine image_closure_of_isCompact ?_ OnePoint.continuous_coe.continuousOn
  rw [← H.image_closure, closure_ball _ one_ne_zero]
  exact (isCompact_closedBall _ _).image H.continuous

private theorem finite_disk_of_sphere_disk (E : Sphere ≃ₜ Sphere) (hE : E ∞ = ∞) :
    ∃ H : ℂ ≃ₜ ℂ, coeS '' (H '' unitBall) = E '' (coeS '' unitBall) := by
  let j : ℂ ≃ₜ ↥(range coeS) := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  have hh (p : Sphere) : p ∈ range coeS ↔ E p ∈ range coeS := by
    rw [← not_iff_not, OnePoint.notMem_range_coe_iff, OnePoint.notMem_range_coe_iff]
    exact ⟨fun hp => hp.symm ▸ hE, fun hp => E.injective (hp.trans hE.symm)⟩
  let e : ↥(range coeS) ≃ₜ ↥(range coeS) := E.subtype hh
  let H := (j.trans e).trans j.symm
  have hcomm (z : ℂ) : coeS (H z) = E (coeS z) := by
    change (j (j.symm (e (j z)))).val = E (coeS z)
    rw [j.apply_symm_apply]
    rfl
  exact ⟨H, by rw [image_image, image_image]; congr 1; funext z; exact hcomm z⟩

private theorem sphere_disk_neighborhood {C O : Set Sphere}
    (hC : IsCompact C) (hCo : IsConnected Cᶜ) (hCi : (interior C).Nonempty)
    (hi : ∞ ∉ C) (hc : IsConnected C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ E : Sphere ≃ₜ Sphere, E ∞ = ∞ ∧ C ⊆ E '' (coeS '' unitBall) ∧
      closure (E '' (coeS '' unitBall)) ⊆ O := by
  classical
  obtain ⟨a, F, j, hF0, hFd, hF', hj⟩ := riemann_chart hC hCo hCi hi hc
  obtain ⟨g, ρ, hρ, hρ₁, hg⟩ := holomorphic_local_extension hFd hF'
  let d : ↥unitBall → Sphere := fun z => j z
  have hd : IsOpenEmbedding d :=
    (hC.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp j.isOpenEmbedding
  let B : ℝ → Set Sphere := fun r => d '' {z : ↥unitBall | ‖(z : ℂ)‖ < r}
  have hB (r : ℝ) : IsOpen (B r) :=
    hd.isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  let I := ↥(Ioo (0 : ℝ) 1)
  have : Nonempty I := ⟨⟨1/2, by norm_num⟩⟩
  have hcover : Oᶜ ⊆ ⋃ r : I, B r := by
    intro p hp
    obtain ⟨z, hz⟩ := j.surjective ⟨p, fun h => hp (hCO h)⟩
    have hz₁ : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.property
    let r : I := ⟨(‖(z : ℂ)‖ + 1) / 2, ⟨by positivity, by linarith⟩⟩
    exact mem_iUnion.mpr ⟨r, z, by change ‖(z : ℂ)‖ < (‖(z : ℂ)‖ + 1) / 2; linarith,
      congrArg Subtype.val hz⟩
  have hmono : Monotone B := fun r s hrs => image_mono (fun _ hz => lt_of_lt_of_le hz hrs)
  have hdir : Directed (· ⊆ ·) (fun r : I => B r) := by
    intro r s
    rcases le_total (r : ℝ) (s : ℝ) with h | h
    · exact ⟨s, hmono h, Subset.rfl⟩
    · exact ⟨r, Subset.rfl, hmono h⟩
  obtain ⟨r, hr⟩ := hO.isClosed_compl.isCompact.elim_directed_cover
    (fun r : I => B r) (fun r => hB r) hcover hdir
  let R : ℝ := max (r : ℝ) ((ρ + 1) / 2)
  have hRρ : ρ < R := (show ρ < (ρ + 1) / 2 by linarith).trans_le (le_max_right _ _)
  have hR₁ : R < 1 := max_lt_iff.mpr ⟨r.property.2, by linarith⟩
  let S : ℝ := (R + 1) / 2
  have hRS : R < S := by dsimp [S]; linarith
  have hS₁ : S < 1 := by dsimp [S]; linarith
  obtain ⟨h, hzero, hsmall, hfix⟩ := exists_radial_compression_supported (E := ℂ)
    (half_pos hρ) (half_lt_self hρ) hRρ hRS
  have hh0 : h 0 = 0 := hzero _ (by simpa using (half_pos hρ).le)
  have hsrest : ∀ z : ℂ, z ∈ unitBall ↔ h z ∈ unitBall := by
    have hFix (z : ℂ) (hz : z ∉ unitBall) : h z = z :=
      hfix _ (hS₁.le.trans (le_of_not_gt (fun he => hz (mem_ball_zero_iff.mpr he))))
    intro z
    constructor
    · intro hz
      by_contra hn
      have he := h.injective (hFix (h z) hn)
      exact hn (he.symm ▸ hz)
    · intro hz
      by_contra hn
      exact hn (hFix z hn ▸ hz)
  let hball : ↥unitBall ≃ₜ ↥unitBall := h.subtype hsrest
  let b := (j.symm.trans hball.symm).trans j
  let Q : Set Sphere := d '' {z : ↥unitBall | ‖(z : ℂ)‖ ≤ S}
  have hQV : Q ⊆ Cᶜ := by rintro _ ⟨z, _, rfl⟩; exact (j z).property
  have hQ : IsClosed Q := by
    have he : (Subtype.val : ↥unitBall → ℂ) '' {z : ↥unitBall | ‖(z : ℂ)‖ ≤ S}
        = closedBall 0 S := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_closedBall_zero_iff.mpr hy
      · intro hz
        exact ⟨⟨z, closedBall_subset_ball hS₁ hz⟩, mem_closedBall_zero_iff.mp hz, rfl⟩
    have hcpt := (show IsEmbedding (Subtype.val : ↥unitBall → ℂ) from IsEmbedding.subtypeVal).isCompact_iff.mpr
      (show IsCompact ((Subtype.val : ↥unitBall → ℂ) '' {z : ↥unitBall | ‖(z : ℂ)‖ ≤ S}) by
        rw [he]; exact isCompact_closedBall _ _)
    exact (hcpt.image hd.continuous).isClosed
  have hbfix (p : ↥(Cᶜ)) (hp : (p : Sphere) ∉ Q) : b p = p := by
    let z := j.symm p
    have hn : S < ‖(z : ℂ)‖ := lt_of_not_ge (fun h => hp ⟨z, h, by simp [z, d]⟩)
    have hfix' : hball z = z := Subtype.ext (hfix _ hn.le)
    change j (hball.symm z) = p
    rw [hball.symm_apply_eq.mpr hfix'.symm]
    exact j.apply_symm_apply p
  let G := extendSupported b hC.isClosed.isOpen_compl hQ hQV hbfix
  have hGd (z : ↥unitBall) : G (d z) = d (hball.symm z) := by
    change supportedMap b (j z).val = (j (hball.symm z)).val
    rw [supportedMap_mem b (j z).property]
    change (j (hball.symm (j.symm (j z)))).val = _
    rw [j.symm_apply_apply]
  have hG_preserve : MapsTo G Cᶜ Cᶜ := by
    intro x hx
    change supportedMap b x ∈ Cᶜ
    rw [supportedMap_mem b hx]
    exact (b ⟨x, hx⟩).property
  have hG_infty : G ∞ = ∞ := by
    let z : ↥unitBall := ⟨0, mem_ball_self zero_lt_one⟩
    have hz : d z = ∞ := by
      rw [show d z = (j z).val from rfl, hj z]
      change (around a).symm (coeS (F 0)) = ∞
      rw [hF0, around_symm_zero]
    have hhz : hball z = z := Subtype.ext hh0
    rw [← hz, hGd, hball.symm_apply_eq.mpr hhz.symm]
  let scale : ℂ ≃ₜ ℂ := Homeomorph.smul (Units.mk0 (ρ : ℂ) (by exact_mod_cast hρ.ne'))
  have hscale_open : scale '' unitBall = ball 0 ρ := by
    change (fun z : ℂ => (ρ : ℂ) • z) '' ball 0 1 = ball 0 ρ
    rw [Metric.smul_image_ball (show (ρ : ℂ) ≠ 0 by exact_mod_cast hρ.ne')]
    simp [Complex.norm_real, abs_of_pos hρ]
  have hscale_closed : scale '' closedBall 0 1 = closedBall 0 ρ := by
    change (fun z : ℂ => (ρ : ℂ) • z) '' closedBall 0 1 = closedBall 0 ρ
    rw [Metric.smul_image_closedBall (show (ρ : ℂ) ≠ 0 by exact_mod_cast hρ.ne')]
    simp [Complex.norm_real, abs_of_pos hρ]
  let P : Sphere ≃ₜ Sphere :=
    (scale.onePointCongr.trans g.onePointCongr).trans (around a).symm
  have hP (A : Set ℂ) : P '' (coeS '' A) =
      (fun z => (around a).symm (coeS (g z))) '' (scale '' A) := by
    simp only [image_image]
    rfl
  have hPclosed : P '' (coeS '' closedBall 0 1) ⊆ Cᶜ := by
    rw [hP, hscale_closed]
    rintro _ ⟨z, hz, rfl⟩
    change (around a).symm (coeS (g z)) ∈ Cᶜ
    rw [hg hz]
    let u : ↥unitBall := ⟨z, closedBall_subset_ball hρ₁ hz⟩
    exact hj u ▸ (j u).property
  have hPopen (z : ↥unitBall) (hz : (z : ℂ) ∈ ball 0 ρ) :
      d z ∈ P '' (coeS '' unitBall) := by
    rw [hP, hscale_open]
    refine ⟨z, hz, ?_⟩
    change (around a).symm (coeS (g z)) = d z
    rw [hg (ball_subset_closedBall hz)]
    exact (hj z).symm
  let E := (Inversion.inversion.trans P).trans G
  have hE (D : Set Sphere) : E '' D = G '' (P '' (Inversion.inversion '' D)) := by
    simp only [image_image]
    rfl
  have hE_infty : E ∞ = ∞ := by
    have hs0 : scale 0 = 0 := by change (ρ : ℂ) * 0 = 0; simp
    have hg0 : g 0 = 0 := (hg (mem_closedBall_self hρ.le)).trans hF0
    change G ((around a).symm (coeS (g (scale 0)))) = ∞
    rw [hs0, hg0, around_symm_zero, hG_infty]
  have hEO : E '' (coeS '' unitBall) = (G '' (P '' (coeS '' closedBall 0 1)))ᶜ := by
    rw [hE, inversion_disk, P.image_compl, G.image_compl]
  refine ⟨E, hE_infty, ?_, ?_⟩
  · rw [hEO]
    intro x hx hx'
    exact ((image_mono hPclosed).trans hG_preserve.image_subset) hx' hx
  · rw [hEO, closure_compl, ← G.image_interior, ← P.image_interior, coe_interior_ball]
    apply compl_subset_comm.mp
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hr hx
    have hzR : (z : ℂ) ∈ closedBall 0 R :=
      mem_closedBall_zero_iff.mpr ((show ‖(z : ℂ)‖ < (r : ℝ) from hz).le.trans (le_max_left _ _))
    exact ⟨d (hball z), hPopen _ (hsmall hzR), by rw [hGd, hball.symm_apply_apply]⟩

/-- A compact core is the complement of the finitely many open Jordan disks. -/
private structure Core (U : Set Sphere) where
  count : ℕ
  charts : Fin count → ℂ ≃ₜ ℂ
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (closure (charts i '' unitBall)) (closure (charts j '' unitBall))
  contained : (⋃ i, coeS '' (charts i '' unitBall))ᶜ ⊆ U

private abbrev Core.carrier {U : Set Sphere} (A : Core U) : Set Sphere :=
  (⋃ i, coeS '' (A.charts i '' unitBall))ᶜ

private theorem Core.isCompact {U : Set Sphere} (A : Core U) : IsCompact A.carrier :=
  (isOpen_iUnion fun i => OnePoint.isOpenEmbedding_coe.isOpenMap _
    ((A.charts i).isOpenMap _ isOpen_ball)).isClosed_compl.isCompact

private theorem core_between {U L : Set Sphere} (ho : IsOpen U) (hc : IsConnected U)
    (hi : ∞ ∈ U) (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ A : Core U, L ⊆ interior A.carrier := by
  classical
  obtain ⟨k, C, O, hC, hO, hcov⟩ := finite_full_components ho hc hi hL hLU
  have hcharts (i : Fin k) : ∃ H : ℂ ≃ₜ ℂ,
      C i ⊆ coeS '' (H '' unitBall) ∧ coeS '' closure (H '' unitBall) ⊆ O i := by
    obtain ⟨hci, hconn, hscompl, hciint, hoi, hco, hOL⟩ := hC i
    have h_inf : ∞ ∉ C i := fun h => hOL (hco h) (mem_insert ∞ L)
    obtain ⟨E, hE, hsub, hclosure⟩ := sphere_disk_neighborhood hci hscompl hciint h_inf hconn hoi hco
    obtain ⟨H, hH⟩ := finite_disk_of_sphere_disk E hE
    exact ⟨H, by rwa [hH], by rwa [coe_closure_image_ball, hH]⟩
  choose H hHC hHO using hcharts
  have hdisj : ∀ ⦃i j : Fin k⦄, i ≠ j →
      Disjoint (closure (H i '' unitBall)) (closure (H j '' unitBall)) := by
    intro i j hij
    exact disjoint_left.mpr fun x hxi hxj =>
      disjoint_left.mp (hO hij) (hHO i ⟨x, hxi, rfl⟩) (hHO j ⟨x, hxj, rfl⟩)
  let A : Core U := ⟨k, H, hdisj, by
    rw [← compl_subset_comm]
    exact hcov.trans (iUnion_mono hHC)⟩
  let D : Set Sphere := ⋃ i, coeS '' closure (H i '' unitBall)
  have hDclosed : IsClosed D := isClosed_iUnion_of_finite (fun i => by
    rw [← (H i).image_closure, closure_ball _ one_ne_zero]
    exact (((isCompact_closedBall _ _).image (H i).continuous).image OnePoint.continuous_coe).isClosed)
  have hLD : L ⊆ Dᶜ := by
    intro x hxL hxD
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
    exact (hC i).2.2.2.2.2.2 (hHO i hxi) (mem_insert_of_mem _ hxL)
  have hDA : Dᶜ ⊆ A.carrier :=
    compl_subset_compl.mpr (iUnion_mono fun i => image_mono subset_closure)
  exact ⟨A, hLD.trans (interior_maximal hDA hDclosed.isOpen_compl)⟩

private theorem jordan_exhaustion :
    OMA.R_arxiv_2603_15098_R1_H1_R1_H1_R1.H2 := by
  classical
  intro U ho hc hi
  have : LocallyCompactSpace ↥U := ho.locallyCompactSpace
  let J := CompactExhaustion.choice ↥U
  let L : ℕ → Set Sphere := fun n => Subtype.val '' J n
  have hLc (n : ℕ) : IsCompact (L n) := (J.isCompact n).image continuous_subtype_val
  have hLU (n : ℕ) : L n ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hpick (n : ℕ) (T : Set Sphere) (hT : IsCompact T) (hTU : T ⊆ U) :
      ∃ A : Core U, L n ∪ T ⊆ interior A.carrier :=
    core_between ho hc hi ((hLc n).union hT) (union_subset (hLU n) hTU)
  let A : ℕ → Core U := Nat.rec
    (hpick 0 ∅ isCompact_empty (empty_subset _)).choose
    (fun n C => (hpick (n + 1) C.carrier C.isCompact C.contained).choose)
  have hstep (n : ℕ) : L (n+1) ∪ (A n).carrier ⊆ interior (A (n+1)).carrier :=
    (hpick (n+1) (A n).carrier (A n).isCompact (A n).contained).choose_spec
  have hL (n : ℕ) : L n ⊆ (A n).carrier := by
    cases n with
    | zero =>
      exact subset_union_left.trans ((hpick 0 ∅ isCompact_empty (empty_subset _)).choose_spec.trans interior_subset)
    | succ n => exact subset_union_left.trans ((hstep n).trans interior_subset)
  have hnest (n : ℕ) : (A n).carrier ⊆ interior (A (n+1)).carrier :=
    subset_union_right.trans (hstep n)
  refine ⟨fun n => (A n).count, fun n => (A n).charts, fun n => (A n).disjoint,
    fun n => (A n).isCompact, hnest, ?_, ?_⟩
  · apply Subset.antisymm (iUnion_subset fun n => (A n).contained)
    intro x hx
    obtain ⟨n, hn⟩ := J.exists_mem ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨n, hL n ⟨⟨x, hx⟩, hn, rfl⟩⟩
  · intro p _
    have hm : Monotone (fun n => (A n).carrier) :=
      monotone_nat_of_le_succ (fun n => (hnest n).trans interior_subset)
    intro i j hij
    exact connectedComponentIn_mono p (compl_subset_compl.mpr (hm hij))


end

end OMA.JordanExhaustion

theorem OMA.solution : OMA.R_arxiv_2603_15098_R1_H1_R1_H1_R1.H2 :=
  OMA.JordanExhaustion.jordan_exhaustion
