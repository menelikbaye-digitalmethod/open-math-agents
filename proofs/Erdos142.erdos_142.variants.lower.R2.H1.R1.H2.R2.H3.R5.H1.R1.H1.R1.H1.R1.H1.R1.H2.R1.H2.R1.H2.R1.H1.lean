import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R5_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Port of proofs/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean by its author onto the identical hypothesis statement of this step.

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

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

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_dependent_fin_cons {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = 𝔼 a : X 0, 𝔼 y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset (X 0))
        (Finset.univ : Finset (∀ i : Fin n, X i.succ)) (fun a y => F (Fin.cons a y)))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Filter Topology

theorem exists_positiveGrid_slack (s : ℕ) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧
      (1 + epsilon) ^ (s + 2) ≤ 1 + delta / 2 := by
  have hcontinuous : ContinuousAt (fun x : ℝ => (1 + x) ^ (s + 2)) 0 := by fun_prop
  have htend : Tendsto (fun x : ℝ => (1 + x) ^ (s + 2)) (𝓝 0) (𝓝 1) := by
    simpa using hcontinuous.tendsto
  have heventually : ∀ᶠ x : ℝ in 𝓝 0, (1 + x) ^ (s + 2) < 1 + delta / 2 :=
    htend.eventually_lt_const (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp heventually
  let epsilon := min r 1 / 2
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hepsilon1 : epsilon < 1 := by
    dsimp [epsilon]
    have h := min_le_right r (1 : ℝ)
    linarith
  have hepsilonr : epsilon < r := by
    dsimp [epsilon]
    have h := min_le_left r (1 : ℝ)
    linarith
  refine ⟨epsilon, hepsilon, hepsilon1, le_of_lt (hball epsilon ?_)⟩
  simpa [Real.dist_eq, abs_of_pos hepsilon] using hepsilonr

theorem positiveGrid_power_gap {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {V : ℕ} (hV : 1 ≤ V) : a ^ V + (b - a) ≤ b ^ V := by
  cases V with
  | zero => omega
  | succ n =>
    rw [pow_succ, pow_succ]
    have hgap : b - a ≤ a ^ n * (b - a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ ha) (sub_nonneg.mpr hab)
    calc
      _ ≤ a ^ n * a + a ^ n * (b - a) := add_le_add le_rfl hgap
      _ = a ^ n * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hab n) (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev PositiveGridVertex {j : ℕ} (a : Fin j → ℕ) := ∀ i, Fin (a i)

abbrev PositiveGridShifts {j : ℕ} (a : Fin j → ℕ) (G : Type*) := ∀ i, Fin (a i) → G

def positiveGridVolume {j : ℕ} (a : Fin j → ℕ) : ℕ := ∏ i, a i

noncomputable def positiveGridProduct {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) : ℝ :=
  ∏ b, f b (∑ i, t i (b i))

noncomputable def positiveGridMean {j : ℕ} (a : Fin j → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) : ℝ :=
  𝔼 t, positiveGridProduct a f t

theorem positiveGridVolume_pos {j : ℕ} (a : Fin j → ℕ) (ha : ∀ i, 0 < a i) :
    0 < positiveGridVolume a := Finset.prod_pos (fun i _ => ha i)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem prod_dependent_fin_cons {j : ℕ} {X : Fin (j + 1) → Type*} [∀ i, Fintype (X i)]
    {M : Type*} [CommMonoid M] (F : (∀ i, X i) → M) :
    (∏ x, F x) = ∏ y : ∀ i : Fin j, X i.succ, ∏ a : X 0, F (Fin.cons a y) := by
  calc
    _ = ∏ p : X 0 × (∀ i : Fin j, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by rw [Fintype.prod_prod_type, Finset.prod_comm]

theorem positiveGridMean_first_axis {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) :
    positiveGridMean a f = 𝔼 t : Fin (a 0) → G,
      𝔼 u : PositiveGridShifts (fun i => a i.succ) G,
        positiveGridProduct a f (Fin.cons t u) := by
  exact expect_dependent_fin_cons (fun t => positiveGridProduct a f t)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rootGrid_product {R : Type*} [AddCommMonoid R] (r q l : ℕ)
    (F : Fin r → (Fin l → Fin q) → R → ℝ) (root : Fin r → R) (z : Fin l → Fin q → R) :
    positiveGridProduct (Fin.cons r (fun _ : Fin l => q))
      (fun beta => F (beta 0) (fun i => beta i.succ)) (Fin.cons root z) =
      ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, z a (beta a)) := by
  simp only [positiveGridProduct, prod_dependent_fin_cons, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rfl

theorem rootGrid_mean {R : Type*} [AddCommMonoid R] [Fintype R] (r q l : ℕ)
    (F : Fin r → (Fin l → Fin q) → R → ℝ) :
    positiveGridMean (Fin.cons r (fun _ : Fin l => q))
      (fun beta => F (beta 0) (fun i => beta i.succ)) =
      𝔼 z : Fin l → Fin q → R, 𝔼 root : Fin r → R,
        ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, z a (beta a)) := by
  rw [positiveGridMean_first_axis, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro root _
  exact rootGrid_product r q l F root z

theorem scaledRootGrid_mean {R : Type*} [CommRing R] [Fintype R] (r q l : ℕ)
    (coeff : Fin l → R) (hcoeff : ∀ i, IsUnit (coeff i))
    (F : Fin r → (Fin l → Fin q) → R → ℝ) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 root : Fin r → R,
      ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, coeff a * z a (beta a))) =
      positiveGridMean (Fin.cons r (fun _ : Fin l => q))
        (fun beta => F (beta 0) (fun i => beta i.succ)) := by
  classical
  choose u hu using hcoeff
  let e : (Fin l → Fin q → R) ≃ (Fin l → Fin q → R) :=
    Equiv.piCongrRight (fun a => Equiv.piCongrRight (fun _ : Fin q => (u a).mulLeft))
  have he (z : Fin l → Fin q → R) (a : Fin l) (b : Fin q) : e z a b = coeff a * z a b := by
    change (u a : R) * z a b = coeff a * z a b
    rw [hu]
  rw [rootGrid_mean]
  apply Fintype.expect_equiv e
  intro z
  simp only [he]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def pivotRootFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (w : R) : ℝ :=
  ∏ beta : Fin l → Fin q, f (w + ∑ a, (slope - v a) * z a (beta a))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem rootGrid_volume (r q l : ℕ) :
    positiveGridVolume (Fin.cons r (fun _ : Fin l => q)) = r * q ^ l := by
  simp [positiveGridVolume, Fin.prod_univ_succ]

theorem pivotRootFactor_mean_grid {R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (hunit : ∀ j, IsUnit (slope - v j)) (f : R → ℝ) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 w, pivotRootFactor v slope f z w) =
      positiveGridMean (Fin.cons 1 (fun _ : Fin l => q)) (fun _ => f) := by
  rw [← scaledRootGrid_mean 1 q l (fun j => slope - v j) hunit (fun _ _ => f)]
  apply Finset.expect_congr rfl
  intro z _
  symm
  rw [expect_fin_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.prod_univ_zero, mul_one,
    Fintype.expect_const, pivotRootFactor]

theorem pivot_boolean_product_mean_grid {R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (hunit : ∀ j, IsUnit (slope - v j)) (f : R → ℝ)
    (choice : (Fin l → Fin q) → Bool) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
      if choice beta then
        f (u + ∑ j, (slope - v j) * z j (beta j)) *
        f (w + ∑ j, (slope - v j) * z j (beta j)) else 1) =
      positiveGridMean (Fin.cons 2 (fun _ : Fin l => q))
        (fun beta x => if choice (fun j => beta j.succ) then f x else 1) := by
  rw [← scaledRootGrid_mean 2 q l (fun j => slope - v j) hunit
    (fun _ beta x => if choice beta then f x else 1)]
  apply Finset.expect_congr rfl
  intro z _
  symm
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro u _
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro w _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero, mul_one,
    Fintype.expect_const]
  apply Finset.prod_congr rfl
  intro beta _
  by_cases h : choice beta
  · simp only [h, ite_true]
  · simp only [h, Bool.false_eq_true, ite_false, mul_one]

end Erdos3

end

end OAI
end

section
/-! OpenAI’s rectangular reindexing of the pivot grids and the positive-grid error estimate. Thomas Fredrickson with Codex specialized the proofs to the registry. -/
namespace Erdos142Rectangle
open OAI.Erdos3 Real
open scoped BigOperators

theorem restrict : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R5_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k hk δ hδ
  obtain ⟨ε,hε,hε1,hslack⟩ := exists_positiveGrid_slack (k-2) hδ
  have hk2 : k-2+2=k := by omega
  rw [hk2] at hslack
  obtain ⟨L,hL⟩ := exists_nat_ge (max 2 (-log (δ/2)))
  have hL2 : (2:ℝ) ≤ L := (le_max_left _ _).trans hL
  have herror : exp (-(L:ℝ)) ≤ δ/2 := by
    have hlog := (le_max_right (2:ℝ) (-log (δ/2))).trans hL
    calc
      _ ≤ exp (log (δ/2)) := exp_le_exp.mpr (by linarith)
      _ = _ := exp_log (by linarith)
  refine ⟨ε,L,hε,hε1,by exact_mod_cast hL2,?_⟩
  intro p B hp hB N _ F boxes l hl q hq hqB v a units
  have hcap : (2:ℝ) ≤ B*p := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ p by linarith)]
  have oneBox (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2)
      (choose : PositiveGridVertex (Fin.cons r (fun _ : Fin l => q)) → Bool) :
      positiveGridMean (Fin.cons r (fun _ : Fin l => q))
        (fun b x => if choose b then F x else 1) ≤ (1+δ)^(r*q^l) := by
    let d : Fin (l+1) → ℕ := Fin.cons r (fun _ => q)
    have shape : ∀ i, 1 ≤ d i ∧ (d i:ℝ) ≤ B*p := by
      intro i
      exact Fin.cases ⟨hr,(show (r:ℝ) ≤ 2 by exact_mod_cast hr2).trans hcap⟩
        (fun _ => ⟨hq,hqB⟩) i
    have h := boxes (l+1) (by omega) (by omega) d shape choose
    change positiveGridMean d (fun b x => if choose b then F x else 1) ≤
      ((1+ε)^k)^(positiveGridVolume d) + exp (-(L:ℝ)) at h
    have hv := positiveGridVolume_pos d fun i => (shape i).1
    have hg := positiveGrid_power_gap (by linarith : 1 ≤ 1+δ/2)
      (by linarith : 1+δ/2 ≤ 1+δ) hv
    have hb := (add_le_add (pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ 1+ε) _) hslack
      (positiveGridVolume d)) herror)
    rw [show 1+δ-(1+δ/2)=δ/2 by ring] at hg
    simpa only [d,rootGrid_volume] using h.trans (hb.trans hg)
  constructor
  · change (𝔼 z, 𝔼 w, pivotRootFactor (q:=q) v a F z w) ≤ _
    rw [pivotRootFactor_mean_grid v a units]
    simpa using oneBox 1 (by omega) (by omega) (fun _ => true)
  · intro choice
    rw [pivot_boolean_product_mean_grid v a units F choice]
    exact oneBox 2 (by omega) (by omega) (fun b => choice (fun j => b j.succ))

end Erdos142Rectangle
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R5_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := Erdos142Rectangle.restrict
