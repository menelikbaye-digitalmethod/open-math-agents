import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1 of step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4
-- Credit: @LRC07

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1

/-!
# Exact fan energy in the non-monochromatic branch of Erdős 827

Write N for the number of ordered pairs of distinct equal-radius
triangles counted at their common vertices. Unlike truncation at 12,
this count charges the full shortfall at sparse fans. M counts all
four-sets carrying at least four ordered equal-face pairs.

H1 is the normalized xy=1 selection lemma, independent of the fan count.
H2 is the exact ordered-pair budget before eliminating four-cycles.
H3 is the rectangular conic support of a four-cycle base and its apexes.
We rotate and scale the conic, handling the degenerate case by two lines.
In a counterexample the support has size at most 16, so each base costs
at most 48 versus a gain of 50. This removes all cycle terms. We also
convert the global energy into an explicit local fan threshold for H4.
The last step retains the two matching witnesses of DavidZag's
#137275. The four-cycle framework is due to bnb9001 (#60703, #130417,
#130426). The 17-point certificate uses squared abscissas, with a
separate argument when exactly nine absolute values occur.
-/

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Selection in a normalized rectangular chart. -/
def H1 : Prop := ∀ {X S : Finset ℝ²}, InGeneralPosition (X : Set ℝ²) →
  S ⊆ X → 17 ≤ S.card → ∀ (u v : ℝ² → ℝ) {A : ℝ}, 0 < A →
  (∀ x ∈ S, u x * v x = 1) →
  (∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Double count with all heavy bases and no truncation of sparse fans. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let mult := fun (a : ℝ²) (T : Finset ℝ²) => ((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card
  let N := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (mult a T - 1)
  let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let apex := fun Q : Finset ℝ² => X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁,b₂,b₃,b₄} ∧
      OnCircleOfRadius {a,b₁,b₂} r ∧ OnCircleOfRadius {a,b₂,b₃} r ∧
      OnCircleOfRadius {a,b₃,b₄} r ∧ OnCircleOfRadius {a,b₄,b₁} r)
  let P := (X.powersetCard 4).filter (fun Q => (apex Q).Nonempty)
  let ap := fun Q => (apex Q).card
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
    (P.card ≤ M ∧ 301698 + 19 * Def' + 50 * M ≤ 4 * P.sum ap + N)

/-- The vertices and apexes of one four-cycle base share a rectangular conic. -/
def H3 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  let apex := fun Q : Finset ℝ² => X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁,b₂,b₃,b₄} ∧
      OnCircleOfRadius {a,b₁,b₂} r ∧ OnCircleOfRadius {a,b₂,b₃} r ∧
      OnCircleOfRadius {a,b₃,b₄} r ∧ OnCircleOfRadius {a,b₄,b₁} r)
  let P := (X.powersetCard 4).filter (fun Q => (apex Q).Nonempty)
  let ap := fun Q => (apex Q).card
  ∀ Q ∈ P, ∃ S ⊆ X, ap Q + 4 ≤ S.card ∧
    ∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C

/-- The residual matching problem with a large fan and bounded conic sections. -/
def H4 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let mult := fun (a : ℝ²) (T : Finset ℝ²) => ((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card
  let N := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (mult a T - 1)
  let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card
  301698 + 19 * Def' + 2 * M ≤ N →
  (∃ a ∈ X, ∃ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    14 ≤ mult a T ∧ 325008 + 19 * Def' + 2 * M ≤ 23310 * mult a T) →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 16) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ a ∈ X, let F (r : ℝ) := (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r))
  ∀ (s : ℝ), 13 ≤ (F s).card → ∀ D ∈ (X.erase a).powersetCard 2, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  ∀ r₀ ∈ C, OnCircleOfRadius (insert a D) r₀ →
  (∀ r ∈ insert s C, ¬ ∃ Q ⊆ X, Q.card = 4 ∧ a ∈ Q ∧ ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  (∃ M_s ⊆ F s, (M_s : Set (Finset ℝ²)).PairwiseDisjoint id ∧
    6 ≤ M_s.card ∧ 4 ≤ (M_s.filter (Disjoint D)).card) →
  (∃ r₁ ∈ C, r₁ ≠ r₀ ∧ r₁ ≠ s ∧ ∃ M₁ ⊆ F r₁, (M₁ : Set (Finset ℝ²)).PairwiseDisjoint id ∧ 4 ≤ M₁.card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

-- The line bound and coordinate extensionality are adapted from DavidZag, #137255 (Apache-2.0).

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma collinear_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {α β γ : ℝ} (hnz : α ^ 2 + β ^ 2 ≠ 0) :
    (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    have hdet : (z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0) = 0 := by
      have e1 : α * (z₂ 0 - z₁ 0) + β * (z₂ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₂.2]
      have e2 : α * (z₃ 0 - z₁ 0) + β * (z₃ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₃.2]
      have idA : α * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₃ 1 - z₁ 1) * e1 - (z₂ 1 - z₁ 1) * e2
      have idB : β * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₂ 0 - z₁ 0) * e2 - (z₃ 0 - z₁ 0) * e1
      rcases eq_or_ne α 0 with rfl | ha
      · have hb : β ≠ 0 := by intro hb; rw [hb] at hnz; simp at hnz
        exact (mul_eq_zero.mp idB).resolve_left hb
      · exact (mul_eq_zero.mp idA).resolve_left ha
    refine ⟨z₁, z₂ - z₁, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | hw3
    · refine ⟨0, by simp⟩
    · refine ⟨1, by simp⟩
    · rw [hw3]
      have nz21 : (z₂ 0 - z₁ 0) ^ 2 + (z₂ 1 - z₁ 1) ^ 2 ≠ 0 := ne_sq_sum_ne_zero h12.symm
      rcases ne_or_eq (z₂ 0 - z₁ 0) 0 with hdx | hdx
      · refine ⟨(z₃ 0 - z₁ 0) / (z₂ 0 - z₁ 0), ?_⟩
        apply ext2
        · simp [vadd_eq_add]; field_simp; ring
        · simp [vadd_eq_add]; field_simp; linarith
      · have hdy : z₂ 1 - z₁ 1 ≠ 0 := by
          intro hdy; rw [hdx, hdy] at nz21; simp at nz21
        have hdx3 : z₃ 0 - z₁ 0 = 0 := by
          rw [hdx] at hdet; simp at hdet
          exact hdet.resolve_left hdy
        refine ⟨(z₃ 1 - z₁ 1) / (z₂ 1 - z₁ 1), ?_⟩
        apply ext2
        · simp [vadd_eq_add, hdx]; linarith
        · simp [vadd_eq_add]; field_simp; ring

lemma factor {A B C : ℝ} (nd : A^2+B^2 ≠ 0) :
    ∃ u v K : ℝ, 0 < u^2+v^2 ∧ ∀ x y : ℝ, A*(x^2-y^2)+B*(2*x*y)=C →
      (u*x+v*y)*(v*x-u*y)=K := by
  rcases eq_or_ne A 0 with rfl | h
  · have bn : B ≠ 0 := by intro h; rw [h] at nd; norm_num at nd
    refine ⟨0,1,C/(2*B),by norm_num,?_⟩
    intro x y eq
    apply (eq_div_iff (by positivity : (2:ℝ)*B ≠ 0)).mpr
    linear_combination eq
  · let v := B + Real.sqrt (A^2+B^2)
    have vv : v^2 - A^2 = 2*B*v := by
      unfold v
      nlinarith [Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)]
    refine ⟨A,v,v*C,by positivity,?_⟩
    intro x y eq
    linear_combination v*eq + x*y*vv



lemma scaled17 (normalized17 : H1) {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 17 ≤ S.card) (u v : ℝ² → ℝ) {D K : ℝ}
    (pos : 0 < D) (nk : K ≠ 0)
    (hyp : ∀ x ∈ S, u x * v x = K)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = D*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,prod,ab⟩ : ∃ a b : ℝ, a*b = K ∧ a^2 = b^2 := by
    rcases lt_or_gt_of_ne nk with h|h
    · refine ⟨Real.sqrt (-K),-Real.sqrt (-K),?_,by ring⟩
      rw [mul_neg,← sq,Real.sq_sqrt (by linarith),neg_neg]
    · exact ⟨Real.sqrt K,Real.sqrt K,by rw [← sq,Real.sq_sqrt h.le],rfl⟩
  have na : a ≠ 0 := left_ne_zero_of_mul (prod.trans_ne nk)
  have nb : b ≠ 0 := right_ne_zero_of_mul (prod.trans_ne nk)
  unfold H1 at normalized17
  refine normalized17 gp sx card (fun x => u x/a) (fun x => v x/b)
    (A:=D/a^2) (by positivity) ?_ ?_
  · intro x hx
    rw [div_mul_div_comm,hyp x hx,prod,div_self nk]
  · intro x y
    rw [← sub_div,← sub_div, div_pow,div_pow,← ab,← add_div,iso]
    ring

set_option maxHeartbeats 1500000 in
theorem rectangular17 (normalized17 : H1) {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 17 ≤ S.card) (M : ℝ²) (A B C : ℝ)
    (nd : A^2+B^2 ≠ 0)
    (onCurve : ∀ p ∈ S, A*((4*p 0-M 0)^2-(4*p 1-M 1)^2)+B*(2*(4*p 0-M 0)*(4*p 1-M 1)) = C) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨u,v,K,pos,f⟩ := factor (C:=C) nd
  let U := fun p : ℝ² => u*(4*p 0-M 0)+v*(4*p 1-M 1)
  let V := fun p : ℝ² => v*(4*p 0-M 0)-u*(4*p 1-M 1)
  have hyp : ∀ x ∈ S, U x * V x = K := fun x hx => f _ _ (onCurve x hx)
  have nk : K ≠ 0 := by
    intro k0
    have lu := collinear_le_two gp.1
      (α:=4*u) (β:=4*v) (γ:=-(u*M 0+v*M 1)) (by nlinarith)
    have lv := collinear_le_two gp.1
      (α:=4*v) (β:=-(4*u)) (γ:=u*M 1-v*M 0) (by nlinarith)
    have sub : S ⊆ (X.filter (fun p => 4*u*p 0 + 4*v*p 1 + -(u*M 0+v*M 1) = 0)) ∪
        (X.filter (fun p => 4*v*p 0 + -(4*u)*p 1 + (u*M 1-v*M 0) = 0)) := by
      intro x hx
      rcases mul_eq_zero.mp ((hyp x hx).trans k0) with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨sx hx,by unfold U at g; linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨sx hx,by unfold V at g; linarith⟩)
    have z := (card_le_card sub).trans (card_union_le _ _)
    omega
  refine scaled17 normalized17 gp sx card U V (D:=16*(u^2+v^2)) (by positivity) nk hyp ?_
  intro x y
  unfold U V
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  ring


-- Ordered collisions force a large fan. The 630 incidence count uses
-- the same singleton-subset identity as bnb9001 in #130417.
lemma peak (X : Finset ℝ²) (size : X.card = 37) (w : ℝ² → Finset ℝ² → ℕ)
    (d : ℕ)
    (large : 301698 + d ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (w a T - 1)) :
    ∃ a ∈ X, ∃ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      14 ≤ w a T ∧ 325008 + d ≤ 23310 * w a T := by
  by_contra! no
  let k := (301697 + d) / 23310
  have each : ∀ a ∈ X, (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (w a T - 1)) ≤ 630 * k := by
    intro a ha
    have e : ((X.powersetCard 3).filter (a ∈ ·)) = (X.powersetCard 3).filter ({a} ⊆ ·) :=
      filter_congr (fun T _ => singleton_subset_iff.symm)
    have cnt : ((X.powersetCard 3).filter (a ∈ ·)).card = 630 := by
      rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), size,
        card_singleton]; decide
    have z := sum_le_card_nsmul ((X.powersetCard 3).filter (a ∈ ·)) (fun T => w a T - 1) k
      (by intro T hT; have := no a ha T hT; unfold k; omega)
    rw [smul_eq_mul,cnt] at z
    exact z
  have z := sum_le_card_nsmul X
    (fun a => ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (w a T - 1)) (630 * k) each
  rw [smul_eq_mul,size] at z
  unfold k at z
  omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1.H4 := by
  intro chart count supports core X size gp EX D _h0 _hd hull
  intro a ha F s hs B hb C hC hc r₀ hr₀ hc₀ exclude large second _paths
  by_cases done : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y
  · exact done
  have cap : ∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 16 := by
    rintro S sx ⟨M,A,B,C,nd,onC⟩
    by_contra! big
    exact done (rectangular17 chart gp sx big M A B C nd onC)
  let mult := fun (a : ℝ²) (T : Finset ℝ²) => ((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card
  let N := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (mult a T - 1)
  let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card
  let apex := fun Q : Finset ℝ² => X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁,b₂,b₃,b₄} ∧
      OnCircleOfRadius {a,b₁,b₂} r ∧ OnCircleOfRadius {a,b₂,b₃} r ∧
      OnCircleOfRadius {a,b₃,b₄} r ∧ OnCircleOfRadius {a,b₄,b₁} r)
  let P := (X.powersetCard 4).filter (fun Q => (apex Q).Nonempty)
  let ap := fun Q => (apex Q).card
  have h : P.card ≤ M ∧ 301698 + 19 * D + 50 * M ≤ 4 * P.sum ap + N :=
    (count X size gp).resolve_left done
  have per : ∀ Q ∈ P, ap Q ≤ 12 := by
    intro Q hQ
    obtain ⟨S,sx,fit,curve⟩ := supports X gp Q hQ
    have := cap S sx curve
    change ap Q + 4 ≤ S.card at fit
    omega
  have ub := sum_le_card_nsmul P ap 12 per
  rw [smul_eq_mul] at ub
  have ene : 301698 + 19 * D + 2 * M ≤ N := by omega
  have top := peak X size mult (19 * D + 2 * M) (by rw [← Nat.add_assoc]; exact ene)
  rw [← Nat.add_assoc] at top
  exact core X size gp ene top cap hull a ha s hs B hb C hC hc r₀ hr₀ hc₀ exclude large second

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1
