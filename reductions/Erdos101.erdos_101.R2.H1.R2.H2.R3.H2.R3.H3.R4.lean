import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3
import Mathlib

/-! The finite triangle-ratio question can be restricted to a single order
of the three marked roles, where each admissible ratio is positive. Split
the lines by the signs of their three projected differences and retain a
class of density ρ/8. Double counting restores each energy bound after
thinning. The first hypothesis gives the separating linear projection.
The second asks for bounded positive ratios in a common order class. -/

/- Finite sign classes and double counting for the four-role line step. -/

open scoped BigOperators
open Finset

namespace MenelausDensityHelpers

theorem commonSignClass {L : Type*} [DecidableEq L] (A : Finset L) (D : Fin 3 → L → ℝ)
    (nonzero : ∀ l ∈ A, ∀ i, D i l ≠ 0) {q : ℝ} (density : 8*q ≤ (A.card : ℝ)) :
    ∃ B ⊆ A, q ≤ (B.card : ℝ) ∧ ∀ l ∈ B, ∀ m ∈ B, ∀ i, 0 < D i l * D i m := by
  let shade (l : L) : Bool × Bool × Bool :=
    (decide (0 < D 0 l), decide (0 < D 1 l), decide (0 < D 2 l))
  obtain ⟨s, _, hs⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A) (t := univ) (f := shade) (b := q)
    (fun _ _ => mem_univ _) univ_nonempty (by simpa [nsmul_eq_mul] using density)
  refine ⟨A.filter (fun l => shade l = s), filter_subset _ _, hs, ?_⟩
  intro l hl m hm i
  obtain ⟨hlA, hlS⟩ := mem_filter.mp hl
  obtain ⟨hmA, hmS⟩ := mem_filter.mp hm
  have sameShade := hlS.trans hmS.symm
  have same : decide (0<D i l) = decide (0<D i m) := by
    fin_cases i
    · exact congrArg Prod.fst sameShade
    · exact congrArg (fun s => s.2.1) sameShade
    · exact congrArg (fun s => s.2.2) sameShade
  by_cases hL : 0<D i l <;> by_cases hM : 0<D i m
  · exact mul_pos hL hM
  · simp [hL,hM] at same
  · simp [hL,hM] at same
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hL) (nonzero l hlA i))
      (lt_of_le_of_ne (le_of_not_gt hM) (nonzero m hmA i))

theorem energy {P L : Type*} [DecidableEq P] [DecidableEq L]
    (V : Finset P) (A : Finset L) (I : P → L → Prop) [∀ p l, Decidable (I p l)]
    {n : ℕ} (size : V.card ≤ n) (one : ∀ l ∈ A, (V.filter fun p => I p l).card = 1)
    {density : ℝ} (hd0 : 0 ≤ density) (hDense : density*(n:ℝ)^2 ≤ (A.card:ℝ)) :
    density^2*(n:ℝ)^3 ≤ ∑ p ∈ V, (((A.filter fun l => I p l).card : ℝ)^2) := by
  let d (p : P) := (A.filter fun l => I p l).card
  let E := ∑ p ∈ V, (d p : ℝ)^2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSum : ∑ p ∈ V, d p = A.card := calc
    _ = ∑ l ∈ A, (V.filter fun p => I p l).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow I
    _ = _ := by rw [sum_congr rfl one]; simp
  have hS : ∑ p ∈ V, (d p : ℝ) = (A.card : ℝ) := by exact_mod_cast hSum
  have hCS := sq_sum_le_card_mul_sum_sq (s := V) (f := fun p => (d p : ℝ))
  rw [hS] at hCS
  change (A.card:ℝ)^2 ≤ (V.card:ℝ)*E at hCS
  have capacity : (V.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast size
  have squared : (density*(n:ℝ)^2)^2 ≤ (A.card:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hDense 2
  change density^2*(n:ℝ)^3 ≤ E
  by_cases hn : n = 0
  · simp [hn, hE]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have scaled : density^2*(n:ℝ)^3*(n:ℝ) ≤ E*(n:ℝ) := calc
    _ = (density*(n:ℝ)^2)^2 := by ring
    _ ≤ (n:ℝ)*E := squared.trans (hCS.trans (mul_le_mul_of_nonneg_right capacity hE))
    _ = _ := mul_comm _ _
  by_contra! reversed
  exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right reversed hnR)

end MenelausDensityHelpers

open scoped Classical BigOperators
open Finset

namespace MenelausCommonOrder

private abbrev Point := EuclideanSpace ℝ (Fin 2)
private abbrev Line := AffineSubspace ℝ Point

private def Coherent (f : Point →ₗ[ℝ] ℝ) (V0 V1 V2 : Finset Point) (B : Finset Line) : Prop :=
  ∀ L ∈ B, ∀ M ∈ B,
  ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ x' ∈ V0, ∀ y' ∈ V1, ∀ z' ∈ V2,
  x ∈ L → y ∈ L → z ∈ L → x' ∈ M → y' ∈ M → z' ∈ M →
  0 < (f z-f x)*(f z'-f x') ∧ 0 < (f y-f z)*(f y'-f z') ∧
  0 < (f y-f x)*(f y'-f x')

private theorem selectRolePoint (V : Finset Point) (A : Finset Line)
    (unique : ∀ L ∈ A, (V.filter (fun p => p ∈ L)).card = 1) :
    ∃ p : Line → Point, ∀ L ∈ A, p L ∈ V ∧ p L ∈ L ∧ ∀ x ∈ V, x ∈ L → x = p L := by
  classical
  have h (L : Line) : ∃ p : Point,
      (p ∈ V ∧ p ∈ L ∧ ∀ x ∈ V, x ∈ L → x = p) ∨ L ∉ A := by
    by_cases hl : L ∈ A
    · obtain ⟨p, hsingle⟩ := Finset.card_eq_one.mp (unique L hl)
      have hp : p ∈ V.filter (fun x => x ∈ L) := by simp [hsingle]
      refine ⟨p, Or.inl ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2, ?_⟩⟩
      intro x hx hxl
      have hxm := mem_filter.mpr ⟨hx, hxl⟩
      simpa only [hsingle, mem_singleton] using hxm
    · exact ⟨0, Or.inr hl⟩
  choose p hp using h
  exact ⟨p, fun L hL => (hp L).resolve_right (fun absent => absent hL)⟩

theorem extract {S V0 V1 V2 : Finset Point} {A : Finset Line}
    (f : Point →ₗ[ℝ] ℝ) (inj : Set.InjOn f (S : Set Point))
    (sub0 : V0 ⊆ S) (sub1 : V1 ⊆ S) (sub2 : V2 ⊆ S)
    (dis01 : Disjoint V0 V1) (dis02 : Disjoint V0 V2) (dis12 : Disjoint V1 V2)
    (one0 : ∀ L ∈ A, (V0.filter fun p => p ∈ L).card = 1)
    (one1 : ∀ L ∈ A, (V1.filter fun p => p ∈ L).card = 1)
    (one2 : ∀ L ∈ A, (V2.filter fun p => p ∈ L).card = 1)
    {q : ℝ} (density : 8*q ≤ (A.card:ℝ)) :
    ∃ B ⊆ A, q ≤ (B.card:ℝ) ∧ Coherent f V0 V1 V2 B := by
  classical
  obtain ⟨p0, spec0⟩ := selectRolePoint V0 A one0
  obtain ⟨p1, spec1⟩ := selectRolePoint V1 A one1
  obtain ⟨p2, spec2⟩ := selectRolePoint V2 A one2
  have different {V W : Finset Point} (hV : V ⊆ S) (hW : W ⊆ S) (dis : Disjoint V W)
      {x y : Point} (hx : x ∈ V) (hy : y ∈ W) : f x ≠ f y := by
    intro heq
    have he := inj (hV hx) (hW hy) heq
    subst y
    exact Finset.disjoint_left.mp dis hx hy
  let dif (i : Fin 3) (L : Line) : ℝ :=
    if i=0 then f (p2 L)-f (p0 L)
    else if i=1 then f (p1 L)-f (p2 L)
    else f (p1 L)-f (p0 L)
  have nozero (L : Line) (hl : L ∈ A) (i : Fin 3) : dif i L ≠ 0 := by
    have d02 := different sub0 sub2 dis02 (spec0 L hl).1 (spec2 L hl).1
    have d12 := different sub1 sub2 dis12 (spec1 L hl).1 (spec2 L hl).1
    have d01 := different sub0 sub1 dis01 (spec0 L hl).1 (spec1 L hl).1
    fin_cases i
    · simpa [dif, sub_ne_zero] using d02.symm
    · simpa [dif, sub_ne_zero] using d12
    · simpa [dif, sub_ne_zero] using d01.symm
  obtain ⟨B,hSub,hCard,hs⟩ := MenelausDensityHelpers.commonSignClass A dif nozero density
  refine ⟨B,hSub,hCard,?_⟩
  intro L hL M hM x hx y hy z hz x' hx' y' hy' z' hz' hxL hyL hzL hxM hyM hzM
  have hLA := hSub hL
  have hMA := hSub hM
  rw [(spec0 L hLA).2.2 x hx hxL, (spec1 L hLA).2.2 y hy hyL, (spec2 L hLA).2.2 z hz hzL,
    (spec0 M hMA).2.2 x' hx' hxM, (spec1 M hMA).2.2 y' hy' hyM, (spec2 M hMA).2.2 z' hz' hzM]
  exact ⟨by simpa [dif] using hs L hL M hM 0,
    by simpa [dif] using hs L hL M hM 1, by simpa [dif] using hs L hL M hM 2⟩

end MenelausCommonOrder

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4

open EuclideanGeometry Finset MvPolynomial
open scoped Classical BigOperators

/-- The original Menelaus expression must take its values in the common finite set. -/
private def RatioWitness (V0 V1 V2 : Finset ℝ²)
    (B : Finset (AffineSubspace ℝ ℝ²)) (K : Finset ℝˣ) : Prop :=
  ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
  ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
  x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
  x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
  w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
  ∀ t1 t2 t3 : ℝ,
  w1 = (1 - t1) • x + t1 • y →
  z = (1 - t2) • x + t2 • w2 →
  z = (1 - t3) • w3 + t3 • y →
  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

def H1 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ∃ f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, Set.InjOn f (S : Set _)

def H2 : Prop := (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
  Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
  Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ρ * (S.card : ℝ) ≤ V0.card →
  ρ * (S.card : ℝ) ≤ V1.card →
  ρ * (S.card : ℝ) ≤ V2.card →
  ρ * (S.card : ℝ) ≤ V3.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V2, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V3, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  (∃ f : ℝ² →ₗ[ℝ] ℝ, MenelausCommonOrder.Coherent f V0 V1 V2 A) →
  ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧ (∀ u ∈ K, 0 < (u : ℝ)) ∧
  RatioWitness V0 V1 V2 B K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3.H3 := by
  classical
  intro project bounded incidence polynomial ρ hρ
  have smallPos : 0 < ρ/8 := div_pos hρ (by norm_num)
  have smallLe : ρ/8 ≤ ρ := div_le_self hρ.le (by norm_num)
  obtain ⟨k, η, hη, N, applyBound⟩ := bounded incidence polynomial (ρ/8) smallPos
  refine ⟨k, η, hη, N, ?_⟩
  intro S hN hNC V0 V1 V2 V3 sub0 sub1 sub2 sub3 dis01 dis02 dis03 dis12 dis13 dis23
    size0 size1 size2 size3 A hDense valid _ _ _ _
  obtain ⟨f, inj⟩ := project S
  have lower {V : Finset ℝ²} (h : ρ*(S.card:ℝ) ≤ (V.card:ℝ)) :
      (ρ/8)*(S.card:ℝ) ≤ (V.card:ℝ) :=
    (mul_le_mul_of_nonneg_right smallLe (Nat.cast_nonneg _)).trans h
  have density8 : 8*((ρ/8)*(S.card:ℝ)^2) ≤ (A.card:ℝ) := calc
    _ = ρ*(S.card:ℝ)^2 := by ring
    _ ≤ _ := hDense
  obtain ⟨A',hSub,hDense',common⟩ := MenelausCommonOrder.extract f inj sub0 sub1 sub2
    dis01 dis02 dis12 (fun L hL => (valid L hL).2.1)
    (fun L hL => (valid L hL).2.2.1) (fun L hL => (valid L hL).2.2.2.1) density8
  have valid' (L) (hL : L ∈ A') := valid L (hSub hL)
  have e0 := MenelausDensityHelpers.energy V0 A' (fun p L => p ∈ L) (card_le_card sub0)
    (fun L hL => (valid' L hL).2.1) smallPos.le hDense'
  have e1 := MenelausDensityHelpers.energy V1 A' (fun p L => p ∈ L) (card_le_card sub1)
    (fun L hL => (valid' L hL).2.2.1) smallPos.le hDense'
  have e2 := MenelausDensityHelpers.energy V2 A' (fun p L => p ∈ L) (card_le_card sub2)
    (fun L hL => (valid' L hL).2.2.2.1) smallPos.le hDense'
  have e3 := MenelausDensityHelpers.energy V3 A' (fun p L => p ∈ L) (card_le_card sub3)
    (fun L hL => (valid' L hL).2.2.2.2) smallPos.le hDense'
  obtain ⟨B,hBA,hB,K,hK,_,hRatio⟩ := applyBound S hN hNC V0 V1 V2 V3 sub0 sub1 sub2 sub3
    dis01 dis02 dis03 dis12 dis13 dis23 (lower size0) (lower size1) (lower size2) (lower size3)
    A' hDense' valid' e0 e1 e2 e3 ⟨f,common⟩
  exact ⟨B,hBA.trans hSub,hB,K,hK,hRatio⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4
