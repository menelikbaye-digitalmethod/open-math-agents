import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2

/-! Finite sampling of incident line parameters in dense fourfold configurations. -/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Choose just one incident parameter at each fourfold point. In a dense web,
a positive fraction of ordered samples of these choices fail to determine
all polynomials of degree at most d by evaluation. The vanishing polynomial
may depend on the sample. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ U Q : Finset ℝ², N ≤ U.card →
    (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
    (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
    ρ * (U.card : ℝ) ^ 2 ≤ Q.card →
    ∀ f : ℝ² → ℝ², (∀ q ∈ Q, f q ∈ U ∧ q 1 = f q 0 * q 0 - f q 1) →
    let k := (d + 1) ^ 2
    η * (Q.card : ℝ) ^ k ≤
      (Finset.univ.filter (fun s : Fin k → ↥Q =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => f (s i) j) P = 0)).card

/-- Sampling bound for the evaluation functionals. Until the sampled rows
span the dual space, failure to increase rank requires the next observation
to lie on the zero set of a nonzero polynomial in the current kernel.
There are at most k opportunities for such a failure. -/
def H2 : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∀ (Q : Finset ℝ²) (f : ℝ² → ℝ²),
    let k := (d + 1) ^ 2
    η * (Q.card : ℝ) ^ k ≤
      (Finset.univ.filter (fun s : Fin k → ↥Q =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => f (s i) j) P = 0)).card →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (η / k) * Q.card ≤ (Q.filter (fun q => eval (fun j => f q j) P = 0)).card

/-- Restrict to the points captured by earlier choices before sampling the
next choice. Thus the density constants and degrees depend only on the
initial density and the number of choices. -/
lemma capture (hs : H1) (hr : H2) (m : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U Q : Finset ℝ², N ≤ U.card →
    (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
    (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
    ρ * (U.card : ℝ) ^ 2 ≤ Q.card →
    ∀ f : ℕ → ℝ² → ℝ², (∀ i < m, ∀ q ∈ Q, f i q ∈ U ∧
      q 1 = f i q 0 * q 0 - f i q 1) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∃ S ⊆ Q, c * (U.card : ℝ) ^ 2 ≤ S.card ∧
        ∀ q ∈ S, ∀ i < m, eval (fun j => f i q j) F = 0 := by
  induction m with
  | zero =>
    refine ⟨0, ρ, hρ, 0, ?_⟩
    intro U Q _ _ _ hQ f _
    exact ⟨1, one_ne_zero, totalDegree_one.le, Q, Finset.Subset.rfl, hQ,
      fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨d, c, hc, N, hprev⟩ := ih
    obtain ⟨e, η, hη, M, hsample⟩ := hs c hc
    let w : ℝ := η / (((e + 1) ^ 2 : ℕ) : ℝ)
    have hw : 0 < w := by dsimp [w]; positivity
    refine ⟨d + e, w * c, mul_pos hw hc, max N M, ?_⟩
    intro U Q hsize hcap hfour hQ f hf
    obtain ⟨F, hF, hd, S, hSQ, hS, hvan⟩ :=
      hprev U Q ((le_max_left ..).trans hsize) hcap hfour hQ f
        (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hlast := hf m (Nat.lt_succ_self m)
    have hbad := hsample U S ((le_max_right ..).trans hsize) hcap
      (fun q hq => hfour q (hSQ hq)) hS (f m) (fun q hq => hlast q (hSQ hq))
    obtain ⟨P, hP, he, hmass⟩ := hr e η hη S (f m) hbad
    let T := S.filter (fun q => eval (fun j => f m q j) P = 0)
    refine ⟨F * P, mul_ne_zero hF hP,
      (totalDegree_mul ..).trans (Nat.add_le_add hd he), T,
      (Finset.filter_subset ..).trans hSQ, ?_, ?_⟩
    · calc
        w * c * (U.card : ℝ) ^ 2 = w * (c * (U.card : ℝ) ^ 2) := mul_assoc ..
        _ ≤ w * S.card := mul_le_mul_of_nonneg_left hS hw.le
        _ ≤ T.card := hmass
    · intro q hq i hi
      obtain ⟨hqS, hz⟩ := Finset.mem_filter.mp hq
      rw [map_mul]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact mul_eq_zero_of_left (hvan q hqS i h) _
      · exact mul_eq_zero_of_right _ hz

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2.H1 := by
  intro hs hr ρ hρ
  obtain ⟨d, c, hc, N, h⟩ := capture hs hr 4 ρ hρ
  refine ⟨d, c, hc, N, ?_⟩
  intro A0 A1 A2 A3 Q U hN h01 h02 h03 h12 h13 h23 hcap _ _ _ _ hQ hrain _
  let part : ℕ → Finset ℝ²
    | 0 => A0
    | 1 => A1
    | 2 => A2
    | _ => A3
  have hparts (i : ℕ) (hi : i < 4) (q : ℝ²) (hq : q ∈ Q) :
      ((part i).filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 := by
    obtain ⟨h0, h1, h2, h3⟩ := hrain q hq
    interval_cases i <;> assumption
  have hsub (i : ℕ) (hi : i < 4) : part i ⊆ U := by
    intro a ha
    simp only [U, Finset.mem_union]
    interval_cases i
    · exact Or.inl (Or.inl (Or.inl ha))
    · exact Or.inl (Or.inl (Or.inr ha))
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
  let f (i : ℕ) (q : ℝ²) : ℝ² :=
    if hq : ∃ a, (part i).filter (fun a => q 1 = a 0 * q 0 - a 1) = {a}
      then hq.choose else 0
  have hsingle (i : ℕ) (hi : i < 4) (q : ℝ²) (hq : q ∈ Q) :
      (part i).filter (fun a => q 1 = a 0 * q 0 - a 1) = {f i q} := by
    have hex := Finset.card_eq_one.mp (hparts i hi q hq)
    simpa only [f, dif_pos hex] using hex.choose_spec
  have hfour (q : ℝ²) (hq : q ∈ Q) :
      (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    let p := fun a : ℝ² => q 1 = a 0 * q 0 - a 1
    have add_card (X Y : Finset ℝ²) (hXY : Disjoint X Y) :
        ((X ∪ Y).filter p).card = (X.filter p).card + (Y.filter p).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hXY.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
    obtain ⟨h0, h1, h2, h3⟩ := hrain q hq
    change (((A0 ∪ A1 ∪ A2 ∪ A3).filter p).card) = 4
    rw [add_card _ _ (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩),
      add_card _ _ (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), add_card _ _ h01]
    simp only [p, h0, h1, h2, h3]
  obtain ⟨F, hF, hd, S, hSQ, hS, hz⟩ := h U Q hN hcap hfour hQ f (by
    intro i hi q hq
    have hm : f i q ∈ (part i).filter (fun a => q 1 = a 0 * q 0 - a 1) := by
      rw [hsingle i hi q hq]
      exact Finset.mem_singleton_self _
    exact ⟨hsub i hi (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩)
  refine ⟨F, hF, hd, hS.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  refine Finset.mem_filter.mpr ⟨hSQ hq, ?_⟩
  intro a ha hinc
  have covered (i : ℕ) (hi : i < 4) (hm : a ∈ part i) :
      eval (fun j => a j) F = 0 := by
    have ham : a ∈ (part i).filter (fun b => q 1 = b 0 * q 0 - b 1) :=
      Finset.mem_filter.mpr ⟨hm, hinc⟩
    rw [hsingle i hi q (hSQ hq), Finset.mem_singleton] at ham
    simpa only [ham] using hz q hq i hi
  simp only [U, Finset.mem_union] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact covered 0 (by decide) ha
  · exact covered 1 (by decide) ha
  · exact covered 2 (by decide) ha
  · exact covered 3 (by decide) ha

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1
