import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2

/-!
# Degree lower bound, color-class density, and conic vs. higher-degree split

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H4` (impossibility of a regularized
dense four-partite rainbow family of four-point lines on four irreducible plane curves
with no point on a line component) into two geometrically distinct regimes:

1. Unconditionally inside `main`, we prove:
   - Every irreducible curve `G_i` vanishing at a point `p_i ∈ U_i` with no line
     component through `p_i` satisfies `2 ≤ G_i.totalDegree` (ruling out degree `0`
     via irreducibility and degree `1` by constructing the explicit zero-locus line
     through `p_i` in direction `(-a₂, a₁)`).
   - Every color class `U_i` satisfies `η * n ≤ U_i.card`, via the line-incidence map
     from `U_i` onto the star of a point in a disjoint color class `U_j`.
2. Splitting on whether some component is a conic (`G_i.totalDegree = 2`, normalized
   by color permutation to `G0.totalDegree = 2` in `H1`) or all four components have
   degree at least `3` (`H2`) completes the reduction.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Conic-supported regime: at least one irreducible component has degree `2`
(normalized to `G0`), all four have degree in `[2, d]`, and every color class has
linear cardinality at least `η * n`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      η * (n : ℝ) ≤ U0.card → η * (n : ℝ) ≤ U1.card →
      η * (n : ℝ) ≤ U2.card → η * (n : ℝ) ≤ U3.card →
      ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
        G0.totalDegree = 2 → 2 ≤ G1.totalDegree → 2 ≤ G2.totalDegree → 2 ≤ G3.totalDegree →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) → (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) → (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
        (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G0 = 0) →
        (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G1 = 0) →
        (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G2 = 0) →
        (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G3 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ B.card →
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (U0.filter (· ∈ L)).card = 1 ∧
            (U1.filter (· ∈ L)).card = 1 ∧ (U2.filter (· ∈ L)).card = 1 ∧ (U3.filter (· ∈ L)).card = 1) →
          (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) → False

/-- Higher-degree regime: all four irreducible components have degree at least `3`
and every color class has linear cardinality at least `η * n`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      η * (n : ℝ) ≤ U0.card → η * (n : ℝ) ≤ U1.card →
      η * (n : ℝ) ≤ U2.card → η * (n : ℝ) ≤ U3.card →
      ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
        3 ≤ G0.totalDegree → 3 ≤ G1.totalDegree → 3 ≤ G2.totalDegree → 3 ≤ G3.totalDegree →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) → (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) → (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
        (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G0 = 0) →
        (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G1 = 0) →
        (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G2 = 0) →
        (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G3 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ B.card →
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (U0.filter (· ∈ L)).card = 1 ∧
            (U1.filter (· ∈ L)).card = 1 ∧ (U2.filter (· ∈ L)).card = 1 ∧ (U3.filter (· ∈ L)).card = 1) →
          (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) → False

lemma affine_form_of_deg_le_one {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q.totalDegree ≤ 1) :
    ∃ a b c : ℝ, Q = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨Q.coeff u, Q.coeff v, Q.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [coeff_add, coeff_C, coeff_monomial]
  by_cases hw0 : w = 0
  · subst hw0
    have h1 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have h2 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    simp [h1, h2]
  · by_cases hwu : w = u
    · subst hwu
      have h0 : (0 : Fin 2 →₀ ℕ) ≠ u := by
        intro h; have := DFunLike.congr_fun h 0; simp [u] at this
      have hvu : Finsupp.single (1 : Fin 2) 1 ≠ u := by
        intro h; have := DFunLike.congr_fun h 0; simp [u] at this
      have huu : Finsupp.single (0 : Fin 2) 1 = u := rfl
      simp [h0, hvu, huu]
    · by_cases hwv : w = v
      · subst hwv
        have h0 : (0 : Fin 2 →₀ ℕ) ≠ v := by
          intro h; have := DFunLike.congr_fun h 1; simp [v] at this
        have huv : Finsupp.single (0 : Fin 2) 1 ≠ v := by
          intro h; have := DFunLike.congr_fun h 0; simp [v] at this
        have hvv : Finsupp.single (1 : Fin 2) 1 = v := rfl
        simp [h0, huv, hvv]
      · have hgt : 1 < w.sum (fun _ n => n) := by
          by_contra hle
          have hsum : w.sum (fun _ n => n) = w 0 + w 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          have h01 : w 0 + w 1 ≤ 1 := by omega
          have hcase : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · apply hw0; ext i; fin_cases i <;> simp [h0, h1]
          · apply hwu; ext i; fin_cases i <;> simp [u, h0, h1]
          · apply hwv; ext i; fin_cases i <;> simp [v, h0, h1]
        have hcoeff0 : Q.coeff w = 0 := by
          by_contra hne
          have := le_totalDegree (mem_support_iff.mpr hne)
          omega
        have huw : Finsupp.single (0 : Fin 2) 1 ≠ w := Ne.symm hwu
        have hvw : Finsupp.single (1 : Fin 2) 1 ≠ w := Ne.symm hwv
        simp [Ne.symm hw0, huw, hvw, hcoeff0]

lemma totalDegree_ge_two_of_no_line {G : MvPolynomial (Fin 2) ℝ} (hIrr : Irreducible G)
    {p : ℝ²} (hpG : eval (fun i => p i) G = 0)
    (hnoLine : ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
      ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G = 0) :
    2 ≤ G.totalDegree := by
  by_contra! hlt
  have hle1 : G.totalDegree ≤ 1 := by omega
  obtain ⟨a, b, c, hGeq⟩ := affine_form_of_deg_le_one hle1
  have heval : ∀ q : ℝ², eval (fun i => q i) G = c + a * q 0 + b * q 1 := by
    intro q
    rw [hGeq]
    simp [eval_C, eval_X, map_add, map_mul]
  have hp0 : c + a * p 0 + b * p 1 = 0 := by
    simpa [heval p] using hpG
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    have ha0 : a = 0 := not_not.mp ha
    have hb0 : b = 0 := not_not.mp hb
    have hc0 : c = 0 := by rw [ha0, hb0] at hp0; linarith
    rw [ha0, hb0, hc0, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hGeq
    exact hIrr.ne_zero hGeq
  let v : ℝ² := EuclideanSpace.single 0 (-b) + EuclideanSpace.single 1 a
  have hv0 : v 0 = -b := by simp [v]
  have hv1 : v 1 = a := by simp [v]
  have hv_ne0 : v ≠ 0 := by
    intro hvz
    have h0 : v 0 = 0 := by rw [hvz]; rfl
    have h1 : v 1 = 0 := by rw [hvz]; rfl
    rw [hv0] at h0
    rw [hv1] at h1
    rcases hab with ha | hb
    · exact ha h1
    · exact hb (neg_eq_zero.mp h0)
  apply hnoLine
  refine ⟨p, p + v, ?_, left_mem_affineSpan_pair ℝ p (p + v), ?_⟩
  · intro heq
    apply hv_ne0
    have hsub : (p + v) - p = 0 := by rw [← heq, sub_self]
    simpa using hsub
  · intro q hqL
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hqL
    have hqeq : q = t • ((p + v) -ᵥ p) +ᵥ p := ht.symm.trans (AffineMap.lineMap_apply p (p + v) t)
    have hq0 : q 0 = t * (-b) + p 0 := by
      have := congrArg (fun z : ℝ² => z 0) hqeq
      simpa [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, hv0] using this
    have hq1 : q 1 = t * a + p 1 := by
      have := congrArg (fun z : ℝ² => z 1) hqeq
      simpa [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, hv1] using this
    rw [heval q, hq0, hq1]
    linarith

lemma color_card_ge_of_rainbow {n : ℕ} {η : ℝ} {S Ua Ub : Finset ℝ²}
    {B : Finset (AffineSubspace ℝ ℝ²)} (hdisj : Disjoint Ua Ub)
    {p : ℝ²} (hp : p ∈ Ua) (hdeg : η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (Ub.filter (fun q => q ∈ L)).card = 1) :
    η * (n : ℝ) ≤ (Ub.card : ℝ) := by
  have hsub : B.filter (fun L => p ∈ L) ⊆ Ub.image (fun q => line[ℝ, p, q]) := by
    intro L hL
    obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hL4, hUb1⟩ := hB L hLB
    obtain ⟨⟨x, _, y, _, _, hLeq⟩, _⟩ := hL4
    obtain ⟨q, hqF⟩ := Finset.card_pos.mp
      (by omega : 0 < (Ub.filter (fun q => q ∈ L)).card)
    obtain ⟨hqUb, hqL⟩ := Finset.mem_filter.mp hqF
    have hpq : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hqUb)
    subst hLeq
    exact Finset.mem_image.mpr ⟨q, hqUb, affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq⟩
  have hcard : (B.filter (fun L => p ∈ L)).card ≤ Ub.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcardR : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ (Ub.card : ℝ) := by exact_mod_cast hcard
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H4 := by
  intro h1 h2 d η hη
  obtain ⟨N1, hN1⟩ := h1 d η hη
  obtain ⟨N2, hN2⟩ := h2 d η hη
  refine ⟨max (max N1 N2) 1, ?_⟩
  intro n hn S U0 U1 U2 U3 hSn hnc hU0 hU1 hU2 hU3 hd01 hd02 hd03 hd12 hd13 hd23
    G0 G1 G2 G3 hI0 hI1 hI2 hI3 hdG0 hdG1 hdG2 hdG3 hZ0 hZ1 hZ2 hZ3 hL0 hL1 hL2 hL3
    B hBcard hBrain hBdeg
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN1 : N1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnN2 : N2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hBpos : 0 < B.card := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hposR : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hBcard
    exact_mod_cast hposR
  obtain ⟨L₀, hL₀B⟩ := Finset.card_pos.mp hBpos
  obtain ⟨_, h0c, h1c, h2c, h3c⟩ := hBrain L₀ hL₀B
  obtain ⟨p0, hp0F⟩ := Finset.card_pos.mp (by omega : 0 < (U0.filter (fun p => p ∈ L₀)).card)
  obtain ⟨p1, hp1F⟩ := Finset.card_pos.mp (by omega : 0 < (U1.filter (fun p => p ∈ L₀)).card)
  obtain ⟨p2, hp2F⟩ := Finset.card_pos.mp (by omega : 0 < (U2.filter (fun p => p ∈ L₀)).card)
  obtain ⟨p3, hp3F⟩ := Finset.card_pos.mp (by omega : 0 < (U3.filter (fun p => p ∈ L₀)).card)
  have hp0 : p0 ∈ U0 := (Finset.mem_filter.mp hp0F).1
  have hp1 : p1 ∈ U1 := (Finset.mem_filter.mp hp1F).1
  have hp2 : p2 ∈ U2 := (Finset.mem_filter.mp hp2F).1
  have hp3 : p3 ∈ U3 := (Finset.mem_filter.mp hp3F).1
  have hdeg0 : 2 ≤ G0.totalDegree := totalDegree_ge_two_of_no_line hI0 (hZ0 p0 hp0) (hL0 p0 hp0)
  have hdeg1 : 2 ≤ G1.totalDegree := totalDegree_ge_two_of_no_line hI1 (hZ1 p1 hp1) (hL1 p1 hp1)
  have hdeg2 : 2 ≤ G2.totalDegree := totalDegree_ge_two_of_no_line hI2 (hZ2 p2 hp2) (hL2 p2 hp2)
  have hdeg3 : 2 ≤ G3.totalDegree := totalDegree_ge_two_of_no_line hI3 (hZ3 p3 hp3) (hL3 p3 hp3)
  have hp0U : p0 ∈ U0 ∪ U1 ∪ U2 ∪ U3 := by simp [hp0]
  have hp1U : p1 ∈ U0 ∪ U1 ∪ U2 ∪ U3 := by simp [hp1]
  have hcU0 : η * (n : ℝ) ≤ (U0.card : ℝ) :=
    color_card_ge_of_rainbow hd01.symm hp1 (hBdeg p1 hp1U)
      (fun L hL => ⟨(hBrain L hL).1, (hBrain L hL).2.1⟩)
  have hcU1 : η * (n : ℝ) ≤ (U1.card : ℝ) :=
    color_card_ge_of_rainbow hd01 hp0 (hBdeg p0 hp0U)
      (fun L hL => ⟨(hBrain L hL).1, (hBrain L hL).2.2.1⟩)
  have hcU2 : η * (n : ℝ) ≤ (U2.card : ℝ) :=
    color_card_ge_of_rainbow hd02 hp0 (hBdeg p0 hp0U)
      (fun L hL => ⟨(hBrain L hL).1, (hBrain L hL).2.2.2.1⟩)
  have hcU3 : η * (n : ℝ) ≤ (U3.card : ℝ) :=
    color_card_ge_of_rainbow hd03 hp0 (hBdeg p0 hp0U)
      (fun L hL => ⟨(hBrain L hL).1, (hBrain L hL).2.2.2.2⟩)
  by_cases hG0_2 : G0.totalDegree = 2
  · exact hN1 n hnN1 S U0 U1 U2 U3 hSn hnc hU0 hU1 hU2 hU3 hd01 hd02 hd03 hd12 hd13 hd23
      hcU0 hcU1 hcU2 hcU3 G0 G1 G2 G3 hI0 hI1 hI2 hI3 hG0_2 hdeg1 hdeg2 hdeg3
      hdG0 hdG1 hdG2 hdG3 hZ0 hZ1 hZ2 hZ3 hL0 hL1 hL2 hL3 B hBcard hBrain hBdeg
  by_cases hG1_2 : G1.totalDegree = 2
  · exact hN1 n hnN1 S U1 U0 U2 U3 hSn hnc hU1 hU0 hU2 hU3 hd01.symm hd12 hd13 hd02 hd03 hd23
      hcU1 hcU0 hcU2 hcU3 G1 G0 G2 G3 hI1 hI0 hI2 hI3 hG1_2 hdeg0 hdeg2 hdeg3
      hdG1 hdG0 hdG2 hdG3 hZ1 hZ0 hZ2 hZ3 hL1 hL0 hL2 hL3 B hBcard
      (fun L hL => let ⟨a, b, c, d, e⟩ := hBrain L hL; ⟨a, c, b, d, e⟩)
      (fun p hp => hBdeg p (by simp only [Finset.mem_union] at hp ⊢; tauto))
  by_cases hG2_2 : G2.totalDegree = 2
  · exact hN1 n hnN1 S U2 U1 U0 U3 hSn hnc hU2 hU1 hU0 hU3 hd12.symm hd02.symm hd23 hd01.symm hd13 hd03
      hcU2 hcU1 hcU0 hcU3 G2 G1 G0 G3 hI2 hI1 hI0 hI3 hG2_2 hdeg1 hdeg0 hdeg3
      hdG2 hdG1 hdG0 hdG3 hZ2 hZ1 hZ0 hZ3 hL2 hL1 hL0 hL3 B hBcard
      (fun L hL => let ⟨a, b, c, d, e⟩ := hBrain L hL; ⟨a, d, c, b, e⟩)
      (fun p hp => hBdeg p (by simp only [Finset.mem_union] at hp ⊢; tauto))
  by_cases hG3_2 : G3.totalDegree = 2
  · exact hN1 n hnN1 S U3 U1 U2 U0 hSn hnc hU3 hU1 hU2 hU0 hd13.symm hd23.symm hd03.symm hd12 hd01.symm hd02.symm
      hcU3 hcU1 hcU2 hcU0 G3 G1 G2 G0 hI3 hI1 hI2 hI0 hG3_2 hdeg1 hdeg2 hdeg0
      hdG3 hdG1 hdG2 hdG0 hZ3 hZ1 hZ2 hZ0 hL3 hL1 hL2 hL0 B hBcard
      (fun L hL => let ⟨a, b, c, d, e⟩ := hBrain L hL; ⟨a, e, c, d, b⟩)
      (fun p hp => hBdeg p (by simp only [Finset.mem_union] at hp ⊢; tauto))
  exact hN2 n hnN2 S U0 U1 U2 U3 hSn hnc hU0 hU1 hU2 hU3 hd01 hd02 hd03 hd12 hd13 hd23
    hcU0 hcU1 hcU2 hcU3 G0 G1 G2 G3 hI0 hI1 hI2 hI3 (by omega) (by omega) (by omega) (by omega)
    hdG0 hdG1 hdG2 hdG3 hZ0 hZ1 hZ2 hZ3 hL0 hL1 hL2 hL3 B hBcard hBrain hBdeg

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2
