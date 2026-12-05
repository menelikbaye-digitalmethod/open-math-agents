import OMAStatements.S_mo_206938

/- Crux:
   ∀ z z' : ℂ, PositiveParameters z z' → ∀ ε : ℝ, 0 < ε →
     ∀ᶠ ξ in 𝓝[Set.Ioo (0 : ℝ) 1] 1, badMass z z' ξ ε ≤ 1/2. -/

open scoped BigOperators Topology
open Filter Set MeasureTheory Finset Polynomial
open OMA.S_mo_206938

namespace OMA.Mo206938

private noncomputable def rootProduct {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    ℝ[X] :=
  ∏ i ∈ s, (X - C (b i))

private noncomputable def linearProduct {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    ℝ[X] :=
  ∏ i ∈ s, (1 - C (b i) * X)

private noncomputable def shiftedRatio {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℝ) (δ : ℝ) (i : ι) : ℝ :=
  ∏ j ∈ s.erase i, (b i - (b j + δ)) / (b i - b j)

private theorem monic_rootProduct {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (rootProduct s b).Monic :=
  monic_prod_X_sub_C b s

private theorem natDegree_rootProduct {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (rootProduct s b).natDegree = s.card := by
  simp [rootProduct, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (b i))]

private theorem degree_rootProduct {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (rootProduct s b).degree = s.card := by
  rw [degree_eq_natDegree (monic_rootProduct s b).ne_zero, natDegree_rootProduct]

private theorem eval_rootProduct {ι : Type*} (s : Finset ι) (b : ι → ℝ) (x : ℝ) :
    (rootProduct s b).eval x = ∏ i ∈ s, (x - b i) := by
  simp [rootProduct, eval_prod]

private theorem rootProduct_shift {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) (hb : Set.InjOn b s) (δ : ℝ) :
    rootProduct s (fun i => b i + δ) - rootProduct s b =
      ∑ i ∈ s, C (-δ * shiftedRatio s b δ i) * rootProduct (s.erase i) b := by
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hb ?_ ?_ ?_
  · calc
      _ < (rootProduct s (fun i => b i + δ)).degree :=
        degree_sub_lt_left (by simp [degree_rootProduct])
          (monic_rootProduct _ _).ne_zero
          ((monic_rootProduct _ _).trans (monic_rootProduct _ _).symm)
      _ = _ := degree_rootProduct _ _
  · refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    calc
      _ ≤ (rootProduct (s.erase i) b).degree := by
        calc
          _ ≤ 0 + (rootProduct (s.erase i) b).degree :=
            degree_mul_le_of_le degree_C_le le_rfl
          _ = _ := zero_add _
      _ < _ := by
        rw [degree_rootProduct]
        exact WithBot.coe_lt_coe.mpr (card_erase_lt_of_mem hi)
  · intro i hi
    have hb0 : ∏ j ∈ s.erase i, (b i - b j) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
      intro he
      exact (mem_erase.mp hj).1 (hb hi (mem_erase.mp hj).2 he).symm
    have hr : (∏ j ∈ s.erase i, (b i - (b j + δ))) =
        shiftedRatio s b δ i * ∏ j ∈ s.erase i, (b i - b j) := by
      rw [shiftedRatio, prod_div_distrib, div_mul_cancel₀ _ hb0]
    rw [eval_sub, eval_rootProduct, eval_rootProduct, ← mul_prod_erase s _ hi,
      ← mul_prod_erase s (fun j => b i - b j) hi]
    simp only [sub_self, zero_mul, sub_zero, eval_finsetSum]
    rw [Finset.sum_eq_single_of_mem i hi, eval_mul, eval_C, eval_rootProduct, hr]
    · rw [show b i - (b i + δ) = -δ by ring, mul_assoc]
    · intro j hj hji
      rw [eval_mul, eval_rootProduct, Finset.prod_eq_zero (mem_erase.mpr ⟨hji.symm, hi⟩)
        (sub_self _), mul_zero]

private theorem reflect_rootProduct {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) :
    (rootProduct s b).reflect s.card = linearProduct s b := by
  induction s using Finset.induction_on with
  | empty => simp [rootProduct, linearProduct, reflect_one]
  | @insert i s hi ih =>
    have h : (X - C (b i) : ℝ[X]).reflect 1 = 1 - C (b i) * X := by
      rw [reflect_sub, ← pow_one (X : ℝ[X])]
      simp [reflect_C]
    rw [card_insert_of_notMem hi, rootProduct, prod_insert hi, Nat.add_comm]
    change ((X - C (b i)) * rootProduct s b).reflect (1 + s.card) = _
    rw [reflect_mul _ _ (natDegree_X_sub_C _).le (natDegree_rootProduct s b).le, h, ih]
    simp only [linearProduct, prod_insert hi]

private theorem reflect_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).reflect m = ∑ i ∈ s, (f i).reflect m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

private theorem linearProduct_shift {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) (hb : Set.InjOn b s) (δ : ℝ) :
    linearProduct s (fun i => b i + δ) - linearProduct s b =
      (∑ i ∈ s, C (-δ * shiftedRatio s b δ i) * linearProduct (s.erase i) b) * X := by
  have h := congrArg (Polynomial.reflect s.card) (rootProduct_shift s b hb δ)
  rw [reflect_sub, reflect_rootProduct, reflect_rootProduct, reflect_sum] at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc : (s.erase i).card + 1 = s.card := by
    rw [card_erase_of_mem hi, Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)]
  have hr : (rootProduct (s.erase i) b).reflect s.card =
      linearProduct (s.erase i) b * X := by
    rw [← hc, ← mul_one (rootProduct (s.erase i) b),
      reflect_mul _ _ (natDegree_rootProduct _ _).le (by simp),
      reflect_rootProduct, reflect_one, pow_one]
  rw [reflect_C_mul, hr, mul_assoc]

private theorem linearProduct_coeff_zero {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (linearProduct s b).coeff 0 = 1 := by
  simp [linearProduct, coeff_zero_prod, mul_coeff_zero]

private theorem linearProduct_coeff_one {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (linearProduct s b).coeff 1 = -∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearProduct, coeff_one]
  | insert i s hi ih =>
    rw [linearProduct, prod_insert hi]
    change ((1 - C (b i) * X) * linearProduct s b).coeff 1 = _
    rw [mul_coeff_one, linearProduct_coeff_zero, ih, sum_insert hi]
    simp [coeff_one, coeff_mul_X]

private theorem mul_linear_coeff_two (a : ℝ) (p : ℝ[X]) :
    ((1 - C a * X) * p).coeff 2 = p.coeff 2 - a * p.coeff 1 := by
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, mul_comm X p, coeff_C_mul]
  rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_X]

private theorem linearProduct_coeff_two {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    2 * (linearProduct s b).coeff 2 =
      (∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, (b i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearProduct, coeff_one]
  | insert i s hi ih =>
    rw [linearProduct, prod_insert hi]
    change 2 * ((1 - C (b i) * X) * linearProduct s b).coeff 2 = _
    rw [mul_linear_coeff_two, linearProduct_coeff_one, sum_insert hi, sum_insert hi]
    linarith [show (b i + ∑ j ∈ s, b j) ^ 2 =
      (b i) ^ 2 + 2 * b i * (∑ j ∈ s, b j) + (∑ j ∈ s, b j) ^ 2 by ring]

private theorem shiftedRatio_moments {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) (hb : Set.InjOn b s) {δ : ℝ} (hδ : δ ≠ 0) :
    (∑ i ∈ s, shiftedRatio s b δ i) = s.card ∧
    (∑ i ∈ s, shiftedRatio s b δ i * b i) =
      (∑ i ∈ s, b i) - δ * (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 := by
  let q := shiftedRatio s b δ
  let m : ℝ := s.card
  let S : ℝ := ∑ i ∈ s, b i
  have hs : (∑ i ∈ s, (b i + δ)) = S + m * δ := by
    simp [S, m, sum_add_distrib, mul_comm]
  have hsq : (∑ i ∈ s, (b i + δ)^2) =
      (∑ i ∈ s, (b i)^2) + 2 * δ * S + m * δ^2 := by
    simp_rw [show ∀ x : ℝ, (x + δ)^2 = x^2 + (2 * δ) * x + δ^2 by
      intro x
      ring]
    simp [S, m, sum_add_distrib, ← mul_sum]
  have h := linearProduct_shift s b hb δ
  have h1 := congrArg (fun f : ℝ[X] => f.coeff 1) h
  change ((linearProduct s (fun i => b i + δ) - linearProduct s b).coeff 1) =
    ((∑ i ∈ s, C (-δ * q i) * linearProduct (s.erase i) b) * X).coeff (0 + 1) at h1
  simp only [coeff_sub, linearProduct_coeff_one, coeff_mul_X, finsetSum_coeff,
    coeff_C_mul, linearProduct_coeff_zero, mul_one, ← mul_sum, hs] at h1
  change -(S + m * δ) - -S = -δ * ∑ i ∈ s, q i at h1
  have hq : (∑ i ∈ s, q i) = m := by
    apply mul_left_cancel₀ hδ
    linarith [show δ * m = m * δ by ring]
  refine ⟨hq, ?_⟩
  have h2 := congrArg (fun f : ℝ[X] => 2 * f.coeff 2) h
  change 2 * (linearProduct s (fun i => b i + δ) - linearProduct s b).coeff 2 =
    2 * ((∑ i ∈ s, C (-δ * q i) * linearProduct (s.erase i) b) * X).coeff (1 + 1) at h2
  rw [coeff_sub, mul_sub, linearProduct_coeff_two, linearProduct_coeff_two, hs, hsq,
    coeff_mul_X, finsetSum_coeff] at h2
  have herase (i : ι) (hi : i ∈ s) : (∑ j ∈ s.erase i, b j) = S - b i := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact add_sum_erase _ _ hi
  have hrhs :
      (∑ i ∈ s, (C (-δ * q i) * linearProduct (s.erase i) b).coeff 1) =
        δ * (S * m - ∑ i ∈ s, q i * b i) := by
    simp_rw [coeff_C_mul, linearProduct_coeff_one]
    calc
      _ = ∑ i ∈ s, δ * (S * q i - q i * b i) := by
        refine sum_congr rfl fun i hi => ?_
        rw [herase i hi]
        ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, ← mul_sum, hq]
  rw [hrhs] at h2
  change (S + m * δ) ^ 2 - ((∑ i ∈ s, (b i)^2) + 2 * δ * S + m * δ^2) -
    (S^2 - ∑ i ∈ s, (b i)^2) = 2 * (δ * (S * m - ∑ i ∈ s, q i * b i)) at h2
  change (∑ i ∈ s, q i * b i) = S - δ * m * (m - 1) / 2
  apply mul_left_cancel₀ hδ
  linear_combination h2 / 2

private theorem sum_upRatio {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) (hb : Set.InjOn b s) (hb1 : ∀ i ∈ s, b i + 1 ≠ 0)
    (hb0 : ∃ i ∈ s, b i = 0) :
    (∑ i ∈ s, shiftedRatio s b (-1) i / (b i + 1)) = 1 := by
  let P : ℝ := (rootProduct s b).eval (-1)
  have hP : P ≠ 0 := by
    dsimp [P]
    rw [eval_rootProduct]
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    rw [show -1 - b i = -(b i + 1) by ring]
    exact neg_ne_zero.mpr (hb1 i hi)
  have hz : (rootProduct s (fun i => b i + -1)).eval (-1) = 0 := by
    obtain ⟨i, hi, hbi⟩ := hb0
    rw [eval_rootProduct]
    exact prod_eq_zero hi (by simp [hbi])
  have h := congrArg (Polynomial.eval (-1 : ℝ)) (rootProduct_shift s b hb (-1))
  simp only [eval_sub, hz, zero_sub, eval_finsetSum, eval_mul, eval_C, neg_neg, one_mul] at h
  change -P = ∑ i ∈ s, shiftedRatio s b (-1) i * (rootProduct (s.erase i) b).eval (-1) at h
  have he (i : ι) (hi : i ∈ s) :
      (rootProduct (s.erase i) b).eval (-1) = -P / (b i + 1) := by
    apply (eq_div_iff (hb1 i hi)).2
    have hp : P = (-1 - b i) * (rootProduct (s.erase i) b).eval (-1) := by
      change (rootProduct s b).eval (-1) = _
      rw [eval_rootProduct, eval_rootProduct, ← mul_prod_erase s _ hi]
    rw [hp]
    ring
  apply mul_left_cancel₀ (neg_ne_zero.mpr hP)
  rw [mul_one, mul_sum]
  symm
  refine h.trans (sum_congr rfl fun i hi => ?_)
  rw [he i hi]
  simp only [div_eq_mul_inv]
  ring

private noncomputable def upRatio {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℝ) (i : ι) : ℝ :=
  shiftedRatio s b (-1) i / (b i + 1)

private theorem upRatio_moments {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) (hb : Set.InjOn b s) (hb1 : ∀ i ∈ s, b i + 1 ≠ 0)
    (hb0 : ∃ i ∈ s, b i = 0) :
    (∑ i ∈ s, upRatio s b i) = 1 ∧
    (∑ i ∈ s, (b i + 1 - s.card) * upRatio s b i) = 0 ∧
    (∑ i ∈ s, (b i + 1 - s.card)^2 * upRatio s b i) =
      (∑ i ∈ s, b i) - (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 := by
  let p := upRatio s b
  let q := shiftedRatio s b (-1)
  let m : ℝ := s.card
  let S : ℝ := ∑ i ∈ s, b i
  have hp : ∑ i ∈ s, p i = 1 := sum_upRatio s b hb hb1 hb0
  obtain ⟨hq, hqb⟩ := shiftedRatio_moments s b hb (neg_ne_zero.mpr one_ne_zero)
  change (∑ i ∈ s, q i) = m at hq
  change (∑ i ∈ s, q i * b i) = S - (-1) * m * (m - 1) / 2 at hqb
  have hqp (i : ι) (hi : i ∈ s) : (b i + 1) * p i = q i := by
    dsimp [p, q, upRatio]
    field_simp [hb1 i hi]
  have h1 : ∑ i ∈ s, (b i + 1) * p i = m :=
    (sum_congr rfl hqp).trans hq
  have h2 : ∑ i ∈ s, (b i + 1)^2 * p i = S - (-1) * m * (m - 1) / 2 + m := by
    calc
      _ = ∑ i ∈ s, (q i * b i + q i) := by
        apply sum_congr rfl
        intro i hi
        rw [pow_two, mul_assoc, hqp i hi]
        ring
      _ = _ := by rw [sum_add_distrib, hqb, hq]
  refine ⟨hp, ?_, ?_⟩
  · change (∑ i ∈ s, (b i + 1 - m) * p i) = 0
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, h1, hp, mul_one, sub_self]
  · change (∑ i ∈ s, (b i + 1 - m)^2 * p i) = S - m * (m - 1) / 2
    calc
      _ = ∑ i ∈ s, ((b i + 1)^2 * p i -
          (2 * m) * ((b i + 1) * p i) + m^2 * p i) := by
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h2, h1, hp]
        ring

private def hook (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  μ.rowLen c.1 - c.2 + (μ.colLen c.2 - c.1) - 1

private def beta (μ : YoungDiagram) (m i : ℕ) : ℕ :=
  μ.rowLen i + (m - 1 - i)

private theorem hook_pos {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    0 < hook μ c := by
  rcases c with ⟨i, j⟩
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hc' := YoungDiagram.mem_iff_lt_colLen.mp hc
  unfold hook
  dsimp
  omega

private theorem hookProduct_pos (μ : YoungDiagram) : 0 < hookProduct μ :=
  Finset.prod_pos fun _ hc => hook_pos hc

private theorem beta_strict {μ : YoungDiagram} {m i k : ℕ} (hik : i < k) (hk : k < m) :
    beta μ m k < beta μ m i := by
  have h := μ.rowLen_anti i k hik.le
  unfold beta
  omega

private theorem row_hook_factorization (μ : YoungDiagram) {m i : ℕ}
    (hm : μ.colLen 0 ≤ m) (hi : i < m) :
    (∏ j ∈ range (μ.rowLen i), hook μ (i, j)) *
      (∏ k ∈ Finset.Ioo i m, (beta μ m i - beta μ m k)) = (beta μ m i).factorial := by
  let a : ℕ → ℕ := fun j => j + (m - μ.colLen j)
  let b := beta μ m
  have hcol (j : ℕ) : μ.colLen j ≤ m := (μ.colLen_anti 0 j (Nat.zero_le j)).trans hm
  have ha : StrictMono a := by
    intro j k hjk
    have h := μ.colLen_anti j k hjk.le
    dsimp [a]
    omega
  have hb : Set.InjOn b (↑(Finset.Ioo i m) : Set ℕ) := by
    intro j hj k hk h
    simp only [Finset.mem_coe, Finset.mem_Ioo] at hj hk
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact False.elim ((beta_strict (μ := μ) hjk hk.2).ne h.symm)
    · rfl
    · exact False.elim ((beta_strict (μ := μ) hkj hj.2).ne h)
  have hdisj : Disjoint ((range (μ.rowLen i)).image a) ((Finset.Ioo i m).image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hy
    have hkm := (Finset.mem_Ioo.mp hk).2
    by_cases hjk : j < μ.rowLen k
    · have hkc : k < μ.colLen j :=
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hjk)
      have hc := hcol j
      dsimp [a, b, beta] at he
      omega
    · have hkc : μ.colLen j ≤ k :=
        Nat.le_of_not_gt (fun h => hjk (YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr h)))
      have hc := hcol j
      dsimp [a, b, beta] at he
      omega
  have hrow (j : ℕ) (hj : j ∈ range (μ.rowLen i)) :
      a j < b i ∧ b i - a j = hook μ (i, j) := by
    have hj' := mem_range.mp hj
    have hc' : i < μ.colLen j :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj')
    have hc := hcol j
    dsimp [a, b, beta, hook]
    omega
  have hcover : (range (μ.rowLen i)).image a ∪ (Finset.Ioo i m).image b = range (b i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact mem_range.mpr (hrow j hj).1
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact mem_range.mpr (beta_strict (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2)
    · rw [card_union_of_disjoint hdisj, card_image_of_injOn ha.injective.injOn,
        card_image_of_injOn hb, card_range, card_range, Nat.card_Ioo]
      simp [b, beta]
      omega
  calc
    _ = (∏ x ∈ (range (μ.rowLen i)).image a ∪ (Finset.Ioo i m).image b, (b i - x)) := by
      rw [prod_union hdisj, prod_image ha.injective.injOn, prod_image hb]
      congr 1
      exact prod_congr rfl (fun j hj => (hrow j hj).2.symm)
    _ = (∏ j ∈ range (b i), ((b i - 1 - j) + 1)) := by
      rw [hcover]
      refine prod_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      omega
    _ = _ := (prod_range_reflect (fun j : ℕ => j + 1) _).trans
      (Nat.factorial_eq_prod_range_add_one _).symm

private theorem colLen_le_card (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.cells.card := by
  rw [μ.colLen_eq_card]
  exact card_filter_le _ _

private theorem rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.cells.card := by
  rw [μ.rowLen_eq_card]
  exact card_filter_le _ _

private theorem cell_fst_lt {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    c.1 < μ.colLen 0 := by
  obtain ⟨i, j⟩ := c
  exact YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hc)

private theorem cell_snd_lt {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    c.2 < μ.rowLen 0 := by
  obtain ⟨i, j⟩ := c
  exact YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hc)

private theorem hookProduct_rows (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    hookProduct μ = ∏ i ∈ range m, ∏ j ∈ range (μ.rowLen i), hook μ (i,j) := by
  change (∏ c ∈ μ.cells, hook μ c) = _
  symm
  calc
    _ = ∏ i ∈ range m, ∏ c ∈ μ.row i, hook μ c := by
      apply prod_congr rfl
      intro i hi
      rw [YoungDiagram.row_eq_prod, prod_product]
      simp
    _ = _ := prod_fiberwise_of_maps_to
      (fun c hc => mem_range.mpr ((cell_fst_lt hc).trans_le hm)) _

private def increasingPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range m)).filter fun p => p.1 < p.2

private theorem mem_increasingPairs (m : ℕ) (p : ℕ × ℕ) :
    p ∈ increasingPairs m ↔ p.1 < p.2 ∧ p.2 < m := by
  simp only [increasingPairs, mem_filter, mem_product, Finset.mem_range]
  omega

private theorem prod_increasingPairs {M : Type*} [CommMonoid M] (m : ℕ)
    (f : ℕ × ℕ → M) :
    ∏ p ∈ increasingPairs m, f p = ∏ i ∈ range m, ∏ j ∈ Finset.Ioo i m, f (i,j) := by
  rw [increasingPairs, prod_filter, prod_product]
  refine prod_congr rfl fun i _ => ?_
  have h : (range m).filter (fun j => i < j) = Finset.Ioo i m := by
    ext j
    simp [and_comm]
  rw [← h, prod_filter]

private theorem hookProduct_beta (μ : YoungDiagram) {m : ℕ}
    (hm : μ.colLen 0 ≤ m) :
    (hookProduct μ : ℝ) *
      (∏ p ∈ increasingPairs m, ((beta μ m p.1 : ℝ) - (beta μ m p.2 : ℝ))) =
        ∏ i ∈ range m, ((beta μ m i).factorial : ℝ) := by
  rw [hookProduct_rows μ hm, prod_increasingPairs, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hc (k : ℕ) (hk : k ∈ Finset.Ioo i m) :
      (beta μ m i : ℝ) - (beta μ m k : ℝ) = ((beta μ m i - beta μ m k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (beta_strict (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2).le]
  rw [prod_congr rfl hc, ← Nat.cast_prod, ← Nat.cast_mul]
  exact_mod_cast row_hook_factorization μ hm (mem_range.mp hi)

private theorem sum_rowLens (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    (∑ i ∈ range m, μ.rowLen i) = μ.cells.card := by
  simp_rw [YoungDiagram.rowLen_eq_card, card_eq_sum_ones]
  exact sum_fiberwise_of_maps_to
    (fun c hc => mem_range.mpr ((cell_fst_lt hc).trans_le hm)) (fun _ => 1)

private theorem sum_beta (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    (∑ i ∈ range m, (beta μ m i : ℝ)) =
      (μ.cells.card : ℝ) + (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h : (∑ i ∈ range m, (beta μ m i : ℝ)) =
      (μ.cells.card : ℝ) + ((∑ i ∈ range m, i : ℕ) : ℝ) := by
    simp_rw [beta, Nat.cast_add, sum_add_distrib, ← Nat.cast_sum, sum_rowLens μ hm]
    exact congrArg (fun k : ℕ => (μ.cells.card : ℝ) + (k : ℝ))
      (sum_range_reflect id m)
  rw [h]
  by_cases hz : m = 0
  · simp [hz]
  · have hnat := sum_range_id_mul_two m
    have hr := congrArg (fun k : ℕ => (k : ℝ)) hnat
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz)] at hr
    rw [Nat.cast_sum]
    linarith

private theorem beta_injOn (μ : YoungDiagram) (m : ℕ) :
    Set.InjOn (fun i => (beta μ m i : ℝ)) (↑(range m) : Set ℕ) := by
  intro i hi j hj hij
  change (beta μ m i : ℝ) = (beta μ m j : ℝ) at hij
  have hnat : beta μ m i = beta μ m j := by exact_mod_cast hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((beta_strict h (mem_range.mp hj)).ne hnat.symm)
  · exact h
  · exact False.elim ((beta_strict h (mem_range.mp hi)).ne hnat)

private theorem pairProd_shift {m i : ℕ} (hi : i < m) (b b' : ℕ → ℝ) (δ : ℝ)
    (hb : Set.InjOn b (↑(range m) : Set ℕ))
    (hchange : ∀ j < m, b' j = if j = i then b j - δ else b j) :
    (∏ p ∈ increasingPairs m, (b' p.1 - b' p.2)) /
      (∏ p ∈ increasingPairs m, (b p.1 - b p.2)) =
      shiftedRatio (range m) b δ i := by
  classical
  let T := (increasingPairs m).filter fun p => p.1 = i ∨ p.2 = i
  let S := (range m).erase i
  let f : ℕ × ℕ → ℝ := fun p => (b' p.1 - b' p.2) / (b p.1 - b p.2)
  let g : ℕ → ℝ := fun j => (b i - (b j + δ)) / (b i - b j)
  have hT (p : ℕ × ℕ) : p ∈ T ↔ p.1 < p.2 ∧ p.2 < m ∧ (p.1 = i ∨ p.2 = i) := by
    simp only [T, mem_filter, mem_increasingPairs, and_assoc]
  have hS (j : ℕ) : j ∈ S ↔ j ≠ i ∧ j < m := by simp [S]
  rw [← prod_div_distrib]
  change ∏ p ∈ increasingPairs m, f p = ∏ j ∈ S, g j
  symm
  calc
    _ = ∏ p ∈ T, f p := by
      refine prod_bij' (fun j _ => if i < j then (i,j) else (j,i))
        (fun p _ => if p.1 = i then p.2 else p.1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [hS] at hj
        split <;> simp_all
        omega
      · intro p hp
        rw [hT] at hp
        rw [hS]
        split <;> omega
      · intro j hj
        rw [hS] at hj
        split <;> simp_all
      · rintro ⟨l, r⟩ hp
        rw [hT] at hp
        obtain ⟨hlr, hr, h | h⟩ := hp
        · change l = i at h
          change l < r at hlr
          subst l
          simp [hlr]
        · change r = i at h
          change l < r at hlr
          subst r
          simp [show l ≠ i from hlr.ne, show ¬i < l by omega]
      · intro j hj
        rw [hS] at hj
        by_cases hij : i < j
        · simp only [g, f, if_pos hij, hchange _ hj.2, hchange _ hi, hj.1, if_false,
            if_true]
          congr 1
          ring
        · simp only [g, f, if_neg hij, hchange _ hj.2, hchange _ hi, hj.1, if_false,
            if_true]
          rw [show b j - (b i - δ) = -(b i - (b j + δ)) by ring,
            show b j - b i = -(b i - b j) by ring, neg_div_neg_eq]
    _ = _ := by
      refine prod_subset (filter_subset _ _) fun p hp hn => ?_
      have hpr := (mem_increasingPairs _ _).mp hp
      have hneq : p.1 ≠ i ∧ p.2 ≠ i := by
        simpa [T, hp] using hn
      have hlt := hpr.1.trans hpr.2
      have hnz : b p.1 ≠ b p.2 := by
        intro he
        exact hpr.1.ne (hb (mem_range.mpr hlt) (mem_range.mpr hpr.2) he)
      simp [f, hchange _ hlt, hchange _ hpr.2, hneq, sub_ne_zero.mpr hnz]

private theorem hookRatio_beta {μ ν : YoungDiagram} {m i : ℕ} (hi : i < m)
    (hm : μ.colLen 0 ≤ m) (hn : ν.colLen 0 ≤ m) (δ : ℝ)
    (hchange : ∀ j < m, (beta ν m j : ℝ) =
      if j = i then (beta μ m j : ℝ) - δ else (beta μ m j : ℝ)) :
    (hookProduct μ : ℝ) / (hookProduct ν : ℝ) =
      shiftedRatio (range m) (fun j => (beta μ m j : ℝ)) δ i /
        ((beta ν m i).factorial / ((beta μ m i).factorial : ℝ)) := by
  let F : YoungDiagram → ℝ := fun τ => ∏ j ∈ range m, ((beta τ m j).factorial : ℝ)
  let V : YoungDiagram → ℝ := fun τ =>
    ∏ p ∈ increasingPairs m, ((beta τ m p.1 : ℝ) - (beta τ m p.2 : ℝ))
  have hμ : (hookProduct μ : ℝ) * V μ = F μ := hookProduct_beta μ hm
  have hν : (hookProduct ν : ℝ) * V ν = F ν := hookProduct_beta ν hn
  have hV (τ : YoungDiagram) : V τ ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    obtain ⟨hp1, hp2⟩ := (mem_increasingPairs _ _).mp hp
    exact sub_ne_zero.mpr (by exact_mod_cast (beta_strict (μ := τ) hp1 hp2).ne.symm)
  have hF : F ν / F μ = (beta ν m i).factorial / ((beta μ m i).factorial : ℝ) := by
    dsimp [F]
    rw [← prod_div_distrib, ← mul_prod_erase _ _ (mem_range.mpr hi)]
    nth_rw 2 [← mul_one ((beta ν m i).factorial / ((beta μ m i).factorial : ℝ))]
    congr 1
    apply prod_eq_one
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_erase.mp hj
    have he := hchange j (mem_range.mp hj2)
    simp only [hj1, if_false] at he
    have he' : beta ν m j = beta μ m j := by exact_mod_cast he
    rw [he', div_self (by positivity)]
  calc
    _ = (V ν / V μ) / (F ν / F μ) := by
      rw [← hμ, ← hν]
      have hμ0 : (hookProduct μ : ℝ) ≠ 0 := by exact_mod_cast (hookProduct_pos μ).ne'
      have hν0 : (hookProduct ν : ℝ) ≠ 0 := by exact_mod_cast (hookProduct_pos ν).ne'
      field_simp [hμ0, hν0, hV μ, hV ν]
    _ = _ := by
      rw [hF, pairProd_shift hi _ _ δ (beta_injOn μ m) hchange]

private def BoxStep (μ ν : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∉ μ.cells ∧ ν.cells = insert c μ.cells

private def CanAdd (μ : YoungDiagram) (i : ℕ) : Prop :=
  ∀ k < i, μ.rowLen i < μ.rowLen k

private def CanRemove (ν : YoungDiagram) (i : ℕ) : Prop :=
  ν.rowLen (i + 1) < ν.rowLen i

private def addBox (μ : YoungDiagram) (i : ℕ) (h : CanAdd μ i) : YoungDiagram where
  cells := insert (i, μ.rowLen i) μ.cells
  isLowerSet := by
    rintro ⟨k,l⟩ ⟨a,b⟩ hab hc
    change (k,l) ∈ insert (i, μ.rowLen i) μ.cells at hc
    change (a,b) ∈ insert (i, μ.rowLen i) μ.cells
    have haa := (Prod.mk_le_mk.mp hab).1
    have hbb := (Prod.mk_le_mk.mp hab).2
    rcases Finset.mem_insert.mp hc with he | he
    · have hk : k = i := congrArg Prod.fst he
      have hl : l = μ.rowLen i := congrArg Prod.snd he
      subst k
      subst l
      by_cases hai : a = i
      · subst a
        by_cases hbl : b = μ.rowLen i
        · subst b
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_le_of_ne hbb hbl))
      · exact mem_insert_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr
          (hbb.trans_lt (h a (lt_of_le_of_ne haa hai))))
    · exact mem_insert_of_mem (μ.up_left_mem haa hbb he)

private theorem addBox_step (μ : YoungDiagram) (i : ℕ) (h : CanAdd μ i) :
    BoxStep μ (addBox μ i h) (i, μ.rowLen i) :=
  ⟨fun hc => (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hc), rfl⟩

private def removeBox (ν : YoungDiagram) (i : ℕ) (h : CanRemove ν i) : YoungDiagram where
  cells := ν.cells.erase (i, ν.rowLen i - 1)
  isLowerSet := by
    rintro ⟨k,l⟩ ⟨a,b⟩ hab hc
    change (k,l) ∈ ν.cells.erase (i, ν.rowLen i - 1) at hc
    change (a,b) ∈ ν.cells.erase (i, ν.rowLen i - 1)
    obtain ⟨haa, hbb⟩ := Prod.mk_le_mk.mp hab
    obtain ⟨hne, hm⟩ := mem_erase.mp hc
    refine mem_erase.mpr ⟨?_, ν.up_left_mem haa hbb hm⟩
    intro he
    have ha : a = i := congrArg Prod.fst he
    have hb : b = ν.rowLen i - 1 := congrArg Prod.snd he
    subst a
    subst b
    have hl := YoungDiagram.mem_iff_lt_rowLen.mp hm
    unfold CanRemove at h
    have hki : k = i := by
      by_contra hki
      have hk : i + 1 ≤ k := by omega
      have := ν.rowLen_anti _ _ hk
      omega
    subst k
    have hle : l = ν.rowLen i - 1 := by omega
    exact hne (by simp [hle])

private theorem removeBox_step (ν : YoungDiagram) (i : ℕ) (h : CanRemove ν i) :
    BoxStep (removeBox ν i h) ν (i, ν.rowLen i - 1) := by
  have hm : (i, ν.rowLen i - 1) ∈ ν.cells := by
    apply YoungDiagram.mem_iff_lt_rowLen.mpr
    unfold CanRemove at h
    omega
  exact ⟨notMem_erase _ _, (insert_erase hm).symm⟩

private theorem step_card {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    ν.cells.card = μ.cells.card + 1 := by rw [h.2, card_insert_of_notMem h.1]

private theorem step_cell {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    c.2 = μ.rowLen c.1 := by
  obtain ⟨i,j⟩ := c
  have hle : μ.rowLen i ≤ j :=
    Nat.le_of_not_gt fun hij => h.1 (YoungDiagram.mem_iff_lt_rowLen.mpr hij)
  apply le_antisymm _ hle
  by_contra hn
  have hin : (i, j) ∈ ν.cells := by rw [h.2]; exact mem_insert_self _ _
  have he : (i, μ.rowLen i) ∈ ν.cells :=
    ν.up_left_mem le_rfl hle hin
  rw [h.2, Finset.mem_insert] at he
  rcases he with he | he
  · have hh := congrArg Prod.snd he
    simp only at hh
    omega
  · exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp he)

private theorem step_rowLen {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) (i : ℕ) :
    ν.rowLen i = μ.rowLen i + if i = c.1 then 1 else 0 := by
  have hcell := step_cell h
  have hin (j : ℕ) : j < ν.rowLen i ↔ (i,j) = c ∨ j < μ.rowLen i := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells, h.2, Finset.mem_insert,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  have hout (j : ℕ) :
      j < ν.rowLen i ↔ j < μ.rowLen i + if i = c.1 then 1 else 0 := by
    rw [hin, Prod.ext_iff, hcell]
    by_cases hi : i = c.1
    · simp only [hi, true_and, if_true]
      omega
    · simp [hi]
  have ha := (hout (ν.rowLen i)).not
  have hb := (hout (μ.rowLen i + if i = c.1 then 1 else 0)).not
  omega

private theorem step_canAdd {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    CanAdd μ c.1 := by
  intro k hk
  have ha := ν.rowLen_anti _ _ hk.le
  rw [step_rowLen h k, step_rowLen h c.1, if_neg hk.ne, if_pos rfl] at ha
  omega

private theorem step_canRemove {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    CanRemove ν c.1 := by
  have ha := μ.rowLen_anti c.1 (c.1 + 1) (by omega)
  unfold CanRemove
  rw [step_rowLen h (c.1 + 1), step_rowLen h c.1, if_neg (by omega), if_pos rfl]
  omega

private theorem step_beta {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c)
    (m j : ℕ) :
    beta ν m j = beta μ m j + if j = c.1 then 1 else 0 := by
  unfold beta
  rw [step_rowLen h]
  omega

private theorem step_hook_up {μ ν : YoungDiagram} {c : ℕ × ℕ} {m : ℕ}
    (h : BoxStep μ ν c) (hi : c.1 < m)
    (hm : μ.colLen 0 ≤ m) (hn : ν.colLen 0 ≤ m) :
    (hookProduct μ : ℝ) / (hookProduct ν : ℝ) =
      shiftedRatio (range m) (fun j => (beta μ m j : ℝ)) (-1) c.1 /
        ((beta μ m c.1 : ℝ) + 1) := by
  rw [hookRatio_beta hi hm hn (-1)]
  · rw [step_beta h, if_pos rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_div_cancel_right₀ _ (by positivity)]
  · intro j _
    rw [step_beta h]
    split <;> simp_all [sub_neg_eq_add]

private theorem step_hook_down {μ ν : YoungDiagram} {c : ℕ × ℕ} {m : ℕ}
    (h : BoxStep μ ν c) (hi : c.1 < m)
    (hm : μ.colLen 0 ≤ m) (hn : ν.colLen 0 ≤ m) :
    (hookProduct ν : ℝ) / (hookProduct μ : ℝ) =
      (beta ν m c.1 : ℝ) * shiftedRatio (range m) (fun j => (beta ν m j : ℝ)) 1 c.1 := by
  rw [hookRatio_beta hi hn hm 1]
  · rw [step_beta h, if_pos rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hp : ((beta μ m c.1).factorial : ℝ) ≠ 0 := by positivity
    have hp' : (beta μ m c.1 : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · intro j _
    rw [step_beta h]
    split <;> simp_all

private theorem rowLen_zero_of_card_le (μ : YoungDiagram) {i : ℕ}
    (hi : μ.cells.card ≤ i) : μ.rowLen i = 0 := by
  by_contra hn
  have hc : (i,0) ∈ μ.cells :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
  exact (not_lt_of_ge ((colLen_le_card μ 0).trans hi)) (cell_fst_lt hc)

private theorem add_index {μ : YoungDiagram} {i : ℕ} (h : CanAdd μ i) :
    i < μ.cells.card + 1 := by
  by_contra hn
  have hh : μ.cells.card < i := by omega
  have he := h _ hh
  rw [rowLen_zero_of_card_le μ le_rfl] at he
  omega

private theorem remove_index {μ : YoungDiagram} {i : ℕ} (h : CanRemove μ i) :
    i < μ.cells.card + 1 := by
  by_contra hn
  have hh : μ.cells.card ≤ i := by omega
  unfold CanRemove at h
  rw [rowLen_zero_of_card_le μ hh] at h
  omega

private theorem upRatio_zero_of_not_canAdd (μ : YoungDiagram) {m i : ℕ}
    (hi : i < m) (h : ¬ CanAdd μ i) :
    upRatio (range m) (fun j => (beta μ m j : ℝ)) i = 0 := by
  obtain ⟨k, hk, he⟩ : ∃ k < i, μ.rowLen k ≤ μ.rowLen i := by
    simpa only [CanAdd, not_forall, not_lt, exists_prop] using h
  have hik : i - 1 < i := by omega
  have hrow : μ.rowLen (i - 1) = μ.rowLen i := by
    have ha := μ.rowLen_anti k (i - 1) (by omega)
    have hb := μ.rowLen_anti (i - 1) i hik.le
    omega
  have hb : beta μ m (i - 1) = beta μ m i + 1 := by
    unfold beta
    omega
  unfold upRatio shiftedRatio
  rw [prod_eq_zero (mem_erase.mpr ⟨hik.ne, mem_range.mpr (hik.trans hi)⟩)]
  · exact zero_div _
  · push_cast [hb]
    ring_nf

private theorem downRatio_zero_of_not_canRemove (μ : YoungDiagram) {i : ℕ}
    (hi : i < μ.cells.card + 1) (h : ¬ CanRemove μ i) :
    let m := μ.cells.card + 1
    (beta μ m i : ℝ) * shiftedRatio (range m) (fun j => (beta μ m j : ℝ)) 1 i = 0 := by
  dsimp only
  by_cases hl : i < μ.cells.card
  · have hrow : μ.rowLen (i+1) = μ.rowLen i := by
      have ha := μ.rowLen_anti i (i+1) (by omega)
      unfold CanRemove at h
      omega
    have hb : beta μ (μ.cells.card + 1) i = beta μ (μ.cells.card + 1) (i+1) + 1 := by
      unfold beta
      omega
    unfold shiftedRatio
    rw [prod_eq_zero (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩ : i+1 ∈ _)]
    · exact mul_zero _
    · simp [hb]
  · have he : i = μ.cells.card := by omega
    subst i
    simp [beta, rowLen_zero_of_card_le μ le_rfl]

private theorem beta_content (μ : YoungDiagram) {m i : ℕ} (hi : i < m) :
    (beta μ m i : ℝ) + 1 - (m : ℝ) = (μ.rowLen i : ℝ) - (i : ℝ) := by
  have he : beta μ m i + 1 + i = μ.rowLen i + m := by
    unfold beta
    omega
  have hh : ((beta μ m i : ℝ) + 1) + i = (μ.rowLen i : ℝ) + m := by exact_mod_cast he
  linarith

private theorem weighted_up_all (μ : YoungDiagram) (t s : ℝ) :
    let m := μ.cells.card + 1
    let b := fun j => (beta μ m j : ℝ)
    ∑ i ∈ range m, (t + s * ((μ.rowLen i : ℝ) - (i : ℝ)) +
      ((μ.rowLen i : ℝ) - (i : ℝ)) ^ 2) * upRatio (range m) b i =
      t + μ.cells.card := by
  dsimp only
  let m := μ.cells.card + 1
  let b := fun j => (beta μ m j : ℝ)
  let c := fun j => (μ.rowLen j : ℝ) - (j : ℝ)
  let p := upRatio (range m) b
  have hm : μ.colLen 0 ≤ m := by
    exact (colLen_le_card μ 0).trans (Nat.le_succ _)
  have hb0 : ∃ i ∈ range m, b i = 0 := by
    refine ⟨μ.cells.card, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    simp [b, m, beta, rowLen_zero_of_card_le μ le_rfl]
  obtain ⟨h0, h1, h2⟩ := upRatio_moments (range m) b (beta_injOn μ m)
    (fun _ _ => by dsimp [b]; positivity) hb0
  have hc (i : ℕ) (hi : i < m) : b i + 1 - m = c i := beta_content μ hi
  simp only [card_range] at h1 h2
  have h1' : (∑ i ∈ range m, c i * p i) = 0 :=
    (sum_congr rfl (fun i hi => by rw [← hc i (mem_range.mp hi)])).trans h1
  have h2' : (∑ i ∈ range m, c i ^ 2 * p i) = μ.cells.card := by
    rw [← show (∑ i ∈ range m, (b i + 1 - m)^2 * p i) =
      ∑ i ∈ range m, c i^2 * p i from
        sum_congr rfl (fun i hi => by rw [hc i (mem_range.mp hi)]), h2, sum_beta μ hm]
    ring
  change (∑ i ∈ range m, (t + s * c i + c i ^ 2) * p i) = _
  change (∑ i ∈ range m, p i) = 1 at h0
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, h0, h1', h2', mul_one,
    mul_zero, add_zero]

private theorem weighted_down_all (μ : YoungDiagram) :
    let m := μ.cells.card + 1
    let b := fun j => (beta μ m j : ℝ)
    ∑ i ∈ range m, b i * shiftedRatio (range m) b 1 i = μ.cells.card := by
  let m := μ.cells.card + 1
  let b := fun j => (beta μ m j : ℝ)
  obtain ⟨_, h⟩ := shiftedRatio_moments (range m) b (beta_injOn μ m) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [card_range, one_mul] at h
  have hm : μ.colLen 0 ≤ m := (colLen_le_card μ 0).trans (Nat.le_succ _)
  calc
    _ = ∑ i ∈ range m, shiftedRatio (range m) b 1 i * b i :=
      sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [h, sum_beta μ hm]; ring

private def Sized (n : ℕ) := {μ : YoungDiagram // μ.cells.card = n}

private noncomputable instance sizedFintype (n : ℕ) : Fintype (Sized n) := by
  classical
  let f : Sized n → Finset (Fin n × Fin n) := fun μ =>
    univ.filter fun p => ((p.1 : ℕ), (p.2 : ℕ)) ∈ μ.1.cells
  refine Fintype.ofInjective f fun μ ν he => ?_
  apply Subtype.ext
  apply YoungDiagram.ext
  have hsub (α γ : Sized n) (ha : f α = f γ) : α.1.cells ⊆ γ.1.cells := by
    intro c hc
    have hf : c.1 < n := by rw [← α.2]; exact (cell_fst_lt hc).trans_le (colLen_le_card α.1 0)
    have hs : c.2 < n := by rw [← α.2]; exact (cell_snd_lt hc).trans_le (rowLen_le_card α.1 0)
    let p : Fin n × Fin n := (⟨c.1, hf⟩, ⟨c.2, hs⟩)
    have hp : p ∈ f α := by simpa [f, p] using hc
    rw [ha] at hp
    simpa [f, p] using hp
  exact Finset.Subset.antisymm (hsub μ ν he) (hsub ν μ he.symm)

private def IsEdge (μ ν : YoungDiagram) : Prop := ∃ c, BoxStep μ ν c

private noncomputable def successors (μ : YoungDiagram) (n : ℕ) : Finset (Sized n) := by
  classical exact univ.filter fun ν => IsEdge μ ν.1

private noncomputable def predecessors (ν : YoungDiagram) (n : ℕ) : Finset (Sized n) := by
  classical exact univ.filter fun μ => IsEdge μ.1 ν

private theorem mem_successors {μ : YoungDiagram} {n : ℕ} {ν : Sized n} :
    ν ∈ successors μ n ↔ IsEdge μ ν.1 := by classical simp [successors]

private theorem mem_predecessors {ν : YoungDiagram} {n : ℕ} {μ : Sized n} :
    μ ∈ predecessors ν n ↔ IsEdge μ.1 ν := by classical simp [predecessors]

private noncomputable def totalContent (μ : YoungDiagram) : ℝ :=
  ∑ c ∈ μ.cells, ((c.2 : ℝ) - (c.1 : ℝ))

private theorem step_content {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    totalContent ν - totalContent μ = (c.2 : ℝ) - (c.1 : ℝ) := by
  unfold totalContent
  rw [h.2, sum_insert h.1]
  ring

private noncomputable def upWeight (t s : ℝ) (μ ν : YoungDiagram) : ℝ :=
  let c := totalContent ν - totalContent μ
  (t + s*c + c^2) * ((hookProduct μ : ℝ) / (hookProduct ν : ℝ))

private theorem weighted_up_hooks (n : ℕ) (μ : Sized n) (t s : ℝ) :
    (∑ ν ∈ successors μ.1 (n+1), upWeight t s μ.1 ν.1) = t + n := by
  classical
  let m := μ.1.cells.card + 1
  let R := (range m).filter (CanAdd μ.1)
  let f : ℕ → ℝ := fun i =>
    let c := (μ.1.rowLen i : ℝ) - (i : ℝ)
    (t + s*c + c^2) * upRatio (range m) (fun j => (beta μ.1 m j : ℝ)) i
  let add (i : ℕ) (hi : i ∈ R) : Sized (n+1) :=
    ⟨addBox μ.1 i (mem_filter.mp hi).2,
      (step_card (addBox_step μ.1 i (mem_filter.mp hi).2)).trans (congrArg (· + 1) μ.2)⟩
  have hb (i : ℕ) (hi : i ∈ R) : BoxStep μ.1 (add i hi).1 (i, μ.1.rowLen i) :=
    addBox_step μ.1 i (mem_filter.mp hi).2
  have hsum : ∑ i ∈ R, f i = ∑ ν ∈ successors μ.1 (n+1), upWeight t s μ.1 ν.1 := by
    refine sum_bij add (fun i hi => mem_successors.mpr ⟨_, hb i hi⟩) ?_ ?_ ?_
    · intro i hi j hj he
      have hh := step_rowLen (hb i hi) i
      rw [he, step_rowLen (hb j hj) i] at hh
      by_contra hn
      simp [hn] at hh
    · intro ν hν
      obtain ⟨c, hc⟩ := mem_successors.mp hν
      have hrow := step_canAdd hc
      refine ⟨c.1, mem_filter.mpr ⟨mem_range.mpr (add_index hrow), hrow⟩, ?_⟩
      apply Subtype.ext
      apply YoungDiagram.ext
      change insert (c.1, μ.1.rowLen c.1) μ.1.cells = ν.1.cells
      rw [hc.2, ← step_cell hc]
    · intro i hi
      have he := hb i hi
      have hμ : μ.1.colLen 0 ≤ m := (colLen_le_card μ.1 0).trans (Nat.le_succ _)
      have hν : (add i hi).1.colLen 0 ≤ m :=
        (colLen_le_card (add i hi).1 0).trans (step_card he).le
      have hu := step_hook_up he (mem_range.mp (mem_filter.mp hi).1) hμ hν
      rw [upWeight, step_content he, hu]
      rfl
  rw [← hsum, sum_subset (f := f) (filter_subset _ _)]
  · exact (weighted_up_all μ.1 t s).trans (by rw [μ.2])
  · intro i hi hn
    have he : ¬ CanAdd μ.1 i := fun h => hn (mem_filter.mpr ⟨hi, h⟩)
    simp [f, upRatio_zero_of_not_canAdd μ.1 (mem_range.mp hi) he]

private theorem weighted_down_hooks (n : ℕ) (ν : Sized (n+1)) :
    (∑ μ ∈ predecessors ν.1 n, (hookProduct ν.1 : ℝ) / (hookProduct μ.1 : ℝ)) =
      (n : ℝ) + 1 := by
  classical
  let m := ν.1.cells.card + 1
  let R := (range m).filter (CanRemove ν.1)
  let f : ℕ → ℝ := fun i =>
    (beta ν.1 m i : ℝ) * shiftedRatio (range m) (fun j => (beta ν.1 m j : ℝ)) 1 i
  let rem (i : ℕ) (hi : i ∈ R) : Sized n :=
    ⟨removeBox ν.1 i (mem_filter.mp hi).2, by
      have h := step_card (removeBox_step ν.1 i (mem_filter.mp hi).2)
      exact Nat.add_right_cancel (h.symm.trans ν.2)⟩
  have hb (i : ℕ) (hi : i ∈ R) :
      BoxStep (rem i hi).1 ν.1 (i, ν.1.rowLen i - 1) :=
    removeBox_step ν.1 i (mem_filter.mp hi).2
  have hsum : ∑ i ∈ R, f i =
      ∑ μ ∈ predecessors ν.1 n, (hookProduct ν.1 : ℝ) / (hookProduct μ.1 : ℝ) := by
    refine sum_bij rem (fun i hi => mem_predecessors.mpr ⟨_, hb i hi⟩) ?_ ?_ ?_
    · intro i hi j hj he
      have hh := step_rowLen (hb i hi) i
      have hh' := step_rowLen (hb j hj) i
      rw [he] at hh
      by_contra hn
      simp [hn] at hh hh'
      omega
    · intro μ hμ
      obtain ⟨c, hc⟩ := mem_predecessors.mp hμ
      have hrow := step_canRemove hc
      refine ⟨c.1, mem_filter.mpr ⟨mem_range.mpr (remove_index hrow), hrow⟩, ?_⟩
      apply Subtype.ext
      apply YoungDiagram.ext
      change ν.1.cells.erase (c.1, ν.1.rowLen c.1 - 1) = μ.1.cells
      rw [step_rowLen hc, if_pos rfl, Nat.add_sub_cancel, ← step_cell hc]
      have he : (c.1,c.2) = c := Prod.eta c
      rw [he, hc.2, erase_insert hc.1]
    · intro i hi
      have he := hb i hi
      have hν : ν.1.colLen 0 ≤ m := (colLen_le_card ν.1 0).trans (Nat.le_succ _)
      have hμ : (rem i hi).1.colLen 0 ≤ m :=
        (colLen_le_card (rem i hi).1 0).trans (by have := step_card he; dsimp [m]; omega)
      exact (step_hook_down he (mem_range.mp (mem_filter.mp hi).1) hμ hν).symm
  rw [← hsum, sum_subset (f := f) (filter_subset _ _)]
  · exact (weighted_down_all ν.1).trans (by rw [ν.2, Nat.cast_add, Nat.cast_one])
  · intro i hi hn
    exact downRatio_zero_of_not_canRemove ν.1 (mem_range.mp hi)
      (fun h => hn (mem_filter.mpr ⟨hi, h⟩))

private noncomputable def weight (z z' : ℂ) (μ : YoungDiagram) : ℝ :=
  (contentProduct z μ * contentProduct z' μ).re / (hookProduct μ : ℝ)^2

private theorem weight_nonneg {z z' : ℂ} (h : PositiveParameters z z') (μ : YoungDiagram) :
    0 ≤ weight z z' μ :=
  div_nonneg (h μ).2 (sq_nonneg _)

private theorem step_contentProduct (z : ℂ) {μ ν : YoungDiagram} {c : ℕ × ℕ}
    (h : BoxStep μ ν c) :
    contentProduct z ν = (z + (c.2 : ℂ) - (c.1 : ℂ)) * contentProduct z μ := by
  unfold contentProduct
  rw [h.2, prod_insert h.1]

private theorem step_weight {z z' : ℂ} (h : PositiveParameters z z')
    {μ ν : YoungDiagram} {c : ℕ × ℕ} (hc : BoxStep μ ν c) :
    weight z z' μ * upWeight (z*z').re (z+z').re μ ν =
      weight z z' ν * ((hookProduct ν : ℝ) / (hookProduct μ : ℝ)) := by
  have hv : (contentProduct z ν * contentProduct z' ν).re =
      (contentProduct z μ * contentProduct z' μ).re *
        ((z*z').re + (z+z').re * ((c.2 : ℝ) - (c.1 : ℝ)) + ((c.2 : ℝ) - (c.1 : ℝ))^2) := by
    rw [step_contentProduct z hc, step_contentProduct z' hc]
    let x : ℝ := (c.2 : ℝ) - (c.1 : ℝ)
    have he : (z + (c.2 : ℂ) - (c.1 : ℂ)) * contentProduct z μ *
        ((z' + (c.2 : ℂ) - (c.1 : ℂ)) * contentProduct z' μ) =
        (contentProduct z μ * contentProduct z' μ) *
          (z*z' + (z+z') * (x : ℂ) + (x : ℂ)^2) := by
      dsimp [x]
      push_cast
      ring
    rw [he, Complex.mul_re, (h μ).1, zero_mul, sub_zero]
    congr 1
    rw [pow_two, Complex.add_re, Complex.add_re, Complex.mul_re (z+z'),
      Complex.mul_re (x : ℂ), Complex.ofReal_re, Complex.ofReal_im]
    dsimp [x]
    ring
  have hpμ : (hookProduct μ : ℝ) ≠ 0 := by exact_mod_cast (hookProduct_pos μ).ne'
  have hpν : (hookProduct ν : ℝ) ≠ 0 := by exact_mod_cast (hookProduct_pos ν).ne'
  rw [upWeight, step_content hc, weight, weight, hv]
  field_simp [hpμ, hpν]

private theorem edge_double_count (n : ℕ) (f : YoungDiagram → YoungDiagram → ℝ) :
    (∑ μ : Sized n, ∑ ν ∈ successors μ.1 (n+1), f μ.1 ν.1) =
      ∑ ν : Sized (n+1), ∑ μ ∈ predecessors ν.1 n, f μ.1 ν.1 := by
  classical
  simp only [successors, predecessors, sum_filter]
  exact sum_comm

private noncomputable def sizeWeight (z z' : ℂ) (n : ℕ) : ℝ :=
  ∑ μ : Sized n, weight z z' μ.1

private theorem sizeWeight_succ {z z' : ℂ} (h : PositiveParameters z z') (n : ℕ) :
    ((n : ℝ) + 1) * sizeWeight z z' (n+1) =
      ((z*z').re + n) * sizeWeight z z' n := by
  let q := upWeight (z*z').re (z+z').re
  calc
    _ = ∑ ν : Sized (n+1), ∑ μ ∈ predecessors ν.1 n,
        weight z z' ν.1 * ((hookProduct ν.1 : ℝ) / (hookProduct μ.1 : ℝ)) := by
      simp only [← mul_sum, weighted_down_hooks]
      rw [sizeWeight, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ ν : Sized (n+1), ∑ μ ∈ predecessors ν.1 n, weight z z' μ.1 * q μ.1 ν.1 := by
      refine sum_congr rfl fun ν _ => sum_congr rfl fun μ hm => ?_
      obtain ⟨c, hc⟩ := mem_predecessors.mp hm
      exact (step_weight h hc).symm
    _ = ∑ μ : Sized n, ∑ ν ∈ successors μ.1 (n+1), weight z z' μ.1 * q μ.1 ν.1 :=
      (edge_double_count n (fun μ ν => weight z z' μ * q μ ν)).symm
    _ = _ := by
      dsimp [q]
      simp only [← mul_sum, weighted_up_hooks]
      rw [sizeWeight, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_comm _ _

private def diagCount (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter fun c => c.1 = c.2).card

private theorem step_diagCount {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    diagCount ν = diagCount μ + if c.1 = c.2 then 1 else 0 := by
  unfold diagCount
  rw [h.2, filter_insert]
  by_cases he : c.1 = c.2
  · rw [if_pos he, if_pos he, card_insert_of_notMem]
    exact fun hc => h.1 (mem_filter.mp hc).1
  · simp [he]

private theorem step_hook_mono {μ ν : YoungDiagram} {c : ℕ × ℕ} (h : BoxStep μ ν c) :
    hookProduct μ ≤ hookProduct ν := by
  have hsub : μ.cells ⊆ ν.cells := by
    rw [h.2]
    exact subset_insert _ _
  have hcol (j : ℕ) : μ.colLen j ≤ ν.colLen j := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.colLen_eq_card]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨ha, he⟩ := YoungDiagram.mem_col_iff.mp ha
    exact YoungDiagram.mem_col_iff.mpr ⟨hsub ha, he⟩
  have hle (a : ℕ × ℕ) : hook μ a ≤ hook ν a := by
    unfold hook
    have hrow := step_rowLen h a.1
    have hco := hcol a.2
    omega
  have hc : c ∈ ν.cells := by rw [h.2]; exact mem_insert_self _ _
  change (∏ a ∈ μ.cells, hook μ a) ≤ ∏ a ∈ ν.cells, hook ν a
  rw [h.2, prod_insert h.1]
  calc
    _ ≤ ∏ a ∈ μ.cells, hook ν a := prod_le_prod' fun a _ => hle a
    _ ≤ _ := by
      conv_lhs => rw [← one_mul (∏ a ∈ μ.cells, hook ν a)]
      exact Nat.mul_le_mul_right _ (hook_pos hc)

private theorem diagonal_steps_unique {μ ν τ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : BoxStep μ ν c) (hd : BoxStep μ τ d) (hec : c.1 = c.2) (hed : d.1 = d.2) :
    ν = τ := by
  have hrowc : μ.rowLen c.1 = c.1 := (step_cell hc).symm.trans hec.symm
  have hrowd : μ.rowLen d.1 = d.1 := (step_cell hd).symm.trans hed.symm
  have he : c.1 = d.1 := by
    rcases le_total c.1 d.1 with h | h
    · have hh := μ.rowLen_anti _ _ h
      omega
    · have hh := μ.rowLen_anti _ _ h
      omega
  have hd' : c = d := Prod.ext he (hec.symm.trans (he.trans hed))
  exact YoungDiagram.ext (hc.2.trans (hd' ▸ hd.2).symm)

private noncomputable def diagWeight (z z' : ℂ) (n : ℕ) : ℝ :=
  ∑ μ : Sized n, weight z z' μ.1 * diagCount μ.1

private theorem diag_successor_bound {z z' : ℂ} (h : PositiveParameters z z')
    (ht : 0 ≤ (z*z').re) (n : ℕ) (μ : Sized n) :
    (∑ ν ∈ successors μ.1 (n+1), weight z z' μ.1 *
      upWeight (z*z').re (z+z').re μ.1 ν.1 *
      ((diagCount ν.1 : ℝ) - (diagCount μ.1 : ℝ))) ≤ weight z z' μ.1 * (z*z').re := by
  classical
  let S := successors μ.1 (n+1)
  let D (ν : Sized (n+1)) := ∃ c, BoxStep μ.1 ν.1 c ∧ c.1 = c.2
  let T := S.filter D
  let w := weight z z' μ.1
  let t := (z*z').re
  have hT : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro ν hν τ hτ
    obtain ⟨c, hc, hec⟩ := (mem_filter.mp hν).2
    obtain ⟨d, hd, hed⟩ := (mem_filter.mp hτ).2
    exact Subtype.ext (diagonal_steps_unique hc hd hec hed)
  have hw : 0 ≤ w * t := mul_nonneg (weight_nonneg h _) ht
  calc
    _ ≤ ∑ ν ∈ S, if D ν then w * t else 0 := by
      apply sum_le_sum
      intro ν hν
      by_cases hD : D ν
      · obtain ⟨c, hc, he⟩ := hD
        rw [if_pos ⟨c, hc, he⟩, step_diagCount hc, if_pos he, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_left, mul_one, upWeight, step_content hc, he, sub_self]
        simp only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ← mul_assoc]
        apply mul_le_of_le_one_right hw
        apply (div_le_one (by exact_mod_cast hookProduct_pos ν.1)).2
        exact_mod_cast step_hook_mono hc
      · obtain ⟨c, hc⟩ := mem_successors.mp hν
        have hn : c.1 ≠ c.2 := fun he => hD ⟨c, hc, he⟩
        simp [hD, step_diagCount hc, hn]
    _ = (T.card : ℝ) * (w * t) := by rw [← sum_filter]; simp [T]
    _ ≤ _ := mul_le_of_le_one_left hw (by exact_mod_cast hT)

private theorem diagWeight_succ {z z' : ℂ} (h : PositiveParameters z z')
    (ht : 0 ≤ (z*z').re) (n : ℕ) :
    ((n : ℝ) + 1) * diagWeight z z' (n+1) ≤
      ((z*z').re + n) * diagWeight z z' n + (z*z').re * sizeWeight z z' n := by
  let q := upWeight (z*z').re (z+z').re
  let w := weight z z'
  calc
    _ = ∑ ν : Sized (n+1), ∑ μ ∈ predecessors ν.1 n,
        (w ν.1 * (diagCount ν.1 : ℝ)) * ((hookProduct ν.1 : ℝ) / (hookProduct μ.1 : ℝ)) := by
      simp only [← mul_sum, weighted_down_hooks]
      rw [diagWeight, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ ν : Sized (n+1), ∑ μ ∈ predecessors ν.1 n, w μ.1 * q μ.1 ν.1 * diagCount ν.1 := by
      refine sum_congr rfl fun ν _ => sum_congr rfl fun μ hm => ?_
      obtain ⟨c, hc⟩ := mem_predecessors.mp hm
      rw [step_weight h hc]
      ring
    _ = ∑ μ : Sized n, ∑ ν ∈ successors μ.1 (n+1), w μ.1 * q μ.1 ν.1 * diagCount ν.1 :=
      (edge_double_count n (fun μ ν => w μ * q μ ν * diagCount ν)).symm
    _ ≤ ∑ μ : Sized n, ((w μ.1 * (diagCount μ.1 : ℝ)) * ((z*z').re + n) +
        w μ.1 * (z*z').re) := by
      apply sum_le_sum
      intro μ _
      calc
        _ = (w μ.1 * (diagCount μ.1 : ℝ)) *
              (∑ ν ∈ successors μ.1 (n+1), q μ.1 ν.1) +
            ∑ ν ∈ successors μ.1 (n+1), w μ.1 * q μ.1 ν.1 *
              ((diagCount ν.1 : ℝ) - (diagCount μ.1 : ℝ)) := by
          rw [Finset.mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := by
          rw [weighted_up_hooks]
          exact add_le_add_right (diag_successor_bound h ht n μ) _
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, diagWeight, sizeWeight]
      ring

private theorem sizeWeight_zero (z z' : ℂ) : sizeWeight z z' 0 = 1 := by
  classical
  let b : Sized 0 := ⟨⊥, by simp⟩
  unfold sizeWeight
  rw [Finset.sum_eq_single b]
  · simp [b, weight, contentProduct, hookProduct]
  · intro μ _ hm
    exfalso
    apply hm
    apply Subtype.ext
    apply YoungDiagram.ext
    simpa [b] using Finset.card_eq_zero.mp μ.2
  · simp

private theorem sizeWeight_pochhammer {z z' : ℂ} (h : PositiveParameters z z') (n : ℕ) :
    sizeWeight z z' n = (ascPochhammer ℝ n).eval (z*z').re / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [sizeWeight_zero]
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply mul_left_cancel₀ hn.ne'
    rw [sizeWeight_succ h n, ih, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    field_simp

private theorem sizeWeight_pos {z z' : ℂ} (h : PositiveParameters z z')
    (ht : 0 < (z*z').re) (n : ℕ) : 0 < sizeWeight z z' n := by
  rw [sizeWeight_pochhammer h]
  exact div_pos (ascPochhammer_pos n _ ht) (by positivity)

private theorem diagCount_ge {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    min c.1 c.2 + 1 ≤ diagCount μ := by
  let e : ℕ ↪ ℕ × ℕ := ⟨fun k => (k,k), fun _ _ he => congrArg Prod.fst he⟩
  have hs : (range (min c.1 c.2 + 1)).map e ⊆ μ.cells.filter (fun c => c.1 = c.2) := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hd
    have he : k ≤ min c.1 c.2 := Nat.le_of_lt_succ (mem_range.mp hk)
    exact mem_filter.mpr ⟨μ.up_left_mem (he.trans (min_le_left _ _))
      (he.trans (min_le_right _ _)) hc, rfl⟩
  simpa [diagCount] using Finset.card_le_card hs

private theorem profile_zero_bound (μ : YoungDiagram) :
    0 ≤ profile μ 0 ∧
      profile μ 0 ≤ 2 * (diagCount μ : ℝ) / Real.sqrt (max 1 (μ.cells.card : ℝ)) := by
  let s := (Real.sqrt (max 1 (μ.cells.card : ℝ)))⁻¹
  let f := fun c : ℕ × ℕ =>
    s * ((c.1 : ℝ) + (c.2 : ℝ) + 2) - |0 - s * ((c.2 : ℝ) - (c.1 : ℝ))|
  let S : Set ℝ := {0} ∪ f '' (↑μ.cells : Set (ℕ × ℕ))
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h0 : (0 : ℝ) ∈ S := Or.inl (by simp)
  have hb (x : ℝ) (hx : x ∈ S) : x ≤ s * (2 * (diagCount μ : ℝ)) := by
    rcases hx with hx | ⟨c, hc, rfl⟩
    · rw [mem_singleton_iff.mp hx]
      positivity
    · have he : f c = s * (2 * ((min c.1 c.2 : ℕ) + 1 : ℝ)) := by
        dsimp [f]
        rw [zero_sub, abs_neg]
        rcases le_total c.1 c.2 with h | h
        · rw [min_eq_left h, abs_of_nonneg (mul_nonneg hs (sub_nonneg.mpr (by exact_mod_cast h)))]
          ring
        · rw [min_eq_right h, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs
            (sub_nonpos.mpr (by exact_mod_cast h)))]
          ring
      rw [he]
      have hd := diagCount_ge hc
      apply mul_le_mul_of_nonneg_left _ hs
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num)
  have hbdd : BddAbove S := ⟨_, hb⟩
  simp only [profile, abs_zero]
  change 0 ≤ sSup S ∧ sSup S ≤ _
  refine ⟨le_csSup hbdd h0, ?_⟩
  have he := csSup_le ⟨0, h0⟩ hb
  simpa only [s, div_eq_mul_inv, mul_comm (Real.sqrt (max 1 (μ.cells.card : ℝ)))⁻¹] using he

private theorem limitShape_origin_pos {z z' : ℂ} {ω : ℝ → ℝ} (h : IsLimitShape z z' ω) :
    0 < ω 0 := by
  have h0 : 0 ≤ ω 0 := by simpa using h.2.1 0
  by_contra hn
  have hzero : ω 0 = 0 := le_antisymm (le_of_not_gt hn) h0
  have he : ω = (fun x => |x|) := by
    ext x
    have hl := h.1.dist_le_mul x 0
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero, hzero] at hl
    exact le_antisymm ((le_abs_self _).trans hl) (h.2.1 x)
  have hi := h.2.2.2.1
  rw [he] at hi
  simp at hi

private theorem parameter_real {z z' : ℂ} (h : PositiveParameters z z') :
    (z*z').im = 0 ∧ 0 ≤ (z*z').re := by
  have hcan : CanAdd (⊥ : YoungDiagram) 0 := fun i hi => False.elim (Nat.not_lt_zero i hi)
  have hc (a : ℂ) : contentProduct a (addBox ⊥ 0 hcan) = a := by
    rw [step_contentProduct a (addBox_step ⊥ 0 hcan), rowLen_zero_of_card_le _ (by simp)]
    simp [contentProduct]
  simpa only [hc] using h (addBox ⊥ 0 hcan)

private theorem sizeWeight_nonneg {z z' : ℂ} (h : PositiveParameters z z') (n : ℕ) :
    0 ≤ sizeWeight z z' n :=
  sum_nonneg fun μ _ => weight_nonneg h μ.1

private theorem diagWeight_le_card {z z' : ℂ} (h : PositiveParameters z z') (n : ℕ) :
    diagWeight z z' n ≤ (n : ℝ) * sizeWeight z z' n := by
  rw [diagWeight, sizeWeight, Finset.mul_sum]
  apply sum_le_sum
  intro μ _
  have hc : diagCount μ.1 ≤ n := by
    exact (Finset.card_le_card (filter_subset _ _)).trans_eq μ.2
  rw [mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (weight_nonneg h μ.1)

private theorem diagWeight_nonpos_of_parameter_zero {z z' : ℂ} (h : PositiveParameters z z')
    (ht : (z*z').re = 0) (n : ℕ) : diagWeight z z' n ≤ 0 := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul] using diagWeight_le_card h 0
  | succ n ih =>
    have hd := diagWeight_succ h (parameter_real h).2 n
    rw [ht, zero_add, zero_mul, add_zero] at hd
    apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) + 1 by positivity)).mp
    simpa only [mul_zero] using
      hd.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ih)

private theorem exists_nat_sqrt_ge (x : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → x ≤ Real.sqrt (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (x ^ 2)
  refine ⟨max 1 N, le_max_left _ _, fun n hn => ?_⟩
  calc
    x ≤ |x| := le_abs_self _
    _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (hN.trans (by exact_mod_cast (le_max_right 1 N).trans hn))

private theorem sqrt_increment_bound {t a x : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hx : 1 ≤ x) (h : 3 * t ≤ a * Real.sqrt x) :
    t ≤ (t + x) * (a * (Real.sqrt (x + 1) - Real.sqrt x)) := by
  let r := Real.sqrt x
  let s := Real.sqrt (x + 1)
  have hr : 0 < r := Real.sqrt_pos_of_pos (by linarith)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hsle : s ≤ 2 * r := by
    calc
      s ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * r := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num [r]
  change t ≤ (t + x) * (a * (s - r))
  refine le_of_mul_le_mul_right ?_ (add_pos_of_nonneg_of_pos hs hr)
  calc
    t * (s + r) ≤ t * (3 * r) := mul_le_mul_of_nonneg_left (by linarith) ht
    _ = (3 * t) * r := by ring
    _ ≤ (a * r) * r := mul_le_mul_of_nonneg_right h hr.le
    _ = a * x := by rw [mul_assoc, ← pow_two, hr2]
    _ ≤ a * (t + x) := mul_le_mul_of_nonneg_left (by linarith) ha
    _ = (t + x) * (a * (s - r)) * (s + r) := by
      rw [show (t + x) * (a * (s - r)) * (s + r) = a * (t + x) * (s^2 - r^2) by ring,
        hs2, hr2]
      ring

private theorem diagWeight_sqrt_bound {z z' : ℂ} (h : PositiveParameters z z')
    {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ n : ℕ, diagWeight z z' n ≤
      ((N : ℝ) + a * Real.sqrt (n : ℝ)) * sizeWeight z z' n := by
  let t := (z*z').re
  have ht : 0 ≤ t := (parameter_real h).2
  obtain ⟨N, hN, hlarge⟩ := exists_nat_sqrt_ge (3 * t / a)
  refine ⟨N, ?_⟩
  have hsmall (n : ℕ) (hn : n ≤ N) :
      diagWeight z z' n ≤ ((N : ℝ) + a * Real.sqrt (n : ℝ)) * sizeWeight z z' n := by
    apply (diagWeight_le_card h n).trans
    apply mul_le_mul_of_nonneg_right _ (sizeWeight_nonneg h n)
    exact (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hn).trans
      (le_add_of_nonneg_right (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  intro n
  induction n with
  | zero => exact hsmall 0 (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : N ≤ n
    · let r := Real.sqrt (n : ℝ)
      let s := Real.sqrt ((n : ℝ) + 1)
      have hstep : t ≤ (t + n) * (a * (s - r)) :=
        sqrt_increment_bound ht ha.le (by exact_mod_cast hN.trans hn)
          (by simpa only [mul_comm a] using (div_le_iff₀ ha).mp (hlarge n hn))
      rw [Nat.cast_succ]
      change diagWeight z z' (n+1) ≤ ((N : ℝ) + a * s) * sizeWeight z z' (n+1)
      refine le_of_mul_le_mul_right ?_ (show 0 < (n : ℝ) + 1 by positivity)
      calc
        _ = ((n : ℝ) + 1) * diagWeight z z' (n+1) := mul_comm _ _
        _ ≤ (t + n) * diagWeight z z' n + t * sizeWeight z z' n :=
          diagWeight_succ h ht n
        _ ≤ (t + n) * (((N : ℝ) + a * r) * sizeWeight z z' n) +
            ((t + n) * (a * (s - r))) * sizeWeight z z' n :=
          add_le_add (mul_le_mul_of_nonneg_left ih (add_nonneg ht (Nat.cast_nonneg n)))
            (mul_le_mul_of_nonneg_right hstep (sizeWeight_nonneg h n))
        _ = ((N : ℝ) + a * s) * (((t : ℝ) + n) * sizeWeight z z' n) := by ring
        _ = _ := by rw [← sizeWeight_succ h n]; ring
    · exact hsmall (n+1) (by omega)

private theorem real_of_im_zero {a : ℂ} (ha : a.im = 0) : (a.re : ℂ) = a := by
  apply Complex.ext <;> simp [ha]

private theorem mass_factor {z z' : ℂ} (h : PositiveParameters z z') {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (μ : YoungDiagram) :
    (diagramMass z z' ξ μ).re = (1-ξ)^((z*z').re) * ξ^μ.cells.card * weight z z' μ := by
  let a : ℝ := (1-ξ)^((z*z').re)
  have ha : Complex.cpow (1-(ξ : ℂ)) (z*z') = (a : ℂ) := by
    dsimp [a]
    rw [Complex.ofReal_cpow (sub_nonneg.mpr hξ.2.le), Complex.ofReal_sub, Complex.ofReal_one,
      real_of_im_zero (parameter_real h).1]
  have hb : diagramMass z z' ξ μ = ((a * ξ^μ.cells.card * weight z z' μ : ℝ) : ℂ) := by
    rw [diagramMass, ha, mul_assoc (a : ℂ), ← real_of_im_zero (h μ).1, weight]
    push_cast
    ring
  simpa only [Complex.ofReal_re, a] using congrArg Complex.re hb

private theorem sized_partition (μ : YoungDiagram) :
    ∃! n, μ ∈ ({ν : YoungDiagram | ν.cells.card = n} : Set YoungDiagram) :=
  ⟨μ.cells.card, rfl, fun _ hn => hn.symm⟩

private theorem summable_by_size (f : YoungDiagram → ℝ) (hf : ∀ μ, 0 ≤ f μ)
    (hn : Summable (fun n : ℕ => ∑ μ : Sized n, f μ.1)) : Summable f := by
  apply (summable_partition hf sized_partition).mpr
  change (∀ n, Summable (fun μ : Sized n => f μ.1)) ∧
    Summable (fun n : ℕ => ∑' μ : Sized n, f μ.1)
  exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hn⟩

private theorem tsum_by_size (f : YoungDiagram → ℝ) (hf : Summable f) :
    (∑' μ, f μ) = ∑' n : ℕ, ∑ μ : Sized n, f μ.1 := by
  let e : (Σ n, Sized n) ≃ YoungDiagram :=
    Set.sigmaEquiv (fun n => {ν : YoungDiagram | ν.cells.card = n}) sized_partition
  rw [← e.tsum_eq]
  have hs : Summable (f ∘ e) := e.summable_iff.mpr hf
  have he := hs.tsum_sigma' (fun _ => (hasSum_fintype _).summable)
  change (∑' p : Σ n, Sized n, f (e p)) = ∑' n : ℕ, ∑' μ : Sized n, f μ.1 at he
  simpa only [tsum_fintype] using he

private noncomputable def sizeMass (z z' : ℂ) (ξ : ℝ) (n : ℕ) : ℝ :=
  (1-ξ)^((z*z').re) * ξ^n * sizeWeight z z' n

private theorem sizeMass_sum {z z' : ℂ} (h : PositiveParameters z z') {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (∑ μ : Sized n, (diagramMass z z' ξ μ.1).re) = sizeMass z z' ξ n := by
  simp only [mass_factor h hξ, sizeMass, sizeWeight]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro μ _
  rw [μ.2]

private theorem sizeMass_hasSum {z z' : ℂ} (h : PositiveParameters z z') {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : HasSum (sizeMass z z' ξ) 1 := by
  let t := (z*z').re
  have hball : ξ ∈ Metric.eball (0 : ℝ) 1 := by
    simp only [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm,
      Real.nnnorm_of_nonneg hξ.1.le, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact hξ.2
  have hcoeff (n : ℕ) : Ring.choose (t+n-1) n = sizeWeight z z' n := by
    rw [← Ring.multichoose_eq, sizeWeight_pochhammer h]
    have hb := Ring.factorial_nsmul_multichoose_eq_ascPochhammer t n
    rw [ascPochhammer_smeval_eq_eval, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul] at hb
    exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hb)
  have hg := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero t).hasSum_sub hball
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hcoeff] at hg
  have he : (1-ξ)^t * (1 / (1-ξ)^t) = 1 := by
    field_simp [Real.rpow_pos_of_pos (sub_pos.mpr hξ.2) t |>.ne']
  have hm := hg.mul_left ((1-ξ)^t)
  rw [he] at hm
  have heq : sizeMass z z' ξ = fun n => (1-ξ)^t * (sizeWeight z z' n * ξ^n) := by
    funext n
    unfold sizeMass
    change (1-ξ)^t * ξ^n * sizeWeight z z' n = _
    ring
  rw [heq]
  exact hm

private theorem mass_nonneg {z z' : ℂ} (h : PositiveParameters z z') {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (μ : YoungDiagram) :
    0 ≤ (diagramMass z z' ξ μ).re := by
  rw [mass_factor h hξ]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hξ.2.le) _)
    (pow_nonneg hξ.1.le _)) (weight_nonneg h μ)

private theorem mass_normalization {z z' : ℂ} (h : PositiveParameters z z') {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun μ => (diagramMass z z' ξ μ).re) ∧ (∑' μ, (diagramMass z z' ξ μ).re) = 1 := by
  have hs := sizeMass_hasSum h hξ
  have hm : Summable (fun μ => (diagramMass z z' ξ μ).re) :=
    summable_by_size _ (mass_nonneg h hξ)
      (by simpa only [sizeMass_sum h hξ] using hs.summable)
  refine ⟨hm, ?_⟩
  rw [tsum_by_size _ hm]
  simpa only [sizeMass_sum h hξ] using hs.tsum_eq

private noncomputable def scaledDiag (μ : YoungDiagram) : ℝ :=
  2 * (diagCount μ : ℝ) / Real.sqrt (max 1 (μ.cells.card : ℝ))

private noncomputable def badMass (z z' : ℂ) (ξ ε : ℝ) : ℝ :=
  ∑' μ : YoungDiagram, if ε ≤ scaledDiag μ then (diagramMass z z' ξ μ).re else 0

private noncomputable def badSizeMass (z z' : ℂ) (ξ ε : ℝ) (n : ℕ) : ℝ :=
  ∑ μ : Sized n, if ε ≤ scaledDiag μ.1 then (diagramMass z z' ξ μ.1).re else 0

private theorem mass_indicator_summable {z z' : ℂ} (h : PositiveParameters z z')
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (s : YoungDiagram → Prop) [DecidablePred s] :
    Summable (fun μ => if s μ then (diagramMass z z' ξ μ).re else 0) := by
  apply Summable.of_nonneg_of_le _ _ (mass_normalization h hξ).1
  · intro μ
    split
    · exact mass_nonneg h hξ μ
    · exact le_rfl
  · intro μ
    split
    · exact le_rfl
    · exact mass_nonneg h hξ μ

private theorem badMass_by_size {z z' : ℂ} (h : PositiveParameters z z') {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) :
    badMass z z' ξ ε = ∑' n, badSizeMass z z' ξ ε n :=
  tsum_by_size _ (mass_indicator_summable h hξ fun μ => ε ≤ scaledDiag μ)

private theorem badSizeMass_nonneg {z z' : ℂ} (h : PositiveParameters z z')
    {ξ ε : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) : 0 ≤ badSizeMass z z' ξ ε n := by
  apply sum_nonneg
  intro μ _
  split
  · exact mass_nonneg h hξ μ.1
  · exact le_rfl

private theorem badSizeMass_le_sizeMass {z z' : ℂ} (h : PositiveParameters z z')
    {ξ ε : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    badSizeMass z z' ξ ε n ≤ sizeMass z z' ξ n := by
  rw [← sizeMass_sum h hξ]
  apply sum_le_sum
  intro μ _
  split
  · exact le_rfl
  · exact mass_nonneg h hξ μ.1

private theorem badSizeMass_le_of_diagWeight {z z' : ℂ} (h : PositiveParameters z z')
    {ξ ε q : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (n : ℕ)
    (hd : 2 * diagWeight z z' n ≤ (ε * Real.sqrt (max 1 (n : ℝ))) * (q * sizeWeight z z' n)) :
    badSizeMass z z' ξ ε n ≤ q * sizeMass z z' ξ n := by
  let r := Real.sqrt (max 1 (n : ℝ))
  let b := (1-ξ)^((z*z').re) * ξ^n
  have hr : 0 < r := Real.sqrt_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hξ.2.le) _)
    (pow_nonneg hξ.1.le _)
  apply (mul_le_mul_iff_right₀ (mul_pos hε hr)).mp
  calc
    (ε * r) * badSizeMass z z' ξ ε n ≤ (b * 2) * diagWeight z z' n := by
      unfold badSizeMass diagWeight
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_le_sum
      intro μ _
      by_cases he : ε ≤ scaledDiag μ.1
      · have hdiag : ε * r ≤ 2 * (diagCount μ.1 : ℝ) := by
          unfold scaledDiag at he
          have hcard : (μ.1.cells.card : ℝ) = n := congrArg (fun m : ℕ => (m : ℝ)) μ.2
          rw [hcard] at he
          exact (le_div_iff₀ hr).mp he
        rw [if_pos he]
        calc
          _ ≤ (2 * (diagCount μ.1 : ℝ)) * (diagramMass z z' ξ μ.1).re :=
            mul_le_mul_of_nonneg_right hdiag (mass_nonneg h hξ μ.1)
          _ = _ := by
            rw [mass_factor h hξ, μ.2]
            dsimp [b]
            ring
      · rw [if_neg he, mul_zero]
        exact mul_nonneg (mul_nonneg hb (by norm_num))
          (mul_nonneg (weight_nonneg h μ.1) (Nat.cast_nonneg _))
    _ = b * (2 * diagWeight z z' n) := by ring
    _ ≤ b * ((ε * r) * (q * sizeWeight z z' n)) := mul_le_mul_of_nonneg_left hd hb
    _ = (ε * r) * (q * sizeMass z z' ξ n) := by
      change _ = (ε * r) * (q * (b * sizeWeight z z' n))
      ring

private theorem badMass_eventually_le_half {z z' : ℂ} (h : PositiveParameters z z')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝[Set.Ioo (0 : ℝ) 1] 1, badMass z z' ξ ε ≤ 1/2 := by
  let t := (z*z').re
  rcases (parameter_real h).2.eq_or_lt with ht | ht
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    rw [badMass_by_size h hξ]
    have hz (n : ℕ) : badSizeMass z z' ξ ε n = 0 := by
      apply le_antisymm _ (badSizeMass_nonneg h hξ n)
      have hm := badSizeMass_le_of_diagWeight h hξ hε n (q := 0) (by
        simp only [zero_mul, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (diagWeight_nonpos_of_parameter_zero h ht.symm n))
      simpa only [zero_mul] using hm
    simp [hz]
  · let a := ε / 16
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨N, hN⟩ := diagWeight_sqrt_bound h ha
    obtain ⟨M, hM, hlarge⟩ := exists_nat_sqrt_ge ((N : ℝ) / a)
    have hd (n : ℕ) (hn : M ≤ n) :
        2 * diagWeight z z' n ≤
          (ε * Real.sqrt (max 1 (n : ℝ))) * ((1/4 : ℝ) * sizeWeight z z' n) := by
      have hNr : (N : ℝ) ≤ a * Real.sqrt (n : ℝ) := by
        simpa only [mul_comm a] using (div_le_iff₀ ha).mp (hlarge n hn)
      rw [max_eq_right (show (1 : ℝ) ≤ n by exact_mod_cast hM.trans hn)]
      have hc : 2 * ((N : ℝ) + a * Real.sqrt (n : ℝ)) ≤
          (ε * Real.sqrt (n : ℝ)) * (1/4 : ℝ) := by
        dsimp [a] at hNr ⊢
        linarith only [hNr]
      calc
        _ ≤ 2 * (((N : ℝ) + a * Real.sqrt (n : ℝ)) * sizeWeight z z' n) :=
          mul_le_mul_of_nonneg_left (hN n) (by norm_num)
        _ = (2 * ((N : ℝ) + a * Real.sqrt (n : ℝ))) * sizeWeight z z' n := by ring
        _ ≤ ((ε * Real.sqrt (n : ℝ)) * (1/4 : ℝ)) * sizeWeight z z' n :=
          mul_le_mul_of_nonneg_right hc (sizeWeight_nonneg h n)
        _ = _ := by ring
    let C := ∑ n ∈ range M, sizeWeight z z' n
    have hpow : Tendsto (fun ξ : ℝ => (1-ξ)^t) (𝓝 (1 : ℝ)) (𝓝 0) := by
      have hsub : Tendsto (fun ξ : ℝ => 1-ξ) (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa only [sub_self, id_eq] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))
      have hzero : (0 : ℝ)^t = 0 := Real.zero_rpow (show t ≠ 0 from ht.ne')
      simpa only [hzero, Function.comp_def] using
        (Real.continuousAt_rpow_const 0 t (Or.inr ht.le)).tendsto.comp hsub
    have hprefix :
        ∀ᶠ ξ in 𝓝[Set.Ioo (0 : ℝ) 1] 1, (1-ξ)^t * C < 1/4 := by
      have hlim : Tendsto (fun ξ => (1-ξ)^t * C) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
        simpa only [zero_mul] using (hpow.mul_const C).mono_left nhdsWithin_le_nhds
      exact (tendsto_order.mp hlim).2 _ (by norm_num)
    filter_upwards [hprefix, self_mem_nhdsWithin] with ξ hξC hξ
    let f := badSizeMass z z' ξ ε
    let g := sizeMass z z' ξ
    have hg : HasSum g 1 := sizeMass_hasSum h hξ
    have hf : Summable f :=
      Summable.of_nonneg_of_le (badSizeMass_nonneg h hξ) (badSizeMass_le_sizeMass h hξ)
        hg.summable
    have hhead : (∑ n ∈ range M, f n) ≤ (1-ξ)^t * C := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro n _
      apply (badSizeMass_le_sizeMass h hξ n).trans
      change ((1-ξ)^t * ξ^n) * sizeWeight z z' n ≤ (1-ξ)^t * sizeWeight z z' n
      apply mul_le_mul_of_nonneg_right _ (sizeWeight_nonneg h n)
      exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr hξ.2.le) _)
        (pow_le_one₀ hξ.1.le hξ.2.le)
    have hsg : Summable (fun n => g (n + M)) := (summable_nat_add_iff M).mpr hg.summable
    have htail : (∑' n, f (n + M)) ≤ (1/4 : ℝ) := by
      calc
        _ ≤ ∑' n, (1/4 : ℝ) * g (n + M) := by
          refine ((summable_nat_add_iff M).mpr hf).tsum_mono (hsg.mul_left _) fun n => ?_
          exact badSizeMass_le_of_diagWeight h hξ hε (n + M) (hd _ (Nat.le_add_left M n))
        _ = (1/4 : ℝ) * ∑' n, g (n + M) := hsg.tsum_mul_left _
        _ ≤ (1/4 : ℝ) := by
          have htotal := hg.summable.sum_add_tsum_nat_add M
          rw [hg.tsum_eq] at htotal
          have hnonneg : 0 ≤ ∑ n ∈ range M, g n :=
            sum_nonneg fun n _ => (badSizeMass_nonneg h hξ (ε := ε) n).trans
              (badSizeMass_le_sizeMass h hξ n)
          linarith only [htotal, hnonneg]
    rw [badMass_by_size h hξ, ← hf.sum_add_tsum_nat_add M]
    linarith only [hhead, hξC, htail]

private theorem badMass_add_deviation {z z' : ℂ} (h : PositiveParameters z z')
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (ω : ℝ → ℝ) {ε : ℝ} (hω : ω 0 = 2*ε) :
    1 ≤ badMass z z' ξ ε + deviationMass z z' ξ ω ε := by
  classical
  let p (μ : YoungDiagram) := (diagramMass z z' ξ μ).re
  let b (μ : YoungDiagram) := if ε ≤ scaledDiag μ then p μ else 0
  let d (μ : YoungDiagram) := if ∃ x : ℝ, ε < |profile μ x - ω x| then p μ else 0
  have hp : ∀ μ, 0 ≤ p μ := mass_nonneg h hξ
  have hsum := mass_normalization h hξ
  have hb : Summable b := mass_indicator_summable h hξ fun μ => ε ≤ scaledDiag μ
  have hd : Summable d := mass_indicator_summable h hξ fun μ => ∃ x : ℝ, ε < |profile μ x - ω x|
  have hle (μ : YoungDiagram) : p μ ≤ b μ + d μ := by
    by_cases he : ε ≤ scaledDiag μ
    · simp only [b, if_pos he]
      apply le_add_of_nonneg_right
      dsimp [d]
      split
      · exact hp μ
      · exact le_rfl
    · have hh : profile μ 0 < ε := (profile_zero_bound μ).2.trans_lt (lt_of_not_ge he)
      have hdev : ∃ x : ℝ, ε < |profile μ x - ω x| := by
        refine ⟨0, lt_of_lt_of_le ?_ (neg_le_abs _)⟩
        rw [hω]
        linarith
      simp [b, d, he, hdev]
  have hs := hsum.1.tsum_mono (hb.add hd) hle
  rw [hsum.2, hb.tsum_add hd] at hs
  exact hs

private theorem no_limit_shape {z z' : ℂ} (h : PositiveParameters z z') :
    ¬ ∃ ω, IsLimitShape z z' ω := by
  rintro ⟨ω, hω⟩
  let ε := ω 0 / 2
  have hε : 0 < ε := half_pos (limitShape_origin_pos hω)
  have he : ω 0 = 2*ε := by dsimp [ε]; ring
  have hlim := hω.2.2.2.2 ε hε
  letI : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 1) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have hlow : ∀ᶠ ξ in 𝓝[Set.Ioo (0 : ℝ) 1] 1, (1/2 : ℝ) ≤ deviationMass z z' ξ ω ε := by
    filter_upwards [badMass_eventually_le_half h hε, self_mem_nhdsWithin] with ξ hb hξ
    have hd := badMass_add_deviation h hξ ω he
    linarith
  have hn := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hlow
  norm_num at hn

end OMA.Mo206938

theorem OMA.solution : type_of% @OMA.S_mo_206938.main := by
  intro z z' h
  exact OMA.Mo206938.no_limit_shape h
