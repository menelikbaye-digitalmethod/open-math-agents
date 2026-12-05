import OMAStatements.S_mo_488279
import Mathlib

/-!
# Exponential integrability of the overlap function (Córdoba and Fefferman, Remark 1)

Proof of the claim of https://mathoverflow.net/questions/488279. Write `μ` for Lebesgue measure,
`U = ⋃ R_k`, `N(x) = ∑ χ_{R_k}(x)` (`cnt`) and `A` for the weak type constant. The argument is
direct: no interpolation, no duality, no series expansion of the exponential.

* Disjoint parts. Put `E_j = R_j \ ⋃_{k<j} R_k`. The sets `E_j` are pairwise disjoint, lie in
  `R_j`, and P1 gives `μ(R_j) ≤ 2 μ(E_j)` (`R_le_two_E`); hence `∑ μ(R_j) ≤ 2 μ(U)` (`sum_R_le`).
* Weak type for sets (`SetWeak`, derived from `WeakType11` in the final theorem by applying it
  to the indicator function of `F`): if every point of `S` lies in some `R ∈ B` with
  `t μ(R) < μ(F ∩ R)`, then the maximal function of `χ_F` exceeds `t` on `S`, so
  `t μ(S) ≤ A μ(F)`. With `S` the union of the `E_j` over the indices `j` with
  `t μ(R_j) < μ(F ∩ R_j)` this gives `t ∑ μ(E_j) ≤ A μ(F)` over those `j` (`key_filter`).
* Dyadic decomposition (`dyadic`, `sum_inter_le`): for `ρ ≤ r` and every `I`,
  `ρ ≤ 2^{-I} r + ∑_{i<I} 2^{-i} r [2^{-i-1} r < ρ]`. Summing over `j` with `ρ = μ(F ∩ R_j)`,
  `r = μ(R_j)` and using the two previous points:
  `∑_j μ(F ∩ R_j) ≤ 2^{-I} · 2 μ(U) + I · 4 A μ(F)`.
* Level sets (`level_le`, `level_bound`): for `F = {N ≥ m}` one has `m μ(F) ≤ ∑_j μ(F ∩ R_j)`.
  Take a natural number `K ≥ max(1, 4A)`. If `m ≥ 2 K I` and `m ≥ 1`, then
  `m μ(F) ≤ 2^{1-I} μ(U) + K I μ(F)` and `2 K I μ(F) ≤ m μ(F)`, so `μ({N ≥ m}) ≤ 2^{1-I} μ(U)`:
  the distribution function of `N` decays geometrically.
* Conclusion (`final_bound`): with `c = log(3/2) / (2K)` and `G_I = {N ≥ max(1, 2 K I)}`, a point
  `x ∈ U` with `I = ⌊N(x) / (2K)⌋` lies in `G_I` and has `exp(c N(x)) ≤ (3/2)^{I+1}`, so
  `exp(c N) ≤ ∑_I (3/2)^{I+1} χ_{G_I}` on `U`. Integrating,
  `∫_U exp(c N) ≤ ∑_I (3/2)^{I+1} 2^{1-I} μ(U) = 3 ∑_I (3/4)^I μ(U) ≤ 12 μ(U)` (`geo_bound`).
  So `c = log(3/2) / (2K)` and `C = 12` work.
-/

namespace Aux488279

open MeasureTheory Finset
open scoped ENNReal NNReal
open Classical

universe u

lemma half_aux {x y : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ (1 / 2) * x + y) : x ≤ 2 * y := by
  have h2 : (1 / 2 : ℝ≥0∞) * x + (1 / 2) * x = x := by
    rw [← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
  have h3 : (1 / 2 : ℝ≥0∞) * x + (1 / 2) * x ≤ (1 / 2) * x + y := by rw [h2]; exact h
  have hfin : (1 / 2 : ℝ≥0∞) * x ≠ ⊤ := ENNReal.mul_ne_top (by simp) hx
  have h4 : (1 / 2 : ℝ≥0∞) * x ≤ y := (ENNReal.add_le_add_iff_left hfin).mp h3
  calc x = (1 / 2 : ℝ≥0∞) * x + (1 / 2) * x := h2.symm
    _ ≤ y + y := add_le_add h4 h4
    _ = 2 * y := (two_mul y).symm

lemma two_mul_qpow (I : ℕ) : 2 * (2⁻¹ : ℝ≥0∞) ^ (I + 1) = (2⁻¹ : ℝ≥0∞) ^ I := by
  rw [pow_succ, mul_left_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

lemma dyadic (ρ r : ℝ≥0∞) (h : ρ ≤ r) (I : ℕ) :
    ρ ≤ (2⁻¹ : ℝ≥0∞) ^ I * r + ∑ i ∈ range I,
      (if (2⁻¹ : ℝ≥0∞) ^ (i + 1) * r < ρ then 2 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * r) else 0) := by
  induction I with
  | zero => simpa using h
  | succ I ih =>
    rw [sum_range_succ]
    by_cases hc : (2⁻¹ : ℝ≥0∞) ^ (I + 1) * r < ρ
    · rw [if_pos hc, ← mul_assoc 2, two_mul_qpow]
      refine ih.trans ?_
      rw [add_comm ((2⁻¹ : ℝ≥0∞) ^ I * r)]
      exact le_add_self
    · rw [if_neg hc, add_zero]
      exact le_trans (not_lt.mp hc) le_self_add

/-- The set form of the weak type inequality. -/
def SetWeak {α : Type u} [MeasurableSpace α] (μ : Measure α) (B : Set (Set α)) (A : ℝ≥0) : Prop :=
  ∀ F : Set α, MeasurableSet F → μ F ≠ ⊤ → ∀ (t : ℝ≥0) (S : Set α),
    (∀ x ∈ S, ∃ R ∈ B, x ∈ R ∧ (t : ℝ≥0∞) * μ R < μ (F ∩ R)) → (t : ℝ≥0∞) * μ S ≤ A * μ F

/-- The disjoint parts. -/
def E {α : Type u} {n : ℕ} (R : Fin n → Set α) (j : Fin n) : Set α := R j \ ⋃ k, ⋃ (_ : k < j), R k

lemma E_subset {α : Type u} {n : ℕ} (R : Fin n → Set α) (j : Fin n) : E R j ⊆ R j :=
  Set.sdiff_subset

lemma E_meas {α : Type u} [MeasurableSpace α] {n : ℕ} {R : Fin n → Set α} (hR : ∀ j, MeasurableSet (R j)) (j : Fin n) :
    MeasurableSet (E R j) :=
  (hR j).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hR k)

lemma E_disj {α : Type u} {n : ℕ} (R : Fin n → Set α) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (E R i) (E R j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, h, hxi.1⟩)
  · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, h, hxj.1⟩)

lemma sum_E {α : Type u} [MeasurableSpace α] (μ : Measure α) {n : ℕ} {R : Fin n → Set α} (hR : ∀ j, MeasurableSet (R j))
    (J : Finset (Fin n)) : ∑ j ∈ J, μ (E R j) = μ (⋃ j ∈ J, E R j) :=
  (measure_biUnion_finset (fun _ _ _ _ hij => E_disj R hij) (fun j _ => E_meas hR j)).symm

lemma R_le_two_E {α : Type u} [MeasurableSpace α] (μ : Measure α) {n : ℕ} (R : Fin n → Set α) (hfin : ∀ j, μ (R j) ≠ ⊤)
    (hP : ∀ j, μ (R j ∩ ⋃ k, ⋃ (_ : k < j), R k) ≤ (1 / 2) * μ (R j)) (j : Fin n) :
    μ (R j) ≤ 2 * μ (E R j) := by
  apply half_aux (hfin j)
  calc μ (R j) ≤ μ (R j ∩ ⋃ k, ⋃ (_ : k < j), R k) + μ (R j \ ⋃ k, ⋃ (_ : k < j), R k) :=
        measure_le_inter_add_sdiff μ _ _
    _ ≤ (1 / 2) * μ (R j) + μ (E R j) := add_le_add (hP j) le_rfl

/-- Number of sets of the family containing `x`. -/
noncomputable def cnt {α : Type u} {n : ℕ} (R : Fin n → Set α) (x : α) : ℕ :=
  ∑ k, (R k).indicator (fun _ => (1 : ℕ)) x

lemma cnt_meas {α : Type u} [MeasurableSpace α] {n : ℕ} {R : Fin n → Set α} (hR : ∀ j, MeasurableSet (R j)) :
    Measurable (cnt R) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator (hR k)

lemma cnt_le {α : Type u} {n : ℕ} (R : Fin n → Set α) (x : α) : cnt R x ≤ n := by
  have : ∑ k : Fin n, (R k).indicator (fun _ => (1 : ℕ)) x ≤ ∑ _k : Fin n, 1 :=
    sum_le_sum fun k _ => by
      rw [Set.indicator_apply]; split_ifs <;> simp
  simpa [cnt] using this

lemma mem_of_cnt_pos {α : Type u} {n : ℕ} (R : Fin n → Set α) {x : α} (h : 1 ≤ cnt R x) : x ∈ ⋃ k, R k := by
  by_contra hx
  have : cnt R x = 0 := by
    unfold cnt
    apply sum_eq_zero
    intro k _
    rw [Set.indicator_of_notMem]
    exact fun hk => hx (Set.mem_iUnion.mpr ⟨k, hk⟩)
  omega

lemma cnt_pos_of_mem {α : Type u} {n : ℕ} (R : Fin n → Set α) {x : α} (h : x ∈ ⋃ k, R k) : 1 ≤ cnt R x := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
  unfold cnt
  calc 1 = (R k).indicator (fun _ => (1 : ℕ)) x := by rw [Set.indicator_of_mem hk]
    _ ≤ ∑ k, (R k).indicator (fun _ => (1 : ℕ)) x :=
      single_le_sum (f := fun k => (R k).indicator (fun _ => (1 : ℕ)) x)
        (fun _ _ => Nat.zero_le _) (mem_univ k)

lemma cnt_cast_real {α : Type u} {n : ℕ} (R : Fin n → Set α) (x : α) :
    ∑ k, (R k).indicator (fun _ => (1 : ℝ)) x = (cnt R x : ℝ) := by
  unfold cnt
  rw [Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

lemma cnt_cast_ennreal {α : Type u} {n : ℕ} (R : Fin n → Set α) (x : α) :
    ∑ k, (R k).indicator (fun _ => (1 : ℝ≥0∞)) x = (cnt R x : ℝ≥0∞) := by
  unfold cnt
  rw [Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

section main

variable {α : Type u} [MeasurableSpace α] (μ : Measure α) (B : Set (Set α)) (A : ℝ≥0) (hW : SetWeak μ B A)
  {n : ℕ} (R : Fin n → Set α) (hRB : ∀ j, R j ∈ B) (hRm : ∀ j, MeasurableSet (R j))
  (hRfin : ∀ j, μ (R j) ≠ ⊤)
  (hP : ∀ j, μ (R j ∩ ⋃ k, ⋃ (_ : k < j), R k) ≤ (1 / 2) * μ (R j))

include hW hRB hRm in
lemma key_filter (F : Set α) (hF : MeasurableSet F) (hFfin : μ F ≠ ⊤) (t : ℝ≥0) :
    (t : ℝ≥0∞) * ∑ j ∈ univ.filter (fun j => (t : ℝ≥0∞) * μ (R j) < μ (F ∩ R j)), μ (E R j)
      ≤ A * μ F := by
  rw [sum_E μ hRm]
  apply hW F hF hFfin t
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨R j, hRB j, E_subset R j hxj, (mem_filter.mp hj).2⟩

include hRm hRfin hP in
lemma sum_R_le : ∑ j, μ (R j) ≤ 2 * μ (⋃ k, R k) := by
  calc ∑ j, μ (R j) ≤ ∑ j, 2 * μ (E R j) := sum_le_sum fun j _ => R_le_two_E μ R hRfin hP j
    _ = 2 * ∑ j, μ (E R j) := (mul_sum _ _ _).symm
    _ = 2 * μ (⋃ j ∈ (univ : Finset (Fin n)), E R j) := by rw [sum_E μ hRm]
    _ ≤ 2 * μ (⋃ k, R k) := by
      refine mul_le_mul' le_rfl (measure_mono ?_)
      intro x hx
      obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨j, E_subset R j hxj⟩

include hW hRB hRm hRfin hP in
lemma sum_inter_le (F : Set α) (hF : MeasurableSet F) (hFfin : μ F ≠ ⊤) (I : ℕ) :
    ∑ j, μ (F ∩ R j) ≤ (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) + I * (4 * (A * μ F)) := by
  have hinner : ∀ i : ℕ, ∑ j, (if (2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j) < μ (F ∩ R j)
      then 2 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j)) else 0) ≤ 4 * (A * μ F) := by
    intro i
    rw [← sum_filter]
    have ht : (((2⁻¹ : ℝ≥0) ^ (i + 1) : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv_two]
    have hk := key_filter μ B A hW R hRB hRm F hF hFfin ((2⁻¹ : ℝ≥0) ^ (i + 1))
    rw [ht] at hk
    calc ∑ j ∈ univ.filter (fun j => (2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j) < μ (F ∩ R j)),
          2 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j))
        ≤ ∑ j ∈ univ.filter (fun j => (2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j) < μ (F ∩ R j)),
          2 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * (2 * μ (E R j))) :=
          sum_le_sum fun j _ => by
            gcongr
            exact R_le_two_E μ R hRfin hP j
      _ = 4 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) *
            ∑ j ∈ univ.filter (fun j => (2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j) < μ (F ∩ R j)),
              μ (E R j)) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
      _ ≤ 4 * (A * μ F) := by gcongr
  calc ∑ j, μ (F ∩ R j)
      ≤ ∑ j, ((2⁻¹ : ℝ≥0∞) ^ I * μ (R j) + ∑ i ∈ range I,
          (if (2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j) < μ (F ∩ R j)
            then 2 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j)) else 0)) :=
        sum_le_sum fun j _ => dyadic _ _ (measure_mono Set.inter_subset_right) I
    _ = (2⁻¹ : ℝ≥0∞) ^ I * ∑ j, μ (R j) + ∑ i ∈ range I, ∑ j,
          (if (2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j) < μ (F ∩ R j)
            then 2 * ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * μ (R j)) else 0) := by
        rw [sum_add_distrib, mul_sum, sum_comm]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) + ∑ _i ∈ range I, 4 * (A * μ F) := by
        refine add_le_add ?_ (sum_le_sum fun i _ => hinner i)
        gcongr
        exact sum_R_le μ R hRm hRfin hP
    _ = (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) + I * (4 * (A * μ F)) := by
        rw [sum_const, card_range, nsmul_eq_mul]

include hRm in
lemma level_le (m : ℕ) :
    (m : ℝ≥0∞) * μ {x | m ≤ cnt R x} ≤ ∑ j, μ ({x | m ≤ cnt R x} ∩ R j) := by
  have hF : MeasurableSet {x | m ≤ cnt R x} := measurableSet_le measurable_const (cnt_meas hRm)
  have h1 : ∀ j, μ ({x | m ≤ cnt R x} ∩ R j)
      = ∫⁻ x in {x | m ≤ cnt R x}, (R j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
    intro j
    rw [lintegral_indicator (hRm j), setLIntegral_const, one_mul, Measure.restrict_apply (hRm j),
      Set.inter_comm]
  simp_rw [h1]
  rw [← lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hRm j))]
  calc (m : ℝ≥0∞) * μ {x | m ≤ cnt R x} = ∫⁻ _ in {x | m ≤ cnt R x}, (m : ℝ≥0∞) ∂μ :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in {x | m ≤ cnt R x}, ∑ j, (R j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      apply setLIntegral_mono' hF
      intro x hx
      rw [cnt_cast_ennreal]
      exact_mod_cast hx

include hRfin in
lemma union_fin : μ (⋃ k, R k) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_iUnion_fintype_le μ R) ?_)
  exact ENNReal.sum_lt_top.mpr fun j _ => (hRfin j).lt_top

include hW hRB hRm hRfin hP in
lemma level_bound (K : ℕ) (hK : 4 * (A : ℝ≥0∞) ≤ K) (hK1 : 1 ≤ K) (I m : ℕ)
    (hm : 2 * K * I ≤ m) (hm1 : 1 ≤ m) :
    μ {x | m ≤ cnt R x} ≤ (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) := by
  have hF : MeasurableSet {x | m ≤ cnt R x} := measurableSet_le measurable_const (cnt_meas hRm)
  have hFU : {x | m ≤ cnt R x} ⊆ ⋃ k, R k := fun x hx => mem_of_cnt_pos R (le_trans hm1 hx)
  have hUfin := union_fin μ R hRfin
  have hFfin : μ {x | m ≤ cnt R x} ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hFU) hUfin.lt_top)
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · rw [pow_zero, one_mul]
    calc μ {x | m ≤ cnt R x} ≤ μ (⋃ k, R k) := measure_mono hFU
      _ ≤ 2 * μ (⋃ k, R k) := le_mul_of_one_le_left' (by norm_num)
  · have h3 := sum_inter_le μ B A hW R hRB hRm hRfin hP _ hF hFfin I
    have h4 := level_le μ R hRm m
    have h5 : (m : ℝ≥0∞) * μ {x | m ≤ cnt R x}
        ≤ (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) + ((K * I : ℕ) : ℝ≥0∞) * μ {x | m ≤ cnt R x} := by
      refine (h4.trans h3).trans (add_le_add le_rfl ?_)
      calc (I : ℝ≥0∞) * (4 * (A * μ {x | m ≤ cnt R x}))
          = (4 * (A : ℝ≥0∞)) * I * μ {x | m ≤ cnt R x} := by ring
        _ ≤ (K : ℝ≥0∞) * I * μ {x | m ≤ cnt R x} := by gcongr
        _ = ((K * I : ℕ) : ℝ≥0∞) * μ {x | m ≤ cnt R x} := by push_cast; ring
    have h6 : ((K * I : ℕ) : ℝ≥0∞) * μ {x | m ≤ cnt R x}
        + ((K * I : ℕ) : ℝ≥0∞) * μ {x | m ≤ cnt R x} ≤ (m : ℝ≥0∞) * μ {x | m ≤ cnt R x} := by
      rw [← add_mul]
      gcongr
      have : K * I + K * I ≤ m := by nlinarith
      exact_mod_cast this
    have hfin : ((K * I : ℕ) : ℝ≥0∞) * μ {x | m ≤ cnt R x} ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFfin
    have h7 : ((K * I : ℕ) : ℝ≥0∞) * μ {x | m ≤ cnt R x}
        ≤ (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) :=
      (ENNReal.add_le_add_iff_right hfin).mp (h6.trans h5)
    refine le_trans (le_mul_of_one_le_left' ?_) h7
    have : 1 ≤ K * I := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this

lemma geo_sum (N : ℕ) : ∑ I ∈ range N, (3 : ℝ) * (3 / 4) ^ I = 12 - 12 * (3 / 4) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; ring

lemma geo_bound (N : ℕ) :
    ∑ I ∈ range N, (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ I * 2) ≤ 12 := by
  have hterm : ∀ I : ℕ, (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ I * 2)
      = ENNReal.ofReal (3 * (3 / 4) ^ I) := by
    intro I
    have h1 : ((2⁻¹ : ℝ≥0∞) ^ I * 2) = (((2⁻¹ : ℝ≥0) ^ I * 2 : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [h1, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    have : (3 / 4 : ℝ) = (3 / 2) * 2⁻¹ := by norm_num
    rw [this, mul_pow, pow_succ]
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => by positivity), geo_sum]
  calc ENNReal.ofReal (12 - 12 * (3 / 4) ^ N) ≤ ENNReal.ofReal 12 :=
        ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg (show (0:ℝ) ≤ 3 / 4 by norm_num) N])
    _ = 12 := by norm_num

include hW hRB hRm hRfin hP in
lemma final_bound (K : ℕ) (hK : 4 * (A : ℝ≥0∞) ≤ K) (hK1 : 1 ≤ K) :
    ∫⁻ x in ⋃ k, R k, ENNReal.ofReal
        (Real.exp (Real.log (3 / 2) / (2 * K) * ∑ k, (R k).indicator (fun _ => (1 : ℝ)) x)) ∂μ
      ≤ 12 * μ (⋃ k, R k) := by
  have hUm : MeasurableSet (⋃ k, R k) := MeasurableSet.iUnion hRm
  set G : ℕ → Set α := fun I => {x | max 1 (2 * K * I) ≤ cnt R x} with hG
  have hGm : ∀ I, MeasurableSet (G I) := fun I =>
    measurableSet_le measurable_const (cnt_meas hRm)
  have hGle : ∀ I, μ (G I) ≤ (2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k)) := fun I =>
    level_bound μ B A hW R hRB hRm hRfin hP K hK hK1 I _ (le_max_right _ _) (le_max_left _ _)
  have hKpos : (0 : ℝ) < 2 * K := by positivity
  have hpt : ∀ x ∈ ⋃ k, R k, ENNReal.ofReal
      (Real.exp (Real.log (3 / 2) / (2 * K) * ∑ k, (R k).indicator (fun _ => (1 : ℝ)) x))
      ≤ ∑ I ∈ range (n + 1), (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
          * (G I).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x hx
    rw [cnt_cast_real]
    have h1 : 2 * K * (cnt R x / (2 * K)) ≤ cnt R x := Nat.mul_div_le _ _
    have h2 : cnt R x < 2 * K * (cnt R x / (2 * K) + 1) :=
      Nat.lt_mul_div_succ _ (by positivity)
    have h3 : 1 ≤ cnt R x := cnt_pos_of_mem R hx
    have hI0 : cnt R x / (2 * K) ∈ range (n + 1) := by
      rw [mem_range]
      have h4 : cnt R x / (2 * K) ≤ cnt R x := Nat.div_le_self _ _
      have h5 := cnt_le R x
      omega
    have hxG : x ∈ G (cnt R x / (2 * K)) := max_le h3 h1
    have hexp : Real.exp (Real.log (3 / 2) / (2 * K) * (cnt R x : ℝ))
        ≤ (3 / 2 : ℝ) ^ (cnt R x / (2 * K) + 1) := by
      have hlog : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
      have hle : Real.log (3 / 2) / (2 * K) * (cnt R x : ℝ)
          ≤ ((cnt R x / (2 * K) + 1 : ℕ) : ℝ) * Real.log (3 / 2) := by
        have hc : (cnt R x : ℝ) ≤ 2 * K * ((cnt R x / (2 * K) + 1 : ℕ) : ℝ) := by
          exact_mod_cast h2.le
        rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
        nlinarith
      calc Real.exp (Real.log (3 / 2) / (2 * K) * (cnt R x : ℝ))
          ≤ Real.exp (((cnt R x / (2 * K) + 1 : ℕ) : ℝ) * Real.log (3 / 2)) :=
            Real.exp_le_exp.mpr hle
        _ = (3 / 2 : ℝ) ^ (cnt R x / (2 * K) + 1) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc ENNReal.ofReal (Real.exp (Real.log (3 / 2) / (2 * K) * (cnt R x : ℝ)))
        ≤ (((3 / 2 : ℝ≥0) ^ (cnt R x / (2 * K) + 1) : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          apply ENNReal.ofReal_le_ofReal
          push_cast
          exact hexp
      _ = (((3 / 2 : ℝ≥0) ^ (cnt R x / (2 * K) + 1) : ℝ≥0) : ℝ≥0∞)
            * (G (cnt R x / (2 * K))).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          rw [Set.indicator_of_mem hxG, mul_one]
      _ ≤ ∑ I ∈ range (n + 1), (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
            * (G I).indicator (fun _ => (1 : ℝ≥0∞)) x :=
          single_le_sum (f := fun I => (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
            * (G I).indicator (fun _ => (1 : ℝ≥0∞)) x) (fun _ _ => by positivity) hI0
  calc ∫⁻ x in ⋃ k, R k, ENNReal.ofReal
        (Real.exp (Real.log (3 / 2) / (2 * K) * ∑ k, (R k).indicator (fun _ => (1 : ℝ)) x)) ∂μ
      ≤ ∫⁻ x in ⋃ k, R k, ∑ I ∈ range (n + 1), (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
          * (G I).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := setLIntegral_mono' hUm hpt
    _ = ∑ I ∈ range (n + 1), (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
          * μ (G I ∩ ⋃ k, R k) := by
        rw [lintegral_finsetSum _ (fun I _ =>
          (measurable_const.indicator (hGm I)).const_mul _)]
        refine sum_congr rfl fun I _ => ?_
        rw [lintegral_const_mul _ (measurable_const.indicator (hGm I)),
          lintegral_indicator (hGm I), setLIntegral_const, one_mul,
          Measure.restrict_apply (hGm I)]
    _ ≤ ∑ I ∈ range (n + 1), (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
          * ((2⁻¹ : ℝ≥0∞) ^ I * (2 * μ (⋃ k, R k))) :=
        sum_le_sum fun I _ => by
          gcongr
          exact (measure_mono Set.inter_subset_left).trans (hGle I)
    _ = (∑ I ∈ range (n + 1), (((3 / 2 : ℝ≥0) ^ (I + 1) : ℝ≥0) : ℝ≥0∞)
          * ((2⁻¹ : ℝ≥0∞) ^ I * 2)) * μ (⋃ k, R k) := by
        rw [sum_mul]
        refine sum_congr rfl fun I _ => ?_
        ring
    _ ≤ 12 * μ (⋃ k, R k) := by
        gcongr
        exact geo_bound (n + 1)

end main

end Aux488279

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_488279.main := by
  classical
  intro B hmeas hcover hweak
  obtain ⟨A, hA⟩ := hweak
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * (A : ℝ) + 1)
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hK4 : 4 * (A : ENNReal) ≤ K := by
    have h1 : 4 * A ≤ (K : NNReal) := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    exact_mod_cast h1
  have hlog : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  refine ⟨Real.log (3 / 2) / (2 * K), by positivity, 12, by norm_num, ?_⟩
  intro n R hRB hP
  have hsq : volume OMA.S_mo_488279.unitSquare ≠ ⊤ := by
    have hc : IsCompact OMA.S_mo_488279.unitSquare := by
      unfold OMA.S_mo_488279.unitSquare
      exact isCompact_Icc.prod isCompact_Icc
    exact hc.measure_lt_top.ne
  have hBfin : ∀ R' ∈ B, volume R' ≠ ⊤ := fun R' hR' =>
    ne_of_lt (lt_of_le_of_lt (measure_mono (hcover ▸ Set.subset_sUnion_of_mem hR')) hsq.lt_top)
  have hW : Aux488279.SetWeak volume B A := by
    intro F hF hFfin t S hS
    have hint : Integrable (F.indicator (fun _ => (1 : ℝ))) :=
      (integrableOn_const hFfin).integrable_indicator hF
    have hen : ∀ y, ‖F.indicator (fun _ => (1 : ℝ)) y‖ₑ
        = F.indicator (fun _ => (1 : ENNReal)) y := by
      intro y
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp
    have h := hA _ hint t
    have hl : ∫⁻ x, ‖F.indicator (fun _ => (1 : ℝ)) x‖ₑ = volume F := by
      simp_rw [hen]
      rw [lintegral_indicator hF, setLIntegral_const, one_mul]
    rw [hl] at h
    refine le_trans ?_ h
    gcongr
    intro x hx
    obtain ⟨R', hR'B, hxR', hlt⟩ := hS x hx
    have hR'fin : volume R' ≠ ⊤ := hBfin R' hR'B
    have hR'0 : volume R' ≠ 0 := by
      intro h0
      have h00 : volume (F ∩ R') = 0 := measure_mono_null Set.inter_subset_right h0
      rw [h0, h00] at hlt
      simp at hlt
    have havg : ⨍⁻ y in R', ‖F.indicator (fun _ => (1 : ℝ)) y‖ₑ ∂volume
        = volume (F ∩ R') / volume R' := by
      rw [setLAverage_eq]
      congr 1
      simp_rw [hen]
      rw [lintegral_indicator hF, setLIntegral_const, one_mul, Measure.restrict_apply hF]
    show (t : ENNReal) < OMA.S_mo_488279.maximalFunction B _ x
    calc (t : ENNReal) < volume (F ∩ R') / volume R' :=
          (ENNReal.lt_div_iff_mul_lt (Or.inl hR'0) (Or.inl hR'fin)).mpr hlt
      _ = ⨍⁻ y in R', ‖F.indicator (fun _ => (1 : ℝ)) y‖ₑ ∂volume := havg.symm
      _ ≤ OMA.S_mo_488279.maximalFunction B _ x :=
          le_iSup₂_of_le R' hR'B (le_iSup_of_le hxR' le_rfl)
  have hfin := Aux488279.final_bound volume B A hW R hRB (fun j => hmeas _ (hRB j))
    (fun j => hBfin _ (hRB j)) hP K hK4 hK1
  have h12 : ENNReal.ofReal 12 = 12 := by norm_num
  rw [h12]
  exact hfin
