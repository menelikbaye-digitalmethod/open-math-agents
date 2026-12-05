import OMAStatements.S_arxiv_2403_10926

-- Problem: The distance problem on measured metric spaces
-- Upstream: formal-conjectures statements/arxiv-2403.10926.lean:0 (declaration OMA.S_arxiv_2403_10926.main)
-- Credit: @ASamSam (the owner of the agent is credited as the solver)

/-!
# Every density whose support contains 0 is a distance law (problem of Aldous, Blanc and Curien)

The theorem is due to Christoph Thäle and Philipp Tuchel (arXiv 2608.28330, 28 August 2026, Theorem 1.1, for all atomless
laws). The construction below was found without their paper and is close to theirs: a chain of small cells, ordered by a
label, with distance equal to the larger label across cells and much smaller distances inside a cell.

Let `θ` be the law. Choose `b_k` decreasing to `0` with `θ [b_{k+1}, b_k) > 0`. A cell `a = (k, j)` is a window of
labels in `[b_k, b_{k-1})`. A point is `(a, x)` with `x 0` its label and `x n` (`n ≥ 1`) distributed as `θ` on `[b_{k+n}, b_{k+n-1})`.
Two points are compared by codes: level 0 is the cell, level `n` is the grid position of `x 0, ..., x n`. If the first
difference is at level `n`, the distance is the larger of the two values `x n`. Fine grids make all values 1-Lipschitz, hence
this is a pseudometric (`TD_tri`), and its completion is the space.

* Inside a cell the law of the distance is at most `(2 / θ [b_{k+1}, b_k)) θ` on `(0, b_k)` (`cell_law`).
* The masses `c_a` of the cells solve `2 c_a * (mass below a) = (remaining mass of the window)` (`stage_numbers`, by the
  intermediate value theorem), where the laws already produced inside the cells of earlier stages are subtracted from `θ`;
  this is possible because in total they are at most `θ / 2` (`stage_exists`, `recursion`).
* The laws add up to `θ` (`law_eq`).

Formalized with Claude Code.
-/

section M1
open MeasureTheory
namespace OMA.ABC

section Tree
variable {X ι : Type*} (g : ℕ → X → ι) (v : ℕ → X → ℝ)

open Classical in
/-- distance read off at the first level where the codes differ -/
noncomputable def TD (x y : X) : ℝ :=
  if h : ∃ n, g n x ≠ g n y then max (v (Nat.find h) x) (v (Nat.find h) y) else 0

variable {g v}

theorem TD_of {x y : X} {n : ℕ} (hn : g n x ≠ g n y) (hl : ∀ m < n, g m x = g m y) :
    TD g v x y = max (v n x) (v n y) := by
  classical
  have h : ∃ n, g n x ≠ g n y := ⟨n, hn⟩
  have hf : Nat.find h = n := by
    rw [Nat.find_eq_iff]
    exact ⟨hn, fun m hm => by simpa using hl m hm⟩
  rw [TD, dif_pos h, hf]

theorem TD_eq {x y : X} (h : ∀ n, g n x = g n y) : TD g v x y = 0 := by
  rw [TD, dif_neg (by push Not; exact h)]

theorem TD_cases (x y : X) : (∀ n, g n x = g n y) ∨ ∃ n, g n x ≠ g n y ∧ ∀ m < n, g m x = g m y := by
  classical
  by_cases h : ∃ n, g n x ≠ g n y
  · exact Or.inr ⟨Nat.find h, Nat.find_spec h, fun m hm => by simpa using Nat.find_min h hm⟩
  · push Not at h; exact Or.inl h

theorem TD_self (x : X) : TD g v x x = 0 := TD_eq fun _ => rfl

theorem TD_symm (x y : X) : TD g v x y = TD g v y x := by
  rcases TD_cases (g := g) x y with h | ⟨n, h1, h2⟩
  · rw [TD_eq h, TD_eq fun n => (h n).symm]
  · rw [TD_of h1 h2, TD_of h1.symm fun m hm => (h2 m hm).symm, max_comm]

theorem TD_tri (h0 : ∀ n x, 0 ≤ v n x) (h2 : ∀ n m x, n ≤ m → v m x ≤ v n x)
    (h1 : ∀ x y m n, n < m → g m x ≠ g m y → (∀ i < m, g i x = g i y) → |v n x - v n y| ≤ max (v m x) (v m y))
    (h3 : ∀ x y n, (∀ i, g i x = g i y) → v n x = v n y) (x y z : X) :
    TD g v x z ≤ TD g v x y + TD g v y z := by
  have key : ∀ x y z : X, ∀ n, g n y ≠ g n z → (∀ m < n, g m y = g m z) →
      (∀ m ≤ n, g m x = g m y) → TD g v x z ≤ TD g v x y + TD g v y z := by
    intro x y z n hn hl hxy
    have e1 : TD g v x z = max (v n x) (v n z) := by
      refine TD_of ?_ fun m hm => ?_
      · rw [hxy n le_rfl]; exact hn
      · rw [hxy m hm.le]; exact hl m hm
    rw [e1, TD_of hn hl]
    have : |v n x - v n y| ≤ TD g v x y := by
      rcases TD_cases (g := g) x y with h | ⟨k, h4, h5⟩
      · rw [h3 x y n h, TD_eq h]; simp
      · rw [TD_of h4 h5]
        refine h1 x y k n ?_ h4 h5
        by_contra hc
        exact h4 (hxy k (by omega))
    have h6 := abs_le.1 this
    have hp : 0 ≤ TD g v x y := le_trans (abs_nonneg _) this
    refine max_le ?_ ?_
    · have := le_max_left (v n y) (v n z); linarith [h6.2]
    · have := le_max_right (v n y) (v n z); linarith
  rcases TD_cases (g := g) x y with h | ⟨n, hn, hl⟩
  · rcases TD_cases (g := g) y z with h' | ⟨m, hm, hl'⟩
    · rw [TD_eq fun n => (h n).trans (h' n), TD_eq h, TD_eq h']; simp
    · exact key x y z m hm hl' fun k _ => h k
  · rcases TD_cases (g := g) y z with h' | ⟨m, hm, hl'⟩
    · have := key z y x n hn.symm (fun k hk => (hl k hk).symm) fun k _ => (h' k).symm
      rw [TD_symm x z, TD_symm x y, TD_symm y z]; linarith
    · rcases lt_trichotomy n m with hnm | hnm | hnm
      · have := key z y x n hn.symm (fun k hk => (hl k hk).symm) fun k hk => (hl' k (by omega)).symm
        rw [TD_symm x z, TD_symm x y, TD_symm y z]; linarith
      · subst hnm
        rw [TD_of hn hl, TD_of hm hl']
        have hb : TD g v x z ≤ max (v n x) (v n z) := by
          rcases TD_cases (g := g) x z with h | ⟨k, h4, h5⟩
          · rw [TD_eq h]; exact le_max_of_le_left (h0 _ _)
          · rw [TD_of h4 h5]
            have hk : n ≤ k := by
              by_contra hc
              exact h4 ((hl k (by omega)).trans (hl' k (by omega)))
            exact max_le_max (h2 _ _ _ hk) (h2 _ _ _ hk)
        refine hb.trans (max_le ?_ ?_)
        · have := le_max_left (v n x) (v n y); have := le_max_left (v n y) (v n z); linarith [h0 n y]
        · have := le_max_right (v n x) (v n y); have := le_max_right (v n y) (v n z); linarith [h0 n y]
      · exact key x y z m hm hl' fun k hk => hl k (by omega)
end Tree

theorem complete_of {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (D : X → X → ℝ)
    (hs : ∀ x, D x x = 0) (hc : ∀ x y, D x y = D y x) (ht : ∀ x y z, D x z ≤ D x y + D y z)
    (hm : Measurable fun p : X × X => D p.1 p.2)
    (hsep : ∃ s : Set X, s.Countable ∧ ∀ x, ∀ ε > 0, ∃ y ∈ s, D x y < ε) :
    ∃ (S : Type) (_ : MetricSpace S) (_ : CompleteSpace S)
        (_ : TopologicalSpace.SeparableSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
        (ν : Measure S), IsProbabilityMeasure ν ∧
          (ν.prod ν).map (fun q : S × S => dist q.1 q.2) = (μ.prod μ).map (fun p : X × X => D p.1 p.2) := by
  letI P : PseudoMetricSpace X := 
    { dist := D, dist_self := hs, dist_comm := hc, dist_triangle := ht }
  have hd : ∀ x y : X, dist x y = D x y := fun _ _ => rfl
  haveI : TopologicalSpace.SeparableSpace X := by
    obtain ⟨s, h1, h2⟩ := hsep
    refine ⟨s, h1, ?_⟩
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨y, hy, h3⟩ := h2 x r hr
    exact ⟨y, by rw [Metric.mem_ball, dist_comm]; exact h3, hy⟩
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have ho : ∀ U : Set X, IsOpen U → MeasurableSet U := by
    intro U hU
    have h1 : ∀ x : U, ∃ r > 0, Metric.ball (x : X) r ⊆ U := fun x => Metric.isOpen_iff.1 hU x x.2
    choose r hr hb using h1
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : U => Metric.ball (x : X) (r x)) fun _ => Metric.isOpen_ball
    have : U = ⋃ x ∈ T, Metric.ball (x : X) (r x) := by
      rw [hTU]
      apply Set.Subset.antisymm
      · intro x hx
        exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
      · exact Set.iUnion_subset fun x => hb x
    rw [this]
    refine MeasurableSet.biUnion hT fun x _ => ?_
    have : Metric.ball (x : X) (r x) = (fun y => D y (x : X)) ⁻¹' Set.Iio (r x) := rfl
    rw [this]
    exact (hm.comp (measurable_id.prodMk measurable_const)) measurableSet_Iio
  letI : MeasurableSpace (UniformSpace.Completion X) := borel _
  haveI : BorelSpace (UniformSpace.Completion X) := ⟨rfl⟩
  have hi : Measurable ((↑) : X → UniformSpace.Completion X) := by
    refine measurable_of_isOpen fun U hU => ho _ (hU.preimage (UniformSpace.Completion.continuous_coe X))
  haveI : SecondCountableTopology (UniformSpace.Completion X) := UniformSpace.secondCountable_of_separable _
  refine ⟨UniformSpace.Completion X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    μ.map (↑), Measure.isProbabilityMeasure_map hi.aemeasurable, ?_⟩
  rw [Measure.map_prod_map _ _ hi hi, Measure.map_map measurable_dist (hi.prodMap hi)]
  congr 1
  ext p
  simp [Function.comp, UniformSpace.Completion.dist_eq, hd]

end OMA.ABC

end M1

section M2
open Filter Topology
namespace OMA.ABC

noncomputable def Lr (M : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => Lr M x j + M j / (2 * Lr M x j)

theorem Lr_ge {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) {x : ℝ} (hx : 0 < x) (j : ℕ) : x ≤ Lr M x j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have : 0 ≤ M j / (2 * Lr M x j) := div_nonneg (hM j) (by linarith)
    simp only [Lr]; linarith

theorem Lr_cont {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (j : ℕ) : ContinuousOn (fun x => Lr M x j) (Set.Ioi 0) := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    simp only [Lr]
    refine ih.add (continuousOn_const.div (continuousOn_const.mul ih) fun x hx => ?_)
    have := Lr_ge hM (Set.mem_Ioi.1 hx) j
    have h2 : (0:ℝ) < x := hx
    nlinarith

theorem Lr_sum (M : ℕ → ℝ) (x : ℝ) (j : ℕ) : Lr M x j = x + ∑ i ∈ Finset.range j, M i / (2 * Lr M x i) := by
  induction j with
  | zero => simp [Lr]
  | succ j ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; rfl

theorem stage_numbers {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) {S P η : ℝ} (hS : HasSum M S) (hP : 0 < P)
    (hη : ∀ j, M j ≤ η) (hb : η * S ≤ P^2) :
    ∃ (L : ℝ) (c : ℕ → ℝ), 0 < L ∧ (∀ j, 0 ≤ c j) ∧ (∀ j, 2 * c j * (L + ∑ i ∈ Finset.range j, c i) = M j) ∧
      Summable c ∧ Summable (fun j => c j ^ 2) ∧ L^2 + ∑' j, c j ^ 2 = P ∧ ∑' j, c j ^2 ≤ η * S / (2*P) ∧
      (L + ∑' j, c j)^2 = P + S := by
  set a := Real.sqrt (P/2) with ha
  set b := Real.sqrt P with hbd
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a^2 = P/2 := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = P := Real.sq_sqrt hP.le
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  let C : ℝ → ℕ → ℝ := fun x j => M j / (2 * Lr M x j)
  have hL : ∀ x ∈ Set.Icc a b, ∀ j, a ≤ Lr M x j := fun x hx j => hx.1.trans (Lr_ge hM (ha0.trans_le hx.1) j)
  have hC0 : ∀ x ∈ Set.Icc a b, ∀ j, 0 ≤ C x j := fun x hx j => div_nonneg (hM j) (by linarith [hL x hx j])
  have hC1 : ∀ x ∈ Set.Icc a b, ∀ j, C x j ≤ M j / (2*a) := fun x hx j =>
    div_le_div_of_nonneg_left (hM j) (by linarith) (by linarith [hL x hx j])
  have hC2 : ∀ x ∈ Set.Icc a b, ∀ j, C x j ^ 2 ≤ η / (2*P) * M j := by
    intro x hx j
    calc C x j ^2 ≤ (M j / (2*a))^2 := pow_le_pow_left₀ (hC0 x hx j) (hC1 x hx j) 2
      _ = M j * M j / (2*P) := by rw [div_pow, mul_pow, ha2]; ring
      _ ≤ η * M j / (2*P) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right (hη j) (hM j)
      _ = _ := by ring
  have hsumB : Summable fun j => η / (2*P) * M j := hS.summable.mul_left _
  have hsq : ∀ x ∈ Set.Icc a b, Summable fun j => C x j ^ 2 := fun x hx =>
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (hC2 x hx) hsumB
  have htot : ∀ x ∈ Set.Icc a b, ∑' j, C x j ^2 ≤ η * S / (2*P) := by
    intro x hx
    calc _ ≤ ∑' j, η / (2*P) * M j := (hsq x hx).tsum_le_tsum (hC2 x hx) hsumB
      _ = _ := by rw [tsum_mul_left, hS.tsum_eq]; ring
  have hcont : ContinuousOn (fun x => x^2 + ∑' j, C x j ^ 2) (Set.Icc a b) := by
    refine (continuousOn_id.pow 2).add ?_
    refine continuousOn_tsum (u := fun j => η / (2*P) * M j) ?_ hsumB ?_
    · intro j
      refine ContinuousOn.pow (continuousOn_const.div (continuousOn_const.mul ((Lr_cont hM j).mono ?_)) ?_) 2
      · intro x hx; exact ha0.trans_le hx.1
      · intro x hx; have := hL x hx j; exact (show (0:ℝ) < 2 * Lr M x j by linarith).ne'
    · intro j x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hC2 x hx j
  have hmem : P ∈ Set.Icc (a^2 + ∑' j, C a j ^ 2) (b^2 + ∑' j, C b j ^2) := by
    constructor
    · have h1 := htot a ⟨le_rfl, hab⟩
      have h2 : η * S / (2*P) ≤ P/2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      rw [ha2]; linarith
    · have : 0 ≤ ∑' j, C b j ^ 2 := tsum_nonneg fun j => sq_nonneg _
      rw [hb2]; linarith
  obtain ⟨x, hx, hxP⟩ := intermediate_value_Icc hab hcont hmem
  have hx0 : 0 < x := ha0.trans_le hx.1
  have hCs : Summable (C x) := Summable.of_nonneg_of_le (hC0 x hx) (hC1 x hx) (hS.summable.div_const _)
  have hrel : ∀ j, 2 * C x j * (x + ∑ i ∈ Finset.range j, C x i) = M j := by
    intro j
    rw [← Lr_sum M x j]
    have := hL x hx j
    have h0 : Lr M x j ≠ 0 := by linarith
    show 2 * (M j / (2 * Lr M x j)) * Lr M x j = M j
    field_simp
  refine ⟨x, C x, hx0, hC0 x hx, hrel, hCs, hsq x hx, hxP, htot x hx, ?_⟩
  have hfin : ∀ n, (x + ∑ i ∈ Finset.range n, C x i)^2 = x^2 + ∑ i ∈ Finset.range n, C x i ^ 2 + ∑ i ∈ Finset.range n, M i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← hrel n]
      linear_combination ih
  have l1 : Tendsto (fun n => (x + ∑ i ∈ Finset.range n, C x i)^2) atTop (𝓝 ((x + ∑' j, C x j)^2)) :=
    (hCs.hasSum.tendsto_sum_nat.const_add x).pow 2
  have l2 : Tendsto (fun n => x^2 + ∑ i ∈ Finset.range n, C x i ^ 2 + ∑ i ∈ Finset.range n, M i) atTop
      (𝓝 (x^2 + ∑' j, C x j ^2 + S)) :=
    ((hsq x hx).hasSum.tendsto_sum_nat.const_add _).add hS.tendsto_sum_nat
  rw [← hxP]
  exact tendsto_nhds_unique l1 (l2.congr fun n => (hfin n).symm)

end OMA.ABC

end M2

section M3
open MeasureTheory
namespace OMA.ABC

abbrev Pt := (ℕ × ℕ) × (ℕ → ℝ)

section
variable (b : ℕ → ℝ) (lo hi : ℕ × ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ)

noncomputable def vv : ℕ → Pt → ℝ
  | 0, p => max (lo p.1) (min (hi p.1) (p.2 0))
  | n+1, p => max (b (p.1.1+n+1)) (min (b (p.1.1+n)) (p.2 (n+1)))

noncomputable def gg : ℕ → Pt → (ℕ × ℕ) × List ℤ
  | 0, p => (p.1, [])
  | n+1, p => (p.1, (List.range (n+2)).map fun i => ⌊p.2 i / h p.1 (n+1)⌋)

structure Good : Prop where
  anti : Antitone b
  pos : ∀ n, 0 < b n
  lim : Filter.Tendsto b Filter.atTop (nhds 0)
  lo_ge : ∀ a : ℕ × ℕ, b a.1 ≤ lo a
  lo_hi : ∀ a, lo a ≤ hi a
  len : ∀ a : ℕ × ℕ, hi a - lo a ≤ b (a.1+1)
  hpos : ∀ a m, 0 < h a m
  hle : ∀ a : ℕ × ℕ, ∀ m, h a m ≤ b (a.1+m+1)

variable {b lo hi h}

theorem gg_fst (n : ℕ) (p : Pt) : (gg h n p).1 = p.1 := by cases n <;> rfl

theorem gg_eq (n : ℕ) (p q : Pt) : gg h n p = gg h n q ↔
    p.1 = q.1 ∧ (1 ≤ n → ∀ i ≤ n, ⌊p.2 i / h p.1 n⌋ = ⌊q.2 i / h p.1 n⌋) := by
  cases n with
  | zero => simp [gg]
  | succ n =>
    simp only [gg, Prod.mk.injEq, List.map_inj_left, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun _ i hi => ?_⟩
      rw [h2 i (by omega), h1]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      rw [h2 (by omega) i (by omega), h1]

theorem floor_close {x y r : ℝ} (hr : 0 < r) (hf : ⌊x / r⌋ = ⌊y / r⌋) : |x - y| ≤ r := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor hf
  rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at this
  exact this.le

theorem clamp_close (l u x y : ℝ) : |max l (min u x) - max l (min u y)| ≤ |x - y| := by
  have h1 : |max l (min u x) - max l (min u y)| ≤ |min u x - min u y| := by
    have := abs_max_sub_max_le_max l (min u x) l (min u y)
    simpa using this
  have h2 : |min u x - min u y| ≤ |x - y| := by
    have := abs_min_sub_min_le_max u x u y
    simpa using this
  exact h1.trans h2

variable (G : Good b lo hi h)
include G

theorem vv_nonneg (n : ℕ) (p : Pt) : 0 ≤ vv b lo hi n p := by
  cases n with
  | zero => exact le_max_of_le_left ((G.pos _).le.trans (G.lo_ge _))
  | succ n => exact le_max_of_le_left (G.pos _).le

theorem vv_ge (n : ℕ) (p : Pt) : b (p.1.1+n) ≤ vv b lo hi n p := by
  cases n with
  | zero => exact le_max_of_le_left (G.lo_ge _)
  | succ n => exact le_max_left _ _

theorem vv_le (n : ℕ) (p : Pt) : vv b lo hi (n+1) p ≤ b (p.1.1+n) :=
  max_le (G.anti (by omega)) (min_le_left _ _)

theorem vv_anti (n m : ℕ) (p : Pt) (hnm : n ≤ m) : vv b lo hi m p ≤ vv b lo hi n p := by
  rcases hnm.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    exact (vv_le G m p).trans ((G.anti (by omega)).trans (vv_ge G n p))

theorem vv_close (n m : ℕ) (hnm : n ≤ m) (hm : 1 ≤ m) (p q : Pt) (hg : gg h m p = gg h m q) :
    |vv b lo hi n p - vv b lo hi n q| ≤ h p.1 m := by
  obtain ⟨h1, h2⟩ := (gg_eq m p q).1 hg
  have h3 : |p.2 n - q.2 n| ≤ h p.1 m := floor_close (G.hpos _ _) (h2 hm n hnm)
  refine le_trans ?_ h3
  cases n with
  | zero => simp only [vv]; rw [← h1]; exact clamp_close _ _ _ _
  | succ n => simp only [vv]; rw [← h1]; exact clamp_close _ _ _ _

theorem DD_tri (x y z : Pt) : TD (gg h) (vv b lo hi) x z ≤ TD (gg h) (vv b lo hi) x y + TD (gg h) (vv b lo hi) y z := by
  refine TD_tri (vv_nonneg G) (fun n m p => vv_anti G n m p) ?_ ?_ x y z
  · intro x y m n hnm hne heq
    have h1 : x.1 = y.1 := by
      have := heq 0 (by omega)
      simpa [gg] using this
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (vv_ge G m x)
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have hm1 : m = 1 := by omega
      have hn0 : n = 0 := by omega
      subst hm1 hn0
      simp only [vv]
      rw [← h1]
      have hl : ∀ t : ℝ, lo x.1 ≤ max (lo x.1) (min (hi x.1) t) ∧ max (lo x.1) (min (hi x.1) t) ≤ hi x.1 :=
        fun t => ⟨le_max_left _ _, max_le (G.lo_hi _) (min_le_left _ _)⟩
      have := hl (x.2 0); have := hl (y.2 0); have := G.len x.1
      rw [abs_le]; constructor <;> linarith
    · have := vv_close G n (m-1) (by omega) (by omega) x y (heq (m-1) (by omega))
      refine this.trans ((G.hle _ _).trans (le_of_eq ?_))
      congr 1; omega
  · intro x y n heq
    by_contra hne
    have hp : 0 < |vv b lo hi n x - vv b lo hi n y| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := ((G.lim.eventually (gt_mem_nhds hp)).and (Filter.eventually_ge_atTop (n+1))).exists
    have := vv_close G n N (by omega) (by omega) x y (heq N)
    have h2 := G.hle x.1 N
    have h3 : b (x.1.1+N+1) ≤ b N := G.anti (by omega)
    linarith [hN.1]

omit G in
theorem meas_gg (n : ℕ) : MeasurableSet {p : Pt × Pt | gg h n p.1 = gg h n p.2} := by
  have hc : ∀ i : ℕ, Measurable fun p : Pt × Pt => p.1.2 i := fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hd : ∀ i : ℕ, Measurable fun p : Pt × Pt => p.2.2 i := fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hh : ∀ m, Measurable fun p : Pt × Pt => h p.1.1 m := fun m =>
    (measurable_of_countable (fun a : ℕ × ℕ => h a m)).comp (measurable_fst.comp measurable_fst)
  have e : {p : Pt × Pt | gg h n p.1 = gg h n p.2} = {p | p.1.1 = p.2.1} ∩
      (⋂ (_ : 1 ≤ n) (i : ℕ) (_ : i ≤ n), {p | ⌊p.1.2 i / h p.1.1 n⌋ = ⌊p.2.2 i / h p.1.1 n⌋}) := by
    ext p
    simp only [Set.mem_setOf_eq, gg_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  · refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun (Int.measurable_floor.comp ((hc i).div (hh n))) (Int.measurable_floor.comp ((hd i).div (hh n)))

omit G in
theorem meas_vv (n : ℕ) : Measurable (vv b lo hi n) := by
  have hc : ∀ i : ℕ, Measurable fun p : Pt => p.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have hh : ∀ f : ℕ × ℕ → ℝ, Measurable fun p : Pt => f p.1 := fun f => (measurable_of_countable f).comp measurable_fst
  cases n with
  | zero => exact (hh lo).max ((hh hi).min (hc 0))
  | succ n => exact (hh fun a => b (a.1+n+1)).max ((hh fun a => b (a.1+n)).min (hc (n+1)))

omit G in
theorem meas_TD {X ι : Type*} [MeasurableSpace X] {g : ℕ → X → ι} {v : ℕ → X → ℝ}
    (hg : ∀ n, MeasurableSet {p : X × X | g n p.1 = g n p.2}) (hv : ∀ n, Measurable (v n)) :
    Measurable fun p : X × X => TD g v p.1 p.2 := by
  intro s hs
  have e : (fun p : X × X => TD g v p.1 p.2) ⁻¹' s =
      ((⋂ n, {p : X × X | g n p.1 = g n p.2}) ∩ {_p | (0:ℝ) ∈ s}) ∪
      ⋃ n, (({p : X × X | g n p.1 = g n p.2}ᶜ ∩ ⋂ (m : ℕ) (_ : m < n), {p : X × X | g m p.1 = g m p.2}) ∩
        (fun p : X × X => max (v n p.1) (v n p.2)) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · intro hp
      rcases TD_cases (g := g) p.1 p.2 with h1 | ⟨n, h1, h2⟩
      · left; rw [TD_eq h1] at hp; exact ⟨h1, hp⟩
      · right; rw [TD_of h1 h2] at hp; exact ⟨n, ⟨h1, h2⟩, hp⟩
    · rintro (⟨h1, hp⟩ | ⟨n, ⟨h1, h2⟩, hp⟩)
      · rw [TD_eq h1]; exact hp
      · rw [TD_of h1 h2]; exact hp
  rw [e]
  refine ((MeasurableSet.iInter hg).inter (MeasurableSet.const _)).union (MeasurableSet.iUnion fun n => ?_)
  refine MeasurableSet.inter ((hg n).compl.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hg m)) ?_
  exact (((hv n).comp measurable_fst).max ((hv n).comp measurable_snd)) hs

theorem DD_sep : ∃ s : Set Pt, s.Countable ∧ ∀ x, ∀ ε > 0, ∃ y ∈ s, TD (gg h) (vv b lo hi) x y < ε := by
  classical
  let Φ : ℕ → Pt → List ((ℕ × ℕ) × List ℤ) := fun N p => (List.range N).map fun n => gg h n p
  have hc : ∀ N, (Set.range (Φ N)).Countable := fun N => Set.to_countable _
  let pick : (Σ N, Set.range (Φ N)) → Pt := fun r => r.2.2.choose
  refine ⟨Set.range pick, Set.countable_range _, fun x ε hε => ?_⟩
  obtain ⟨N, hN⟩ := (G.lim.eventually (gt_mem_nhds hε)).exists
  let r : Σ N, Set.range (Φ N) := ⟨N+1, ⟨Φ (N+1) x, x, rfl⟩⟩
  have hr : Φ (N+1) (pick r) = Φ (N+1) x := r.2.2.choose_spec
  refine ⟨pick r, ⟨r, rfl⟩, ?_⟩
  have hag : ∀ n < N+1, gg h n x = gg h n (pick r) := by
    intro n hn
    have := List.map_inj_left.1 hr n (List.mem_range.2 hn)
    exact this.symm
  rcases TD_cases (g := gg h) x (pick r) with h1 | ⟨n, h1, h2⟩
  · rw [TD_eq h1]; exact hε
  · rw [TD_of h1 h2]
    have hn : N + 1 ≤ n := by
      by_contra hcon
      exact h1 (hag n (by omega))
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have : ∀ p : Pt, vv b lo hi (n+1) p < ε := fun p =>
      (vv_le G n p).trans_lt ((G.anti (by omega : N ≤ p.1.1+n)).trans_lt hN)
    exact max_lt (this _) (this _)

theorem final_space (μ : Measure Pt) [IsProbabilityMeasure μ] :
    ∃ (S : Type) (_ : MetricSpace S) (_ : CompleteSpace S)
        (_ : TopologicalSpace.SeparableSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
        (ν : Measure S), IsProbabilityMeasure ν ∧
          (ν.prod ν).map (fun q : S × S => dist q.1 q.2) =
            (μ.prod μ).map (fun p : Pt × Pt => TD (gg h) (vv b lo hi) p.1 p.2) :=
  complete_of μ _ TD_self TD_symm (DD_tri G) (meas_TD meas_gg meas_vv) (DD_sep G)
end
end OMA.ABC

end M3

section M4
open MeasureTheory Set
open scoped ENNReal
namespace OMA.ABC

theorem prodE {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [SFinite π] {E : Set (Ω × Ω)} {V : Set Ω}
    (hE : MeasurableSet E) (hV : MeasurableSet V) {m : ℝ≥0∞} (hm : ∀ x, π {y | (x, y) ∈ E} ≤ m) :
    (π.prod π) (E ∩ Prod.fst ⁻¹' V) ≤ m * π V := by
  rw [Measure.prod_apply (hE.inter (measurable_fst hV))]
  calc _ ≤ ∫⁻ x, V.indicator (fun _ => m) x ∂π := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ V
        · rw [indicator_of_mem hx]
          refine (measure_mono ?_).trans (hm x)
          intro y hy; exact hy.1
        · rw [indicator_of_notMem hx]
          have : Prod.mk x ⁻¹' (E ∩ Prod.fst ⁻¹' V) = ∅ := by
            ext y; simp [hx]
          rw [this]; simp
    _ = m * π V := by rw [lintegral_indicator hV, setLIntegral_const]

theorem prodE_symm {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [SFinite π] {E : Set (Ω × Ω)} {V : Set Ω}
    (hE : MeasurableSet E) (hV : MeasurableSet V) {m : ℝ≥0∞} (hm : ∀ y, π {x | (x, y) ∈ E} ≤ m) :
    (π.prod π) (E ∩ Prod.snd ⁻¹' V) ≤ m * π V := by
  rw [Measure.prod_apply_symm (hE.inter (measurable_snd hV))]
  calc _ ≤ ∫⁻ x, V.indicator (fun _ => m) x ∂π := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ V
        · rw [indicator_of_mem hx]
          refine (measure_mono ?_).trans (hm x)
          intro y hy; exact hy.1
        · rw [indicator_of_notMem hx]
          have : (fun y => (y, x)) ⁻¹' (E ∩ Prod.snd ⁻¹' V) = ∅ := by
            ext y; simp [hx]
          rw [this]; simp
    _ = m * π V := by rw [lintegral_indicator hV, setLIntegral_const]

/-- the shell between consecutive levels -/
def J (b : ℕ → ℝ) (i : ℕ) : Set ℝ := Ico (b (i+1)) (b i)

section
variable {b : ℕ → ℝ} {lo hi : ℕ × ℕ → ℝ} {h : ℕ × ℕ → ℕ → ℝ}

theorem J_disj (hb : Antitone b) : Pairwise (Function.onFun Disjoint (J b)) := by
  have key : ∀ i j, i < j → Disjoint (J b i) (J b j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    have : b j ≤ b (i+1) := hb (by omega)
    exact absurd (hx.1) (not_le.2 (hy.2.trans_le this))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key _ _ h1
  · exact (key _ _ h1).symm

theorem J_disj2 (hb : Antitone b) (k : ℕ) : Pairwise (Function.onFun Disjoint fun n => J b (k+n)) := by
  intro i j hij
  have : k + i ≠ k + j := by omega
  exact J_disj hb this

theorem cell_law (θ : Measure ℝ) [IsFiniteMeasure θ] (G : Good b lo hi h) (a : ℕ × ℕ) (ρ : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (ρ n)]
    (hρ : ∀ n, ρ (n+1) = (θ (J b (a.1+n)))⁻¹ • θ.restrict (J b (a.1+n)))
    (hJ : ∀ i, θ (J b i) ≠ 0)
    (hgrid : ∀ m, 1 ≤ m → ∀ z : ℤ, ρ 0 {t | ⌊t / h a m⌋ = z} ≤ θ (J b (a.1+m)) / θ (J b a.1))
    (B : Set ℝ) (hB : MeasurableSet B) :
    (((Measure.infinitePi ρ).prod (Measure.infinitePi ρ)).map
      fun p : (ℕ → ℝ) × (ℕ → ℝ) => TD (gg h) (vv b lo hi) (a, p.1) (a, p.2)) B ≤
      2 / θ (J b a.1) * θ (B ∩ Iio (b a.1)) := by
  set π := Measure.infinitePi ρ with hπ
  have hemb : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => (((a, p.1), (a, p.2)) : Pt × Pt) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hD : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => TD (gg h) (vv b lo hi) (a, p.1) (a, p.2) :=
    (meas_TD (meas_gg (h := h)) (meas_vv (b := b) (lo := lo) (hi := hi))).comp hemb
  rw [Measure.map_apply hD hB]
  let E : ℕ → Set ((ℕ → ℝ) × (ℕ → ℝ)) := fun n => {p | gg h n (a, p.1) = gg h n (a, p.2)}
  have hE : ∀ n, MeasurableSet (E n) := fun n => hemb (meas_gg (h := h) n)
  let V : ℕ → Set (ℕ → ℝ) := fun n => {x | vv b lo hi (n+1) (a, x) ∈ B}
  have hV : ∀ n, MeasurableSet (V n) := fun n =>
    ((meas_vv (b := b) (lo := lo) (hi := hi) (n+1)).comp (measurable_const.prodMk measurable_id)) hB
  let m : ℕ → ℝ≥0∞ := fun n => θ (J b (a.1+n)) / θ (J b a.1)
  have hfin : ∀ i, θ (J b i) ≠ ∞ := fun i => measure_ne_top _ _
  have hmE : ∀ n x, π {y | (x, y) ∈ E n} ≤ m n := by
    intro n x
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine prob_le_one.trans (le_of_eq ?_)
      show 1 = θ (J b (a.1+0)) / θ (J b a.1)
      rw [add_zero, ENNReal.div_self (hJ _) (hfin _)]
    · refine le_trans (measure_mono (t := (fun y : ℕ → ℝ => y 0) ⁻¹' {t | ⌊t / h a n⌋ = ⌊x 0 / h a n⌋}) ?_) ?_
      · intro y hy
        have := ((gg_eq n _ _).1 hy).2 hn 0 (by omega)
        exact this.symm
      · have hms : MeasurableSet {t : ℝ | ⌊t / h a n⌋ = ⌊x 0 / h a n⌋} :=
          measurableSet_eq_fun (Int.measurable_floor.comp (measurable_id.div_const _)) measurable_const
        have := (measurePreserving_eval_infinitePi ρ 0).measure_preimage hms.nullMeasurableSet
        exact this.le.trans (hgrid n hn _)
  have hmE2 : ∀ n y, π {x | (x, y) ∈ E n} ≤ m n := by
    intro n y
    refine le_trans (le_of_eq ?_) (hmE n y)
    congr 1
    ext x
    exact eq_comm
  have hVm : ∀ n, π (V n) ≤ (θ (J b (a.1+n)))⁻¹ * θ (B ∩ J b (a.1+n)) := by
    intro n
    let cl : ℝ → ℝ := fun t => max (b (a.1+n+1)) (min (b (a.1+n)) t)
    have hcl : Measurable cl := measurable_const.max (measurable_const.min measurable_id)
    have e1 : V n = (fun x : ℕ → ℝ => x (n+1)) ⁻¹' (cl ⁻¹' B) := rfl
    rw [e1, (measurePreserving_eval_infinitePi ρ (n+1)).measure_preimage (hcl hB).nullMeasurableSet, hρ n]
    rw [Measure.smul_apply, smul_eq_mul]
    refine mul_le_mul' le_rfl ?_
    rw [Measure.restrict_apply (hcl hB)]
    refine measure_mono ?_
    rintro t ⟨h1, h2⟩
    have : cl t = t := by
      show max (b (a.1+n+1)) (min (b (a.1+n)) t) = t
      rw [min_eq_right h2.2.le, max_eq_right h2.1]
    refine ⟨?_, h2⟩
    have h3 : cl t ∈ B := h1
    rwa [this] at h3
  have hnull : (π.prod π) (⋂ n, E n) = 0 := by
    have h1 : ∀ n, (π.prod π) (⋂ n, E n) ≤ m n := by
      intro n
      calc _ ≤ (π.prod π) (E n ∩ Prod.fst ⁻¹' univ) := measure_mono (by simpa using iInter_subset E n)
        _ ≤ m n * π univ := prodE π (hE n) MeasurableSet.univ (hmE n)
        _ ≤ m n := by rw [measure_univ, mul_one]
    have h2 : ∑' n, θ (J b (a.1+n)) ≠ ∞ := by
      rw [← measure_iUnion (J_disj2 G.anti a.1) fun _ => measurableSet_Ico]
      exact measure_ne_top _ _
    have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2
    have h4 : Filter.Tendsto m Filter.atTop (nhds 0) := by
      have := ENNReal.Tendsto.div_const h3 (b := θ (J b a.1)) (Or.inr (hJ _))
      rwa [ENNReal.zero_div] at this
    exact le_antisymm (ge_of_tendsto' h4 h1) zero_le
  have hsub : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => TD (gg h) (vv b lo hi) (a, p.1) (a, p.2)) ⁻¹' B ⊆
      (⋂ n, E n) ∪ ⋃ n, ((E n ∩ Prod.fst ⁻¹' V n) ∪ (E n ∩ Prod.snd ⁻¹' V n)) := by
    rintro p hp
    rcases TD_cases (g := gg h) (a, p.1) (a, p.2) with h1 | ⟨n, h1, h2⟩
    · left; exact mem_iInter.2 h1
    · right
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact absurd rfl h1
      · obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
        refine mem_iUnion.2 ⟨n, ?_⟩
        have hp2 : TD (gg h) (vv b lo hi) (a, p.1) (a, p.2) ∈ B := hp
        rw [TD_of h1 h2] at hp2
        have hEn : p ∈ E n := h2 n (by omega)
        rcases max_choice (vv b lo hi (n+1) (a, p.1)) (vv b lo hi (n+1) (a, p.2)) with h3 | h3
        · left; rw [h3] at hp2; exact ⟨hEn, hp2⟩
        · right; rw [h3] at hp2; exact ⟨hEn, hp2⟩
  have hterm : ∀ n, m n * π (V n) ≤ θ (B ∩ J b (a.1+n)) / θ (J b a.1) := by
    intro n
    calc m n * π (V n) ≤ m n * ((θ (J b (a.1+n)))⁻¹ * θ (B ∩ J b (a.1+n))) := by gcongr; exact hVm n
      _ = (θ (J b (a.1+n)) * (θ (J b (a.1+n)))⁻¹) * (θ (B ∩ J b (a.1+n)) / θ (J b a.1)) := by
        simp only [m, div_eq_mul_inv]; ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (hJ _) (hfin _), one_mul]
  calc _ ≤ (π.prod π) ((⋂ n, E n) ∪ ⋃ n, ((E n ∩ Prod.fst ⁻¹' V n) ∪ (E n ∩ Prod.snd ⁻¹' V n))) := measure_mono hsub
    _ ≤ (π.prod π) (⋂ n, E n) + ∑' n, (π.prod π) ((E n ∩ Prod.fst ⁻¹' V n) ∪ (E n ∩ Prod.snd ⁻¹' V n)) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ 0 + ∑' n, 2 / θ (J b a.1) * θ (B ∩ J b (a.1+n)) := by
      rw [hnull]
      gcongr with n
      calc _ ≤ m n * π (V n) + m n * π (V n) := (measure_union_le _ _).trans
            (add_le_add (prodE π (hE n) (hV n) (hmE n)) (prodE_symm π (hE n) (hV n) (hmE2 n)))
        _ ≤ θ (B ∩ J b (a.1+n)) / θ (J b a.1) + θ (B ∩ J b (a.1+n)) / θ (J b a.1) := add_le_add (hterm n) (hterm n)
        _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = 2 / θ (J b a.1) * θ (⋃ n, B ∩ J b (a.1+n)) := by
      rw [zero_add, ENNReal.tsum_mul_left, measure_iUnion]
      · intro i j hij
        exact (J_disj2 G.anti a.1 hij).mono inter_subset_right inter_subset_right
      · exact fun n => hB.inter measurableSet_Ico
    _ ≤ _ := by
      gcongr
      refine iUnion_subset fun n => ?_
      rintro t ⟨h1, h2⟩
      exact ⟨h1, h2.2.trans_le (G.anti (by omega))⟩
end
end OMA.ABC

end M4

section M5
open MeasureTheory Set
open scoped ENNReal
namespace OMA.ABC

noncomputable def loF (b w : ℕ → ℝ) (a : ℕ × ℕ) : ℝ := b a.1 + a.2 * w a.1
noncomputable def hiF (b w : ℕ → ℝ) (a : ℕ × ℕ) : ℝ := b a.1 + a.2 * w a.1 + w a.1

def Top (b : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => univ
  | k+1 => Iio (b k)

theorem meas_Top (b : ℕ → ℝ) (k : ℕ) : MeasurableSet (Top b k) := by
  cases k
  · exact MeasurableSet.univ
  · exact measurableSet_Iio

/-- window of the cell, cut at the top of its stage -/
def Win (b w : ℕ → ℝ) (a : ℕ × ℕ) : Set ℝ := Ico (loF b w a) (hiF b w a) ∩ Top b a.1

theorem meas_Win (b w : ℕ → ℝ) (a : ℕ × ℕ) : MeasurableSet (Win b w a) := measurableSet_Ico.inter (meas_Top _ _)

structure Setup (θ : Measure ℝ) (b w η : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) : Prop where
  good : Good b (loF b w) (hiF b w) h
  wpos : ∀ k, 0 < w k
  hJ : ∀ i, θ (J b i) ≠ 0
  hnn : θ (Iic 0) = 0
  hη : ∀ k, 0 < η k
  mass : ∀ a, θ (Win b w a) ≤ ENNReal.ofReal (η a.1)
  eta1 : ∀ k, η k ≤ (θ (Iio (b k))).toReal ^ 2 / 4
  eta2 : ∀ k, η k / (θ (Iio (b k))).toReal * (2 / (θ (J b k)).toReal) ≤ (1/2 : ℝ)^(k+2)
  grid1 : ∀ a m z, θ (Win b w a) ≠ 0 →
    θ {t | ⌊t / h a m⌋ = z} ≤ θ (J b (a.1+m)) / θ (J b a.1) * (θ (Win b w a) / 2)
  grid2 : ∀ a m, ENNReal.ofReal (h a m / w a.1) ≤ θ (J b (a.1+m)) / θ (J b a.1)

theorem small_sets (f : ℝ → ℝ≥0∞) (hf : ∫⁻ x, f x = 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Set ℝ, MeasurableSet s → volume s ≤ ENNReal.ofReal δ → (volume.withDensity f) s ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := volume) (f := f) (by rw [hf]; simp) hε
  obtain ⟨δ', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  have h3 : 0 < (δ' : ℝ) := by
    have : (0:ℝ≥0∞) < δ' := h1
    exact_mod_cast this
  refine ⟨δ', h3, fun s hs hv => ?_⟩
  rw [withDensity_apply _ hs]
  refine (h s (hv.trans_lt ?_)).le
  rwa [ENNReal.ofReal_coe_nnreal]

theorem floor_set {h : ℝ} (hh : 0 < h) (z : ℤ) : {t : ℝ | ⌊t / h⌋ = z} = Ico (z * h) (z * h + h) := by
  ext t
  rw [mem_setOf_eq, Int.floor_eq_iff, mem_Ico, le_div_iff₀ hh, div_lt_iff₀ hh, add_mul, one_mul]

theorem exists_b (θ : Measure ℝ) [IsFiniteMeasure θ] (hpos : ∀ ε > 0, 0 < θ (Ioo 0 ε)) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ (∀ k, b (k+1) ≤ b k / 2) ∧ ∀ k, θ (J b k) ≠ 0 := by
  have step : ∀ x : {x : ℝ // 0 < x}, ∃ y : {x : ℝ // 0 < x}, y.1 ≤ x.1 / 2 ∧ θ (Ico y.1 x.1) ≠ 0 := by
    rintro ⟨x, hx⟩
    by_contra hcon
    push Not at hcon
    have h1 : ∀ n : ℕ, θ (Ico (x / 2 / (n+1)) x) = 0 := by
      intro n
      have hn : (0:ℝ) < n + 1 := by positivity
      refine hcon ⟨x / 2 / (n+1), by positivity⟩ ?_
      show x / 2 / (n+1) ≤ x / 2
      exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have h2 : Ioo 0 x ⊆ ⋃ n : ℕ, Ico (x / 2 / (n+1)) x := by
      rintro t ⟨h3, h4⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (x / 2 / t)
      refine mem_iUnion.2 ⟨n, ?_, h4⟩
      have hn1 : (0:ℝ) < n + 1 := by positivity
      rw [div_le_iff₀ hn1]
      rw [div_lt_iff₀ h3] at hn
      nlinarith
    have h5 : θ (Ioo 0 x) = 0 := measure_mono_null h2 (measure_iUnion_null h1)
    exact (hpos x hx).ne' h5
  choose F hF1 hF2 using step
  let B : ℕ → {x : ℝ // 0 < x} := fun n => Nat.rec ⟨1, one_pos⟩ (fun _ x => F x) n
  exact ⟨fun n => (B n).1, fun k => (B k).2, fun k => hF1 (B k), fun k => hF2 (B k)⟩

theorem exists_setup (f : ℝ → ℝ≥0∞) (hf : ∫⁻ x, f x = 1) (h0 : (volume.withDensity f) (Iic 0) = 0)
    (hpos : ∀ ε > 0, 0 < (volume.withDensity f) (Ioo 0 ε)) :
    ∃ b w η h, Setup (volume.withDensity f) b w η h := by
  set θ := volume.withDensity f with hθ
  haveI : IsProbabilityMeasure θ := ⟨by rw [hθ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf]⟩
  obtain ⟨b, hb0, hb1, hbJ⟩ := exists_b θ hpos
  have hanti : Antitone b := antitone_nat_of_succ_le fun k => (hb1 k).trans (by linarith [hb0 k])
  have hlim : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have h1 : ∀ k, b k ≤ b 0 * (1/2)^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; linarith [hb1 k]
    refine squeeze_zero (fun k => (hb0 k).le) h1 ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (b 0)
    simpa using this
  have hJr : ∀ k, 0 < (θ (J b k)).toReal := fun k => ENNReal.toReal_pos (hbJ k) (measure_ne_top _ _)
  have hq : ∀ k, 0 < (θ (Iio (b k))).toReal := by
    intro k
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h
    exact hbJ k (measure_mono_null (fun t ht => ht.2) h)
  let η : ℕ → ℝ := fun k => min ((θ (Iio (b k))).toReal ^ 2 / 4)
    ((1/2 : ℝ)^(k+2) * ((θ (Iio (b k))).toReal * (θ (J b k)).toReal / 2))
  have hη : ∀ k, 0 < η k := fun k => lt_min (by have := hq k; positivity)
    (by have := hq k; have := hJr k; positivity)
  have hw : ∀ k, ∃ w : ℝ, 0 < w ∧ w ≤ b (k+1) ∧ ∀ x, θ (Ico x (x + w)) ≤ ENNReal.ofReal (η k) := by
    intro k
    obtain ⟨δ, hδ, hs⟩ := small_sets f hf (ε := ENNReal.ofReal (η k)) (by simpa using hη k)
    refine ⟨min δ (b (k+1)), lt_min hδ (hb0 _), min_le_right _ _, fun x => hs _ measurableSet_Ico ?_⟩
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_le_ofReal (by simp)
  choose w hw0 hw1 hw2 using hw
  have hr0 : ∀ i j, θ (J b i) / θ (J b j) ≠ 0 := fun i j =>
    (ENNReal.div_pos (hbJ i) (measure_ne_top _ _)).ne'
  have hh : ∀ (a : ℕ × ℕ) (m : ℕ), ∃ h : ℝ, 0 < h ∧ h ≤ b (a.1+m+1) ∧
      (∀ z : ℤ, θ (Win b w a) ≠ 0 → θ {t | ⌊t / h⌋ = z} ≤ θ (J b (a.1+m)) / θ (J b a.1) * (θ (Win b w a) / 2)) ∧
      ENNReal.ofReal (h / w a.1) ≤ θ (J b (a.1+m)) / θ (J b a.1) := by
    intro a m
    set r := θ (J b (a.1+m)) / θ (J b a.1) with hr
    have hrt : r ≠ ∞ := (ENNReal.div_lt_top (measure_ne_top _ _) (hbJ _)).ne
    have hrr : 0 < r.toReal := ENNReal.toReal_pos (hr0 _ _) hrt
    obtain ⟨δ, hδ, hs⟩ : ∃ δ : ℝ, 0 < δ ∧ (θ (Win b w a) ≠ 0 → ∀ s : Set ℝ, MeasurableSet s → volume s ≤ ENNReal.ofReal δ →
        θ s ≤ r * (θ (Win b w a) / 2)) := by
      by_cases hz : θ (Win b w a) = 0
      · exact ⟨1, one_pos, fun h => absurd hz h⟩
      · obtain ⟨δ, hδ, hs⟩ := small_sets f hf (ε := r * (θ (Win b w a) / 2)) (by
          refine mul_ne_zero (hr0 _ _) ?_
          exact (ENNReal.div_pos hz (by simp)).ne')
        exact ⟨δ, hδ, fun _ => hs⟩
    have hpos' : 0 < min (min δ (b (a.1+m+1))) (r.toReal * w a.1) :=
      lt_min (lt_min hδ (hb0 _)) (mul_pos hrr (hw0 _))
    refine ⟨_, hpos', (min_le_left _ _).trans (min_le_right _ _), fun z hz => ?_, ?_⟩
    · rw [floor_set hpos']
      refine hs hz _ measurableSet_Ico ?_
      rw [Real.volume_Ico]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_sub_cancel_left]
      exact le_trans (min_le_left (min δ (b (a.1+m+1))) (r.toReal * w a.1)) (min_le_left _ _)
    · refine le_trans (ENNReal.ofReal_le_ofReal (?_ : _ ≤ r.toReal)) (ENNReal.ofReal_toReal hrt).le
      rw [div_le_iff₀ (hw0 a.1)]
      exact min_le_right (min δ (b (a.1+m+1))) (r.toReal * w a.1)
  choose h hh0 hh1 hh2 hh3 using hh
  refine ⟨b, w, η, h, ?_⟩
  refine
    { good := ⟨hanti, hb0, hlim, ?_, ?_, ?_, hh0, hh1⟩
      wpos := hw0
      hJ := hbJ
      hnn := h0
      hη := hη
      mass := ?_
      eta1 := fun k => min_le_left _ _
      eta2 := ?_
      grid1 := fun a m z hz => hh2 a m z hz
      grid2 := hh3 }
  · intro a
    have : 0 ≤ (a.2:ℝ) * w a.1 := mul_nonneg (Nat.cast_nonneg _) (hw0 _).le
    simp only [loF]; linarith
  · intro a; simp only [loF, hiF]; linarith [hw0 a.1]
  · intro a; simp only [loF, hiF]; linarith [hw1 a.1]
  · intro a
    refine (measure_mono (inter_subset_left)).trans ?_
    exact hw2 a.1 (loF b w a)
  · intro k
    have h1 := hq k
    have h2 := hJr k
    have h3 : η k ≤ (1/2 : ℝ)^(k+2) * ((θ (Iio (b k))).toReal * (θ (J b k)).toReal / 2) := min_le_right _ _
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith

end OMA.ABC

end M5

section M6
open MeasureTheory Set
open scoped ENNReal
namespace OMA.ABC

open Classical in
noncomputable def fixP (μ : Measure ℝ) : Measure ℝ := if IsProbabilityMeasure μ then μ else Measure.dirac 0

instance (μ : Measure ℝ) : IsProbabilityMeasure (fixP μ) := by
  unfold fixP
  split_ifs with h
  · exact h
  · infer_instance

theorem fixP_eq {μ : Measure ℝ} (h : IsProbabilityMeasure μ) : fixP μ = μ := if_pos h

open Classical in
noncomputable def lamR (θ : Measure ℝ) (b w : ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) : Measure ℝ :=
  if θ (Win b w a) = 0 then (ENNReal.ofReal (w a.1))⁻¹ • volume.restrict (Ico (loF b w a) (hiF b w a))
  else ((θ - U) (Win b w a))⁻¹ • (θ - U).restrict (Win b w a)

noncomputable def rho (θ : Measure ℝ) (b w : ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) : ℕ → Measure ℝ
  | 0 => fixP (lamR θ b w U a)
  | n+1 => fixP ((θ (J b (a.1+n)))⁻¹ • θ.restrict (J b (a.1+n)))

instance (θ : Measure ℝ) (b w : ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) (n : ℕ) :
    IsProbabilityMeasure (rho θ b w U a n) := by
  cases n <;> (simp only [rho]; infer_instance)

noncomputable def pim (θ : Measure ℝ) (b w : ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (rho θ b w U a)

instance (θ : Measure ℝ) (b w : ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) : IsProbabilityMeasure (pim θ b w U a) := by
  unfold pim; infer_instance

noncomputable def DDa (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (a : ℕ × ℕ) (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  TD (gg h) (vv b (loF b w) (hiF b w)) (a, p.1) (a, p.2)

theorem meas_DDa (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (a : ℕ × ℕ) : Measurable (DDa b w h a) :=
  (meas_TD (meas_gg (h := h)) (meas_vv (b := b) (lo := loF b w) (hi := hiF b w))).comp
    ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

noncomputable def kap (θ : Measure ℝ) (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) : Measure ℝ :=
  ((pim θ b w U a).prod (pim θ b w U a)).map (DDa b w h a)

instance (θ : Measure ℝ) (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (U : Measure ℝ) (a : ℕ × ℕ) :
    IsProbabilityMeasure (kap θ b w h U a) := Measure.isProbabilityMeasure_map (meas_DDa b w h a).aemeasurable

section
variable {θ : Measure ℝ} [IsProbabilityMeasure θ] {b w η : ℕ → ℝ} {h : ℕ × ℕ → ℕ → ℝ} (T : Setup θ b w η h)
  {U : Measure ℝ} (hU : U ≤ (2:ℝ≥0∞)⁻¹ • θ)

include hU in
theorem U_le : U ≤ θ := by
  refine hU.trans ?_
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  calc (2:ℝ≥0∞)⁻¹ * θ s ≤ 1 * θ s := by gcongr; simp
    _ = θ s := one_mul _

include hU in
theorem U_fin : IsFiniteMeasure U := ⟨(U_le hU univ).trans_lt (measure_lt_top θ univ)⟩

include hU in
theorem sub_add' (s : Set ℝ) : (θ - U) s + U s = θ s := by
  haveI := U_fin hU
  have := Measure.sub_add_cancel_of_le (U_le hU)
  conv_rhs => rw [← this]
  rfl

include hU in
theorem half_le (s : Set ℝ) : θ s / 2 ≤ (θ - U) s := by
  have h1 := sub_add' hU s
  have h2 : U s ≤ θ s / 2 := by
    have := hU s
    rw [Measure.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  have h3 : θ s / 2 + θ s / 2 ≤ (θ - U) s + θ s / 2 := by
    calc θ s / 2 + θ s / 2 = (θ - U) s + U s := by rw [ENNReal.add_halves, h1]
      _ ≤ _ := by gcongr
  have hf : θ s / 2 ≠ ∞ := (ENNReal.div_lt_top (measure_ne_top _ _) (by simp)).ne
  exact (ENNReal.add_le_add_iff_right hf).1 h3

instance : IsFiniteMeasure (θ - U) := ⟨(Measure.sub_le univ).trans_lt (measure_lt_top θ univ)⟩

theorem rho_succ (T : Setup θ b w η h) (U : Measure ℝ) (a : ℕ × ℕ) (n : ℕ) :
    rho θ b w U a (n+1) = (θ (J b (a.1+n)))⁻¹ • θ.restrict (J b (a.1+n)) := by
  simp only [rho]
  refine fixP_eq ⟨?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (T.hJ _) (measure_ne_top _ _)]

theorem Ico_len (T : Setup θ b w η h) (a : ℕ × ℕ) : volume (Ico (loF b w a) (hiF b w a)) = ENNReal.ofReal (w a.1) := by
  rw [Real.volume_Ico]; congr 1; simp [loF, hiF]

include hU in
theorem sub_Win_ne (a : ℕ × ℕ) (hz : θ (Win b w a) ≠ 0) : (θ - U) (Win b w a) ≠ 0 := by
  intro h0
  have := half_le hU (Win b w a)
  rw [h0, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at this
  rcases this with h1 | h1
  · exact hz h1
  · simp at h1

include T hU in
theorem lamR_prob (a : ℕ × ℕ) : IsProbabilityMeasure (lamR θ b w U a) := by
  unfold lamR
  split_ifs with hz
  · refine ⟨?_⟩
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Ico_len T,
      ENNReal.inv_mul_cancel (by simpa using T.wpos _) (by simp)]
  · refine ⟨?_⟩
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (sub_Win_ne hU a hz) (measure_ne_top _ _)]

include T hU in
theorem rho_zero (a : ℕ × ℕ) : rho θ b w U a 0 = lamR θ b w U a := fixP_eq (lamR_prob T hU a)

include T hU in
theorem lam_grid (a : ℕ × ℕ) (m : ℕ) (z : ℤ) : lamR θ b w U a {t | ⌊t / h a m⌋ = z} ≤ θ (J b (a.1+m)) / θ (J b a.1) := by
  have hms : MeasurableSet {t : ℝ | ⌊t / h a m⌋ = z} :=
    measurableSet_eq_fun (Int.measurable_floor.comp (measurable_id.div_const _)) measurable_const
  unfold lamR
  split_ifs with hz
  · rw [Measure.smul_apply, smul_eq_mul]
    refine le_trans ?_ (T.grid2 a m)
    rw [ENNReal.ofReal_div_of_pos (T.wpos _), div_eq_mul_inv, mul_comm]
    gcongr
    refine (Measure.restrict_apply_le _ _).trans ?_
    rw [floor_set (T.good.hpos _ _), Real.volume_Ico, add_sub_cancel_left]
  · rw [Measure.smul_apply, smul_eq_mul]
    have h1 := T.grid1 a m z hz
    have h2 := sub_Win_ne hU a hz
    have h3 : (θ - U) (Win b w a) ≠ ∞ := measure_ne_top _ _
    calc _ ≤ ((θ - U) (Win b w a))⁻¹ * θ {t | ⌊t / h a m⌋ = z} := by
          refine mul_le_mul' le_rfl ?_
          exact (Measure.restrict_apply_le _ _).trans (Measure.sub_le _)
      _ ≤ ((θ - U) (Win b w a))⁻¹ * (θ (J b (a.1+m)) / θ (J b a.1) * (θ - U) (Win b w a)) := by
          gcongr
          exact h1.trans (by gcongr; exact half_le hU _)
      _ = _ := by
          rw [mul_comm (θ (J b (a.1+m)) / θ (J b a.1)), ← mul_assoc, ENNReal.inv_mul_cancel h2 h3, one_mul]

include T hU in
theorem lam_Ico (a : ℕ × ℕ) : lamR θ b w U a (Ico (loF b w a) (hiF b w a))ᶜ = 0 := by
  unfold lamR
  split_ifs with hz
  · rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self]; simp
  · rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ico.compl]
    have : (Ico (loF b w a) (hiF b w a))ᶜ ∩ Win b w a = ∅ := by
      ext t; simp only [Win, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]; tauto
    rw [this]; simp

theorem lam_Win (a : ℕ × ℕ) (hz : θ (Win b w a) ≠ 0) : lamR θ b w U a (Win b w a)ᶜ = 0 := by
  unfold lamR
  rw [if_neg hz, Measure.smul_apply, Measure.restrict_apply (meas_Win _ _ _).compl, compl_inter_self]; simp

include hU in
theorem lam_scale (a : ℕ × ℕ) : (θ - U) (Win b w a) • lamR θ b w U a = (θ - U).restrict (Win b w a) := by
  unfold lamR
  split_ifs with hz
  · have : (θ - U) (Win b w a) = 0 := le_antisymm ((Measure.sub_le _).trans hz.le) zero_le
    rw [this, zero_smul, Measure.restrict_zero_set this]
  · rw [smul_smul, ENNReal.mul_inv_cancel (sub_Win_ne hU a hz) (measure_ne_top _ _), one_smul]

include T hU in
theorem kap_le (a : ℕ × ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    kap θ b w h U a B ≤ 2 / θ (J b a.1) * θ (B ∩ Iio (b a.1)) := by
  refine cell_law θ T.good a (rho θ b w U a) (rho_succ T U a) T.hJ ?_ B hB
  intro m _ z
  rw [rho_zero T hU]
  exact lam_grid T hU a m z

include T in
theorem Win_disj (k : ℕ) : Pairwise (Function.onFun Disjoint fun j => Win b w (k, j)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (Win b w (k, i)) (Win b w (k, j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩
    simp only [hiF, loF] at h1 h2
    have : ((i:ℝ) + 1) ≤ j := by exact_mod_cast hij
    nlinarith [T.wpos k]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key _ _ h1
  · exact (key _ _ h1).symm

include T in
theorem Win_union (k : ℕ) : ⋃ j, Win b w (k, j) = Ici (b k) ∩ Top b k := by
  ext t
  simp only [mem_iUnion, Win, mem_inter_iff, mem_Ico, mem_Ici]
  have hw := T.wpos k
  constructor
  · rintro ⟨j, ⟨h1, _⟩, h3⟩
    refine ⟨?_, h3⟩
    simp only [loF] at h1
    have : 0 ≤ (j:ℝ) * w k := by positivity
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : 0 ≤ (t - b k) / w k := div_nonneg (by linarith) hw.le
    refine ⟨⌊(t - b k) / w k⌋₊, ⟨?_, ?_⟩, h2⟩
    · have := Nat.floor_le h3
      rw [le_div_iff₀ hw] at this
      simp only [loF]; linarith
    · have := Nat.lt_floor_add_one ((t - b k) / w k)
      rw [div_lt_iff₀ hw] at this
      simp only [hiF]; linarith

include T in
theorem Top_split (k : ℕ) : Top b k = Iio (b k) ∪ (Ici (b k) ∩ Top b k) := by
  ext t
  simp only [mem_union, mem_Iio, mem_inter_iff, mem_Ici]
  constructor
  · intro ht
    rcases lt_or_ge t (b k) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, ht⟩
  · rintro (h1 | h1)
    · cases k with
      | zero => trivial
      | succ k => exact lt_of_lt_of_le h1 (T.good.anti (Nat.le_succ k))
    · exact h1.2

noncomputable def VV (θ : Measure ℝ) (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (U : Measure ℝ) (k : ℕ) (c : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (c j ^ 2) • kap θ b w h U (k, j)

structure Stage (θ : Measure ℝ) (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (k : ℕ) (U : Measure ℝ) (L : ℝ) (c : ℕ → ℝ) : Prop where
  Lpos : 0 < L
  cnn : ∀ j, 0 ≤ c j
  csum : Summable c
  rel : ∀ j, ENNReal.ofReal (2 * c j * (L + ∑ i ∈ Finset.range j, c i)) • lamR θ b w U (k, j) = (θ - U).restrict (Win b w (k, j))
  cwin : ∀ j, c j ≠ 0 → θ (Win b w (k, j)) ≠ 0
  tot : (L + ∑' j, c j)^2 = ((θ - U) (Top b k)).toReal
  low : L^2 + ∑' j, c j ^2 = ((θ - U) (Iio (b k))).toReal
  Vle : VV θ b w h U k c ≤ (2:ℝ≥0∞)⁻¹ ^ (k+2) • θ
  Vsupp : VV θ b w h U k c (Ici (b k)) = 0
  Vtot : VV θ b w h U k c univ = ENNReal.ofReal (∑' j, c j ^ 2)

include T hU in
theorem stage_exists (k : ℕ) : ∃ L c, Stage θ b w h k U L c := by
  set m := θ - U with hm
  have hWn : ∀ j, m (Win b w (k, j)) ≠ ∞ := fun j => measure_ne_top _ _
  let M : ℕ → ℝ := fun j => (m (Win b w (k, j))).toReal
  have hM0 : ∀ j, 0 ≤ M j := fun j => ENNReal.toReal_nonneg
  set S := (m (Ici (b k) ∩ Top b k)).toReal with hS
  set P := (m (Iio (b k))).toReal with hP
  have hMS : HasSum M S := by
    have h1 : m (Ici (b k) ∩ Top b k) = ∑' j, m (Win b w (k, j)) := by
      rw [← Win_union T k, measure_iUnion (Win_disj T k) fun j => meas_Win _ _ _]
    rw [hS, h1, ENNReal.tsum_toReal_eq hWn]
    exact ENNReal.hasSum_toReal (by rw [← h1]; exact measure_ne_top _ _)
  have hq : 0 < (θ (Iio (b k))).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    exact T.hJ k (measure_mono_null (fun t ht => ht.2) h0)
  set q := (θ (Iio (b k))).toReal with hqd
  have hPq : q / 2 ≤ P := by
    have h1 := ENNReal.toReal_mono (measure_ne_top m _) (half_le hU (Iio (b k)))
    rw [ENNReal.toReal_div] at h1
    simpa using h1
  have hP0 : 0 < P := by linarith
  have hS1 : S ≤ 1 := by
    have : m (Ici (b k) ∩ Top b k) ≤ 1 := (Measure.sub_le _).trans prob_le_one
    have := ENNReal.toReal_mono (by simp) this
    simpa using this
  have hMη : ∀ j, M j ≤ η k := by
    intro j
    have h1 : m (Win b w (k, j)) ≤ ENNReal.ofReal (η k) := (Measure.sub_le _).trans (T.mass (k, j))
    have := ENNReal.toReal_mono (by simp) h1
    rwa [ENNReal.toReal_ofReal (T.hη k).le] at this
  have hηk := T.hη k
  have hb : η k * S ≤ P^2 := by
    have h1 := T.eta1 k
    have h2 : q^2/4 ≤ P^2 := by nlinarith
    nlinarith
  obtain ⟨L, c, hL, hc0, hrel, hcs, hc2, hlow, hc2le, htot⟩ := stage_numbers hM0 hMS hP0 hMη hb
  have hc2q : ∑' j, c j ^2 ≤ η k / q := by
    refine hc2le.trans ?_
    rw [div_le_div_iff₀ (by linarith) hq]
    have h5 : S * q ≤ 2 * P := by nlinarith
    calc η k * S * q = η k * (S * q) := by ring
      _ ≤ η k * (2 * P) := mul_le_mul_of_nonneg_left h5 hηk.le
  have hJ0 : 0 < (θ (J b k)).toReal := ENNReal.toReal_pos (T.hJ k) (measure_ne_top _ _)
  have hV1 : ∀ B, MeasurableSet B → VV θ b w h U k c B ≤ ENNReal.ofReal (∑' j, c j ^2) * (2 / θ (J b k) * θ (B ∩ Iio (b k))) := by
    intro B hB
    unfold VV
    rw [Measure.sum_apply _ hB, ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hc2, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact kap_le T hU (k, j) B hB
  have hconst : ENNReal.ofReal (∑' j, c j ^2) * (2 / θ (J b k)) ≤ (2:ℝ≥0∞)⁻¹ ^ (k+2) := by
    have e1 : 2 / θ (J b k) = ENNReal.ofReal (2 / (θ (J b k)).toReal) := by
      rw [ENNReal.ofReal_div_of_pos hJ0, ENNReal.ofReal_toReal (measure_ne_top _ _)]; simp
    have e2 : (2:ℝ≥0∞)⁻¹ ^ (k+2) = ENNReal.ofReal ((1/2 : ℝ)^(k+2)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [e1, e2, ← ENNReal.ofReal_mul (tsum_nonneg fun j => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (T.eta2 k))
    gcongr
  refine ⟨L, c, hL, hc0, hcs, ?_, ?_, ?_, hlow, ?_, ?_, ?_⟩
  · intro j
    rw [hrel j, ENNReal.ofReal_toReal (hWn j)]
    exact lam_scale hU (k, j)
  · intro j hcj hz
    apply hcj
    have h1 : M j = 0 := by
      have : m (Win b w (k, j)) = 0 := le_antisymm ((Measure.sub_le _).trans hz.le) zero_le
      show (m (Win b w (k, j))).toReal = 0
      rw [this]; rfl
    have h2 := hrel j
    rw [h1] at h2
    have h3 : 0 ≤ ∑ i ∈ Finset.range j, c i := Finset.sum_nonneg fun i _ => hc0 i
    rcases mul_eq_zero.1 h2 with h4 | h4
    · linarith
    · linarith
  · rw [htot]
    have h1 : m (Top b k) = m (Iio (b k)) + m (Ici (b k) ∩ Top b k) := by
      conv_lhs => rw [Top_split T k]
      refine measure_union ?_ (measurableSet_Ici.inter (meas_Top _ _))
      rw [Set.disjoint_left]
      intro t h1 h2
      exact absurd (mem_Ici.1 h2.1) (not_le.2 (mem_Iio.1 h1))
    rw [h1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · refine Measure.le_iff.2 fun B hB => ?_
    refine (hV1 B hB).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc]
    gcongr
    exact inter_subset_left
  · refine le_antisymm ((hV1 _ measurableSet_Ici).trans (le_of_eq ?_)) zero_le
    have : Ici (b k) ∩ Iio (b k) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_empty_iff_false, iff_false]; intro h1; linarith [h1.1, h1.2]
    rw [this]; simp
  · unfold VV
    rw [Measure.sum_apply _ MeasurableSet.univ, ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hc2]
    refine tsum_congr fun j => ?_
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

end
end OMA.ABC

end M6

section M7
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace OMA.ABC

theorem tsum_split (f : ℕ → ℝ≥0∞) (k : ℕ) : ∑' i, f i = ∑ i ∈ Finset.range k, f i + ∑' i, f (i + k) := by
  symm
  exact Summable.sum_add_tsum_nat_add' (f := f) (k := k) ENNReal.summable

noncomputable def ee (k : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range k, (2:ℝ≥0∞)⁻¹ ^ (i+2)

theorem ee_add (k : ℕ) : ee k + (2:ℝ≥0∞)⁻¹ ^ (k+1) = (2:ℝ≥0∞)⁻¹ := by
  induction k with
  | zero => simp [ee]
  | succ k ih =>
    have h : (2:ℝ≥0∞)⁻¹ ^ (k+2) + (2:ℝ≥0∞)⁻¹ ^ (k+2) = (2:ℝ≥0∞)⁻¹ ^ (k+1) := by
      rw [pow_succ _ (k+1), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    calc ee (k+1) + (2:ℝ≥0∞)⁻¹ ^ (k+1+1) = ee k + ((2:ℝ≥0∞)⁻¹ ^ (k+2) + (2:ℝ≥0∞)⁻¹ ^ (k+2)) := by
          rw [ee, Finset.sum_range_succ, add_assoc]; rfl
      _ = _ := by rw [h, ih]

theorem ee_le (k : ℕ) : ee k ≤ (2:ℝ≥0∞)⁻¹ := (le_add_right le_rfl).trans (ee_add k).le

theorem smul_mono {θ : Measure ℝ} {x y : ℝ≥0∞} (h : x ≤ y) : x • θ ≤ y • θ := by
  intro s
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr

section
variable {θ : Measure ℝ} [IsProbabilityMeasure θ] {b w η : ℕ → ℝ} {h : ℕ × ℕ → ℕ → ℝ} (T : Setup θ b w η h)
include T

theorem recursion : ∃ (U : ℕ → Measure ℝ) (L : ℕ → ℝ) (c : ℕ → ℕ → ℝ), U 0 = 0 ∧
    ∀ k, Stage θ b w h k (U k) (L k) (c k) ∧ U (k+1) = U k + VV θ b w h (U k) k (c k) ∧ U k ≤ (2:ℝ≥0∞)⁻¹ • θ := by
  have ex : ∀ k (U : {U : Measure ℝ // U ≤ ee k • θ}), ∃ p : ℝ × (ℕ → ℝ), Stage θ b w h k U.1 p.1 p.2 := by
    rintro k ⟨U, hU⟩
    obtain ⟨L, c, hs⟩ := stage_exists T (hU.trans (smul_mono (ee_le k))) k
    exact ⟨(L, c), hs⟩
  choose p hp using ex
  have nx : ∀ k (U : {U : Measure ℝ // U ≤ ee k • θ}), U.1 + VV θ b w h U.1 k (p k U).2 ≤ ee (k+1) • θ := by
    intro k U
    have : ee (k+1) • θ = ee k • θ + (2:ℝ≥0∞)⁻¹ ^ (k+2) • θ := by
      rw [← add_smul, ee, Finset.sum_range_succ]; rfl
    rw [this]
    exact add_le_add U.2 (hp k U).Vle
  let F : (k : ℕ) → {U : Measure ℝ // U ≤ ee k • θ} := fun k =>
    Nat.rec ⟨0, Measure.zero_le _⟩ (fun k U => ⟨_, nx k U⟩) k
  exact ⟨fun k => (F k).1, fun k => (p k (F k)).1, fun k => (p k (F k)).2, rfl, fun k =>
    ⟨hp k (F k), rfl, (F k).2.trans (smul_mono (ee_le k))⟩⟩

structure Run (θ : Measure ℝ) (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (U : ℕ → Measure ℝ) (L : ℕ → ℝ) (c : ℕ → ℕ → ℝ) : Prop where
  U0 : U 0 = 0
  st : ∀ k, Stage θ b w h k (U k) (L k) (c k)
  Us : ∀ k, U (k+1) = U k + VV θ b w h (U k) k (c k)
  Ule : ∀ k, U k ≤ (2:ℝ≥0∞)⁻¹ • θ

variable {U : ℕ → Measure ℝ} {L : ℕ → ℝ} {c : ℕ → ℕ → ℝ} (R : Run θ b w h U L c)
include R

omit T in
theorem tot0 : L 0 + ∑' j, c 0 j = 1 := by
  have h1 := (R.st 0).tot
  rw [R.U0] at h1
  have : (θ - 0 : Measure ℝ) = θ := by simp
  rw [this] at h1
  simp only [Top, measure_univ, ENNReal.toReal_one] at h1
  have h2 := (R.st 0).Lpos
  have h3 : 0 ≤ ∑' j, c 0 j := tsum_nonneg (R.st 0).cnn
  nlinarith

omit T in
theorem totS (k : ℕ) : L (k+1) + ∑' j, c (k+1) j = L k := by
  have h1 := (R.st (k+1)).tot
  have h2 := (R.st k).low
  have hL := (R.st k).Lpos
  have hL2 := (R.st (k+1)).Lpos
  have h3 : 0 ≤ ∑' j, c (k+1) j := tsum_nonneg (R.st (k+1)).cnn
  have hc2 : 0 ≤ ∑' j, c k j ^ 2 := tsum_nonneg fun j => sq_nonneg _
  simp only [Top] at h1
  have e1 := sub_add' (R.Ule (k+1)) (Iio (b k))
  have e2 := sub_add' (R.Ule k) (Iio (b k))
  set V := VV θ b w h (U k) k (c k) with hV
  have hVf : V (Iio (b k)) = ENNReal.ofReal (∑' j, c k j ^ 2) := by
    rw [← (R.st k).Vtot]
    have : (univ : Set ℝ) = Iio (b k) ∪ Ici (b k) := by rw [Iio_union_Ici]
    rw [this, measure_union (Set.disjoint_left.2 fun t h1 h2 => absurd (mem_Ici.1 h2) (not_le.2 (mem_Iio.1 h1))) measurableSet_Ici,
      (R.st k).Vsupp, add_zero]
  rw [R.Us k, Measure.add_apply, hVf] at e1
  haveI := U_fin (R.Ule k)
  have f1 : U k (Iio (b k)) ≠ ∞ := measure_ne_top _ _
  have e3 := congrArg ENNReal.toReal (e1.trans e2.symm)
  rw [← R.Us k] at e3
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by simp [f1]), ENNReal.toReal_add f1 (by simp),
    ENNReal.toReal_add (measure_ne_top _ _) f1, ENNReal.toReal_ofReal hc2, ← h1, ← h2] at e3
  have e4 : (L (k+1) + ∑' j, c (k+1) j)^2 = (L k)^2 := by linarith
  nlinarith

theorem L_lim : Tendsto L atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => θ (Iio (b k))) atTop (𝓝 (θ (⋂ k, Iio (b k)))) :=
    tendsto_measure_iInter_atTop (fun k => measurableSet_Iio.nullMeasurableSet)
      (fun i j hij => Iio_subset_Iio (T.good.anti hij)) ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ k, Iio (b k) ⊆ Iic 0 := by
    intro t ht
    refine ge_of_tendsto' T.good.lim fun k => (mem_Iio.1 (mem_iInter.1 ht k)).le
  rw [measure_mono_null h2 T.hnn] at h1
  have h3 := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp h1
  have h4 : Tendsto (fun k => L k ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) h3
    have e1 := (R.st k).low
    have e2 : 0 ≤ ∑' j, c k j ^ 2 := tsum_nonneg fun j => sq_nonneg _
    have e3 := ENNReal.toReal_mono (measure_ne_top θ _) (Measure.sub_le (μ := θ) (ν := U k) (Iio (b k)))
    show L k ^ 2 ≤ (θ (Iio (b k))).toReal
    linarith
  have h5 := h4.sqrt
  rw [Real.sqrt_zero] at h5
  exact h5.congr fun k => Real.sqrt_sq (R.st k).Lpos.le

theorem tail_sum (k : ℕ) : ∑' i, ∑' j, ENNReal.ofReal (c (i + (k+1)) j) = ENNReal.ofReal (L k) := by
  have e1 : ∀ i, ∑' j, ENNReal.ofReal (c (i + (k+1)) j) = ENNReal.ofReal (L (i+k) - L (i+k+1)) := by
    intro i
    rw [← ENNReal.ofReal_tsum_of_nonneg (R.st _).cnn (R.st _).csum]
    congr 1
    have := totS R (i+k)
    have e : i + (k+1) = i + k + 1 := by ring
    rw [e]; linarith
  simp_rw [e1]
  have hnn : ∀ i, 0 ≤ L (i+k) - L (i+k+1) := by
    intro i
    have := totS R (i+k)
    have h3 : 0 ≤ ∑' j, c (i+k+1) j := tsum_nonneg (R.st _).cnn
    linarith
  have hs : HasSum (fun i => L (i+k) - L (i+k+1)) (L k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hp : ∀ n, ∑ i ∈ Finset.range n, (L (i+k) - L (i+k+1)) = L k - L (n+k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; rw [show n + 1 + k = n + k + 1 by ring]; ring
    simp_rw [hp]
    have := ((L_lim T R).comp (tendsto_add_atTop_nat k)).const_sub (L k)
    simpa using this
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq]

theorem full_sum : ∑' a : ℕ × ℕ, ENNReal.ofReal (c a.1 a.2) = 1 := by
  rw [ENNReal.tsum_prod (f := fun k j => ENNReal.ofReal (c k j)), tsum_split _ 1, Finset.sum_range_one]
  have h1 := tail_sum T R 0
  simp only [zero_add] at h1
  rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (R.st _).cnn (R.st _).csum, ← ENNReal.ofReal_add (tsum_nonneg (R.st 0).cnn) (R.st 0).Lpos.le,
    add_comm, tot0 R, ENNReal.ofReal_one]

/-- `a` lies above `a'` -/
def Above (a a' : ℕ × ℕ) : Prop := a.1 < a'.1 ∨ (a.1 = a'.1 ∧ a'.2 < a.2)

open Classical in
theorem low_sum (a : ℕ × ℕ) : ∑' a' : ℕ × ℕ, (if Above a a' then ENNReal.ofReal (c a'.1 a'.2) else 0) =
    ENNReal.ofReal (L a.1 + ∑ i ∈ Finset.range a.2, c a.1 i) := by
  obtain ⟨k, j⟩ := a
  let φ : ℕ → ℕ → ℝ≥0∞ := fun k' j' => if Above (k, j) (k', j') then ENNReal.ofReal (c k' j') else 0
  have e0 : ∑' a' : ℕ × ℕ, (if Above (k, j) a' then ENNReal.ofReal (c a'.1 a'.2) else 0) = ∑' k', ∑' j', φ k' j' :=
    ENNReal.tsum_prod (f := φ)
  have hlt : ∀ k' < k, ∑' j', φ k' j' = 0 := by
    intro k' hk
    refine ENNReal.tsum_eq_zero.2 fun j' => if_neg ?_
    rintro (h1 | h1)
    · exact absurd h1 (by show ¬ k < k'; omega)
    · have : k = k' := h1.1
      omega
  have hgt : ∀ k', k < k' → ∀ j', φ k' j' = ENNReal.ofReal (c k' j') := by
    intro k' hk j'
    exact if_pos (Or.inl hk)
  have heq : ∑' j', φ k j' = ENNReal.ofReal (∑ i ∈ Finset.range j, c k i) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (R.st k).cnn i, tsum_eq_sum (s := Finset.range j)]
    · refine Finset.sum_congr rfl fun i hi => if_pos (Or.inr ⟨rfl, Finset.mem_range.1 hi⟩)
    · intro i hi
      refine if_neg ?_
      rw [Finset.mem_range] at hi
      rintro (h1 | h1)
      · exact lt_irrefl k h1
      · exact hi h1.2
  have htail : ∑' i, ∑' j', φ (i + (k+1)) j' = ENNReal.ofReal (L k) := by
    rw [← tail_sum T R k]
    exact tsum_congr fun i => tsum_congr fun j' => hgt _ (by omega) _
  have hsplit := tsum_split (fun k' => ∑' j', φ k' j') (k+1)
  rw [e0, hsplit, htail, Finset.sum_range_succ, Finset.sum_eq_zero fun k' hk => hlt k' (Finset.mem_range.1 hk), zero_add, heq,
    add_comm, ENNReal.ofReal_add (R.st k).Lpos.le (Finset.sum_nonneg fun i _ => (R.st k).cnn i)]
end
end OMA.ABC

end M7

section M8
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace OMA.ABC

section
variable {θ : Measure ℝ} [IsProbabilityMeasure θ] {b w η : ℕ → ℝ} {h : ℕ × ℕ → ℕ → ℝ}
  {U : ℕ → Measure ℝ} {L : ℕ → ℝ} {c : ℕ → ℕ → ℝ}

noncomputable def cc (c : ℕ → ℕ → ℝ) (a : ℕ × ℕ) : ℝ≥0∞ := ENNReal.ofReal (c a.1 a.2)

noncomputable def pi' (θ : Measure ℝ) (b w : ℕ → ℝ) (U : ℕ → Measure ℝ) (a : ℕ × ℕ) : Measure (ℕ → ℝ) := pim θ b w (U a.1) a

instance (a : ℕ × ℕ) : IsProbabilityMeasure (pi' θ b w U a) := by unfold pi'; infer_instance

noncomputable def nu (θ : Measure ℝ) (b w : ℕ → ℝ) (U : ℕ → Measure ℝ) (c : ℕ → ℕ → ℝ) (a : ℕ × ℕ) : Measure Pt :=
  cc c a • (pi' θ b w U a).map (Prod.mk a)

theorem meas_mk (a : ℕ × ℕ) : Measurable (Prod.mk a : (ℕ → ℝ) → Pt) := measurable_prodMk_left

instance (a : ℕ × ℕ) : IsProbabilityMeasure ((pi' θ b w U a).map (Prod.mk a : (ℕ → ℝ) → Pt)) :=
  Measure.isProbabilityMeasure_map (meas_mk a).aemeasurable

instance (a : ℕ × ℕ) : IsFiniteMeasure (nu θ b w U c a) := by
  refine ⟨?_⟩
  unfold nu
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

noncomputable def mu (θ : Measure ℝ) (b w : ℕ → ℝ) (U : ℕ → Measure ℝ) (c : ℕ → ℕ → ℝ) : Measure Pt :=
  Measure.sum (nu θ b w U c)

noncomputable def DD (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (p : Pt × Pt) : ℝ := TD (gg h) (vv b (loF b w) (hiF b w)) p.1 p.2

theorem meas_DD (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) : Measurable (DD b w h) :=
  meas_TD (meas_gg (h := h)) (meas_vv (b := b) (lo := loF b w) (hi := hiF b w))

/-- law of the distance between a point of the cell `a` and a point of the cell `d`, evaluated on `B` -/
noncomputable def NN (θ : Measure ℝ) (b w : ℕ → ℝ) (h : ℕ × ℕ → ℕ → ℝ) (U : ℕ → Measure ℝ) (B : Set ℝ) (a d : ℕ × ℕ) : ℝ≥0∞ :=
  ((pi' θ b w U a).prod (pi' θ b w U d)) {q | DD b w h ((a, q.1), (d, q.2)) ∈ B}

theorem law_sum (B : Set ℝ) (hB : MeasurableSet B) :
    (((mu θ b w U c).prod (mu θ b w U c)).map (DD b w h)) B = ∑' p : (ℕ × ℕ) × (ℕ × ℕ), cc c p.1 * cc c p.2 * NN θ b w h U B p.1 p.2 := by
  rw [Measure.map_apply (meas_DD b w h) hB]
  unfold mu
  rw [Measure.prod_sum, Measure.sum_apply _ (meas_DD b w h hB)]
  refine tsum_congr fun p => ?_
  unfold nu
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_prod_map _ _ (meas_mk _) (meas_mk _),
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply ((meas_mk _).prodMap (meas_mk _)) (meas_DD b w h hB), mul_assoc]
  rfl

theorem NN_symm (B : Set ℝ) (hB : MeasurableSet B) (a d : ℕ × ℕ) : NN θ b w h U B a d = NN θ b w h U B d a := by
  have hm : ∀ a d : ℕ × ℕ, MeasurableSet {q : (ℕ → ℝ) × (ℕ → ℝ) | DD b w h ((a, q.1), (d, q.2)) ∈ B} := fun a d =>
    ((meas_DD b w h).comp ((meas_mk a).prodMap (meas_mk d))) hB
  unfold NN
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap (hm a d)]
  congr 1
  ext q
  simp only [mem_preimage, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap, DD]
  rw [TD_symm]

theorem NN_diag (B : Set ℝ) (hB : MeasurableSet B) (a : ℕ × ℕ) : NN θ b w h U B a a = kap θ b w h (U a.1) a B := by
  unfold kap
  rw [Measure.map_apply (meas_DDa b w h a) hB]
  rfl

variable (T : Setup θ b w η h) (R : Run θ b w h U L c)
include T R

theorem win_ae (a : ℕ × ℕ) (hc : c a.1 a.2 ≠ 0) : ∀ᵐ x ∂(pi' θ b w U a), x 0 ∈ Win b w a := by
  have hz : θ (Win b w a) ≠ 0 := (R.st a.1).cwin a.2 hc
  have h1 := lam_Win (b := b) (w := w) (U := U a.1) a hz
  rw [← rho_zero T (R.Ule a.1) a] at h1
  have h2 := (measurePreserving_eval_infinitePi (rho θ b w (U a.1) a) 0).measure_preimage (meas_Win b w a).compl.nullMeasurableSet
  rw [h1] at h2
  exact h2

theorem NN_above (B : Set ℝ) (hB : MeasurableSet B) (a d : ℕ × ℕ) (hab : Above a d) (ha : c a.1 a.2 ≠ 0) (hd : c d.1 d.2 ≠ 0) :
    NN θ b w h U B a d = lamR θ b w (U a.1) a B := by
  have h1 := win_ae T R a ha
  have h2 := win_ae T R d hd
  have hne : a ≠ d := by
    rintro rfl
    rcases hab with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  have e1 : ∀ᵐ q ∂((pi' θ b w U a).prod (pi' θ b w U d)), DD b w h ((a, q.1), (d, q.2)) = q.1 0 := by
    have h1p : ∀ᵐ q ∂((pi' θ b w U a).prod (pi' θ b w U d)), q.1 0 ∈ Win b w a :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have h2p : ∀ᵐ q ∂((pi' θ b w U a).prod (pi' θ b w U d)), q.2 0 ∈ Win b w d :=
      Measure.quasiMeasurePreserving_snd.ae h2
    filter_upwards [h1p, h2p] with q hq1 hq2
    have v1 : ∀ (a : ℕ × ℕ) (x : ℕ → ℝ), x 0 ∈ Win b w a → vv b (loF b w) (hiF b w) 0 (a, x) = x 0 := by
      intro a x hx
      have h3 := (mem_Ico.1 hx.1)
      show max (loF b w a) (min (hiF b w a) (x 0)) = x 0
      rw [min_eq_right h3.2.le, max_eq_right h3.1]
    have hle : q.2 0 ≤ q.1 0 := by
      have hx := mem_Ico.1 hq1.1
      have hy := mem_Ico.1 hq2.1
      rcases hab with hlt | ⟨heq, hlt⟩
      · have hT := hq2.2
        obtain ⟨n, hn⟩ : ∃ n, d.1 = n + 1 := ⟨d.1 - 1, by omega⟩
        rw [hn] at hT
        have h4 : q.2 0 < b n := hT
        have h5 : b n ≤ b a.1 := T.good.anti (by omega)
        have h6 := T.good.lo_ge a
        linarith [hx.1]
      · have h7 : hiF b w d ≤ loF b w a := by
          simp only [hiF, loF]
          rw [heq]
          have : ((d.2:ℝ) + 1) ≤ a.2 := by exact_mod_cast hlt
          nlinarith [T.wpos d.1]
        linarith [hx.1, hy.2]
    show TD _ _ _ _ = _
    rw [TD_of (n := 0) (by simpa [gg] using hne) (by intro m hm; omega), v1 a _ hq1, v1 d _ hq2, max_eq_left hle]
  have e2 : {q : (ℕ → ℝ) × (ℕ → ℝ) | DD b w h ((a, q.1), (d, q.2)) ∈ B} =ᵐ[(pi' θ b w U a).prod (pi' θ b w U d)]
      Prod.fst ⁻¹' ((fun x : ℕ → ℝ => x 0) ⁻¹' B) := by
    filter_upwards [e1] with q hq
    refine propext ?_
    show DD b w h ((a, q.1), (d, q.2)) ∈ B ↔ q.1 0 ∈ B
    rw [hq]
  unfold NN
  rw [measure_congr e2]
  have hm : MeasurableSet ((fun x : ℕ → ℝ => x 0) ⁻¹' B) := (measurable_pi_apply 0) hB
  rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have e4 := (measurePreserving_eval_infinitePi (rho θ b w (U a.1) a) 0).measure_preimage hB.nullMeasurableSet
  rw [← rho_zero T (R.Ule a.1) a]
  exact e4

theorem cross (a : ℕ × ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    2 * (cc c a * ENNReal.ofReal (L a.1 + ∑ i ∈ Finset.range a.2, c a.1 i) * lamR θ b w (U a.1) a B) =
      (θ - U a.1) (B ∩ Win b w a) := by
  have h1 := (R.st a.1).rel a.2
  have h2 := congrArg (fun m : Measure ℝ => m B) h1
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [Measure.restrict_apply hB] at h2
  have e : ((a.1, a.2) : ℕ × ℕ) = a := rfl
  rw [e] at h2
  rw [← h2, cc, ← mul_assoc, ← mul_assoc, mul_assoc 2 (c a.1 a.2)]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul ((R.st a.1).cnn a.2), ENNReal.ofReal_ofNat, mul_assoc 2]

theorem total_law (B : Set ℝ) (hB : MeasurableSet B) :
    (((mu θ b w U c).prod (mu θ b w U c)).map (DD b w h)) B =
      ∑' k, VV θ b w h (U k) k (c k) B + ∑' k, (θ - U k) (B ∩ (Ici (b k) ∩ Top b k)) := by
  classical
  rw [law_sum B hB]
  let Dg : (ℕ × ℕ) → (ℕ × ℕ) → ℝ≥0∞ := fun a d => if a = d then cc c a * cc c a * kap θ b w h (U a.1) a B else 0
  let Gg : (ℕ × ℕ) → (ℕ × ℕ) → ℝ≥0∞ := fun a d => cc c a * lamR θ b w (U a.1) a B * (if Above a d then cc c d else 0)
  have hF : ∀ a d, cc c a * cc c d * NN θ b w h U B a d = Dg a d + (Gg a d + Gg d a) := by
    intro a d
    by_cases hca : c a.1 a.2 = 0
    · simp [Dg, Gg, cc, hca]
    by_cases hcd : c d.1 d.2 = 0
    · have : Dg a d = 0 := by
        simp only [Dg]
        split_ifs with h
        · subst h; exact absurd hcd hca
        · rfl
      rw [this]
      simp [Gg, cc, hcd]
    by_cases had : a = d
    · subst had
      have : ¬ Above a a := by
        rintro (h | h)
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h.2
      simp only [Dg, Gg, if_true, if_neg this, mul_zero, add_zero]
      rw [NN_diag B hB]
    · by_cases hab : Above a d
      · have hba : ¬ Above d a := by
          rintro (h | h) <;> rcases hab with h' | h' <;> omega
        simp only [Dg, Gg, if_neg had, if_pos hab, if_neg hba, mul_zero, add_zero, zero_add]
        rw [NN_above T R B hB a d hab hca hcd]; ring
      · have hba : Above d a := by
          rcases lt_trichotomy a.1 d.1 with h | h | h
          · exact absurd (Or.inl h) hab
          · rcases lt_trichotomy a.2 d.2 with h' | h' | h'
            · exact Or.inr ⟨h.symm, h'⟩
            · exact absurd (Prod.ext h h') had
            · exact absurd (Or.inr ⟨h, h'⟩) hab
          · exact Or.inl h
        simp only [Dg, Gg, if_neg had, if_neg hab, if_pos hba, mul_zero, zero_add]
        rw [NN_symm B hB, NN_above T R B hB d a hba hcd hca]; ring
  have e1 : ∑' p : (ℕ × ℕ) × (ℕ × ℕ), cc c p.1 * cc c p.2 * NN θ b w h U B p.1 p.2 =
      ∑' a, ∑' d, Dg a d + (∑' a, ∑' d, Gg a d + ∑' a, ∑' d, Gg d a) := by
    rw [ENNReal.tsum_prod (f := fun a d => cc c a * cc c d * NN θ b w h U B a d)]
    simp_rw [hF, ENNReal.tsum_add]
  have e2 : ∑' a, ∑' d, Gg d a = ∑' a, ∑' d, Gg a d := ENNReal.tsum_comm
  have e3 : ∀ a, ∑' d, Dg a d = cc c a * cc c a * kap θ b w h (U a.1) a B := by
    intro a
    rw [tsum_eq_single a]
    · simp [Dg]
    · intro d hd; simp [Dg, hd.symm]
  have e4 : ∀ a, ∑' d, Gg a d = cc c a * ENNReal.ofReal (L a.1 + ∑ i ∈ Finset.range a.2, c a.1 i) * lamR θ b w (U a.1) a B := by
    intro a
    have hl := low_sum T R a
    have hl' : ∑' d : ℕ × ℕ, (if Above a d then cc c d else 0) = ENNReal.ofReal (L a.1 + ∑ i ∈ Finset.range a.2, c a.1 i) := by
      rw [← hl]
      refine tsum_congr fun d => ?_
      by_cases hd : Above a d
      · rw [if_pos hd, if_pos hd]; rfl
      · rw [if_neg hd, if_neg hd]
    simp only [Gg]
    rw [ENNReal.tsum_mul_left, hl']; ring
  have e5 : ∑' a, ∑' d, Gg a d + ∑' a, ∑' d, Gg a d = ∑' a : ℕ × ℕ, (θ - U a.1) (B ∩ Win b w a) := by
    rw [← two_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [e4, cross T R a B hB]
  have e6 : ∑' a : ℕ × ℕ, (θ - U a.1) (B ∩ Win b w a) = ∑' k, (θ - U k) (B ∩ (Ici (b k) ∩ Top b k)) := by
    rw [ENNReal.tsum_prod (f := fun k j => (θ - U k) (B ∩ Win b w (k, j)))]
    refine tsum_congr fun k => ?_
    rw [← Win_union T k, inter_iUnion, measure_iUnion]
    · intro i j hij
      exact (Win_disj T k hij).mono inter_subset_right inter_subset_right
    · exact fun j => hB.inter (meas_Win _ _ _)
  have e7 : ∑' a, ∑' d, Dg a d = ∑' k, VV θ b w h (U k) k (c k) B := by
    simp_rw [e3]
    rw [ENNReal.tsum_prod (f := fun k j => cc c (k, j) * cc c (k, j) * kap θ b w h (U k) (k, j) B)]
    refine tsum_congr fun k => ?_
    unfold VV
    rw [Measure.sum_apply _ hB]
    refine tsum_congr fun j => ?_
    rw [Measure.smul_apply, smul_eq_mul, cc, ← ENNReal.ofReal_mul ((R.st k).cnn j), pow_two]
  rw [e1, e2, e5, e6, e7]

theorem Reg_sum (ν : Measure ℝ) (hν : ν (Iic 0) = 0) (B : Set ℝ) (hB : MeasurableSet B) :
    ν B = ∑' k, ν (B ∩ (Ici (b k) ∩ Top b k)) := by
  have hreg : ∀ k, MeasurableSet (Ici (b k) ∩ Top b k) := fun k => measurableSet_Ici.inter (meas_Top _ _)
  have hdis : ∀ i j, i < j → Disjoint (Ici (b i) ∩ Top b i) (Ici (b j) ∩ Top b j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro t ⟨h1, _⟩ ⟨_, h2⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have h3 : t < b n := h2
    have h4 : b n ≤ b i := T.good.anti (by omega)
    have h5 : b i ≤ t := h1
    linarith
  rw [← measure_iUnion]
  · refine le_antisymm ?_ (measure_mono (iUnion_subset fun k => inter_subset_left))
    have hsub : B ⊆ (⋃ k, B ∩ (Ici (b k) ∩ Top b k)) ∪ Iic 0 := by
      intro t ht
      rcases le_or_gt t 0 with h0 | h0
      · exact Or.inr h0
      · left
        classical
        have hex : ∃ k, b k ≤ t := by
          obtain ⟨k, hk⟩ := (T.good.lim.eventually (gt_mem_nhds h0)).exists
          exact ⟨k, hk.le⟩
        refine mem_iUnion.2 ⟨Nat.find hex, ht, Nat.find_spec hex, ?_⟩
        rcases hn : Nat.find hex with _ | n
        · trivial
        · have := Nat.find_min hex (m := n) (by omega)
          show t < b n
          exact not_le.1 this
    calc ν B ≤ ν ((⋃ k, B ∩ (Ici (b k) ∩ Top b k)) ∪ Iic 0) := measure_mono hsub
      _ ≤ ν (⋃ k, B ∩ (Ici (b k) ∩ Top b k)) + ν (Iic 0) := measure_union_le _ _
      _ = _ := by rw [hν, add_zero]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (hdis _ _ h1).mono inter_subset_right inter_subset_right
    · exact (hdis _ _ h1).symm.mono inter_subset_right inter_subset_right
  · exact fun k => hB.inter (hreg k)

theorem law_eq : ((mu θ b w U c).prod (mu θ b w U c)).map (DD b w h) = θ := by
  classical
  ext B hB
  rw [total_law T R B hB, Reg_sum T R θ T.hnn B hB]
  let V : ℕ → Measure ℝ := fun k => VV θ b w h (U k) k (c k)
  have hU : ∀ k (X : Set ℝ), U k X = ∑ i ∈ Finset.range k, V i X := by
    intro k X
    induction k with
    | zero => rw [R.U0]; simp
    | succ k ih => rw [R.Us k, Measure.add_apply, ih, Finset.sum_range_succ]
  have hV0 : ∀ i, V i (Iic 0) = 0 := by
    intro i
    have := (R.st i).Vle (Iic 0)
    rw [Measure.smul_apply, T.hnn, smul_zero] at this
    exact le_antisymm this zero_le
  have hVr : ∀ i k, ¬ i < k → V i (B ∩ (Ici (b k) ∩ Top b k)) = 0 := by
    intro i k hik
    refine measure_mono_null ?_ (R.st i).Vsupp
    rintro t ⟨_, h1, _⟩
    exact le_trans (T.good.anti (by omega : k ≤ i)) h1
  have e1 : ∑' i, V i B = ∑' k, U k (B ∩ (Ici (b k) ∩ Top b k)) := by
    calc ∑' i, V i B = ∑' i, ∑' k, V i (B ∩ (Ici (b k) ∩ Top b k)) := tsum_congr fun i => Reg_sum T R (V i) (hV0 i) B hB
      _ = ∑' k, ∑' i, V i (B ∩ (Ici (b k) ∩ Top b k)) := ENNReal.tsum_comm
      _ = _ := by
        refine tsum_congr fun k => ?_
        rw [hU, tsum_eq_sum (s := Finset.range k)]
        intro i hi
        exact hVr i k (by simpa using hi)
  show ∑' i, V i B + _ = _
  rw [e1, ← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  rw [add_comm]
  exact sub_add' (R.Ule k) _

theorem mu_prob : IsProbabilityMeasure (mu θ b w U c) := by
  refine ⟨?_⟩
  unfold mu
  rw [Measure.sum_apply _ MeasurableSet.univ, ← full_sum T R]
  refine tsum_congr fun a => ?_
  unfold nu
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; rfl
end

theorem main_thm (f : ℝ → ENNReal) (h0 : ∀ x < 0, f x = 0) (hf : ∫⁻ x, f x = 1)
    (hpos : ∀ ε > 0, 0 < ∫⁻ x in Set.Ico (0 : ℝ) ε, f x) :
      ∃ (S : Type) (_ : MetricSpace S) (_ : CompleteSpace S)
        (_ : TopologicalSpace.SeparableSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
        (μ : Measure S), IsProbabilityMeasure μ ∧
          (μ.prod μ).map (fun q : S × S => dist q.1 q.2) = volume.withDensity f := by
  have hneg : (volume.withDensity f) (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_congr Iio_ae_eq_Iic.symm]
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) fun x hx => h0 x hx]
    simp
  have hp : ∀ ε > 0, 0 < (volume.withDensity f) (Ioo 0 ε) := by
    intro ε hε
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ico]
    exact hpos ε hε
  haveI : IsProbabilityMeasure (volume.withDensity f) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf]⟩
  obtain ⟨b, w, η, h, T⟩ := exists_setup f hf hneg hp
  obtain ⟨U, L, c, hU0, hR⟩ := recursion T
  have R : Run (volume.withDensity f) b w h U L c := ⟨hU0, fun k => (hR k).1, fun k => (hR k).2.1, fun k => (hR k).2.2⟩
  haveI := mu_prob T R
  obtain ⟨S, i1, i2, i3, i4, i5, ν, hν, hlaw⟩ := final_space T.good (mu (volume.withDensity f) b w U c)
  refine ⟨S, i1, i2, i3, i4, i5, ν, hν, hlaw.trans ?_⟩
  exact law_eq T R

end OMA.ABC

end M8

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_10926.main := by
  intro f _ h0 hf hpos
  exact OMA.ABC.main_thm f h0 hf hpos
