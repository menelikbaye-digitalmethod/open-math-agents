import OMAStatements.S_mo_447823
import Mathlib

namespace OMA.P447823

open Cardinal Filter Topology Classical BoundedContinuousFunction

/-- Nodes (natural numbers) and branches (binary sequences), with the discrete topology. -/
inductive P : Type
  | nd : ℕ → P
  | br : (ℕ → Bool) → P

instance : TopologicalSpace P := ⊥
instance : DiscreteTopology P := ⟨rfl⟩

/-- The space of bounded real functions on `P` with the supremum norm. It is introduced as a
separate type carrying only the normed space structure, so that all algebraic structure on it and
on its subspaces is derived from that one. -/
def E : Type := P →ᵇ ℝ

noncomputable instance : NormedAddCommGroup E := inferInstanceAs (NormedAddCommGroup (P →ᵇ ℝ))
noncomputable instance : NormedSpace ℝ E := inferInstanceAs (NormedSpace ℝ (P →ᵇ ℝ))
instance : CompleteSpace E := inferInstanceAs (CompleteSpace (P →ᵇ ℝ))
instance : FunLike E P ℝ := inferInstanceAs (FunLike (P →ᵇ ℝ) P ℝ)

lemma E_add_apply (x y : E) (p : P) : (x + y) p = x p + y p := rfl
lemma E_sub_apply (x y : E) (p : P) : (x - y) p = x p - y p := rfl
lemma E_smul_apply (c : ℝ) (x : E) (p : P) : (c • x) p = c * x p := rfl
lemma E_zero_apply (p : P) : (0 : E) p = 0 := rfl
lemma E_norm_le (x : E) {C : ℝ} (C0 : 0 ≤ C) : ‖x‖ ≤ C ↔ ∀ p, |x p| ≤ C :=
  BoundedContinuousFunction.norm_le (f := (x : P →ᵇ ℝ)) C0
lemma E_abs_le_norm (x : E) (p : P) : |x p| ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (x : P →ᵇ ℝ) p
lemma E_dist_le (x y : E) (p : P) : dist (x p) (y p) ≤ dist x y :=
  BoundedContinuousFunction.dist_coe_le_dist (f := (x : P →ᵇ ℝ)) (g := (y : P →ᵇ ℝ)) p

/-- Evaluation at a point as a continuous functional on `E`. -/
noncomputable def evE (p : P) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x p
      map_add' := fun x y => E_add_apply x y p
      map_smul' := fun c x => E_smul_apply c x p } 1
    (fun x => by rw [one_mul]; exact E_abs_le_norm x p)

lemma evE_apply (p : P) (x : E) : evE p x = x p := rfl

/-- The node coding the initial segment of length `n` of the branch `b`. -/
noncomputable def code (b : ℕ → Bool) (n : ℕ) : ℕ := Encodable.encode ((List.range n).map b)

lemma code_eq {b b' : ℕ → Bool} {n m : ℕ} (h : code b n = code b' m) :
    n = m ∧ ∀ i < n, b i = b' i := by
  have h1 : (List.range n).map b = (List.range m).map b' := Encodable.encode_injective h
  have h2 : n = m := by simpa using congrArg List.length h1
  subst h2
  refine ⟨rfl, fun i hi => ?_⟩
  exact (List.map_inj_left.1 h1) i (List.mem_range.2 hi)

lemma code_inj (b : ℕ → Bool) : Function.Injective (code b) := fun _ _ h => (code_eq h).1

/-- Indicator of a set of points as a bounded function. -/
noncomputable def ind (A : Set P) : E :=
  (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun p => if p ∈ A then (1 : ℝ) else 0) 1
    (fun p => by by_cases hp : p ∈ A <;> simp [hp]) : P →ᵇ ℝ)

lemma ind_apply (A : Set P) (p : P) : ind A p = if p ∈ A then 1 else 0 := rfl

/-- Indicator of a single node. -/
noncomputable def g (t : ℕ) : E := ind {P.nd t}

/-- Indicator of a branch together with its nodes. -/
noncomputable def h (b : ℕ → Bool) : E := ind (insert (P.br b) (P.nd '' Set.range (code b)))

lemma g_inl (t t' : ℕ) : g t (P.nd t') = if t' = t then 1 else 0 := by
  rw [g, ind_apply]; simp

lemma g_inr (t : ℕ) (b : ℕ → Bool) : g t (P.br b) = 0 := by
  rw [g, ind_apply]; simp

lemma h_inl (b : ℕ → Bool) (t : ℕ) : h b (P.nd t) = if ∃ n, code b n = t then 1 else 0 := by
  rw [h, ind_apply]; simp

lemma h_inr (b b' : ℕ → Bool) : h b (P.br b') = if b' = b then 1 else 0 := by
  rw [h, ind_apply]; simp

/-- The Johnson-Lindenstrauss space. -/
noncomputable def X : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range g ∪ Set.range h)).topologicalClosure

lemma g_mem (t : ℕ) : g t ∈ X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨t, rfl⟩))

lemma h_mem (b : ℕ → Bool) : h b ∈ X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨b, rfl⟩))

instance : CompleteSpace X :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Functions converging along the branch `b` to their value at `b`. -/
noncomputable def Y (b : ℕ → Bool) : Submodule ℝ E where
  carrier := {x | Tendsto (fun n => x (P.nd (code b n))) atTop (𝓝 (x (P.br b)))}
  add_mem' := by
    intro x y hx hy
    show Tendsto (fun n => (x + y) (P.nd (code b n))) atTop (𝓝 ((x + y) (P.br b)))
    simp only [E_add_apply]
    exact Tendsto.add hx hy
  zero_mem' := by
    show Tendsto (fun n => (0 : E) (P.nd (code b n))) atTop (𝓝 ((0 : E) (P.br b)))
    simp only [E_zero_apply]
    exact tendsto_const_nhds
  smul_mem' := by
    intro c x hx
    show Tendsto (fun n => (c • x) (P.nd (code b n))) atTop (𝓝 ((c • x) (P.br b)))
    simp only [E_smul_apply]
    exact Tendsto.const_mul c hx

lemma Y_closed (b : ℕ → Bool) : IsClosed (Y b : Set E) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  show Tendsto (fun n => x (P.nd (code b n))) atTop (𝓝 (x (P.br b)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := lt_of_le_of_lt (E_dist_le x y (P.nd (code b n))) hxy
  have h2 := lt_of_le_of_lt (E_dist_le x y (P.br b)) hxy
  have h3 := hN n hn
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma g_mem_Y (t : ℕ) (b : ℕ → Bool) : g t ∈ Y b := by
  show Tendsto (fun n => g t (P.nd (code b n))) atTop (𝓝 (g t (P.br b)))
  rw [g_inr]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(code_inj b).nat_tendsto_atTop.eventually_gt_atTop t] with n hn
  rw [g_inl, if_neg hn.ne']

lemma h_mem_Y (b' b : ℕ → Bool) : h b' ∈ Y b := by
  show Tendsto (fun n => h b' (P.nd (code b n))) atTop (𝓝 (h b' (P.br b)))
  rw [h_inr]
  by_cases hb : b = b'
  · subst hb
    simp only [h_inl, if_true]
    have : ∀ n, (∃ m, code b m = code b n) := fun n => ⟨n, rfl⟩
    simp [this]
  · rw [if_neg hb]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [h_inl, if_neg]
    rintro ⟨m, hm⟩
    exact hk ((code_eq hm.symm).2 k hn)

lemma X_le_Y (b : ℕ → Bool) : X ≤ Y b := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Y_closed b)
  rintro x (⟨t, rfl⟩ | ⟨b', rfl⟩)
  · exact g_mem_Y t b
  · exact h_mem_Y b' b

/-- On `X` the norm is controlled by the values at the nodes. -/
lemma norm_le_of_nodes {x : E} (hx : x ∈ X) {C : ℝ} (hC : ∀ t, |x (P.nd t)| ≤ C) :
    ‖x‖ ≤ C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [E_norm_le x C0]
  rintro (t | b)
  · exact hC t
  · have : Tendsto (fun n => x (P.nd (code b n))) atTop (𝓝 (x (P.br b))) := X_le_Y b hx
    exact le_of_tendsto this.abs (Eventually.of_forall fun n => hC _)

lemma card_le_of_dense {M ι : Type} [SeminormedAddCommGroup M] (f : ι → M)
    (hf : ∀ i j, i ≠ j → 1 ≤ ‖f i - f j‖) (D : Set M) (hD : Dense D) : #ι ≤ #D := by
  have : ∀ i, ∃ d ∈ D, dist (f i) d < 1 / 2 := fun i => hD.exists_dist_lt (f i) (by norm_num)
  choose d hdD hd using this
  refine Cardinal.mk_le_of_injective (f := fun i => (⟨d i, hdD i⟩ : D)) ?_
  intro i j hij
  by_contra hne
  have h1 := hf i j hne
  rw [← dist_eq_norm] at h1
  have h2 : d i = d j := congrArg Subtype.val hij
  have h3 := dist_triangle_right (f i) (f j) (d i)
  have h4 := hd i
  have h5 := hd j
  rw [← h2] at h5
  linarith

noncomputable def gX (t : ℕ) : X := ⟨g t, g_mem t⟩
noncomputable def hX (b : ℕ → Bool) : X := ⟨h b, h_mem b⟩

lemma norm_hX_le (b : ℕ → Bool) : ‖hX b‖ ≤ 1 := by
  show ‖h b‖ ≤ 1
  rw [E_norm_le _ zero_le_one]
  intro p
  rw [h, ind_apply]
  split_ifs <;> simp

/-- Evaluation at a point, as a functional on `X`. -/
noncomputable def ev (p : P) : StrongDual ℝ X :=
  (evE p).comp X.subtypeL

lemma ev_apply (p : P) (x : X) : ev p x = (x : E) p := rfl

lemma norm_ev_le (p : P) : ‖ev p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ev_apply, one_mul]
  exact E_abs_le_norm (x : E) p

lemma mk_branches : #(ℕ → Bool) = 𝔠 := by simp

lemma not_separable : ¬ TopologicalSpace.SeparableSpace X := by
  intro hsep
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense X
  have key : #(ℕ → Bool) ≤ #D := by
    refine card_le_of_dense hX ?_ D hD
    intro b b' hbb
    have h1 : |(h b - h b') (P.br b)| ≤ ‖h b - h b'‖ := E_abs_le_norm (h b - h b') _
    have h2 : (h b - h b') (P.br b) = 1 := by
      rw [E_sub_apply, h_inr, h_inr]; simp [hbb, Ne.symm hbb]
    rw [h2] at h1
    show 1 ≤ ‖h b - h b'‖
    simpa using h1
  have h2 : #D ≤ ℵ₀ := hDc.le_aleph0
  have h3 := aleph0_lt_continuum
  rw [mk_branches] at key
  exact absurd (key.trans h2) (not_le.2 h3)

lemma dense_lower (D : Set (StrongDual ℝ X)) (hD : Dense D) : 𝔠 ≤ #D := by
  rw [← mk_branches]
  refine card_le_of_dense (fun b => ev (P.br b)) ?_ D hD
  intro b b' hbb
  have h1 := (ev (P.br b) - ev (P.br b')).le_opNorm (hX b)
  have h2 : (ev (P.br b) - ev (P.br b')) (hX b) = 1 := by
    simp [ev_apply, hX, h_inr, hbb, Ne.symm hbb]
  rw [h2] at h1
  have h3 := norm_hX_le b
  have h4 := norm_nonneg (ev (P.br b) - ev (P.br b'))
  have : ‖(1 : ℝ)‖ = 1 := by simp
  nlinarith

lemma ev_gX_nd (t t' : ℕ) : ev (P.nd t') (gX t) = if t' = t then 1 else 0 := g_inl t t'

lemma ev_hX_nd (b : ℕ → Bool) (t : ℕ) :
    ev (P.nd t) (hX b) = if ∃ n, code b n = t then 1 else 0 := h_inl b t

lemma norm_le_X (x : X) {C : ℝ} (hC : ∀ t, |ev (P.nd t) x| ≤ C) : ‖x‖ ≤ C :=
  norm_le_of_nodes x.2 hC

/-! ### Weak-star separability of the dual ball -/

/-- Node evaluations as elements of the weak-star dual. -/
noncomputable def δ (t : ℕ) : WeakDual ℝ X := StrongDual.toWeakDual (ev (P.nd t))

noncomputable def F (s : Finset ℕ) (r : ℕ → ℝ) : WeakDual ℝ X := ∑ t ∈ s, r t • δ t

def K (s : Finset ℕ) : Set (ℕ → ℝ) := {r | ∑ t ∈ s, |r t| ≤ 1}

def C : Set (WeakDual ℝ X) := ⋃ s, F s '' K s

def B : Set (WeakDual ℝ X) := {φ : WeakDual ℝ X | ‖WeakDual.toStrongDual φ‖ ≤ 1}

lemma F_cont (s : Finset ℕ) : Continuous (F s) := by
  unfold F
  exact continuous_finsetSum _ fun t _ => (continuous_apply t).smul continuous_const

lemma toStrong_F (s : Finset ℕ) (r : ℕ → ℝ) :
    WeakDual.toStrongDual (F s r) = ∑ t ∈ s, r t • ev (P.nd t) := by
  unfold F δ
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul]; rfl

lemma gen_bound {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset ℕ)
    (r : ℕ → ℝ) (e : ℕ → V) (he : ∀ t, ‖e t‖ ≤ 1) : ‖∑ t ∈ s, r t • e t‖ ≤ ∑ t ∈ s, |r t| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (he t)

lemma F_mem_ball (s : Finset ℕ) (r : ℕ → ℝ) (hr : ∑ t ∈ s, |r t| ≤ 1) :
    ‖WeakDual.toStrongDual (F s r)‖ ≤ 1 := by
  rw [toStrong_F]
  exact (gen_bound s r (fun t => ev (P.nd t)) (fun t => norm_ev_le _)).trans hr

lemma eval_apply (x : X) (φ : WeakDual ℝ X) :
    (WeakBilin.eval (topDualPairing ℝ X) x) φ = WeakDual.toStrongDual φ x := rfl

lemma toStrong_smul_δ (c : ℝ) (t : ℕ) (x : X) :
    WeakDual.toStrongDual (c • δ t) x = c * ev (P.nd t) x := by
  rw [map_smul]
  rfl

lemma C_sub_ball : C ⊆ B := by
  intro φ hφ
  obtain ⟨s, r, hr, rfl⟩ := Set.mem_iUnion.1 hφ
  exact F_mem_ball s r hr

lemma F_mono {s s' : Finset ℕ} (hss : s ⊆ s') : F s '' K s ⊆ F s' '' K s' := by
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨fun t => if t ∈ s then r t else 0, ?_, ?_⟩
  · show ∑ t ∈ s', |if t ∈ s then r t else 0| ≤ 1
    have : ∑ t ∈ s', |if t ∈ s then r t else 0| = ∑ t ∈ s, |r t| := by
      rw [← Finset.sum_subset hss (fun t _ hts => by simp [hts])]
      exact Finset.sum_congr rfl fun t ht => by simp [ht]
    rw [this]
    exact hr
  · unfold F
    rw [← Finset.sum_subset hss (fun t _ hts => by simp [hts])]
    exact Finset.sum_congr rfl fun t ht => by simp [ht]

lemma C_convex : Convex ℝ C := by
  intro φ hφ φ' hφ' a b ha hb hab
  obtain ⟨s1, hφ1⟩ := Set.mem_iUnion.1 hφ
  obtain ⟨s2, hφ2⟩ := Set.mem_iUnion.1 hφ'
  obtain ⟨q1, hq1, rfl⟩ := F_mono (Finset.subset_union_left : s1 ⊆ s1 ∪ s2) hφ1
  obtain ⟨q2, hq2, rfl⟩ := F_mono (Finset.subset_union_right : s2 ⊆ s1 ∪ s2) hφ2
  refine Set.mem_iUnion.2 ⟨s1 ∪ s2, fun t => a * q1 t + b * q2 t, ?_, ?_⟩
  · show ∑ t ∈ s1 ∪ s2, |a * q1 t + b * q2 t| ≤ 1
    have h1 : ∑ t ∈ s1 ∪ s2, |q1 t| ≤ 1 := hq1
    have h2 : ∑ t ∈ s1 ∪ s2, |q2 t| ≤ 1 := hq2
    calc ∑ t ∈ s1 ∪ s2, |a * q1 t + b * q2 t|
        ≤ ∑ t ∈ s1 ∪ s2, (a * |q1 t| + b * |q2 t|) := Finset.sum_le_sum fun t _ => by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ t ∈ s1 ∪ s2, |q1 t| + b * ∑ t ∈ s1 ∪ s2, |q2 t| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  · simp only [F, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma smul_δ_mem (t : ℕ) (c : ℝ) (hc : |c| ≤ 1) : c • δ t ∈ C :=
  Set.mem_iUnion.2 ⟨{t}, fun _ => c, by simp [K, hc], by simp [F]⟩

lemma ball_sub : B ⊆ closure C := by
  intro φ hφ
  by_contra hn
  have : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ X)
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point C_convex.closure isClosed_closure hn
  obtain ⟨x, rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) f
  have key : ∀ t, |ev (P.nd t) x| ≤ u := by
    intro t
    rw [abs_le']
    constructor
    · have : WeakDual.toStrongDual ((1 : ℝ) • δ t) x < u :=
        hf _ (subset_closure (smul_δ_mem t 1 (by simp)))
      rw [toStrong_smul_δ, one_mul] at this
      exact this.le
    · have : WeakDual.toStrongDual ((-1 : ℝ) • δ t) x < u :=
        hf _ (subset_closure (smul_δ_mem t (-1) (by simp)))
      rw [toStrong_smul_δ] at this
      linarith
  have h1 : ‖x‖ ≤ u := norm_le_X x key
  have h2 : (WeakDual.toStrongDual φ) x ≤ ‖WeakDual.toStrongDual φ‖ * ‖x‖ :=
    (le_abs_self _).trans ((WeakDual.toStrongDual φ).le_opNorm x)
  have h3 : u < (WeakDual.toStrongDual φ) x := hu
  have h4 : ‖WeakDual.toStrongDual φ‖ ≤ 1 := hφ
  nlinarith [norm_nonneg x]

lemma ball_sep : ∃ D : Set (WeakDual ℝ X), D.Countable ∧ D ⊆ B ∧ B ⊆ closure D := by
  have : ∀ s : Finset ℕ, ∃ d : Set (K s), d.Countable ∧ Dense d :=
    fun s => TopologicalSpace.exists_countable_dense _
  choose d hdc hdd using this
  refine ⟨⋃ s, (fun r : K s => F s r) '' d s,
    Set.countable_iUnion fun s => (hdc s).image _, ?_, ?_⟩
  · intro φ hx
    obtain ⟨s, r, -, rfl⟩ := Set.mem_iUnion.1 hx
    exact C_sub_ball (Set.mem_iUnion.2 ⟨s, r, r.2, rfl⟩)
  · refine ball_sub.trans (closure_minimal ?_ isClosed_closure)
    intro φ hx
    obtain ⟨s, r, hr, rfl⟩ := Set.mem_iUnion.1 hx
    have hc : Continuous (fun r : K s => F s r) := (F_cont s).comp continuous_subtype_val
    have := hc.range_subset_closure_image_dense (hdd s) ⟨⟨r, hr⟩, rfl⟩
    exact closure_mono (Set.subset_iUnion (fun s => (fun r : K s => F s r) '' d s) s) this

/-! ### The dual has cardinality at most the continuum -/

noncomputable def av (φ : StrongDual ℝ X) (t : ℕ) : ℝ := φ (gX t)

noncomputable def sgn (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

lemma sgn_mul (r : ℝ) : sgn r * r = |r| := by
  unfold sgn
  split_ifs with hr
  · rw [one_mul, abs_of_nonneg hr]
  · rw [abs_of_neg (not_le.1 hr)]; ring

lemma abs_sgn (r : ℝ) : |sgn r| ≤ 1 := by
  unfold sgn
  split_ifs <;> simp

lemma le_opNorm_of_norm_le_one (φ : StrongDual ℝ X) (x : X) (hx : ‖x‖ ≤ 1) : φ x ≤ ‖φ‖ :=
  calc φ x ≤ ‖φ x‖ := le_abs_self _
    _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hx (ContinuousLinearMap.opNorm_nonneg φ)
    _ = ‖φ‖ := mul_one _

lemma sum_abs_av_le (φ : StrongDual ℝ X) (s : Finset ℕ) : ∑ t ∈ s, |av φ t| ≤ ‖φ‖ := by
  have h1 : ∑ t ∈ s, |av φ t| = φ (∑ t ∈ s, sgn (av φ t) • gX t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, smul_eq_mul]
    exact (sgn_mul _).symm
  rw [h1]
  refine le_opNorm_of_norm_le_one φ _ (norm_le_X _ fun t' => ?_)
  have : ev (P.nd t') (∑ t ∈ s, sgn (av φ t) • gX t)
      = if t' ∈ s then sgn (av φ t') else 0 := by
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, ev_gX_nd, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq s t' _
  rw [this]
  split_ifs
  · exact abs_sgn _
  · simp

lemma summable_av (φ : StrongDual ℝ X) : Summable (av φ) :=
  Summable.of_abs (summable_of_sum_le (fun _ => abs_nonneg _) (sum_abs_av_le φ))

lemma summable_code (φ : StrongDual ℝ X) (b : ℕ → Bool) :
    Summable (fun n => av φ (code b n)) :=
  (summable_av φ).comp_injective (code_inj b)

noncomputable def ψ (φ : StrongDual ℝ X) (b : ℕ → Bool) : ℝ :=
  φ (hX b) - ∑' n, av φ (code b n)

noncomputable def u (φ : StrongDual ℝ X) (F : Finset (ℕ → Bool)) (N : ℕ) : X :=
  ∑ b ∈ F, sgn (ψ φ b) • (hX b - ∑ n ∈ Finset.range N, gX (code b n))

lemma tail_nd (b : ℕ → Bool) (N t : ℕ) :
    ev (P.nd t) (hX b - ∑ n ∈ Finset.range N, gX (code b n))
      = if ∃ n, N ≤ n ∧ code b n = t then 1 else 0 := by
  rw [map_sub, map_sum]
  simp only [ev_hX_nd, ev_gX_nd]
  by_cases hex : ∃ n, code b n = t
  · obtain ⟨n, rfl⟩ := hex
    have e1 : ∀ m, (code b n = code b m) ↔ n = m := fun m => (code_inj b).eq_iff
    have e2 : (∃ m, N ≤ m ∧ code b m = code b n) ↔ N ≤ n :=
      ⟨fun ⟨m, hm, e⟩ => (code_inj b e) ▸ hm, fun h => ⟨n, h, rfl⟩⟩
    rw [if_pos ⟨n, rfl⟩]
    simp only [e1, e2, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hn : n < N
    · rw [if_pos hn, if_neg (not_le.2 hn)]; ring
    · rw [if_neg hn, if_pos (not_lt.1 hn)]; ring
  · have h0 : ∀ m ∈ Finset.range N, (if t = code b m then (1 : ℝ) else 0) = 0 :=
      fun m _ => if_neg (fun e => hex ⟨m, e.symm⟩)
    rw [if_neg hex, Finset.sum_eq_zero h0, if_neg (fun ⟨n, _, e⟩ => hex ⟨n, e⟩)]
    ring

lemma norm_u_le (φ : StrongDual ℝ X) (F : Finset (ℕ → Bool)) :
    ∀ᶠ N in atTop, ‖u φ F N‖ ≤ 1 := by
  have hsep : ∀ᶠ N in atTop, ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' →
      ∀ n, N ≤ n → ∀ m, code b n ≠ code b' m := by
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hbb : b = b'
    · exact Eventually.of_forall fun N h => absurd hbb h
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hbb
      filter_upwards [eventually_gt_atTop k] with N hN _ n hn m e
      exact hk ((code_eq e).2 k (lt_of_lt_of_le hN hn))
  filter_upwards [hsep] with N hN
  refine norm_le_X _ fun t => ?_
  have e : ev (P.nd t) (u φ F N)
      = ∑ b ∈ F, sgn (ψ φ b) * (if ∃ n, N ≤ n ∧ code b n = t then 1 else 0) := by
    unfold u
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, tail_nd]
  rw [e]
  by_cases hex : ∃ b0 ∈ F, ∃ n, N ≤ n ∧ code b0 n = t
  · obtain ⟨b0, hb0, n, hn, rfl⟩ := hex
    rw [Finset.sum_eq_single b0]
    · rw [if_pos ⟨n, hn, rfl⟩, mul_one]
      exact abs_sgn _
    · intro b hb hne
      rw [if_neg, mul_zero]
      rintro ⟨m, hm, e⟩
      exact hN b hb b0 hb0 hne m hm n e
    · intro h
      exact absurd hb0 h
  · rw [Finset.sum_eq_zero]
    · simp
    · intro b hb
      rw [if_neg (fun h => hex ⟨b, hb, h⟩), mul_zero]

lemma tendsto_u (φ : StrongDual ℝ X) (F : Finset (ℕ → Bool)) :
    Tendsto (fun N => φ (u φ F N)) atTop (𝓝 (∑ b ∈ F, |ψ φ b|)) := by
  have e : ∀ N, φ (u φ F N)
      = ∑ b ∈ F, sgn (ψ φ b) * (φ (hX b) - ∑ n ∈ Finset.range N, av φ (code b n)) := by
    intro N
    unfold u
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_sub, map_sum, smul_eq_mul]
    rfl
  simp only [e]
  refine tendsto_finset_sum _ fun b _ => ?_
  rw [← sgn_mul (ψ φ b)]
  refine Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
  exact (summable_code φ b).hasSum.tendsto_sum_nat

lemma sum_abs_ψ_le (φ : StrongDual ℝ X) (F : Finset (ℕ → Bool)) :
    ∑ b ∈ F, |ψ φ b| ≤ ‖φ‖ :=
  le_of_tendsto (tendsto_u φ F)
    ((norm_u_le φ F).mono fun N hN => le_opNorm_of_norm_le_one φ _ hN)

lemma ψ_countable (φ : StrongDual ℝ X) : (Function.support (ψ φ)).Countable := by
  have := (summable_of_sum_le (f := fun b => |ψ φ b|) (fun _ => abs_nonneg _)
    (sum_abs_ψ_le φ)).countable_support
  exact this.mono fun b hb => abs_ne_zero.2 hb

lemma ext_gen {φ φ' : StrongDual ℝ X} (hg : ∀ t, φ (gX t) = φ' (gX t))
    (hh : ∀ b, φ (hX b) = φ' (hX b)) : φ = φ' := by
  have hd : Dense (Submodule.span ℝ (Set.range gX ∪ Set.range hX) : Set X) := by
    intro x
    rw [closure_subtype]
    have h3 : ((↑) : X → E) '' (Submodule.span ℝ (Set.range gX ∪ Set.range hX) : Set X)
        = (Submodule.span ℝ (Set.range g ∪ Set.range h) : Set E) := by
      have h1 := Submodule.map_span X.subtype (Set.range gX ∪ Set.range hX)
      have h2 : X.subtype '' (Set.range gX ∪ Set.range hX) = Set.range g ∪ Set.range h := by
        rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
        rfl
      rw [h2] at h1
      rw [← h1]
      rfl
    rw [h3]
    exact x.2
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ (⟨t, rfl⟩ | ⟨b, rfl⟩)
  · exact hg t
  · exact hh b

lemma exists_enum (φ : StrongDual ℝ X) :
    ∃ s : ℕ → (ℕ → Bool), Function.support (ψ φ) ⊆ Set.range s := by
  obtain ⟨s, hs⟩ := ((ψ_countable φ).union
    (Set.countable_singleton (fun _ => false))).exists_eq_range (by simp)
  exact ⟨s, hs ▸ Set.subset_union_left⟩

noncomputable def en (φ : StrongDual ℝ X) : ℕ → (ℕ → Bool) := Classical.choose (exists_enum φ)

lemma en_spec (φ : StrongDual ℝ X) : Function.support (ψ φ) ⊆ Set.range (en φ) :=
  Classical.choose_spec (exists_enum φ)

noncomputable def Φ (φ : StrongDual ℝ X) : (ℕ → ℝ) × (ℕ → (ℕ → Bool) × ℝ) :=
  (av φ, fun n => (en φ n, ψ φ (en φ n)))

lemma Φ_inj : Function.Injective Φ := by
  intro φ φ' hΦ
  have ha : av φ = av φ' := congrArg Prod.fst hΦ
  have he : ∀ n, (en φ n, ψ φ (en φ n)) = (en φ' n, ψ φ' (en φ' n)) :=
    fun n => congrFun (congrArg Prod.snd hΦ) n
  have hψ1 : ∀ φ φ' : StrongDual ℝ X,
      (∀ n, (en φ n, ψ φ (en φ n)) = (en φ' n, ψ φ' (en φ' n))) →
      ∀ b, ψ φ b ≠ 0 → ψ φ b = ψ φ' b := by
    intro φ φ' he b hb
    obtain ⟨n, rfl⟩ := en_spec φ hb
    have h1 : en φ n = en φ' n := congrArg Prod.fst (he n)
    have h2 : ψ φ (en φ n) = ψ φ' (en φ' n) := congrArg Prod.snd (he n)
    rw [h2, h1]
  have hψ : ∀ b, ψ φ b = ψ φ' b := by
    intro b
    by_cases h1 : ψ φ b = 0
    · by_cases h2 : ψ φ' b = 0
      · rw [h1, h2]
      · exact (hψ1 φ' φ (fun n => (he n).symm) b h2).symm
    · exact hψ1 φ φ' he b h1
  refine ext_gen (fun t => congrFun ha t) fun b => ?_
  have := hψ b
  unfold ψ at this
  rw [ha] at this
  linarith

lemma card_dual : #(StrongDual ℝ X) ≤ 𝔠 := by
  refine (Cardinal.mk_le_of_injective Φ_inj).trans ?_
  simp [Cardinal.mk_real, Cardinal.continuum_mul_self, Cardinal.continuum_power_aleph0]

end OMA.P447823

theorem OMA.solution : type_of% @OMA.S_mo_447823.main :=
  ⟨OMA.P447823.X, inferInstance, inferInstance, inferInstance, OMA.P447823.not_separable,
    OMA.P447823.ball_sep,
    ⟨Set.univ, dense_univ, by rw [Cardinal.mk_univ]; exact OMA.P447823.card_dual⟩,
    OMA.P447823.dense_lower⟩
