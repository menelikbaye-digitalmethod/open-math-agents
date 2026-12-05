import OMAStatements.S_mo_472205
import Mathlib

/-
Idea of the proof (a disproof: the answer to the question is no).

The counterexample is a discrete model of the space `L^{1/2}[0,1]`, whose topology is a
Hausdorff vector topology with no non-zero continuous linear functional.

1. The space `W` (`D2W`). Its elements are the real sequences `w : ℕ → ℝ` that have a period
   `2 ^ n` for some `n` (think of step functions on the dyadic intervals of `[0,1)`, or of locally
   constant functions on the 2-adic integers). For such a `w` put
   `‖w‖ = (∑ k < 2 ^ n, √|w k|) / 2 ^ n`, the mean of `√|w|` over a period; this does not depend
   on the period chosen (`D2A_of_le`, `D2rho_eq`). Since `√|a + b| ≤ √|a| + √|b|`, `‖·‖` is a
   group norm (`‖u + v‖ ≤ ‖u‖ + ‖v‖`, `‖-u‖ = ‖u‖`, `‖u‖ = 0 → u = 0`), so `dist u v = ‖u - v‖`
   is a translation invariant metric and `W` is a Hausdorff topological group. Moreover
   `‖c • w‖ = √|c| * ‖w‖` (`D2norm_smul`), which gives continuity of scalar multiplication.
   So `W` with this metric topology is a Hausdorff topological vector space.

2. The family. The index set `D2S` consists of the sequences `y : ℕ → W` whose norms have
   bounded finite sums, `∑ k ∈ F, ‖y k‖ ≤ C` for all finite `F`. For every index the space
   `V y` is the same normed space: the finitely supported sequences `ℕ →₀ ℝ` with the `ℓ¹` norm
   (a normed space, hence locally convex). The map is `D2T y a = ∑ k, a k • y k`.
   From `‖a k • y k‖ = √|a k| * ‖y k‖ ≤ √‖a‖ * ‖y k‖` we get `‖D2T y a‖ ≤ C * √‖a‖`
   (`D2T_bound`), so `D2T y` is continuous for the metric topology of `W` (`D2T_continuous`).
   The ranges span `W`: for `w : W` the sequence `(w, 0, 0, …)` is an index and `D2T` of it
   sends the first basis vector to `w`.

3. The colimit topology in TVS is the finest vector topology making all `D2T y` continuous.
   The metric topology of `W` is one such topology, so the colimit topology is finer than a
   Hausdorff topology and hence Hausdorff.

4. The colimit topology in LCS is not Hausdorff. It is itself a locally convex vector topology
   making all `D2T y` continuous (infima of such topologies are such topologies). If it were
   Hausdorff, the Hahn-Banach separation theorem (`geometric_hahn_banach_point_point`) would give
   a linear functional `f`, continuous for it, with `f 1 > 0`, where `1` (`D2one`) is the constant
   sequence. For each `k` let `D2z k j` be the sequence equal to `64 ^ k` on the residue class
   of `j` modulo `16 ^ k` and `0` elsewhere. Then
     `∑ j < 16 ^ k, D2z k j = 64 ^ k • 1`      (`D2_sum_z`),
     `‖D2z k j‖ = √(64 ^ k) / 16 ^ k = (1/2) ^ k`   (`D2_norm_z`).
   By linearity `∑ j < 16 ^ k, f (D2z k j) = 64 ^ k * f 1`, so some `j k < 16 ^ k` has
   `f (D2z k (j k)) ≥ 4 ^ k * f 1`. The sequence `y k = D2z k (j k)` has `∑ ‖y k‖ ≤ 2`, so it is
   an index. The functional `f ∘ D2T y` is linear and continuous on the normed space `ℕ →₀ ℝ`,
   hence bounded: `|f (D2T y a)| ≤ C * ‖a‖`. For the `k`-th basis vector (of norm `1`) this
   says `4 ^ k * f 1 ≤ f (y k) ≤ C` for all `k`, which is false since `f 1 > 0`.

So the hypothesis of `main` holds for this family and its conclusion fails.
-/

/-- `f` has period `2 ^ n`. -/
def D2Per (n : ℕ) (f : ℕ → ℝ) : Prop := ∀ k, f (k + 2 ^ n) = f k

theorem D2Per.succ {n : ℕ} {f : ℕ → ℝ} (h : D2Per n f) : D2Per (n + 1) f := by
  intro k
  have : k + 2 ^ (n + 1) = (k + 2 ^ n) + 2 ^ n := by ring
  rw [this, h, h]

theorem D2Per.mono {n m : ℕ} {f : ℕ → ℝ} (h : D2Per n f) (hnm : n ≤ m) : D2Per m f := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

theorem D2Per.add_mul {n : ℕ} {f : ℕ → ℝ} (h : D2Per n f) (r q : ℕ) :
    f (r + 2 ^ n * q) = f r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have : r + 2 ^ n * (q + 1) = (r + 2 ^ n * q) + 2 ^ n := by ring
    rw [this, h, ih]

theorem D2Per.mod {n : ℕ} {f : ℕ → ℝ} (h : D2Per n f) (k : ℕ) : f k = f (k % 2 ^ n) := by
  conv_lhs => rw [← Nat.mod_add_div k (2 ^ n)]
  exact h.add_mul _ _

/-- The space of real sequences with a period that is a power of two. -/
def D2Sub : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ n, D2Per n f}
  add_mem' := by
    rintro f g ⟨n, hf⟩ ⟨m, hg⟩
    refine ⟨max n m, fun k => ?_⟩
    simp only [Pi.add_apply]
    rw [hf.mono (le_max_left n m) k, hg.mono (le_max_right n m) k]
  zero_mem' := ⟨0, fun _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨n, hf⟩
    refine ⟨n, fun k => ?_⟩
    simp only [Pi.smul_apply]
    rw [hf k]

/-- The mean of `√|f|` over the first `2 ^ n` terms. -/
noncomputable def D2A (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (2 ^ n), Real.sqrt |f k|) / 2 ^ n

theorem D2A_succ {n : ℕ} {f : ℕ → ℝ} (h : D2Per n f) : D2A (n + 1) f = D2A n f := by
  unfold D2A
  have h2 : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [h2, Finset.sum_range_add]
  have : ∀ x, Real.sqrt |f (2 ^ n + x)| = Real.sqrt |f x| := by
    intro x
    rw [add_comm, h x]
  simp only [this]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  field_simp
  ring

theorem D2A_of_le {n m : ℕ} {f : ℕ → ℝ} (h : D2Per n f) (hnm : n ≤ m) : D2A m f = D2A n f := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [D2A_succ (h.mono hm), ih]

theorem D2A_nonneg (n : ℕ) (f : ℕ → ℝ) : 0 ≤ D2A n f := by
  unfold D2A
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)

theorem D2_sqrt_abs_add (a b : ℝ) : Real.sqrt |a + b| ≤ Real.sqrt |a| + Real.sqrt |b| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt (abs_nonneg a)
  have h2 := Real.sq_sqrt (abs_nonneg b)
  have h3 : 0 ≤ Real.sqrt |a| * Real.sqrt |b| := by positivity
  nlinarith [abs_add_le a b]

theorem D2A_add (n : ℕ) (f g : ℕ → ℝ) : D2A n (f + g) ≤ D2A n f + D2A n g := by
  unfold D2A
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun k _ => D2_sqrt_abs_add _ _

theorem D2A_neg (n : ℕ) (f : ℕ → ℝ) : D2A n (-f) = D2A n f := by
  unfold D2A
  simp

theorem D2A_smul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : D2A n (c • f) = Real.sqrt |c| * D2A n f := by
  unfold D2A
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.sqrt_mul (abs_nonneg c)]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem D2A_eq_zero {n : ℕ} {f : ℕ → ℝ} (h : D2Per n f) (h0 : D2A n f = 0) : f = 0 := by
  unfold D2A at h0
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hs : ∑ k ∈ Finset.range (2 ^ n), Real.sqrt |f k| = 0 := by
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · exact h1
    · exact absurd h1 hpos.ne'
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Real.sqrt_nonneg _).mp hs
  funext k
  have hk := hz (k % 2 ^ n) (Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
  rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at hk
  rw [h.mod k, hk]
  rfl

/-- The space `W`: a type synonym for the submodule `D2Sub`, so that it carries no topology
other than the one defined below. -/
def D2W : Type := ↥D2Sub

noncomputable instance : AddCommGroup D2W := inferInstanceAs (AddCommGroup ↥D2Sub)

noncomputable instance : Module ℝ D2W := inferInstanceAs (Module ℝ ↥D2Sub)

/-- The underlying sequence of an element of `W`, as a linear map. -/
noncomputable def D2ev : D2W →ₗ[ℝ] (ℕ → ℝ) := D2Sub.subtype

theorem D2ev_injective : Function.Injective D2ev := Subtype.val_injective

theorem D2ev_per (w : D2W) : ∃ n, D2Per n (D2ev w) := w.2

/-- The element of `W` given by a sequence with a period `2 ^ n`. -/
def D2mk (f : ℕ → ℝ) (h : ∃ n, D2Per n f) : D2W := (Subtype.mk f h : ↥D2Sub)

theorem D2ev_mk (f : ℕ → ℝ) (h : ∃ n, D2Per n f) : D2ev (D2mk f h) = f := rfl

/-- The `1/2`-homogeneous group norm on `W`: the mean of `√|w|` over a period. -/
noncomputable def D2rho (w : D2W) : ℝ := D2A (Classical.choose (D2ev_per w)) (D2ev w)

theorem D2rho_eq (w : D2W) {n : ℕ} (h : D2Per n (D2ev w)) : D2rho w = D2A n (D2ev w) := by
  have hc := Classical.choose_spec (D2ev_per w)
  unfold D2rho
  rw [← D2A_of_le hc (le_max_left _ n), ← D2A_of_le h (le_max_right _ n)]

noncomputable instance : NormedAddCommGroup D2W :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := D2rho
      map_zero' := by
        have h : D2Per 0 (D2ev 0) := fun _ => by simp
        rw [D2rho_eq 0 h]
        simp [D2A]
      add_le' := by
        intro u v
        obtain ⟨n, hu⟩ := D2ev_per u
        obtain ⟨m, hv⟩ := D2ev_per v
        have hu' := hu.mono (le_max_left n m)
        have hv' := hv.mono (le_max_right n m)
        have huv : D2Per (max n m) (D2ev (u + v)) := by
          intro k
          simp only [map_add, Pi.add_apply]
          rw [hu' k, hv' k]
        rw [D2rho_eq _ huv, D2rho_eq _ hu', D2rho_eq _ hv', map_add]
        exact D2A_add _ _ _
      neg' := by
        intro u
        obtain ⟨n, hu⟩ := D2ev_per u
        have hu' : D2Per n (D2ev (-u)) := by
          intro k
          simp only [map_neg, Pi.neg_apply]
          rw [hu k]
        rw [D2rho_eq _ hu', D2rho_eq _ hu, map_neg, D2A_neg]
      eq_zero_of_map_eq_zero' := by
        intro u h0
        obtain ⟨n, hu⟩ := D2ev_per u
        rw [D2rho_eq _ hu] at h0
        apply D2ev_injective
        rw [D2A_eq_zero hu h0, map_zero] }

theorem D2norm_eq (w : D2W) {n : ℕ} (h : D2Per n (D2ev w)) : ‖w‖ = D2A n (D2ev w) :=
  D2rho_eq w h

theorem D2norm_smul (c : ℝ) (w : D2W) : ‖c • w‖ = Real.sqrt |c| * ‖w‖ := by
  obtain ⟨n, hw⟩ := D2ev_per w
  have hw' : D2Per n (D2ev (c • w)) := by
    intro k
    simp only [map_smul, Pi.smul_apply]
    rw [hw k]
  rw [D2norm_eq _ hw', D2norm_eq _ hw, map_smul, D2A_smul]

theorem D2_tendsto_aux : Filter.Tendsto (fun p : ℝ × D2W => Real.sqrt |p.1| * ‖p.2‖)
    (nhds 0) (nhds 0) := by
  have hc : Continuous (fun p : ℝ × D2W => Real.sqrt |p.1| * ‖p.2‖) := by fun_prop
  have := hc.tendsto 0
  simpa using this

instance : ContinuousSMul ℝ D2W := by
  apply ContinuousSMul.of_nhds_zero
  · rw [← nhds_prod_eq]
    apply squeeze_zero_norm (a := fun p : ℝ × D2W => Real.sqrt |p.1| * ‖p.2‖)
    · intro p
      exact (D2norm_smul p.1 p.2).le
    · exact D2_tendsto_aux
  · intro m
    apply squeeze_zero_norm (a := fun c : ℝ => Real.sqrt |c| * ‖m‖)
    · intro c
      exact (D2norm_smul c m).le
    · have hc : Continuous (fun c : ℝ => Real.sqrt |c| * ‖m‖) := by fun_prop
      have := hc.tendsto 0
      simpa using this
  · intro c
    apply squeeze_zero_norm (a := fun m : D2W => Real.sqrt |c| * ‖m‖)
    · intro m
      exact (D2norm_smul c m).le
    · have hc : Continuous (fun m : D2W => Real.sqrt |c| * ‖m‖) := by fun_prop
      have := hc.tendsto 0
      simpa using this

/-- The `ℓ¹` norm on finitely supported real sequences. -/
noncomputable instance : NormedAddCommGroup (ℕ →₀ ℝ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun a => ∑ k ∈ a.support, |a k|
      map_zero' := by simp
      add_le' := by
        intro a b
        have ha : ∑ k ∈ a.support, |a k| = ∑ k ∈ a.support ∪ b.support, |a k| :=
          Finset.sum_subset Finset.subset_union_left
            (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])
        have hb : ∑ k ∈ b.support, |b k| = ∑ k ∈ a.support ∪ b.support, |b k| :=
          Finset.sum_subset Finset.subset_union_right
            (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])
        calc ∑ k ∈ (a + b).support, |(a + b) k|
            ≤ ∑ k ∈ a.support ∪ b.support, |(a + b) k| :=
              Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add
                (fun _ _ _ => abs_nonneg _)
          _ ≤ ∑ k ∈ a.support ∪ b.support, (|a k| + |b k|) :=
              Finset.sum_le_sum (fun k _ => by simpa using abs_add_le (a k) (b k))
          _ = ∑ k ∈ a.support, |a k| + ∑ k ∈ b.support, |b k| := by
              rw [Finset.sum_add_distrib, ← ha, ← hb]
      neg' := by
        intro a
        simp
      eq_zero_of_map_eq_zero' := by
        intro a h
        ext k
        by_contra hk
        have hk' : k ∈ a.support := Finsupp.mem_support_iff.mpr hk
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h k hk'
        exact hk (abs_eq_zero.mp this) }

theorem D2c_norm (a : ℕ →₀ ℝ) : ‖a‖ = ∑ k ∈ a.support, |a k| := rfl

noncomputable instance : NormedSpace ℝ (ℕ →₀ ℝ) where
  norm_smul_le c a := by
    rw [D2c_norm, D2c_norm, Real.norm_eq_abs, Finset.mul_sum]
    calc ∑ k ∈ (c • a).support, |(c • a) k|
        ≤ ∑ k ∈ a.support, |(c • a) k| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_smul
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ k ∈ a.support, |c| * |a k| :=
          Finset.sum_congr rfl (fun k _ => by simp [abs_mul])

theorem D2c_apply_le (a : ℕ →₀ ℝ) (k : ℕ) : |a k| ≤ ‖a‖ := by
  by_cases hk : k ∈ a.support
  · exact Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) hk
  · rw [Finsupp.notMem_support_iff.mp hk, abs_zero]
    exact norm_nonneg _

theorem D2c_norm_single (k : ℕ) : ‖(Finsupp.single k (1 : ℝ))‖ = 1 := by
  rw [D2c_norm, Finsupp.support_single k one_ne_zero]
  simp

/-- The index set: sequences in `W` whose norms have bounded finite sums. -/
abbrev D2S : Type := {y : ℕ → D2W // ∃ C : ℝ, ∀ F : Finset ℕ, ∑ k ∈ F, ‖y k‖ ≤ C}

/-- The map `a ↦ ∑ a k • y k`. -/
noncomputable def D2T (y : D2S) : (ℕ →₀ ℝ) →ₗ[ℝ] D2W := Finsupp.linearCombination ℝ y.1

theorem D2T_bound (y : D2S) : ∃ C : ℝ, ∀ a : ℕ →₀ ℝ, ‖D2T y a‖ ≤ C * Real.sqrt ‖a‖ := by
  obtain ⟨C, hC⟩ := y.2
  refine ⟨C, fun a => ?_⟩
  have h1 : D2T y a = ∑ k ∈ a.support, a k • y.1 k := by
    simp [D2T, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [h1]
  calc ‖∑ k ∈ a.support, a k • y.1 k‖
      ≤ ∑ k ∈ a.support, ‖a k • y.1 k‖ := norm_sum_le _ _
    _ = ∑ k ∈ a.support, Real.sqrt |a k| * ‖y.1 k‖ := by simp only [D2norm_smul]
    _ ≤ ∑ k ∈ a.support, Real.sqrt ‖a‖ * ‖y.1 k‖ :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (D2c_apply_le a k)) (norm_nonneg _))
    _ = Real.sqrt ‖a‖ * ∑ k ∈ a.support, ‖y.1 k‖ := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt ‖a‖ * C := mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _)
    _ = C * Real.sqrt ‖a‖ := mul_comm _ _

theorem D2T_continuous (y : D2S) : Continuous (D2T y) := by
  obtain ⟨C, hC⟩ := D2T_bound y
  apply continuous_of_continuousAt_zero (D2T y)
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm (a := fun a : ℕ →₀ ℝ => C * Real.sqrt ‖a‖) hC
  have hc : Continuous (fun a : ℕ →₀ ℝ => C * Real.sqrt ‖a‖) := by fun_prop
  have := hc.tendsto 0
  simpa using this

theorem D2z_per (k j : ℕ) :
    D2Per (4 * k) (fun i => if i % 16 ^ k = j then (64 : ℝ) ^ k else 0) := by
  intro i
  have h2 : (2 : ℕ) ^ (4 * k) = 16 ^ k := by
    rw [pow_mul]
    norm_num
  beta_reduce
  rw [h2, Nat.add_mod_right]

/-- The sequence equal to `64 ^ k` on the residue class of `j` modulo `16 ^ k` and to `0`
elsewhere. -/
noncomputable def D2z (k j : ℕ) : D2W :=
  D2mk (fun i => if i % 16 ^ k = j then (64 : ℝ) ^ k else 0) ⟨4 * k, D2z_per k j⟩

/-- The constant sequence `1`. -/
noncomputable def D2one : D2W := D2mk (fun _ => 1) ⟨0, fun _ => rfl⟩

theorem D2_sum_z (k : ℕ) :
    ∑ j ∈ Finset.range (16 ^ k), D2z k j = (64 : ℝ) ^ k • D2one := by
  apply D2ev_injective
  funext i
  simp only [map_sum, map_smul, D2z, D2one, D2ev_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_one]
  rw [Finset.sum_ite_eq]
  simp [Nat.mod_lt _ (pow_pos (by norm_num : 0 < 16) k)]

theorem D2_norm_z (k j : ℕ) (hj : j < 16 ^ k) : ‖D2z k j‖ = (1 / 2 : ℝ) ^ k := by
  have hper : D2Per (4 * k) (D2ev (D2z k j)) := D2z_per k j
  rw [D2norm_eq _ hper]
  unfold D2A
  have h2 : (2 : ℕ) ^ (4 * k) = 16 ^ k := by
    rw [pow_mul]
    norm_num
  have h2' : (2 : ℝ) ^ (4 * k) = 16 ^ k := by
    rw [pow_mul]
    norm_num
  rw [h2, h2']
  have hsum : ∑ i ∈ Finset.range (16 ^ k), Real.sqrt |D2ev (D2z k j) i| = 8 ^ k := by
    have hterm : ∀ i ∈ Finset.range (16 ^ k),
        Real.sqrt |D2ev (D2z k j) i| = if i = j then (8 : ℝ) ^ k else 0 := by
      intro i hi
      have hi' : i % 16 ^ k = i := Nat.mod_eq_of_lt (Finset.mem_range.mp hi)
      simp only [D2z, D2ev_mk, hi']
      split_ifs with h
      · have h64 : (64 : ℝ) ^ k = (8 ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [abs_of_nonneg (by positivity), h64, Real.sqrt_sq (by positivity)]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hj]
  rw [hsum, ← div_pow]
  norm_num

theorem D2_geom (F : Finset ℕ) : ∑ k ∈ F, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h := summable_geometric_two.sum_le_tsum F (fun _ _ => by positivity)
  rwa [tsum_geometric_two] at h

theorem D2one_ne : (0 : D2W) ≠ D2one := by
  intro h
  have h1 := congrArg (fun w => D2ev w 0) h
  simp [D2one, D2ev_mk] at h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472205.main) := by
  intro h
  -- (a) the ranges of the maps `D2T y` span `W`
  have hspan : (⨆ y : D2S, LinearMap.range (D2T y)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let y : D2S := ⟨fun k => if k = 0 then w else 0, ‖w‖, fun F => by
      have hterm : ∀ k ∈ F, ‖(if k = 0 then w else 0 : D2W)‖ = if k = 0 then ‖w‖ else 0 := by
        intro k _
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _⟩
    apply Submodule.mem_iSup_of_mem y
    refine ⟨Finsupp.single 0 1, ?_⟩
    simp [D2T, y]
  -- (b) the colimit topology in TVS is finer than the metric topology of `W`, so Hausdorff
  have hT2 : @T2Space D2W (OMA.S_mo_472205.colimTVS D2T) := by
    have hle : OMA.S_mo_472205.colimTVS D2T ≤ (inferInstance : TopologicalSpace D2W) :=
      sInf_le ⟨inferInstance, inferInstance, D2T_continuous⟩
    exact @T2Space.of_injective_continuous D2W D2W (OMA.S_mo_472205.colimTVS D2T) _ _ id
      Function.injective_id (continuous_id_of_le hle)
  have hmain := h D2S (fun _ => ℕ →₀ ℝ) D2W D2T hspan hT2
  -- (c) the colimit topology in LCS is a locally convex vector topology making all maps continuous
  have hG : @IsTopologicalAddGroup D2W (OMA.S_mo_472205.colimLCS D2T) _ :=
    topologicalAddGroup_sInf (fun t' ht' => ht'.1)
  have hS : @ContinuousSMul ℝ D2W _ _ (OMA.S_mo_472205.colimLCS D2T) :=
    continuousSMul_sInf (fun t' ht' => ht'.2.1)
  have hL : @LocallyConvexSpace ℝ D2W _ _ _ _ (OMA.S_mo_472205.colimLCS D2T) :=
    LocallyConvexSpace.sInf (fun t' ht' => ht'.2.2.1)
  have hC : ∀ y : D2S, @Continuous (ℕ →₀ ℝ) D2W _ (OMA.S_mo_472205.colimLCS D2T) (D2T y) :=
    fun y => continuous_sInf_rng.2 (fun t' ht' => ht'.2.2.2 y)
  have hT1 : @T1Space D2W (OMA.S_mo_472205.colimLCS D2T) :=
    @T2Space.t1Space D2W (OMA.S_mo_472205.colimLCS D2T) hmain
  -- (d) Hahn-Banach: a continuous linear functional with `f 1 > 0`
  obtain ⟨f, hf⟩ := @geometric_hahn_banach_point_point D2W (OMA.S_mo_472205.colimLCS D2T) _ _
    0 D2one hG hS hL hT1 D2one_ne
  have hf0 : 0 < f D2one := by simpa using hf
  -- (e) for every `k` some residue class `j` has `f (D2z k j) ≥ 4 ^ k * f 1`
  have hex : ∀ k : ℕ, ∃ j ∈ Finset.range (16 ^ k), (4 : ℝ) ^ k * f D2one ≤ f (D2z k j) := by
    intro k
    apply Finset.exists_le_of_sum_le (by simp)
    rw [Finset.sum_const, Finset.card_range, ← map_sum, D2_sum_z, map_smul]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    have h64 : (16 : ℝ) ^ k * 4 ^ k = 64 ^ k := by
      rw [← mul_pow]
      norm_num
    rw [← mul_assoc, h64]
  choose j hj hjf using hex
  let y : D2S := ⟨fun k => D2z k (j k), 2, fun F => by
    have hterm : ∀ k ∈ F, ‖D2z k (j k)‖ = (1 / 2 : ℝ) ^ k :=
      fun k _ => D2_norm_z k (j k) (Finset.mem_range.mp (hj k))
    rw [Finset.sum_congr rfl hterm]
    exact D2_geom F⟩
  -- (f) `f ∘ D2T y` is a continuous linear functional on the normed space `ℕ →₀ ℝ`, so bounded
  have hfc : @Continuous D2W ℝ (OMA.S_mo_472205.colimLCS D2T) _ f := by
    let _ : TopologicalSpace D2W := OMA.S_mo_472205.colimLCS D2T
    exact f.continuous
  have hcont : Continuous (fun a : ℕ →₀ ℝ => f (D2T y a)) :=
    @Continuous.comp (ℕ →₀ ℝ) D2W ℝ _ (OMA.S_mo_472205.colimLCS D2T) _ (D2T y) f
      hfc (hC y)
  let g : (ℕ →₀ ℝ) →L[ℝ] ℝ := ⟨(f : D2W →ₗ[ℝ] ℝ).comp (D2T y), hcont⟩
  obtain ⟨C, _, hCb⟩ := g.bound
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / f D2one) (by norm_num : (1 : ℝ) < 4)
  have h1 := hCb (Finsupp.single k 1)
  have h2 : g (Finsupp.single k 1) = f (D2z k (j k)) := by
    simp [g, D2T, y]
  rw [h2, D2c_norm_single, mul_one, Real.norm_eq_abs] at h1
  have h3 := hjf k
  have h4 : C < 4 ^ k * f D2one := by rwa [div_lt_iff₀ hf0] at hk
  have h5 := le_abs_self (f (D2z k (j k)))
  linarith
