import OMAReductions.R_Erdos101_erdos_101_R9

/-!
# 3D Central-Plane Pair-Packing Conservation, Hinge Energy, and Dyadic Degree Bucketing

Reduces `OMA.R_Erdos101_erdos_101_R9.H2` (subquadratic bound for pairwise linearly independent
four-vector central planes in `ℝ³`) via pure extremal incidence inequalities, completely
independent of 4-partite rainbow color-coding (`R9.H2.R1`):

1. **Exact 3D cross-product unique plane determination (`central_plane_unique_of_indep_pair`)**:
   Any two linearly independent vectors `u, v ∈ Fin 3 → ℝ` determine a unique central plane up to
   nonzero scaling of its normal vector.
2. **Exact pair-packing conservation (`central_plane_pair_packing`)**: Every four-vector central
   plane accounts for `12` ordered distinct pairs in `V.offDiag`, and distinct pairwise-independent
   normals yield disjoint pair sets, giving `12 * |W| ≤ |V| * (|V| - 1)`.
3. **Exact star degree cap (`central_plane_star_cap`)**: Every vector `v ∈ V` lies on at most
   `(|V| - 1) / 3` central planes of `W` (`3 * deg_W(v) ≤ |V| - 1`).
4. **Exact incidence double-counting and Cauchy-Schwarz hinge energy
   (`central_plane_sum_deg`, `central_plane_hinge_energy`)**:
   `∑ v ∈ V, deg_W(v) = 4 * |W|` and `16 * |W|^2 ≤ |V| * ∑ v ∈ V, deg_W(v)^2`.

This splits `OMA.R_Erdos101_erdos_101_R9.H2` into:
- `H1`: Dyadic vector-degree bucketing on any dense four-vector central-plane family `W`.
- `H2`: Extremal sparsity for 3D central-plane configurations obeying pair-packing conservation,
  Cauchy-Schwarz hinge energy, and a dyadic near-regular degree bucket `B ⊆ V`.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2

open scoped Classical Finset

/-- Dyadic vector-degree bucketing on dense four-vector central-plane families in `ℝ³`: any dense
family `W` of pairwise independent four-vector central plane normals (`ε * |V|^2 < |W|`) admits a
dyadic degree scale `D` and a subset `B ⊆ V` with `c * |V| ≤ |B|`, `c * |V| ≤ D`, `3 * D ≤ |V|`,
`c * |V|^2 ≤ |B| * D`, and `deg_W(v) ∈ [D, 2 * D)` for all `v ∈ B`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
      ∃ B : Finset (Fin 3 → ℝ), ∃ D : ℕ,
        B ⊆ V ∧ c * (V.card : ℝ) ≤ (B.card : ℝ) ∧
        c * (V.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ V.card ∧
        c * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (D : ℝ) ∧
        ∀ v ∈ B,
          D ≤ (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ∧
          (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card < 2 * D

/-- Extremal sparsity for 3D four-vector central-plane systems equipped with pair-packing
conservation `12 * |W| ≤ |V| * (|V| - 1)`, Cauchy-Schwarz hinge energy
`16 * |W|^2 ≤ |V| * ∑ deg_W(v)^2`, and a dyadic near-regular degree bucket `B ⊆ V`. -/
def H2 : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∃ N : ℕ,
    ∀ V W B : Finset (Fin 3 → ℝ), ∀ D : ℕ,
      N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      12 * W.card ≤ V.card * (V.card - 1) →
      16 * W.card ^ 2 ≤ V.card *
        ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ^ 2 →
      B ⊆ V → c * (V.card : ℝ) ≤ (B.card : ℝ) →
      c * (V.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ V.card →
      c * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (D : ℝ) →
      (∀ v ∈ B,
        D ≤ (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ∧
        (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card < 2 * D) →
      (W.card : ℝ) ≤ ε * (V.card : ℝ) ^ 2

/-- Any two linearly independent vectors `u, v ∈ Fin 3 → ℝ` have a nonzero 3D cross product. -/
lemma cross_ne_zero_of_indep {u v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hindep : ∀ t : ℝ, u ≠ t • v) :
    u 1 * v 2 - u 2 * v 1 ≠ 0 ∨ u 2 * v 0 - u 0 * v 2 ≠ 0 ∨ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hc0, hc1, hc2⟩ := h
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    funext i
    fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2]
  rcases hvne with h0 | h1 | h2
  · apply hindep (u 0 / v 0)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · apply hindep (u 1 / v 1)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
  · apply hindep (u 2 / v 2)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]

/-- Any vector `w` orthogonal to two linearly independent vectors `u, v ∈ Fin 3 → ℝ`
is a scalar multiple of their 3D cross product `c`. -/
lemma orthog_is_smul_cross {u v w : Fin 3 → ℝ} (hv : v ≠ 0)
    (hindep : ∀ t : ℝ, u ≠ t • v)
    (huw : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)
    (hvw : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) :
    let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    ∃ s : ℝ, w = s • c := by
  intro c
  have hcne := cross_ne_zero_of_indep hv hindep
  have hc0 : c 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hc1 : c 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hc2 : c 2 = u 0 * v 1 - u 1 * v 0 := rfl
  have hrel01 : w 0 * c 1 = w 1 * c 0 := by
    rw [hc0, hc1]
    linear_combination u 2 * hvw - v 2 * huw
  have hrel02 : w 0 * c 2 = w 2 * c 0 := by
    rw [hc0, hc2]
    linear_combination v 1 * huw - u 1 * hvw
  have hrel12 : w 1 * c 2 = w 2 * c 1 := by
    rw [hc1, hc2]
    linear_combination u 0 * hvw - v 0 * huw
  rcases hcne with h0 | h1 | h2
  · rw [← hc0] at h0
    refine ⟨w 0 / c 0, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · rw [← hc1] at h1
    refine ⟨w 1 / c 1, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
  · rw [← hc2] at h2
    refine ⟨w 2 / c 2, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]

/-- Two nonzero normal vectors `w1, w2 ∈ Fin 3 → ℝ` orthogonal to two linearly
independent vectors `u, v` must be scalar multiples of each other. -/
theorem central_plane_unique_of_indep_pair {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hindep : ∀ t : ℝ, u ≠ t • v) (hw2 : w2 ≠ 0)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    ∃ t : ℝ, w1 = t • w2 := by
  obtain ⟨s1, hs1⟩ := orthog_is_smul_cross hv hindep h1u h1v
  obtain ⟨s2, hs2⟩ := orthog_is_smul_cross hv hindep h2u h2v
  have hs2ne : s2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hs2
    exact hw2 hs2
  refine ⟨s1 / s2, ?_⟩
  rw [hs1, hs2, smul_smul, div_mul_cancel₀ s1 hs2ne]

/-- Exact 3D central-plane pair-packing conservation: `12 * |W| ≤ |V| * (|V| - 1)`. -/
theorem central_plane_pair_packing {V W : Finset (Fin 3 → ℝ)}
    (hVne0 : ∀ v ∈ V, v ≠ 0)
    (hVindep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4)
    (hWindep : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) :
    12 * W.card ≤ V.card * (V.card - 1) := by
  let pairs : (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    fun w => (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).offDiag
  have hdisj : (W : Set (Fin 3 → ℝ)).PairwiseDisjoint pairs := by
    intro w1 hw1 w2 hw2 hne
    apply Finset.disjoint_left.mpr
    intro uv huv1 huv2
    obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp huv1
    obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp huv2
    have huV := (Finset.mem_filter.mp hu1).1
    have hvV := (Finset.mem_filter.mp hv1).1
    obtain ⟨t, ht⟩ := central_plane_unique_of_indep_pair (hVne0 _ hvV)
      (hVindep _ huV _ hvV huv) (hW4 w2 hw2).1
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2
      (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2
    exact hWindep w1 hw1 w2 hw2 hne t ht
  have hcard : ∀ w ∈ W, (pairs w).card = 12 := by
    intro w hw
    dsimp only [pairs]
    rw [Finset.offDiag_card, (hW4 w hw).2]
  have hsub : W.biUnion pairs ⊆ V.offDiag := by
    intro uv huv
    obtain ⟨w, _, huvw⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huvw
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hne⟩
  calc
    12 * W.card = ∑ w ∈ W, (pairs w).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (W.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ V.offDiag.card := Finset.card_le_card hsub
    _ = V.card * V.card - V.card := Finset.offDiag_card (s := V)
    _ = V.card * (V.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Exact 3D central-plane star degree cap: `3 * deg_W(v) ≤ |V| - 1`. -/
theorem central_plane_star_cap {V W : Finset (Fin 3 → ℝ)}
    (hVne0 : ∀ v ∈ V, v ≠ 0)
    (hVindep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4)
    (hWindep : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    {v : Fin 3 → ℝ} (hv : v ∈ V) :
    3 * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1 := by
  let stars : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) :=
    fun w => (V.filter (fun u => w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)).erase v
  have hdisj : ((W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)) : Set (Fin 3 → ℝ)).PairwiseDisjoint stars := by
    intro w1 hw1 w2 hw2 hne
    apply Finset.disjoint_left.mpr
    intro u hu1 hu2
    obtain ⟨huv, hu1f⟩ := Finset.mem_erase.mp hu1
    obtain ⟨_, hu2f⟩ := Finset.mem_erase.mp hu2
    have huV := (Finset.mem_filter.mp hu1f).1
    have hw1W := (Finset.mem_filter.mp hw1).1
    have hw2W := (Finset.mem_filter.mp hw2).1
    obtain ⟨t, ht⟩ := central_plane_unique_of_indep_pair (hVne0 v hv)
      (hVindep u huV v hv huv) (hW4 w2 hw2W).1
      (Finset.mem_filter.mp hu1f).2 (Finset.mem_filter.mp hw1).2
      (Finset.mem_filter.mp hu2f).2 (Finset.mem_filter.mp hw2).2
    exact hWindep w1 hw1W w2 hw2W hne t ht
  have hcard : ∀ w ∈ W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0),
      (stars w).card = 3 := by
    intro w hw
    dsimp only [stars]
    have hvmem : v ∈ V.filter (fun u => w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0) :=
      Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hw).2⟩
    rw [Finset.card_erase_of_mem hvmem, (hW4 w (Finset.mem_filter.mp hw).1).2]
  have hsub : (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).biUnion stars ⊆ V.erase v := by
    intro u hu
    obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨huv, huf⟩ := Finset.mem_erase.mp huw
    exact Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp huf).1⟩
  calc
    3 * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
        = ∑ w ∈ W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0), (stars w).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ((W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).biUnion stars).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (V.erase v).card := Finset.card_le_card hsub
    _ = V.card - 1 := Finset.card_erase_of_mem hv

/-- Exact 3D central-plane incidence double-counting: `∑ v ∈ V, deg_W(v) = 4 * |W|`. -/
theorem central_plane_sum_deg {V W : Finset (Fin 3 → ℝ)}
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) :
    ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 * W.card := by
  calc
    ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
        = ∑ v ∈ V, ∑ w ∈ W, if w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    _ = ∑ w ∈ W, ∑ v ∈ V, if w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ w ∈ W, (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := by
          refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
    _ = ∑ _w ∈ W, 4 := Finset.sum_congr rfl fun w hw => (hW4 w hw).2
    _ = 4 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cauchy-Schwarz 3D central-plane hinge energy:
`16 * |W|^2 ≤ |V| * ∑ v ∈ V, deg_W(v)^2`. -/
theorem central_plane_hinge_energy {V W : Finset (Fin 3 → ℝ)}
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) :
    16 * W.card ^ 2 ≤ V.card *
      ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ^ 2 := by
  let f : (Fin 3 → ℝ) → ℕ :=
    fun v => (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
  change 16 * W.card ^ 2 ≤ V.card * ∑ v ∈ V, f v ^ 2
  have hcs :
      (∑ v ∈ V, (f v : ℝ) * (1 : ℝ)) ^ 2 ≤
        (∑ v ∈ V, (f v : ℝ) ^ 2) * (∑ _v ∈ V, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq V (fun v => (f v : ℝ)) (fun _ => (1 : ℝ))
  have hsum : (∑ v ∈ V, (f v : ℝ)) = 4 * (W.card : ℝ) := by
    exact_mod_cast central_plane_sum_deg hW4
  have h1 : (∑ v ∈ V, (f v : ℝ) * (1 : ℝ)) = 4 * (W.card : ℝ) := by
    simpa only [mul_one] using hsum
  have h2 : (∑ _v ∈ V, (1 : ℝ) ^ 2) = (V.card : ℝ) := by simp
  rw [h1, h2] at hcs
  have hreal : (16 : ℝ) * (W.card : ℝ) ^ 2 ≤
      (V.card : ℝ) * ∑ v ∈ V, (f v : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hreal

/-- Main reduction: dyadic degree bucketing (`H1`) and pair-packing/energy dyadic sparsity (`H2`)
imply `OMA.R_Erdos101_erdos_101_R9.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9.H2 := by
  intro h1 h2 ε hε
  obtain ⟨c, hc, N1, hbuck⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 ε c hε hc
  refine ⟨max N1 N2, fun V W hN hVne0 hVindep hfive hW4 hWindep => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨B, D, hBV, hBcard, hDge, hDle, hBD, hBdeg⟩ :=
    hbuck V W ((le_max_left N1 N2).trans hN) hVne0 hVindep hW4 hWindep hgt
  have hle := hsparse V W B D ((le_max_right N1 N2).trans hN) hVne0 hVindep hfive hW4 hWindep
    (central_plane_pair_packing hVne0 hVindep hW4 hWindep)
    (central_plane_hinge_energy hW4)
    hBV hBcard hDge hDle hBD hBdeg
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R2
