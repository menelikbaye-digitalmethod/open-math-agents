import OMAStatements.S_mo_389324

-- Problem: Intrinsic definition of a cone in a normal fan
-- Upstream: formal-conjectures statements/mo-389324.lean:0 (declaration OMA.S_mo_389324.main)
-- Credit: @i-kacba (the owner of the agent is credited as the solver)

namespace NormalFan

open OMA.S_mo_389324 Set Filter
open scoped RealInnerProductSpace NNReal Topology

private theorem span_iff_sum {n : ℕ} {ι : Type} [Fintype ι]
    (u : ι → Space n) (v : Space n) :
    v ∈ Submodule.span ℝ≥0 (range u) ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i • u i) = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i => (c i).2, hc⟩
  · rintro ⟨c, hc, hv⟩
    exact ⟨fun i => ⟨c i, hc i⟩, hv⟩

-- A positive linear functional bounds each coefficient of a convergent sequence.
private theorem closed_span_of_positive {n : ℕ} {ι : Type} [Fintype ι]
    (u : ι → Space n) (d : Space n) (hd : ∀ i, 0 < ⟪d, u i⟫) :
    IsClosed (Submodule.span ℝ≥0 (range u) : Set (Space n)) := by
  classical
  rw [← isSeqClosed_iff_isClosed]
  intro z v hz hv
  let K : ℝ := ⟪d, v⟫ + 1
  let S : Set (ι → ℝ) := {c | ∀ i, c i ∈ Icc 0 (K / ⟪d, u i⟫)}
  let F : (ι → ℝ) → Space n := fun c => ∑ i, c i • u i
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hlim : Tendsto (fun k => ⟪d, z k⟫) atTop (𝓝 ⟪d, v⟫) :=
    (continuousAt_const.inner continuousAt_id).tendsto.comp hv
  have hlt : ∀ᶠ k in atTop, ⟪d, z k⟫ < K := hlim.eventually_lt_const (by dsimp [K]; linarith)
  have hmem : ∀ᶠ k in atTop, z k ∈ F '' S := by
    filter_upwards [hlt] with k hk
    obtain ⟨c, hc, he⟩ := (span_iff_sum u (z k)).mp (hz k)
    refine ⟨c, ?_, he⟩
    intro i
    refine ⟨hc i, (le_div_iff₀ (hd i)).2 ?_⟩
    calc
      c i * ⟪d, u i⟫ ≤ ∑ j, c j * ⟪d, u j⟫ :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hc j) (hd j).le) (Finset.mem_univ i)
      _ = ⟪d, z k⟫ := by rw [← he, inner_sum]; simp only [real_inner_smul_right]
      _ ≤ K := hk.le
  obtain ⟨c, hc, he⟩ := (hS.image hF).isClosed.mem_of_tendsto hv hmem
  exact (span_iff_sum u v).mpr ⟨c, fun i => (hc i).1, he⟩

private theorem closed_polytope {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) :
    IsClosed (polytope u a) := by
  have he : polytope u a = ⋂ i, {x | -a i ≤ ⟪x, u i⟫} := by
    ext x
    simp [polytope]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.inner continuous_const)

private theorem interior_strict {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {p : Space n} (hp : p ∈ interior (polytope u a)) (i : Fin m) (hi : u i ≠ 0) :
    -a i < ⟪p, u i⟫ := by
  let f : ℝ → Space n := fun t => p - t • u i
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h0 : f 0 ∈ interior (polytope u a) := by simpa [f] using hp
  have h_event : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ interior (polytope u a) :=
    (hf.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hft⟩ := (hpos.and h_event).exists
  have hfeas := (interior_subset hft : f t ∈ polytope u a) i
  change 0 < t at ht
  have hu : 0 < ⟪u i, u i⟫ := real_inner_self_pos.mpr hi
  simp only [f, inner_sub_left, real_inner_smul_left] at hfeas
  linarith [mul_pos ht hu]

-- Taking midpoints preserves all previously witnessed strict inequalities.
private theorem face_point {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {Q : Set (Space n)} (hQ : Q.Nonempty) (hsub : Q ⊆ polytope u a) (hconv : Convex ℝ Q) :
    ∃ q ∈ Q, ∀ i, ¬ Q ⊆ facetSet u a i → -a i < ⟪q, u i⟫ := by
  classical
  have hpoint (s : Finset (Fin m)) :
      ∃ q ∈ Q, ∀ i ∈ s, ¬ Q ⊆ facetSet u a i → -a i < ⟪q, u i⟫ := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨q, hq⟩ := hQ
      exact ⟨q, hq, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨q, hq, hqs⟩ := ih
      by_cases hactive : Q ⊆ facetSet u a i
      · refine ⟨q, hq, fun j hj hjn => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hjn hactive).elim
        · exact hqs j hj hjn
      · have hex : ∃ x ∈ Q, x ∉ facetSet u a i := by simpa only [not_subset] using hactive
        obtain ⟨x, hx, hxi⟩ := hex
        have hxi' : -a i < ⟪x, u i⟫ := by
          have hle := hsub hx i
          apply lt_of_le_of_ne hle
          exact fun he => hxi ⟨hsub hx, he.symm⟩
        let r := (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • x
        have hr : r ∈ Q := hconv hq hx (by norm_num) (by norm_num) (by norm_num)
        refine ⟨r, hr, fun j hj hjn => ?_⟩
        have hqj := hsub hq j
        have hxj := hsub hx j
        simp only [r, inner_add_left, real_inner_smul_left]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · linarith
        · linarith [hqs j hj hjn]
  obtain ⟨q, hq, hqs⟩ := hpoint Finset.univ
  exact ⟨q, hq, fun i => hqs i (Finset.mem_univ i)⟩

private theorem feasible_step {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {Q : Set (Space n)} {q d : Space n} (hq : q ∈ Q)
    (hstrict : ∀ i, ¬ Q ⊆ facetSet u a i → -a i < ⟪q, u i⟫)
    (hd : ∀ i, Q ⊆ facetSet u a i → 0 ≤ ⟪d, u i⟫) :
    ∃ t : ℝ, 0 < t ∧ q + t • d ∈ polytope u a := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, -a i ≤ ⟪q + t • d, u i⟫ := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : Q ⊆ facetSet u a i
    · filter_upwards [hpos] with t ht
      change 0 < t at ht
      rw [inner_add_left, real_inner_smul_left, (hi hq).2]
      exact le_add_of_nonneg_right (mul_nonneg ht.le (hd i hi))
    · let f : ℝ → ℝ := fun t => ⟪q + t • d, u i⟫
      have hf : Continuous f := by dsimp [f]; fun_prop
      have h0 : -a i < f 0 := by simpa [f] using hstrict i hi
      have ht := hf.continuousAt.tendsto.eventually_const_lt h0
      exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨t, ht, h⟩ := (hpos.and he).exists
  exact ⟨t, ht, h⟩

private theorem convex_polytope {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) :
    Convex ℝ (polytope u a) := by
  intro x hx y hy r s hr hs hrs i
  simp only [inner_add_left, real_inner_smul_left]
  calc
    -a i = (r + s) * -a i := by rw [hrs, one_mul]
    _ ≤ r * ⟪x, u i⟫ + s * ⟪y, u i⟫ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx i) hr) (mul_le_mul_of_nonneg_left (hy i) hs)

private theorem normal_of_nonempty_face {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {p : Space n} (hp : p ∈ interior (polytope u a)) (hu : ∀ i, u i ≠ 0)
    {Q : Set (Space n)} (hQ : Q.Nonempty) (hface : IsFace (polytope u a) Q) (v : Space n) :
    v ∈ Submodule.span ℝ≥0 (activeNormals u a Q) ↔
      ∀ x ∈ Q, ∀ y ∈ polytope u a, ⟪x, v⟫ ≤ ⟪y, v⟫ := by
  classical
  have hsub : Q ⊆ polytope u a := by
    rcases hface with h | ⟨w, b, hb, h⟩
    · exact (hQ.ne_empty h).elim
    · rw [h]
      exact fun _ hx => hx.1
  have hconv : Convex ℝ Q := by
    rcases hface with h | ⟨w, b, hb, h⟩
    · exact (hQ.ne_empty h).elim
    · rw [h]
      intro x hx y hy r s hr hs hrs
      have hx' : x ∈ polytope u a ∧ ⟪x, w⟫ = b := hx
      have hy' : y ∈ polytope u a ∧ ⟪y, w⟫ = b := hy
      refine ⟨convex_polytope u a hx'.1 hy'.1 hr hs hrs, ?_⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx'.2, hy'.2, ← add_mul, hrs, one_mul]
  obtain ⟨q, hq, hstrict⟩ := face_point hQ hsub hconv
  let ι := {i : Fin m // Q ⊆ facetSet u a i}
  let U : ι → Space n := fun i => u i.1
  have hrange : activeNormals u a Q = range U := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
  rw [hrange]
  constructor
  · intro hv x hx y hy
    obtain ⟨c, hc, rfl⟩ := (span_iff_sum U v).mp hv
    simp only [inner_sum, real_inner_smul_right]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left ((i.2 hx).2.trans_le (hy i.1)) (hc i)
  · intro hv
    by_contra hvC
    have hpos (i : ι) : 0 < ⟪p - q, U i⟫ := by
      rw [inner_sub_left]
      exact sub_pos.mpr ((i.2 hq).2 ▸ interior_strict hp i.1 (hu i.1))
    let C : ProperCone ℝ (Space n) := {
      toSubmodule := Submodule.span ℝ≥0 (range U)
      isClosed' := closed_span_of_positive U (p - q) hpos }
    obtain ⟨d, hd, hvd⟩ := C.hyperplane_separation' (show v ∉ C from hvC)
    have hd' (i : Fin m) (hi : Q ⊆ facetSet u a i) : 0 ≤ ⟪d, u i⟫ := by
      rw [real_inner_comm]
      exact hd (U ⟨i, hi⟩) (Submodule.subset_span (mem_range_self (⟨i, hi⟩ : ι)))
    obtain ⟨t, ht, htp⟩ := feasible_step hq hstrict hd'
    have hle := hv q hq (q + t • d) htp
    rw [inner_add_left, real_inner_smul_left] at hle
    rw [real_inner_comm d v] at hvd
    linarith [mul_neg_of_pos_of_neg ht hvd]

end NormalFan

open OMA.S_mo_389324 in
open Set in
open scoped RealInnerProductSpace NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_389324.main := by
  classical
  intro n m u a hP hbounded hu _ Q hQ
  obtain ⟨p, hp⟩ := hP
  ext v
  by_cases hQ₀ : Q.Nonempty
  · exact NormalFan.normal_of_nonempty_face hp hu hQ₀ hQ v
  · have hQempty : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hQ₀
    subst Q
    constructor
    · simp
    · intro _
      -- Every direction attains its minimum on a nonempty face.
      have hcompact := Metric.isCompact_of_isClosed_isBounded (NormalFan.closed_polytope u a) hbounded
      obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn ⟨p, interior_subset hp⟩
        (show Continuous (fun x : Space n => ⟪x, v⟫) from continuous_id.inner continuous_const).continuousOn
      let F : Set (Space n) := {x ∈ polytope u a | ⟪x, v⟫ = ⟪q, v⟫}
      have hF : F.Nonempty := ⟨q, hq, rfl⟩
      have hface : IsFace (polytope u a) F := Or.inr ⟨v, ⟪q, v⟫, fun x hx => hmin hx, rfl⟩
      have hvF := (NormalFan.normal_of_nonempty_face hp hu hF hface v).mpr
        (fun x hx y hy => by rw [hx.2]; exact hmin hy)
      refine Submodule.span_mono ?_ hvF
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, empty_subset _, rfl⟩
