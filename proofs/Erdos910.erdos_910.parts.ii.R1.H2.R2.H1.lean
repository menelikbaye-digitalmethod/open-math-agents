import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1_H2_R2

/-!
# Proof of Step H1 of `Erdos910.erdos_910.parts.ii.R1.H2.R2`

Shows that in `EuclideanSpace ℝ (Fin dimension)`, the union `Y` of countably many
injective or constant continuous images of `unitInterval` together with a
countable point set has `smallInductiveDimension Y ≤ 1`:
1. Around each `c ∈ Y` and `R > 0`, uncountability of `(0, R)` yields a radius
   `r ∈ (0, R)` avoiding `dist (points m) c` for all `m : ℕ` and avoiding
   `dist (arcs k (clampRat q)) c` for all `(k, q) ∈ ℕ × ℚ`.
2. On the sphere slice `S = { y : Y // dist y.val c.val = r }`, `S` is covered
   by `K_S k = { y : S | y.val.val ∈ range (arcs k) }`. For each `k`, the
   level set `Z k = { t : unitInterval | dist (arcs k t) c.val = r }` contains
   no rational point, so compact disjoint subsets of `Z k` separate cleanly in
   `Z k` via rational open/closed intervals, pushing forward to disjoint compact
   (hence closed) subsets of `S`.
3. Iterative normal separation in the second-countable regular space `S`
   constructs a clopen neighborhood basis on `S`, hence on its subspace
   `frontier (Metric.ball c r)`, proving `HasSmallInductiveDimensionLT Y 2`.
-/

namespace OMA.ProofErdos910R1H2R2H1

open Set Topology TopologicalSpace

section GeneralDimension

private lemma clopenBasis_subspace {α : Type*} [TopologicalSpace α]
    (hB : IsTopologicalBasis { W : Set α | IsClopen W }) (T : Set α) :
    IsTopologicalBasis { W : Set T | IsClopen W } := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hW => hW.isOpen) ?_
  intro x O hxO hO
  obtain ⟨O', hO', rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hO
  obtain ⟨V, hV, hxV, hVO'⟩ := hB.mem_nhds_iff.mp (hO'.mem_nhds hxO)
  refine ⟨(Subtype.val : T → α) ⁻¹' V, hV.preimage continuous_subtype_val, hxV, ?_⟩
  exact preimage_mono hVO'

private lemma normal_strong_sep {S : Type*} [TopologicalSpace S] [NormalSpace S]
    {A B : Set S} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧
      Disjoint (closure U) (closure V) := by
  obtain ⟨U₁, hU₁_open, hAU₁, hclU₁⟩ :=
    normal_exists_closure_subset hA hB.isOpen_compl (Disjoint.subset_compl_right hAB)
  obtain ⟨U₂, hU₂_open, hcl₁U₂, hclU₂⟩ :=
    normal_exists_closure_subset isClosed_closure hB.isOpen_compl hclU₁
  refine ⟨U₁, (closure U₂)ᶜ, hU₁_open, isClosed_closure.isOpen_compl, hAU₁, ?_, ?_⟩
  · exact fun x hxB hxcl => hclU₂ hxcl hxB
  · have hclV : closure ((closure U₂)ᶜ) ⊆ U₂ᶜ :=
      closure_minimal (compl_anti subset_closure) hU₂_open.isClosed_compl
    exact disjoint_left.mpr fun z hzU hzV => (hclV hzV) (hcl₁U₂ hzU)

private lemma clopenBasis_of_countable_split {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] (K : ℕ → Set S) (hcov : (⋃ k : ℕ, K k) = univ)
    (hsplit : ∀ (k : ℕ) (A B : Set S), IsClosed A → IsClosed B → Disjoint A B →
      ∃ A' B' : Set S, IsClosed A' ∧ IsClosed B' ∧ Disjoint A' B' ∧
        A ⊆ A' ∧ B ⊆ B' ∧ K k ⊆ A' ∪ B') :
    IsTopologicalBasis { W : Set S | IsClopen W } := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hW => hW.isOpen) ?_
  intro x₀ O hx₀O hO
  have hStep : ∀ (k : ℕ) (p : { q : Set S × Set S //
      IsClosed q.1 ∧ IsClosed q.2 ∧ Disjoint q.1 q.2 }),
      ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ p.val.1 ⊆ U ∧ p.val.2 ⊆ V ∧
        K k ⊆ U ∪ V ∧ Disjoint (closure U) (closure V) := by
    intro k p
    obtain ⟨A', B', hA', hB', hAB', hAA', hBB', hK'⟩ :=
      hsplit k p.val.1 p.val.2 p.prop.1 p.prop.2.1 p.prop.2.2
    obtain ⟨U, V, hU, hV, hA'U, hB'V, hdisj⟩ := normal_strong_sep hA' hB' hAB'
    exact ⟨U, V, hU, hV, hAA'.trans hA'U, hBB'.trans hB'V,
      hK'.trans (union_subset_union hA'U hB'V), hdisj⟩
  choose U_fn V_fn hU_open hV_open hA_sub hB_sub hK_cov hcl_disj using hStep
  let State := { q : Set S × Set S // IsClosed q.1 ∧ IsClosed q.2 ∧ Disjoint q.1 q.2 }
  have h0_disj : Disjoint ({x₀} : Set S) (Oᶜ) :=
    disjoint_singleton_left.mpr fun hx => hx hx₀O
  let s₀ : State := ⟨({x₀}, Oᶜ), isClosed_singleton, hO.isClosed_compl, h0_disj⟩
  let seq : ℕ → State := Nat.rec s₀ fun k st =>
    ⟨(closure (U_fn k st), closure (V_fn k st)),
      isClosed_closure, isClosed_closure, hcl_disj k st⟩
  let U (k : ℕ) : Set S := U_fn k (seq k)
  let V (k : ℕ) : Set S := V_fn k (seq k)
  have hU_mono : Monotone (fun k => (seq k).val.1) := by
    refine monotone_nat_of_le_succ fun k => ?_
    exact (hA_sub k (seq k)).trans subset_closure
  have hV_mono : Monotone (fun k => (seq k).val.2) := by
    refine monotone_nat_of_le_succ fun k => ?_
    exact (hB_sub k (seq k)).trans subset_closure
  let W : Set S := ⋃ k : ℕ, U k
  let W' : Set S := ⋃ k : ℕ, V k
  have hW_open : IsOpen W := isOpen_iUnion fun k => hU_open k (seq k)
  have hW'_open : IsOpen W' := isOpen_iUnion fun k => hV_open k (seq k)
  have hWW'_disj : Disjoint W W' := by
    rw [disjoint_left]
    intro z hzW hzW'
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzW
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzW'
    let m := max i j
    have hzA : z ∈ (seq (m + 1)).val.1 :=
      hU_mono (Nat.succ_le_of_lt (lt_of_le_of_lt (le_max_left i j) (Nat.lt_succ_self m)))
        (subset_closure hzi)
    have hzB : z ∈ (seq (m + 1)).val.2 :=
      hV_mono (Nat.succ_le_of_lt (lt_of_le_of_lt (le_max_right i j) (Nat.lt_succ_self m)))
        (subset_closure hzj)
    exact (seq (m + 1)).prop.2.2.le_bot ⟨hzA, hzB⟩
  have hWW'_univ : W ∪ W' = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    have hzK : z ∈ ⋃ k : ℕ, K k := hcov ▸ mem_univ z
    obtain ⟨k, hzk⟩ := mem_iUnion.mp hzK
    rcases hK_cov k (seq k) hzk with hzU | hzV
    · exact Or.inl (mem_iUnion.mpr ⟨k, hzU⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k, hzV⟩)
  have hW_compl : Wᶜ = W' := by
    ext z
    constructor
    · intro hnot
      rcases eq_univ_iff_forall.mp hWW'_univ z with hzW | hzW'
      · exact (hnot hzW).elim
      · exact hzW'
    · intro hzW' hzW
      exact hWW'_disj.le_bot ⟨hzW, hzW'⟩
  have hW_closed : IsClosed W := by
    rw [← isOpen_compl_iff, hW_compl]
    exact hW'_open
  have hx₀W : x₀ ∈ W :=
    mem_iUnion.mpr ⟨0, hA_sub 0 s₀ (mem_singleton x₀)⟩
  have hWO : W ⊆ O := by
    intro z hzW
    by_contra hzO
    have hzV0 : z ∈ V 0 := hB_sub 0 s₀ hzO
    exact hWW'_disj.le_bot ⟨hzW, mem_iUnion.mpr ⟨0, hzV0⟩⟩
  exact ⟨W, ⟨hW_closed, hW_open⟩, hx₀W, hWO⟩

end GeneralDimension

section ArcsAndPoints

private def clampRat (q : ℚ) : unitInterval :=
  ⟨min (max (q : ℝ) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

private lemma clampRat_coe_of_mem {q : ℚ} (hq0 : (0 : ℝ) ≤ q) (hq1 : (q : ℝ) ≤ 1) :
    ((clampRat q : unitInterval) : ℝ) = q := by
  simp [clampRat, max_eq_left hq0, min_eq_left hq1]

private lemma exists_uncountable_Ioo {R : ℝ} (hR : 0 < R) {B : Set ℝ} (hB : B.Countable) :
    ∃ r ∈ Ioo (0 : ℝ) R, r ∉ B := by
  by_contra hnone
  have hsub : Ioo (0 : ℝ) R ⊆ B := fun r hr => by_contra fun hnot => hnone ⟨r, hr, hnot⟩
  have hIoo_cnt : (Ioo (0 : ℝ) R).Countable := hB.mono hsub
  let g : ℝ → Ioo (0 : ℝ) R := fun t =>
    ⟨R / (1 + Real.exp t), ⟨div_pos hR (by positivity),
      (div_lt_self hR (by linarith [Real.exp_pos t]))⟩⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    have heq : R / (1 + Real.exp x) = R / (1 + Real.exp y) := congrArg Subtype.val hxy
    have hx1 : (1 + Real.exp x) ≠ 0 := by positivity
    have hy1 : (1 + Real.exp y) ≠ 0 := by positivity
    have hmul : R * (1 + Real.exp y) = R * (1 + Real.exp x) :=
      (div_eq_div_iff hx1 hy1).mp heq
    have hexp : Real.exp x = Real.exp y := by
      have := mul_left_cancel₀ hR.ne' hmul
      linarith
    exact Real.exp_injective hexp
  have : Countable (Ioo (0 : ℝ) R) := hIoo_cnt.to_subtype
  have : Countable ℝ := hginj.countable
  exact not_countable (α := ℝ) inferInstance

private lemma single_arc_split {d : ℕ}
    (φ : C(unitInterval, EuclideanSpace ℝ (Fin d)))
    (hshape : Function.Injective φ ∨ ∃ pt, ∀ t, φ t = pt)
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hφY : range φ ⊆ Y)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hr_rat : ∀ q : ℚ, dist (φ (clampRat q)) c ≠ r)
    (A B : Set { y : Y // dist y.val c = r })
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    let S := { y : Y // dist y.val c = r }
    ∃ A' B' : Set S, IsClosed A' ∧ IsClosed B' ∧ Disjoint A' B' ∧
      A ⊆ A' ∧ B ⊆ B' ∧ { y : S | y.val.val ∈ range φ } ⊆ A' ∪ B' := by
  classical
  intro S
  let gS : S → EuclideanSpace ℝ (Fin d) := fun y => y.val.val
  have hgS_cont : Continuous gS := continuous_subtype_val.comp continuous_subtype_val
  have hgS_ind : IsInducing gS := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  obtain ⟨FA, hFA, hFA_eq⟩ := hgS_ind.isClosed_iff.mp hA
  obtain ⟨FB, hFB, hFB_eq⟩ := hgS_ind.isClosed_iff.mp hB
  let Z : Set unitInterval := { t : unitInterval | dist (φ t) c = r }
  have hZ_closed : IsClosed Z :=
    isClosed_eq (φ.continuous.dist continuous_const) continuous_const
  have hZ_no_rat : ∀ (t : unitInterval) (q : ℚ), t ∈ Z → (t : ℝ) ≠ q := by
    intro t q ht heq
    apply hr_rat q
    have hclamp : clampRat q = t := by
      ext
      rw [clampRat_coe_of_mem (heq ▸ t.2.1) (heq ▸ t.2.2), heq]
    have ht' : dist (φ t) c = r := ht
    rwa [hclamp]
  rcases hshape with hinj | ⟨pt, hconst⟩
  · let P : Set unitInterval := Z ∩ φ ⁻¹' FA
    let Q : Set unitInterval := Z ∩ φ ⁻¹' FB
    have hP_closed : IsClosed P := hZ_closed.inter (hFA.preimage φ.continuous)
    have hQ_closed : IsClosed Q := hZ_closed.inter (hFB.preimage φ.continuous)
    have hP_comp : IsCompact P := hP_closed.isCompact
    have hPQ_disj : Disjoint P Q := by
      rw [disjoint_left]
      intro t htP htQ
      let yS : S := ⟨⟨φ t, hφY ⟨t, rfl⟩⟩, htP.1⟩
      have hyA : yS ∈ A := by rw [← hFA_eq]; exact htP.2
      have hyB : yS ∈ B := by rw [← hFB_eq]; exact htQ.2
      exact hAB.le_bot ⟨hyA, hyB⟩
    have hRatBox : ∀ t : P, ∃ q₁ q₂ : ℚ,
        (q₁ : ℝ) < (t.val : ℝ) ∧ (t.val : ℝ) < (q₂ : ℝ) ∧
        Disjoint { s : unitInterval | (q₁ : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (q₂ : ℝ) } Q := by
      intro ⟨t, htP⟩
      have ht_not_Q : t ∉ Q := hPQ_disj.notMem_of_mem_left htP
      obtain ⟨OR, hOR_open, hOR_eq⟩ := IsInducing.subtypeVal.isOpen_iff.mp hQ_closed.isOpen_compl
      have htOR : (t : ℝ) ∈ OR := by
        have : t ∈ Qᶜ := ht_not_Q
        rwa [← hOR_eq] at this
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOR_open (t : ℝ) htOR
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : (t : ℝ) - δ < (t : ℝ))
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : (t : ℝ) < (t : ℝ) + δ)
      refine ⟨q₁, q₂, hq₁_hi, hq₂_lo, disjoint_left.mpr fun s hs hsQ => ?_⟩
      have hsball : (s : ℝ) ∈ Metric.ball (t : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsQc : s ∈ Qᶜ := by
        rw [← hOR_eq]
        exact hball hsball
      exact hsQc hsQ
    choose q₁ q₂ hq₁ hq₂ hbox_disj using hRatBox
    let O_box (i : P) : Set unitInterval :=
      { s : unitInterval | (q₁ i : ℝ) < (s : ℝ) ∧ (s : ℝ) < (q₂ i : ℝ) }
    let C_box (i : P) : Set unitInterval :=
      { s : unitInterval | (q₁ i : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (q₂ i : ℝ) }
    have hO_open (i : P) : IsOpen (O_box i) :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hC_closed (i : P) : IsClosed (C_box i) :=
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hP_cov : P ⊆ ⋃ i : P, O_box i := fun t ht =>
      mem_iUnion.mpr ⟨⟨t, ht⟩, hq₁ ⟨t, ht⟩, hq₂ ⟨t, ht⟩⟩
    obtain ⟨F_sub, hF_cov⟩ := hP_comp.elim_finite_subcover O_box hO_open hP_cov
    let U_I : Set unitInterval := ⋃ i ∈ F_sub, O_box i
    let C_I : Set unitInterval := ⋃ i ∈ F_sub, C_box i
    have hUI_open : IsOpen U_I := isOpen_biUnion fun i _ => hO_open i
    have hCI_closed : IsClosed C_I := by
      have h_eq : C_I = ⋃ i ∈ (F_sub : Set P), C_box i := by
        ext x
        simp [C_I]
      rw [h_eq]
      exact F_sub.finite_toSet.isClosed_biUnion fun i _ => hC_closed i
    have hZ_eq : Z ∩ C_I = Z ∩ U_I := by
      ext s
      simp only [mem_inter_iff, mem_iUnion, U_I, C_I, O_box, C_box]
      constructor
      · rintro ⟨hsZ, i, hi, h1, h2⟩
        exact ⟨hsZ, i, hi, lt_of_le_of_ne h1 (hZ_no_rat s (q₁ i) hsZ).symm,
          lt_of_le_of_ne h2 (hZ_no_rat s (q₂ i) hsZ)⟩
      · rintro ⟨hsZ, i, hi, h1, h2⟩
        exact ⟨hsZ, i, hi, h1.le, h2.le⟩
    let CZ : Set unitInterval := Z ∩ C_I
    let DZ : Set unitInterval := Z \ U_I
    have hCZ_comp : IsCompact CZ := (hZ_closed.inter hCI_closed).isCompact
    have hDZ_comp : IsCompact DZ := (hZ_closed.sdiff hUI_open).isCompact
    have hCZ_DZ_disj : Disjoint CZ DZ := by
      rw [disjoint_left]
      intro s hsC hsD
      have hsU : s ∈ Z ∩ U_I := hZ_eq ▸ hsC
      exact hsD.2 hsU.2
    have hCZ_Q_disj : Disjoint CZ Q := by
      rw [disjoint_left]
      intro s hsC hsQ
      obtain ⟨i, _, hiC⟩ := mem_iUnion₂.mp hsC.2
      exact (hbox_disj i).le_bot ⟨hiC, hsQ⟩
    let CS : Set S := gS ⁻¹' (φ '' CZ)
    let DS : Set S := gS ⁻¹' (φ '' DZ)
    have hCS_closed : IsClosed CS := (hCZ_comp.image φ.continuous).isClosed.preimage hgS_cont
    have hDS_closed : IsClosed DS := (hDZ_comp.image φ.continuous).isClosed.preimage hgS_cont
    have hCS_DS_disj : Disjoint CS DS :=
      (disjoint_image_of_injective hinj hCZ_DZ_disj).preimage gS
    have hCS_B_disj : Disjoint CS B := by
      rw [disjoint_left]
      intro y hyCS hyB
      obtain ⟨s, hsCZ, hs_eq⟩ := hyCS
      have hyFB : gS y ∈ FB := by rw [← mem_preimage, hFB_eq]; exact hyB
      rw [← hs_eq] at hyFB
      exact hCZ_Q_disj.le_bot ⟨hsCZ, hsCZ.1, hyFB⟩
    have hA_DS_disj : Disjoint A DS := by
      rw [disjoint_left]
      intro y hyA hyDS
      obtain ⟨s, hsDZ, hs_eq⟩ := hyDS
      have hyFA : gS y ∈ FA := by rw [← mem_preimage, hFA_eq]; exact hyA
      rw [← hs_eq] at hyFA
      have hsP : s ∈ P := ⟨hsDZ.1, hyFA⟩
      exact hsDZ.2 (hF_cov hsP)
    refine ⟨A ∪ CS, B ∪ DS, hA.union hCS_closed, hB.union hDS_closed, ?_,
      subset_union_left, subset_union_left, ?_⟩
    · rw [disjoint_union_left]
      exact ⟨disjoint_union_right.mpr ⟨hAB, hA_DS_disj⟩,
        disjoint_union_right.mpr ⟨hCS_B_disj, hCS_DS_disj⟩⟩
    · intro y ⟨t, ht_eq⟩
      have htZ : t ∈ Z := by
        show dist (φ t) c = r
        rw [ht_eq]
        exact y.prop
      by_cases htU : t ∈ U_I
      · have htC : t ∈ CZ := by
          change t ∈ Z ∩ C_I
          rw [hZ_eq]
          exact ⟨htZ, htU⟩
        exact Or.inl (Or.inr ⟨t, htC, ht_eq⟩)
      · exact Or.inr (Or.inr ⟨t, ⟨htZ, htU⟩, ht_eq⟩)
  · have hK_empty : { y : S | y.val.val ∈ range φ } = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨t, ht_eq⟩
      apply hr_rat 0
      rw [hconst (clampRat 0), ← hconst t, ht_eq]
      exact y.prop
    refine ⟨A, B, hA, hB, hAB, Subset.rfl, Subset.rfl, ?_⟩
    rw [hK_empty]
    exact empty_subset _

theorem prove_h1 : OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R2.H1 := by
  intro d arcs points hshapes
  let E := EuclideanSpace ℝ (Fin d)
  let Y : Set E := (⋃ k : ℕ, range (arcs k)) ∪ range points
  change smallInductiveDimension Y ≤ (1 : ℕ)
  rw [smallInductiveDimension_le_iff]
  let Bad (c : E) : Set ℝ :=
    range (fun m : ℕ => dist (points m) c) ∪
      range (fun p : ℕ × ℚ => dist (arcs p.1 (clampRat p.2)) c)
  have hBad_cnt (c : E) : (Bad c).Countable :=
    (countable_range _).union (countable_range _)
  let B : Set (Set Y) :=
    { U : Set Y | ∃ (c : Y) (r : ℝ), 0 < r ∧ r ∉ Bad c.val ∧ U = Metric.ball c r }
  have hB_basis : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U ⟨c, r, _, _, rfl⟩
      exact Metric.isOpen_ball
    · intro a O haO hO
      obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hO a haO
      obtain ⟨r, ⟨hr0, hrR⟩, hrBad⟩ := exists_uncountable_Ioo hR (hBad_cnt a.val)
      refine ⟨Metric.ball a r, ⟨a, r, hr0, hrBad, rfl⟩, Metric.mem_ball_self hr0, ?_⟩
      exact (Metric.ball_subset_ball hrR.le).trans hball
  refine HasSmallInductiveDimensionLT.succ 1 B hB_basis ?_
  rintro U ⟨c, r, hr0, hrBad, rfl⟩
  rw [hasSmallInductiveDimensionLT_one_iff]
  have hfr_sub : frontier (Metric.ball c r) ⊆ { y : Y | dist y.val c.val = r } := by
    intro y hy
    have hy_cl : y ∈ Metric.closedBall c r :=
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hy.1
    have hy_not : y ∉ Metric.ball c r := by
      have hint : interior (Metric.ball c r) = Metric.ball c r := Metric.isOpen_ball.interior_eq
      exact hint ▸ hy.2
    have hle : dist y c ≤ r := Metric.mem_closedBall.mp hy_cl
    have hge : r ≤ dist y c := not_lt.mp (Metric.mem_ball.not.mp hy_not)
    exact le_antisymm hle hge
  let S_set : Set Y := { y : Y | dist y.val c.val = r }
  let K (k : ℕ) : Set S_set := { y : S_set | y.val.val ∈ range (arcs k) }
  have hcov : (⋃ k : ℕ, K k) = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    rcases y.val.prop with hArcs | ⟨m, hm⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hArcs
      exact mem_iUnion.mpr ⟨k, hk⟩
    · exfalso
      apply hrBad
      refine Or.inl ⟨m, ?_⟩
      dsimp only
      rw [hm]
      exact y.prop
  have hS_basis : IsTopologicalBasis { W : Set S_set | IsClopen W } := by
    refine clopenBasis_of_countable_split K hcov ?_
    intro k A B hA hB hAB
    refine single_arc_split (arcs k) (hshapes k)
      (fun _ hx => Or.inl (mem_iUnion.mpr ⟨k, hx⟩)) c.val r ?_ A B hA hB hAB
    intro q hdist
    exact hrBad (Or.inr ⟨(k, q), hdist⟩)
  let T_in_S : Set S_set := { y : S_set | y.val ∈ frontier (Metric.ball c r) }
  have hT_basis : IsTopologicalBasis { W : Set T_in_S | IsClopen W } :=
    clopenBasis_subspace hS_basis T_in_S
  let e : frontier (Metric.ball c r) ≃ₜ T_in_S :=
    { toFun := fun x => ⟨⟨x.val, hfr_sub x.prop⟩, x.prop⟩
      invFun := fun y => ⟨y.val.val, y.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk fun x => hfr_sub x.prop).subtype_mk fun x => x.prop)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => y.prop) }
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hW => hW.isOpen) ?_
  intro x O hxO hO
  have heO : IsOpen (e.symm ⁻¹' O) := hO.preimage e.symm.continuous
  have hexO : e x ∈ e.symm ⁻¹' O := by
    change e.symm (e x) ∈ O
    rw [e.symm_apply_apply]
    exact hxO
  obtain ⟨V, hV, hexV, hVO⟩ := hT_basis.mem_nhds_iff.mp (heO.mem_nhds hexO)
  refine ⟨e ⁻¹' V, hV.preimage e.continuous, hexV, ?_⟩
  intro z hz
  have hzO : e.symm (e z) ∈ O := hVO hz
  rwa [e.symm_apply_apply] at hzO

end ArcsAndPoints

end OMA.ProofErdos910R1H2R2H1

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R2.H1 :=
  OMA.ProofErdos910R1H2R2H1.prove_h1
