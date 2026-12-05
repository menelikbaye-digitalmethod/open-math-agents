import OMAStatements.S_mo_503633

open TopologicalSpace Filter Set
open scoped Topology

namespace OMA.S_mo_503633_Proof

private abbrev K := ℝ → Bool

private abbrev SpaceX :=
  { p : K × ℝ × ℝ // p.1 ≠ (fun _ => false) ∨ Irrational p.2.1 }

private lemma continuous_to_unitInterval_val {α : Type*} [TopologicalSpace α]
    {f : α → unitInterval} (hf : Continuous f) :
    Continuous (fun x => (f x : ℝ)) :=
  continuous_subtype_val.comp hf

private lemma exists_finite_pi_lt {f : SpaceX → unitInterval} (hf : Continuous f)
    {s t : ℝ} (hs : Irrational s) (h0 : (f ⟨((fun _ => false), s, t), Or.inr hs⟩ : ℝ) < 1 / 3) :
    ∃ I : Set ℝ, I.Finite ∧
      ∀ z : K, (∀ r ∈ I, z r = false) → (f ⟨(z, s, t), Or.inr hs⟩ : ℝ) < 1 / 3 := by
  let g : K → ℝ := fun z => (f ⟨(z, s, t), Or.inr hs⟩ : ℝ)
  have hg : Continuous g := by
    refine (continuous_to_unitInterval_val hf).comp ?_
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hmem : g ⁻¹' Iio (1 / 3 : ℝ) ∈ 𝓝 (fun _ : ℝ => false) :=
    hg.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, hIfin, u, hu, hsub⟩
  refine ⟨I, hIfin, fun z hz => ?_⟩
  apply hsub
  intro r hr
  rw [hz r hr]
  exact mem_of_mem_nhds (hu r)

private lemma exists_finite_pi_gt {f : SpaceX → unitInterval} (hf : Continuous f)
    {s t : ℝ} (hs : Irrational s) (h1 : (2 / 3 : ℝ) < (f ⟨((fun _ => false), s, t), Or.inr hs⟩ : ℝ)) :
    ∃ I : Set ℝ, I.Finite ∧
      ∀ z : K, (∀ r ∈ I, z r = false) → (2 / 3 : ℝ) < (f ⟨(z, s, t), Or.inr hs⟩ : ℝ) := by
  let g : K → ℝ := fun z => (f ⟨(z, s, t), Or.inr hs⟩ : ℝ)
  have hg : Continuous g := by
    refine (continuous_to_unitInterval_val hf).comp ?_
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hmem : g ⁻¹' Ioi (2 / 3 : ℝ) ∈ 𝓝 (fun _ : ℝ => false) :=
    hg.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds h1)
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, hIfin, u, hu, hsub⟩
  refine ⟨I, hIfin, fun z hz => ?_⟩
  apply hsub
  intro r hr
  rw [hz r hr]
  exact mem_of_mem_nhds (hu r)

private theorem main_proof :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      ∀ 𝓑 : Set (Set X), IsTopologicalBasis 𝓑 →
        ∃ U ∈ 𝓑, ∃ F : Set X, IsClosed F ∧ closure U ∩ F = ∅ ∧
          ¬ OMA.S_mo_503633.CompletelySeparated U F := by
  refine ⟨SpaceX, inferInstance, inferInstance, ?_⟩
  intro 𝓑 h𝓑
  let z0 : K := fun _ => false
  let p0 : SpaceX := ⟨(z0, Real.sqrt 2, 0), Or.inr irrational_sqrt_two⟩
  let W : Set SpaceX := { x | x.1.2.2 < 1 }
  have hW_open : IsOpen W :=
    isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hp0_W : p0 ∈ W := by
    show (0 : ℝ) < 1
    norm_num
  rcases h𝓑.exists_subset_of_mem_open hp0_W hW_open with ⟨U, hU_mem, hp0_U, hU_sub⟩
  have hU_open : IsOpen U := h𝓑.isOpen hU_mem
  rw [isOpen_induced_iff] at hU_open
  rcases hU_open with ⟨V, hV_open, hV_eq⟩
  have hline_cont : Continuous (fun s : ℝ => (z0, s, (0 : ℝ))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hV_nhds : (fun s : ℝ => (z0, s, (0 : ℝ))) ⁻¹' V ∈ 𝓝 (Real.sqrt 2) := by
    refine hline_cont.continuousAt.preimage_mem_nhds (hV_open.mem_nhds ?_)
    have : p0 ∈ Subtype.val ⁻¹' V := by rwa [hV_eq]
    exact this
  rw [Metric.mem_nhds_iff] at hV_nhds
  rcases hV_nhds with ⟨ε, hε_pos, hε_sub⟩
  rcases exists_rat_btwn (show Real.sqrt 2 - ε < Real.sqrt 2 by linarith) with ⟨q, hq_lo, hq_hi⟩
  rcases exists_nat_gt (Real.sqrt 2 / (Real.sqrt 2 - (q : ℝ))) with ⟨m, hm⟩
  let s : ℕ → ℝ := fun n => (q : ℝ) + Real.sqrt 2 / ((m + n + 1 : ℕ) : ℝ)
  have hs_irr : ∀ n : ℕ, Irrational (s n) := by
    intro n
    have hpos : ((m + n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hdiv : Irrational (Real.sqrt 2 / (((m + n + 1 : ℕ) : ℚ) : ℝ)) :=
      irrational_sqrt_two.div_ratCast hpos
    simpa [s] using hdiv.ratCast_add q
  have hs_gt_q : ∀ n : ℕ, (q : ℝ) < s n := by
    intro n
    dsimp [s]
    have h1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by positivity
    linarith [div_pos h1 h2]
  have hs_lt_sqrt : ∀ n : ℕ, s n < Real.sqrt 2 := by
    intro n
    dsimp [s]
    have hdiff : (0 : ℝ) < Real.sqrt 2 - (q : ℝ) := by linarith
    have hm' : Real.sqrt 2 / (Real.sqrt 2 - (q : ℝ)) < ((m + n + 1 : ℕ) : ℝ) := by
      have hmn : (m : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + n + 1)
      linarith
    have hmn_pos : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by positivity
    have hdiv : Real.sqrt 2 / ((m + n + 1 : ℕ) : ℝ) < Real.sqrt 2 - (q : ℝ) := by
      rw [div_lt_iff₀ hmn_pos]
      have := (div_lt_iff₀ hdiff).mp hm'
      linarith
    linarith
  have hs_in_U : ∀ n : ℕ, (⟨(z0, s n, 0), Or.inr (hs_irr n)⟩ : SpaceX) ∈ U := by
    intro n
    rw [← hV_eq]
    apply hε_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs_gt_q n, hs_lt_sqrt n]
  have hs_tendsto : Tendsto s atTop (𝓝 (q : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => ((m + n + 1 : ℕ) : ℝ)) atTop atTop := by
      have : (fun n : ℕ => ((m + n + 1 : ℕ) : ℝ)) = fun n : ℕ => (n : ℝ) + ((m + 1 : ℕ) : ℝ) := by
        ext n; push_cast; ring
      rw [this]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => Real.sqrt 2 / ((m + n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa [s] using tendsto_const_nhds.add h2
  have hcl_le_one : ∀ x ∈ closure U, x.1.2.2 ≤ 1 := by
    have hclosed : IsClosed { x : SpaceX | x.1.2.2 ≤ 1 } :=
      isClosed_le (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hsub : U ⊆ { x : SpaceX | x.1.2.2 ≤ 1 } := fun x hx =>
      le_of_lt (show x.1.2.2 < 1 from hU_sub hx)
    exact closure_minimal hsub hclosed
  let S : ℕ → Set ℝ := fun n => { t : ℝ | (⟨(z0, s n, t), Or.inr (hs_irr n)⟩ : SpaceX) ∈ closure U }
  have hS_closed : ∀ n, IsClosed (S n) := by
    intro n
    have hcont : Continuous (fun t : ℝ => (⟨(z0, s n, t), Or.inr (hs_irr n)⟩ : SpaceX)) := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact isClosed_closure.preimage hcont
  have hS_nonempty : ∀ n, (S n).Nonempty := fun n => ⟨0, subset_closure (hs_in_U n)⟩
  have hS_bdd : ∀ n, BddAbove (S n) := fun n => ⟨1, fun t ht => hcl_le_one _ ht⟩
  let b : ℕ → ℝ := fun n => sSup (S n)
  have hb_mem : ∀ n, b n ∈ S n := fun n => (hS_closed n).csSup_mem (hS_nonempty n) (hS_bdd n)
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n => le_csSup (hS_bdd n) (subset_closure (hs_in_U n))
  have hb_le_one : ∀ n, b n ≤ 1 := fun n => csSup_le (hS_nonempty n) (fun t ht => hcl_le_one _ ht)
  let p : ℕ → SpaceX := fun n => ⟨(z0, s n, b n + 1 / ((n + 1 : ℕ) : ℝ)), Or.inr (hs_irr n)⟩
  let F : Set SpaceX := range p
  have hF_closed : IsClosed F := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxz : x.1.1 = z0
    · have hx_irr : Irrational x.1.2.1 := x.2.resolve_left (not_not.mpr hxz)
      have hx_ne_q : x.1.2.1 ≠ (q : ℝ) := hx_irr.ne_rat q
      set δ : ℝ := |x.1.2.1 - (q : ℝ)| / 2 with hδ
      have hδ_pos : 0 < δ := by
        have : 0 < |x.1.2.1 - (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hx_ne_q)
        linarith
      have hev : ∀ᶠ n in atTop, |s n - (q : ℝ)| < δ := by
        have := Metric.tendsto_atTop.mp hs_tendsto δ hδ_pos
        rcases this with ⟨N, hN⟩
        exact eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
      rcases eventually_atTop.mp hev with ⟨N, hN⟩
      let E : Set SpaceX := p '' { n : ℕ | n < N }
      have hE_closed : IsClosed E := ((Set.finite_lt_nat N).image p).isClosed
      let O : Set SpaceX := { y : SpaceX | |y.1.2.1 - x.1.2.1| < δ } ∩ Eᶜ
      have hO_open : IsOpen O := by
        refine IsOpen.inter ?_ hE_closed.isOpen_compl
        have hcont : Continuous (fun y : SpaceX => |y.1.2.1 - x.1.2.1|) :=
          continuous_abs.comp ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).sub continuous_const)
        exact isOpen_lt hcont continuous_const
      have hx_O : x ∈ O := by
        refine ⟨?_, ?_⟩
        · show |x.1.2.1 - x.1.2.1| < δ
          simpa using hδ_pos
        · intro hxE
          rcases hxE with ⟨n, _, rfl⟩
          exact hx ⟨n, rfl⟩
      refine Filter.mem_of_superset (hO_open.mem_nhds hx_O) ?_
      rintro y ⟨hy1, hy2⟩ ⟨n, rfl⟩
      have hn_ge : N ≤ n := by
        by_contra hlt
        exact hy2 ⟨n, Nat.lt_of_not_le hlt, rfl⟩
      have h1 : |s n - (q : ℝ)| < δ := hN n hn_ge
      have h2 : |s n - x.1.2.1| < δ := hy1
      have htri : |x.1.2.1 - (q : ℝ)| ≤ |x.1.2.1 - s n| + |s n - (q : ℝ)| := by
        have : x.1.2.1 - (q : ℝ) = (x.1.2.1 - s n) + (s n - (q : ℝ)) := by ring
        rw [this]
        exact abs_add_le _ _
      rw [abs_sub_comm x.1.2.1 (s n)] at htri
      linarith
    · let O : Set SpaceX := { y : SpaceX | y.1.1 ≠ z0 }
      have hO_open : IsOpen O :=
        isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val)
      refine Filter.mem_of_superset (hO_open.mem_nhds hxz) ?_
      rintro y hy ⟨n, rfl⟩
      exact hy rfl
  have hdisj : closure U ∩ F = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxU, ⟨n, rfl⟩⟩
    have hmem : b n + 1 / ((n + 1 : ℕ) : ℝ) ∈ S n := hxU
    have hle : b n + 1 / ((n + 1 : ℕ) : ℝ) ≤ b n := le_csSup (hS_bdd n) hmem
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  refine ⟨U, hU_mem, F, hF_closed, hdisj, ?_⟩
  rintro ⟨f, hf_cont, hfU, hfF⟩
  have hf_cl : ∀ x ∈ closure U, f x = 0 := by
    have hsub : U ⊆ f ⁻¹' {(0 : unitInterval)} := fun x hx => hfU ⟨x, hx, rfl⟩
    have hclosed : IsClosed (f ⁻¹' {(0 : unitInterval)}) := isClosed_singleton.preimage hf_cont
    exact closure_minimal hsub hclosed
  have hf_a : ∀ n : ℕ, (f ⟨(z0, s n, b n), Or.inr (hs_irr n)⟩ : ℝ) < 1 / 3 := by
    intro n
    have h0 : f ⟨(z0, s n, b n), Or.inr (hs_irr n)⟩ = 0 := hf_cl _ (hb_mem n)
    rw [h0]
    norm_num
  have hf_p : ∀ n : ℕ, (2 / 3 : ℝ) < (f (p n) : ℝ) := by
    intro n
    have h1 : f (p n) = 1 := hfF ⟨p n, ⟨n, rfl⟩, rfl⟩
    rw [h1]
    norm_num
  have hI0 : ∀ n : ℕ, ∃ I : Set ℝ, I.Finite ∧
      ∀ z : K, (∀ r ∈ I, z r = false) → (f ⟨(z, s n, b n), Or.inr (hs_irr n)⟩ : ℝ) < 1 / 3 :=
    fun n => exists_finite_pi_lt hf_cont (hs_irr n) (hf_a n)
  have hI1 : ∀ n : ℕ, ∃ I : Set ℝ, I.Finite ∧
      ∀ z : K, (∀ r ∈ I, z r = false) →
        (2 / 3 : ℝ) < (f ⟨(z, s n, b n + 1 / ((n + 1 : ℕ) : ℝ)), Or.inr (hs_irr n)⟩ : ℝ) :=
    fun n => exists_finite_pi_gt hf_cont (hs_irr n) (hf_p n)
  choose I0 hI0_fin hI0_prop using hI0
  choose I1 hI1_fin hI1_prop using hI1
  let C : Set ℝ := ⋃ n : ℕ, I0 n ∪ I1 n
  have hC_cnt : C.Countable :=
    countable_iUnion fun n => (hI0_fin n).countable.union (hI1_fin n).countable
  have hr0_ex : ∃ r0 : ℝ, r0 ∉ C := by
    by_contra h
    have huniv : (univ : Set ℝ).Countable :=
      hC_cnt.mono (fun r _ => by_contra fun hr => h ⟨r, hr⟩)
    exact not_countable_univ huniv
  rcases hr0_ex with ⟨r0, hr0⟩
  classical
  let z_star : K := fun r => if r = r0 then true else false
  have hz_star_ne : z_star ≠ z0 := by
    intro heq
    have h1 : z_star r0 = z0 r0 := congrFun heq r0
    simp [z_star, z0] at h1
  have hz_star_I0 : ∀ n, ∀ r ∈ I0 n, z_star r = false := by
    intro n r hr
    have hne : r ≠ r0 := by
      rintro rfl
      exact hr0 (mem_iUnion.mpr ⟨n, Or.inl hr⟩)
    simp [z_star, hne]
  have hz_star_I1 : ∀ n, ∀ r ∈ I1 n, z_star r = false := by
    intro n r hr
    have hne : r ≠ r0 := by
      rintro rfl
      exact hr0 (mem_iUnion.mpr ⟨n, Or.inr hr⟩)
    simp [z_star, hne]
  have hlt_all : ∀ n : ℕ, (f ⟨(z_star, s n, b n), Or.inl hz_star_ne⟩ : ℝ) < 1 / 3 := by
    intro n
    exact hI0_prop n z_star (hz_star_I0 n)
  have hgt_all : ∀ n : ℕ,
      (2 / 3 : ℝ) < (f ⟨(z_star, s n, b n + 1 / ((n + 1 : ℕ) : ℝ)), Or.inl hz_star_ne⟩ : ℝ) := by
    intro n
    exact hI1_prop n z_star (hz_star_I1 n)
  have hb_mem_Icc : ∀ n, b n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hb_nonneg n, hb_le_one n⟩
  rcases isCompact_Icc.tendsto_subseq hb_mem_Icc with ⟨b_star, _, φ, hφ_mono, hφ_tendsto⟩
  let x_star : SpaceX := ⟨(z_star, (q : ℝ), b_star), Or.inl hz_star_ne⟩
  have hs_sub : Tendsto (fun k => s (φ k)) atTop (𝓝 (q : ℝ)) :=
    hs_tendsto.comp hφ_mono.tendsto_atTop
  have hinv_sub : Tendsto (fun k => 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun k => ((φ k + 1 : ℕ) : ℝ)) atTop atTop := by
      have : (fun k => ((φ k + 1 : ℕ) : ℝ)) = fun k => ((φ k : ℕ) : ℝ) + 1 := by
        ext k; push_cast; ring
      rw [this]
      exact (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have ht_sub : Tendsto (fun k => b (φ k) + 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 b_star) := by
    simpa using hφ_tendsto.add hinv_sub
  have hx1_tendsto : Tendsto (fun k => (⟨(z_star, s (φ k), b (φ k)), Or.inl hz_star_ne⟩ : SpaceX))
      atTop (𝓝 x_star) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.prodMk_nhds (hs_sub.prodMk_nhds hφ_tendsto)
  have hx2_tendsto : Tendsto
      (fun k => (⟨(z_star, s (φ k), b (φ k) + 1 / ((φ k + 1 : ℕ) : ℝ)), Or.inl hz_star_ne⟩ : SpaceX))
      atTop (𝓝 x_star) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.prodMk_nhds (hs_sub.prodMk_nhds ht_sub)
  have hfx_le : (f x_star : ℝ) ≤ 1 / 3 := by
    have hlim := (continuous_to_unitInterval_val hf_cont).continuousAt.tendsto.comp hx1_tendsto
    exact le_of_tendsto hlim (Eventually.of_forall fun k => le_of_lt (hlt_all (φ k)))
  have hfx_ge : (2 / 3 : ℝ) ≤ (f x_star : ℝ) := by
    have hlim := (continuous_to_unitInterval_val hf_cont).continuousAt.tendsto.comp hx2_tendsto
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => le_of_lt (hgt_all (φ k)))
  linarith

end OMA.S_mo_503633_Proof

theorem OMA.solution : type_of% @OMA.S_mo_503633.main :=
  OMA.S_mo_503633_Proof.main_proof
