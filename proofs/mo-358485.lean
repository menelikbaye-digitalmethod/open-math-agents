import OMAStatements.S_mo_358485
import Mathlib

namespace MO358485

open Set unitInterval Filter Topology

variable {Ω : Type} [LinearOrder Ω]

/-- The closed long line, realised inside the cube `Ω → [0,1]`: functions that are `1` below
some point, `0` above it, and arbitrary at it. -/
def L (Ω : Type) [LinearOrder Ω] : Set (Ω → I) :=
  {f | ∀ β β', β < β' → (0 : ℝ) < f β' → f β = 1}

lemma isClosed_L : IsClosed (L Ω) := by
  have : L Ω = ⋂ (β : Ω) (β' : Ω) (_ : β < β'),
      ({f : Ω → I | (f β' : ℝ) ≤ 0} ∪ {f | f β = 1}) := by
    ext f
    simp only [L, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
    constructor
    · intro h β β' hlt
      by_cases h0 : (f β' : ℝ) ≤ 0
      · exact Or.inl h0
      · exact Or.inr (h β β' hlt (lt_of_not_ge h0))
    · intro h β β' hlt hpos
      rcases h β β' hlt with h0 | h1
      · exact absurd h0 (not_le.mpr hpos)
      · exact h1
  rw [this]
  refine isClosed_iInter fun β => isClosed_iInter fun β' => isClosed_iInter fun _ => ?_
  refine IsClosed.union ?_ ?_
  · exact isClosed_le (continuous_subtype_val.comp (continuous_apply β')) continuous_const
  · exact isClosed_eq (continuous_apply β) continuous_const

lemma L_zero_of_ne_one {f : Ω → I} (hf : f ∈ L Ω) {β β' : Ω} (h : β < β') (h1 : f β ≠ 1) :
    f β' = 0 := by
  by_contra h0
  apply h1
  apply hf β β' h
  have h0' : (f β' : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
  exact lt_of_le_of_ne (f β').2.1 (Ne.symm h0')

lemma top_mem : (fun _ => (1 : I)) ∈ L Ω := fun _ _ _ _ => rfl

lemma bot_mem : (fun _ => (0 : I)) ∈ L Ω := fun _ _ _ h => by simp at h

lemma nhds_top_lemma (hb : ∀ s : ℕ → Ω, ∃ b, ∀ n, s n < b) [Nonempty Ω]
    {V : Set (Ω → I)} (hV : IsOpen V) (htop : (fun _ => (1 : I)) ∈ V) :
    ∃ b : Ω, ∀ f ∈ L Ω, (0 : ℝ) < f b → f ∈ V := by
  obtain ⟨S, u, hu, hsub⟩ := isOpen_pi_iff.mp hV _ htop
  obtain ⟨M, hM⟩ := S.exists_le
  obtain ⟨b, hb'⟩ := hb (fun _ => M)
  refine ⟨b, fun f hf hpos => hsub ?_⟩
  intro a ha
  have hab : a < b := lt_of_le_of_lt (hM a ha) (hb' 0)
  rw [hf a b hab hpos]
  exact (hu a ha).2

lemma eventually_const (hb : ∀ s : ℕ → Ω, ∃ b, ∀ n, s n < b) [Nonempty Ω]
    (F : C(L Ω, ℂ)) :
    ∃ b : Ω, ∀ f : L Ω, (0 : ℝ) < f.1 b → F f = F ⟨_, top_mem⟩ := by
  have key : ∀ n : ℕ, ∃ β : Ω, ∀ f : L Ω, (0 : ℝ) < f.1 β →
      dist (F f) (F ⟨_, top_mem⟩) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hU : IsOpen {g : L Ω | dist (F g) (F ⟨_, top_mem⟩) < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (F.continuous.dist continuous_const) continuous_const
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
    have hmem : (fun _ => (1 : I)) ∈ V := by
      have : (⟨_, top_mem⟩ : L Ω) ∈ Subtype.val ⁻¹' V := by
        rw [hVU]; simp only [Set.mem_setOf_eq, dist_self]; positivity
      exact this
    obtain ⟨β, hβ⟩ := nhds_top_lemma hb hV hmem
    refine ⟨β, fun f hf => ?_⟩
    have : f ∈ Subtype.val ⁻¹' V := hβ f.1 f.2 hf
    rw [hVU] at this
    exact this
  choose β hβ using key
  obtain ⟨b, hb'⟩ := hb β
  refine ⟨b, fun f hf => ?_⟩
  by_contra hne
  have hd : 0 < dist (F f) (F ⟨_, top_mem⟩) := dist_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  have h1 : (0 : ℝ) < f.1 (β n) := by
    rw [f.2 _ _ (hb' n) hf]; simp
  have := hβ n f h1
  linarith

/-! ### Paths through a countable initial segment -/

noncomputable def w (n : ℕ) : ℝ := (1 / 2) * (1 / 2) ^ n

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

lemma summable_w : Summable w := summable_geometric_two.mul_left (1 / 2)

lemma tsum_w : ∑' n, w n = 1 := by
  unfold w; rw [tsum_mul_left, tsum_geometric_two]; norm_num

lemma summ {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ w n) : Summable a :=
  Summable.of_nonneg_of_le h0 h1 summable_w

noncomputable def φ (e : ℕ → Ω) (β : Ω) : ℝ := ∑' n, if e n < β then w n else 0

noncomputable def ψ (e : ℕ → Ω) (β : Ω) : ℝ := ∑' n, if e n ≤ β then w n else 0

lemma summ_lt (e : ℕ → Ω) (β : Ω) : Summable fun n => if e n < β then w n else 0 :=
  summ (fun n => by split_ifs <;> [exact (w_pos n).le; exact le_rfl])
    (fun n => by split_ifs <;> [exact le_rfl; exact (w_pos n).le])

lemma summ_le (e : ℕ → Ω) (β : Ω) : Summable fun n => if e n ≤ β then w n else 0 :=
  summ (fun n => by split_ifs <;> [exact (w_pos n).le; exact le_rfl])
    (fun n => by split_ifs <;> [exact le_rfl; exact (w_pos n).le])

lemma φ_lt_ψ {e : ℕ → Ω} {β : Ω} (hβ : β ∈ Set.range e) : φ e β < ψ e β := by
  obtain ⟨n0, rfl⟩ := hβ
  refine Summable.tsum_lt_tsum (i := n0) (fun n => ?_) ?_ (summ_lt e _) (summ_le e _)
  · split_ifs with h1 h2 <;> first | exact le_rfl | exact (w_pos n).le | exact absurd h1.le h2
  · simp [w_pos]

lemma ψ_le_φ {e : ℕ → Ω} {β β' : Ω} (h : β < β') : ψ e β ≤ φ e β' := by
  refine Summable.tsum_le_tsum (fun n => ?_) (summ_le e _) (summ_lt e _)
  split_ifs with h1 h2 <;> first | exact le_rfl | exact (w_pos n).le | exact absurd (lt_of_le_of_lt h1 h) h2

lemma φ_nonneg (e : ℕ → Ω) (β : Ω) : 0 ≤ φ e β :=
  tsum_nonneg fun n => by split_ifs <;> [exact (w_pos n).le; exact le_rfl]

lemma ψ_le_one (e : ℕ → Ω) (β : Ω) : ψ e β ≤ 1 := by
  rw [← tsum_w]
  refine Summable.tsum_le_tsum (fun n => ?_) (summ_le e _) summable_w
  split_ifs <;> [exact le_rfl; exact (w_pos n).le]

/-- The path through the initial segment below `ν` (enumerated by `e`). -/
noncomputable def γ (e : ℕ → Ω) (ν : Ω) (u : ℝ) : Ω → I := fun β =>
  if β < ν then Set.projIcc 0 1 zero_le_one ((u - φ e β) / (ψ e β - φ e β)) else 0

lemma γ_continuous (e : ℕ → Ω) (ν : Ω) : Continuous (γ e ν) := by
  refine continuous_pi fun β => ?_
  by_cases h : β < ν
  · simp only [γ, h, if_true]
    exact continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)
  · simp only [γ, h, if_false]
    exact continuous_const

lemma γ_coe {e : ℕ → Ω} {ν β : Ω} (h : β < ν) (u : ℝ) :
    ((γ e ν u β : I) : ℝ) = max 0 (min 1 ((u - φ e β) / (ψ e β - φ e β))) := by
  simp only [γ, h, if_true, Set.coe_projIcc]

lemma γ_mem {e : ℕ → Ω} {ν : Ω} (he : Set.Iio ν = Set.range e) (u : ℝ) : γ e ν u ∈ L Ω := by
  intro β β' hlt hpos
  have hβ' : β' < ν := by
    by_contra hn
    simp [γ, hn] at hpos
  have hβ : β < ν := hlt.trans hβ'
  have hd' : 0 < ψ e β' - φ e β' := sub_pos.mpr (φ_lt_ψ (he ▸ hβ'))
  have hd : 0 < ψ e β - φ e β := sub_pos.mpr (φ_lt_ψ (he ▸ hβ))
  rw [γ_coe hβ'] at hpos
  have hx : 0 < (u - φ e β') / (ψ e β' - φ e β') := by
    rcases lt_max_iff.mp hpos with h0 | h0
    · exact absurd h0 (lt_irrefl _)
    · exact (lt_min_iff.mp h0).2
  have hu : φ e β' < u := by
    have := (div_pos_iff_of_pos_right hd').mp hx
    linarith
  have h1 : 1 ≤ (u - φ e β) / (ψ e β - φ e β) := by
    rw [le_div_iff₀ hd]
    have := ψ_le_φ (e := e) hlt
    linarith
  apply Subtype.ext
  rw [γ_coe hβ, min_eq_left h1, max_eq_right zero_le_one]
  rfl

/-- The "position" of a point of the segment along the path. -/
noncomputable def U (e : ℕ → Ω) (f : Ω → I) : ℝ := ∑' n, (f (e n) : ℝ) * w n

lemma summ_U (e : ℕ → Ω) (f : Ω → I) : Summable fun n => (f (e n) : ℝ) * w n :=
  summ (fun n => mul_nonneg (f (e n)).2.1 (w_pos n).le)
    (fun n => mul_le_of_le_one_left (w_pos n).le (f (e n)).2.2)

lemma U_mem (e : ℕ → Ω) (f : Ω → I) : U e f ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun n => mul_nonneg (f (e n)).2.1 (w_pos n).le
  · rw [← tsum_w]
    exact Summable.tsum_le_tsum (fun n => mul_le_of_le_one_left (w_pos n).le (f (e n)).2.2)
      (summ_U e f) summable_w

lemma γ_U {e : ℕ → Ω} {ν : Ω} (he : Set.Iio ν = Set.range e) {f : Ω → I} (hf : f ∈ L Ω)
    (hfν : ∀ β, ¬ β < ν → f β = 0) : γ e ν (U e f) = f := by
  funext β
  by_cases hβ : β < ν
  swap
  · simp only [γ, hβ, if_false]; exact (hfν β hβ).symm
  have hd : 0 < ψ e β - φ e β := sub_pos.mpr (φ_lt_ψ (he ▸ hβ))
  apply Subtype.ext
  rw [γ_coe hβ]
  by_cases h1 : f β = 1
  · -- the coordinate is saturated
    have hle : ψ e β ≤ U e f := by
      refine Summable.tsum_le_tsum (fun n => ?_) (summ_le e _) (summ_U e f)
      split_ifs with hn
      · have : f (e n) = 1 := by
          rcases lt_or_eq_of_le hn with hlt | heq
          · exact hf _ _ hlt (by rw [h1]; simp)
          · rw [heq]; exact h1
        rw [this]; simp
      · exact mul_nonneg (f (e n)).2.1 (w_pos n).le
    have : 1 ≤ (U e f - φ e β) / (ψ e β - φ e β) := by
      rw [le_div_iff₀ hd]; linarith
    rw [min_eq_left this, max_eq_right zero_le_one, h1]; rfl
  by_cases h0 : f β = 0
  · have hle : U e f ≤ φ e β := by
      refine Summable.tsum_le_tsum (fun n => ?_) (summ_U e f) (summ_lt e _)
      split_ifs with hn
      · exact mul_le_of_le_one_left (w_pos n).le (f (e n)).2.2
      · have : f (e n) = 0 := by
          rcases lt_or_eq_of_le (not_lt.mp hn) with hlt | heq
          · exact L_zero_of_ne_one hf hlt h1
          · rw [← heq]; exact h0
        rw [this]; simp
    have : (U e f - φ e β) / (ψ e β - φ e β) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this, h0]; rfl
  · -- strictly between
    have hpos : (0 : ℝ) < f β := by
      have h0' : (f β : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
      exact lt_of_le_of_ne (f β).2.1 (Ne.symm h0')
    have hlt1 : (f β : ℝ) < 1 := by
      have h1' : (f β : ℝ) ≠ 1 := fun e => h1 (Subtype.ext e)
      exact lt_of_le_of_ne (f β).2.2 h1'
    have hterm : ∀ n, (f (e n) : ℝ) * w n = (if e n < β then w n else 0) +
        (f β : ℝ) * ((if e n ≤ β then w n else 0) - (if e n < β then w n else 0)) := by
      intro n
      rcases lt_trichotomy (e n) β with hlt | heq | hgt
      · have : f (e n) = 1 := hf _ _ hlt hpos
        rw [this, if_pos hlt, if_pos hlt.le]; simp
      · rw [heq, if_neg (lt_irrefl _), if_pos le_rfl]; ring
      · have : f (e n) = 0 := L_zero_of_ne_one hf hgt h1
        rw [this, if_neg (not_lt.mpr hgt.le), if_neg (not_le.mpr hgt)]; simp
    have hU : U e f = φ e β + (f β : ℝ) * (ψ e β - φ e β) := by
      unfold U φ ψ
      rw [tsum_congr hterm, Summable.tsum_add (summ_lt e _)
        (((summ_le e _).sub (summ_lt e _)).mul_left _), tsum_mul_left,
        Summable.tsum_sub (summ_le e _) (summ_lt e _)]
    have : (U e f - φ e β) / (ψ e β - φ e β) = f β := by
      rw [hU]; field_simp; ring
    rw [this, min_eq_right hlt1.le, max_eq_right hpos.le]

/-! ### The two halves of the argument -/

lemma range_pc (hb : ∀ s : ℕ → Ω, ∃ b, ∀ n, s n < b) (hc : ∀ ν : Ω, (Set.Iio ν).Countable)
    [Nonempty Ω] (F : C(L Ω, ℂ)) : IsPathConnected (Set.range F) := by
  obtain ⟨b, hb'⟩ := eventually_const hb F
  obtain ⟨ν, hν⟩ := hb (fun _ => b)
  have hbν : b < ν := hν 0
  obtain ⟨e, he⟩ := (hc ν).exists_eq_range ⟨b, hbν⟩
  let g : ℝ → L Ω := fun u => ⟨γ e ν u, γ_mem he u⟩
  have hg : Continuous g := (γ_continuous e ν).subtype_mk _
  have hg1 : F (g 1) = F ⟨_, top_mem⟩ := by
    apply hb'
    show (0 : ℝ) < ((γ e ν (1 : ℝ) b : I) : ℝ)
    have hd : 0 < ψ e b - φ e b := sub_pos.mpr (φ_lt_ψ (he ▸ hbν))
    have h1 : 1 ≤ ((1 : ℝ) - φ e b) / (ψ e b - φ e b) := by
      rw [le_div_iff₀ hd]; have := ψ_le_one e b; linarith
    rw [γ_coe hbν]
    rw [min_eq_left h1, max_eq_right zero_le_one]; norm_num
  have : Set.range F = (F ∘ g) '' Set.Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨f, rfl⟩
      by_cases hfν : ∃ β, ¬ β < ν ∧ (0 : ℝ) < f.1 β
      · obtain ⟨β, hβ, hpos⟩ := hfν
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Function.comp_apply, hg1, hb' f]
        rw [f.2 b β (lt_of_lt_of_le hbν (not_lt.mp hβ)) hpos]; simp
      · push_neg at hfν
        have hz : ∀ β, ¬ β < ν → f.1 β = 0 := by
          intro β hβ
          apply Subtype.ext
          exact le_antisymm (hfν β (not_lt.mp hβ)) (f.1 β).2.1
        refine ⟨U e f.1, U_mem e f.1, ?_⟩
        simp only [Function.comp_apply, g]
        congr 1
        exact Subtype.ext (γ_U he f.2 hz)
    · rintro _ ⟨u, -, rfl⟩; exact ⟨g u, rfl⟩
  rw [this]
  exact ((convex_Icc (0 : ℝ) 1).isPathConnected (Set.nonempty_Icc.2 zero_le_one)).image
    (F.continuous.comp hg)

lemma not_pathConnected (hb : ∀ s : ℕ → Ω, ∃ b, ∀ n, s n < b) [Nonempty Ω] :
    ¬ PathConnectedSpace (L Ω) := by
  intro hpc
  let T : L Ω := ⟨_, top_mem⟩
  obtain ⟨p⟩ := hpc.joined ⟨_, bot_mem⟩ T
  have hA_open : IsOpen {t : I | p t ≠ T} := isOpen_ne_fun p.continuous continuous_const
  have hA_closed : IsClosed {t : I | p t ≠ T} := by
    refine IsSeqClosed.isClosed fun t t₀ ht hlim => ?_
    have hlev : ∀ n, ∃ β, (p (t n)).1 β ≠ 1 := fun n => by
      by_contra h
      push_neg at h
      exact ht n (Subtype.ext (funext h))
    choose β hβ using hlev
    obtain ⟨c, hc⟩ := hb β
    obtain ⟨d, hd⟩ := hb (fun _ => c)
    have h0 : ∀ n, (p (t n)).1 d = 0 := fun n =>
      L_zero_of_ne_one (p (t n)).2 ((hc n).trans (hd 0)) (hβ n)
    have hconv : Tendsto (fun n => (p (t n)).1 d) atTop (𝓝 ((p t₀).1 d)) :=
      (((continuous_apply d).comp (continuous_subtype_val.comp p.continuous)).tendsto t₀).comp hlim
    have hfun : (fun n => (p (t n)).1 d) = fun _ => (0 : I) := funext h0
    rw [hfun] at hconv
    have hval : (p t₀).1 d = 0 := (tendsto_nhds_unique tendsto_const_nhds hconv).symm
    intro heq
    rw [heq] at hval
    have := congrArg Subtype.val hval
    simp [T] at this
  have hclopen : IsClopen {t : I | p t ≠ T} := ⟨hA_closed, hA_open⟩
  rcases isClopen_iff.mp hclopen with h | h
  · have hmem : (0 : I) ∈ {t : I | p t ≠ T} := by
      simp only [Set.mem_setOf_eq, Path.source]
      intro heq
      have := congrArg (fun x : L Ω => ((x.1 (Classical.arbitrary Ω) : I) : ℝ)) heq
      simp [T] at this
    rw [h] at hmem; exact hmem
  · have hmem : (1 : I) ∈ {t : I | p t ≠ T} := by rw [h]; exact Set.mem_univ _
    simp only [Set.mem_setOf_eq, Path.target] at hmem
    exact hmem rfl

/-! ### The first uncountable ordinal -/

open Cardinal Ordinal in
lemma omega_one_props :
    let Ω := (Cardinal.aleph.{0} 1).ord.ToType
    (∀ s : ℕ → Ω, ∃ b, ∀ n, s n < b) ∧ (∀ ν : Ω, (Set.Iio ν).Countable) ∧ Nonempty Ω := by
  intro Ω
  refine ⟨fun s => ?_, fun ν => ?_, ?_⟩
  · let o : ℕ → Ordinal.{0} := fun n => ((Ordinal.ToType.mk).symm (s n) : Ordinal.{0})
    have ho : ∀ n, o n < ω_ 1 := fun n => by
      rw [← Cardinal.ord_aleph]; exact Set.mem_Iio.mp ((Ordinal.ToType.mk).symm (s n)).2
    have hM : (⨆ n, o n) < ω_ 1 := Ordinal.iSup_lt_omega_one ho
    have hS : Order.succ (⨆ n, o n) < (Cardinal.aleph.{0} 1).ord := by
      rw [Cardinal.ord_aleph]; exact (Cardinal.isSuccLimit_omega 1).succ_lt hM
    refine ⟨Ordinal.ToType.mk ⟨_, Set.mem_Iio.mpr hS⟩, fun n => ?_⟩
    have hlt : (Ordinal.ToType.mk).symm (s n) < ⟨_, Set.mem_Iio.mpr hS⟩ := by
      show o n < Order.succ (⨆ n, o n)
      exact lt_of_le_of_lt (le_ciSup (Ordinal.bddAbove_of_small (s := Set.range o)) n) (Order.lt_succ _)
    have := (Ordinal.ToType.mk (o := (Cardinal.aleph.{0} 1).ord)).strictMono hlt
    simpa using this
  · exact (Cardinal.countable_iff_lt_aleph_one _).mpr (Cardinal.mk_Iio_ord_toType ν)
  · have h0 : (0 : Ordinal.{0}) < (Cardinal.aleph.{0} 1).ord := by
      rw [Cardinal.lt_ord, Ordinal.card_zero]; exact Cardinal.aleph_pos 1
    exact ⟨Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr h0⟩⟩

theorem disproof : ¬ (type_of% @OMA.S_mo_358485.main) := by
  intro h
  obtain ⟨hb, hc, hne⟩ := omega_one_props
  haveI := hne
  haveI : CompactSpace (L (Cardinal.aleph.{0} 1).ord.ToType) :=
    isCompact_iff_compactSpace.mp isClosed_L.isCompact
  exact not_pathConnected hb (h _ (fun F => range_pc hb hc F))

end MO358485

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358485.main) := MO358485.disproof
