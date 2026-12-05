import OMAStatements.S_mo_108749
import Mathlib
open Set Filter Topology OMA.S_mo_108749
private lemma radiusAt {X : Type*} [MetricSpace X] {V : Set (X × X)} (v : IsOpen V) (x : X) (hx : (x,x) ∈ V) : ∃ r > (0:ℝ), ∀ a b, dist a x < r → dist a b < r → (a,b) ∈ V := by
  obtain ⟨s,hs,H⟩ := Metric.isOpen_iff.mp v (x,x) hx
  refine ⟨s/2,by positivity,fun a b ha hb => H ?_⟩
  change max (dist a x) (dist b x) < s
  rw [max_lt_iff]
  have := dist_triangle b a x
  rw [dist_comm b a] at this
  constructor <;> linarith
private lemma uniformAlong {T X : Type*} [MetricSpace T] [LinearOrder T] [OrderTopology T] [CompactSpace T] [MetricSpace X] (f : Path T X) {V : Set (X × X)} (v : IsOpen V) (diag : ∀ x, (x,x) ∈ V) : ∃ r > (0:ℝ), ∀ t b, dist (f.val t) b < r → (f.val t,b) ∈ V := by
  classical
  have localR (t : T) : ∃ r > (0:ℝ), ∀ᶠ s in 𝓝 t, ∀ b, dist (f.val s) b < r → (f.val s,b) ∈ V := by
    obtain ⟨r,hr,H⟩ := radiusAt v _ (diag (f.val t))
    have right : ∀ᶠ s in 𝓝[≥] t, dist (f.val s) (f.val t) < r := (f.right t).tendsto (Metric.ball_mem_nhds _ hr)
    by_cases h : (𝓝[<] t).NeBot
    · obtain ⟨x,hx⟩ := f.leftLim t h
      obtain ⟨q,hq,K⟩ := radiusAt v _ (diag x)
      have left : ∀ᶠ s in 𝓝[<] t, dist (f.val s) x < q := hx (Metric.ball_mem_nhds _ hq)
      refine ⟨min r q,lt_min hr hq,?_⟩
      rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
      exact ⟨left.mono (fun s hs b hb => K _ _ hs (lt_of_lt_of_le hb (min_le_right ..))),right.mono (fun s hs b hb => H _ _ hs (lt_of_lt_of_le hb (min_le_left ..)))⟩
    · refine ⟨r,hr,?_⟩
      rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
      exact ⟨by simp [not_neBot.mp h],right.mono (fun s hs b hb => H _ _ hs hb)⟩
  choose r hr H using localR
  choose A hA oA mA using fun t => mem_nhds_iff.mp (H t)
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover A oA (fun t _ => mem_iUnion.mpr ⟨t,mA t⟩)
  by_cases hn : I.Nonempty
  · refine ⟨I.inf' hn r,(Finset.lt_inf'_iff hn).mpr (fun i _ => hr i),?_⟩
    intro t b hb
    obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp (hI (mem_univ t))
    exact hA i ht b (lt_of_lt_of_le hb (Finset.inf'_le r hi))
  · refine ⟨1,by norm_num,?_⟩
    intro t
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hI (mem_univ t))
    exact (hn ⟨i,hi⟩).elim

theorem OMA.solution : type_of% @OMA.S_mo_108749.main := by
  intro T X _ _ _ _ _ S
  constructor
  · intro h f hf
    obtain ⟨U,V,u,v,i,j,H⟩ := h f hf
    let idp : Path T T := ⟨id,fun _ => continuous_id.continuousWithinAt,fun t _ => ⟨t,continuous_id.continuousWithinAt⟩⟩
    obtain ⟨r,hr,R⟩ := uniformAlong idp u i
    obtain ⟨s,hs,Q⟩ := uniformAlong f v j
    refine ⟨min r s,lt_min hr hs,?_⟩
    rintro g ⟨a,m,z⟩
    exact H g ⟨a,m,fun t => ⟨R t _ (lt_of_lt_of_le (z t).1 (min_le_left ..)),Q t _ (lt_of_lt_of_le (z t).2 (min_le_right ..))⟩⟩
  · intro h f hf
    obtain ⟨r,hr,H⟩ := h f hf
    exact ⟨_,_,isOpen_lt (continuous_fst.dist continuous_snd) continuous_const,isOpen_lt (continuous_fst.dist continuous_snd) continuous_const,fun t => by simpa using hr,fun x => by simpa using hr,H⟩
