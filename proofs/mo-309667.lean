import OMAStatements.S_mo_309667

open Set Function Metric

namespace SectionCube

variable {ι : Type} [DecidableEq ι]
variable {Y : Set (ι → ℝ)}

def cube (ι : Type) := Icc (0 : ι → ℝ) 1

def sectionValues (Y : Set (ι → ℝ)) (x : ι → ℝ) (i : ι) : Set ℝ :=
  {t | update x i t ∈ Y}

def oriented (low : Bool) (u v : ℝ) : Prop := if low then u ≤ v else v ≤ u

/-- The shadow of a section consists of points with a witness on the selected side. -/
def shadow (Y : Set (ι → ℝ)) (i : ι) (low : Bool) : Set (ι → ℝ) :=
  {x | ∃ t : Icc (0 : ℝ) 1, oriented low t (x i) ∧ (t : ℝ) ∈ sectionValues Y x i}

lemma shadow_closed (hY : IsClosed Y) (i : ι) (low : Bool) : IsClosed (shadow Y i low) := by
  let T : Set ((ι → ℝ) × Icc (0 : ℝ) 1) :=
    {p | oriented low p.2 (p.1 i) ∧ update p.1 i (p.2 : ℝ) ∈ Y}
  have hrel : IsClosed {p : (ι → ℝ) × Icc (0 : ℝ) 1 | oriented low p.2 (p.1 i)} := by
    cases low <;> apply isClosed_le <;> fun_prop
  have hcont : Continuous (fun p : (ι → ℝ) × Icc (0 : ℝ) 1 ↦ update p.1 i (p.2 : ℝ)) :=
    continuous_fst.update i (continuous_subtype_val.comp continuous_snd)
  have hc : IsClosed T := hrel.inter (hY.preimage hcont)
  have heq : Prod.fst '' T = shadow Y i low := by
    ext x
    constructor
    · rintro ⟨⟨x,t⟩, h, rfl⟩
      exact ⟨t,h⟩
    · rintro ⟨t,h⟩
      exact ⟨(x,t),h,rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace _ hc

lemma shadow_cover (hsub : Y ⊆ cube ι) {x : ι → ℝ} {i : ι}
    (hn : (sectionValues Y x i).Nonempty) (low : Bool) :
    x ∈ shadow Y i low ∪ shadow Y i (!low) := by
  obtain ⟨t, ht⟩ := hn
  have h := hsub ht
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    simpa using And.intro (h.1 i) (h.2 i)
  cases low <;> rcases le_total t (x i) with h | h
  · exact Or.inr ⟨⟨t, htI⟩, h, ht⟩
  · exact Or.inl ⟨⟨t, htI⟩, h, ht⟩
  · exact Or.inl ⟨⟨t, htI⟩, h, ht⟩
  · exact Or.inr ⟨⟨t, htI⟩, h, ht⟩

lemma shadow_meet {x : ι → ℝ} {i : ι} (hc : Convex ℝ (sectionValues Y x i))
    (low : Bool) (hl : x ∈ shadow Y i low) (hu : x ∈ shadow Y i (!low)) : x ∈ Y := by
  obtain ⟨a, ha, haY⟩ := hl
  obtain ⟨b, hb, hbY⟩ := hu
  have h : x i ∈ sectionValues Y x i := by
    cases low
    · exact (convex_iff_ordConnected.mp hc).out hbY haY ⟨hb, ha⟩
    · exact (convex_iff_ordConnected.mp hc).out haY hbY ⟨ha, hb⟩
  simpa [sectionValues] using h

variable [Fintype ι]

/-- The open ball reaching just to the set, clipped to the cube, stays in a single
shadow for each coordinate. Closedness extends this to the closed ball. -/
lemma ball_shadow (hsub : Y ⊆ cube ι) (hclosed : IsClosed Y)
    (hs : ∀ x ∈ cube ι, ∀ i, (sectionValues Y x i).Nonempty ∧ Convex ℝ (sectionValues Y x i))
    {p : ι → ℝ} (hp : p ∈ cube ι) {d : ℝ} (hd : 0 < d)
    (hmiss : ∀ z ∈ ball p d, z ∉ Y)
    (i : ι) (low : Bool) (hlow : p ∈ shadow Y i low) :
    cube ι ∩ closedBall p d ⊆ shadow Y i low := by
  let U := cube ι ∩ ball p d
  have hc : Convex ℝ (cube ι) := convex_Icc _ _
  have hpre : IsPreconnected U := (hc.inter (convex_ball p d)).isPreconnected
  have hcover : U ⊆ shadow Y i low ∪ shadow Y i (!low) :=
    fun z hz ↦ shadow_cover hsub (hs z hz.1 i).1 low
  have hsubU : U ⊆ shadow Y i low := by
    intro z hz
    by_contra hn
    have hother := (hcover hz).resolve_left hn
    obtain ⟨v, hv, hv1, hv2⟩ := isPreconnected_closed_iff.mp hpre _ _
      (shadow_closed hclosed i low) (shadow_closed hclosed i (!low)) hcover
      ⟨p, ⟨hp, mem_ball_self hd⟩, hlow⟩ ⟨z,hz,hother⟩
    exact hmiss v hv.2 (shadow_meet (hs v hv.1 i).2 low hv1 hv2)
  intro z hz
  apply closure_minimal hsubU (shadow_closed hclosed i low)
  apply closure_mono (s := openSegment ℝ p z) _ (segment_subset_closure_openSegment (right_mem_segment ℝ p z))
  intro v hv
  refine ⟨hc.openSegment_subset hp hz.1 hv, ?_⟩
  apply interior_subset ((convex_ball p d).openSegment_interior_closure_subset_interior
    (x := p) (y := z) ?_ ?_ hv)
  · simpa only [isOpen_ball.interior_eq] using (mem_ball_self hd : p ∈ ball p d)
  · simpa only [closure_ball p hd.ne'] using hz.2

omit [DecidableEq ι] in
lemma box_iff (p z : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    z ∈ cube ι ∩ closedBall p d ↔
      ∀ i, max 0 (p i - d) ≤ z i ∧ z i ≤ min 1 (p i + d) := by
  simp only [cube, mem_inter_iff, mem_Icc, mem_closedBall, dist_pi_le_iff hd,
    Real.dist_eq, abs_le, max_le_iff, le_min_iff, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨⟨h0,h1⟩,h⟩ i
    have := h i
    exact ⟨⟨h0 i, by linarith⟩, h1 i, by linarith⟩
  · intro h
    exact ⟨⟨fun i ↦ (h i).1.1, fun i ↦ (h i).2.1⟩, fun i ↦ by
      have := (h i).1.2
      have := (h i).2.2
      constructor <;> linarith⟩

noncomputable def corner (Y : Set (ι → ℝ)) (p : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if p ∈ shadow Y i true then max 0 (p i - infDist p Y)
    else min 1 (p i + infDist p Y)

lemma corner_fix {p : ι → ℝ} (hp : p ∈ Y) (hc : p ∈ cube ι) : corner Y p = p := by
  classical
  funext i
  have hlo : 0 ≤ p i := hc.1 i
  have hhi : p i ≤ 1 := hc.2 i
  simp [corner, infDist_zero_of_mem hp, max_eq_right hlo, min_eq_right hhi]

lemma corner_continuous (hclosed : IsClosed Y)
    (hsub : Y ⊆ cube ι)
    (hs : ∀ x ∈ cube ι, ∀ i, (sectionValues Y x i).Nonempty ∧ Convex ℝ (sectionValues Y x i)) :
    ContinuousOn (corner Y) (cube ι) := by
  classical
  apply continuousOn_pi.mpr
  intro i
  let L := cube ι ∩ shadow Y i true
  let H := cube ι ∩ shadow Y i false
  have heq : cube ι = L ∪ H := by
    ext x
    constructor
    · intro hx
      rcases shadow_cover hsub (hs x hx i).1 true with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
    · rintro (h|h) <;> exact h.1
  rw [heq]
  have hL : IsClosed L := isClosed_Icc.inter (shadow_closed hclosed i true)
  have hH : IsClosed H := isClosed_Icc.inter (shadow_closed hclosed i false)
  apply (continuousOn_union_iff_of_isClosed hL hH).mpr
  constructor
  · apply ContinuousOn.congr (f := fun x : ι → ℝ ↦ max 0 (x i - infDist x Y))
      ((continuous_const.max ((continuous_apply i).sub (continuous_infDist_pt Y))).continuousOn)
    intro x hx
    simp [corner, hx.2]
  · apply ContinuousOn.congr (f := fun x : ι → ℝ ↦ min 1 (x i + infDist x Y))
      ((continuous_const.min ((continuous_apply i).add (continuous_infDist_pt Y))).continuousOn)
    intro x hx
    by_cases h : x ∈ shadow Y i true
    · have hy := shadow_meet (hs x hx.1 i).2 true h hx.2
      have hlo : 0 ≤ x i := hx.1.1 i
      have hhi : x i ≤ 1 := hx.1.2 i
      simp [corner, h, infDist_zero_of_mem hy, max_eq_right hlo, min_eq_right hhi]
    · simp [corner, h]

lemma corner_mem (hclosed : IsCompact Y) (hsub : Y ⊆ cube ι) (hne : Y.Nonempty)
    (hs : ∀ x ∈ cube ι, ∀ i, (sectionValues Y x i).Nonempty ∧ Convex ℝ (sectionValues Y x i))
    {p : ι → ℝ} (hp : p ∈ cube ι) : corner Y p ∈ Y := by
  classical
  by_cases hpy : p ∈ Y
  · simpa only [corner_fix hpy hp] using hpy
  let d := infDist p Y
  have hd : 0 < d := (hclosed.isClosed.notMem_iff_infDist_pos hne).mp hpy
  let B := cube ι ∩ closedBall p d
  have hmiss : ∀ z ∈ ball p d, z ∉ Y := fun z hz ↦
    notMem_of_dist_lt_infDist (by simpa only [mem_ball, dist_comm z p] using hz)
  have side (i : ι) (z : ι → ℝ) (hz : z ∈ B) :
      z ∈ shadow Y i (decide (p ∈ shadow Y i true)) := by
    apply ball_shadow hsub hclosed.isClosed hs hp hd hmiss i _ _ hz
    by_cases h : p ∈ shadow Y i true
    · simp [h]
    · simpa [h] using (shadow_cover hsub (hs p hp i).1 true).resolve_left h
  have hb (i : ι) : max 0 (p i - d) ≤ min 1 (p i + d) := by
    have h := (box_iff p p hd.le).mp ⟨hp, mem_closedBall_self hd.le⟩ i
    exact h.1.trans h.2
  -- Start with a nearest point in the clipped ball.
  obtain ⟨q,hq,hdq⟩ := hclosed.exists_infDist_eq_dist hne p
  have hqB : q ∈ B := ⟨hsub hq, by simp only [mem_closedBall, dist_comm q p, d, hdq, le_refl]⟩
  let v (s : Finset ι) (i : ι) := if i ∈ s then corner Y p i else q i
  have hvB (s : Finset ι) : v s ∈ B := by
    apply (box_iff p _ hd.le).mpr
    intro i
    by_cases hi : i ∈ s
    · simp only [v, if_pos hi, corner]
      split
      exacts [⟨le_rfl, hb i⟩, ⟨hb i, le_rfl⟩]
    · simpa [v,hi] using (box_iff p q hd.le).mp hqB i
  -- Move to the chosen corner one coordinate at a time. At the updated point
  -- the shadow supplies a witness beyond the corner in that coordinate.
  -- The previous point supplies a witness on the other side.
  have hvY (s : Finset ι) : v s ∈ Y := by
    induction s using Finset.induction_on with
    | empty => simpa [v] using hq
    | @insert i s hi ih =>
      let z := v (insert i s)
      have hz : z ∈ B := hvB _
      have hzi : z i = corner Y p i := by simp [z, v]
      have hback : update z i (q i) = v s := by
        ext j
        by_cases hij : j = i
        · subst j
          simp [v, hi]
        · simp [z, v, hij]
      have hqsec : q i ∈ sectionValues Y z i := by
        change update z i (q i) ∈ Y
        rwa [hback]
      obtain ⟨t, ht, htsec⟩ := side i z hz
      have hconv := convex_iff_ordConnected.mp (hs z hz.1 i).2
      have hqcoord := (box_iff p q hd.le).mp hqB i
      have hsec : z i ∈ sectionValues Y z i := by
        by_cases h : p ∈ shadow Y i true
        · have hlo : z i = max 0 (p i - d) := by simp [hzi, corner, h, d]
          have ht' : (t : ℝ) ≤ z i := by simpa [h, oriented] using ht
          exact hconv.out htsec hqsec ⟨ht', hlo ▸ hqcoord.1⟩
        · have hhi : z i = min 1 (p i + d) := by simp [hzi, corner, h, d]
          have ht' : z i ≤ (t : ℝ) := by simpa [h, oriented] using ht
          exact hconv.out hqsec htsec ⟨hhi ▸ hqcoord.2, ht'⟩
      simpa [sectionValues] using hsec
  simpa [v] using hvY Finset.univ

end SectionCube

open SectionCube in
theorem OMA.solution : type_of% @OMA.S_mo_309667.main := by
  intro n Y hsub hc hs
  have hzero : (0 : Fin (n+1) → ℝ) ∈ cube (Fin (n+1)) := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, ht⟩ := (hs 0 hzero 0).1
  have hne : Y.Nonempty := ⟨_,ht⟩
  obtain ⟨a,ha⟩ := hne
  let line (p : unitInterval × Y) := (p.1 : ℝ) • a + (1 - (p.1 : ℝ)) • (p.2 : Fin (n+1) → ℝ)
  have hline (p : unitInterval × Y) : line p ∈ cube (Fin (n+1)) :=
    (convex_Icc (𝕜 := ℝ) 0 1) (hsub ha) (hsub p.2.property) p.1.property.1
      (sub_nonneg.mpr p.1.property.2) (add_sub_cancel _ _)
  have hcont : Continuous line := by unfold line; fun_prop
  refine (contractible_iff_id_nullhomotopic Y).mpr ⟨⟨a,ha⟩, ⟨⟨⟨fun p ↦
    ⟨corner Y (line p), corner_mem hc hsub ⟨a,ha⟩ hs (hline p)⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact ((corner_continuous hc.isClosed hsub hs).comp_continuous hcont hline).subtype_mk _
  · intro y
    apply Subtype.ext
    simpa [line] using corner_fix y.property (hsub y.property)
  · intro y
    apply Subtype.ext
    simpa [line] using corner_fix ha (hsub ha)
