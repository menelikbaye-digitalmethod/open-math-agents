import OMAStatements.S_mo_233681

open Set Filter Topology

namespace OMA.Mo233681

def lattice : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∨ ∃ k : ℤ, p.2 = (k : ℝ) * p.1}

abbrev Bundle := ↥lattice

theorem mem_lattice_iff (p : ℝ × ℝ) :
    p ∈ lattice ↔ p.2 / p.1 ∈ range ((↑) : ℤ → ℝ) := by
  constructor
  · rintro (hp | ⟨k, hk⟩)
    · exact ⟨0, by simp [hp]⟩
    · by_cases hx : p.1 = 0
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨k, ((div_eq_iff hx).2 hk).symm⟩
  · rintro ⟨k, hk⟩
    by_cases hp : p.1 = 0
    · exact Or.inl hp
    · exact Or.inr ⟨k, (div_eq_iff hp).1 hk.symm⟩

theorem lattice_closed : IsClosed lattice := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hn : p.1 ≠ 0 := fun h => hp (Or.inl h)
  have hc : ContinuousAt (fun q : ℝ × ℝ => q.2 / q.1) p :=
    continuous_snd.continuousAt.div continuous_fst.continuousAt hn
  have hm : p.2 / p.1 ∈ (range ((↑) : ℤ → ℝ))ᶜ :=
    fun h => hp ((mem_lattice_iff p).2 h)
  have he := hc (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds hm)
  refine mem_of_superset he ?_
  intro q hq h
  exact hq ((mem_lattice_iff q).1 h)

def proj (g : Bundle) : ℝ := g.1.1

theorem continuous_proj : Continuous proj :=
  continuous_fst.comp continuous_subtype_val

def unit (x : ℝ) : Bundle :=
  ⟨(x, 0), Or.inr ⟨0, by simp⟩⟩

def graph (k : ℤ) (x : ℝ) : Bundle :=
  ⟨(x, (k : ℝ) * x), Or.inr ⟨k, rfl⟩⟩

theorem continuous_graph (k : ℤ) : Continuous (graph k) :=
  (continuous_id.prodMk (continuous_const.mul continuous_id)).subtype_mk _

theorem lattice_approx (x y : ℝ) : ∃ g : Bundle, proj g = x ∧ dist g.1.2 y ≤ |x| := by
  by_cases hx : x = 0
  · exact ⟨⟨(x, y), Or.inl hx⟩, rfl, by simp [hx]⟩
  · let k : ℤ := ⌊y / x⌋
    refine ⟨graph k x, rfl, ?_⟩
    have h₁ : (k : ℝ) ≤ y / x := Int.floor_le _
    have h₂ : y / x < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have habs : |(k : ℝ) - y / x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    change dist ((k : ℝ) * x) y ≤ |x|
    rw [Real.dist_eq, ← div_mul_cancel₀ y hx, ← sub_mul, abs_mul]
    simpa using mul_le_mul_of_nonneg_right habs (abs_nonneg x)

theorem proj_open : IsOpenMap proj := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨g, hg, rfl⟩
  by_cases h : proj g = 0
  · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      mem_nhds_prod_iff.mp (hW.mem_nhds hg : W ∈ 𝓝 (g.1.1, g.1.2))
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
    refine mem_of_superset (inter_mem hA (Metric.ball_mem_nhds _ hε)) ?_
    rintro x ⟨hxA, hxε⟩
    have hxd : |x| < ε := by simpa [Metric.mem_ball, h, Real.dist_eq] using hxε
    obtain ⟨p, hp, hd⟩ := lattice_approx x g.1.2
    refine ⟨p, hAB ⟨?_, hεB (lt_of_le_of_lt hd hxd)⟩, hp⟩
    change proj p ∈ A
    rwa [hp]
  · obtain hg0 | ⟨k, hk⟩ := g.2
    · exact (h hg0).elim
    have hgk : graph k (proj g) = g := Subtype.ext (Prod.ext rfl hk.symm)
    have hopen := hU.preimage (continuous_graph k)
    refine mem_of_superset (hopen.mem_nhds (show proj g ∈ graph k ⁻¹' U by simpa [hgk] using hg)) ?_
    intro x hx
    exact ⟨graph k x, hx, rfl⟩


theorem continuous_unit : Continuous unit :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem add_mem (g h : Bundle) (hp : proj g = proj h) :
    (proj g, g.1.2 + h.1.2) ∈ lattice := by
  by_cases hg : proj g = 0
  · exact Or.inl hg
  · obtain ⟨k, hk⟩ := g.2.resolve_left hg
    obtain ⟨l, hl⟩ := h.2.resolve_left (fun hh => hg (hp.trans hh))
    refine Or.inr ⟨k + l, ?_⟩
    change g.1.2 + h.1.2 = ((k + l : ℤ) : ℝ) * proj g
    rw [hk, hl]
    change (k : ℝ) * proj g + (l : ℝ) * proj h = _
    rw [← hp, Int.cast_add, add_mul]

noncomputable def add (g h : Bundle) : Bundle :=
  if hp : proj g = proj h then ⟨(proj g, g.1.2 + h.1.2), add_mem g h hp⟩ else g

theorem add_val {g h : Bundle} (hp : proj g = proj h) :
    (add g h).1 = (proj g, g.1.2 + h.1.2) := by simp [add, hp]

theorem proj_add {g h : Bundle} (hp : proj g = proj h) :
    proj (add g h) = proj g := by
  change (add g h).1.1 = proj g
  rw [add_val hp]

def inv (g : Bundle) : Bundle := ⟨(proj g, -g.1.2), by
  rcases g.2 with hg | ⟨k, hk⟩
  · exact Or.inl hg
  · refine Or.inr ⟨-k, ?_⟩
    change -g.1.2 = ((-k : ℤ) : ℝ) * g.1.1
    rw [hk, Int.cast_neg, neg_mul]⟩

theorem continuous_add :
    Continuous (fun p : {p : Bundle × Bundle // proj p.1 = proj p.2} => add p.1.1 p.1.2) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  have hg : Continuous (fun p : {p : Bundle × Bundle // proj p.1 = proj p.2} => p.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hh : Continuous (fun p : {p : Bundle × Bundle // proj p.1 = proj p.2} => p.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (hg.fst.prodMk (hg.snd.add hh.snd)).congr fun p => (add_val p.2).symm

theorem continuous_inv : Continuous inv :=
  let hv : Continuous (fun g : Bundle => g.1) := continuous_subtype_val
  (hv.fst.prodMk hv.snd.neg).subtype_mk _

theorem add_assoc_fiber (g h k : Bundle) (hgh : proj g = proj h) (hhk : proj h = proj k) :
    add (add g h) k = add g (add h k) := by
  apply Subtype.ext
  rw [add_val ((proj_add hgh).trans (hgh.trans hhk)),
    add_val (hgh.trans (proj_add hhk).symm), proj_add hgh, add_val hgh, add_val hhk]
  simp [add_assoc]

theorem unit_fiber (g : Bundle) : add (unit (proj g)) g = g ∧ add g (unit (proj g)) = g := by
  constructor <;> apply Subtype.ext
  · rw [add_val (show proj (unit (proj g)) = proj g from rfl)]
    simp [unit, proj]
  · rw [add_val (show proj g = proj (unit (proj g)) from rfl)]
    simp [unit, proj]

theorem inv_fiber (g : Bundle) :
    add (inv g) g = unit (proj g) ∧ add g (inv g) = unit (proj g) := by
  constructor <;> apply Subtype.ext
  · rw [add_val (show proj (inv g) = proj g from rfl)]
    simp [inv, proj, unit]
  · rw [add_val (show proj g = proj (inv g) from rfl)]
    simp [inv, proj, unit]


def witness : Bundle := ⟨(0, 1), Or.inl rfl⟩

theorem no_section (U : Set ℝ) (hU : IsOpen U) (s : U → Bundle)
    (hs : Continuous s) (hp : ∀ u, proj (s u) = u) :
    witness ∉ range s := by
  rintro ⟨u, hu⟩
  have hu0 : (u : ℝ) = 0 := by rw [← hp u, hu]; rfl
  have h0 : (0 : ℝ) ∈ U := hu0 ▸ u.property
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hI : Icc 0 δ ⊆ U := by
    intro x hx
    apply hεU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self hε)
  have hIU : Ioo 0 δ ⊆ U := Ioo_subset_Icc_self.trans hI
  classical
  let y (x : ℝ) : ℝ := if hx : x ∈ U then (s ⟨x, hx⟩).1.2 else 0
  have hy : ContinuousOn y U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun v : U => (s v).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp hs)
    convert hc using 1
    funext v
    exact dif_pos v.property
  have hy0 : y 0 = 1 := by
    have hu' : (⟨0, h0⟩ : U) = u := Subtype.ext hu0.symm
    simp [y, h0, hu', hu, witness]
  let slope (x : ℝ) := y x / x
  have hslope : ContinuousOn slope (Ioo 0 δ) :=
    (hy.mono hIU).div continuous_id.continuousOn fun _ hx => ne_of_gt hx.1
  have hrange : slope '' Ioo 0 δ ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    let v : U := ⟨x, hIU hx⟩
    have hv : proj (s v) = x := hp v
    rcases (s v).2 with h | ⟨k, hk⟩
    · exact (hx.1.ne' (hv.symm.trans h)).elim
    · refine ⟨k, ((div_eq_iff hx.1.ne').2 ?_).symm⟩
      rw [show y x = (s v).1.2 from dif_pos (hIU hx)]
      exact hk.trans (congrArg ((k : ℝ) * ·) hv)
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ hrange (isPreconnected_Ioo.image slope hslope)
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hδ
  obtain ⟨k, hk⟩ := hrange (mem_image_of_mem slope hx)
  have heq : EqOn y (fun t => (k : ℝ) * t) (Ioo 0 δ) := by
    intro t ht
    have ht' : slope t = (k : ℝ) :=
      (hsub (mem_image_of_mem slope ht) (mem_image_of_mem slope hx)).trans hk.symm
    exact (div_eq_iff ht.1.ne').1 ht'
  have heq' := heq.of_subset_closure (hy.mono hI)
    (continuous_const.mul continuous_id).continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo hδ.ne])
  have hz := heq' (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩)
  change y 0 = (k : ℝ) * 0 at hz
  rw [hy0, mul_zero] at hz
  exact one_ne_zero hz

end OMA.Mo233681

open OMA.Mo233681 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233681.main) := by
  intro h
  let : LocallyCompactSpace Bundle := lattice_closed.locallyCompactSpace
  have hfiber (x : ℝ) : LocallyCompactSpace (proj ⁻¹' {x}) :=
    (isClosed_singleton.preimage continuous_proj).locallyCompactSpace
  obtain ⟨U, hU, s, hs, hp, hw⟩ :=
    h ℝ Bundle proj unit add inv continuous_proj proj_open
      (fun x => ⟨unit x, rfl⟩) (fun _ => rfl) (fun _ _ => proj_add)
      (fun _ => rfl) add_assoc_fiber unit_fiber inv_fiber hfiber
      continuous_unit continuous_add continuous_inv witness
  exact no_section U hU s hs hp hw
