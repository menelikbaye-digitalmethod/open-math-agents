import OMAStatements.S_mo_307234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307234.main := by
  classical
  intro n hn hart ι D U K hD hU hK hKU hUD hd hclosed hc f hf
  have outside (i : ι) : U i \ K i ⊆ D \ ⋃ j, K j := by
    intro x hx
    refine ⟨hUD i hx.1, ?_⟩
    intro hxK
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxK
    by_cases hij : i = j
    · subst j; exact hx.2 hj
    · exact Set.disjoint_left.mp (hd i j hij) hx.1 (hKU j hj)
  have ext (i : ι) : ∃ g, DifferentiableOn ℂ g (U i) ∧ Set.EqOn g f (U i \ K i) :=
    hart (U i) (K i) (hU i) (hK i) (hKU i) (hc i) f (hf.mono (outside i))
  choose e he heq using ext
  let g : (Fin n → ℂ) → ℂ := fun x => if h : ∃ i, x ∈ U i then e h.choose x else f x
  have ge (i : ι) (x) (hx : x ∈ U i) : g x = e i x := by
    have hex : ∃ j, x ∈ U j := ⟨i, hx⟩
    have hi : hex.choose = i := by
      by_contra h
      exact Set.disjoint_left.mp (hd hex.choose i h) hex.choose_spec hx
    simp only [g, dif_pos hex, hi]
  have gf : Set.EqOn g f (D \ ⋃ i, K i) := by
    intro x hx
    by_cases hu : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hu
      rw [ge i x hi]
      exact heq i ⟨hi, fun hk => hx.2 (Set.mem_iUnion.mpr ⟨i, hk⟩)⟩
    · simp [g, hu]
  refine ⟨g, ?_, gf⟩
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  by_cases hu : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hu
    apply ((he i).differentiableAt ((hU i).mem_nhds hi)).congr_of_eventuallyEq
    filter_upwards [(hU i).mem_nhds hi] with y hy
    exact ge i y hy
  · have hxout : x ∈ D \ ⋃ i, K i := by
      refine ⟨hx, ?_⟩
      intro hk
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hk
      exact hu ⟨i, hKU i hi⟩
    have hopen : IsOpen (D \ ⋃ i, K i) := hD.sdiff hclosed
    apply (hf.differentiableAt (hopen.mem_nhds hxout)).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hxout] with y hy
    exact gf hy
