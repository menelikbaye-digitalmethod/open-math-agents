import OMAStatements.S_mo_230665
import Mathlib
open OMA.S_mo_230665
private theorem cs (b) (x) : coord (sheet b x) = x := by by_cases h : x = 0 <;> simp [sheet,h,coord]
private theorem injS (b) : Function.Injective (sheet b) := by
  intro x y h
  simpa only [cs] using congrArg coord h

theorem OMA.solution : type_of% @OMA.S_mo_230665.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G X _ _ _ _ q
    refine ⟨fun U => Iff.rfl, ?_⟩
    intro U hU
    change IsOpen (q ⁻¹' (q '' U))
    have eq : q ⁻¹' (q '' U) = ⋃ g : G, (fun x : X => g • x) ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
        exact Set.mem_iUnion.mpr ⟨g,by simpa [Set.mem_preimage,hg] using hy⟩
      · intro hx
        obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
        exact ⟨g • x,hg,Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))⟩
    rw [eq]
    exact isOpen_iUnion fun g => hU.preimage (Homeomorph.smul (α := X) g).continuous
  · intro b
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_def.mpr fun U h => h b
    · exact injS b
    · intro U hU a
      by_cases hab : a = b
      · subst a
        simpa [(injS b).preimage_image] using hU
      · have eq : sheet a ⁻¹' (sheet b '' U) = U ∩ ({0} : Set ℝ)ᶜ := by
          ext x
          constructor
          · rintro ⟨y,hy,he⟩
            have hyx : y = x := by simpa only [cs] using congrArg coord he
            subst y
            refine ⟨hy, ?_⟩
            intro hx
            have hx' : x = 0 := hx
            subst x
            simp [sheet,Ne.symm hab] at he
          · rintro ⟨hx,hne⟩
            have hn : x ≠ 0 := hne
            exact ⟨x,hx,by simp [sheet,hn]⟩
        rw [eq]
        exact hU.inter isOpen_compl_singleton
  · intro p
    cases p with
    | regular x h => exact ⟨false,x,by simp [sheet,h]⟩
    | origin b => exact ⟨b,0,by simp [sheet]⟩
  · intro a b
    exact ⟨id,contDiff_id,fun x y h => by simpa only [id_eq,cs] using congrArg coord h⟩
  · intro h
    have hn : Line.origin false ≠ Line.origin true := by intro he; cases he
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hn
    have hop := (hU false).inter (hV true)
    have hz : (0 : ℝ) ∈ (sheet false ⁻¹' U) ∩ (sheet true ⁻¹' V) := by simpa [sheet] using And.intro hu hv
    have hc : (0 : ℝ) ∈ closure ({0} : Set ℝ)ᶜ := by rw [closure_compl_singleton]; trivial
    obtain ⟨x,⟨hx,hy⟩,hne⟩ := mem_closure_iff.mp hc _ hop hz
    have hn' : x ≠ 0 := hne
    exact Set.disjoint_left.mp hd hx (by simpa [Set.mem_preimage,sheet,hn'] using hy)
