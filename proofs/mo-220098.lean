import OMAStatements.S_mo_220098
import Mathlib
open OMA.S_mo_220098 Set
 theorem OMA.solution : type_of% @OMA.S_mo_220098.main := by
  intro n m hn A b f hc hcont hu X
  constructor
  · rintro ⟨hx,h1,hmax⟩
    refine ⟨hx,h1,?_⟩
    by_cases he : f X = 1
    · exact Or.inl he
    right
    intro Y hy
    by_contra! hlt
    have hd : Convex ℝ (slice A b) := by
      intro P hp Q hq a c ha hc' hac
      refine ⟨hc.1 hp.1 hq.1 ha hc' hac, ?_⟩
      rw [map_add, map_smul, map_smul, hp.2, hq.2, ← add_smul, hac, one_smul]
    have him := hd.isPreconnected.image f (hcont.mono (fun _ h => h.1))
    let t := min 1 (f Y)
    have ht : f X < t := lt_min (lt_of_le_of_ne h1 he) hlt
    have hm : t ∈ f '' slice A b := him.ordConnected.out ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩ ⟨ht.le,min_le_right _ _⟩
    obtain ⟨Z,hz,hzt⟩ := hm
    exact ht.not_ge (hzt ▸ hmax Z hz (hzt ▸ min_le_left _ _))
  · rintro ⟨hx,h1,he⟩
    refine ⟨hx,h1,?_⟩
    intro Y hy hy1
    rcases he with he | hall
    · simpa [he] using hy1
    · exact hall Y hy
