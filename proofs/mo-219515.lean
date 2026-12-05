import OMAStatements.S_mo_219515
import Mathlib
open Set OMA.S_mo_219515

private def stair (t : ℝ) : Set Plane :=
  ((Icc 0 t ×ˢ {0}) ∪ ({t} ×ˢ Icc 0 1)) ∪ (Icc t 1 ×ˢ {1})

private theorem memSt {x y t : ℝ} : (x,y) ∈ stair t ↔
    ((0 ≤ x ∧ x ≤ t) ∧ y = 0) ∨ (x = t ∧ 0 ≤ y ∧ y ≤ 1) ∨ ((t ≤ x ∧ x ≤ 1) ∧ y = 1) := by
  simp [stair, or_assoc]

private theorem hullSt (t : ℝ) (ht : t ∈ Ioo 0 1) : CR {(0,0), (1,1)} (stair t) := by
  have h0 := ht.1.le
  have h1 := ht.2.le
  have hc₀ := (isConnected_Icc h0).prod (isConnected_singleton (x := (0:ℝ)))
  have hc₁ := (isConnected_singleton (x := t)).prod (isConnected_Icc (show (0:ℝ) ≤ 1 by norm_num))
  have hc₂ := (isConnected_Icc h1).prod (isConnected_singleton (x := (1:ℝ)))
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [insert_subset_iff, singleton_subset_iff, memSt]
      constructor <;> grind
    · apply IsConnected.union _ (IsConnected.union _ hc₀ hc₁) hc₂
      · refine ⟨(t,1), ?_, ?_⟩ <;> simp [stair, h0, h1]
      · refine ⟨(t,0), ?_, ?_⟩ <;> simp [stair, h0, h1]
    · constructor <;> intro x y a b ha hb hax hxb <;> rw [memSt] at ha hb ⊢ <;> grind
  · intro T hT hTS
    apply Set.Subset.antisymm ?_ hTS
    intro p hp
    obtain ⟨x,y⟩ := p
    rw [memSt] at hp
    have ha := hT.1 (show ((0,0) : Plane) ∈ {(0,0),(1,1)} by simp)
    have hb := hT.1 (show ((1,1) : Plane) ∈ {(0,0),(1,1)} by simp)
    let f : Plane → ℝ := fun p => p.1 + p.2
    have hf : ContinuousOn f T := (continuous_fst.add continuous_snd).continuousOn
    have hxy : x+y ∈ Icc (f (0,0)) (f (1,1)) := by change 0+0 ≤ x+y ∧ x+y ≤ 1+1; grind
    obtain ⟨⟨u,v⟩, huv, he⟩ := hT.2.1.isPreconnected.intermediate_value ha hb hf hxy
    change u+v = x+y at he
    have hm := memSt.mp (hTS huv)
    have heq : (u,v) = (x,y) := by apply Prod.ext <;> dsimp <;> grind
    exact heq ▸ huv

theorem OMA.solution : type_of% @OMA.S_mo_219515.main := by
  constructor
  · intro P
    refine ⟨{x | ∃ S, CR P S ∧ x ∈ S}, fun _ => Iff.rfl, ?_⟩
    intro U hU
    exact Set.ext hU
  · intro hc
    let g : Ioo (0:ℝ) 1 → {S : Set Plane // CR {(0,0),(1,1)} S} := fun t => ⟨stair t, hullSt t t.property⟩
    have hg : Function.Injective g := by
      intro a b hab
      have he : stair a = stair b := congrArg Subtype.val hab
      have hm : ((a:ℝ),(1/2:ℝ)) ∈ stair a := memSt.mpr (Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩))
      rw [he, memSt] at hm
      apply Subtype.ext
      grind
    letI : Countable {S : Set Plane // CR {(0,0),(1,1)} S} := hc
    have hcount : Countable (Ioo (0:ℝ) 1) := hg.countable
    have hcount' : (Ioo (0:ℝ) 1).Countable := Set.countable_coe_iff.mp hcount
    have hbad := Cardinal.Real.Ioo_countable_iff.mp hcount'
    linarith
