import OMAStatements.S_mo_378030
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_378030.main := by
  intro N _ hN _ φ hφ hK
  obtain ⟨q, hq⟩ := hN
  obtain ⟨K, hK, hid⟩ := hK
  have hc : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨l, hl⟩ := hc.bddBelow
  obtain ⟨u, hu⟩ := hc.bddAbove
  let a : ℝ := min l 0 - 1
  let b : ℝ := max u 0 + 1
  have ha : a < 0 := by dsimp [a]; linarith [min_le_right l (0 : ℝ)]
  have hb : 0 < b := by dsimp [b]; linarith [le_max_right u (0 : ℝ)]
  have haK : (q, a) ∉ K := by
    intro h
    have hh : l ≤ a := hl ⟨(q,a), h, rfl⟩
    dsimp [a] at hh
    linarith [min_le_left l (0 : ℝ)]
  have hbK : (q, b) ∉ K := by
    intro h
    have hh : b ≤ u := hu ⟨(q,b), h, rfl⟩
    dsimp [b] at hh
    linarith [le_max_left u (0 : ℝ)]
  let f : ℝ → ℝ := fun t => (φ (q,t)).2
  have hf : Continuous f := continuous_snd.comp (hφ.comp (continuous_const.prodMk continuous_id))
  have hfa : f a = a := congrArg Prod.snd (hid _ haK)
  have hfb : f b = b := congrArg Prod.snd (hid _ hbK)
  have hz : (0 : ℝ) ∈ Icc (f a) (f b) := by
    rw [hfa, hfb]
    exact ⟨ha.le, hb.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (ha.trans hb).le hf.continuousOn hz
  exact ⟨φ (q,t), ⟨⟨(q,t), ⟨hq, mem_univ _⟩, rfl⟩, ⟨mem_univ _, ht⟩⟩⟩
