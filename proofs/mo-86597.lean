import OMAStatements.S_mo_86597
import Mathlib

theorem OMA.mo86597_key (s : Set ℝ) (f : ℝ → ℝ) (hf : StrictConvexOn ℝ s f) (a b c : ℝ)
    (ha : a ∈ s ∧ f a = 0) (hb : b ∈ s ∧ f b = 0) (hc : c ∈ s ∧ f c = 0)
    (hab : a < b) (hbc : b < c) : False := by
  have := hf.secant_strict_mono_aux1 ha.1 hc.1 hab hbc
  rw [ha.2, hb.2, hc.2] at this
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hf
  by_contra h
  have h3 : (3 : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard := by
    have := lt_of_not_ge h
    exact Order.add_one_le_of_lt this
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp ht
  have hx : x ∈ s ∧ f x = 0 := hts (by simp)
  have hy : y ∈ s ∧ f y = 0 := hts (by simp)
  have hz : z ∈ s ∧ f z = 0 := hts (by simp)
  have K := OMA.mo86597_key s f hf
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact K x y z hx hy hz h1 h3
    | exact K x z y hx hz hy h2 (by linarith)
    | exact K y x z hy hx hz (by linarith) h2
    | exact K y z x hy hz hx h3 (by linarith)
    | exact K z x y hz hx hy (by linarith) h1
    | exact K z y x hz hy hx (by linarith) (by linarith)
