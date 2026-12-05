import OMAStatements.S_oeis_a290959
import Mathlib

open Finset

theorem small_bound (s : Finset (ℕ × ℕ)) (hs : IsLowerSet (s : Set (ℕ × ℕ)))
    (hc : s.card ≤ 5) (i j : ℕ) (hi : i < 5) (hj : j < 5) (hij : (i,j) ∈ s) :
    i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 1) := by
  by_contra h
  have hb : (1 ≤ i ∧ 2 ≤ j) ∨ (2 ≤ i ∧ 1 ≤ j) := by omega
  rcases hb with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
  · have hsub : ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ × ℕ)) ⊆ s := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> apply hs (show _ ≤ (i,j) by simp only [Prod.le_def]; omega) hij
    have := Finset.card_le_card hsub
    norm_num at this
    omega
  · have hsub : ({(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)} : Finset (ℕ × ℕ)) ⊆ s := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> apply hs (show _ ≤ (i,j) by simp only [Prod.le_def]; omega) hij
    have := Finset.card_le_card hsub
    norm_num at this
    omega

def boardBox (n : ℕ) := range n ×ˢ range n

def lowerFinite (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ boardBox n, y ≤ x → y ∈ s

instance (n : ℕ) (s : Finset (ℕ × ℕ)) : Decidable (lowerFinite n s) := by
  unfold lowerFinite
  infer_instance

def smallBox : Finset (ℕ × ℕ) := (boardBox 5).filter (fun z => z.1=0 ∨ z.2=0 ∨ (z.1=1 ∧ z.2=1))

def smallDiagrams : Finset (Finset (ℕ × ℕ)) := (smallBox.powersetCard 5).filter (lowerFinite 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_count5 : smallDiagrams.card = 7 := by decide +kernel

theorem finite_lower_iff (n : ℕ) (s : Finset (ℕ × ℕ)) (hsub : s ⊆ boardBox n) :
    lowerFinite n s ↔ IsLowerSet (s : Set (ℕ × ℕ)) := by
  constructor
  · intro h a b hab hb
    have hbb := hsub hb
    simp only [boardBox, mem_product, mem_range] at hbb
    apply h a hb b
    · simp only [boardBox, mem_product, mem_range]
      have : b.1 ≤ a.1 ∧ b.2 ≤ a.2 := hab
      omega
    · exact hab
  · intro h x hx y hy hle
    exact h hle hx

open Classical in
theorem diagrams_small :
    ((boardBox 5).powersetCard 5).filter (fun (s : Finset (ℕ × ℕ)) => IsLowerSet (s : Set (ℕ × ℕ))) = smallDiagrams := by
  classical
  ext s
  simp only [smallDiagrams, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩, hlow⟩
    refine ⟨⟨?_,hcard⟩, (finite_lower_iff 5 s hsub).2 hlow⟩
    intro z hz
    have hzbox := hsub hz
    have hh : z.1 < 5 ∧ z.2 < 5 := by simpa [boardBox] using hzbox
    have hb := small_bound s hlow (by omega) z.1 z.2 hh.1 hh.2 (by simpa using hz)
    exact mem_filter.mpr ⟨hzbox,hb⟩
  · rintro ⟨⟨hsub,hcard⟩, hlow⟩
    have hb : s ⊆ boardBox 5 := by intro z hz; exact (mem_filter.mp (hsub hz)).1
    exact ⟨⟨hb,hcard⟩,(finite_lower_iff 5 s hb).1 hlow⟩

def smallBox4 : Finset (ℕ × ℕ) := (boardBox 4).filter (fun z => z.1=0 ∨ z.2=0 ∨ (z.1=1 ∧ z.2=1))

def smallDiagrams4 : Finset (Finset (ℕ × ℕ)) := (smallBox4.powersetCard 4).filter (lowerFinite 4)

abbrev SmallShape4 := ↥smallDiagrams4

def smallMatrix4 : Matrix SmallShape4 SmallShape4 ℚ := Matrix.of fun p q => ((p.val ∩ q.val).card : ℚ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_count4 : smallDiagrams4.card = 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_det4 : smallMatrix4.det ≠ 0 := by decide +kernel

open Classical in
theorem diagrams_small4 :
    ((boardBox 4).powersetCard 4).filter (fun (s : Finset (ℕ × ℕ)) => IsLowerSet (s : Set (ℕ × ℕ))) = smallDiagrams4 := by
  classical
  ext s
  simp only [smallDiagrams4, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩, hlow⟩
    refine ⟨⟨?_,hcard⟩, (finite_lower_iff 4 s hsub).2 hlow⟩
    intro z hz
    have hzbox := hsub hz
    have hh : z.1 < 4 ∧ z.2 < 4 := by simpa [boardBox] using hzbox
    have hb := small_bound s hlow (by omega) z.1 z.2 (by omega) (by omega) (by simpa using hz)
    exact mem_filter.mpr ⟨hzbox,hb⟩
  · rintro ⟨⟨hsub,hcard⟩, hlow⟩
    have hb : s ⊆ boardBox 4 := by intro z hz; exact (mem_filter.mp (hsub hz)).1
    exact ⟨⟨hb,hcard⟩,(finite_lower_iff 4 s hb).1 hlow⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290959.main) := by
  intro h
  have hd4 : OMA.S_oeis_a290959.diagrams 4 = smallDiagrams4 := by
    simpa [OMA.S_oeis_a290959.diagrams, OMA.S_oeis_a290959.boardBox, boardBox] using diagrams_small4
  have hd5 : OMA.S_oeis_a290959.diagrams 5 = smallDiagrams := by
    simpa [OMA.S_oeis_a290959.diagrams, OMA.S_oeis_a290959.boardBox, boardBox] using diagrams_small
  have hr4 : OMA.S_oeis_a290959.intersectionRank 4 = 5 := by
    unfold OMA.S_oeis_a290959.intersectionRank OMA.S_oeis_a290959.Shape
    rw [hd4]
    change smallMatrix4.rank = 5
    rw [Matrix.rank_of_det_ne_zero small_det4]
    simpa using small_count4
  have hr5 : OMA.S_oeis_a290959.intersectionRank 5 ≤ 7 := by
    unfold OMA.S_oeis_a290959.intersectionRank OMA.S_oeis_a290959.Shape
    rw [hd5]
    have hh := Matrix.rank_le_card_width (Matrix.of fun p q : ↥smallDiagrams => ((p.val ∩ q.val).card : ℚ))
    simpa [small_count5] using hh
  have hh := h 4 (by omega)
  norm_num at hh
  have hv : (6 : ℕ).divisors.card = 4 := by decide +kernel
  omega