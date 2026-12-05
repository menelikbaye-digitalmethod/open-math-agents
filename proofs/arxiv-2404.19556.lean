import OMAStatements.S_arxiv_2404_19556
import Mathlib

open Finset
open OMA.S_arxiv_2404_19556

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19556.main := by
  classical
  intro V E u m M hcard hsum hm hu
  by_cases hM : 0 < M
  swap
  · have hfalse (x : V) : False := hM (hm.trans_le ((hu x).1.trans (hu x).2))
    refine ⟨fun _ => 0, fun x => (hfalse x).elim, ?_⟩
    intro e he
    obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [hcard e he]; decide)
    exact (hfalse x).elim
  have h2 : (1 : ℝ) < 2 := by norm_num
  have habs (x : V) : 0 < |u x| := hm.trans_le (hu x).1
  let t (x : V) := Real.logb 2 (M / |u x|)
  let B := 1 + Real.logb 2 (M / m)
  let rank (x : V) :=
    if 0 < u x then 2 * ⌊(t x + 1) / 2⌋₊ else 2 * ⌊t x / 2⌋₊ + 1
  have ht₀ (x : V) : 0 ≤ t x := by
    apply (Real.logb_nonneg_iff h2 (div_pos hM (habs x))).mpr
    exact (le_div_iff₀ (habs x)).mpr (by simpa using (hu x).2)
  have ht_bound (x : V) : 1 + t x ≤ B := by
    have h := Real.logb_le_logb_of_le h2 (div_pos hM (habs x))
      (div_le_div_of_nonneg_left hM.le hm (hu x).1)
    dsimp [B,t]
    linarith
  have hband (x : V) : (rank x : ℝ) ≤ t x + 1 ∧ t x < (rank x : ℝ) + 1 := by
    dsimp [rank]
    split
    · push_cast
      have hfloor := Nat.floor_le (show 0 ≤ (t x + 1) / 2 by linarith [ht₀ x])
      have hceil := Nat.lt_floor_add_one ((t x + 1) / 2)
      exact ⟨by linarith, by linarith⟩
    · push_cast
      have hfloor := Nat.floor_le (show 0 ≤ t x / 2 by linarith [ht₀ x])
      have hceil := Nat.lt_floor_add_one (t x / 2)
      exact ⟨by linarith, by linarith⟩
  have hCap (x : V) : rank x ≤ ⌊B⌋₊ := by
    have h := (hband x).1
    apply (Nat.le_floor_iff (by linarith [ht₀ x, ht_bound x] : 0 ≤ B)).mpr
    linarith [ht_bound x]
  have hSame (x y : V) (h : rank x = rank y) : 0 < u x ↔ 0 < u y := by
    by_cases hx : 0 < u x <;> by_cases hy : 0 < u y <;> simp [hx, hy]
    all_goals simp [rank, hx, hy] at h; omega
  have hHalf (x y : V) (hxy : 2 * |u x| ≤ |u y|) : t y ≤ t x - 1 := by
    have hle : M / |u y| ≤ (M / |u x|) / 2 := by
      rw [show (M / |u x|) / 2 = M / (|u x| * 2) by
        field_simp [(habs x).ne'] <;> ring]
      exact div_le_div_of_nonneg_left hM.le (mul_pos (habs x) (by norm_num)) (by linarith)
    calc
      t y ≤ Real.logb 2 ((M / |u x|) / 2) :=
        Real.logb_le_logb_of_le h2 (div_pos hM (habs y)) hle
      _ = t x - 1 := by
        rw [Real.logb_div (div_ne_zero hM.ne' (habs x).ne') (by norm_num),
          show Real.logb 2 2 = 1 by norm_num [Real.logb_self_eq_one_iff]]
  have hBetter (x y z : V) (hz : u x + u y + u z = 0)
      (hr : rank x = rank y) : rank z < rank x := by
    have hs := hSame x y hr
    have hAbs : |u z| = |u x| + |u y| := by
      by_cases hx : 0 < u x
      · have hy := hs.mp hx
        rw [abs_of_nonpos (by linarith : u z ≤ 0), abs_of_pos hx, abs_of_pos hy]
        linarith
      · have hy := mt hs.mpr hx
        rw [abs_of_nonneg (by linarith : 0 ≤ u z), abs_of_nonpos (le_of_not_gt hx),
          abs_of_nonpos (le_of_not_gt hy)]
        linarith
    have htz : t z < rank x := by
      rcases le_total |u x| |u y| with h | h
      · have ht := hHalf x z (by linarith)
        linarith [(hband x).2]
      · have ht := hHalf y z (by linarith)
        linarith [(hband y).2, congrArg (fun k : ℕ => (k : ℝ)) hr]
    have hle' : (rank z : ℝ) < ((rank x + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(hband z).1]
    have hle : rank z < rank x + 1 := by exact_mod_cast hle'
    have hne : rank z ≠ rank x := by
      intro he
      have hsame := hSame z x he
      by_cases hx : 0 < u x
      · linarith [hs.mp hx, hsame.mpr hx]
      · have hy := mt hs.mpr hx
        have hzz := mt hsame.mp hx
        have hh : u x ≠ 0 := by
          intro hx'
          have hp := habs x
          simp [hx'] at hp
        have hlt : u x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hh
        linarith [le_of_not_gt hy, le_of_not_gt hzz]
    omega
  let c (x : V) := ⌊B⌋₊ - rank x
  refine ⟨c, ?_, ?_⟩
  · intro x
    have hB : 0 ≤ B := by linarith [ht₀ x, ht_bound x]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      (by simpa only [B] using Nat.floor_le hB)
  · intro e he
    have hsum_e := hsum e he
    obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := Finset.card_eq_three.mp (hcard e he)
    have htotal : u a + u b + u d = 0 := by
      simpa [Finset.sum_insert, hab, had, hbd, add_assoc] using hsum_e
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image ({a,b,d} : Finset V) rank
      ⟨a, by simp⟩
    refine ⟨w, hw, ?_⟩
    intro y hy hyw
    have hwle := hmin y hy
    have hlt : rank w < rank y := by
      apply lt_of_le_of_ne hwle
      intro heq
      have ha := hmin a (by simp)
      have hb := hmin b (by simp)
      have hd := hmin d (by simp)
      simp only [mem_insert, mem_singleton] at hw hy
      rcases hw with hw | hw | hw <;> rcases hy with hy | hy | hy <;> subst w <;> subst y
      all_goals first | exact hyw rfl | skip
      · exact (not_lt_of_ge hd) (hBetter a b d htotal heq)
      · exact (not_lt_of_ge hb) (hBetter a d b (by linarith) heq)
      · exact (not_lt_of_ge hd) (hBetter b a d (by linarith) heq)
      · exact (not_lt_of_ge ha) (hBetter b d a (by linarith) heq)
      · exact (not_lt_of_ge hb) (hBetter d a b (by linarith) heq)
      · exact (not_lt_of_ge ha) (hBetter d b a (by linarith) heq)
    dsimp [c]
    have := hCap y
    omega
