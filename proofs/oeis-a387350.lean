import OMAStatements.S_oeis_a387350
import Mathlib.Tactic

namespace OMA.S_oeis_a387350

private theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold phi
  nlinarith

private theorem phi_bounds : (1618 / 1000 : ℝ) < phi ∧ phi < 1619 / 1000 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  constructor
  · by_contra! hc
    unfold phi at hc
    nlinarith [mul_nonneg (show 0 ≤ (2236 / 1000 : ℝ) - Real.sqrt 5 by linarith)
      (show 0 ≤ (2236 / 1000 : ℝ) + Real.sqrt 5 by linarith)]
  · by_contra! hc
    unfold phi at hc
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 5 - (2238 / 1000 : ℝ) by linarith)
      (show 0 ≤ (2238 / 1000 : ℝ) + Real.sqrt 5 by linarith)]

-- The hit condition is a half-open interval for the fractional part of n * phi.
private theorem hit_at (n k : ℤ) (t : ℝ) (ht : (n : ℝ) * phi = k + t)
    (h0 : 0 ≤ t) (h1 : t < 1) :
    hit n ↔ t < (phi - 1) / 2 := by
  obtain ⟨hp, hP⟩ := phi_bounds
  have hk : ⌊(n : ℝ) * phi⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hcoef : 0 < 2 - phi := by linarith
  have hlow : 0 ≤ (2 - phi) * t := mul_nonneg hcoef.le h0
  have hupp : (2 - phi) * t < 2 - phi := by
    simpa using mul_lt_mul_of_pos_left h1 hcoef
  have hid : (2 - phi) * ((phi - 1) / 2) = phi - 3 / 2 := by
    nlinarith [phi_sq]
  have hbase : ((k : ℝ) + n) * phi = 2 * k + n + (2 - phi) * t := by
    linear_combination (2 - phi) * ht + (n : ℝ) * phi_sq
  unfold hit difference
  dsimp
  rw [hk]
  have houter : ∀ a : ℤ,
      2 * k + n - 1 - ⌊(a : ℝ) * phi + 1 / 2⌋ = 1 ↔
        ((2 * k + n - 2 : ℤ) : ℝ) ≤ (a : ℝ) * phi + 1 / 2 ∧
          (a : ℝ) * phi + 1 / 2 < ((2 * k + n - 2 : ℤ) : ℝ) + 1 := by
    intro a
    rw [← Int.floor_eq_iff]
    omega
  rw [houter]
  by_cases hc : t < phi / 2
  · have ha : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = k + n - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [ha]
    push_cast
    have he : ((k : ℝ) + n - 1) * phi + 1 / 2 =
      2 * k + n + (2 - phi) * t - phi + 1 / 2 := by linarith
    rw [he]
    constructor
    · intro h
      apply lt_of_mul_lt_mul_left _ hcoef.le
      rw [hid]
      linarith [h.2]
    · intro h
      have hm := mul_lt_mul_of_pos_left h hcoef
      rw [hid] at hm
      constructor <;> linarith
  · have ha : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = k + n := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [ha]
    push_cast
    rw [hbase]
    constructor
    · intro h
      linarith [h.2]
    · intro h
      linarith

private theorem hit_rep (n : ℤ) (hn : hit n) :
    ∃ (k : ℤ) (t : ℝ), (n : ℝ) * phi = k + t ∧ 0 ≤ t ∧ t < (phi - 1) / 2 := by
  let k := ⌊(n : ℝ) * phi⌋
  let t := (n : ℝ) * phi - k
  have ht : (n : ℝ) * phi = k + t := by dsimp [t]; ring
  have h0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have h1 : t < 1 := by
    exact Int.fract_lt_one _
  exact ⟨k, t, ht, h0, (hit_at n k t ht h0 h1).mp hn⟩

-- For each shift, subtract the integer that puts the new fractional part in [0, 1).
private theorem returns (n k : ℤ) (t : ℝ) (ht : (n : ℝ) * phi = k + t)
    (h0 : 0 ≤ t) (hw : t < (phi - 1) / 2) :
    ¬hit (n + 1) ∧
    (hit (n + 2) ↔ t + 2 * phi - 3 < (phi - 1) / 2) ∧
    (hit (n + 3) ↔ 5 ≤ t + 3 * phi) ∧
    ¬hit (n + 4) ∧
    (t + 3 * phi < 5 → hit (n + 5)) := by
  obtain ⟨hp, hP⟩ := phi_bounds
  have next (d m : ℤ) (hl : 0 ≤ t + (d : ℝ) * phi - m)
      (hu : t + (d : ℝ) * phi - m < 1) :
      hit (n + d) ↔ t + (d : ℝ) * phi - m < (phi - 1) / 2 := by
    apply hit_at (n + d) (k + m) _ _ hl hu
    push_cast
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [next 1 1 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num
    linarith
  · exact next 2 3 (by norm_num; linarith) (by norm_num; linarith)
  · by_cases h : 5 ≤ t + 3 * phi
    · rw [next 3 5 (by norm_num; linarith) (by norm_num; linarith)]
      exact ⟨fun _ => h, fun _ => by norm_num; linarith⟩
    · rw [next 3 4 (by norm_num; linarith) (by norm_num; linarith)]
      exact ⟨fun hh => by norm_num at hh; linarith, fun hh => (h hh).elim⟩
  · rw [next 4 6 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num
    linarith
  · intro h
    rw [next 5 8 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num
    linarith

private theorem gap_two {n : ℤ} (h : hit n) (h1 : ¬hit (n + 1))
    (h2 : hit (n + 2)) : firstGap n 2 := by
  refine ⟨h, by decide, h2, ?_⟩
  intro e he hd
  interval_cases e
  exact h1

private theorem gap_three {n : ℤ} (h : hit n) (h1 : ¬hit (n + 1))
    (h2 : ¬hit (n + 2)) (h3 : hit (n + 3)) : firstGap n 3 := by
  refine ⟨h, by decide, h3, ?_⟩
  intro e he hd
  interval_cases e <;> assumption

private theorem gap_five {n : ℤ} (h : hit n) (h1 : ¬hit (n + 1))
    (h2 : ¬hit (n + 2)) (h3 : ¬hit (n + 3)) (h4 : ¬hit (n + 4))
    (h5 : hit (n + 5)) : firstGap n 5 := by
  refine ⟨h, by decide, h5, ?_⟩
  intro e he hd
  interval_cases e <;> assumption

private theorem gap_unique {n d e : ℤ} (hd : firstGap n d) (he : firstGap n e) :
    d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact (he.2.2.2 d hd.2.1 h hd.2.2.1).elim
  · exact h
  · exact (hd.2.2.2 e he.2.1 h he.2.2.1).elim

private theorem gap_cases {n d : ℤ} (hd : firstGap n d) :
    d = 2 ∨ d = 3 ∨ d = 5 := by
  obtain ⟨k, t, ht, h0, hw⟩ := hit_rep n hd.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := returns n k t ht h0 hw
  by_cases htwo : hit (n + 2)
  · exact Or.inl (gap_unique hd (gap_two hd.1 h1 htwo))
  by_cases hthree : hit (n + 3)
  · exact Or.inr (Or.inl (gap_unique hd (gap_three hd.1 h1 htwo hthree)))
  · exact Or.inr (Or.inr (gap_unique hd
      (gap_five hd.1 h1 htwo hthree h4 (h5 (lt_of_not_ge (hthree ∘ h3.mpr))))))

private theorem gap_examples : firstGap 13 2 ∧ firstGap 2 3 ∧ firstGap 5 5 := by
  obtain ⟨hp, hP⟩ := phi_bounds
  have atRow (n k : ℤ) (hl : 0 ≤ (n : ℝ) * phi - k)
      (hu : (n : ℝ) * phi - k < (phi - 1) / 2) :
      hit n ∧ (¬hit (n + 1) ∧
      (hit (n + 2) ↔ (n : ℝ) * phi - k + 2 * phi - 3 < (phi - 1) / 2) ∧
      (hit (n + 3) ↔ 5 ≤ (n : ℝ) * phi - k + 3 * phi) ∧
      ¬hit (n + 4) ∧
      ((n : ℝ) * phi - k + 3 * phi < 5 → hit (n + 5))) := by
    have ht : (n : ℝ) * phi = k + ((n : ℝ) * phi - k) := by ring
    exact ⟨(hit_at n k _ ht hl (by linarith)).mpr hu, returns n k _ ht hl hu⟩
  obtain ⟨h13, h131, h132, _, _, _⟩ :=
    atRow 13 21 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨h2, h21, h22, h23, _, _⟩ :=
    atRow 2 3 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨h5, h51, h52, h53, h54, h55⟩ :=
    atRow 5 8 (by norm_num; linarith) (by norm_num; linarith)
  exact ⟨gap_two h13 h131 (h132.mpr (by norm_num; linarith)),
    gap_three h2 h21 (fun h => by have hh := h22.mp h; norm_num at hh; linarith)
      (h23.mpr (by norm_num; linarith)),
    gap_five h5 h51 (fun h => by have hh := h52.mp h; norm_num at hh; linarith)
      (fun h => by have hh := h53.mp h; norm_num at hh; linarith) h54
      (h55 (by norm_num; linarith))⟩

end OMA.S_oeis_a387350

open OMA.S_oeis_a387350 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387350.main := by
  have hset : gaps = ({2, 3, 5} : Set ℤ) := by
    ext d
    change (∃ n : ℤ, 1 ≤ n ∧ firstGap n d) ↔ d ∈ ({2, 3, 5} : Set ℤ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, _, hd⟩
      exact gap_cases hd
    · obtain ⟨h2, h3, h5⟩ := gap_examples
      rintro (rfl | rfl | rfl)
      · exact ⟨13, by decide, h2⟩
      · exact ⟨2, by decide, h3⟩
      · exact ⟨5, by decide, h5⟩
  rw [hset]
  have h2 : (2 : ℤ) ∉ ({3, 5} : Set ℤ) := by simp
  have h3 : (3 : ℤ) ∉ ({5} : Set ℤ) := by simp
  rw [Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_singleton]
