import OMAStatements.S_oeis_a066400

namespace OMA.S_oeis_a066400

-- Cancel the square factor of n, then use squarefreeness to divide the remaining root.
private theorem same_squarefree_part {d a m : ℕ} (hd : Squarefree d)
    (hd0 : 0 < d) (ha : 0 < a) (hs : IsSquare ((a ^ 2 * d) * m)) :
    ∃ b : ℕ, m = b ^ 2 * d := by
  obtain ⟨w, hw⟩ := hs
  have hw2 : (a ^ 2 * d) * m = w ^ 2 := by simpa [pow_two] using hw
  have haw : a ∣ w := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ⟨d * m, by rw [← hw2]; ring⟩
  obtain ⟨v, rfl⟩ := haw
  have hv : d * m = v ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
    calc
      a ^ 2 * (d * m) = (a ^ 2 * d) * m := by ring
      _ = (a * v) ^ 2 := hw2
      _ = a ^ 2 * v ^ 2 := by ring
  obtain ⟨b, rfl⟩ := hd.isRadical 2 v (hv ▸ dvd_mul_right d m)
  refine ⟨b, mul_left_cancel₀ hd0.ne' ?_⟩
  calc
    d * m = (d * b) ^ 2 := hv
    _ = d * (b ^ 2 * d) := by ring

-- Each factor from the two pairs occurs twice in the product of the four entries.
private theorem rectangle {d a : ℕ} (hd : 1 < d) (ha : 0 < a) :
    ∃ m, IsGrahamSet (a ^ 2 * d) m {a ^ 2 * d, a * (d * a + 1),
      (a + 1) * (d * a), m} ∧ m < (a + 1) ^ 2 * d := by
  have hda : a < d * a := by
    simpa using Nat.mul_lt_mul_of_pos_right hd ha
  let n := a ^ 2 * d
  let x := a * (d * a + 1)
  let y := (a + 1) * (d * a)
  let m := (a + 1) * (d * a + 1)
  have hnx : n < x := by dsimp [n, x]; nlinarith
  have hxy : x < y := by dsimp [x, y]; nlinarith
  have hym : y < m := by dsimp [y, m]; nlinarith
  have hnm : n < m := hnx.trans (hxy.trans hym)
  refine ⟨m, ⟨by simp, by simp, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> apply Finset.mem_Icc.mpr <;> omega
  · have hn' : n ∉ ({x, y, m} : Finset ℕ) := by
      simp [hnx.ne, (hnx.trans hxy).ne, hnm.ne]
    have hx' : x ∉ ({y, m} : Finset ℕ) := by
      simp [hxy.ne, (hxy.trans hym).ne]
    have hy' : y ∉ ({m} : Finset ℕ) := by simp [hym.ne]
    rw [Finset.prod_insert hn', Finset.prod_insert hx', Finset.prod_insert hy',
      Finset.prod_singleton]
    refine ⟨a * (a + 1) * (d * a) * (d * a + 1), ?_⟩
    dsimp [n, x, y, m]
    ring
  · have h : d * a + 1 < (a + 1) * d := by nlinarith
    calc
      m < (a + 1) * ((a + 1) * d) := Nat.mul_lt_mul_of_pos_left h (by omega)
      _ = (a + 1) ^ 2 * d := by ring

end OMA.S_oeis_a066400

open OMA.S_oeis_a066400 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066400.main := by
  intro n hn ht
  let C : Set ℕ := {k | ∃ S : Finset ℕ, IsGrahamSet n (G n) S ∧ S.card = k}
  have hC : C.Nonempty := by
    by_contra! h
    change sInf C = 2 at ht
    rw [h, Nat.sInf_empty] at ht
    omega
  have htmem : 2 ∈ C := ht ▸ Nat.sInf_mem hC
  obtain ⟨S, ⟨hnS, hmS, hsub, hs⟩, hcard⟩ := htmem
  have hnm : n < G n := by
    have hle := (Finset.mem_Icc.mp (hsub hnS)).2
    by_contra! h
    have he : G n = n := by omega
    have hc := Finset.card_le_card hsub
    simp [he, hcard] at hc
  have hpair : ({n, G n} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hnS
      · exact hmS
    · simp [hcard, hnm.ne]
  have hnG : IsSquare (n * G n) := by
    rwa [← hpair, Finset.prod_insert (by simpa using hnm.ne), Finset.prod_singleton] at hs
  obtain ⟨d, a, hd, ha, rfl, hdf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  by_cases h : d = 1
  · have hsingle : IsGrahamSet (a ^ 2 * d) (a ^ 2 * d) {a ^ 2 * d} := by
      refine ⟨by simp, by simp, by simp, ?_⟩
      exact ⟨a, by simp [h, pow_two]⟩
    exact (not_le_of_gt hnm) (Nat.sInf_le ⟨_, hsingle⟩)
  · obtain ⟨b, hb⟩ := same_squarefree_part hdf hd ha hnG
    have hab : a < b := by
      by_contra! hba
      have hle := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hba 2)
      rw [← hb] at hle
      exact (not_le_of_gt hnm) hle
    obtain ⟨m, hm, hlt⟩ := rectangle (d := d) (a := a) (by omega) ha
    have hG : G (a ^ 2 * d) ≤ m := Nat.sInf_le ⟨_, hm⟩
    have hle := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2)
    rw [← hb] at hle
    omega
