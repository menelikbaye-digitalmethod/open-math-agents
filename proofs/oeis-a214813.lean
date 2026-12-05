import OMAStatements.S_oeis_a214813

namespace OMA.S_oeis_a214813

private theorem sqDist_comm {R : Type*} [CommRing R] (p q : R × R × R) :
    sqDist p q = sqDist q p := by
  unfold sqDist
  ring

private def edge (i j : Fin 5) : Fin 5 × Fin 5 := (min i j, max i j)

private abbrev IsBipyramid (E : Finset (Fin 5 × Fin 5))
    (c u v w x : Fin 5) : Prop :=
  w ≠ x ∧ edge c u ∈ E ∧ edge c v ∈ E ∧ edge c w ∈ E ∧ edge c x ∈ E ∧
    edge u v ∈ E ∧ edge u w ∈ E ∧ edge v w ∈ E ∧
    edge u x ∈ E ∧ edge v x ∈ E

private abbrev HasBipyramid (E : Finset (Fin 5 × Fin 5)) : Prop :=
  ∃ c u v w x : Fin 5, IsBipyramid E c u v w x

-- Use the three vertices outside the deleted edge as the common face.
private def vertex (i j : Fin 5) (k : ℕ) : Fin 5 :=
  (((List.finRange 5).filter (fun v => v != i && v != j) ++ [i, j])[k]?).getD 0

private theorem bipyramid_after_erase (e : Fin 5 × Fin 5) :
    HasBipyramid ((pairs 5).erase e) := by
  have cert : ∀ i j : Fin 5, IsBipyramid ((pairs 5).erase (i, j))
      (vertex i j 0) (vertex i j 1) (vertex i j 2) (vertex i j 3) (vertex i j 4) := by
    unfold IsBipyramid
    decide
  rcases e with ⟨i, j⟩
  exact ⟨_, _, _, _, _, cert i j⟩

private theorem bipyramid_of_large {E : Finset (Fin 5 × Fin 5)}
    (hsub : E ⊆ pairs 5) (hcard : 9 ≤ E.card) : HasBipyramid E := by
  have htotal : (pairs 5).card = 10 := by decide
  have hmissing : ((pairs 5) \ E).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, htotal]
    omega
  obtain ⟨e, he⟩ := Finset.card_le_one_iff_subset_singleton.mp hmissing
  have herase : (pairs 5).erase e ⊆ E := by
    intro ij hij
    by_contra h
    have hm := Finset.mem_erase.mp hij
    exact hm.1 (Finset.mem_singleton.mp (he (Finset.mem_sdiff.mpr ⟨hm.2, h⟩)))
  obtain ⟨c, u, v, w, x, hd, hcu, hcv, hcw, hcx, huv, huw, hvw, hux, hvx⟩ :=
    bipyramid_after_erase e
  exact ⟨c, u, v, w, x, hd, herase hcu, herase hcv, herase hcw, herase hcx,
    herase huv, herase huw, herase hvw, herase hux, herase hvx⟩

private def neighbor : Fin 12 → ℤ × ℤ × ℤ :=
  ![(-1, -1, 0), (-1, 0, -1), (-1, 0, 1), (-1, 1, 0),
    (0, -1, -1), (0, -1, 1), (0, 1, -1), (0, 1, 1),
    (1, -1, 0), (1, 0, -1), (1, 0, 1), (1, 1, 0)]

-- Integer vectors with squared norm two have two unit coordinates and a zero.
private theorem neighbor_complete (p : ℤ × ℤ × ℤ)
    (hp : sqDist p (0, 0, 0) = 2) : ∃ i, p = neighbor i := by
  rcases p with ⟨x, y, z⟩
  simp only [sqDist, sub_zero] at hp
  have bound (t : ℤ) (ht : t ^ 2 ≤ 2) : -1 ≤ t ∧ t ≤ 1 := by
    obtain ⟨hl, hu⟩ : -2 ≤ t ∧ t ≤ 2 :=
      abs_le_of_sq_le_sq' (ht.trans (by decide)) (by decide)
    interval_cases t <;> first | (norm_num at ht; done) | norm_num
  obtain ⟨hxl, hxu⟩ := bound x (by linarith only [hp, sq_nonneg y, sq_nonneg z])
  obtain ⟨hyl, hyu⟩ := bound y (by linarith only [hp, sq_nonneg x, sq_nonneg z])
  obtain ⟨hzl, hzu⟩ := bound z (by linarith only [hp, sq_nonneg x, sq_nonneg y])
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    first | (exfalso; norm_num at hp; done) | decide

-- Each edge of the cuboctahedral shell is in just one triangle on that shell.
set_option maxHeartbeats 2000000 in
private theorem shell_common_neighbor_unique :
    ∀ i j k l : Fin 12,
      sqDist (neighbor i) (neighbor j) = 2 →
      sqDist (neighbor i) (neighbor k) = 2 →
      sqDist (neighbor j) (neighbor k) = 2 →
      sqDist (neighbor i) (neighbor l) = 2 →
      sqDist (neighbor j) (neighbor l) = 2 → k = l := by
  decide

private def shift (p c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1 - c.1, p.2.1 - c.2.1, p.2.2 - c.2.2)

private theorem shift_self (c : ℤ × ℤ × ℤ) : shift c c = (0, 0, 0) := by
  simp [shift]

private theorem sqDist_shift (p q c : ℤ × ℤ × ℤ) :
    sqDist (shift p c) (shift q c) = sqDist p q := by
  unfold shift sqDist
  dsimp only
  ring

private theorem fcc_five_bound (p : Fin 5 → ℤ × ℤ × ℤ)
    (hsep : ∀ i j, i ≠ j → 2 ≤ sqDist (p i) (p j)) :
    (contacts fun i j => sqDist (p i) (p j) = 2).card ≤ 8 := by
  by_contra! h
  let E := contacts fun i j => sqDist (p i) (p j) = 2
  have hEc : 9 ≤ E.card := h
  have hEs : E ⊆ pairs 5 := Finset.filter_subset _ _
  have touching (i j : Fin 5) (hij : edge i j ∈ E) :
      sqDist (p i) (p j) = 2 := by
    have hd := (Finset.mem_filter.mp hij).2
    rcases le_total i j with hle | hle
    · simpa only [edge, min_eq_left hle, max_eq_right hle] using hd
    · rw [sqDist_comm (p i) (p j)]
      simpa only [edge, min_eq_right hle, max_eq_left hle] using hd
  obtain ⟨c, u, v, w, x, hwx, hcu, hcv, hcw, hcx, huv, huw, hvw, hux, hvx⟩ :=
    bipyramid_of_large hEs hEc
  have reach (i : Fin 5) (hi : edge c i ∈ E) : ∃ k, shift (p i) (p c) = neighbor k := by
    apply neighbor_complete
    rw [← shift_self (p c), sqDist_shift, sqDist_comm]
    exact touching c i hi
  obtain ⟨i, hi⟩ := reach u hcu
  obtain ⟨j, hj⟩ := reach v hcv
  obtain ⟨k, hk⟩ := reach w hcw
  obtain ⟨l, hl⟩ := reach x hcx
  have shell_edge {r s : Fin 5} {m n : Fin 12}
      (hr : shift (p r) (p c) = neighbor m) (hs : shift (p s) (p c) = neighbor n)
      (hrs : edge r s ∈ E) : sqDist (neighbor m) (neighbor n) = 2 := by
    rw [← hr, ← hs, sqDist_shift]
    exact touching r s hrs
  have hkl := shell_common_neighbor_unique i j k l
    (shell_edge hi hj huv) (shell_edge hi hk huw) (shell_edge hj hk hvw)
    (shell_edge hi hl hux) (shell_edge hj hl hvx)
  have heq : shift (p w) (p c) = shift (p x) (p c) := by rw [hk, hl, hkl]
  have hzero : sqDist (p w) (p x) = 0 := by
    rw [← sqDist_shift (p w) (p x) (p c), heq]
    simp [sqDist]
  have hn := hsep w x hwx
  omega

private theorem a_five_le : a 5 ≤ 8 := by
  apply csSup_le'
  rintro _ ⟨p, _, hp, rfl⟩
  exact fcc_five_bound p hp

-- A triangular bipyramid. The integer coordinates have a common denominator of three.
private def coords : Fin 5 → ℤ × ℤ × ℤ :=
  ![(0, 0, 0), (6, 0, 0), (3, 3, 0), (3, 1, 2), (3, 1, -2)]

private def weightedSqDist (p q : ℤ × ℤ × ℤ) : ℤ :=
  (p.1 - q.1)^2 + 3 * (p.2.1 - q.2.1)^2 + 6 * (p.2.2 - q.2.2)^2

private noncomputable def center (p : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((p.1 : ℝ) / 3, (p.2.1 : ℝ) * Real.sqrt 3 / 3, (p.2.2 : ℝ) * Real.sqrt 6 / 3)

private theorem center_dist (p q : ℤ × ℤ × ℤ) :
    9 * sqDist (center p) (center q) = (weightedSqDist p q : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold center sqDist weightedSqDist
  push_cast
  calc
    _ = ((p.1 : ℝ) - q.1)^2 +
        ((p.2.1 : ℝ) - q.2.1)^2 * Real.sqrt 3 ^ 2 +
        ((p.2.2 : ℝ) - q.2.2)^2 * Real.sqrt 6 ^ 2 := by ring
    _ = _ := by rw [h3, h6]; ring

private theorem b_five_ge : 9 ≤ b 5 := by
  classical
  unfold b
  apply le_csSup
  · refine ⟨(pairs 5).card, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · refine ⟨fun i => center (coords i), ?_, ?_⟩
    · intro i j hij
      have hsep : ∀ i j : Fin 5, i ≠ j → 36 ≤ weightedSqDist (coords i) (coords j) := by
        decide
      have h : (36 : ℝ) ≤ (weightedSqDist (coords i) (coords j) : ℝ) := by
        exact_mod_cast hsep i j hij
      linarith only [h, center_dist (coords i) (coords j)]
    · have hcount :
          (contacts fun i j => weightedSqDist (coords i) (coords j) = 36).card = 9 := by
        decide
      have hedge :
          (contacts fun i j => sqDist (center (coords i)) (center (coords j)) = 4) =
            (contacts fun i j => weightedSqDist (coords i) (coords j) = 36) := by
        ext ⟨i, j⟩
        simp only [contacts, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hd := center_dist (coords i) (coords j)
        constructor
        · intro h
          have hn : (weightedSqDist (coords i) (coords j) : ℝ) = 36 := by
            linarith only [h, hd]
          exact_mod_cast hn
        · intro h
          have hn : (weightedSqDist (coords i) (coords j) : ℝ) = 36 := by
            exact_mod_cast h
          linarith only [hn, hd]
      rw [hedge, hcount]

end OMA.S_oeis_a214813

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214813.main) := by
  intro h
  have heq := h.1 5 (by decide) (by decide)
  have ha := OMA.S_oeis_a214813.a_five_le
  have hb := OMA.S_oeis_a214813.b_five_ge
  omega
