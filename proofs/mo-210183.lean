import OMAStatements.S_mo_210183

open OMA.S_mo_210183

private theorem localGeometry : ∀ v : V, (steps v).length = 3 ∧
    (twoSteps v).Pairwise (fun a b => a.2 ≠ b.2 ∨ a.1 = b.1 + 1 ∨ b.1 = a.1 + 1) := by
  decide +kernel

private theorem geometry (m : ℕ) (v : V) :
    (steps v).length = 3 ∧
    ((twoSteps v).map (fun (a,w) => ((a : ZMod (m+2)),w))).Nodup := by
  haveI : Fact (1 < m+2) := ⟨by omega⟩
  obtain ⟨hd, hs⟩ := localGeometry v
  refine ⟨hd, List.pairwise_map.mpr (hs.imp ?_)⟩
  intro u v h uv
  have hv := congrArg Prod.snd uv
  have hu := congrArg Prod.fst uv
  change u.2 = v.2 at hv
  change (u.1 : ZMod (m+2)) = (v.1 : ZMod (m+2)) at hu
  rcases h with h | h | h
  · exact h hv
  · rw [h, Int.cast_add, Int.cast_one] at hu
    simpa using hu
  · rw [h, Int.cast_add, Int.cast_one] at hu
    simpa using hu

private def four : Fin 37 → Fin 4 := ![0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 3, 0, 1, 0, 1, 0, 0, 2, 1, 2, 0, 0, 1, 1, 2, 2, 0, 2, 0, 2, 1, 1, 1, 2, 0, 3]

private theorem fourWorks : internalProper four ∧ ∀ j,
    (touches 8 (edge j) → (3 : Fin 4) ≠ four j) ∧
    (touches 7 (edge j) → (3 : Fin 4) ≠ four j) ∧
    (touches 13 (edge j) → (2 : Fin 4) ≠ four j) ∧
    (touches 10 (edge j) → (2 : Fin 4) ≠ four j) := by
  unfold internalProper touches
  decide +kernel


private def allowed (row : List ℕ) (past : List (Fin 3)) (x : Fin 3) : Bool :=
  row.all (fun j => decide (x ≠ past.getD j 0))

private def canColour : List (List ℕ) → List (Fin 3) → Bool
  | [], _ => true
  | r :: rs, past => [0, 1, 2].any (fun x => allowed r past x && canColour rs (x :: past))

private def legalTrace : List (List ℕ × Fin 3) → List (Fin 3) → Prop
  | [], _ => True
  | (r,x) :: rs, past => allowed r past x = true ∧ legalTrace rs (x :: past)

private theorem possibleOfTrace (xs : List (List ℕ × Fin 3)) (past : List (Fin 3)) :
    legalTrace xs past → canColour (xs.map Prod.fst) past = true := by
  induction xs generalizing past with
  | nil => exact fun _ => rfl
  | cons rx xs ih =>
    rcases rx with ⟨r,x⟩
    rintro ⟨hx, hxs⟩
    apply List.any_eq_true.mpr
    exact ⟨x, (by fin_cases x <;> decide), Bool.and_eq_true_iff.mpr ⟨hx, ih _ hxs⟩⟩

private def colourRows : List (List ℕ) := [
[], [0], [1, 0], [2], [3, 0], [3], [1, 0], [1, 0], [4, 0], [7, 3], [6, 0, 1], [1, 0], [9, 0], [5, 4], [11, 1], [1], [2, 0], [0], [0, 1], [3], [2, 0], [5, 1], [1, 2], [8], [2, 0], [0, 1], [11, 2], [8], [5, 0], [1, 0], [4, 0], [4, 0, 1], [13, 4], [6, 0, 1], [8, 3], [12, 0, 6], [3, 1, 0, 2]]

private theorem exhausted : canColour colourRows [] = false := by decide +kernel

private theorem noThree (f : Fin 37 → Fin 3) (h : internalProper f) : False := by
  let xs : List (List ℕ × Fin 3) := [
    ([], f 0),
    ([0], f 1),
    ([1, 0], f 2),
    ([2], f 3),
    ([3, 0], f 4),
    ([3], f 5),
    ([1, 0], f 7),
    ([1, 0], f 6),
    ([4, 0], f 9),
    ([7, 3], f 8),
    ([6, 0, 1], f 11),
    ([1, 0], f 12),
    ([9, 0], f 13),
    ([5, 4], f 10),
    ([11, 1], f 14),
    ([1], f 17),
    ([2, 0], f 18),
    ([0], f 16),
    ([0, 1], f 23),
    ([3], f 20),
    ([2, 0], f 15),
    ([5, 1], f 19),
    ([1, 2], f 22),
    ([8], f 24),
    ([2, 0], f 21),
    ([0, 1], f 25),
    ([11, 2], f 26),
    ([8], f 27),
    ([5, 0], f 33),
    ([1, 0], f 34),
    ([4, 0], f 32),
    ([4, 0, 1], f 35),
    ([13, 4], f 28),
    ([6, 0, 1], f 36),
    ([8, 3], f 29),
    ([12, 0, 6], f 30),
    ([3, 1, 0, 2], f 31)]
  have valid : legalTrace xs [] := by
    refine ⟨?_, ?_⟩
    · rfl
    refine ⟨?_, ?_⟩
    · change (decide (f 1 ≠ f 0) && (true)) = true
      simp [h 1 0 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 2 ≠ f 0) && (decide (f 2 ≠ f 1) && (true))) = true
      simp [h 2 0 (by decide) (by unfold touches edge edges; decide), h 2 1 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 3 ≠ f 0) && (true)) = true
      simp [h 3 0 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 4 ≠ f 0) && (decide (f 4 ≠ f 3) && (true))) = true
      simp [h 4 0 (by decide) (by unfold touches edge edges; decide), h 4 3 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 5 ≠ f 1) && (true)) = true
      simp [h 5 1 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 7 ≠ f 4) && (decide (f 7 ≠ f 5) && (true))) = true
      simp [h 7 4 (by decide) (by unfold touches edge edges; decide), h 7 5 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 6 ≠ f 5) && (decide (f 6 ≠ f 7) && (true))) = true
      simp [h 6 5 (by decide) (by unfold touches edge edges; decide), h 6 7 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 9 ≠ f 3) && (decide (f 9 ≠ f 6) && (true))) = true
      simp [h 9 3 (by decide) (by unfold touches edge edges; decide), h 9 6 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 8 ≠ f 1) && (decide (f 8 ≠ f 5) && (true))) = true
      simp [h 8 1 (by decide) (by unfold touches edge edges; decide), h 8 5 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 11 ≠ f 3) && (decide (f 11 ≠ f 8) && (decide (f 11 ≠ f 9) && (true)))) = true
      simp [h 11 3 (by decide) (by unfold touches edge edges; decide), h 11 8 (by decide) (by unfold touches edge edges; decide), h 11 9 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 12 ≠ f 8) && (decide (f 12 ≠ f 11) && (true))) = true
      simp [h 12 8 (by decide) (by unfold touches edge edges; decide), h 12 11 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 13 ≠ f 2) && (decide (f 13 ≠ f 12) && (true))) = true
      simp [h 13 2 (by decide) (by unfold touches edge edges; decide), h 13 12 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 10 ≠ f 6) && (decide (f 10 ≠ f 9) && (true))) = true
      simp [h 10 6 (by decide) (by unfold touches edge edges; decide), h 10 9 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 14 ≠ f 2) && (decide (f 14 ≠ f 13) && (true))) = true
      simp [h 14 2 (by decide) (by unfold touches edge edges; decide), h 14 13 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 17 ≠ f 10) && (true)) = true
      simp [h 17 10 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 18 ≠ f 10) && (decide (f 18 ≠ f 17) && (true))) = true
      simp [h 18 10 (by decide) (by unfold touches edge edges; decide), h 18 17 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 16 ≠ f 18) && (true)) = true
      simp [h 16 18 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 23 ≠ f 16) && (decide (f 23 ≠ f 18) && (true))) = true
      simp [h 23 16 (by decide) (by unfold touches edge edges; decide), h 23 18 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 20 ≠ f 17) && (true)) = true
      simp [h 20 17 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 15 ≠ f 16) && (decide (f 15 ≠ f 20) && (true))) = true
      simp [h 15 16 (by decide) (by unfold touches edge edges; decide), h 15 20 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 19 ≠ f 17) && (decide (f 19 ≠ f 20) && (true))) = true
      simp [h 19 17 (by decide) (by unfold touches edge edges; decide), h 19 20 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 22 ≠ f 15) && (decide (f 22 ≠ f 20) && (true))) = true
      simp [h 22 15 (by decide) (by unfold touches edge edges; decide), h 22 20 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 24 ≠ f 14) && (true)) = true
      simp [h 24 14 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 21 ≠ f 19) && (decide (f 21 ≠ f 24) && (true))) = true
      simp [h 21 19 (by decide) (by unfold touches edge edges; decide), h 21 24 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 25 ≠ f 21) && (decide (f 25 ≠ f 24) && (true))) = true
      simp [h 25 21 (by decide) (by unfold touches edge edges; decide), h 25 24 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 26 ≠ f 14) && (decide (f 26 ≠ f 24) && (true))) = true
      simp [h 26 14 (by decide) (by unfold touches edge edges; decide), h 26 24 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 27 ≠ f 23) && (true)) = true
      simp [h 27 23 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 33 ≠ f 22) && (decide (f 33 ≠ f 27) && (true))) = true
      simp [h 33 22 (by decide) (by unfold touches edge edges; decide), h 33 27 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 34 ≠ f 27) && (decide (f 34 ≠ f 33) && (true))) = true
      simp [h 34 27 (by decide) (by unfold touches edge edges; decide), h 34 33 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 32 ≠ f 25) && (decide (f 32 ≠ f 34) && (true))) = true
      simp [h 32 25 (by decide) (by unfold touches edge edges; decide), h 32 34 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 35 ≠ f 26) && (decide (f 35 ≠ f 32) && (decide (f 35 ≠ f 34) && (true)))) = true
      simp [h 35 26 (by decide) (by unfold touches edge edges; decide), h 35 32 (by decide) (by unfold touches edge edges; decide), h 35 34 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 28 ≠ f 23) && (decide (f 28 ≠ f 27) && (true))) = true
      simp [h 28 23 (by decide) (by unfold touches edge edges; decide), h 28 27 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 36 ≠ f 26) && (decide (f 36 ≠ f 28) && (decide (f 36 ≠ f 35) && (true)))) = true
      simp [h 36 26 (by decide) (by unfold touches edge edges; decide), h 36 28 (by decide) (by unfold touches edge edges; decide), h 36 35 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 29 ≠ f 25) && (decide (f 29 ≠ f 32) && (true))) = true
      simp [h 29 25 (by decide) (by unfold touches edge edges; decide), h 29 32 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 30 ≠ f 22) && (decide (f 30 ≠ f 29) && (decide (f 30 ≠ f 33) && (true)))) = true
      simp [h 30 22 (by decide) (by unfold touches edge edges; decide), h 30 29 (by decide) (by unfold touches edge edges; decide), h 30 33 (by decide) (by unfold touches edge edges; decide)]
    refine ⟨?_, ?_⟩
    · change (decide (f 31 ≠ f 28) && (decide (f 31 ≠ f 29) && (decide (f 31 ≠ f 30) && (decide (f 31 ≠ f 36) && (true))))) = true
      simp [h 31 28 (by decide) (by unfold touches edge edges; decide), h 31 29 (by decide) (by unfold touches edge edges; decide), h 31 30 (by decide) (by unfold touches edge edges; decide), h 31 36 (by decide) (by unfold touches edge edges; decide)]
    trivial
  have hfalse := possibleOfTrace _ _ valid
  change canColour colourRows [] = true at hfalse
  rw [exhausted] at hfalse
  contradiction

/-- Possible terminal records with at most three cuts in a single block. -/
private def singles : List Strip := [
  ⟨(false, false), (false, false), 0, 0, 2⟩,
  ⟨(false, false), (false, false), 3, 1, 2⟩,
  ⟨(false, false), (true, false), 2, 1, 2⟩,
  ⟨(false, false), (true, false), 3, 2, 2⟩,
  ⟨(false, false), (false, true), 2, 1, 2⟩,
  ⟨(false, false), (false, true), 3, 2, 2⟩,
  ⟨(true, false), (false, false), 2, 1, 2⟩,
  ⟨(true, false), (false, false), 3, 2, 2⟩,
  ⟨(true, false), (true, false), 2, 2, 2⟩,
  ⟨(true, false), (true, false), 3, 2, 2⟩,
  ⟨(true, false), (true, true), 2, 2, 1⟩,
  ⟨(true, false), (true, true), 3, 2, 2⟩,
  ⟨(false, true), (false, false), 2, 1, 2⟩,
  ⟨(false, true), (false, false), 3, 2, 2⟩,
  ⟨(false, true), (false, true), 2, 2, 2⟩,
  ⟨(false, true), (false, true), 3, 2, 2⟩,
  ⟨(false, true), (true, true), 2, 2, 1⟩,
  ⟨(false, true), (true, true), 3, 2, 2⟩,
  ⟨(true, true), (true, false), 2, 2, 1⟩,
  ⟨(true, true), (true, false), 3, 2, 2⟩,
  ⟨(true, true), (false, true), 2, 2, 1⟩,
  ⟨(true, true), (false, true), 3, 2, 2⟩,
  ⟨(true, true), (true, true), 0, 2, 0⟩,
  ⟨(true, true), (true, true), 3, 2, 1⟩]

/-- Possible terminal records with at most three cuts after at least two blocks. -/
private def chains : List Strip := [
  ⟨(false, false), (false, false), 0, 0, 2⟩,
  ⟨(false, false), (false, false), 3, 1, 2⟩,
  ⟨(false, false), (true, false), 2, 1, 2⟩,
  ⟨(false, false), (true, false), 3, 2, 2⟩,
  ⟨(false, false), (false, true), 2, 1, 2⟩,
  ⟨(false, false), (false, true), 3, 2, 2⟩,
  ⟨(false, false), (true, true), 2, 2, 2⟩,
  ⟨(false, false), (true, true), 3, 2, 2⟩,
  ⟨(true, false), (false, false), 2, 1, 2⟩,
  ⟨(true, false), (false, false), 3, 2, 2⟩,
  ⟨(true, false), (true, true), 2, 2, 1⟩,
  ⟨(true, false), (true, true), 3, 2, 2⟩,
  ⟨(false, true), (false, false), 2, 1, 2⟩,
  ⟨(false, true), (false, false), 3, 2, 2⟩,
  ⟨(false, true), (true, true), 2, 2, 1⟩,
  ⟨(false, true), (true, true), 3, 2, 2⟩,
  ⟨(true, true), (false, false), 2, 2, 2⟩,
  ⟨(true, true), (false, false), 3, 2, 2⟩,
  ⟨(true, true), (true, false), 2, 2, 1⟩,
  ⟨(true, true), (true, false), 3, 2, 2⟩,
  ⟨(true, true), (false, true), 2, 2, 1⟩,
  ⟨(true, true), (false, true), 3, 2, 2⟩,
  ⟨(true, true), (true, true), 0, 2, 0⟩,
  ⟨(true, true), (true, true), 3, 2, 1⟩]


private def auditCuts : List (List ℕ) → List Bool → ℕ → Bool
  | [], past, k => decide (4 ≤ k ∨ lastBlock past k ∈ singles)
  | r :: rs, past, k => if 4 ≤ k then true else
    [false,true].all (fun x => auditCuts rs (x :: past) (k + newCuts r past x))

private theorem cutGrows (xs : List (List ℕ × Bool)) (past : List Bool) (k : ℕ) :
    k ≤ (followCut xs past k).cut := by
  induction xs generalizing past k with
  | nil => exact le_rfl
  | cons rx xs ih =>
    exact le_trans (Nat.le_add_right _ _) (ih _ _)

private theorem verifiedCut (xs : List (List ℕ × Bool)) (past : List Bool) (k : ℕ)
    (h : auditCuts (xs.map Prod.fst) past k = true) :
    4 ≤ (followCut xs past k).cut ∨ followCut xs past k ∈ singles := by
  induction xs generalizing past k with
  | nil => exact of_decide_eq_true h
  | cons rx xs ih =>
    rcases rx with ⟨r,x⟩
    by_cases hk : 4 ≤ k
    · exact Or.inl (le_trans hk (cutGrows _ _ _))
    · simp only [List.map_cons, auditCuts, if_neg hk] at h
      exact ih _ _ (List.all_eq_true.mp h x (by cases x <;> decide))

private def cutRows : List (List ℕ) := [
[], [0], [], [2, 0], [1], [3, 0], [2, 0], [5, 4], [1], [8, 0], [], [6], [0], [0], [3, 1], [4, 3], [2], [7, 0], [2], [], [3, 0], [6, 1], [3, 0], [2, 0], [5, 4], [7, 1, 0]]

set_option maxHeartbeats 900000 in
private theorem audited : auditCuts cutRows [] 0 = true := by decide +kernel

private theorem blockOK (f : V → Bool) : 4 ≤ (block f).cut ∨ block f ∈ singles := by
  apply verifiedCut
  have h : (assignments f).map Prod.fst = (List.finRange 26).map earlier := by
    simp [assignments, List.map_map, Function.comp_def]
  rw [h]
  have rows : (List.finRange 26).map earlier = cutRows := by decide +kernel
  rw [rows]
  exact audited

private theorem extendChecked :
    (∀ x ∈ singles, ∀ y ∈ singles, 4 ≤ (join x y).cut ∨ join x y ∈ chains) ∧
    (∀ x ∈ chains, ∀ y ∈ singles, 4 ≤ (join x y).cut ∨ join x y ∈ chains) ∧
    (∀ x ∈ chains, cutCondition x) := by
  unfold cutCondition
  decide +kernel

private theorem joined {xs : List Strip} {x y : Strip}
    (h : ∀ a ∈ xs, ∀ b ∈ singles, 4 ≤ (join a b).cut ∨ join a b ∈ chains)
    (hx : 4 ≤ x.cut ∨ x ∈ xs) (hy : 4 ≤ y.cut ∨ y ∈ singles) :
    4 ≤ (join x y).cut ∨ join x y ∈ chains := by
  rcases hx with hx | hx
  · left; change 4 ≤ x.cut + y.cut + across x.right y.left; omega
  rcases hy with hy | hy
  · left; change 4 ≤ x.cut + y.cut + across x.right y.left; omega
  exact h x hx y hy

private theorem finishChain (fs : List (V → Bool)) (s : Strip)
    (hs : 4 ≤ s.cut ∨ s ∈ chains) : cutCondition ((fs.map block).foldl join s) := by
  induction fs generalizing s with
  | nil =>
    change cutCondition s
    rcases hs with hs | hs
    · left; omega
    · exact extendChecked.2.2 _ hs
  | cons f fs ih =>
    exact ih _ (joined extendChecked.2.1 hs (blockOK f))

theorem OMA.solution : type_of% @OMA.S_mo_210183.main := by
  intro m
  refine ⟨geometry m, ⟨fun _ => four, fun _ => 3, fun _ => 2,
    fun _ => fourWorks.1, fun _ => fourWorks.2⟩, ?_, ?_⟩
  · rintro ⟨c, a, b, h, _⟩
    exact noThree _ (h 0)
  · intro f g rest _
    exact finishChain rest _ (joined extendChecked.1 (blockOK f) (blockOK g))
