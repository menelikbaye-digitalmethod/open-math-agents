import OMAStatements.S_oeis_a321728

-- Problem: A321728: Number of integer partitions of n whose Young diagram cannot be partitioned into vertical sections of the same sizes as the parts
-- Upstream: statements/oeis-a321728.lean (declaration OMA.S_oeis_a321728.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)
-- Disprove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_oeis_a321728.Disproof

/-- For any partition `p` and any `j`, `colLen p j ≤ p.parts.card`. -/
private lemma colLen_le_card {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    colLen p j ≤ p.parts.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

/-- If `p` has a part strictly larger than `p.parts.card`, then `¬ CanSection p`. -/
private lemma not_canSection_of_gt_card {n : ℕ} (p : Nat.Partition n)
    (h : ∃ x ∈ p.parts, p.parts.card < x) : ¬ CanSection p := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx, hcard⟩ := h
  have hx_sort : x ∈ p.parts.sort (· ≥ ·) := (Multiset.mem_sort _).mpr hx
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx_sort
  have hcol := hf (f i)
  have hi_mem : i ∈ Finset.univ.filter (fun k => f k = f i) := by simp
  have hle : (p.parts.sort (· ≥ ·)).get i ≤
      (Finset.univ.filter (fun k => f k = f i)).sum (fun k => (p.parts.sort (· ≥ ·)).get k) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
  rw [hi, hcol] at hle
  have := colLen_le_card p (f i).val
  omega

/-- The partition `6 = 2 + 2 + 2`. -/
private def p222 : Nat.Partition 6 where
  parts := {2, 2, 2}
  parts_pos := by intro x hx; simp at hx; omega
  parts_sum := by decide

/-- `p222` cannot be vertically sectioned: every part is even, while `colLen p222 0 = 3` is odd. -/
private lemma not_canSection_p222 : ¬ CanSection p222 := by
  rintro ⟨f, hf⟩
  have h0 := hf ⟨0, by omega⟩
  have hcol0 : colLen p222 0 = 3 := by decide
  rw [hcol0] at h0
  have heven : 2 ∣ (Finset.univ.filter (fun i => f i = ⟨0, by omega⟩)).sum
      (fun i => (p222.parts.sort (· ≥ ·)).get i) := by
    refine Finset.dvd_sum fun i _ => ?_
    have hmem : (p222.parts.sort (· ≥ ·)).get i ∈ p222.parts :=
      (Multiset.mem_sort _).mp (List.get_mem _ _)
    simp [p222] at hmem
    exact dvd_of_eq hmem.symm
  rw [h0] at heven
  omega

/-- Helper to prove `IsHalfLoopGraphical p` when `p.parts = m` given explicit `(A, h)` on `Fin k`. -/
private lemma hlg_of_eq {n k : ℕ} (p : Nat.Partition n) (hk : p.parts.card = k)
    (A : Fin k → Fin k → Bool) (h : Fin k → Bool)
    (hsym : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false)
    (hdeg : ((Finset.univ : Finset (Fin k)).val.map
      (fun v => (Finset.univ.filter (fun w => A v w = true)).card
                  + (if h v = true then 1 else 0))) = p.parts) :
    IsHalfLoopGraphical p := by
  subst hk
  exact ⟨A, h, hsym, hirr, hdeg⟩

/-- Every partition `p` of `6` with all parts `≤ p.parts.card` is half-loop-graphical. -/
private lemma hlg_of_all_le_card (p : Nat.Partition 6)
    (hle : ∀ x ∈ p.parts, x ≤ p.parts.card) : IsHalfLoopGraphical p := by
  -- The sorted list of parts of p has length ≤ 6, elements in {1..6}, sum = 6, sorted descending.
  set L := p.parts.sort (· ≥ ·)
  have hL_perm : (L : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
  have hL_sum : L.sum = 6 := by
    have := p.parts_sum
    rw [← hL_perm, Multiset.sum_coe] at this
    exact this
  have hL_pos : ∀ x ∈ L, 0 < x := fun x hx =>
    p.parts_pos ((Multiset.mem_sort _).mp hx)
  have hL_le : ∀ x ∈ L, x ≤ L.length := fun x hx => by
    have h1 := hle x ((Multiset.mem_sort _).mp hx)
    rwa [← hL_perm, Multiset.coe_card] at h1
  have hL_sorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  -- Enumerate all possible sorted lists L of positive integers summing to 6 with max ≤ length
  have hcases :
      L = [3, 2, 1] ∨ L = [3, 1, 1, 1] ∨ L = [2, 2, 2] ∨
      L = [2, 2, 1, 1] ∨ L = [2, 1, 1, 1, 1] ∨ L = [1, 1, 1, 1, 1, 1] := by
    rcases L with _ | ⟨a, L1⟩
    · simp at hL_sum
    have ha_pos : 0 < a := hL_pos a List.mem_cons_self
    rcases L1 with _ | ⟨b, L2⟩
    · simp at hL_sum hL_le; omega
    have hb_pos : 0 < b := hL_pos b (by simp)
    have hab : a ≥ b := (List.pairwise_cons.mp hL_sorted).1 b List.mem_cons_self
    rcases L2 with _ | ⟨c, L3⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hL_sum
      have ha_le : a ≤ 2 := hL_le a List.mem_cons_self
      omega
    have hc_pos : 0 < c := hL_pos c (by simp)
    have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sorted).2).1 c List.mem_cons_self
    rcases L3 with _ | ⟨d, L4⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hL_sum
      have ha_le : a ≤ 3 := hL_le a List.mem_cons_self
      have : (a = 3 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hd_pos : 0 < d := hL_pos d (by simp)
    have hcd : c ≥ d :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sorted).2).2).1
        d List.mem_cons_self
    rcases L4 with _ | ⟨e, L5⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hL_sum
      have : (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1 ∧ d = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have he_pos : 0 < e := hL_pos e (by simp)
    have hde : d ≥ e :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hL_sorted).2).2).2).1 e List.mem_cons_self
    rcases L5 with _ | ⟨f, L6⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hL_sum
      have : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hf_pos : 0 < f := hL_pos f (by simp)
    rcases L6 with _ | ⟨g, L7⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hL_sum
      have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hg_pos : 0 < g := hL_pos g (by simp)
    simp only [List.sum_cons] at hL_sum
    omega
  rcases hcases with h | h | h | h | h | h
  · -- [3, 2, 1]: edges 0-1, 0-2, half-loops at 0, 1
    have hp : p.parts = ({3, 2, 1} : Multiset ℕ) := by rw [← hL_perm, h]; rfl
    refine hlg_of_eq (k := 3) p (by rw [hp]; decide)
      (fun i j => (i == 0 && (j == 1 || j == 2)) || (j == 0 && (i == 1 || i == 2)))
      (fun i => i == 0 || i == 1)
      (by decide) (by decide) ?_
    rw [hp]; decide
  · -- [3, 1, 1, 1]: star 0-1, 0-2, 0-3, no half-loops
    have hp : p.parts = ({3, 1, 1, 1} : Multiset ℕ) := by rw [← hL_perm, h]; rfl
    refine hlg_of_eq (k := 4) p (by rw [hp]; decide)
      (fun i j => (i == 0 && j != 0) || (j == 0 && i != 0))
      (fun _ => false)
      (by decide) (by decide) ?_
    rw [hp]; decide
  · -- [2, 2, 2]: triangle K_3, no half-loops
    have hp : p.parts = ({2, 2, 2} : Multiset ℕ) := by rw [← hL_perm, h]; rfl
    refine hlg_of_eq (k := 3) p (by rw [hp]; decide)
      (fun i j => i != j)
      (fun _ => false)
      (by decide) (by decide) ?_
    rw [hp]; decide
  · -- [2, 2, 1, 1]: path 0-1-2-3, no half-loops
    have hp : p.parts = ({2, 2, 1, 1} : Multiset ℕ) := by rw [← hL_perm, h]; rfl
    refine hlg_of_eq (k := 4) p (by rw [hp]; decide)
      (fun i j => (i == 0 && j == 1) || (i == 1 && j == 0) ||
                  (i == 1 && j == 2) || (i == 2 && j == 1) ||
                  (i == 2 && j == 3) || (i == 3 && j == 2))
      (fun _ => false)
      (by decide) (by decide) ?_
    rw [hp]; decide
  · -- [2, 1, 1, 1, 1]: edges 0-1, 0-2, 3-4, no half-loops
    have hp : p.parts = ({2, 1, 1, 1, 1} : Multiset ℕ) := by rw [← hL_perm, h]; rfl
    refine hlg_of_eq (k := 5) p (by rw [hp]; decide)
      (fun i j => (i == 0 && j == 1) || (i == 1 && j == 0) ||
                  (i == 0 && j == 2) || (i == 2 && j == 0) ||
                  (i == 3 && j == 4) || (i == 4 && j == 3))
      (fun _ => false)
      (by decide) (by decide) ?_
    rw [hp]; decide
  · -- [1, 1, 1, 1, 1, 1]: empty graph + all half-loops
    have hp : p.parts = ({1, 1, 1, 1, 1, 1} : Multiset ℕ) := by rw [← hL_perm, h]; rfl
    refine hlg_of_eq (k := 6) p (by rw [hp]; decide)
      (fun _ _ => false)
      (fun _ => true)
      (by decide) (by decide) ?_
    rw [hp]; decide

end OMA.S_oeis_a321728.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321728.main) := by
  open OMA.S_oeis_a321728.Disproof in
  intro hmain
  have h6 := hmain 6
  let S1 : Finset (Nat.Partition 6) :=
    Finset.univ.filter (fun p : Nat.Partition 6 => ¬ OMA.S_oeis_a321728.CanSection p)
  let S2 : Finset (Nat.Partition 6) :=
    Finset.univ.filter (fun p : Nat.Partition 6 => ¬ OMA.S_oeis_a321728.IsHalfLoopGraphical p)
  have hsub : S2 ⊂ S1 := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨p222, ?_, ?_⟩
      · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_canSection_p222
      · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        refine hlg_of_all_le_card p222 ?_
        intro x hx
        simp [p222] at hx
        have hcard : p222.parts.card = 3 := by decide
        omega
    · intro p hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hgt : ∃ x ∈ p.parts, p.parts.card < x := by
        by_contra hno
        push Not at hno
        exact hp (hlg_of_all_le_card p hno)
      exact not_canSection_of_gt_card p hgt
  have hlt : S2.card < S1.card := Finset.card_lt_card hsub
  have heq : S1.card = S2.card := by convert h6
  omega
