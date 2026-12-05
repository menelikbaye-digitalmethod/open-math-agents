import OMAStatements.S_oeis_a259614

open OMA.S_oeis_a259614

private theorem orbit_add (n i k : ℕ) :
    orbit n (i + k) = orbit (orbit n i) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg collatzStep ih

private theorem exists_last_index {p : ℕ → Prop} [DecidablePred p] {stop : ℕ}
    (h : ∃ i, i ≤ stop ∧ p i) :
    ∃ i, i ≤ stop ∧ p i ∧ ∀ j, i < j → j ≤ stop → ¬ p j := by
  let indices := (Finset.range (stop + 1)).filter p
  have mem_indices (i : ℕ) : i ∈ indices ↔ i ≤ stop ∧ p i := by
    simp [indices]
  obtain ⟨i, hi⟩ := h
  have hne : indices.Nonempty := ⟨i, (mem_indices i).2 hi⟩
  obtain ⟨hz, hpz⟩ := (mem_indices _).1 (indices.max'_mem hne)
  exact ⟨indices.max' hne, hz, hpz, fun j hj hbound hpj =>
    (not_le_of_gt hj) (indices.le_max' j ((mem_indices j).2 ⟨hbound, hpj⟩))⟩

private theorem hit_mod_three {x : ℕ} (h : isT x) : x % 3 ≠ 0 := by
  simp only [isT, Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem orbit_mod_three {n : ℕ} (hn : n % 3 ≠ 0) (i : ℕ) :
    orbit n i % 3 ≠ 0 := by
  induction i with
  | zero => exact hn
  | succ i ih =>
      rw [orbit, collatzStep]
      split <;> omega

private theorem hit_of_last_three_mod_four {x y : ℕ}
    (hx : x % 4 = 3) (hx3 : x % 3 ≠ 0)
    (hy : y = (3 * x + 1) / 2) (hy4 : y % 4 ≠ 3) : isT y := by
  have hx8 : x % 8 = 3 := by omega
  let k := x / 8
  have hx' : x = 8 * k + 3 := by dsimp [k]; omega
  have hy' : y = 12 * k + 5 := by omega
  have hk : k % 3 ≠ 0 := by
    intro h
    have := Nat.mod_add_div k 3
    omega
  simp only [isT, Bool.or_eq_true, beq_iff_eq]
  have := Nat.mod_add_div k 3
  omega

private theorem no_three_mod_four {n stop z : ℕ}
    (hstop : FirstOne n stop) (hz : LastHit n stop z) :
    ∀ i, z < i → i ≤ stop → orbit n i % 4 ≠ 3 := by
  by_contra! h
  obtain ⟨i, hi, ⟨hzi, hx⟩, hlast⟩ :=
    exists_last_index (p := fun i => z < i ∧ orbit n i % 4 = 3)
      (by obtain ⟨i, hzi, hi, hx⟩ := h; exact ⟨i, hi, hzi, hx⟩)
  have hx3 : orbit n i % 3 ≠ 0 := by
    have hm := orbit_mod_three (hit_mod_three hz.2.1) (i - z)
    rw [← orbit_add, Nat.add_sub_of_le (Nat.le_of_lt hzi)] at hm
    exact hm
  have hnext : orbit n (i + 1) = 3 * orbit n i + 1 := by
    rw [orbit, collatzStep, if_neg (by omega)]
  have hnext2 : orbit n ((i + 1) + 1) = (3 * orbit n i + 1) / 2 := by
    have heven : orbit n (i + 1) % 2 = 0 := by rw [hnext]; omega
    rw [orbit, collatzStep, if_pos heven, hnext]
  have hbound : (i + 1) + 1 ≤ stop := by
    have hfinal := hstop.1
    by_contra! hshort
    rcases show i = stop ∨ i + 1 = stop by omega with he | he
    · rw [← he] at hfinal
      omega
    · rw [← he, hnext] at hfinal
      omega
  have hy4 : orbit n ((i + 1) + 1) % 4 ≠ 3 := by
    intro hy
    exact hlast _ (by omega) hbound ⟨by omega, hy⟩
  exact hz.2.2 _ (by omega) hbound (hit_of_last_three_mod_four hx hx3 hnext2 hy4)

/-- The even steps after a good odd term pay for its initial increase. -/
private def weight (n : ℕ) : ℕ :=
  if n % 4 = 0 then n / 4 else if n % 2 = 0 then n / 2 else n

private theorem weight_odd {n : ℕ} (hn : n % 2 = 1) : weight n = n := by
  simp [weight, show n % 4 ≠ 0 by omega, show n % 2 ≠ 0 by omega]

private theorem weight_even_step {n : ℕ} (hn : n % 2 = 0) :
    weight (collatzStep n) ≤ weight n := by
  rw [collatzStep, if_pos hn]
  simp only [weight]
  split_ifs <;> omega

private theorem weight_odd_step {n : ℕ} (hn : n % 4 = 1) (hgt : 1 < n) :
    weight (collatzStep n) < weight n := by
  have hodd : n % 2 = 1 := by omega
  have hdiv : (3 * n + 1) % 4 = 0 := by omega
  rw [collatzStep, if_neg (by omega), weight_odd hodd]
  rw [weight, if_pos hdiv]
  omega

private theorem tail_weight_step {n stop z i : ℕ} (hstop : FirstOne n stop)
    (hgood : ∀ j, z < j → j ≤ stop → orbit n j % 4 ≠ 3)
    (hzi : z < i) (hbound : i < stop) :
    weight (orbit n (i + 1)) ≤ weight (orbit n i) := by
  rw [orbit]
  by_cases h : orbit n i % 2 = 0
  · exact weight_even_step h
  · have h4 := hgood i hzi (Nat.le_of_lt hbound)
    have hne : orbit n i ≠ 1 := hstop.2 ⟨i, hbound⟩
    exact (weight_odd_step (n := orbit n i) (by omega) (by omega)).le

private theorem tail_weight_antitone {n stop z : ℕ} (hstop : FirstOne n stop)
    (hgood : ∀ i, z < i → i ≤ stop → orbit n i % 4 ≠ 3) :
    ∀ j, j ≤ stop → ∀ i, z < i → i ≤ j → weight (orbit n j) ≤ weight (orbit n i) := by
  intro j
  induction j with
  | zero =>
      intro _ i hzi hij
      omega
  | succ j ih =>
      intro hj i hzi hij
      rcases eq_or_lt_of_le hij with h | h
      · subst i
        exact le_rfl
      · exact (tail_weight_step hstop hgood (by omega) (by omega)).trans
          (ih (by omega) i hzi (by omega))

private theorem last_hit_tail (n stop : ℕ) (hstop : FirstOne n stop)
    (hvisit : ∃ i, i ≤ stop ∧ isT (orbit n i)) :
    ∃ z, LastHit n stop z ∧
      (∀ i, z < i → i ≤ stop → (orbit n i) % 2 = 1 →
        ((orbit n i) % 12 = 1 ∨ (orbit n i) % 12 = 5) ∧ ¬ isT (orbit n i)) ∧
      (∀ i j, z < i → i < j → j ≤ stop → (orbit n i) % 2 = 1 →
        (orbit n j) % 2 = 1 → orbit n j < orbit n i) := by
  obtain ⟨z, hz⟩ := exists_last_index hvisit
  have hlast : LastHit n stop z := hz
  have hgood := no_three_mod_four hstop hlast
  refine ⟨z, hlast, ?_, ?_⟩
  · intro i hzi hi hodd
    have h4 := hgood i hzi hi
    have h3 := orbit_mod_three (hit_mod_three hz.2.1) (i - z)
    rw [← orbit_add, Nat.add_sub_of_le (Nat.le_of_lt hzi)] at h3
    exact ⟨by omega, hz.2.2 i hzi hi⟩
  · intro i j hzi hij hj hiOdd hjOdd
    have h4 := hgood i hzi (by omega)
    have hne : orbit n i ≠ 1 := hstop.2 ⟨i, by omega⟩
    have hstrict : weight (orbit n (i + 1)) < weight (orbit n i) := by
      rw [orbit]
      exact weight_odd_step (by omega) (by omega)
    have hle := tail_weight_antitone hstop hgood j hj (i + 1) (by omega) (by omega)
    calc
      orbit n j = weight (orbit n j) := (weight_odd hjOdd).symm
      _ ≤ weight (orbit n (i + 1)) := hle
      _ < weight (orbit n i) := hstrict
      _ = orbit n i := weight_odd hiOdd

private theorem possible_last_iff {t stop : ℕ} (hstop : FirstOne t stop) :
    PossibleLast t ↔
      isT t ∧ ∀ j : Fin (stop + 1), 0 < j.val → ¬ isT (orbit t j) := by
  constructor
  · rintro ⟨n, finish, i, _, hfinish, hi, rfl⟩
    refine ⟨hi.2.1, ?_⟩
    have hbound : i + stop ≤ finish := by
      by_contra! h
      have hif : i ≤ finish := hi.1
      have hreach : orbit (orbit n i) (finish - i) = 1 := by
        rw [← orbit_add, Nat.add_sub_of_le hif]
        exact hfinish.1
      exact hstop.2 ⟨finish - i, by omega⟩ hreach
    intro j hj
    rw [← orbit_add]
    have hjbound := j.isLt
    exact hi.2.2 _ (by omega) (by omega)
  · rintro ⟨ht, hno⟩
    have htpos : t > 0 := by
      simp only [isT, Bool.or_eq_true, beq_iff_eq] at ht
      omega
    refine ⟨t, stop, 0, htpos, hstop, ⟨Nat.zero_le _, ht, ?_⟩, rfl⟩
    exact fun j hj hbound => hno ⟨j, by omega⟩ hj

private instance (n stop : ℕ) : Decidable (FirstOne n stop) := by
  unfold FirstOne
  infer_instance

/-- Returns the first step at 1, capped by the supplied fuel. -/
private def firstOneWithin : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 1 then 0 else 1 + firstOneWithin fuel (collatzStep n)

private def lastPrefix : List ℕ := [17, 53, 341, 1109, 1205]

private def hitCandidates : List ℕ :=
  (List.range 34).flatMap (fun k => [36 * k + 17, 36 * k + 29])

private theorem mem_hit_candidates {n : ℕ} (hn : n ≤ 1205) (h : isT n) :
    n ∈ hitCandidates := by
  simp only [isT, Bool.or_eq_true, beq_iff_eq] at h
  refine List.mem_flatMap.mpr ⟨n / 36, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Each candidate is tested through its certified first visit to 1. -/
private def prefixCertificate (n : ℕ) : Bool :=
  if n ≤ 1205 then
    let stop := firstOneWithin 150 n
    decide (FirstOne n stop ∧
      ((∀ j : Fin (stop + 1), 0 < j.val → ¬ isT (orbit n j)) ↔ n ∈ lastPrefix))
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem prefix_certificate :
    hitCandidates.all prefixCertificate = true := by decide

private theorem check_prefix (t : ℕ) (ht : t ≤ 1205) :
    PossibleLast t ↔ t ∈ lastPrefix := by
  by_cases h : isT t
  · have hcert := List.all_eq_true.mp prefix_certificate t (mem_hit_candidates ht h)
    have hc : FirstOne t (firstOneWithin 150 t) ∧
        ((∀ j : Fin (firstOneWithin 150 t + 1), 0 < j.val → ¬ isT (orbit t j)) ↔
          t ∈ lastPrefix) := by
      simpa [prefixCertificate, ht] using hcert
    rw [possible_last_iff hc.1, hc.2, and_iff_right h]
  · have hn : t ∉ lastPrefix := by
      intro hm
      have hall : lastPrefix.all isT = true := by decide
      exact h (List.all_eq_true.mp hall t hm)
    refine iff_of_false (fun hp => h ?_) hn
    obtain ⟨n, stop, i, _, _, hi, rfl⟩ := hp
    exact hi.2.1

theorem OMA.solution : type_of% @OMA.S_oeis_a259614.main := by
  intro _
  refine ⟨fun n _ stop hstop hvisit => last_hit_tail n stop hstop hvisit, check_prefix, ?_⟩
  refine ⟨28, by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨by decide, 3, by decide, by decide⟩
