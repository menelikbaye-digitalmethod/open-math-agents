import OMAStatements.S_oeis_a379404

-- Reduction oeis-a379404.R1 of A379404: Rectangular array, by descending antidiagonals: the Type 2 runlength index array of A039702 (primes mod 4); see Comments.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a379404_R1

open OMA.S_oeis_a379404

private theorem survives_block {a i : ℕ} (r : ℕ) :
    (∀ t ≤ r, residue (i + t) = a) → i ∈ remaining r := by
  induction r generalizing i with
  | zero => intro _; exact Set.mem_univ _
  | succ r ih =>
    intro h
    have hi := ih (fun t ht ↦ h t (by omega))
    have hj : i + 1 ∈ remaining r := ih (fun t ht ↦ by
      rw [show i + 1 + t = i + (t + 1) by omega]
      exact h (t + 1) (by omega))
    refine ⟨hi, ?_⟩
    rintro ⟨_, j, hleast, hne⟩
    have hlo : i < j := hleast.1.1
    have hhi : j ≤ i + 1 := hleast.2 ⟨by omega, hj⟩
    have he : j = i + 1 := by omega
    apply hne
    rw [he, h 1 (by omega)]
    simpa using h 0 (Nat.zero_le _)

private theorem exists_end_between {A : Set ℕ} {i j : ℕ}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) (hne : residue i ≠ residue j) :
    ∃ k ∈ RunEnds A, i ≤ k ∧ k < j := by
  classical
  let candidates := (Finset.Ico i j).filter fun k ↦ k ∈ A ∧ residue k = residue i
  have hmem : i ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hij⟩, hi, rfl⟩
  let hkNE : candidates.Nonempty := ⟨i, hmem⟩
  let k := candidates.max' hkNE
  have hk := Finset.mem_filter.mp (candidates.max'_mem hkNE)
  have hik := (Finset.mem_Ico.mp hk.1).1
  have hkj := (Finset.mem_Ico.mp hk.1).2
  have hsucc : ∃ u, k < u ∧ u ∈ A := ⟨j, hkj, hj⟩
  let u := Nat.find hsucc
  have hu := Nat.find_spec hsucc
  have huj : u ≤ j := Nat.find_min' hsucc ⟨hkj, hj⟩
  refine ⟨k, ⟨hk.2.1, u, ⟨hu, fun _ h ↦ Nat.find_min' hsucc h⟩, ?_⟩, hik, hkj⟩
  intro he
  have he' : residue u = residue i := he.symm.trans hk.2.2
  have huj' : u < j := by
    rcases lt_or_eq_of_le huj with hlt | heq
    · exact hlt
    · exact (hne ((congrArg residue heq).symm.trans he').symm).elim
  have humem : u ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hik.trans hu.1.le, huj'⟩, hu.2, he'⟩
  exact hu.1.not_ge (candidates.le_max' u humem)

private theorem infinite_rows
    (h : ∀ a ∈ ({1, 3} : Set ℕ), ∀ r B : ℕ, ∃ i > B, ∀ t ≤ r, residue (i + t) = a) :
    ∀ r : ℕ, (rowIndices r).Infinite := by
  intro r
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨i, hi, hbi⟩ := h 1 (by simp) r B
  obtain ⟨j, hj, hbj⟩ := h 3 (by simp) r i
  have hres : residue i ≠ residue j := by
    have h1 : residue i = 1 := by simpa using hbi 0 (Nat.zero_le _)
    have h3 : residue j = 3 := by simpa using hbj 0 (Nat.zero_le _)
    rw [h1, h3]
    decide
  obtain ⟨k, hk, hik, _⟩ := exists_end_between (survives_block r hbi) (survives_block r hbj) hj hres
  exact ⟨k, hk, hi.trans_le hik⟩

private theorem same_color_in_first_run {A : Set ℕ} {e a b : ℕ}
    (he : IsLeast (RunEnds A) e) (ha : a ∈ A) (hb : b ∈ A)
    (hab : a < b) (hbe : b ≤ e) : residue a = residue b := by
  by_contra hne
  obtain ⟨k, hk, _, hkb⟩ := exists_end_between ha hb hab hne
  exact (he.2 hk).not_gt (hkb.trans_le hbe)

private theorem first_end_decreases_iff {A : Set ℕ} {e e' : ℕ}
    (he : IsLeast (RunEnds A) e)
    (he' : IsLeast (RunEnds (A \ RunEnds A)) e') :
    e' < e ↔ ∃ a b : ℕ,
      IsGreatest {k | k < e ∧ k ∈ A \ RunEnds A} a ∧
      IsLeast {k | e < k ∧ k ∈ A \ RunEnds A} b ∧ residue a ≠ residue b := by
  let next := A \ RunEnds A
  change IsLeast (RunEnds next) e' at he'
  change e' < e ↔ ∃ a b : ℕ,
    IsGreatest {k | k < e ∧ k ∈ next} a ∧
    IsLeast {k | e < k ∧ k ∈ next} b ∧ residue a ≠ residue b
  have henext : e ∉ next := fun h ↦ h.2 he.1
  constructor
  · intro hh
    obtain ⟨ha, b, hb, hdiff⟩ := he'.1
    have hbe : e < b := by
      by_contra! hle
      exact hdiff (same_color_in_first_run he ha.1 hb.1.2.1 hb.1.1 hle)
    refine ⟨e', b, ⟨⟨hh, ha⟩, ?_⟩, ⟨⟨hbe, hb.1.2⟩, ?_⟩, hdiff⟩
    · intro k hk
      by_contra! hk_gt
      exact (hk.1.trans hbe).not_ge (hb.2 ⟨hk_gt, hk.2⟩)
    · intro k hk
      exact hb.2 ⟨hh.trans hk.1, hk.2⟩
  · rintro ⟨a, b, ha, hb, hdiff⟩
    have hsucc : IsLeast {k | a < k ∧ k ∈ next} b := by
      refine ⟨⟨ha.1.1.trans hb.1.1, hb.1.2⟩, ?_⟩
      intro k hk
      apply hb.2
      refine ⟨?_, hk.2⟩
      by_contra! hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact hk.1.not_ge (ha.2 ⟨hlt, hk.2⟩)
      · exact henext hk.2
    exact (he'.2 ⟨ha.1.2, b, hsucc, hdiff⟩).trans_lt ha.1.1

private theorem old_end_between {A : Set ℕ} {x y : ℕ}
    (hx : x ∈ RunEnds (A \ RunEnds A)) (hy : y ∈ RunEnds (A \ RunEnds A)) (hxy : x < y) :
    ∃ k ∈ RunEnds A, x < k ∧ k < y := by
  obtain ⟨hx, u, hu, hdiff⟩ := hx
  have hsuccessor : ∃ k, x < k ∧ k ∈ A := ⟨y, hxy, hy.1.1⟩
  classical
  let k := Nat.find hsuccessor
  have hk : IsLeast {j | x < j ∧ j ∈ A} k :=
    ⟨Nat.find_spec hsuccessor, fun _ hj ↦ Nat.find_min' hsuccessor hj⟩
  have hke : k ∈ RunEnds A := by
    by_contra hkn
    have heq : k = u := le_antisymm (hk.2 ⟨hu.1.1, hu.1.2.1⟩) (hu.2 ⟨hk.1.1, hk.1.2, hkn⟩)
    have hxu : residue x ≠ residue k := fun h ↦ hdiff (heq ▸ h)
    exact hx.2 ⟨hx.1, k, hk, hxu⟩
  refine ⟨k, hke, hk.1.1, ?_⟩
  exact lt_of_le_of_ne (hk.2 ⟨hxy, hy.1.1⟩) (fun h ↦ hy.1.2 (h ▸ hke))

private theorem all_entries_increase_of_first (hrows : ∀ r : ℕ, (rowIndices r).Infinite)
    (r : ℕ) (hfirst : entry r 0 < entry (r + 1) 0) (c : ℕ) : entry r c < entry (r + 1) c := by
  classical
  let a := Nat.nth (· ∈ rowIndices r)
  let b := Nat.nth (· ∈ rowIndices (r + 1))
  change 1 + a 0 < 1 + b 0 at hfirst
  change 1 + a c < 1 + b c
  have hgap (c : ℕ) : a c < b c := by
    induction c with
    | zero => omega
    | succ c ih =>
      have hbc : b c ∈ rowIndices (r + 1) := Nat.nth_mem_of_infinite (hrows _) c
      have hbcs : b (c + 1) ∈ rowIndices (r + 1) := Nat.nth_mem_of_infinite (hrows _) (c + 1)
      obtain ⟨k, hk, hbk, hkb⟩ := old_end_between hbc hbcs
        (Nat.nth_strictMono (hrows (r + 1)) (Nat.lt_succ_self c))
      have heq : a (Nat.count (· ∈ rowIndices r) k) = k := Nat.nth_count hk
      have hle : c + 1 ≤ Nat.count (· ∈ rowIndices r) k := by
        apply Nat.succ_le_of_lt
        apply (Nat.nth_lt_nth (hrows r)).mp
        change a c < a (Nat.count (· ∈ rowIndices r) k)
        exact heq.symm ▸ ih.trans hbk
      have hbound : a (c + 1) ≤ k := heq ▸ (Nat.nth_monotone (hrows r) hle)
      exact hbound.trans_lt hkb
  have := hgap c
  omega

/-- Shiu's constant strings theorem for the two reduced residues modulo four. -/
def H1 : Prop := ∀ a ∈ ({1, 3} : Set ℕ), ∀ r B : ℕ,
  ∃ i > B, ∀ t ≤ r, residue (i + t) = a

/-- Beyond some round, if the old first endpoint has surviving neighbors on both
sides, deletion joins those two neighbors into one run. -/
def H2 : Prop := ∃ R : ℕ, ∀ r ≥ R, ∀ e, IsLeast (rowIndices r) e → ∀ a b,
  IsGreatest {k | k < e ∧ k ∈ remaining (r + 1)} a →
  IsLeast {k | e < k ∧ k ∈ remaining (r + 1)} b → residue a = residue b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379404.main := by
  intro h1 h2
  have hrows := infinite_rows h1
  refine ⟨hrows, ?_⟩
  obtain ⟨R, hR⟩ := h2
  intro c
  refine ⟨R, fun r hr ↦ all_entries_increase_of_first hrows r ?_ c⟩
  let e := Nat.nth (· ∈ rowIndices r) 0
  let e' := Nat.nth (· ∈ rowIndices (r + 1)) 0
  have he : IsLeast (rowIndices r) e := by
    have h := Nat.isLeast_nth_of_infinite (hrows r) 0
    exact ⟨h.1.1, fun _ hi ↦ h.2 ⟨hi, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩⟩
  have he' : IsLeast (rowIndices (r + 1)) e' := by
    have h := Nat.isLeast_nth_of_infinite (hrows (r + 1)) 0
    exact ⟨h.1.1, fun _ hi ↦ h.2 ⟨hi, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩⟩
  have hne : e' ≠ e := fun eq ↦ he'.1.1.2 (eq.symm ▸ he.1)
  have hnlt : ¬ e' < e := by
    intro hlt
    obtain ⟨a, b, ha, hb, hdiff⟩ := (first_end_decreases_iff he he').mp hlt
    exact hdiff (hR r hr e he a b ha hb)
  change 1 + e < 1 + e'
  omega

end OMA.R_oeis_a379404_R1
