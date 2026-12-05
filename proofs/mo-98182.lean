import OMAStatements.S_mo_98182

open OMA.S_mo_98182

theorem OMA.solution : type_of% @OMA.S_mo_98182.main := by
  intro m n left right compatible
  let f := rounds left right compatible
  have hzero : (f 0).card = m*n := by simp [f, rounds]
  have hsub (k : ℕ) : f (k+1) ⊆ f k := Finset.filter_subset _ _
  have hstrict (k : ℕ) (h : f (k+1) ≠ f k) : (f (k+1)).card < (f k).card :=
    Finset.card_lt_card (ssubset_of_subset_of_ne (hsub k) h)
  have hcard (k : ℕ) (h : f (k+1) ≠ f k) : k+1+(f (k+1)).card ≤ m*n := by
    induction k with
    | zero => have := hstrict 0 h; omega
    | succ k ih =>
      have hprev : f (k+1) ≠ f k := by
        intro he
        apply h
        change prune left right compatible (f (k+1)) = f (k+1)
        rw [show (f (k+1)) = f k from he]
        exact he
      have := ih hprev
      have := hstrict (k+1) h
      omega
  have hstable : f (m*n+1) = f (m*n) := by
    by_contra hn
    have := hcard (m*n) hn
    omega
  change IsSimulation left right compatible (f (m*n)) ∧
    ∀ S, IsSimulation left right compatible S → S ⊆ f (m*n)
  constructor
  · intro a b hab
    have hh : (a,b) ∈ f (m*n+1) := hstable ▸ hab
    exact (Finset.mem_filter.mp hh).2
  · intro S hS
    suffices hs : ∀ k, S ⊆ f k from hs _
    intro k
    induction k with
    | zero => exact Finset.subset_univ _
    | succ k ih =>
      rintro ⟨a,b⟩ hab
      obtain ⟨hlabel, hmatch⟩ := hS a b hab
      apply Finset.mem_filter.mpr
      refine ⟨ih hab, hlabel, ?_⟩
      intro c hc
      obtain ⟨d, hd, hcd⟩ := hmatch c hc
      exact ⟨d, hd, ih hcd⟩
