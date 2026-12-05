import OMAStatements.S_oeis_a261870

open OMA.S_oeis_a261870 Relation

private def pathToOne (x : ℕ) : List ℕ → Prop
  | [] => x = 1
  | y :: ys => mixed x y ∧ pathToOne y ys

private theorem path_sound {x : ℕ} {xs : List ℕ} (h : pathToOne x xs) :
    ReflTransGen mixed x 1 := by
  induction xs generalizing x with
  | nil => change x = 1 at h; subst x; exact .refl
  | cons y ys ih => exact .head h.1 (ih h.2)

private theorem seen_mono : Monotone seen := by
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_insert _ _

private theorem seen_term (i : ℕ) : a109732 i ∈ seen i := by
  cases i with
  | zero => simp [a109732, seen]
  | succ i => exact Finset.mem_insert_self _ _

private theorem next_spec (i : ℕ) : a109732 (i+1) ∈ available (seen i) := by
  apply Nat.sInf_mem
  have hn : (seen i).Nonempty := ⟨_, seen_term i⟩
  let m := (seen i).max' hn
  have hm : m ∈ seen i := Finset.max'_mem _ _
  refine ⟨2*m+1, ?_, m, hm, Or.inl rfl⟩
  intro h
  have := Finset.le_max' (seen i) (2*m+1) h
  change 2*m+1 ≤ m at this
  omega

private theorem term_inj : Function.Injective a109732 := by
  have sep {i j : ℕ} (h : i < j) : a109732 i ≠ a109732 j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro e
    exact (next_spec k).1 (e ▸ seen_mono (by omega : i ≤ k) (seen_term i))
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (sep h e).elim
  · exact h
  · exact (sep h e.symm).elim

private theorem seen_iff (x i : ℕ) : x ∈ seen i ↔ ∃ j ≤ i, a109732 j = x := by
  constructor
  · induction i with
    | zero =>
      intro h
      have he : x = 1 := Finset.mem_singleton.mp h
      exact ⟨0, le_rfl, he.symm⟩
    | succ i ih =>
      intro h
      rcases Finset.mem_insert.mp h with he|ho
      · exact ⟨i+1, le_rfl, he.symm⟩
      · obtain ⟨j, hj, he⟩ := ih ho
        exact ⟨j, by omega, he⟩
  · rintro ⟨j, hj, rfl⟩
    exact seen_mono hj (seen_term j)

private theorem closure_seen {x y i : ℕ} (hx : x ∈ seen i) (hxy : entails x y) :
    ∃ k, y ∈ seen k := by
  by_contra! h
  have bounded (j : ℕ) : a109732 (i+j+1) ≤ y := by
    apply Nat.sInf_le (s := available (seen (i+j)))
    exact ⟨h _, x, seen_mono (by omega : i ≤ i+j) hx, hxy⟩
  let f (j : ℕ) : Fin (y+1) := ⟨a109732 (i+j+1), Nat.lt_succ_of_le (bounded j)⟩
  apply not_injective_infinite_finite f
  intro a b he
  have hh := term_inj (show a109732 (i+a+1) = a109732 (i+b+1) from congrArg Fin.val he)
  omega

private theorem odd_seen (i : ℕ) : ∀ x ∈ seen i, Odd x := by
  induction i with
  | zero => intro x hx; have he : x = 1 := Finset.mem_singleton.mp hx; subst x; decide
  | succ i ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with he|ho
    · subst x
      obtain ⟨y, hy, hrel⟩ := (next_spec i).2
      obtain ⟨k, hk⟩ := ih y hy
      rcases hrel with h|h
      · exact ⟨y, h⟩
      · change Odd (a109732 (i+1))
        rw [Nat.odd_iff]
        omega
    · exact ih x ho

theorem OMA.solution : type_of% @OMA.S_oeis_a261870.main := by
  constructor
  · intro hc x hx
    obtain ⟨y, h, hy⟩ := hc x hx
    have reach : ReflTransGen mixed x y := by
      clear hy
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        apply ih.tail
        change _ = usual _ at hs
        rw [hs]
        unfold usual
        split_ifs with he
        · right; omega
        · exact Or.inl rfl
    apply reach.trans
    rcases hy with rfl|rfl|rfl
    · exact .refl
    · apply path_sound (xs := [14,7,20,10,29,86,43,128,64,32,16,8,4,2,1])
      norm_num [pathToOne, mixed]
    · apply path_sound (xs := [50,25,74,37,110,55,164,82,41,122,61,182,91,272,136,68,203,608,304,152,76,38,19,56,28,14,7,20,10,29,86,43,128,64,32,16,8,4,2,1])
      norm_num [pathToOne, mixed]
  · intro hw
    refine ⟨term_inj, Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨i, rfl⟩
      exact odd_seen i _ (seen_term i)
    · rintro ⟨k, rfl⟩
      have route := hw (k+1) (by omega)
      have liftPath {n : ℕ} (hh : ReflTransGen mixed n 1) :
          0 < n ∧ ∃ i, 2*n-1 ∈ seen i := by
        induction hh using ReflTransGen.head_induction_on with
        | refl => exact ⟨by decide, 0, by decide +revert⟩
        | @head a b hab _ ih =>
          obtain ⟨hb, i, hi⟩ := ih
          rcases hab with h|h
          · exact ⟨by omega, closure_seen hi (Or.inr (by omega))⟩
          · exact ⟨by omega, closure_seen hi (Or.inl (by omega))⟩
      obtain ⟨_, i, hi⟩ := liftPath route
      obtain ⟨j, _, hj⟩ := (seen_iff _ _).mp hi
      exact ⟨j, by omega⟩
