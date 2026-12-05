import OMAStatements.S_oeis_a334996

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a334996

private lemma prod_pos_of_ge_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons]
    have hx : 2 ≤ x := hl x (by simp)
    have hxs : 0 < xs.prod := ih (fun y hy => hl y (by simp [hy]))
    positivity

private lemma length_le_primeFactorsList_length {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    l.length ≤ l.prod.primeFactorsList.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons]
    have hx : 2 ≤ x := hl x (by simp)
    have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => hl y (by simp [hy])
    have hxs_ne : xs.prod ≠ 0 := (prod_pos_of_ge_two hxs).ne'
    have hx_ne : x ≠ 0 := by omega
    have hperm := Nat.perm_primeFactorsList_mul hx_ne hxs_ne
    rw [hperm.length_eq, List.length_append]
    have hx_pf : 1 ≤ x.primeFactorsList.length := by
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
      have hmem : p ∈ x.primeFactorsList :=
        (Nat.mem_primeFactorsList hx_ne).mpr ⟨hp, hpdvd⟩
      exact List.length_pos_of_mem hmem
    have hih := ih hxs
    omega

private lemma mem_le_prod {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.prod := by
  have hpos := prod_pos_of_ge_two hl
  exact Nat.le_of_dvd hpos (List.dvd_prod hx)

private lemma finite_fixed_len (n m : ℕ) :
    {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}.Finite := by
  have hsub : {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n} ⊆
      {l : List ℕ | l.length = m ∧ ∀ x ∈ l, x < n + 1} := by
    intro l ⟨hlen, hge, hprod⟩
    refine ⟨hlen, fun x hx => ?_⟩
    have := mem_le_prod hge hx
    omega
  refine Set.Finite.subset ?_ hsub
  let f : ↑({l : List ℕ | l.length = m ∧ ∀ x ∈ l, x < n + 1}) → (Fin m → Fin (n + 1)) :=
    fun ⟨l, hlen, hlt⟩ i => ⟨l.get (i.cast hlen.symm), hlt _ (List.get_mem _ _)⟩
  have hfin : Finite ↑({l : List ℕ | l.length = m ∧ ∀ x ∈ l, x < n + 1}) := by
    refine Finite.of_injective f ?_
    intro ⟨l1, h1, _⟩ ⟨l2, h2, _⟩ heq
    apply Subtype.ext
    apply List.ext_get (h1.trans h2.symm)
    intro i hi1 hi2
    have h := congr_fun heq ⟨i, h1 ▸ hi1⟩
    exact congrArg Fin.val h
  exact Set.toFinite _

private lemma ncard_biUnion_finset {α β : Type*} [DecidableEq β] (t : Finset β) (s : β → Set α)
    (hdisj : (t : Set β).PairwiseDisjoint s) (hfin : ∀ b ∈ t, (s b).Finite) :
    (⋃ b ∈ (t : Set β), s b).ncard = ∑ b ∈ t, (s b).ncard := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hfin_a : (s a).Finite := hfin a (Finset.mem_insert_self a t)
    have hfin_t : (⋃ b ∈ (t : Set β), s b).Finite :=
      t.finite_toSet.biUnion (fun b hb => hfin b (Finset.mem_insert_of_mem hb))
    have hdisj_at : Disjoint (s a) (⋃ b ∈ (t : Set β), s b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [Set.ncard_union_eq hdisj_at hfin_a hfin_t]
    congr 1
    exact ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))
      (fun b hb => hfin b (Finset.mem_insert_of_mem hb))

end OMA.S_oeis_a334996

theorem OMA.solution : type_of% @OMA.S_oeis_a334996.main := by
  intro n hn
  unfold OMA.S_oeis_a334996.T OMA.S_oeis_a334996.A002033
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  let S : ℕ → Set (List ℕ) := fun m => {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}
  have hunion : {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n} =
      ⋃ m ∈ (Finset.range (n.primeFactorsList.length + 1) : Set ℕ), S m := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, S]
    constructor
    · intro ⟨hge, hprod⟩
      refine ⟨l.length, ?_, rfl, hge, hprod⟩
      have := OMA.S_oeis_a334996.length_le_primeFactorsList_length hge
      rw [hprod] at this
      omega
    · rintro ⟨m, _, _, hge, hprod⟩
      exact ⟨hge, hprod⟩
  rw [hunion]
  symm
  apply OMA.S_oeis_a334996.ncard_biUnion_finset
  · intro m1 _ m2 _ hne
    change Disjoint (S m1) (S m2)
    rw [Set.disjoint_left]
    intro l h1 h2
    exact hne (h1.1.symm.trans h2.1)
  · intro m _
    exact OMA.S_oeis_a334996.finite_fixed_len n m
