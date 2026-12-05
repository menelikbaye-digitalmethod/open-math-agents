import OMAStatements.S_mo_101708

/-!
Disproof of mo-101708 (in ZFC, by a diagonal construction of length continuum).
Take `Γ = Λ = {A}`. The game `(A, A)` is won by II (copy). We build `A` such that neither
player wins `(A, Aᶜ)` nor `(Aᶜ, A)`: well-order the pairs (kind, strategy) in order type
`ord 𝔠`, pick for each index a fresh point `p` (not among the earlier points and their
images, and not fixed by a strategy of I), and label the points so that the image `φ p`
of `p` under the strategy has the opposite status (strategies of I) or the same status
(strategies of II).
-/

namespace OMA.P_mo_101708

open OMA.S_mo_101708 Cardinal Set

abbrev X := ℕ → ℕ
abbrev Idx := Bool × (List ℕ → ℕ)

/-- The map induced by the strategy with index `i`. -/
def phi (i : Idx) : X → X := if i.1 then playI i.2 else playII i.2

theorem card_idx : #Idx = #X := by
  have h1 : #(List ℕ → ℕ) = #X :=
    Cardinal.mk_congr (Equiv.arrowCongr (Denumerable.eqv (List ℕ)) (Equiv.refl ℕ))
  have h2 : ℵ₀ ≤ #X := aleph0_le_mk X
  rw [show #Idx = #Bool * #(List ℕ → ℕ) by simp, h1, mk_bool]
  exact Cardinal.mul_eq_right h2 (le_trans (natCast_lt_aleph0 (n := 2)).le h2) two_ne_zero

theorem exists_fresh (T : Set X) (hT : #T < #X) (c : ℕ) : ∃ p : X, p ∉ T ∧ p 0 ≠ c := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  let emb : X → X := fun x n => Nat.casesOn n (c + 1) x
  have hinj : Function.Injective emb := by
    intro x y hxy
    funext n
    exact congrFun hxy (n + 1)
  have hsub : range emb ⊆ T := by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    have := hcon (emb x) hx
    simp [emb] at this
  have := mk_le_mk_of_subset hsub
  rw [mk_range_eq emb hinj] at this
  exact absurd hT (not_lt.mpr this)

variable (r : Idx → Idx → Prop) [IsWellOrder Idx r]

open Classical in
/-- The chosen points. -/
noncomputable def P : Idx → X :=
  (IsWellFounded.wf : WellFounded r).fix (fun i prev =>
    if h : ∃ p : X, (∀ j (hj : r j i), p ≠ prev j hj ∧ p ≠ phi j (prev j hj)) ∧ p 0 ≠ i.2 []
    then Classical.choose h else fun _ => 0)

open Classical in
theorem P_eq (i : Idx) : P r i =
    if h : ∃ p : X, (∀ j, r j i → p ≠ P r j ∧ p ≠ phi j (P r j)) ∧ p 0 ≠ i.2 []
    then Classical.choose h else fun _ => 0 := by
  unfold P
  rw [WellFounded.fix_eq]

theorem P_spec (hr : ord #Idx = Ordinal.type r) (i : Idx) :
    (∀ j, r j i → P r i ≠ P r j ∧ P r i ≠ phi j (P r j)) ∧ P r i 0 ≠ i.2 [] := by
  have hex : ∃ p : X, (∀ j, r j i → p ≠ P r j ∧ p ≠ phi j (P r j)) ∧ p 0 ≠ i.2 [] := by
    let T : Set X := range (fun j : {j // r j i} => P r j) ∪
      range (fun j : {j // r j i} => phi j (P r j))
    have hlt : #{j // r j i} < #X := by
      have := Cardinal.card_typein_lt (r := r) i hr
      rwa [Ordinal.card_typein, card_idx] at this
    have hT : #T < #X := by
      refine lt_of_le_of_lt (mk_union_le _ _) ?_
      exact Cardinal.add_lt_of_lt (aleph0_le_mk X) (lt_of_le_of_lt mk_range_le hlt)
        (lt_of_le_of_lt mk_range_le hlt)
    obtain ⟨p, hp, hp0⟩ := exists_fresh T hT (i.2 [])
    refine ⟨p, fun j hj => ⟨?_, ?_⟩, hp0⟩
    · intro h
      exact hp (Or.inl ⟨⟨j, hj⟩, h.symm⟩)
    · intro h
      exact hp (Or.inr ⟨⟨j, hj⟩, h.symm⟩)
  rw [P_eq, dif_pos hex]
  exact Classical.choose_spec hex

/-- The labels. -/
noncomputable def L : Idx → Prop :=
  (IsWellFounded.wf : WellFounded r).fix (fun i prev =>
    ((∃ j, ∃ hj : r j i, P r j = phi i (P r i) ∧ prev j hj) ↔ i.1 = false))

theorem L_eq (i : Idx) : L r i ↔
    ((∃ j, r j i ∧ P r j = phi i (P r i) ∧ L r j) ↔ i.1 = false) := by
  have h : L r i = ((∃ j, ∃ _ : r j i, P r j = phi i (P r i) ∧ L r j) ↔ i.1 = false) := by
    unfold L
    rw [WellFounded.fix_eq]
  rw [h]
  simp only [exists_prop]

/-- The counterexample set. -/
def A : Set X := {x | ∃ i, P r i = x ∧ L r i}

theorem P_inj (hr : ord #Idx = Ordinal.type r) {i j : Idx} (h : P r i = P r j) : i = j := by
  rcases trichotomous_of r i j with h1 | h1 | h1
  · exact absurd h.symm ((P_spec r hr j).1 i h1).1
  · exact h1
  · exact absurd h ((P_spec r hr i).1 j h1).1

theorem mem_A (hr : ord #Idx = Ordinal.type r) (i : Idx) : P r i ∈ A r ↔ L r i := by
  constructor
  · rintro ⟨j, hj, hL⟩
    rwa [P_inj r hr hj] at hL
  · intro h
    exact ⟨i, rfl, h⟩

theorem img_mem_A (hr : ord #Idx = Ordinal.type r) (i : Idx) (hne : phi i (P r i) ≠ P r i) :
    phi i (P r i) ∈ A r ↔ ∃ j, r j i ∧ P r j = phi i (P r i) ∧ L r j := by
  constructor
  · rintro ⟨j, hj, hL⟩
    refine ⟨j, ?_, hj, hL⟩
    rcases trichotomous_of r j i with h1 | h1 | h1
    · exact h1
    · subst h1
      exact absurd hj.symm hne
    · exact absurd hj ((P_spec r hr j).1 i h1).2
  · rintro ⟨j, _, hj, hL⟩
    exact ⟨j, hj, hL⟩

theorem keyI (hr : ord #Idx = Ordinal.type r) (s : List ℕ → ℕ) :
    ∃ g : X, (playI s g ∈ A r ↔ g ∉ A r) := by
  refine ⟨P r (true, s), ?_⟩
  have hne : phi (true, s) (P r (true, s)) ≠ P r (true, s) := by
    intro h
    have h0 := congrFun h 0
    exact (P_spec r hr (true, s)).2 h0.symm
  have h1 := img_mem_A r hr (true, s) hne
  have h2 := mem_A r hr (true, s)
  have h3 := L_eq r (true, s)
  have h4 : phi (true, s) = playI s := rfl
  rw [h4] at h1 h3
  have h5 : ((true, s) : Idx).1 = false ↔ False := by simp
  rw [h1, h2, h3, h5]
  simp only [iff_false, not_not]

theorem keyII (hr : ord #Idx = Ordinal.type r) (s : List ℕ → ℕ) :
    ∃ f : X, (f ∈ A r ↔ playII s f ∈ A r) := by
  refine ⟨P r (false, s), ?_⟩
  have h4 : phi (false, s) = playII s := rfl
  by_cases hne : phi (false, s) (P r (false, s)) = P r (false, s)
  · rw [h4] at hne
    rw [hne]
  · have h1 := img_mem_A r hr (false, s) hne
    have h2 := mem_A r hr (false, s)
    have h3 := L_eq r (false, s)
    rw [h4] at h1 h3
    have h5 : ((false, s) : Idx).1 = false ↔ True := by simp
    rw [h1, h2, h3, h5]
    simp only [iff_true]

theorem copy_wins (B : Set X) : Determined B B := by
  refine Or.inr ⟨fun l => l.getLastD 0, fun f => ?_⟩
  have : playII (fun l => l.getLastD 0) f = f := by
    funext n
    simp [playII, List.range_succ]
  rw [this]

end OMA.P_mo_101708

open OMA.S_mo_101708 OMA.P_mo_101708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101708.main) := by
  intro h
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq Idx
  have hdet : WadgeDet {A r} {A r} := by
    intro C hC B hB
    rw [Set.mem_singleton_iff.mp hC, Set.mem_singleton_iff.mp hB]
    exact copy_wins _
  rcases h {A r} {A r} hdet with h1 | h1
  · rcases h1 (A r) rfl (A r)ᶜ ⟨A r, rfl, rfl⟩ with ⟨s, hs⟩ | ⟨s, hs⟩
    · obtain ⟨g, hg⟩ := keyI r hr s
      exact hs g (by simpa using hg)
    · obtain ⟨f, hf⟩ := keyII r hr s
      have := hs f
      simp only [Set.mem_compl_iff] at this
      tauto
  · rcases h1 (A r)ᶜ ⟨A r, rfl, rfl⟩ (A r) rfl with ⟨s, hs⟩ | ⟨s, hs⟩
    · obtain ⟨g, hg⟩ := keyI r hr s
      have := hs g
      simp only [Set.mem_compl_iff] at this
      tauto
    · obtain ⟨f, hf⟩ := keyII r hr s
      have := hs f
      simp only [Set.mem_compl_iff] at this
      tauto
