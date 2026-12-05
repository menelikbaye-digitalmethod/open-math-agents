import OMAStatements.S_mo_186157

namespace ZetaAux

open OMA.S_mo_186157 Topology

def A : Type := ℕ

def toN (x : A) : ℕ := x

def ofN (n : ℕ) : A := n

lemma toN_ofN (n : ℕ) : toN (ofN n) = n := rfl

lemma toN_inj {x y : A} (h : toN x = toN y) : x = y := h

instance : PartialOrder A where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

lemma le_iff (x y : A) : x ≤ y ↔ x = y := Iff.rfl

instance : Infinite A := inferInstanceAs (Infinite ℕ)

lemma orderDim_le : orderDim A ≤ 2 := by
  let r1 : A → A → Prop := fun x y => toN x ≤ toN y
  let r2 : A → A → Prop := fun x y => toN y ≤ toN x
  have hmem : Cardinal.mk ({r1, r2} : Set (A → A → Prop)) ∈ {κ | ∃ L : Set (A → A → Prop),
      (∀ r ∈ L, (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
        (∀ x y, r x y → r y x → x = y) ∧ (∀ x y, r x y ∨ r y x)) ∧
      (∀ x y : A, x ≤ y ↔ ∀ r ∈ L, r x y) ∧ Cardinal.mk L = κ} := by
    refine ⟨{r1, r2}, ?_, ?_, rfl⟩
    · intro r hr
      rcases hr with rfl | rfl
      · refine ⟨fun x => le_refl _, fun x y z h1 h2 => le_trans h1 h2,
          fun x y h1 h2 => toN_inj (le_antisymm h1 h2), fun x y => le_total _ _⟩
      · refine ⟨fun x => le_refl _, fun x y z h1 h2 => le_trans h2 h1,
          fun x y h1 h2 => toN_inj (le_antisymm h2 h1), fun x y => le_total _ _⟩
    · intro x y
      rw [le_iff]
      constructor
      · rintro rfl r hr
        rcases hr with rfl | hr
        · exact le_refl _
        · rw [Set.mem_singleton_iff] at hr
          subst hr
          exact le_refl _
      · intro h
        exact toN_inj (le_antisymm (h r1 (by simp)) (h r2 (by simp)))
  calc orderDim A ≤ Cardinal.mk ({r1, r2} : Set (A → A → Prop)) := csInf_le' hmem
    _ ≤ Cardinal.mk ({r2} : Set (A → A → Prop)) + 1 := Cardinal.mk_insert_le
    _ = 2 := by rw [Cardinal.mk_singleton]; norm_num

lemma open_cases (s : Set A) (hs : IsOpen[intervalTopology A] s) : s = ∅ ∨ sᶜ.Finite := by
  induction hs with
  | basic u hu =>
    right
    rcases hu with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [compl_compl]
      have : Set.Iic x = {x} := by ext y; simp [le_iff]
      rw [this]; exact Set.finite_singleton x
    · rw [compl_compl]
      have : Set.Ici x = {x} := by ext y; simp [le_iff, eq_comm]
      rw [this]; exact Set.finite_singleton x
  | univ => right; simp
  | inter s1 s2 _ _ h1 h2 =>
    rcases h1 with h1 | h1
    · left; simp [h1]
    rcases h2 with h2 | h2
    · left; simp [h2]
    right
    rw [Set.compl_inter]
    exact h1.union h2
  | sUnion S _ hS =>
    by_cases hall : ∀ s ∈ S, s = ∅
    · left
      exact Set.sUnion_eq_empty.mpr hall
    · right
      push Not at hall
      obtain ⟨s, hsS, hne⟩ := hall
      rcases hS s hsS with h | h
      · exact absurd h hne.ne_empty
      · exact h.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS))

lemma cofinite_open (s : Set A) (hs : sᶜ.Finite) : IsOpen[intervalTopology A] s := by
  have hs' : s = ⋂ k ∈ hs.toFinset, (Set.Iic k)ᶜ := by
    ext y
    simp only [Set.mem_iInter, Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_Iic, le_iff]
    constructor
    · intro hy k hk hyk
      subst hyk
      exact hk hy
    · intro h
      by_contra hy
      exact h y hy rfl
  rw [hs']
  let _ : TopologicalSpace A := intervalTopology A
  refine isOpen_biInter_finset fun k _ => ?_
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨k, rfl⟩)

lemma not_le (n : ℕ) : ¬ CoveringDimLE (intervalTopology A) n := by
  intro h
  let U : Fin (n + 2) → Set A := fun i => {x | n + 2 ≤ toN x ∨ toN x = i}
  have hUo : ∀ i, IsOpen[intervalTopology A] (U i) := by
    intro i
    apply cofinite_open
    apply (Set.finite_Iio (n + 2)).preimage (f := toN) (fun x _ y _ hxy => toN_inj hxy) |>.subset
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, U, not_or] at hx
    show toN x < n + 2
    omega
  have hUc : (⋃ i, U i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, Set.mem_setOf_eq]
    by_cases hx : n + 2 ≤ toN x
    · exact ⟨0, Or.inl hx⟩
    · exact ⟨⟨toN x, by omega⟩, Or.inr rfl⟩
  obtain ⟨κ, hκ, V, hVo, hVc, hVr, hVord⟩ := h (Fin (n + 2)) U hUo hUc
  have hcov : ∀ i : Fin (n + 2), ∃ j, ofN i ∈ V j := by
    intro i
    have : ofN i ∈ ⋃ j, V j := by rw [hVc]; trivial
    simpa using this
  choose J hJ using hcov
  have hsub : ∀ i i' : Fin (n + 2), ofN i' ∈ V (J i) → i' = i := by
    intro i i' hi'
    obtain ⟨k, hk⟩ := hVr (J i)
    have h1 := hk (hJ i)
    have h2 := hk hi'
    simp only [U, Set.mem_setOf_eq, toN_ofN] at h1 h2
    have hi1 := i.isLt
    have hi2 := i'.isLt
    rcases h1 with h1 | h1
    · omega
    rcases h2 with h2 | h2
    · omega
    exact Fin.ext (by omega)
  have hJinj : Function.Injective J := by
    intro i i' hii'
    have := hJ i'
    rw [← hii'] at this
    exact (hsub i i' this).symm
  have hfin : ∀ i, (V (J i))ᶜ.Finite := by
    intro i
    rcases open_cases _ (hVo (J i)) with h | h
    · have := hJ i
      rw [h] at this
      exact absurd this (Set.notMem_empty _)
    · exact h
  have hIfin : (⋂ i, V (J i))ᶜ.Finite := by
    rw [Set.compl_iInter]
    exact Set.finite_iUnion hfin
  obtain ⟨x, hx⟩ := (hIfin.infinite_compl.mono (by rw [compl_compl])).nonempty
  rw [Set.mem_iInter] at hx
  have hcard : n + 2 ≤ Nat.card {j // x ∈ V j} := by
    have := Nat.card_le_card_of_injective (fun i : Fin (n + 2) => (⟨J i, hx i⟩ : {j // x ∈ V j}))
      (fun i i' h => hJinj (congrArg Subtype.val h))
    simpa using this
  have := hVord x
  omega

lemma coveringDim_eq : coveringDim (intervalTopology A) = ⊤ := by
  rw [coveringDim, sInf_eq_top]
  rintro d ⟨n, rfl, hn⟩
  exact absurd hn (not_le n)

end ZetaAux

open ZetaAux in
theorem OMA.solution : type_of% @OMA.S_mo_186157.main := by
  refine ⟨A, inferInstance, ?_⟩
  rw [coveringDim_eq, Cardinal.ofENat_top]
  exact lt_of_le_of_lt orderDim_le ((Cardinal.natCast_lt_aleph0 (n := 2)))
