import OMAStatements.S_opg_atomicity_of_the_poset_of_multifuncoids
import Mathlib

/-!
Disproof of the atomic half for `U = ι = ℕ`.

Let `I i = {0, ..., i}`. The set `fB` of all families `M` such that every trace `M i ∩ I i` is
nonempty and the cardinalities of the traces are unbounded is completary and nonempty, but no atom
lies below it. Indeed an atom is closed under componentwise intersection (`inter`), so if all its
members meet a fixed finite set in component `i`, they share a point `x i` there (`point`);
splitting a member into the family of the singletons `{x i}` and the rest shows that the family of
singletons belongs to the atom (`key`). But a family of singletons has traces of cardinality at
most one, so it is not in `fB`.
-/

namespace OMA.Multifuncoid

open OMA.S_opg_atomicity_of_the_poset_of_multifuncoids

variable {U ι : Type}

/-- A completary set of families is upward closed. -/
lemma mono {f : Set (ι → Set U)} (hf : IsCompletary f) {M N : ι → Set U} (hM : M ∈ f)
    (h : ∀ i, M i ⊆ N i) : N ∈ f := by
  have e : M ⊔ N = N := sup_eq_right.mpr h
  rw [← e]
  exact (hf.1 M N).mpr ⟨fun _ => false, by simpa using hM⟩

/-- The preimage of a completary set under componentwise intersection with a fixed family
is completary. -/
lemma restr {f : Set (ι → Set U)} (hf : IsCompletary f) (T : ι → Set U) :
    IsCompletary {M : ι → Set U | (fun j => M j ∩ T j) ∈ f} := by
  refine ⟨fun L₀ L₁ => ?_, fun L ⟨i, hi⟩ hL => hf.2 _ ⟨i, by simp [hi]⟩ hL⟩
  have e1 : (fun j => (L₀ ⊔ L₁) j ∩ T j) = (fun j => L₀ j ∩ T j) ⊔ (fun j => L₁ j ∩ T j) := by
    funext j
    simp [Set.union_inter_distrib_right]
  have e2 : ∀ c : ι → Bool, (fun j => (if c j then L₁ j else L₀ j) ∩ T j)
      = (fun j => if c j then L₁ j ∩ T j else L₀ j ∩ T j) := by
    intro c
    funext j
    split_ifs <;> rfl
  show (fun j => (L₀ ⊔ L₁) j ∩ T j) ∈ f ↔
    ∃ c : ι → Bool, (fun j => (if c j then L₁ j else L₀ j) ∩ T j) ∈ f
  rw [e1]
  simp only [e2]
  exact hf.1 _ _

/-- An atom is closed under componentwise intersection. -/
lemma inter {a : Set (ι → Set U)} (ha : IsAtom' a) {M T : ι → Set U} (hM : M ∈ a)
    (hT : T ∈ a) : (fun j => M j ∩ T j) ∈ a := by
  have hb := restr ha.1 T
  have hsub : {M : ι → Set U | (fun j => M j ∩ T j) ∈ a} ⊆ a :=
    fun N hN => mono ha.1 hN (fun j => Set.inter_subset_left)
  rcases ha.2.2 _ hb hsub with h | h
  · have hT' : T ∈ {M : ι → Set U | (fun j => M j ∩ T j) ∈ a} := by
      show (fun j => T j ∩ T j) ∈ a
      simpa using hT
    rw [h] at hT'
    simp at hT'
  · have hM' : M ∈ {M : ι → Set U | (fun j => M j ∩ T j) ∈ a} := by
      rw [h]
      exact hM
    exact hM'

/-- If every member of an atom meets a fixed finite set in component `i`, then all members
share a common point in component `i`. -/
lemma point {a : Set (ι → Set U)} (ha : IsAtom' a) (i : ι) {S : Set U} (hS : S.Finite) :
    (∀ M ∈ a, (M i ∩ S).Nonempty) → ∃ x, ∀ M ∈ a, x ∈ M i := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro h
    obtain ⟨M, hM⟩ := Set.nonempty_iff_ne_empty.mpr ha.2.1
    simpa using h M hM
  | @insert y S' hy hS' ih =>
    intro h
    by_cases hall : ∃ M₀ ∈ a, y ∉ M₀ i
    · obtain ⟨M₀, hM₀, hy₀⟩ := hall
      refine ih fun M hM => ?_
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := h _ (inter ha hM hM₀)
      rcases hz3 with rfl | hz3
      · exact absurd hz2 hy₀
      · exact ⟨z, hz1, hz3⟩
    · exact ⟨y, fun M hM => by_contra fun hy => hall ⟨M, hM, hy⟩⟩

/-- An atom all of whose members meet a fixed finite set in every component contains a
family of singletons. -/
lemma key {a : Set (ι → Set U)} (ha : IsAtom' a)
    (hfin : ∀ i, ∃ S : Set U, S.Finite ∧ ∀ M ∈ a, (M i ∩ S).Nonempty) :
    ∃ x : ι → U, (fun i => ({x i} : Set U)) ∈ a := by
  have hp : ∀ i, ∃ x, ∀ M ∈ a, x ∈ M i := fun i => by
    obtain ⟨S, hS, h⟩ := hfin i
    exact point ha i hS h
  choose x hx using hp
  obtain ⟨M, hM⟩ := Set.nonempty_iff_ne_empty.mpr ha.2.1
  refine ⟨x, ?_⟩
  have e : (fun i => ({x i} : Set U)) ⊔ (fun i => M i \ {x i}) = M := by
    funext i
    simp [hx i M hM]
  have hM' : (fun i => ({x i} : Set U)) ⊔ (fun i => M i \ {x i}) ∈ a := by
    rw [e]
    exact hM
  obtain ⟨c, hc⟩ := (ha.1.1 _ _).mp hM'
  have hcf : ∀ i, c i = false := by
    intro i
    have h1 : x i ∈ (if c i then M i \ {x i} else ({x i} : Set U)) := hx i _ hc
    cases hci : c i
    · rfl
    · simp [hci] at h1
  have e2 : (fun i => if c i then M i \ {x i} else ({x i} : Set U)) = fun i => {x i} := by
    funext i
    simp [hcf i]
  rwa [e2] at hc

/-- Families of nonempty sets of unbounded cardinality. -/
def f0 : Set (ℕ → Set ℕ) :=
  {L | (∀ i, (L i).Nonempty) ∧ ∀ n : ℕ, ∃ i, (n : ℕ∞) ≤ (L i).encard}

lemma f0_completary : IsCompletary f0 := by
  classical
  refine ⟨fun L₀ L₁ => ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩, fun L ⟨i, hi⟩ hL => ?_⟩
  · refine ⟨fun i => decide ((L₀ i).encard ≤ (L₁ i).encard), ?_⟩
    simp only [decide_eq_true_eq]
    have hk : ∀ i, (L₀ i ∪ L₁ i).encard ≤
        2 * (if (L₀ i).encard ≤ (L₁ i).encard then L₁ i else L₀ i).encard := by
      intro i
      rw [two_mul]
      split_ifs with hle
      · exact (Set.encard_union_le _ _).trans (add_le_add hle le_rfl)
      · exact (Set.encard_union_le _ _).trans (add_le_add le_rfl (le_of_not_ge hle))
    refine ⟨fun i => ?_, fun n => ?_⟩
    · by_contra hne
      have hne' : (if (L₀ i).encard ≤ (L₁ i).encard then L₁ i else L₀ i) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      have h1 := hk i
      rw [hne'] at h1
      have h2 := h.1 i
      simp at h1
      simp [h1] at h2
    · obtain ⟨i, hi⟩ := h.2 (2 * n)
      refine ⟨i, ?_⟩
      have h1 := hi.trans (hk i)
      generalize (if (L₀ i).encard ≤ (L₁ i).encard then L₁ i else L₀ i).encard = e at h1 ⊢
      rcases eq_or_ne e ⊤ with rfl | hne
      · simp
      · lift e to ℕ using hne
        norm_cast at h1 ⊢
        omega
  · have hsub : ∀ i, (if c i then L₁ i else L₀ i) ⊆ (L₀ ⊔ L₁) i := by
      intro i
      simp only [Pi.sup_apply, Set.sup_eq_union]
      split_ifs
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    exact ⟨fun i => (hc.1 i).mono (hsub i),
      fun n => (hc.2 n).imp fun i hi => hi.trans (Set.encard_le_encard (hsub i))⟩
  · simpa [hi] using hL.1 i

/-- The counterexample: families whose traces on the initial segments `{0, ..., i}` are
nonempty and of unbounded cardinality. -/
def fB : Set (ℕ → Set ℕ) :=
  {M | (fun i => M i ∩ (↑(Finset.range (i + 1)) : Set ℕ)) ∈ f0}

lemma fB_completary : IsCompletary fB := restr f0_completary _

lemma fB_ne : fB ≠ ∅ := by
  apply Set.nonempty_iff_ne_empty.mp
  refine ⟨fun _ => Set.univ, fun i => ⟨0, by simp⟩, fun n => ⟨n, ?_⟩⟩
  show (n : ℕ∞) ≤ (Set.univ ∩ (↑(Finset.range (n + 1)) : Set ℕ)).encard
  rw [Set.univ_inter, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  norm_cast
  omega

/-- No atom lies below `fB`. -/
lemma no_atom (a : Set (ℕ → Set ℕ)) (ha : IsAtom' a) (hsub : a ⊆ fB) : False := by
  obtain ⟨x, hx⟩ := key ha fun i =>
    ⟨(↑(Finset.range (i + 1)) : Set ℕ), Finset.finite_toSet _, fun M hM => (hsub hM).1 i⟩
  obtain ⟨i, hi⟩ := (hsub hx).2 2
  have h1 : (({x i} : Set ℕ) ∩ ↑(Finset.range (i + 1))).encard ≤ 1 :=
    (Set.encard_le_encard Set.inter_subset_left).trans (Set.encard_singleton _).le
  have h2 := hi.trans h1
  norm_num at h2

end OMA.Multifuncoid

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_atomicity_of_the_poset_of_multifuncoids.main) := by
  intro h
  obtain ⟨a, ha, hsub⟩ := (h ℕ ℕ).1 _ OMA.Multifuncoid.fB_completary OMA.Multifuncoid.fB_ne
  exact OMA.Multifuncoid.no_atom a ha hsub
