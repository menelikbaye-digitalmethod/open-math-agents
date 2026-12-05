import OMAStatements.S_mo_359476
import Mathlib

namespace OMA.Aux_mo_359476

/-- up-closure for the suffix order on binary words (nodes of the binary tree) -/
def upc (S : Set (List Bool)) : Set (List Bool) := {t | ∃ s ∈ S, s <:+ t}

def E : Set (List Bool) := {t | t.length % 2 = 0}

def A : Set (List Bool) := {t | ∃ u, t = false :: u}

inductive Gen : Set (List Bool) → Prop
  | e : Gen E
  | a : Gen A
  | compl {S : Set (List Bool)} : Gen S → Gen Sᶜ
  | sup {S T : Set (List Bool)} : Gen S → Gen T → Gen (S ∪ T)
  | cl {S : Set (List Bool)} : Gen S → Gen (upc S)

theorem Gen.inter {S T : Set (List Bool)} (hS : Gen S) (hT : Gen T) : Gen (S ∩ T) := by
  have h := (hS.compl.sup hT.compl).compl
  rwa [Set.compl_union, compl_compl, compl_compl] at h

theorem Gen.diff {S T : Set (List Bool)} (hS : Gen S) (hT : Gen T) : Gen (S \ T) := by
  rw [Set.sdiff_eq]
  exact hS.inter hT.compl

theorem Gen.empty : Gen (∅ : Set (List Bool)) := by
  have h := Gen.e.inter Gen.e.compl
  rwa [Set.inter_compl_self] at h

/-- parity class of a node -/
def P (s : List Bool) : Set (List Bool) := {t | t.length % 2 = s.length % 2}

theorem genP (s : List Bool) : Gen (P s) := by
  rcases Nat.mod_two_eq_zero_or_one s.length with h | h
  · have : P s = E := by
      ext t
      simp [P, E, h]
    rw [this]
    exact Gen.e
  · have : P s = Eᶜ := by
      ext t
      simp [P, E, h]
    rw [this]
    exact Gen.e.compl

theorem children (s : List Bool) :
    (upc {s} \ P s) \ upc ((upc {s} \ {s}) ∩ P s) = {t | ∃ b, t = b :: s} := by
  ext t
  simp only [Set.mem_sdiff, upc, P, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨⟨w, rfl⟩, hpar⟩, hno⟩
    rcases w with _ | ⟨b, _ | ⟨b', w'⟩⟩
    · simp at hpar
    · exact ⟨b, rfl⟩
    · exfalso
      apply hno
      refine ⟨(b :: b' :: w' ++ s).drop w'.length, ⟨⟨?_, ?_⟩, ?_⟩, List.drop_suffix _ _⟩
      · apply List.suffix_of_suffix_length_le (List.suffix_append _ _) (List.drop_suffix _ _)
        simp
        omega
      · intro h
        have := congrArg List.length h
        simp at this
        omega
      · simp
        omega
  · rintro ⟨b, rfl⟩
    refine ⟨⟨List.suffix_cons b s, ?_⟩, ?_⟩
    · simp
      omega
    · rintro ⟨u, ⟨⟨hsu, hne⟩, hpar⟩, hut⟩
      have h1 := hsu.length_le
      have h2 := hut.length_le
      have h3 : u.length ≠ s.length := fun h => hne (hsu.eq_of_length h.symm).symm
      simp at h2
      omega

theorem Gen.singleton : ∀ s : List Bool, Gen {s}
  | [] => by
    have h : ({[]} : Set (List Bool)) = E \ upc Eᶜ := by
      ext t
      simp only [Set.mem_singleton_iff, Set.mem_sdiff, E, upc, Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · rintro rfl
        refine ⟨rfl, ?_⟩
        rintro ⟨s, hs, hst⟩
        have := hst.length_le
        simp at this
        simp [this] at hs
      · rintro ⟨h1, h2⟩
        by_contra hne
        apply h2
        refine ⟨t.drop (t.length - 1), ?_, List.drop_suffix _ _⟩
        have : 0 < t.length := List.length_pos_iff.2 hne
        simp
        omega
    rw [h]
    exact Gen.e.diff Gen.e.compl.cl
  | b :: s => by
    have ih := Gen.singleton s
    have hch : Gen {t | ∃ b, t = b :: s} := by
      rw [← children s]
      exact (ih.cl.diff (genP s)).diff ((ih.cl.diff ih).inter (genP s)).cl
    cases b
    · have h : ({false :: s} : Set (List Bool)) = {t | ∃ b, t = b :: s} ∩ A := by
        ext t
        simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, A]
        constructor
        · rintro rfl
          exact ⟨⟨false, rfl⟩, ⟨s, rfl⟩⟩
        · rintro ⟨⟨b, rfl⟩, ⟨u, hu⟩⟩
          simp at hu
          rw [hu.1]
      rw [h]
      exact hch.inter Gen.a
    · have h : ({true :: s} : Set (List Bool)) = {t | ∃ b, t = b :: s} \ A := by
        ext t
        simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq, A]
        constructor
        · rintro rfl
          exact ⟨⟨true, rfl⟩, by simp⟩
        · rintro ⟨⟨b, rfl⟩, hu⟩
          cases b
          · exact absurd ⟨s, rfl⟩ hu
          · rfl
      rw [h]
      exact hch.diff Gen.a

def L : BooleanSubalgebra (Set (List Bool)) where
  carrier := {S | Gen S}
  supClosed' := fun _ hS _ hT => Gen.sup hS hT
  infClosed' := fun _ hS _ hT => Gen.inter hS hT
  compl_mem' := fun h => Gen.compl h
  bot_mem' := Gen.empty

def c (x : L) : L := ⟨upc x.1, Gen.cl x.2⟩

noncomputable def pre (Z : Set ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => (@decide (n ∈ Z) (Classical.propDecidable _)) :: pre Z n

theorem pre_length (Z : Set ℕ) : ∀ n, (pre Z n).length = n
  | 0 => rfl
  | n + 1 => by simp [pre, pre_length Z n]

theorem pre_suffix (Z : Set ℕ) (n : ℕ) : ∀ m, n ≤ m → pre Z n <:+ pre Z m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ m _ ih => exact ih.trans (List.suffix_cons _ _)

theorem pre_eq (Z Z' : Set ℕ) : ∀ n, pre Z n = pre Z' n → ∀ i, i < n → (i ∈ Z ↔ i ∈ Z')
  | 0 => fun _ i hi => absurd hi (Nat.not_lt_zero i)
  | n + 1 => by
    intro h i hi
    simp only [pre, List.cons.injEq, decide_eq_decide] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact pre_eq Z Z' n h.2 i h'
    · exact h.1

theorem pre_inj (Z Z' : Set ℕ) (n m : ℕ) (h : pre Z n <:+ pre Z' m) :
    ∀ i, i < n → (i ∈ Z ↔ i ∈ Z') := by
  have hnm : n ≤ m := by
    have := h.length_le
    rwa [pre_length, pre_length] at this
  have h2 := pre_suffix Z' n m hnm
  have h3 : pre Z n = pre Z' n :=
    (List.suffix_of_suffix_length_le h h2 (by simp [pre_length])).eq_of_length
      (by simp [pre_length])
  exact pre_eq Z Z' n h3

noncomputable def F (Z : Set ℕ) (n : ℕ) : L := ⟨upc {pre Z n}, (Gen.singleton _).cl⟩

theorem key (Z Z' : Set ℕ) (h : ∀ n, ∃ m, F Z' m ≤ F Z n) : Z = Z' := by
  ext i
  obtain ⟨m, hm⟩ := h (i + 1)
  have h1 : pre Z' m ∈ upc {pre Z' m} := ⟨_, rfl, List.suffix_refl _⟩
  obtain ⟨s, hs, hsuf⟩ := hm h1
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact pre_inj Z Z' (i + 1) m hsuf i (Nat.lt_succ_self i)

end OMA.Aux_mo_359476

open OMA.Aux_mo_359476 in
theorem OMA.solution : type_of% @OMA.S_mo_359476.main := by
  classical
  refine ⟨L, inferInstance, c, ⟨?_, ?_, ?_, ?_⟩, ⟨{⟨E, Gen.e⟩, ⟨A, Gen.a⟩}, ?_⟩,
    Set.range F, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show upc (∅ : Set (List Bool)) = ∅
    ext t
    constructor
    · rintro ⟨s, hs, _⟩
      exact hs
    · intro h
      exact absurd h (Set.notMem_empty t)
  · intro x t ht
    exact ⟨t, ht, List.suffix_refl t⟩
  · intro x
    apply Subtype.ext
    show upc (upc x.1) = upc x.1
    ext t
    constructor
    · rintro ⟨s, ⟨r, hr, hrs⟩, hst⟩
      exact ⟨r, hr, hrs.trans hst⟩
    · rintro ⟨s, hs, hst⟩
      exact ⟨s, ⟨s, hs, List.suffix_refl s⟩, hst⟩
  · intro x y
    apply Subtype.ext
    show upc (x.1 ∪ y.1) = upc x.1 ∪ upc y.1
    ext t
    constructor
    · rintro ⟨s, hs | hs, h⟩
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr ⟨s, hs, h⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨s, Or.inl hs, h⟩
      · exact ⟨s, Or.inr hs, h⟩
  · intro T hG hcompl hsup hc x
    obtain ⟨S, hS⟩ := x
    induction hS with
    | e => exact hG _ (by simp)
    | a => exact hG _ (by simp)
    | compl h ih => exact hcompl _ ih
    | sup h1 h2 ih1 ih2 => exact hsup _ ih1 _ ih2
    | cl h ih => exact hc _ ih
  · intro hcount
    have hinj : Function.Injective F := by
      intro Z Z' h
      apply key
      intro n
      exact ⟨n, le_of_eq (congrFun h n).symm⟩
    have h1 : (Set.univ : Set (Set ℕ)).Countable :=
      Set.MapsTo.countable_of_injOn (f := F) (fun Z _ => Set.mem_range_self Z)
        hinj.injOn hcount
    have h2 : Countable (Set ℕ) := Set.countable_univ_iff.1 h1
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  · rintro f ⟨Z, rfl⟩
    refine ⟨strictAnti_nat_of_succ_lt fun n => lt_of_le_of_ne ?_ ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, h⟩ := ht
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨_, rfl, (List.suffix_cons _ _).trans h⟩
    · intro h
      have h1 : pre Z n ∈ (F Z n).1 := ⟨_, rfl, List.suffix_refl _⟩
      rw [← h] at h1
      obtain ⟨s, hs, hsuf⟩ := h1
      rw [Set.mem_singleton_iff] at hs
      subst hs
      have := hsuf.length_le
      rw [pre_length, pre_length] at this
      omega
    · intro b hb
      apply Subtype.ext
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨s, hs, h⟩ := hb (t.length + 1) ht
      rw [Set.mem_singleton_iff] at hs
      subst hs
      have := h.length_le
      rw [pre_length] at this
      omega
  · rintro f ⟨Z, rfl⟩ g ⟨Z', rfl⟩ hne ⟨h1, _⟩
    apply hne
    rw [key Z Z' h1]
