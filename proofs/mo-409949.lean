import OMAStatements.S_mo_409949
import Mathlib

open RootPairing
open OMA.S_mo_409949

namespace OMA.P_mo_409949

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The product of the reflections along a word of indices. -/
noncomputable def prodW (l : List ι) : P.Aut := (l.map (Equiv.reflection P)).prod

/-- Empty word. -/
lemma prodW_nil : prodW P [] = 1 := by simp [prodW]

/-- Cons of a word. -/
lemma prodW_cons (i : ι) (l : List ι) :
    prodW P (i :: l) = Equiv.reflection P i * prodW P l := by simp [prodW]

/-- Concatenation of words. -/
lemma prodW_append (l l' : List ι) : prodW P (l ++ l') = prodW P l * prodW P l' := by
  simp [prodW]

/-- One letter word. -/
lemma prodW_single (i : ι) : prodW P [i] = Equiv.reflection P i := by simp [prodW]

/-- Automorphisms act compatibly on roots and indices. -/
lemma root_act (g : P.Aut) (i : ι) :
    P.root (Equiv.indexHom P g i) = Equiv.weightHom P g (P.root i) :=
  (Hom.root_weightMap_apply P P i g.toHom).symm

/-- The index action is multiplicative. -/
lemma act_mul (g h : P.Aut) (i : ι) :
    Equiv.indexHom P (g * h) i = Equiv.indexHom P g (Equiv.indexHom P h i) := by
  rw [map_mul]; rfl

/-- A reflection acts on indices by the reflection permutation. -/
lemma act_refl (j i : ι) :
    Equiv.indexHom P (Equiv.reflection P j) i = P.reflectionPerm j i := rfl

/-- The root of the negated index. -/
lemma root_neg (i : ι) : P.root (P.reflectionPerm i i) = - P.root i := by
  rw [root_reflectionPerm]; simp

/-- Automorphisms commute with negation of indices. -/
lemma act_neg (g : P.Aut) (i : ι) :
    Equiv.indexHom P g (P.reflectionPerm i i) =
      P.reflectionPerm (Equiv.indexHom P g i) (Equiv.indexHom P g i) := by
  apply P.root.injective
  rw [root_act, root_neg, map_neg, root_neg, root_act]

/-- Conjugation formula for reflections. -/
lemma refl_conj (i j : ι) :
    Equiv.reflection P (P.reflectionPerm j i) =
      Equiv.reflection P j * Equiv.reflection P i * Equiv.reflection P j := by
  apply Equiv.weightHom_injective
  rw [map_mul, map_mul]
  simp only [Equiv.weightHom_apply, Equiv.reflection_weightEquiv]
  exact P.reflection_reflectionPerm

/-- Reflections are involutions. -/
lemma refl_mul_self (i : ι) : Equiv.reflection P i * Equiv.reflection P i = 1 :=
  mul_eq_one_iff_eq_inv.mpr (Equiv.reflection_inv P i).symm

/-- The reflection in the negated index is the same reflection. -/
lemma refl_neg (i : ι) :
    Equiv.reflection P (P.reflectionPerm i i) = Equiv.reflection P i := by
  rw [refl_conj, refl_mul_self, one_mul]

/-- Conjugating a reflection by a word gives the reflection in the image index. -/
lemma conj_word (l : List ι) (i : ι) :
    prodW P l * Equiv.reflection P i * (prodW P l)⁻¹ =
      Equiv.reflection P (Equiv.indexHom P (prodW P l) i) := by
  induction l with
  | nil => simp [prodW_nil]
  | cons j t ih =>
    rw [prodW_cons, act_mul, act_refl, refl_conj, ← ih, mul_inv_rev, Equiv.reflection_inv]
    simp only [mul_assoc]

/-- Consequence of the conjugation formula. -/
lemma conj_word' (l : List ι) (i j : ι) (h : Equiv.indexHom P (prodW P l) j = i) :
    Equiv.reflection P i * prodW P l * Equiv.reflection P j = prodW P l := by
  have h1 := conj_word P l j
  rw [h] at h1
  have h2 : prodW P l * Equiv.reflection P j = Equiv.reflection P i * prodW P l := by
    rw [← h1, inv_mul_cancel_right]
  rw [mul_assoc, h2, ← mul_assoc, refl_mul_self, one_mul]

variable {P}
variable [CharZero R] (b : P.Base)

/-- Positivity of the negated index. -/
lemma isPos_neg (i : ι) : b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i := by
  let _ := P.indexNeg
  exact Base.IsPos.neg_iff_not b i

/-- The number of positive roots sent to negative roots. -/
noncomputable def Ninv (g : P.Aut) : ℕ :=
  Set.ncard {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P g i)}

variable [Finite ι]

/-- The inversion number is at most the number of positive roots. -/
lemma Ninv_le (g : P.Aut) : Ninv b g ≤ Set.ncard {i | b.IsPos i} :=
  Set.ncard_le_ncard (fun _ hi => hi.1) (Set.toFinite _)

/-- The identity has no inversions. -/
lemma Ninv_one : Ninv b (1 : P.Aut) = 0 := by
  have : {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P (1 : P.Aut) i)} = ∅ := by
    ext i
    simp
  rw [Ninv, this, Set.ncard_empty]

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- If all simple roots are sent to negative roots, so are all positive roots. -/
lemma neg_of_simple_neg (g : P.Aut)
    (h : ∀ j ∈ b.support, ¬ b.IsPos (Equiv.indexHom P g j)) {i : ι} (hi : b.IsPos i) :
    ¬ b.IsPos (Equiv.indexHom P g i) := by
  rw [← isPos_neg]
  refine hi.induction_on_add
    (p := fun i => b.IsPos (P.reflectionPerm (Equiv.indexHom P g i) (Equiv.indexHom P g i)))
    (fun j hj => (isPos_neg b _).mpr (h j hj)) ?_
  intro i j k hk hi hj
  refine hi.add ((isPos_neg b _).mpr (h j hj)) ?_
  rw [root_neg, root_neg, root_neg, root_act, root_act, root_act, hk, map_add, neg_add]

/-- Multiplying by a simple reflection raises the inversion number by at most one. -/
lemma Ninv_mul_le (g : P.Aut) {j : ι} (hj : j ∈ b.support) :
    Ninv b (g * Equiv.reflection P j) ≤ Ninv b g + 1 := by
  have hsub : {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P (g * Equiv.reflection P j) i)} ⊆
      insert j (P.reflectionPerm j ''
        {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P g i)}) := by
    rintro i ⟨hi, hneg⟩
    rw [act_mul, act_refl] at hneg
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨P.reflectionPerm j i, ⟨hi.reflectionPerm hj hij, hneg⟩,
        P.reflectionPerm_self j i⟩
  calc Ninv b (g * Equiv.reflection P j)
      ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ + 1 := Set.ncard_insert_le _ _
    _ ≤ Ninv b g + 1 := Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1

/-- Multiplying by a simple reflection whose root stays positive raises the inversion number. -/
lemma Ninv_mul_ge (g : P.Aut) {j : ι} (hj : j ∈ b.support)
    (hpos : b.IsPos (Equiv.indexHom P g j)) :
    Ninv b g + 1 ≤ Ninv b (g * Equiv.reflection P j) := by
  have hjpos : b.IsPos j := Base.isPos_of_mem_support hj
  have hsub : insert j (P.reflectionPerm j ''
        {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P g i)}) ⊆
      {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P (g * Equiv.reflection P j) i)} := by
    rintro i (rfl | ⟨k, ⟨hk, hkneg⟩, rfl⟩)
    · refine ⟨hjpos, ?_⟩
      rw [act_mul, act_refl, act_neg, isPos_neg]
      exact not_not.mpr hpos
    · have hkj : k ≠ j := by
        rintro rfl
        exact hkneg hpos
      refine ⟨hk.reflectionPerm hj hkj, ?_⟩
      rw [act_mul, act_refl, P.reflectionPerm_self]
      exact hkneg
  have hnot : j ∉ P.reflectionPerm j ''
        {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P g i)} := by
    rintro ⟨k, ⟨hk, -⟩, hkj⟩
    have : k = P.reflectionPerm j j := by
      have h3 := P.reflectionPerm_self j k
      rw [hkj] at h3
      exact h3.symm
    rw [this, isPos_neg] at hk
    exact hk hjpos
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_image_of_injective _ (P.reflectionPerm j).injective] at h1
  exact h1

/-- A word in simple reflections has at most as many inversions as letters. -/
lemma Ninv_word_le (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support) :
    Ninv b (prodW P l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [prodW_nil, Ninv_one]
  | append_singleton t j ih =>
    rw [prodW_append, prodW_single, List.length_append, List.length_singleton]
    have h1 := Ninv_mul_le b (prodW P t) (hl j (by simp))
    have h2 := ih (fun i hi => hl i (by simp [hi]))
    omega

/-- Deletion: if a word sends a simple root to a negative root, then the word times that
simple reflection is a word with one letter less. -/
lemma deletion (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support) {j : ι} (hj : j ∈ b.support)
    (hneg : ¬ b.IsPos (Equiv.indexHom P (prodW P l) j)) :
    ∃ l' : List ι, (∀ i ∈ l', i ∈ b.support) ∧ l'.length + 1 = l.length ∧
      prodW P l' = prodW P l * Equiv.reflection P j := by
  induction l with
  | nil =>
    exfalso
    apply hneg
    rw [prodW_nil]
    simpa using Base.isPos_of_mem_support hj
  | cons i t ih =>
    have hi : i ∈ b.support := hl i (by simp)
    have ht : ∀ k ∈ t, k ∈ b.support := fun k hk => hl k (by simp [hk])
    rw [prodW_cons, act_mul, act_refl] at hneg
    by_cases hβ : b.IsPos (Equiv.indexHom P (prodW P t) j)
    · have hβi : Equiv.indexHom P (prodW P t) j = i := by
        by_contra hne
        exact hneg (hβ.reflectionPerm hi hne)
      refine ⟨t, ht, by simp, ?_⟩
      rw [prodW_cons, conj_word' P t i j hβi]
    · obtain ⟨t', ht', hlen, hprod⟩ := ih ht hβ
      refine ⟨i :: t', ?_, by simp [hlen], ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hi
        · exact ht' k hk
      · rw [prodW_cons, prodW_cons, hprod, mul_assoc]

/-- A word with more letters than inversions can be shortened. -/
lemma shorten (l : List ι) (hl : ∀ i ∈ l, i ∈ b.support)
    (h : Ninv b (prodW P l) < l.length) :
    ∃ l' : List ι, (∀ i ∈ l', i ∈ b.support) ∧ l'.length < l.length ∧
      prodW P l' = prodW P l := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton t j ih =>
    have hj : j ∈ b.support := hl j (by simp)
    have ht : ∀ k ∈ t, k ∈ b.support := fun k hk => hl k (by simp [hk])
    rw [prodW_append, prodW_single, List.length_append, List.length_singleton] at h
    by_cases h' : Ninv b (prodW P t) < t.length
    · obtain ⟨t', ht', hlen, hprod⟩ := ih ht h'
      refine ⟨t' ++ [j], ?_, by simp [hlen], ?_⟩
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact ht' k hk
        · rw [List.mem_singleton.mp hk]; exact hj
      · rw [prodW_append, prodW_append, hprod]
    · have hneg : ¬ b.IsPos (Equiv.indexHom P (prodW P t) j) := by
        intro hpos
        have := Ninv_mul_ge b (prodW P t) hj hpos
        omega
      obtain ⟨t', ht', hlen, hprod⟩ := deletion b t ht hj hneg
      refine ⟨t', ht', by simp; omega, ?_⟩
      rw [prodW_append, prodW_single, hprod]

/-- Every reflection is a word in simple reflections. -/
lemma refl_word (i : ι) :
    ∃ l : List ι, (∀ k ∈ l, k ∈ b.support) ∧ prodW P l = Equiv.reflection P i := by
  refine b.induction_reflect i
    (p := fun i => ∃ l : List ι, (∀ k ∈ l, k ∈ b.support) ∧ prodW P l = Equiv.reflection P i)
    ?_ ?_ ?_
  · rintro i ⟨l, hl, hp⟩
    exact ⟨l, hl, by rw [hp, refl_neg]⟩
  · intro i hi
    exact ⟨[i], by simpa using hi, prodW_single P i⟩
  · rintro i j ⟨l, hl, hp⟩ hj
    refine ⟨j :: (l ++ [j]), ?_, ?_⟩
    · intro k hk
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | hk | rfl
      · exact hj
      · exact hl k hk
      · exact hj
    · rw [prodW_cons, prodW_append, prodW_single, hp, refl_conj, mul_assoc]

/-- Every element of the Weyl group is a word in simple reflections. -/
lemma weyl_word {g : P.Aut} (hg : g ∈ P.weylGroup) :
    ∃ l : List ι, (∀ k ∈ l, k ∈ b.support) ∧ prodW P l = g := by
  induction hg using weylGroup.induction with
  | mem i => exact refl_word b i
  | one => exact ⟨[], by simp, prodW_nil P⟩
  | mul x y hx hy hx' hy' =>
    obtain ⟨l, hl, hp⟩ := hx'
    obtain ⟨l', hl', hp'⟩ := hy'
    refine ⟨l ++ l', ?_, by rw [prodW_append, hp, hp']⟩
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hl k hk
    · exact hl' k hk

/-- A word in reflections lies in the Weyl group. -/
lemma word_mem (l : List ι) : prodW P l ∈ P.weylGroup := by
  induction l with
  | nil => rw [prodW_nil]; exact one_mem _
  | cons i t ih => rw [prodW_cons]; exact mul_mem (P.reflection_mem_weylGroup i) ih

/-- There is a word in simple reflections sending every positive root to a negative root. -/
lemma exists_longest (d : ℕ) : ∀ l : List ι, (∀ k ∈ l, k ∈ b.support) →
    Set.ncard {i | b.IsPos i} - Ninv b (prodW P l) ≤ d →
    ∃ l' : List ι, (∀ k ∈ l', k ∈ b.support) ∧
      Ninv b (prodW P l') = Set.ncard {i | b.IsPos i} := by
  induction d with
  | zero =>
    intro l hl h
    have := Ninv_le b (prodW P l)
    exact ⟨l, hl, by omega⟩
  | succ d ih =>
    intro l hl h
    by_cases heq : Ninv b (prodW P l) = Set.ncard {i | b.IsPos i}
    · exact ⟨l, hl, heq⟩
    · have hex : ∃ j ∈ b.support, b.IsPos (Equiv.indexHom P (prodW P l) j) := by
        by_contra hcon0
        have hcon : ∀ j ∈ b.support, ¬ b.IsPos (Equiv.indexHom P (prodW P l) j) :=
          fun j hj hp => hcon0 ⟨j, hj, hp⟩
        apply heq
        have : {i | b.IsPos i ∧ ¬ b.IsPos (Equiv.indexHom P (prodW P l) i)} =
            {i | b.IsPos i} := by
          ext i
          exact ⟨fun hi => hi.1, fun hi => ⟨hi, neg_of_simple_neg b _ hcon hi⟩⟩
        rw [Ninv, this]
      obtain ⟨j, hj, hpos⟩ := hex
      have h1 := Ninv_mul_ge b (prodW P l) hj hpos
      refine ih (l ++ [j]) ?_ ?_
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact hl k hk
        · rw [List.mem_singleton.mp hk]; exact hj
      · rw [prodW_append, prodW_single]
        omega

/-- Every Weyl group element has a length, bounded by its inversion number. -/
lemma hasLength_le (w : P.weylGroup) :
    ∃ n : ℕ, HasLength P b w n ∧ n ≤ Ninv b (w : P.Aut) := by
  obtain ⟨l₀, hl₀, hp₀⟩ := weyl_word b w.2
  have hne : {k : ℕ | ∃ l : List ι, (∀ i ∈ l, i ∈ b.support) ∧ l.length = k ∧
      (l.map (Equiv.reflection P)).prod = (w : P.Aut)}.Nonempty := ⟨l₀.length, l₀, hl₀, rfl, hp₀⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨_, ⟨hmem, fun k hk => Nat.sInf_le hk⟩, ?_⟩
  obtain ⟨l, hl, hlen, hp⟩ := hmem
  by_contra hcon0
  have hcon := not_le.mp hcon0
  have hp' : prodW P l = (w : P.Aut) := hp
  have hlt : Ninv b (prodW P l) < l.length := by
    rw [hlen, hp']
    exact hcon
  obtain ⟨l', hl', hlen', hprod⟩ := shorten b l hl hlt
  have : l'.length ∈ {k : ℕ | ∃ l : List ι, (∀ i ∈ l, i ∈ b.support) ∧ l.length = k ∧
      (l.map (Equiv.reflection P)).prod = (w : P.Aut)} := ⟨l', hl', rfl, hprod.trans hp'⟩
  have := Nat.sInf_le this
  omega

/-- The general statement for root pairings with a base. -/
theorem generic :
    (∃ w₀ : P.weylGroup, HasLength P b w₀ (Nat.card {α // b.IsPos α})) ∧
      ∀ w : P.weylGroup, ∃ n : ℕ, HasLength P b w n ∧ n ≤ Nat.card {α // b.IsPos α} := by
  have hcard : Nat.card {α // b.IsPos α} = Set.ncard {i | b.IsPos i} := rfl
  rw [hcard]
  constructor
  · obtain ⟨l, hl, hN⟩ := exists_longest b _ [] (by simp) le_rfl
    obtain ⟨n, hn, hle⟩ := hasLength_le b ⟨prodW P l, word_mem l⟩
    have hle' : n ≤ Set.ncard {i | b.IsPos i} := by rw [← hN]; exact hle
    obtain ⟨l', hl', hlen', hp'⟩ := hn.1
    have hp'' : prodW P l' = prodW P l := hp'
    have := Ninv_word_le b l' hl'
    rw [hp'', hN] at this
    have hnn : n = Set.ncard {i | b.IsPos i} := by omega
    rw [← hnn]
    exact ⟨_, hn⟩
  · intro w
    obtain ⟨n, hn, hle⟩ := hasLength_le b w
    exact ⟨n, hn, hle.trans (Ninv_le b _)⟩

end OMA.P_mo_409949

theorem OMA.solution : type_of% @OMA.S_mo_409949.main := by
  intro L _ _ _ _ H _ b
  exact OMA.P_mo_409949.generic b
