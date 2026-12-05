import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H1.R1 of step CernyConjecture.cerny_conjecture.R1.H1.R1.H1
-- Credit: @loicfontaine-max

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1

/-- The five-state case of the strongly connected hard-pair step. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), Fintype.card σ = 5 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- The six-state case of the strongly connected hard-pair step. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), Fintype.card σ = 6 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

lemma exists_non_inj_letter {α σ : Type*} [Fintype σ] (M : DFA α σ)
    (hcard : 2 ≤ Fintype.card σ) (hsync : M.IsSynchronizing) :
    ∃ (a : α) (u v : σ), u ≠ v ∧ M.step u a = M.step v a := by
  by_contra h
  push Not at h
  have hinj : ∀ w : List α, Function.Injective (fun q => M.evalFrom q w) := by
    intro w
    induction w with
    | nil => exact fun _ _ hxy => hxy
    | cons a t ih =>
      intro x y hxy
      simp only [DFA.evalFrom_cons] at hxy
      have hstep := ih hxy
      by_contra hne
      exact h a x y hne hstep
  obtain ⟨w, z, hz⟩ := hsync
  have h1 : Fintype.card σ ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro x y
    exact hinj w ((hz x).trans (hz y).symm)
  omega

lemma card_image_le_two_imp {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hpos : 0 < Fintype.card σ) (a : α)
    (h : (Finset.univ.image (fun q => M.step q a)).card ≤ 2) :
    ∃ x y : σ, ∀ q, M.step q a = x ∨ M.step q a = y := by
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.mp hpos
  have hne : (Finset.univ.image (fun q => M.step q a)).Nonempty :=
    ⟨M.step q₀ a, Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, rfl⟩⟩
  rcases Nat.le_succ_iff.mp h with h1 | h2
  · have h1' : (Finset.univ.image (fun q => M.step q a)).card = 1 :=
      le_antisymm h1 (Finset.Nonempty.card_pos hne)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1'
    refine ⟨x, x, fun q => ?_⟩
    have hmem : M.step q a ∈ Finset.univ.image (fun q => M.step q a) :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hx, Finset.mem_singleton] at hmem
    exact Or.inl hmem
  · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp h2
    refine ⟨x, y, fun q => ?_⟩
    have hmem : M.step q a ∈ Finset.univ.image (fun q => M.step q a) :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hxy, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem

lemma cerny_le_three {α σ : Type*} [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ ≤ 3) (hsync : M.IsSynchronizing)
    (hno2 : ¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  rcases Nat.lt_or_ge (Fintype.card σ) 2 with hlt | hge
  · obtain ⟨w, z, _⟩ := hsync
    have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨z⟩
    have h1 : Fintype.card σ = 1 := by omega
    refine ⟨[], ⟨z, fun q => ?_⟩, by simp [h1]⟩
    have := Fintype.card_le_one_iff.mp (le_of_eq h1) q z
    simpa using this
  · obtain ⟨a, u, v, huv, hstep⟩ := exists_non_inj_letter M hge hsync
    have himg : (Finset.univ.image (fun q => M.step q a)).card ≤ 2 := by
      have hsub : Finset.univ.image (fun q => M.step q a) ⊆
          (Finset.univ.erase v).image (fun q => M.step q a) := by
        intro y hy
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hqv : q = v
        · subst hqv
          exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩, hstep⟩
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ _⟩, rfl⟩
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      have her : (Finset.univ.erase v).card = Fintype.card σ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    exact absurd ⟨a, card_image_le_two_imp M (by omega) a himg⟩ hno2

lemma pair_merge_le_six {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ = 4) (hsync : M.IsSynchronizing)
    (a : α) (u v : σ) (huv : u ≠ v) (hstep : M.step u a = M.step v a) (x y : σ) :
    ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 6 := by
  let pairs := (Finset.univ.powersetCard 2).erase ({u, v} : Finset σ)
  have hmem_uv : ({u, v} : Finset σ) ∈ Finset.univ.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩
  have hpc : pairs.card = 5 := by
    rw [Finset.card_erase_of_mem hmem_uv, Finset.card_powersetCard, Finset.card_univ, hcard]
    rfl
  have hcovers : ∀ i j, M.step i a ≠ M.step j a → ({i, j} : Finset σ) ∈ pairs := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (by rw [h])
    rw [Finset.mem_erase, Finset.mem_powersetCard]
    refine ⟨?_, Finset.subset_univ _, Finset.card_pair hne⟩
    intro heq
    have hi : i ∈ ({u, v} : Finset σ) := by rw [← heq]; simp
    have hj : j ∈ ({u, v} : Finset σ) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hne rfl
    · exact hij hstep
    · exact hij hstep.symm
    · exact hne rfl
  obtain ⟨w, hw, hlen⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound
    M hsync a pairs hcovers x y
  exact ⟨w, hw, by omega⟩

lemma shrink_three_le_three {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ = 4) (hsync : M.IsSynchronizing)
    (a : α) (u v : σ) (huv : u ≠ v) (hstep : M.step u a = M.step v a)
    (S : Finset σ) (hS : S.card = 3) :
    ∃ w : List α, (S.image (fun q => M.evalFrom q w)).card ≤ 2 ∧ w.length ≤ 3 := by
  classical
  obtain ⟨r, z, hz⟩ := hsync
  let P (k : ℕ) : Prop :=
    ∃ w : List α, w.length = k ∧ (S.image (fun q => M.evalFrom q w)).card ≤ 2
  have hex : ∃ k, P k := by
    refine ⟨r.length, r, rfl, ?_⟩
    have hsub : S.image (fun q => M.evalFrom q r) ⊆ {z} := by
      intro y hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_singleton.mpr (hz q)
    exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨w, hwlen, hshrink⟩ := Nat.find_spec hex
  have hmin : ∀ t : List α, (S.image (fun q => M.evalFrom q t)).card ≤ 2 → w.length ≤ t.length := by
    intro t ht
    rw [hwlen]
    exact Nat.find_min' hex ⟨t, rfl, ht⟩
  let img (i : ℕ) : Finset σ := S.image (fun q => M.evalFrom q (w.take i))
  have hcard3 : ∀ i < w.length, (img i).card = 3 := by
    intro i hi
    have hle : (img i).card ≤ 3 := Finset.card_image_le.trans (le_of_eq hS)
    have hgt : ¬ (img i).card ≤ 2 := by
      intro hle2
      have hl := hmin (w.take i) hle2
      simp only [List.length_take, Nat.min_eq_left hi.le] at hl
      omega
    omega
  have hdist : ∀ i j : ℕ, i < j → j < w.length → img i ≠ img j := by
    intro i j hij hj heq
    let t : List α := w.take i ++ w.drop j
    have htlen : t.length < w.length := by
      simp only [t, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (hij.trans hj).le]
      omega
    have himgt : S.image (fun q => M.evalFrom q t) = S.image (fun q => M.evalFrom q w) := by
      have h1 : S.image (fun q => M.evalFrom q t) =
          (img i).image (fun q => M.evalFrom q (w.drop j)) := by
        ext y
        simp only [t, img, Finset.mem_image, DFA.evalFrom_of_append]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
      have h2 : S.image (fun q => M.evalFrom q w) =
          (img j).image (fun q => M.evalFrom q (w.drop j)) := by
        ext y
        simp only [img, Finset.mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨M.evalFrom q (w.take j), ⟨q, hq, rfl⟩, ?_⟩
          rw [← DFA.evalFrom_of_append, List.take_append_drop]
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          refine ⟨q, hq, ?_⟩
          rw [← DFA.evalFrom_of_append, List.take_append_drop]
      rw [h1, heq, ← h2]
    have hl := hmin t (by rw [himgt]; exact hshrink)
    omega
  have hinj : Set.InjOn img ↑(Finset.range w.length) := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (hdist i j h hj')
    · exact h
    · exact absurd heq.symm (hdist j i h hi')
  let avoids : Finset (Finset σ) := {Finset.univ.erase u, Finset.univ.erase v}
  have hmem : ∀ i ∈ Finset.range (w.length - 1), img i ∈ avoids := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hnotboth : ¬ (u ∈ img i ∧ v ∈ img i) := by
      rintro ⟨hu, hv⟩
      have hsh : (S.image (fun q => M.evalFrom q (w.take i ++ [a]))).card ≤ 2 := by
        have heq1 : S.image (fun q => M.evalFrom q (w.take i ++ [a])) =
            (img i).image (fun q => M.step q a) := by
          ext y
          simp only [img, Finset.mem_image, DFA.evalFrom_of_append, DFA.evalFrom_cons,
            DFA.evalFrom_nil]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
        rw [heq1]
        have hsub : (img i).image (fun q => M.step q a) ⊆
            ((img i).erase v).image (fun q => M.step q a) := by
          intro y hy
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
          by_cases hqv : q = v
          · subst hqv
            exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, hstep⟩
          · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqv, hq⟩, rfl⟩
        have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
        have her : ((img i).erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hv, hcard3 i (by omega)]
        omega
      have hl := hmin (w.take i ++ [a]) hsh
      simp only [List.length_append, List.length_take, Nat.min_eq_left (show i ≤ w.length by omega),
        List.length_cons, List.length_nil] at hl
      omega
    have h3 := hcard3 i (by omega)
    simp only [avoids, Finset.mem_insert, Finset.mem_singleton]
    by_cases hu : u ∈ img i
    · right
      have hv : v ∉ img i := fun hv => hnotboth ⟨hu, hv⟩
      have hsub : img i ⊆ Finset.univ.erase v := by
        intro q hq
        exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hq), Finset.mem_univ _⟩
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, h3])
    · left
      have hsub : img i ⊆ Finset.univ.erase u := by
        intro q hq
        exact Finset.mem_erase.mpr ⟨fun h => hu (h ▸ hq), Finset.mem_univ _⟩
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, h3])
  have sub : Finset.range (w.length - 1) ⊆ Finset.range w.length :=
    Finset.range_mono (Nat.sub_le _ _)
  have bound := Finset.card_le_card_of_injOn img hmem (hinj.mono sub)
  rw [Finset.card_range] at bound
  have hav : avoids.card ≤ 2 := Finset.card_le_two
  exact ⟨w, hshrink, by omega⟩

lemma sync_of_image_le_two {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : 0 < Fintype.card σ) (w₁ : List α) (k : ℕ)
    (himg : (Finset.univ.image (fun q => M.evalFrom q w₁)).card ≤ 2)
    (hmerge : ∀ x y, x ∈ Finset.univ.image (fun q => M.evalFrom q w₁) →
      y ∈ Finset.univ.image (fun q => M.evalFrom q w₁) →
      ∃ w₂ : List α, M.evalFrom x w₂ = M.evalFrom y w₂ ∧ w₂.length ≤ k) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ w₁.length + k := by
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.mp hcard
  have hne : (Finset.univ.image (fun q => M.evalFrom q w₁)).Nonempty :=
    ⟨M.evalFrom q₀ w₁, Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, rfl⟩⟩
  rcases Nat.le_succ_iff.mp himg with h1 | h2
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (le_antisymm h1 (Finset.Nonempty.card_pos hne))
    refine ⟨w₁, ⟨z, fun q => ?_⟩, by omega⟩
    have hmem : M.evalFrom q w₁ ∈ Finset.univ.image (fun q => M.evalFrom q w₁) :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hz, Finset.mem_singleton] at hmem
    exact hmem
  · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp h2
    have hx : x ∈ Finset.univ.image (fun q => M.evalFrom q w₁) := by rw [hxy]; simp
    have hy : y ∈ Finset.univ.image (fun q => M.evalFrom q w₁) := by rw [hxy]; simp
    obtain ⟨w₂, hw₂, hlen₂⟩ := hmerge x y hx hy
    refine ⟨w₁ ++ w₂, ⟨M.evalFrom y w₂, fun q => ?_⟩, by simp; omega⟩
    rw [DFA.evalFrom_of_append]
    have hmem : M.evalFrom q w₁ ∈ Finset.univ.image (fun q => M.evalFrom q w₁) :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hxy, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · rw [h, hw₂]
    · rw [h]

lemma cerny_eq_four_of_pair_le_five {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ = 4) (hsync : M.IsSynchronizing)
    (hno2 : ¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y)
    (hle5 : ∀ x y : σ, ∃ v : List α, M.evalFrom x v = M.evalFrom y v ∧ v.length ≤ 5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 9 := by
  obtain ⟨a, u, v, huv, hstep⟩ := exists_non_inj_letter M (by omega) hsync
  let S₁ := Finset.univ.image (fun q => M.step q a)
  have hS₁_le : S₁.card ≤ 3 := by
    have hsub : S₁ ⊆ (Finset.univ.erase v).image (fun q => M.step q a) := by
      intro y hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hqv : q = v
      · subst hqv
        exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩, hstep⟩
      · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ _⟩, rfl⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at hc
    exact hc
  have hS₁_gt : ¬ S₁.card ≤ 2 := fun h2 => hno2 ⟨a, card_image_le_two_imp M (by omega) a h2⟩
  have hS₁_card : S₁.card = 3 := by omega
  obtain ⟨w₁, hw₁, hlen₁⟩ := shrink_three_le_three M hcard hsync a u v huv hstep S₁ hS₁_card
  have himg : (Finset.univ.image (fun q => M.evalFrom q (a :: w₁))).card ≤ 2 := by
    have heq : Finset.univ.image (fun q => M.evalFrom q (a :: w₁)) =
        S₁.image (fun q => M.evalFrom q w₁) := by
      ext y
      simp only [S₁, Finset.mem_image, DFA.evalFrom_cons]
      constructor
      · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
    rw [heq]; exact hw₁
  obtain ⟨w, hw, hlen⟩ := sync_of_image_le_two M (by omega) (a :: w₁) 5 himg
    (fun x y _ _ => hle5 x y)
  exact ⟨w, hw, by simp only [List.length_cons] at hlen; omega⟩

lemma image_erase_of_bij {σ : Type*} [DecidableEq σ] [Fintype σ]
    (f : σ → σ) (hf : Function.Injective f) (x : σ) :
    (Finset.univ.erase x).image f = Finset.univ.erase (f x) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨q, hqx, rfl⟩
    exact fun h => hqx (hf h)
  · intro hy
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
    obtain ⟨q, rfl⟩ := hsurj y
    exact ⟨q, fun h => hy (by rw [h]), rfl⟩

lemma evalFrom_inj_of_all_inj {α σ : Type*} (M : DFA α σ) (w : List α)
    (h : ∀ b ∈ w, Function.Injective (fun q => M.step q b)) :
    Function.Injective (fun q => M.evalFrom q w) := by
  induction w with
  | nil => exact fun _ _ hxy => hxy
  | cons a t ih =>
    intro x y hxy
    simp only [DFA.evalFrom_cons] at hxy
    exact h a List.mem_cons_self (ih (fun b hb => h b (List.mem_cons_of_mem a hb)) hxy)

lemma shortest_bij_path_le_three {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ = 4) (x y : σ)
    (hreach : ∃ w : List α, (∀ b ∈ w, Function.Injective (fun q => M.step q b)) ∧
      M.evalFrom x w = y) :
    ∃ w : List α, (∀ b ∈ w, Function.Injective (fun q => M.step q b)) ∧
      M.evalFrom x w = y ∧ w.length ≤ 3 := by
  classical
  let P (k : ℕ) : Prop :=
    ∃ w : List α, w.length = k ∧ (∀ b ∈ w, Function.Injective (fun q => M.step q b)) ∧
      M.evalFrom x w = y
  have hex : ∃ k, P k := by
    obtain ⟨w, hbij, hxy⟩ := hreach
    exact ⟨w.length, w, rfl, hbij, hxy⟩
  obtain ⟨w, hwlen, hbij, hxy⟩ := Nat.find_spec hex
  have hmin : ∀ t : List α, (∀ b ∈ t, Function.Injective (fun q => M.step q b)) →
      M.evalFrom x t = y → w.length ≤ t.length := by
    intro t ht hty
    rw [hwlen]
    exact Nat.find_min' hex ⟨t, rfl, ht, hty⟩
  let st (i : ℕ) : σ := M.evalFrom x (w.take i)
  have hinj : Set.InjOn st ↑(Finset.range (w.length + 1)) := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · let t := w.take i ++ w.drop j
      have htlen : t.length < w.length := by
        simp only [t, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left (by omega : i ≤ w.length)]
        omega
      have htbij : ∀ b ∈ t, Function.Injective (fun q => M.step q b) := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hbij b (List.mem_of_mem_take hb)
        · exact hbij b (List.mem_of_mem_drop hb)
      have htxy : M.evalFrom x t = y := by
        simp only [t, DFA.evalFrom_of_append]
        change M.evalFrom (st i) (w.drop j) = y
        rw [heq]
        change M.evalFrom (M.evalFrom x (w.take j)) (w.drop j) = y
        rw [← DFA.evalFrom_of_append, List.take_append_drop]
        exact hxy
      have hl := hmin t htbij htxy
      omega
    · exact h
    · let t := w.take j ++ w.drop i
      have htlen : t.length < w.length := by
        simp only [t, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left (by omega : j ≤ w.length)]
        omega
      have htbij : ∀ b ∈ t, Function.Injective (fun q => M.step q b) := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hbij b (List.mem_of_mem_take hb)
        · exact hbij b (List.mem_of_mem_drop hb)
      have htxy : M.evalFrom x t = y := by
        simp only [t, DFA.evalFrom_of_append]
        change M.evalFrom (st j) (w.drop i) = y
        rw [← heq]
        change M.evalFrom (M.evalFrom x (w.take i)) (w.drop i) = y
        rw [← DFA.evalFrom_of_append, List.take_append_drop]
        exact hxy
      have hl := hmin t htbij htxy
      omega
  have bound := Finset.card_le_card_of_injOn st (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_range, Finset.card_univ, hcard] at bound
  exact ⟨w, hbij, hxy, by omega⟩

lemma cerny_eq_four_of_pair_eq_six_wlog {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ = 4) (hsync : M.IsSynchronizing)
    (hconn : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (hno2 : ¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y)
    (x₁ x₂ w₁ w₂ : σ)
    (h12 : x₁ ≠ x₂) (h1w1 : x₁ ≠ w₁) (h1w2 : x₁ ≠ w₂)
    (h2w1 : x₂ ≠ w₁) (h2w2 : x₂ ≠ w₂) (hw12 : w₁ ≠ w₂)
    (hcov : ∀ q : σ, q = x₁ ∨ q = x₂ ∨ q = w₁ ∨ q = w₂)
    (d : σ → σ → ℕ)
    (hd_spec : ∀ x y, ∃ v : List α, v.length = d x y ∧ M.evalFrom x v = M.evalFrom y v)
    (hd_le : ∀ x y (v : List α), M.evalFrom x v = M.evalFrom y v → d x y ≤ v.length)
    (hd_le6 : ∀ x y, d x y ≤ 6)
    (hd_uniq : ∀ x y x' y', x ≠ y → x' ≠ y' → d x y = d x' y' → ({x, y} : Finset σ) = {x', y'})
    (hd_x12 : d x₁ x₂ = 1)
    (q6a q6b : σ) (hq6_ne : q6a ≠ q6b) (hq6_d : d q6a q6b = 6)
    (hnonbij_ker : ∀ (b : α) (u v : σ), u ≠ v → M.step u b = M.step v b →
      ({u, v} : Finset σ) = {x₁, x₂})
    (hnonbij_img : ∀ b : α, ¬ Function.Injective (fun q => M.step q b) →
      Finset.univ.image (fun q => M.step q b) = Finset.univ.erase x₁)
    (hbij_x1 : ∀ b : α, Function.Injective (fun q => M.step q b) →
      M.step x₁ b = x₁ ∨ M.step x₁ b = x₂)
    (a c₁ c₂ c₃ : α)
    (ha_nonbij : ¬ Function.Injective (fun q => M.step q a))
    (hc₁_bij : Function.Injective (fun q => M.step q c₁))
    (hc₁_x1 : M.step x₁ c₁ = x₂)
    (hc₂_bij : Function.Injective (fun q => M.step q c₂))
    (hc₂_x2 : M.step x₂ c₂ = w₂)
    (hc₃_nonbij : ¬ Function.Injective (fun q => M.step q c₃))
    (hq6_sub : q6a ≠ x₁ ∧ q6b ≠ x₁)
    (hc₃_T1 : ({M.step x₁ c₃, M.step w₁ c₃} : Finset σ) = {q6a, q6b}) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 9 := by
  classical
  have hd_symm : ∀ x y, d x y = d y x := by
    intro x y
    apply le_antisymm
    · obtain ⟨v, hv, heq⟩ := hd_spec y x
      exact (hd_le x y v heq.symm).trans (le_of_eq hv)
    · obtain ⟨v, hv, heq⟩ := hd_spec x y
      exact (hd_le y x v heq.symm).trans (le_of_eq hv)
  have hd_step : ∀ x y (b : α), d x y ≤ d (M.step x b) (M.step y b) + 1 := by
    intro x y b
    obtain ⟨v, hv, heq⟩ := hd_spec (M.step x b) (M.step y b)
    have := hd_le x y (b :: v) (by simpa [DFA.evalFrom_cons] using heq)
    simp only [List.length_cons, hv] at this
    exact this
  have hd_pos : ∀ x y, x ≠ y → 1 ≤ d x y := by
    intro x y hxy
    obtain ⟨v, hv, heq⟩ := hd_spec x y
    cases v with
    | nil => exact absurd (by simpa using heq) hxy
    | cons _ _ => simp only [List.length_cons] at hv; omega
  have hnonbij_eq : ∀ b : α, ¬ Function.Injective (fun q => M.step q b) →
      M.step x₁ b = M.step x₂ b := by
    intro b hb
    unfold Function.Injective at hb
    push_neg at hb
    obtain ⟨u, v, huv, hne⟩ := hb
    have hpair := hnonbij_ker b u v hne huv
    have hx1 : x₁ ∈ ({u, v} : Finset σ) := by rw [hpair]; simp
    have hx2 : x₂ ∈ ({u, v} : Finset σ) := by rw [hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact absurd rfl h12
    · exact huv
    · exact huv.symm
    · exact absurd rfl h12
  have hnonbij_x1_not : ∀ (b : α) (q : σ), ¬ Function.Injective (fun s => M.step s b) →
      M.step q b ≠ x₁ := by
    intro b q hb heq
    have hmem : M.step q b ∈ Finset.univ.image (fun s => M.step s b) :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hnonbij_img b hb, heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hnonbij_inj_on : ∀ (b : α) (u v : σ), ¬ Function.Injective (fun s => M.step s b) →
      u ≠ x₁ → v ≠ x₁ → M.step u b = M.step v b → u = v := by
    intro b u v hb hu hv huv
    by_contra hne
    have hpair := hnonbij_ker b u v hne huv
    have hx1 : x₁ ∈ ({u, v} : Finset σ) := by rw [hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hu rfl
    · exact hv rfl
  -- Helper: given a word w0 of length <= k whose image is subset of {p, q} with d p q <= 9 - k, done!
  have hsync_pair : ∀ (w0 : List α) (p q : σ),
      (∀ s : σ, M.evalFrom s w0 = p ∨ M.evalFrom s w0 = q) →
      w0.length + d p q ≤ 9 →
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 9 := by
    intro w0 p q hmem hsum
    obtain ⟨v, hv, heq⟩ := hd_spec p q
    refine ⟨w0 ++ v, ⟨M.evalFrom q v, fun s => ?_⟩, by simp [hv]; omega⟩
    rw [DFA.evalFrom_of_append]
    rcases hmem s with h | h
    · rw [h, heq]
    · rw [h]
  -- Helper: check if w1 is reachable from x1 by bijections
  by_cases hreach : ∃ u : List α, (∀ b ∈ u, Function.Injective (fun q => M.step q b)) ∧
      M.evalFrom x₁ u = w₁
  · -- w1 IS reachable from x1 by bijections in <= 3 steps!
    -- First prove: every pair in S1 other than {q6a, q6b} has d <= 4!
    -- Equivalently: no pair {p, q} in S1 \ {{q6a, q6b}} has d p q = 5.
    have hS1_le4 : ∀ p q : σ, p ≠ x₁ → q ≠ x₁ → ({p, q} : Finset σ) ≠ {q6a, q6b} → d p q ≤ 4 := by
      intro p q hp hq hne_q6
      by_contra hgt4
      have hne_pq : p ≠ q := by
        intro heq; subst heq
        have : d p p = 0 := by
          have := hd_le p p [] rfl; simp at this; exact this
        omega
      have hd6 : d p q ≤ 6 := hd_le6 p q
      have hne6 : d p q ≠ 6 := by
        intro h6
        exact hne_q6 (hd_uniq p q q6a q6b hne_pq hq6_ne (h6.trans hq6_d.symm))
      have hd5 : d p q = 5 := by omega
      -- So {p, q} is the unique pair q5 with d = 5, and both q6 and q5 are inside S1 = {x2, w1, w2}.
      -- Let Q be the third pair in S1. Look at the 3 pairs containing x1: {x1, x2} (d=1), {x1, w1}, {x1, w2}.
      -- Let's check d x1 w1 and d x1 w2: neither can be 1, 5, or 6, so they are in {2, 3, 4}.
      have h1w1_ne1 : d x₁ w₁ ≠ 1 := by
        intro h1
        have hpair := hd_uniq x₁ w₁ x₁ x₂ h1w1 h12 (h1.trans hd_x12.symm)
        have : w₁ ∈ ({x₁, x₂} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact h1w1 h.symm
        · exact h2w1 h.symm
      have h1w2_ne1 : d x₁ w₂ ≠ 1 := by
        intro h1
        have hpair := hd_uniq x₁ w₂ x₁ x₂ h1w2 h12 (h1.trans hd_x12.symm)
        have : w₂ ∈ ({x₁, x₂} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact h1w2 h.symm
        · exact h2w2 h.symm
      have h1w1_ne5 : d x₁ w₁ ≠ 5 := by
        intro h5
        have hpair := hd_uniq x₁ w₁ p q h1w1 hne_pq (h5.trans hd5.symm)
        have : x₁ ∈ ({p, q} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hp rfl
        · exact hq rfl
      have h1w2_ne5 : d x₁ w₂ ≠ 5 := by
        intro h5
        have hpair := hd_uniq x₁ w₂ p q h1w2 hne_pq (h5.trans hd5.symm)
        have : x₁ ∈ ({p, q} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hp rfl
        · exact hq rfl
      have h1w1_ne6 : d x₁ w₁ ≠ 6 := by
        intro h6
        have hpair := hd_uniq x₁ w₁ q6a q6b h1w1 hq6_ne (h6.trans hq6_d.symm)
        have : x₁ ∈ ({q6a, q6b} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hq6_sub.1 rfl
        · exact hq6_sub.2 rfl
      have h1w2_ne6 : d x₁ w₂ ≠ 6 := by
        intro h6
        have hpair := hd_uniq x₁ w₂ q6a q6b h1w2 hq6_ne (h6.trans hq6_d.symm)
        have : x₁ ∈ ({q6a, q6b} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hq6_sub.1 rfl
        · exact hq6_sub.2 rfl
      have h1w1_pos := hd_pos x₁ w₁ h1w1
      have h1w2_pos := hd_pos x₁ w₂ h1w2
      have h1w1_le6 := hd_le6 x₁ w₁
      have h1w2_le6 := hd_le6 x₁ w₂
      have h1w12_ne : d x₁ w₁ ≠ d x₁ w₂ := by
        intro heq
        have hpair := hd_uniq x₁ w₁ x₁ w₂ h1w1 h1w2 heq
        have : w₁ ∈ ({x₁, w₂} : Finset σ) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact h1w1 h.symm
        · exact hw12 h
      -- Case split: is 4 in {d x1 w1, d x1 w2}?
      by_cases h4_out : d x₁ w₁ = 4 ∨ d x₁ w₂ = 4
      · -- Then q4 contains x1! Look at the first letter b5 of the shortest merging word for {p, q} (d=5).
        obtain ⟨v5, hv5_len, hv5_eq⟩ := hd_spec p q
        cases v5 with
        | nil => simp only [List.length_nil] at hv5_len; omega
        | cons b5 t5 =>
          have ht5_len : t5.length = 4 := by simp only [List.length_cons] at hv5_len; omega
          have hd_b5pq : d (M.step p b5) (M.step q b5) = 4 := by
            have hle4 : d (M.step p b5) (M.step q b5) ≤ 4 :=
              (hd_le _ _ t5 (by simpa [DFA.evalFrom_cons] using hv5_eq)).trans (le_of_eq ht5_len)
            have hge4 := hd_step p q b5
            omega
          have hb5_pq_ne : M.step p b5 ≠ M.step q b5 := by
            intro heq
            have : d (M.step p b5) (M.step q b5) = 0 := by
              rw [heq]; have := hd_le (M.step q b5) (M.step q b5) [] rfl; simp at this; exact this
            omega
          -- {b5 p, b5 q} = q4, which contains x1!
          have hx1_in_b5pq : M.step p b5 = x₁ ∨ M.step q b5 = x₁ := by
            rcases h4_out with h4 | h4
            · have hpair := hd_uniq (M.step p b5) (M.step q b5) x₁ w₁ hb5_pq_ne h1w1
                (hd_b5pq.trans h4.symm)
              have : x₁ ∈ ({M.step p b5, M.step q b5} : Finset σ) := by rw [hpair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp Eq.symm Eq.symm
            · have hpair := hd_uniq (M.step p b5) (M.step q b5) x₁ w₂ hb5_pq_ne h1w2
                (hd_b5pq.trans h4.symm)
              have : x₁ ∈ ({M.step p b5, M.step q b5} : Finset σ) := by rw [hpair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp Eq.symm Eq.symm
          -- Hence b5 MUST be bijective (non-bijective letters never output x1)!
          have hb5_bij : Function.Injective (fun s => M.step s b5) := by
            by_contra hnb
            rcases hx1_in_b5pq with h | h
            · exact hnonbij_x1_not b5 p hnb h
            · exact hnonbij_x1_not b5 q hnb h
          -- And b5(x1) != x1 (since p != x1 and q != x1), so b5(x1) = x2!
          have hb5_x1 : M.step x₁ b5 = x₂ := by
            rcases hbij_x1 b5 hb5_bij with h | h
            · exfalso
              rcases hx1_in_b5pq with hp1 | hq1
              · exact hp (hb5_bij (hp1.trans h.symm))
              · exact hq (hb5_bij (hq1.trans h.symm))
            · exact h
          -- Since b5(x1) = x2, for any s != x1, b5(s) != x2.
          -- In particular, b5(q6a) != x2 and b5(q6b) != x2.
          have hb5_q6a : M.step q6a b5 ≠ x₂ := fun h => hq6_sub.1 (hb5_bij (h.trans hb5_x1.symm))
          have hb5_q6b : M.step q6b b5 ≠ x₂ := fun h => hq6_sub.2 (hb5_bij (h.trans hb5_x1.symm))
          have hd_b5q6 : 5 ≤ d (M.step q6a b5) (M.step q6b b5) := by
            have := hd_step q6a q6b b5; omega
          -- Since {b5 q6a, b5 q6b} does not contain x2, it is one of {x1, w1}, {x1, w2}, {w1, w2}.
          -- Neither {x1, w1} nor {x1, w2} has d >= 5! So {b5 q6a, b5 q6b} = {w1, w2}!
          have hb5_q6_w12 : ({M.step q6a b5, M.step q6b b5} : Finset σ) = {w₁, w₂} := by
            have ha_mem : M.step q6a b5 = x₁ ∨ M.step q6a b5 = w₁ ∨ M.step q6a b5 = w₂ := by
              rcases hcov (M.step q6a b5) with h | h | h | h
              · exact Or.inl h
              · exact absurd h hb5_q6a
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hb_mem : M.step q6b b5 = x₁ ∨ M.step q6b b5 = w₁ ∨ M.step q6b b5 = w₂ := by
              rcases hcov (M.step q6b b5) with h | h | h | h
              · exact Or.inl h
              · exact absurd h hb5_q6b
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hne_b5q6 : M.step q6a b5 ≠ M.step q6b b5 := fun h => hq6_ne (hb5_bij h)
            rcases ha_mem with ha | ha | ha <;> rcases hb_mem with hb | hb | hb
            · exact absurd (ha.trans hb.symm) hne_b5q6
            · rw [ha, hb] at hd_b5q6; omega
            · rw [ha, hb] at hd_b5q6; omega
            · rw [ha, hb, hd_symm] at hd_b5q6; omega
            · exact absurd (ha.trans hb.symm) hne_b5q6
            · rw [ha, hb]
            · rw [ha, hb, hd_symm] at hd_b5q6; omega
            · rw [ha, hb, Finset.pair_comm]
            · exact absurd (ha.trans hb.symm) hne_b5q6
          -- Also {b5 q6a, b5 q6b} has d >= 5, so d w1 w2 >= 5!
          have hd_w12_ge5 : 5 ≤ d w₁ w₂ := by
            have h1 : w₁ ∈ ({M.step q6a b5, M.step q6b b5} : Finset σ) := by rw [hb5_q6_w12]; simp
            have h2 : w₂ ∈ ({M.step q6a b5, M.step q6b b5} : Finset σ) := by rw [hb5_q6_w12]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hw12
            · rw [h1, h2]; exact hd_b5q6
            · rw [h1, h2, hd_symm]; exact hd_b5q6
            · exact absurd (h1.trans h2.symm) hw12
          -- Look at the unique pair q4 = {x1, w} (where w is w1 or w2 with d x1 w = 4).
          -- Its first step b4 maps q4 -> q3. Wait: let's analyze q4 = {x1, z} and q_other = {x1, y}
          -- where {y, z} = {w1, w2}, d(x1, z) = 4, d(x1, y) in {2, 3}.
          -- Wait: since {w1, w2}, {p, q}, {q6a, q6b} are in S1 and d(w1, w2) >= 5,
          -- either {w1, w2} = {q6a, q6b} or {w1, w2} = {p, q}.
          -- In EITHER case, let's look at the 3 pairs of S1: {w1, w2}, {x2, w1}, {x2, w2}.
          -- Two of them have d in {5, 6}, and the third has d in {2, 3}!
          -- Specifically, let's check both cases for h4_out (symmetric in w1, w2!).
          -- Helper: for y != z with {y, z} = {w1, w2}, d(x1, z) = 4, d(x1, y) <= 3:
          have hcontra_yz : ∀ (y z : σ),
              (y = w₁ ∧ z = w₂ ∨ y = w₂ ∧ z = w₁) →
              d x₁ z = 4 → d x₁ y ≤ 3 → False := by
            intro y z hyz hdz4 hdy3
            have hyz_ne : y ≠ z := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hw12; exact hw12.symm
            have hx1y : x₁ ≠ y := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1w1; exact h1w2
            have hx1z : x₁ ≠ z := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1w2; exact h1w1
            have hx2y : x₂ ≠ y := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2w1; exact h2w2
            have hx2z : x₂ ≠ z := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2w2; exact h2w1
            have hcov_yz : ∀ s : σ, s = x₁ ∨ s = x₂ ∨ s = y ∨ s = z := by
              intro s
              rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcov s
              · rcases hcov s with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl h))
            have hdw_yz : 5 ≤ d y z := by
              rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hd_w12_ge5
              · rw [hd_symm]; exact hd_w12_ge5
            -- Notice: {x1, z} has d = 4, and {x1, y} has d in {2, 3}.
            -- Also {y, z} has d in {5, 6}. And the remaining two pairs are {x2, y} and {x2, z},
            -- one of which has d in {5, 6} and the other has d in {2, 3}!
            -- Check which of {x2, y}, {x2, z} has d >= 5:
            -- Wait: if d(x1, z) = 4, take the first letter b4 of shortest merging word for {x1, z}:
            obtain ⟨v4, hv4_len, hv4_eq⟩ := hd_spec x₁ z
            cases v4 with
            | nil => simp only [List.length_nil] at hv4_len; omega
            | cons b4 t4 =>
              have ht4_len : t4.length = 3 := by simp only [List.length_cons] at hv4_len; omega
              have hd_b4 : d (M.step x₁ b4) (M.step z b4) = 3 := by
                have hle3 : d (M.step x₁ b4) (M.step z b4) ≤ 3 :=
                  (hd_le _ _ t4 (by simpa [DFA.evalFrom_cons] using hv4_eq)).trans (le_of_eq ht4_len)
                have hge3 := hd_step x₁ z b4
                omega
              -- Case A: b4 is non-bijective!
              by_cases hb4_bij : Function.Injective (fun s => M.step s b4)
              · -- b4 is bijective! So b4(x1) in {x1, x2}.
                -- Check d(x2, z):
                rcases hbij_x1 b4 hb4_bij with hb4_x1 | hb4_x1
                · -- b4(x1) = x1! Then b4(z) != x1.
                  -- If b4(z) = x2, then d(x1, x2) = 1 != 3, impossible.
                  -- If b4(z) = z, then d(x1, z) = 4 != 3, impossible.
                  -- So b4(z) = y, and d(x1, y) = 3!
                  have hb4_z : M.step z b4 = y := by
                    rcases hcov_yz (M.step z b4) with h | h | h | h
                    · exact absurd (hb4_bij (h.trans hb4_x1.symm)) hx1z.symm
                    · rw [hb4_x1, h, hd_x12] at hd_b4; omega
                    · exact h
                    · rw [hb4_x1, h, hdz4] at hd_b4; omega
                  have hdy_eq3 : d x₁ y = 3 := by rw [hb4_x1, hb4_z] at hd_b4; exact hd_b4
                  -- Since d(x1, y) = 3, the pair with d = 2 is either {x2, y} or {x2, z}.
                  -- Look at b4(x2) and b4(y): they are {x2, z}!
                  have hb4_x2y : (M.step x₂ b4 = x₂ ∧ M.step y b4 = z) ∨
                      (M.step x₂ b4 = z ∧ M.step y b4 = x₂) := by
                    have hx2_ne1 : M.step x₂ b4 ≠ x₁ := fun h => h12 (hb4_bij (hb4_x1.trans h.symm))
                    have hx2_ney : M.step x₂ b4 ≠ y := fun h => hx2z (hb4_bij (h.trans hb4_z.symm))
                    have hy_ne1 : M.step y b4 ≠ x₁ := fun h => hx1y (hb4_bij (hb4_x1.trans h.symm))
                    have hy_ney : M.step y b4 ≠ y := fun h => hyz_ne (hb4_bij (h.trans hb4_z.symm))
                    rcases hcov_yz (M.step x₂ b4) with hx2 | hx2 | hx2 | hx2
                    · exact absurd hx2 hx2_ne1
                    · rcases hcov_yz (M.step y b4) with hy | hy | hy | hy
                      · exact absurd hy hy_ne1
                      · exact absurd (hb4_bij (hx2.trans hy.symm)) hx2y
                      · exact absurd hy hy_ney
                      · exact Or.inl ⟨hx2, hy⟩
                    · exact absurd hx2 hx2_ney
                    · rcases hcov_yz (M.step y b4) with hy | hy | hy | hy
                      · exact absurd hy hy_ne1
                      · exact Or.inr ⟨hx2, hy⟩
                      · exact absurd hy hy_ney
                      · exact absurd (hb4_bij (hx2.trans hy.symm)) hx2y
                  -- Also check b5 on {x1, x2, y, z}!
                  -- Remember b5 is a bijection with b5(x1) = x2 and b5({p, q}) = {x1, z} (d=4),
                  -- and b5({q6a, q6b}) = {y, z}!
                  -- Wait: since d(x1, y) = 3, the pair with d = 2 is in S1, so one of {x2, y}, {x2, z} has d = 2,
                  -- and the other has d in {5, 6}!
                  -- In fact, b5 maps {x2, y, z} bijectively to {x1, y, z}, so b5 maps the 3 pairs of S1
                  -- ({y, z}, {x2, y}, {x2, z}) to ({x1, y}, {x1, z}, {y, z})!
                  -- Since d(x1, y) = 3 and d(x1, z) = 4 and d(y, z) >= 5,
                  -- the pair with d = 2 in S1 MUST map under b5 to {x1, y} (d=3)!
                  -- Wait: d(x2, z) and d(x2, y): by hb4_x2y, look at b4({x2, z}) and b4({x2, y})!
                  rcases hb4_x2y with ⟨h22, hyz'⟩ | ⟨h2z, hy2⟩
                  · -- b4 = (y z) fixing x1, x2! So b4 swaps {x2, y} <-> {x2, z}!
                    -- One of them has d = 2 and the other has d >= 5!
                    -- If d(x2, y) = 2: d(x2, z) <= d(x2, y) + 1 = 3, contradicting >= 5!
                    -- If d(x2, z) = 2: d(x2, y) <= d(x2, z) + 1 = 3, contradicting >= 5!
                    have hstep1 := hd_step x₂ y b4
                    have hstep2 := hd_step x₂ z b4
                    rw [h22, hyz'] at hstep1
                    rw [h22, hb4_z] at hstep2
                    -- Since {p, q} and {q6a, q6b} are two distinct pairs in S1 = {x2, y, z},
                    -- one of them is NOT {y, z}, so it is {x2, y} or {x2, z}, hence max(d x2 y, d x2 z) >= 5.
                    -- And the third pair in S1 has d = 2 (the only remaining value in {1..6}!).
                    have h2_in_S1 : d x₂ y = 2 ∨ d x₂ z = 2 := by
                      -- Neither {x1, x2} (d=1), {x1, y} (d=3), {x1, z} (d=4), {y, z} (d>=5) has d=2.
                      -- Wait: use that 2 is achieved by some pair!
                      -- Since d(q6a, q6b) = 6, take the 4th step of its shortest merging word!
                      obtain ⟨v6, hv6_len, hv6_eq⟩ := hd_spec q6a q6b
                      let u2 := M.evalFrom q6a (v6.take 4)
                      let v2 := M.evalFrom q6b (v6.take 4)
                      have hduv2 : d u2 v2 = 2 := by
                        have hle2 : d u2 v2 ≤ 2 := by
                          have h1 : M.evalFrom u2 (v6.drop 4) = M.evalFrom v2 (v6.drop 4) := by
                            simp only [u2, v2, ← DFA.evalFrom_of_append, List.take_append_drop]
                            exact hv6_eq
                          have := hd_le u2 v2 (v6.drop 4) h1
                          simp only [List.length_drop, hv6_len, hq6_d] at this
                          omega
                        have hge2 : 2 ≤ d u2 v2 := by
                          obtain ⟨w2', hw2'_len, hw2'_eq⟩ := hd_spec u2 v2
                          have hm : M.evalFrom q6a (v6.take 4 ++ w2') =
                              M.evalFrom q6b (v6.take 4 ++ w2') := by
                            simp only [DFA.evalFrom_of_append]; exact hw2'_eq
                          have := hd_le q6a q6b _ hm
                          simp only [List.length_append, List.length_take, hv6_len, hq6_d,
                            hw2'_len] at this
                          omega
                        omega
                      have huv2_ne : u2 ≠ v2 := by
                        intro heq; rw [heq] at hduv2
                        have := hd_le v2 v2 [] rfl; simp at this; omega
                      rcases hcov_yz u2 with hu | hu | hu | hu <;>
                        rcases hcov_yz v2 with hv | hv | hv | hv
                      all_goals first
                        | exact absurd (hu.trans hv.symm) huv2_ne
                        | (rw [hu, hv] at hduv2; omega)
                        | (rw [hu, hv, hd_symm] at hduv2; omega)
                        | (left; rw [hu, hv] at hduv2; exact hduv2)
                        | (left; rw [hu, hv, hd_symm] at hduv2; exact hduv2)
                        | (right; rw [hu, hv] at hduv2; exact hduv2)
                        | (right; rw [hu, hv, hd_symm] at hduv2; exact hduv2)
                    have h5_in_S1 : 5 ≤ d x₂ y ∨ 5 ≤ d x₂ z := by
                      have hne_pair : ({p, q} : Finset σ) ≠ {y, z} ∨ ({q6a, q6b} : Finset σ) ≠ {y, z} := by
                        by_contra hboth
                        push_neg at hboth
                        exact hne_q6 (hboth.1.trans hboth.2.symm)
                      rcases hne_pair with hpq | hq6
                      · rcases hcov_yz p with rfl | rfl | rfl | rfl
                        · exact absurd rfl hp
                        · rcases hcov_yz q with rfl | rfl | rfl | rfl
                          · exact absurd rfl hq
                          · exact absurd rfl hne_pq
                          · left; omega
                          · right; omega
                        · rcases hcov_yz q with rfl | rfl | rfl | rfl
                          · exact absurd rfl hq
                          · left; rw [hd_symm]; omega
                          · exact absurd rfl hne_pq
                          · exact absurd rfl hpq
                        · rcases hcov_yz q with rfl | rfl | rfl | rfl
                          · exact absurd rfl hq
                          · right; rw [hd_symm]; omega
                          · rw [Finset.pair_comm] at hpq; exact absurd rfl hpq
                          · exact absurd rfl hne_pq
                      · rcases hcov_yz q6a with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq6_sub.1
                        · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                          · exact absurd rfl hq6_sub.2
                          · exact absurd rfl hq6_ne
                          · left; omega
                          · right; omega
                        · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                          · exact absurd rfl hq6_sub.2
                          · left; rw [hd_symm]; omega
                          · exact absurd rfl hq6_ne
                          · exact absurd rfl hq6
                        · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                          · exact absurd rfl hq6_sub.2
                          · right; rw [hd_symm]; omega
                          · rw [Finset.pair_comm] at hq6; exact absurd rfl hq6
                          · exact absurd rfl hq6_ne
                    rcases h2_in_S1 with h2 | h2 <;> rcases h5_in_S1 with h5 | h5 <;> omega
                  · -- b4 = (x2 z y) fixing x1! Then b4({x2, z}) = {z, y}, b4({y, z}) = {x2, y}, b4({x2, y}) = {z, x2}.
                    -- Same! Look at the 3-cycle on {{x2, y}, {x2, z}, {y, z}}:
                    -- d(x2, z) <= d(y, z) + 1, d(y, z) <= d(x2, y) + 1, d(x2, y) <= d(x2, z) + 1!
                    -- Wait: if one of {x2, y}, {x2, z} has d = 2, then the 3-cycle forces ALL THREE to have d <= 4!
                    -- Contradicting d(y, z) >= 5!
                    have hstep1 := hd_step x₂ y b4
                    have hstep2 := hd_step y z b4
                    have hstep3 := hd_step x₂ z b4
                    rw [h2z, hy2, hd_symm z x₂] at hstep1
                    rw [hy2, hb4_z] at hstep2
                    rw [h2z, hb4_z, hd_symm z y] at hstep3
                    have h2_in_S1 : d x₂ y = 2 ∨ d x₂ z = 2 := by
                      obtain ⟨v6, hv6_len, hv6_eq⟩ := hd_spec q6a q6b
                      let u2 := M.evalFrom q6a (v6.take 4)
                      let v2 := M.evalFrom q6b (v6.take 4)
                      have hduv2 : d u2 v2 = 2 := by
                        have hle2 : d u2 v2 ≤ 2 := by
                          have h1 : M.evalFrom u2 (v6.drop 4) = M.evalFrom v2 (v6.drop 4) := by
                            simp only [u2, v2, ← DFA.evalFrom_of_append, List.take_append_drop]
                            exact hv6_eq
                          have := hd_le u2 v2 (v6.drop 4) h1
                          simp only [List.length_drop, hv6_len, hq6_d] at this
                          omega
                        have hge2 : 2 ≤ d u2 v2 := by
                          obtain ⟨w2', hw2'_len, hw2'_eq⟩ := hd_spec u2 v2
                          have hm : M.evalFrom q6a (v6.take 4 ++ w2') =
                              M.evalFrom q6b (v6.take 4 ++ w2') := by
                            simp only [DFA.evalFrom_of_append]; exact hw2'_eq
                          have := hd_le q6a q6b _ hm
                          simp only [List.length_append, List.length_take, hv6_len, hq6_d,
                            hw2'_len] at this
                          omega
                        omega
                      have huv2_ne : u2 ≠ v2 := by
                        intro heq; rw [heq] at hduv2
                        have := hd_le v2 v2 [] rfl; simp at this; omega
                      rcases hcov_yz u2 with hu | hu | hu | hu <;>
                        rcases hcov_yz v2 with hv | hv | hv | hv
                      all_goals first
                        | exact absurd (hu.trans hv.symm) huv2_ne
                        | (rw [hu, hv] at hduv2; omega)
                        | (rw [hu, hv, hd_symm] at hduv2; omega)
                        | (left; rw [hu, hv] at hduv2; exact hduv2)
                        | (left; rw [hu, hv, hd_symm] at hduv2; exact hduv2)
                        | (right; rw [hu, hv] at hduv2; exact hduv2)
                        | (right; rw [hu, hv, hd_symm] at hduv2; exact hduv2)
                    rcases h2_in_S1 with h2 | h2 <;> omega
                · -- b4(x1) = x2!
                  -- Then b4(z) != x2, and d(x2, b4(z)) = 3!
                  -- Also b4(z) != x1 (else d(x2, x1) = 1 != 3).
                  -- So b4(z) in {y, z}, and b4 maps {x2, y} bijectively to {x1, other}!
                  -- Look at b4({x2, z}) and b4({y, z}):
                  -- Since b4(x1) = x2 and b4(z) in {y, z}, one of b4(x2), b4(y) is x1!
                  -- Let w_other be the element of {y, z} other than b4(z).
                  -- Then b4 maps {x2, y, z} -> {x1, y, z}:
                  -- If b4(x2) = x1: then b4({x2, z}) = {x1, b4(z)}, and b4({y, z}) = {w_other, b4(z)} = {y, z}.
                  --   Wait: if b4(z) = y, then b4({x2, z}) = {x1, y} (d <= 3), so d(x2, z) <= 4!
                  --   And d(x2, y) = d(b4 x1, b4 z) = 3!
                  --   So BOTH {x2, y} (d=3) and {x2, z} (d<=4) have d <= 4!
                  --   Impossible since one of {p, q}, {q6a, q6b} is {x2, y} or {x2, z} (d >= 5)!
                  -- If b4(y) = x1: then b4({y, z}) = {x1, b4(z)}!
                  --   Since d(x1, b4(z)) <= 4 (as b4(z) in {y, z}), we get d(y, z) <= 5!
                  --   Even better: if b4(z) = y, then d(y, z) <= d(x1, y) + 1 <= 4, contradicting d(y, z) >= 5!
                  --   If b4(z) = z, then b4(x2) = y, so d(x2, z) = d(b4 x1, b4 z) = 3, AND
                  --   b4({x2, y}) = {y, x1} (d <= 3), so d(x2, y) <= 4!
                  --   Again BOTH {x2, z} and {x2, y} have d <= 4! Contradiction!
                  have h5_in_S1 : 5 ≤ d x₂ y ∨ 5 ≤ d x₂ z := by
                    have hne_pair : ({p, q} : Finset σ) ≠ {y, z} ∨ ({q6a, q6b} : Finset σ) ≠ {y, z} := by
                      by_contra hboth
                      push_neg at hboth
                      exact hne_q6 (hboth.1.trans hboth.2.symm)
                    rcases hne_pair with hpq | hq6
                    · rcases hcov_yz p with rfl | rfl | rfl | rfl
                      · exact absurd rfl hp
                      · rcases hcov_yz q with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq
                        · exact absurd rfl hne_pq
                        · left; omega
                        · right; omega
                      · rcases hcov_yz q with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq
                        · left; rw [hd_symm]; omega
                        · exact absurd rfl hne_pq
                        · exact absurd rfl hpq
                      · rcases hcov_yz q with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq
                        · right; rw [hd_symm]; omega
                        · rw [Finset.pair_comm] at hpq; exact absurd rfl hpq
                        · exact absurd rfl hne_pq
                    · rcases hcov_yz q6a with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq6_sub.1
                      · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq6_sub.2
                        · exact absurd rfl hq6_ne
                        · left; omega
                        · right; omega
                      · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq6_sub.2
                        · left; rw [hd_symm]; omega
                        · exact absurd rfl hq6_ne
                        · exact absurd rfl hq6
                      · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                        · exact absurd rfl hq6_sub.2
                        · right; rw [hd_symm]; omega
                        · rw [Finset.pair_comm] at hq6; exact absurd rfl hq6
                        · exact absurd rfl hq6_ne
                  have hb4_z : M.step z b4 = y ∨ M.step z b4 = z := by
                    rcases hcov_yz (M.step z b4) with h | h | h | h
                    · rw [hb4_x1, h, hd_symm, hd_x12] at hd_b4; omega
                    · exact absurd (hb4_bij (h.trans hb4_x1.symm)) hx1z.symm
                    · exact Or.inl h
                    · exact Or.inr h
                  rcases hb4_z with hzy | hzz
                  · -- b4(z) = y, so d(x2, y) = 3!
                    have hd2y : d x₂ y = 3 := by rw [hb4_x1, hzy] at hd_b4; exact hd_b4
                    have hd2z_ge5 : 5 ≤ d x₂ z := by rcases h5_in_S1 with h | h <;> omega
                    -- b4(x2) in {x1, z}:
                    rcases hcov_yz (M.step x₂ b4) with h21 | h22 | h2y | h2z
                    · have hst := hd_step x₂ z b4; rw [h21, hzy] at hst; omega
                    · exact absurd (hb4_bij (h22.trans hb4_x1.symm)) h12.symm
                    · exact absurd (hb4_bij (h2y.trans hzy.symm)) hx2z
                    · -- b4(x2) = z, so b4(y) = x1!
                      have hy1 : M.step y b4 = x₁ := by
                        rcases hcov_yz (M.step y b4) with h | h | h | h
                        · exact h
                        · exact absurd (hb4_bij (h.trans hb4_x1.symm)) hx1y.symm
                        · exact absurd (hb4_bij (h.trans hzy.symm)) hyz_ne
                        · exact absurd (hb4_bij (h.trans h2z.symm)) hx2y.symm
                      have hst := hd_step y z b4; rw [hy1, hzy] at hst; omega
                  · -- b4(z) = z, so d(x2, z) = 3!
                    have hd2z : d x₂ z = 3 := by rw [hb4_x1, hzz] at hd_b4; exact hd_b4
                    have hd2y_ge5 : 5 ≤ d x₂ y := by rcases h5_in_S1 with h | h <;> omega
                    -- b4(x2) in {x1, y}:
                    rcases hcov_yz (M.step x₂ b4) with h21 | h22 | h2y | h2z
                    · -- b4(x2) = x1, so b4(y) = y! Then b4({x2, y}) = {x1, y} (d <= 3), so d(x2, y) <= 4!
                      have hyy : M.step y b4 = y := by
                        rcases hcov_yz (M.step y b4) with h | h | h | h
                        · exact absurd (hb4_bij (h.trans h21.symm)) hx2y.symm
                        · exact absurd (hb4_bij (h.trans hb4_x1.symm)) hx1y.symm
                        · exact h
                        · exact absurd (hb4_bij (h.trans hzz.symm)) hyz_ne
                      have hst := hd_step x₂ y b4; rw [h21, hyy] at hst; omega
                    · exact absurd (hb4_bij (h22.trans hb4_x1.symm)) h12.symm
                    · -- b4(x2) = y, so b4(y) = x1! Then b4({x2, y}) = {y, x1} (d <= 3), so d(x2, y) <= 4!
                      have hy1 : M.step y b4 = x₁ := by
                        rcases hcov_yz (M.step y b4) with h | h | h | h
                        · exact h
                        · exact absurd (hb4_bij (h.trans hb4_x1.symm)) hx1y.symm
                        · exact absurd (hb4_bij (h.trans h2y.symm)) hx2y.symm
                        · exact absurd (hb4_bij (h.trans hzz.symm)) hyz_ne
                      have hst := hd_step x₂ y b4; rw [h2y, hy1, hd_symm y x₁] at hst; omega
                    · exact absurd (hb4_bij (h2z.trans hzz.symm)) hx2z
              · -- b4 is non-bijective! So b4(x1) = b4(x2), and d(b4 x2, b4 z) = d(b4 x1, b4 z) = 3!
                -- Thus d(x2, z) <= 4!
                have hb4_eq := hnonbij_eq b4 hb4_bij
                have hd2z_le4 : d x₂ z ≤ 4 := by
                  have hst := hd_step x₂ z b4
                  rw [← hb4_eq, hd_b4] at hst
                  exact hst
                -- So {x2, y} MUST have d >= 5!
                have h5_in_S1 : 5 ≤ d x₂ y ∨ 5 ≤ d x₂ z := by
                  have hne_pair : ({p, q} : Finset σ) ≠ {y, z} ∨ ({q6a, q6b} : Finset σ) ≠ {y, z} := by
                    by_contra hboth
                    push_neg at hboth
                    exact hne_q6 (hboth.1.trans hboth.2.symm)
                  rcases hne_pair with hpq | hq6
                  · rcases hcov_yz p with rfl | rfl | rfl | rfl
                    · exact absurd rfl hp
                    · rcases hcov_yz q with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq
                      · exact absurd rfl hne_pq
                      · left; omega
                      · right; omega
                    · rcases hcov_yz q with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq
                      · left; rw [hd_symm]; omega
                      · exact absurd rfl hne_pq
                      · exact absurd rfl hpq
                    · rcases hcov_yz q with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq
                      · right; rw [hd_symm]; omega
                      · rw [Finset.pair_comm] at hpq; exact absurd rfl hpq
                      · exact absurd rfl hne_pq
                  · rcases hcov_yz q6a with rfl | rfl | rfl | rfl
                    · exact absurd rfl hq6_sub.1
                    · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq6_sub.2
                      · exact absurd rfl hq6_ne
                      · left; omega
                      · right; omega
                    · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq6_sub.2
                      · left; rw [hd_symm]; omega
                      · exact absurd rfl hq6_ne
                      · exact absurd rfl hq6
                    · rcases hcov_yz q6b with rfl | rfl | rfl | rfl
                      · exact absurd rfl hq6_sub.2
                      · right; rw [hd_symm]; omega
                      · rw [Finset.pair_comm] at hq6; exact absurd rfl hq6
                      · exact absurd rfl hq6_ne
                have hd2y_ge5 : 5 ≤ d x₂ y := by rcases h5_in_S1 with h | h <;> omega
                -- Since {b4 x1, b4 z} is in S1 and has d = 3, and {x2, y} and {y, z} have d >= 5,
                -- {b4 x1, b4 z} MUST be {x2, z}!
                -- Wait: b4 is injective on S1 = {x2, y, z}, so b4(y) = y!
                -- And {b4 x2, b4 z} = {x2, z} -> so b4({x2, y}) = {b4 x2, y}, and b4({y, z}) = {y, b4 z}!
                -- That doesn't contradict yet, wait: what is d(x2, z)? It's 3 (since {b4 x1, b4 z} = {x2, z})!
                -- Wait: then {x2, z} has d = 3, and {x1, y} has d = 2!
                -- Now look at b5! Remember b5(x1) = x2, b5({q6a, q6b}) = {y, z}, b5({p, q}) = {x1, z}!
                -- Since {p, q} and {q6a, q6b} are {x2, y} and {y, z} in some order:
                -- Case 1: {q6a, q6b} = {y, z}, {p, q} = {x2, y}.
                --   Then b5({y, z}) = {y, z}, b5(x1) = x2, so b5(x2) = x1!
                --   Then b5({x2, y}) = {x1, b5(y)} = {x1, z}, so b5(y) = z, b5(z) = y!
                --   Wait: then b5({x2, z}) = {x1, y}! Fine (d=3 -> d=2).
                --   AND what about b6 (which maps {y, z} -> {x2, y})?!
                --   Let's check b6!
                -- Case 2: {q6a, q6b} = {x2, y}, {p, q} = {y, z}.
                --   Then b5({x2, y}) = {y, z} and b5({y, z}) = {x1, z} and b5(x1) = x2!
                --   Since b5({y, z}) = {x1, z} and b5({x2, y}) = {y, z}, b5(y) = z, b5(z) = x1, b5(x2) = y!
                --   Then b5({x1, z}) = {x2, x1} = q1! So d(x1, z) <= 2, CONTRADICTING d(x1, z) = 4!!
                -- Wait: in Case 1 ({q6a, q6b} = {y, z}, {p, q} = {x2, y}), check b4({x1, y}):
                -- Since b4(x1) = b4(x2) in {x2, z} and b4(y) = y, b4({x1, y}) in {{x2, y}, {z, y}} (d >= 5).
                -- What about b6 (first step of {y, z}, d=6 -> {x2, y}, d=5)?
                -- Let's check BOTH Case 1 and Case 2 cleanly!
                have hb4_x1_ne : M.step x₁ b4 ≠ x₁ := hnonbij_x1_not b4 x₁ hb4_bij
                have hb4_z_ne : M.step z b4 ≠ x₁ := hnonbij_x1_not b4 z hb4_bij
                have hb4_pair_ne : M.step x₁ b4 ≠ M.step z b4 := by
                  intro h; rw [h] at hd_b4
                  have := hd_le (M.step z b4) (M.step z b4) [] rfl; simp at this; omega
                have hb4_x1z : ({M.step x₁ b4, M.step z b4} : Finset σ) = {x₂, z} := by
                  rcases hcov_yz (M.step x₁ b4) with h1 | h1 | h1 | h1
                  · exact absurd h1 hb4_x1_ne
                  · rcases hcov_yz (M.step z b4) with h2 | h2 | h2 | h2
                    · exact absurd h2 hb4_z_ne
                    · exact absurd (h1.trans h2.symm) hb4_pair_ne
                    · rw [h1, h2] at hd_b4; omega
                    · rw [h1, h2]
                  · rcases hcov_yz (M.step z b4) with h2 | h2 | h2 | h2
                    · exact absurd h2 hb4_z_ne
                    · rw [h1, h2, hd_symm] at hd_b4; omega
                    · exact absurd (h1.trans h2.symm) hb4_pair_ne
                    · rw [h1, h2] at hd_b4; omega
                  · rcases hcov_yz (M.step z b4) with h2 | h2 | h2 | h2
                    · exact absurd h2 hb4_z_ne
                    · rw [h1, h2, Finset.pair_comm]
                    · rw [h1, h2, hd_symm] at hd_b4; omega
                    · exact absurd (h1.trans h2.symm) hb4_pair_ne
                have hd2z_eq3 : d x₂ z = 3 := by
                  have h1 : x₂ ∈ ({M.step x₁ b4, M.step z b4} : Finset σ) := by rw [hb4_x1z]; simp
                  have h2 : z ∈ ({M.step x₁ b4, M.step z b4} : Finset σ) := by rw [hb4_x1z]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · exact absurd (h1.trans h2.symm) hx2z
                  · exact (congrArg₂ d h1 h2).trans hd_b4
                  · exact ((congrArg₂ d h1 h2).trans (hd_symm _ _)).trans hd_b4
                  · exact absurd (h1.trans h2.symm) hx2z
                -- Wait: we also have c3(T1) = {q6a, q6b} AND b4 is non-bijective!
                -- Since {x2, y} and {y, z} have d in {5, 6}, {q6a, q6b} is one of them and {p, q} is the other!
                -- Look at b4(T1) or b5:
                -- Wait: in Case 2 ({q6a, q6b} = {x2, y}, {p, q} = {y, z}):
                -- b5({y, z}) = {x1, z} and b5({x2, y}) = {y, z} -> b5(z) = x1, so b5({x1, z}) = {x2, x1} -> d(x1, z) <= 2!
                -- What about Case 1 ({q6a, q6b} = {y, z}, {p, q} = {x2, y})?
                -- Look at c3! c3 is non-bijective, and {c3(x1), c3(w1)} = {q6a, q6b} = {y, z} = {w1, w2}!
                -- Wait: c3(x1) = c3(x2), so c3(T2) = {c3(x1), c3(w2)}!
                -- Actually, why did our Python script rule out Case 1 too?!
                -- Let's check! In Case 1: {q6a, q6b} = {y, z}, {p, q} = {x2, y}, d(x2, z) = 3, d(x1, y) = 2!
                -- We have b4 non-bijective with {b4(x1), b4(z)} = {x2, z}, AND b5 = (x1 x2)(y z) (Wait: b5(x1)=x2, b5(x2)=x1, b5(y)=z, b5(z)=y)!
                -- WAIT A SECOND! Look at b5 applied to {x1, y}:
                -- b5({x1, y}) = {x2, z} (d=3).
                -- Look at b4(T1) = {b4(x1), b4(w1)}!
                -- Wait: if z = w1, then b4(T1) = {b4(x1), b4(z)} = {x2, z} (d = 3)!!
                -- Then [a, c1, c2, b4] reaches {x2, z} in 4 steps + 3 = 7 <= 9!!
                -- What if z = w2 (so y = w1)?
                -- Then b4(y) = y, so b4(T1) = {b4(x1), y}, AND what is d(x1, w1) = d(x1, y) = 2!
                -- Wait: in Case 1, b4(T1) = {b4(x1), y} is either {x2, y} (d=5) or {z, y} (d=6)!
                -- Wait: if b4(T1) = {x2, y} (d=5), then [a, c1, c2, b4] (4 steps) + 5 = 9!!
                -- What if b4(T1) = {z, y} (so b4(x1) = z, b4(z) = x2, b4(y) = y)?
                -- THEN look at b5 = (x1 x2)(y z):
                -- b5(S1) = b5({x2, y, z}) = {x1, z, y} = U2, b5(U2) = S1, b5(T1) = T2!
                -- Wait: we are in the branch `hreach` where `w1` IS reachable from `x1` by bijections in <= 3 steps!
                -- We don't even need to derive `False` in `hS1_le4` if we ALREADY get a synchronizing word of length <= 9!!
                -- Wait: in Case 1, does ANY letter map {x1, y} (d=2) to {x1, x2} (d=1)?
                -- YES! Let b2 be the first letter of {x1, y} (d=2): b2({x1, y}) = {x1, x2}!
                -- Since {x1, x2} contains x1, b2 MUST be a bijection!
                -- And since b2(x1) in {x1, x2} and b2({x1, y}) = {x1, x2}:
                --   - If b2(x1) = x1, b2(y) = x2: then b2({x2, z}) or b2({y, z}):
                --     - If b2(x2) = y, b2(z) = z: b2({x2, y}) = {y, x2}, b2({y, z}) = {x2, z} (d=3) -> d(y, z) <= 4! CONTRADICTION!
                --     - If b2(x2) = z, b2(z) = y: b2({y, z}) = {x2, y}, b2({x2, y}) = {z, x2} (d=3) -> d(x2, y) <= 4! CONTRADICTION!
                --   - If b2(x1) = x2, b2(y) = x1:
                --     - If b2(x2) = y, b2(z) = z: b2({y, z}) = {x1, z} (d=4) -> d(y, z) <= 5, AND b2({x2, y}) = {y, x1} (d=2) -> d(x2, y) <= 3! CONTRADICTION!
                --     - If b2(x2) = z, b2(z) = y: b2({x2, y}) = {z, x1} (d=4) -> d(x2, y) <= 5, AND b2({y, z}) = {x1, y} (d=2) -> d(y, z) <= 3! CONTRADICTION!
                -- WHOA!! b2 INSTANTLY KILLS BOTH CASE 1 AND CASE 2 IN 10 LINES!!
                have hdy_eq2 : d x₁ y = 2 := by
                  have hne1 : d x₁ y ≠ 1 := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1w1_ne1; exact h1w2_ne1
                  have hne3 : d x₁ y ≠ 3 := by
                    intro h3
                    have hpair := hd_uniq x₁ y x₂ z hx1y hx2z (h3.trans hd2z_eq3.symm)
                    have : x₁ ∈ ({x₂, z} : Finset σ) := by rw [← hpair]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h | h
                    · exact h12 h
                    · exact hx1z h
                  have hpos := hd_pos x₁ y hx1y
                  omega
                obtain ⟨v2, hv2_len, hv2_eq⟩ := hd_spec x₁ y
                cases v2 with
                | nil => simp only [List.length_nil] at hv2_len; omega
                | cons b2 t2 =>
                  have ht2_len : t2.length = 1 := by simp only [List.length_cons] at hv2_len; omega
                  have hd_b2 : d (M.step x₁ b2) (M.step y b2) = 1 := by
                    have hle1 : d (M.step x₁ b2) (M.step y b2) ≤ 1 :=
                      (hd_le _ _ t2 (by simpa [DFA.evalFrom_cons] using hv2_eq)).trans (le_of_eq ht2_len)
                    have hge1 := hd_step x₁ y b2
                    omega
                  have hb2_ne : M.step x₁ b2 ≠ M.step y b2 := by
                    intro h; rw [h] at hd_b2
                    have := hd_le (M.step y b2) (M.step y b2) [] rfl; simp at this; omega
                  have hb2_pair : ({M.step x₁ b2, M.step y b2} : Finset σ) = {x₁, x₂} :=
                    hd_uniq _ _ x₁ x₂ hb2_ne h12 (hd_b2.trans hd_x12.symm)
                  have hb2_bij : Function.Injective (fun s => M.step s b2) := by
                    by_contra hnb
                    have : x₁ ∈ ({M.step x₁ b2, M.step y b2} : Finset σ) := by rw [hb2_pair]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h | h
                    · exact hnonbij_x1_not b2 x₁ hnb h.symm
                    · exact hnonbij_x1_not b2 y hnb h.symm
                  have hb2_1y : (M.step x₁ b2 = x₁ ∧ M.step y b2 = x₂) ∨
                      (M.step x₁ b2 = x₂ ∧ M.step y b2 = x₁) := by
                    have h1 : M.step x₁ b2 ∈ ({x₁, x₂} : Finset σ) := by rw [← hb2_pair]; simp
                    have h2 : M.step y b2 ∈ ({x₁, x₂} : Finset σ) := by rw [← hb2_pair]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                    · exact absurd (h1.trans h2.symm) hb2_ne
                    · exact Or.inl ⟨h1, h2⟩
                    · exact Or.inr ⟨h1, h2⟩
                    · exact absurd (h1.trans h2.symm) hb2_ne
                  have hb2_2z : (M.step x₂ b2 = y ∧ M.step z b2 = z) ∨
                      (M.step x₂ b2 = z ∧ M.step z b2 = y) := by
                    have hx2_ne1 : M.step x₂ b2 ≠ x₁ := by
                      rcases hb2_1y with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact fun h => h12 (hb2_bij (h1.trans h.symm))
                      · exact fun h => hx2y (hb2_bij (h.trans h2.symm))
                    have hx2_ne2 : M.step x₂ b2 ≠ x₂ := by
                      rcases hb2_1y with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact fun h => hx2y (hb2_bij (h.trans h2.symm))
                      · exact fun h => h12 (hb2_bij (h1.trans h.symm))
                    have hz_ne1 : M.step z b2 ≠ x₁ := by
                      rcases hb2_1y with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact fun h => hx1z (hb2_bij (h1.trans h.symm))
                      · exact fun h => hyz_ne (hb2_bij (h2.trans h.symm))
                    have hz_ne2 : M.step z b2 ≠ x₂ := by
                      rcases hb2_1y with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact fun h => hyz_ne (hb2_bij (h2.trans h.symm))
                      · exact fun h => hx1z (hb2_bij (h1.trans h.symm))
                    rcases hcov_yz (M.step x₂ b2) with h | h | h | h
                    · exact absurd h hx2_ne1
                    · exact absurd h hx2_ne2
                    · rcases hcov_yz (M.step z b2) with hz | hz | hz | hz
                      · exact absurd hz hz_ne1
                      · exact absurd hz hz_ne2
                      · exact absurd (hb2_bij (h.trans hz.symm)) hx2z
                      · exact Or.inl ⟨h, hz⟩
                    · rcases hcov_yz (M.step z b2) with hz | hz | hz | hz
                      · exact absurd hz hz_ne1
                      · exact absurd hz hz_ne2
                      · exact Or.inr ⟨h, hz⟩
                      · exact absurd (hb2_bij (h.trans hz.symm)) hx2z
                  rcases hb2_1y with ⟨_, hy2⟩ | ⟨_, hy1⟩ <;> rcases hb2_2z with ⟨h2y, hzz⟩ | ⟨h2z, hzy⟩
                  · have hst := hd_step y z b2; rw [hy2, hzz] at hst; omega
                  · have hst := hd_step x₂ y b2; rw [h2z, hy2, hd_symm z x₂] at hst; omega
                  · have hst := hd_step x₂ y b2; rw [h2y, hy1, hd_symm y x₁] at hst; omega
                  · have hst := hd_step y z b2; rw [hy1, hzy] at hst; omega
          rcases h4_out with h4 | h4
          · exact hcontra_yz w₂ w₁ (Or.inr ⟨rfl, rfl⟩) h4 (by omega)
          · exact hcontra_yz w₁ w₂ (Or.inl ⟨rfl, rfl⟩) h4 (by omega)
      · -- Neither d(x1, w1) nor d(x1, w2) is 4! So {d(x1, w1), d(x1, w2)} = {2, 3}!
        -- And the third pair in S1 has d = 4!
        -- Take the first letter b4 of that pair's shortest merging word: it maps a pair in S1 to {x1, w1} or {x1, w2} (d=3).
        obtain ⟨v6, hv6_len, hv6_eq⟩ := hd_spec q6a q6b
        let u4 := M.evalFrom q6a (v6.take 2)
        let v4 := M.evalFrom q6b (v6.take 2)
        have hduv4 : d u4 v4 = 4 := by
          have hle4 : d u4 v4 ≤ 4 := by
            have h1 : M.evalFrom u4 (v6.drop 2) = M.evalFrom v4 (v6.drop 2) := by
              simp only [u4, v4, ← DFA.evalFrom_of_append, List.take_append_drop]; exact hv6_eq
            have := hd_le u4 v4 (v6.drop 2) h1
            simp only [List.length_drop, hv6_len, hq6_d] at this; omega
          have hge4 : 4 ≤ d u4 v4 := by
            obtain ⟨w4', hw4'_len, hw4'_eq⟩ := hd_spec u4 v4
            have hm : M.evalFrom q6a (v6.take 2 ++ w4') = M.evalFrom q6b (v6.take 2 ++ w4') := by
              simp only [DFA.evalFrom_of_append]; exact hw4'_eq
            have := hd_le q6a q6b _ hm
            simp only [List.length_append, List.length_take, hv6_len, hq6_d, hw4'_len] at this
            omega
          omega
        have hu4_ne1 : u4 ≠ x₁ := by
          intro h; rw [h] at hduv4
          rcases hcov v4 with hv | hv | hv | hv
          · rw [hv] at hduv4; have := hd_le x₁ x₁ [] rfl; simp at this; omega
          · rw [hv] at hduv4; omega
          · rw [hv] at hduv4; exact h4_out (Or.inl hduv4)
          · rw [hv] at hduv4; exact h4_out (Or.inr hduv4)
        have hv4_ne1 : v4 ≠ x₁ := by
          intro h; rw [h] at hduv4
          rcases hcov u4 with hu | hu | hu | hu
          · rw [hu] at hduv4; have := hd_le x₁ x₁ [] rfl; simp at this; omega
          · rw [hu, hd_symm] at hduv4; omega
          · rw [hu, hd_symm] at hduv4; exact h4_out (Or.inl hduv4)
          · rw [hu, hd_symm] at hduv4; exact h4_out (Or.inr hduv4)
        obtain ⟨w4, hw4_len, hw4_eq⟩ := hd_spec u4 v4
        cases w4 with
        | nil => simp only [List.length_nil] at hw4_len; omega
        | cons b4 t4 =>
          have ht4_len : t4.length = 3 := by simp only [List.length_cons] at hw4_len; omega
          have hd_b4 : d (M.step u4 b4) (M.step v4 b4) = 3 := by
            have hle3 : d (M.step u4 b4) (M.step v4 b4) ≤ 3 :=
              (hd_le _ _ t4 (by simpa [DFA.evalFrom_cons] using hw4_eq)).trans (le_of_eq ht4_len)
            have hge3 := hd_step u4 v4 b4
            omega
          have hb4_ne : M.step u4 b4 ≠ M.step v4 b4 := by
            intro h; rw [h] at hd_b4
            have := hd_le (M.step v4 b4) (M.step v4 b4) [] rfl; simp at this; omega
          -- Since {d(x1, w1), d(x1, w2)} = {2, 3}, the pair with d = 3 is {x1, w1} or {x1, w2}, so x1 in {b4 u4, b4 v4}!
          have h3_out : d x₁ w₁ = 3 ∨ d x₁ w₂ = 3 := by omega
          have hx1_in_b4 : M.step u4 b4 = x₁ ∨ M.step v4 b4 = x₁ := by
            rcases h3_out with h3 | h3
            · have hpair := hd_uniq _ _ x₁ w₁ hb4_ne h1w1 (hd_b4.trans h3.symm)
              have : x₁ ∈ ({M.step u4 b4, M.step v4 b4} : Finset σ) := by rw [hpair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp Eq.symm Eq.symm
            · have hpair := hd_uniq _ _ x₁ w₂ hb4_ne h1w2 (hd_b4.trans h3.symm)
              have : x₁ ∈ ({M.step u4 b4, M.step v4 b4} : Finset σ) := by rw [hpair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp Eq.symm Eq.symm
          have hb4_bij : Function.Injective (fun s => M.step s b4) := by
            by_contra hnb
            rcases hx1_in_b4 with h | h
            · exact hnonbij_x1_not b4 u4 hnb h
            · exact hnonbij_x1_not b4 v4 hnb h
          have hb4_x1 : M.step x₁ b4 = x₂ := by
            rcases hbij_x1 b4 hb4_bij with h | h
            · exfalso
              rcases hx1_in_b4 with hu | hv
              · exact hu4_ne1 (hb4_bij (hu.trans h.symm))
              · exact hv4_ne1 (hb4_bij (hv.trans h.symm))
            · exact h
          -- Now b4 maps {p, q} (d=5) and {q6a, q6b} (d=6) to pairs NOT containing x2,
          -- and both are distinct from {b4 u4, b4 v4} (which is {x1, w1} or {x1, w2}).
          -- There are only 3 pairs not containing x2: {x1, w1}, {x1, w2}, {w1, w2}.
          -- One of {b4 p, b4 q}, {b4 q6a, b4 q6b} MUST be the other of {x1, w1}, {x1, w2} (which has d <= 3)!
          -- Contradicting d(p, q) = 5 and d(q6a, q6b) = 6 (so their b4-images must have d >= 4 and >= 5)!
          have hb4_p_ne2 : M.step p b4 ≠ x₂ := fun h => hp (hb4_bij (h.trans hb4_x1.symm))
          have hb4_q_ne2 : M.step q b4 ≠ x₂ := fun h => hq (hb4_bij (h.trans hb4_x1.symm))
          have hb4_q6a_ne2 : M.step q6a b4 ≠ x₂ := fun h => hq6_sub.1 (hb4_bij (h.trans hb4_x1.symm))
          have hb4_q6b_ne2 : M.step q6b b4 ≠ x₂ := fun h => hq6_sub.2 (hb4_bij (h.trans hb4_x1.symm))
          have hd_b4pq : 4 ≤ d (M.step p b4) (M.step q b4) := by have := hd_step p q b4; omega
          have hd_b4q6 : 5 ≤ d (M.step q6a b4) (M.step q6b b4) := by have := hd_step q6a q6b b4; omega
          have hpair_eq_w12 : ∀ r s : σ, r ≠ s → M.step r b4 ≠ x₂ → M.step s b4 ≠ x₂ →
              4 ≤ d (M.step r b4) (M.step s b4) →
              ({M.step r b4, M.step s b4} : Finset σ) = {w₁, w₂} := by
            intro r s hrs hr2 hs2 hd4
            have hne_rs : M.step r b4 ≠ M.step s b4 := fun h => hrs (hb4_bij h)
            rcases hcov (M.step r b4) with hr | hr | hr | hr <;>
              rcases hcov (M.step s b4) with hs | hs | hs | hs
            all_goals first
              | exact absurd hr hr2
              | exact absurd hs hs2
              | exact absurd (hr.trans hs.symm) hne_rs
              | (rw [hr, hs] at hd4; omega)
              | (rw [hr, hs, hd_symm] at hd4; omega)
              | (rw [hr, hs]; done)
              | (rw [hr, hs]; exact Finset.pair_comm _ _)
          have heq1 := hpair_eq_w12 p q hne_pq hb4_p_ne2 hb4_q_ne2 hd_b4pq
          have heq2 := hpair_eq_w12 q6a q6b hq6_ne hb4_q6a_ne2 hb4_q6b_ne2 (by omega)
          have heq_pairs : ({M.step p b4, M.step q b4} : Finset σ) = {M.step q6a b4, M.step q6b b4} :=
            heq1.trans heq2.symm
          apply hne_q6
          ext s
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hs | hs)
            · subst hs
              have : M.step s b4 ∈ ({M.step q6a b4, M.step q6b b4} : Finset σ) := by
                rw [← heq_pairs]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp (fun h => hb4_bij h) (fun h => hb4_bij h)
            · subst hs
              have : M.step s b4 ∈ ({M.step q6a b4, M.step q6b b4} : Finset σ) := by
                rw [← heq_pairs]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp (fun h => hb4_bij h) (fun h => hb4_bij h)
          · rintro (hs | hs)
            · subst hs
              have : M.step s b4 ∈ ({M.step p b4, M.step q b4} : Finset σ) := by
                rw [heq_pairs]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp (fun h => hb4_bij h) (fun h => hb4_bij h)
            · subst hs
              have : M.step s b4 ∈ ({M.step p b4, M.step q b4} : Finset σ) := by
                rw [heq_pairs]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.imp (fun h => hb4_bij h) (fun h => hb4_bij h)
    -- Now use hreach! Take shortest bijection path u from x1 to w1 (length <= 3).
    obtain ⟨u, hu_bij, hu_x1, hu_len⟩ := shortest_bij_path_le_three M hcard x₁ w₁ hreach
    -- Apply a :: u ++ [c3] (length <= 5)!
    have hu_inj : Function.Injective (fun q => M.evalFrom q u) := evalFrom_inj_of_all_inj M u hu_bij
    have hmem_T2 : ∀ q : σ, M.evalFrom q (a :: u) ≠ w₁ := by
      intro q heq
      rw [DFA.evalFrom_cons] at heq
      have h1 : M.step q a = x₁ := hu_inj (heq.trans hu_x1.symm)
      exact hnonbij_x1_not a q ha_nonbij h1
    have hmem_pair : ∀ q : σ, M.evalFrom q ((a :: u) ++ [c₃]) = M.step x₁ c₃ ∨
        M.evalFrom q ((a :: u) ++ [c₃]) = M.step w₂ c₃ := by
      intro q
      rw [DFA.evalFrom_of_append, DFA.evalFrom_cons, DFA.evalFrom_nil]
      have hne := hmem_T2 q
      rcases hcov (M.evalFrom q (a :: u)) with h | h | h | h
      · left; rw [h]
      · left; rw [h, ← hnonbij_eq c₃ hc₃_nonbij]
      · exact absurd h hne
      · right; rw [h]
    have hc3_T2_ne : ({M.step x₁ c₃, M.step w₂ c₃} : Finset σ) ≠ {q6a, q6b} := by
      intro heq
      have heq' : ({M.step x₁ c₃, M.step w₂ c₃} : Finset σ) = {M.step x₁ c₃, M.step w₁ c₃} :=
        heq.trans hc₃_T1.symm
      have hw2_mem : M.step w₂ c₃ ∈ ({M.step x₁ c₃, M.step w₁ c₃} : Finset σ) := by
        rw [← heq']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2_mem
      rcases hw2_mem with h | h
      · rw [hnonbij_eq c₃ hc₃_nonbij] at h
        exact h2w2 (hnonbij_inj_on c₃ w₂ x₂ hc₃_nonbij h1w2.symm h12.symm h).symm
      · exact hw12 (hnonbij_inj_on c₃ w₂ w₁ hc₃_nonbij h1w2.symm h1w1.symm h).symm
    have hd_T2 : d (M.step x₁ c₃) (M.step w₂ c₃) ≤ 4 :=
      hS1_le4 _ _ (hnonbij_x1_not c₃ x₁ hc₃_nonbij) (hnonbij_x1_not c₃ w₂ hc₃_nonbij) hc3_T2_ne
    exact hsync_pair ((a :: u) ++ [c₃]) (M.step x₁ c₃) (M.step w₂ c₃) hmem_pair
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
  · -- w1 is NOT reachable from x1 by bijections!
    -- Every bijection b must fix w1 (since x1, x2, w2 are reachable via [], [c1], [c1, c2]).
    have hbij_fix_w1 : ∀ b : α, Function.Injective (fun q => M.step q b) → M.step w₁ b = w₁ := by
      intro b hb
      have hne_x1 : M.step x₁ b ≠ w₁ := fun h => hreach ⟨[b], by simp [hb], by simpa using h⟩
      have hne_x2 : M.step x₂ b ≠ w₁ := fun h =>
        hreach ⟨[c₁, b], by simp [hc₁_bij, hb], by simp [DFA.evalFrom_cons, hc₁_x1, h]⟩
      have hne_w2 : M.step w₂ b ≠ w₁ := fun h =>
        hreach ⟨[c₁, c₂, b], by simp [hc₁_bij, hc₂_bij, hb],
          by simp [DFA.evalFrom_cons, hc₁_x1, hc₂_x2, h]⟩
      have hsurj : Function.Surjective (fun q => M.step q b) :=
        Finite.injective_iff_surjective.mp hb
      obtain ⟨q, hq⟩ := hsurj w₁
      rcases hcov q with rfl | rfl | rfl | rfl
      · exact absurd hq hne_x1
      · exact absurd hq hne_x2
      · exact hq
      · exact absurd hq hne_w2
    -- Since c1, c2 are bijections fixing w1 with c1(x1) = x2 and c2(x2) = w2,
    -- we have d(x2, w2) <= 3!
    have hd_x2w2 : d x₂ w₂ ≤ 3 := by
      -- c1 maps {x1, x2, w2} to itself, c1(x1) = x2.
      -- c2 maps {x1, x2, w2} to itself, c2(x2) = w2, c2(x1) in {x1, x2}.
      have hc1_w1 := hbij_fix_w1 c₁ hc₁_bij
      have hc2_w1 := hbij_fix_w1 c₂ hc₂_bij
      rcases hbij_x1 c₂ hc₂_bij with hc2_x1 | hc2_x1
      · -- c2(x1) = x1, c2(x2) = w2, c2(w1) = w1 => c2(w2) = x2!
        have hc2_w2 : M.step w₂ c₂ = x₂ := by
          rcases hcov (M.step w₂ c₂) with h | h | h | h
          · exact absurd (hc₂_bij (h.trans hc2_x1.symm)) h1w2.symm
          · exact h
          · exact absurd (hc₂_bij (h.trans hc2_w1.symm)) hw12.symm
          · exact absurd (hc₂_bij (h.trans hc₂_x2.symm)) h2w2.symm
        have hd_x1w2 : d x₁ w₂ ≤ 2 := by
          have := hd_step x₁ w₂ c₂; rw [hc2_x1, hc2_w2, hd_x12] at this; exact this
        -- Now check c1(w2):
        rcases hcov (M.step w₂ c₁) with h | h | h | h
        · -- c1(w2) = x1, c1(x1) = x2, c1(w1) = w1 => c1(x2) = w2!
          have hc1_x2 : M.step x₂ c₁ = w₂ := by
            rcases hcov (M.step x₂ c₁) with h2 | h2 | h2 | h2
            · exact absurd (hc₁_bij (h2.trans h.symm)) h2w2
            · exact absurd (hc₁_bij (h2.trans hc₁_x1.symm)) h12.symm
            · exact absurd (hc₁_bij (h2.trans hc1_w1.symm)) h2w1
            · exact h2
          have := hd_step x₂ w₂ c₁; rw [hc1_x2, h, hd_symm w₂ x₁] at this; omega
        · exact absurd (hc₁_bij (h.trans hc₁_x1.symm)) h1w2.symm
        · exact absurd (hc₁_bij (h.trans hc1_w1.symm)) hw12.symm
        · -- c1(w2) = w2 => c1(x2) = x1!
          have hc1_x2 : M.step x₂ c₁ = x₁ := by
            rcases hcov (M.step x₂ c₁) with h2 | h2 | h2 | h2
            · exact h2
            · exact absurd (hc₁_bij (h2.trans hc₁_x1.symm)) h12.symm
            · exact absurd (hc₁_bij (h2.trans hc1_w1.symm)) h2w1
            · exact absurd (hc₁_bij (h2.trans h.symm)) h2w2
          have := hd_step x₂ w₂ c₁; rw [hc1_x2, h] at this; omega
      · -- c2(x1) = x2, c2(x2) = w2, c2(w1) = w1 => c2(w2) = x1!
        have hc2_w2 : M.step w₂ c₂ = x₁ := by
          rcases hcov (M.step w₂ c₂) with h | h | h | h
          · exact h
          · exact absurd (hc₂_bij (h.trans hc2_x1.symm)) h1w2.symm
          · exact absurd (hc₂_bij (h.trans hc2_w1.symm)) hw12.symm
          · exact absurd (hc₂_bij (h.trans hc₂_x2.symm)) h2w2.symm
        have hd_x1w2 : d x₁ w₂ ≤ 2 := by
          have := hd_step x₁ w₂ c₂; rw [hc2_x1, hc2_w2, hd_symm x₂ x₁, hd_x12] at this; exact this
        have := hd_step x₂ w₂ c₂; rw [hc₂_x2, hc2_w2, hd_symm w₂ x₁] at this; omega
    -- By strong connectivity (hconn w1 x1), some letter b has M.step w1 b != w1!
    have hex_move : ∃ b : α, M.step w₁ b ≠ w₁ := by
      by_contra h
      push_neg at h
      obtain ⟨w, hw⟩ := hconn w₁ x₁
      have hfix : ∀ t : List α, M.evalFrom w₁ t = w₁ := by
        intro t
        induction t with
        | nil => rfl
        | cons b t ih => rw [DFA.evalFrom_cons, h b, ih]
      exact h1w1.symm ((hfix w).symm.trans hw)
    obtain ⟨b, hb_move⟩ := hex_move
    have hb_nonbij : ¬ Function.Injective (fun q => M.step q b) :=
      fun hbij => hb_move (hbij_fix_w1 b hbij)
    -- Apply [a, c1, c2, b] (length 4)! Its image is {b(x1), b(w1)}!
    have hmem_b : ∀ q : σ, M.evalFrom q [a, c₁, c₂, b] = M.step x₁ b ∨
        M.evalFrom q [a, c₁, c₂, b] = M.step w₁ b := by
      intro q
      simp only [DFA.evalFrom_cons, DFA.evalFrom_nil]
      have h1 : M.step q a ≠ x₁ := hnonbij_x1_not a q ha_nonbij
      have h2 : M.step (M.step q a) c₁ ≠ x₂ := fun h => h1 (hc₁_bij (h.trans hc₁_x1.symm))
      have h3 : M.step (M.step (M.step q a) c₁) c₂ ≠ w₂ := fun h => h2 (hc₂_bij (h.trans hc₂_x2.symm))
      rcases hcov (M.step (M.step (M.step q a) c₁) c₂) with h | h | h | h
      · left; rw [h]
      · left; rw [h, ← hnonbij_eq b hb_nonbij]
      · right; rw [h]
      · exact absurd h h3
    -- Since Im(b) = {x2, w1, w2} and b(w1) != w1, either b(w2) = w1 or b(x1) = w1!
    have hb_w1_in : w₁ ∈ Finset.univ.image (fun s => M.step s b) := by
      rw [hnonbij_img b hb_nonbij]
      exact Finset.mem_erase.mpr ⟨h1w1.symm, Finset.mem_univ _⟩
    obtain ⟨s0, _, hs0⟩ := Finset.mem_image.mp hb_w1_in
    have hb_cases : M.step w₂ b = w₁ ∨ M.step x₁ b = w₁ := by
      rcases hcov s0 with rfl | rfl | rfl | rfl
      · exact Or.inr hs0
      · exact Or.inr ((hnonbij_eq b hb_nonbij).trans hs0)
      · exact absurd hs0 hb_move
      · exact Or.inl hs0
    rcases hb_cases with hbw2 | hbx1
    · -- b(w2) = w1 => {b(x1), b(w1)} = {x2, w2}, which has d <= 3!
      have hbx1_ne : M.step x₁ b ≠ x₁ := hnonbij_x1_not b x₁ hb_nonbij
      have hbw1_ne : M.step w₁ b ≠ x₁ := hnonbij_x1_not b w₁ hb_nonbij
      have hbx1_new1 : M.step x₁ b ≠ w₁ := fun h =>
        h2w2 (hnonbij_inj_on b x₂ w₂ hb_nonbij h12.symm h1w2.symm
          ((hnonbij_eq b hb_nonbij).symm.trans (h.trans hbw2.symm)))
      have hd_bT1 : d (M.step x₁ b) (M.step w₁ b) ≤ 3 := by
        rcases hcov (M.step x₁ b) with h1 | h1 | h1 | h1
        · exact absurd h1 hbx1_ne
        · rcases hcov (M.step w₁ b) with h2 | h2 | h2 | h2
          · exact absurd h2 hbw1_ne
          · rw [h1, h2]; have := hd_le x₂ x₂ [] rfl; simp at this; omega
          · exact absurd h2 hb_move
          · rw [h1, h2]; exact hd_x2w2
        · exact absurd h1 hbx1_new1
        · rcases hcov (M.step w₁ b) with h2 | h2 | h2 | h2
          · exact absurd h2 hbw1_ne
          · rw [h1, h2, hd_symm]; exact hd_x2w2
          · exact absurd h2 hb_move
          · rw [h1, h2]; have := hd_le w₂ w₂ [] rfl; simp at this; omega
      exact hsync_pair [a, c₁, c₂, b] (M.step x₁ b) (M.step w₁ b) hmem_b (by simp; omega)
    · -- b(x1) = w1 => {b(w1), b(w2)} = {x2, w2} => d(w1, w2) <= 4 AND d(w1, x2) <= 5!
      have hd_w1w2 : d w₁ w₂ ≤ 4 := by
        have hst := hd_step w₁ w₂ b
        have hbw1_ne1 : M.step w₁ b ≠ x₁ := hnonbij_x1_not b w₁ hb_nonbij
        have hbw2_ne1 : M.step w₂ b ≠ x₁ := hnonbij_x1_not b w₂ hb_nonbij
        have hbw2_new1 : M.step w₂ b ≠ w₁ := fun h =>
          h2w2 (hnonbij_inj_on b x₂ w₂ hb_nonbij h12.symm h1w2.symm
            ((hnonbij_eq b hb_nonbij).symm.trans (hbx1.trans h.symm)))
        rcases hcov (M.step w₁ b) with h1 | h1 | h1 | h1
        · exact absurd h1 hbw1_ne1
        · rcases hcov (M.step w₂ b) with h2 | h2 | h2 | h2
          · exact absurd h2 hbw2_ne1
          · rw [h1, h2] at hst; have := hd_le x₂ x₂ [] rfl; simp at this; omega
          · exact absurd h2 hbw2_new1
          · rw [h1, h2] at hst; omega
        · exact absurd h1 hb_move
        · rcases hcov (M.step w₂ b) with h2 | h2 | h2 | h2
          · exact absurd h2 hbw2_ne1
          · rw [h1, h2, hd_symm w₂ x₂] at hst; omega
          · exact absurd h2 hbw2_new1
          · rw [h1, h2] at hst; have := hd_le w₂ w₂ [] rfl; simp at this; omega
      have hd_w1x2 : d w₁ x₂ ≤ 5 := by
        have hst := hd_step w₁ x₂ c₂
        rw [hbij_fix_w1 c₂ hc₂_bij, hc₂_x2] at hst
        omega
      have hd_bT1 : d (M.step x₁ b) (M.step w₁ b) ≤ 5 := by
        rw [hbx1]
        have hbw1_ne1 : M.step w₁ b ≠ x₁ := hnonbij_x1_not b w₁ hb_nonbij
        rcases hcov (M.step w₁ b) with h2 | h2 | h2 | h2
        · exact absurd h2 hbw1_ne1
        · rw [h2]; exact hd_w1x2
        · exact absurd h2 hb_move
        · rw [h2]; omega
      exact hsync_pair [a, c₁, c₂, b] (M.step x₁ b) (M.step w₁ b) hmem_b (by simp; omega)

lemma cerny_eq_four_of_pair_eq_six {α σ : Type*} [DecidableEq σ] [Fintype σ] (M : DFA α σ)
    (hcard : Fintype.card σ = 4) (hsync : M.IsSynchronizing)
    (hconn : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (hno2 : ¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y)
    (x₀ y₀ : σ) (h6 : ∀ v : List α, M.evalFrom x₀ v = M.evalFrom y₀ v → 6 ≤ v.length) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 9 := by
  classical
  obtain ⟨a₀, u₀, v₀, hu₀v₀, hstep₀⟩ := exists_non_inj_letter M (by omega) hsync
  have hd_ex : ∀ x y : σ, ∃ k, ∃ v : List α, v.length = k ∧ M.evalFrom x v = M.evalFrom y v := by
    intro x y
    obtain ⟨v, hv, _⟩ := pair_merge_le_six M hcard hsync a₀ u₀ v₀ hu₀v₀ hstep₀ x y
    exact ⟨v.length, v, rfl, hv⟩
  let d (x y : σ) : ℕ := Nat.find (hd_ex x y)
  have hd_spec : ∀ x y, ∃ v : List α, v.length = d x y ∧ M.evalFrom x v = M.evalFrom y v :=
    fun x y => Nat.find_spec (hd_ex x y)
  have hd_le : ∀ x y (v : List α), M.evalFrom x v = M.evalFrom y v → d x y ≤ v.length :=
    fun x y v hv => Nat.find_min' (hd_ex x y) ⟨v, rfl, hv⟩
  have hd_le6 : ∀ x y, d x y ≤ 6 := by
    intro x y
    obtain ⟨v, hv, hlen⟩ := pair_merge_le_six M hcard hsync a₀ u₀ v₀ hu₀v₀ hstep₀ x y
    exact (hd_le x y v hv).trans hlen
  have hd_x0y0 : d x₀ y₀ = 6 := by
    apply le_antisymm (hd_le6 x₀ y₀)
    obtain ⟨v, hv, heq⟩ := hd_spec x₀ y₀
    rw [← hv]; exact h6 v heq
  have hx0y0 : x₀ ≠ y₀ := by
    intro h; subst h
    have := hd_le x₀ x₀ [] rfl; simp at this; omega
  obtain ⟨wstar, hwstar_len, hwstar_eq⟩ := hd_spec x₀ y₀
  rw [hd_x0y0] at hwstar_len
  let p (i : ℕ) : Finset σ := {M.evalFrom x₀ (wstar.take i), M.evalFrom y₀ (wstar.take i)}
  have hp_d : ∀ i < 6, d (M.evalFrom x₀ (wstar.take i)) (M.evalFrom y₀ (wstar.take i)) = 6 - i := by
    intro i hi
    apply le_antisymm
    · have heq : M.evalFrom (M.evalFrom x₀ (wstar.take i)) (wstar.drop i) =
          M.evalFrom (M.evalFrom y₀ (wstar.take i)) (wstar.drop i) := by
        rw [← DFA.evalFrom_of_append, ← DFA.evalFrom_of_append, List.take_append_drop]
        exact hwstar_eq
      have := hd_le _ _ (wstar.drop i) heq
      simp only [List.length_drop, hwstar_len] at this
      exact this
    · obtain ⟨u, hu_len, hu_eq⟩ := hd_spec (M.evalFrom x₀ (wstar.take i)) (M.evalFrom y₀ (wstar.take i))
      have hm : M.evalFrom x₀ (wstar.take i ++ u) = M.evalFrom y₀ (wstar.take i ++ u) := by
        simp only [DFA.evalFrom_of_append]; exact hu_eq
      have := hd_le x₀ y₀ _ hm
      simp only [List.length_append, List.length_take, hwstar_len, Nat.min_eq_left hi.le, hu_len,
        hd_x0y0] at this
      omega
  have hp_ne : ∀ i < 6, M.evalFrom x₀ (wstar.take i) ≠ M.evalFrom y₀ (wstar.take i) := by
    intro i hi heq
    have hd0 : d (M.evalFrom x₀ (wstar.take i)) (M.evalFrom y₀ (wstar.take i)) = 0 := by
      rw [heq]; have := hd_le (M.evalFrom y₀ (wstar.take i)) (M.evalFrom y₀ (wstar.take i)) [] rfl
      simp at this; exact this
    have := hp_d i hi
    omega
  have hd_symm : ∀ x y, d x y = d y x := by
    intro x y
    apply le_antisymm
    · obtain ⟨v, hv, heq⟩ := hd_spec y x; exact (hd_le x y v heq.symm).trans (le_of_eq hv)
    · obtain ⟨v, hv, heq⟩ := hd_spec x y; exact (hd_le y x v heq.symm).trans (le_of_eq hv)
  have hp_inj : Set.InjOn p ↑(Finset.range 6) := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hxi : M.evalFrom x₀ (wstar.take i) ∈ p j := by rw [← heq]; simp [p]
    have hyi : M.evalFrom y₀ (wstar.take i) ∈ p j := by rw [← heq]; simp [p]
    simp only [p, Finset.mem_insert, Finset.mem_singleton] at hxi hyi
    have hdi := hp_d i hi'
    have hdj := hp_d j hj'
    rcases hxi with h1 | h1 <;> rcases hyi with h2 | h2
    · exact absurd (h1.trans h2.symm) (hp_ne i hi')
    · rw [h1, h2] at hdi; omega
    · rw [h1, h2, hd_symm] at hdi; omega
    · exact absurd (h1.trans h2.symm) (hp_ne i hi')
  have hp_mem : ∀ i ∈ Finset.range 6, p i ∈ Finset.univ.powersetCard 2 := by
    intro i hi
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (hp_ne i (Finset.mem_range.mp hi))⟩
  have hp_img : (Finset.range 6).image p = Finset.univ.powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact hp_mem i hi
    · rw [Finset.card_image_of_injOn hp_inj, Finset.card_range, Finset.card_powersetCard,
        Finset.card_univ, hcard]
      rfl
  have hd_uniq : ∀ x y x' y', x ≠ y → x' ≠ y' → d x y = d x' y' → ({x, y} : Finset σ) = {x', y'} := by
    intro x y x' y' hxy hx'y' hdeq
    have h1 : ({x, y} : Finset σ) ∈ (Finset.range 6).image p := by
      rw [hp_img, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
    have h2 : ({x', y'} : Finset σ) ∈ (Finset.range 6).image p := by
      rw [hp_img, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, Finset.card_pair hx'y'⟩
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, hpj⟩ := Finset.mem_image.mp h2
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hdi : d x y = 6 - i := by
      have hx : x ∈ p i := by rw [hpi]; simp
      have hy : y ∈ p i := by rw [hpi]; simp
      simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hp_d i hi'
      · rw [hd_symm]; exact hp_d i hi'
      · exact absurd rfl hxy
    have hdj : d x' y' = 6 - j := by
      have hx : x' ∈ p j := by rw [hpj]; simp
      have hy : y' ∈ p j := by rw [hpj]; simp
      simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hx'y'
      · exact hp_d j hj'
      · rw [hd_symm]; exact hp_d j hj'
      · exact absurd rfl hx'y'
    have hij : i = j := by omega
    rw [← hpi, ← hpj, hij]
  -- If ANY word of length <= 3 has image size <= 2, we are done (3 + 6 = 9)!
  by_cases hfast3 : ∃ w₁ : List α, w₁.length ≤ 3 ∧
      (Finset.univ.image (fun q => M.evalFrom q w₁)).card ≤ 2
  · obtain ⟨w₁, hlen₁, himg₁⟩ := hfast3
    obtain ⟨w, hw, hlen⟩ := sync_of_image_le_two M (by omega) w₁ 6 himg₁
      (fun x y _ _ => by obtain ⟨v, hv, heq⟩ := hd_spec x y; exact ⟨v, heq, hv.symm ▸ hd_le6 x y⟩)
    exact ⟨w, hw, by omega⟩
  push_neg at hfast3
  -- Let {u1, v1} = p 5 be the unique pair with d = 1!
  let u1 := M.evalFrom x₀ (wstar.take 5)
  let v1 := M.evalFrom y₀ (wstar.take 5)
  have hu1v1 : u1 ≠ v1 := hp_ne 5 (by omega)
  have hd_u1v1 : d u1 v1 = 1 := hp_d 5 (by omega)
  have hker_uv : ∀ (b : α) (u v : σ), u ≠ v → M.step u b = M.step v b →
      ({u, v} : Finset σ) = {u1, v1} := by
    intro b u v huv hstep
    have hd1 : d u v = 1 := by
      have hle1 : d u v ≤ 1 := by simpa using hd_le u v [b] (by simpa using hstep)
      apply le_antisymm hle1
      obtain ⟨t, ht, heq⟩ := hd_spec u v
      cases t with
      | nil => exact absurd (by simpa using heq) huv
      | cons _ _ => simp only [List.length_cons] at ht; omega
    exact hd_uniq u v u1 v1 huv hu1v1 (hd1.trans hd_u1v1.symm)
  -- Helper: every non-bijective letter has image size 3 and image is univ.erase u1 or univ.erase v1
  have hnb_img_uv : ∀ b : α, ¬ Function.Injective (fun q => M.step q b) →
      Finset.univ.image (fun q => M.step q b) = Finset.univ.erase u1 ∨
      Finset.univ.image (fun q => M.step q b) = Finset.univ.erase v1 := by
    intro b hb
    have hnb_pair : M.step u1 b = M.step v1 b := by
      unfold Function.Injective at hb; push Not at hb
      obtain ⟨u, v, huv, hne⟩ := hb
      have hp := hker_uv b u v hne huv
      have hu : u1 ∈ ({u, v} : Finset σ) := by rw [hp]; simp
      have hv : v1 ∈ ({u, v} : Finset σ) := by rw [hp]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) hu1v1
      · rw [hu, hv]; exact huv
      · rw [hu, hv]; exact huv.symm
      · exact absurd (hu.trans hv.symm) hu1v1
    have hcard3 : (Finset.univ.image (fun q => M.step q b)).card = 3 := by
      have hle : (Finset.univ.image (fun q => M.step q b)).card ≤ 3 := by
        have hsub : Finset.univ.image (fun q => M.step q b) ⊆
            (Finset.univ.erase v1).image (fun q => M.step q b) := by
          intro y hy
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases hqv : q = v1
          · subst hqv
            exact Finset.mem_image.mpr ⟨u1, Finset.mem_erase.mpr ⟨hu1v1, Finset.mem_univ _⟩, hnb_pair⟩
          · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ _⟩, rfl⟩
        have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at hc
        exact hc
      have hgt : ¬ (Finset.univ.image (fun q => M.step q b)).card ≤ 2 :=
        fun h2 => hno2 ⟨b, card_image_le_two_imp M (by omega) b h2⟩
      omega
    -- Cannot contain both u1 and v1 (else [b, b] has length 2 and image size <= 2)!
    have hnotboth : ¬ (u1 ∈ Finset.univ.image (fun q => M.step q b) ∧
        v1 ∈ Finset.univ.image (fun q => M.step q b)) := by
      rintro ⟨hu, hv⟩
      have himg2 : (Finset.univ.image (fun q => M.evalFrom q [b, b])).card ≤ 2 := by
        have heq1 : Finset.univ.image (fun q => M.evalFrom q [b, b]) =
            (Finset.univ.image (fun q => M.step q b)).image (fun q => M.step q b) := by
          ext y; simp [DFA.evalFrom_cons]
        rw [heq1]
        have hsub : (Finset.univ.image (fun q => M.step q b)).image (fun q => M.step q b) ⊆
            ((Finset.univ.image (fun q => M.step q b)).erase v1).image (fun q => M.step q b) := by
          intro y hy
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
          by_cases hqv : q = v1
          · subst hqv
            exact Finset.mem_image.mpr ⟨u1, Finset.mem_erase.mpr ⟨hu1v1, hu⟩, hnb_pair⟩
          · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqv, hq⟩, rfl⟩
        have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hv, hcard3] at hc
        exact hc
      have := hfast3 [b, b] (by simp)
      omega
    by_cases hu : u1 ∈ Finset.univ.image (fun q => M.step q b)
    · right
      have hv : v1 ∉ Finset.univ.image (fun q => M.step q b) := fun hv => hnotboth ⟨hu, hv⟩
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hq), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, hcard3]
    · left
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; exact Finset.mem_erase.mpr ⟨fun h => hu (h ▸ hq), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, hcard3]
  -- Pick non-bijective letter a₀; orient (x₁, x₂) so that Im(a₀) = univ.erase x₁!
  have ha₀_nb : ¬ Function.Injective (fun q => M.step q a₀) := by
    intro hinj; exact hu₀v₀ (hinj hstep₀)
  -- Helper parameterized by (x₁, x₂) with Im(a₀) = univ.erase x₁:
  have hmain_oriented : ∀ (x₁ x₂ : σ), x₁ ≠ x₂ → ({x₁, x₂} : Finset σ) = {u1, v1} →
      Finset.univ.image (fun q => M.step q a₀) = Finset.univ.erase x₁ →
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 9 := by
    intro x₁ x₂ h12 hpair12 ha0_img
    have hker12 : ∀ (b : α) (u v : σ), u ≠ v → M.step u b = M.step v b →
        ({u, v} : Finset σ) = {x₁, x₂} := fun b u v huv h => (hker_uv b u v huv h).trans hpair12.symm
    have hd_x12 : d x₁ x₂ = 1 := by
      have h1 : x₁ ∈ ({u1, v1} : Finset σ) := by rw [← hpair12]; simp
      have h2 : x₂ ∈ ({u1, v1} : Finset σ) := by rw [← hpair12]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl h12
      · exact hd_u1v1
      · rw [hd_symm]; exact hd_u1v1
      · exact absurd rfl h12
    have ha0_eq : M.step x₁ a₀ = M.step x₂ a₀ := by
      have hp := hker12 a₀ u₀ v₀ hu₀v₀ hstep₀
      have h1 : x₁ ∈ ({u₀, v₀} : Finset σ) := by rw [hp]; simp
      have h2 : x₂ ∈ ({u₀, v₀} : Finset σ) := by rw [hp]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl h12
      · exact hstep₀
      · exact hstep₀.symm
      · exact absurd rfl h12
    -- Shrink S₁ = univ.erase x₁ in <= 3 steps!
    have hS1_card : (Finset.univ.erase x₁).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    obtain ⟨v, hv_sh, hv_len⟩ :=
      shrink_three_le_three M hcard hsync a₀ x₁ x₂ h12 ha0_eq (Finset.univ.erase x₁) hS1_card
    have ha0v_img : (Finset.univ.image (fun q => M.evalFrom q (a₀ :: v))).card ≤ 2 := by
      have heq : Finset.univ.image (fun q => M.evalFrom q (a₀ :: v)) =
          (Finset.univ.erase x₁).image (fun q => M.evalFrom q v) := by
        rw [← ha0_img]
        ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
        constructor
        · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
      rw [heq]; exact hv_sh
    have hv_len_eq3 : v.length = 3 := by
      have hge := hfast3 (a₀ :: v)
      by_contra hne3
      have hle3 : (a₀ :: v).length ≤ 3 := by simp only [List.length_cons]; omega
      have := hge hle3
      omega
    rcases v with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hv_len_eq3
    · simp at hv_len_eq3
    · simp at hv_len_eq3
    · -- v = [c₁, c₂, c₃]!
      -- Name the other two states w₁, w₂:
      have hrem_card : ((Finset.univ.erase x₁).erase x₂).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩), hS1_card]
      obtain ⟨w₁', w₂', hw12', hrem⟩ := Finset.card_eq_two.mp hrem_card
      have hw1'_mem : w₁' ∈ (Finset.univ.erase x₁).erase x₂ := by rw [hrem]; simp
      have hw2'_mem : w₂' ∈ (Finset.univ.erase x₁).erase x₂ := by rw [hrem]; simp
      have h1w1' : x₁ ≠ w₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1'_mem).2).1.symm
      have h2w1' : x₂ ≠ w₁' := (Finset.mem_erase.mp hw1'_mem).1.symm
      have h1w2' : x₁ ≠ w₂' := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2'_mem).2).1.symm
      have h2w2' : x₂ ≠ w₂' := (Finset.mem_erase.mp hw2'_mem).1.symm
      have hcov' : ∀ q : σ, q = x₁ ∨ q = x₂ ∨ q = w₁' ∨ q = w₂' := by
        intro q
        by_cases hq1 : q = x₁
        · exact Or.inl hq1
        by_cases hq2 : q = x₂
        · exact Or.inr (Or.inl hq2)
        have hmem : q ∈ ({w₁', w₂'} : Finset σ) := by
          rw [← hrem]
          exact Finset.mem_erase.mpr ⟨hq2, Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ _⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact Or.inr (Or.inr hmem)
      -- First: every bijection b has b(x1) in {x1, x2} (else [a0, b, a0] shrinks in 3 steps!)
      have hbij_x1 : ∀ b : α, Function.Injective (fun q => M.step q b) →
          M.step x₁ b = x₁ ∨ M.step x₁ b = x₂ := by
        intro b hb
        by_contra hnot
        push_neg at hnot
        have himg2 : (Finset.univ.image (fun q => M.evalFrom q [a₀, b, a₀])).card ≤ 2 := by
          have heq1 : Finset.univ.image (fun q => M.evalFrom q [a₀, b, a₀]) =
              (Finset.univ.erase (M.step x₁ b)).image (fun q => M.step q a₀) := by
            rw [← image_erase_of_bij (fun q => M.step q b) hb x₁, ← ha0_img]
            ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
            constructor
            · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
          rw [heq1]
          have hsub : (Finset.univ.erase (M.step x₁ b)).image (fun q => M.step q a₀) ⊆
              ((Finset.univ.erase (M.step x₁ b)).erase x₂).image (fun q => M.step q a₀) := by
            intro y hy
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
            by_cases hq2 : q = x₂
            · subst hq2
              exact Finset.mem_image.mpr ⟨x₁, Finset.mem_erase.mpr ⟨h12,
                Finset.mem_erase.mpr ⟨hnot.1.symm, Finset.mem_univ _⟩⟩, ha0_eq⟩
            · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hq2, hq⟩, rfl⟩
          have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hnot.2.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at hc
          exact hc
        have := hfast3 [a₀, b, a₀] (by simp)
        omega
      -- Second: c₁ must be bijective with c₁(x₁) = x₂!
      -- Why? If c₁ were non-bijective, Im(c₁) in {univ.erase x1, univ.erase x2}:
      --   if Im(c₁) = univ.erase x1, then S₁.image c₁ ⊆ univ.erase x1, so [a₀, c₂, c₃] shrinks in 3 steps!
      --   if Im(c₁) = univ.erase x2, then [c₁, c₂, c₃] shrinks in 3 steps!
      have hc₁_bij : Function.Injective (fun q => M.step q c₁) := by
        by_contra hnb
        have hnb_img : Finset.univ.image (fun q => M.step q c₁) = Finset.univ.erase x₁ ∨
            Finset.univ.image (fun q => M.step q c₁) = Finset.univ.erase x₂ := by
          rcases hnb_img_uv c₁ hnb with h | h
          · have h1 : u1 ∈ ({x₁, x₂} : Finset σ) := by rw [hpair12]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl; exact Or.inl h; exact Or.inr h
          · have h2 : v1 ∈ ({x₁, x₂} : Finset σ) := by rw [hpair12]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl; exact Or.inl h; exact Or.inr h
        -- Either way, S₁.image c₁ ⊆ Finset.univ.image c₁, and if Im(c₁) = S₁ then
        -- (univ.image [a₀, c₂, c₃]).card = (S₁.image [c₂, c₃]).card: wait, S₁.image c₁ = S₁ since |S₁.image c₁| = 3!
        have hS1c1_card3 : ((Finset.univ.erase x₁).image (fun q => M.step q c₁)).card = 3 := by
          have hle : ((Finset.univ.erase x₁).image (fun q => M.step q c₁)).card ≤ 3 :=
            Finset.card_image_le.trans (le_of_eq hS1_card)
          have hgt : ¬ ((Finset.univ.erase x₁).image (fun q => M.step q c₁)).card ≤ 2 := by
            intro h2
            have himg2 : (Finset.univ.image (fun q => M.evalFrom q [a₀, c₁])).card ≤ 2 := by
              have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁]) =
                  (Finset.univ.erase x₁).image (fun q => M.step q c₁) := by
                rw [← ha0_img]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
                constructor
                · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
              rw [heq]; exact h2
            have := hfast3 [a₀, c₁] (by simp); omega
          omega
        have hS1c1_eq : (Finset.univ.erase x₁).image (fun q => M.step q c₁) =
            Finset.univ.image (fun q => M.step q c₁) := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.image_subset_image (Finset.subset_univ _)
          · rcases hnb_img with h | h <;> rw [h, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcard, hS1c1_card3]
        -- Then [c₁, c₂, c₃] has the exact same image as [a₀, c₁, c₂, c₃], length 3!
        have himg3 : (Finset.univ.image (fun q => M.evalFrom q [c₁, c₂, c₃])).card ≤ 2 := by
          have heq : Finset.univ.image (fun q => M.evalFrom q [c₁, c₂, c₃]) =
              Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) := by
            have h1 : Finset.univ.image (fun q => M.evalFrom q [c₁, c₂, c₃]) =
                (Finset.univ.image (fun q => M.step q c₁)).image (fun q => M.evalFrom q [c₂, c₃]) := by
              ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            have h2 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
                ((Finset.univ.erase x₁).image (fun q => M.step q c₁)).image
                  (fun q => M.evalFrom q [c₂, c₃]) := by
              rw [← ha0_img]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            rw [h1, h2, hS1c1_eq]
          rw [heq]; exact ha0v_img
        have := hfast3 [c₁, c₂, c₃] (by simp)
        omega
      have hc₁_x1 : M.step x₁ c₁ = x₂ := by
        rcases hbij_x1 c₁ hc₁_bij with h | h
        · exfalso
          -- If c₁(x₁) = x₁, then S₁.image c₁ = S₁, so [a₀, c₂, c₃] has the same image as [a₀, c₁, c₂, c₃]!
          have hS1_fix : (Finset.univ.erase x₁).image (fun q => M.step q c₁) = Finset.univ.erase x₁ := by
            rw [image_erase_of_bij _ hc₁_bij, h]
          have himg3 : (Finset.univ.image (fun q => M.evalFrom q [a₀, c₂, c₃])).card ≤ 2 := by
            have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₂, c₃]) =
                Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) := by
              have h1 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₂, c₃]) =
                  (Finset.univ.erase x₁).image (fun q => M.evalFrom q [c₂, c₃]) := by
                rw [← ha0_img]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
                constructor
                · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
              have h2 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
                  ((Finset.univ.erase x₁).image (fun q => M.step q c₁)).image
                    (fun q => M.evalFrom q [c₂, c₃]) := by
                rw [← ha0_img]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
                constructor
                · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
              rw [h1, h2, hS1_fix]
            rw [heq]; exact ha0v_img
          have := hfast3 [a₀, c₂, c₃] (by simp)
          omega
        · exact h
      -- Now EVERY non-bijective letter b has Im(b) = univ.erase x₁!
      -- (Because if Im(b) = univ.erase x₂, then [b, c₂, c₃] has the same image as [a₀, c₁, c₂, c₃], length 3!)
      have hnonbij_img : ∀ b : α, ¬ Function.Injective (fun q => M.step q b) →
          Finset.univ.image (fun q => M.step q b) = Finset.univ.erase x₁ := by
        intro b hb
        have hnb_img : Finset.univ.image (fun q => M.step q b) = Finset.univ.erase x₁ ∨
            Finset.univ.image (fun q => M.step q b) = Finset.univ.erase x₂ := by
          rcases hnb_img_uv b hb with h | h
          · have h1 : u1 ∈ ({x₁, x₂} : Finset σ) := by rw [hpair12]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl; exact Or.inl h; exact Or.inr h
          · have h2 : v1 ∈ ({x₁, x₂} : Finset σ) := by rw [hpair12]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl; exact Or.inl h; exact Or.inr h
        rcases hnb_img with h | h
        · exact h
        · exfalso
          have himg3 : (Finset.univ.image (fun q => M.evalFrom q [b, c₂, c₃])).card ≤ 2 := by
            have heq : Finset.univ.image (fun q => M.evalFrom q [b, c₂, c₃]) =
                Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) := by
              have h1 : Finset.univ.image (fun q => M.evalFrom q [b, c₂, c₃]) =
                  (Finset.univ.erase x₂).image (fun q => M.evalFrom q [c₂, c₃]) := by
                rw [← h]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
                constructor
                · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
              have h2 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
                  (Finset.univ.erase x₂).image (fun q => M.evalFrom q [c₂, c₃]) := by
                rw [← hc₁_x1, ← image_erase_of_bij _ hc₁_bij x₁, ← ha0_img]
                ext y; simp only [Finset.mem_image, DFA.evalFrom_cons]
                constructor
                · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
              rw [h1, h2]
            rw [heq]; exact ha0v_img
          have := hfast3 [b, c₂, c₃] (by simp)
          omega
      -- Next: c₂ must be bijective, and c₂(x₂) in {w₁', w₂'}!
      have hc₂_bij : Function.Injective (fun q => M.step q c₂) := by
        by_contra hnb
        -- If c₂ is non-bijective, Im(c₂) = univ.erase x₁, so [c₂, c₃] has image size <= 2!
        -- Wait: (univ.erase x₂).image c₂ ⊆ univ.image c₂ = univ.erase x₁, and has card 3, so equals univ.erase x₁!
        -- Thus [a₀, c₃] has the same image as [a₀, c₁, c₂, c₃], length 2!
        have hcard3 : ((Finset.univ.erase x₂).image (fun q => M.step q c₂)).card = 3 := by
          have hle : ((Finset.univ.erase x₂).image (fun q => M.step q c₂)).card ≤ 3 := by
            have := Finset.card_image_le (s := Finset.univ.erase x₂) (f := fun q => M.step q c₂)
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at this
            exact this
          have hgt : ¬ ((Finset.univ.erase x₂).image (fun q => M.step q c₂)).card ≤ 2 := by
            intro h2
            have himg3 : (Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂])).card ≤ 2 := by
              have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂]) =
                  (Finset.univ.erase x₂).image (fun q => M.step q c₂) := by
                rw [← hc₁_x1, ← image_erase_of_bij _ hc₁_bij x₁, ← ha0_img]
                ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
                constructor
                · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
              rw [heq]; exact h2
            have := hfast3 [a₀, c₁, c₂] (by simp); omega
          omega
        have heq_img : (Finset.univ.erase x₂).image (fun q => M.step q c₂) = Finset.univ.erase x₁ := by
          apply Finset.eq_of_subset_of_card_le
          · rw [← hnonbij_img c₂ hnb]; exact Finset.image_subset_image (Finset.subset_univ _)
          · rw [hS1_card, hcard3]
        have himg2 : (Finset.univ.image (fun q => M.evalFrom q [a₀, c₃])).card ≤ 2 := by
          have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₃]) =
              Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) := by
            have h1 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₃]) =
                (Finset.univ.erase x₁).image (fun q => M.step q c₃) := by
              rw [← ha0_img]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            have h2 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
                ((Finset.univ.erase x₂).image (fun q => M.step q c₂)).image (fun q => M.step q c₃) := by
              rw [← hc₁_x1, ← image_erase_of_bij _ hc₁_bij x₁, ← ha0_img]
              ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            rw [h1, h2, heq_img]
          rw [heq]; exact ha0v_img
        have := hfast3 [a₀, c₃] (by simp)
        omega
      -- Next: c₃ must be non-bijective (since image shrinks from 3 to <= 2)!
      have hc₃_nonbij : ¬ Function.Injective (fun q => M.step q c₃) := by
        intro hbij
        have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
            Finset.univ.erase (M.step (M.step x₂ c₂) c₃) := by
          rw [← image_erase_of_bij _ hbij, ← image_erase_of_bij _ hc₂_bij,
            ← hc₁_x1, ← image_erase_of_bij _ hc₁_bij, ← ha0_img]
          ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
          constructor
          · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at ha0v_img
        omega
      -- And c₂(x₂) cannot be x₁ or x₂ (since c₃ shrinks univ.erase (c₂ x₂) to <= 2, it must contain {x₁, x₂})!
      have hc₂_x2_ne1 : M.step x₂ c₂ ≠ x₁ := by
        intro h
        -- Then image after [a0, c1, c2] is univ.erase x1, so [a0, c3] has image <= 2!
        have himg2 : (Finset.univ.image (fun q => M.evalFrom q [a₀, c₃])).card ≤ 2 := by
          have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₃]) =
              Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) := by
            have h1 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₃]) =
                (Finset.univ.erase x₁).image (fun q => M.step q c₃) := by
              rw [← ha0_img]; ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            have h2 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
                (Finset.univ.erase x₁).image (fun q => M.step q c₃) := by
              rw [← h, ← image_erase_of_bij _ hc₂_bij, ← hc₁_x1, ← image_erase_of_bij _ hc₁_bij,
                ← ha0_img]
              ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            rw [h1, h2]
          rw [heq]; exact ha0v_img
        have := hfast3 [a₀, c₃] (by simp)
        omega
      have hc₂_x2_ne2 : M.step x₂ c₂ ≠ x₂ := by
        intro h
        have himg3 : (Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₃])).card ≤ 2 := by
          have heq : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₃]) =
              Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) := by
            have h1 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₃]) =
                (Finset.univ.erase x₂).image (fun q => M.step q c₃) := by
              rw [← hc₁_x1, ← image_erase_of_bij _ hc₁_bij, ← ha0_img]
              ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            have h2 : Finset.univ.image (fun q => M.evalFrom q [a₀, c₁, c₂, c₃]) =
                (Finset.univ.erase x₂).image (fun q => M.step q c₃) := by
              rw [← h, ← image_erase_of_bij _ hc₂_bij, ← hc₁_x1, ← image_erase_of_bij _ hc₁_bij,
                ← ha0_img]
              ext y; simp only [Finset.mem_image, DFA.evalFrom_cons, DFA.evalFrom_nil]
              constructor
              · rintro ⟨q, _, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨q, Finset.mem_univ _, rfl⟩
            rw [h1, h2]
          rw [heq]; exact ha0v_img
        have := hfast3 [a₀, c₁, c₃] (by simp)
        omega
      -- Helper parameterized by (w₁, w₂) with c₂(x₂) = w₂!
      have hfinish_w : ∀ (w₁ w₂ : σ),
          x₁ ≠ w₁ → x₁ ≠ w₂ → x₂ ≠ w₁ → x₂ ≠ w₂ → w₁ ≠ w₂ →
          (∀ q : σ, q = x₁ ∨ q = x₂ ∨ q = w₁ ∨ q = w₂) →
          M.step x₂ c₂ = w₂ →
          ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 9 := by
        intro w₁ w₂ h1w1 h1w2 h2w1 h2w2 hw12 hcov hc₂_x2
        have hc3_eq : M.step x₁ c₃ = M.step x₂ c₃ := by
          unfold Function.Injective at hc₃_nonbij; push_neg at hc₃_nonbij
          obtain ⟨u, v, huv, hne⟩ := hc₃_nonbij
          have hp := hker12 c₃ u v hne huv
          have h1 : x₁ ∈ ({u, v} : Finset σ) := by rw [hp]; simp
          have h2 : x₂ ∈ ({u, v} : Finset σ) := by rw [hp]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl h12
          · exact huv
          · exact huv.symm
          · exact absurd rfl h12
        -- Check d(c₃ x₁, c₃ w₁): if <= 5, [a₀, c₁, c₂, c₃] (length 4) + merge (<= 5) gives <= 9!
        by_cases hd5 : d (M.step x₁ c₃) (M.step w₁ c₃) ≤ 5
        · obtain ⟨u, hu_len, hu_eq⟩ := hd_spec (M.step x₁ c₃) (M.step w₁ c₃)
          refine ⟨[a₀, c₁, c₂, c₃] ++ u, ⟨M.evalFrom (M.step w₁ c₃) u, fun q => ?_⟩,
            by simp [hu_len]; omega⟩
          rw [DFA.evalFrom_of_append]
          have hmem : M.evalFrom q [a₀, c₁, c₂, c₃] = M.step x₁ c₃ ∨
              M.evalFrom q [a₀, c₁, c₂, c₃] = M.step w₁ c₃ := by
            simp only [DFA.evalFrom_cons, DFA.evalFrom_nil]
            have h1 : M.step q a₀ ≠ x₁ := by
              intro h
              have hm : M.step q a₀ ∈ Finset.univ.image (fun s => M.step s a₀) :=
                Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
              rw [ha0_img, h] at hm; exact (Finset.mem_erase.mp hm).1 rfl
            have h2 : M.step (M.step q a₀) c₁ ≠ x₂ := fun h => h1 (hc₁_bij (h.trans hc₁_x1.symm))
            have h3 : M.step (M.step (M.step q a₀) c₁) c₂ ≠ w₂ :=
              fun h => h2 (hc₂_bij (h.trans hc₂_x2.symm))
            rcases hcov (M.step (M.step (M.step q a₀) c₁) c₂) with h | h | h | h
            · left; rw [h]
            · left; rw [h, ← hc3_eq]
            · right; rw [h]
            · exact absurd h h3
          rcases hmem with h | h
          · rw [h, hu_eq]
          · rw [h]
        · -- d(c₃ x₁, c₃ w₁) = 6, so {c₃ x₁, c₃ w₁} = {x₀, y₀}!
          have hd6 : d (M.step x₁ c₃) (M.step w₁ c₃) = 6 := by
            have := hd_le6 (M.step x₁ c₃) (M.step w₁ c₃); omega
          have hc3_ne : M.step x₁ c₃ ≠ M.step w₁ c₃ := by
            intro h; rw [h] at hd6
            have := hd_le (M.step w₁ c₃) (M.step w₁ c₃) [] rfl; simp at this; omega
          have hc3_T1 : ({M.step x₁ c₃, M.step w₁ c₃} : Finset σ) = {x₀, y₀} :=
            hd_uniq _ _ x₀ y₀ hc3_ne hx0y0 (hd6.trans hd_x0y0.symm)
          have hq6_sub : x₀ ≠ x₁ ∧ y₀ ≠ x₁ := by
            have h1 : x₀ ∈ ({M.step x₁ c₃, M.step w₁ c₃} : Finset σ) := by rw [hc3_T1]; simp
            have h2 : y₀ ∈ ({M.step x₁ c₃, M.step w₁ c₃} : Finset σ) := by rw [hc3_T1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            have hn1 : M.step x₁ c₃ ≠ x₁ := by
              intro h
              have hm : M.step x₁ c₃ ∈ Finset.univ.image (fun s => M.step s c₃) :=
                Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩
              rw [hnonbij_img c₃ hc₃_nonbij, h] at hm; exact (Finset.mem_erase.mp hm).1 rfl
            have hn2 : M.step w₁ c₃ ≠ x₁ := by
              intro h
              have hm : M.step w₁ c₃ ∈ Finset.univ.image (fun s => M.step s c₃) :=
                Finset.mem_image.mpr ⟨w₁, Finset.mem_univ _, rfl⟩
              rw [hnonbij_img c₃ hc₃_nonbij, h] at hm; exact (Finset.mem_erase.mp hm).1 rfl
            exact ⟨by rcases h1 with rfl | rfl <;> assumption,
              by rcases h2 with rfl | rfl <;> assumption⟩
          exact cerny_eq_four_of_pair_eq_six_wlog M hcard hsync hconn hno2
            x₁ x₂ w₁ w₂ h12 h1w1 h1w2 h2w1 h2w2 hw12 hcov d hd_spec hd_le hd_le6 hd_uniq hd_x12
            x₀ y₀ hx0y0 hd_x0y0 hker12 hnonbij_img hbij_x1 a₀ c₁ c₂ c₃
            ha₀_nb hc₁_bij hc₁_x1 hc₂_bij hc₂_x2 hc₃_nonbij hq6_sub hc3_T1
      rcases hcov' (M.step x₂ c₂) with h | h | h | h
      · exact absurd h hc₂_x2_ne1
      · exact absurd h hc₂_x2_ne2
      · exact hfinish_w w₂' w₁' h1w2' h1w1' h2w2' h2w1' hw12'.symm
          (fun q => by
            rcases hcov' q with hq | hq | hq | hq
            · exact Or.inl hq
            · exact Or.inr (Or.inl hq)
            · exact Or.inr (Or.inr (Or.inr hq))
            · exact Or.inr (Or.inr (Or.inl hq))) h
      · exact hfinish_w w₁' w₂' h1w1' h1w2' h2w1' h2w2' hw12' hcov' h
    · simp at hv_len_eq3
  rcases hnb_img_uv a₀ ha₀_nb with h | h
  · exact hmain_oriented u1 v1 hu1v1 rfl h
  · exact hmain_oriented v1 u1 hu1v1.symm (Finset.pair_comm _ _) h

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.H1 := by
  intro h5 h6 α σ inst M hcard hsync hconn hhard hno2
  classical
  by_cases h3 : Fintype.card σ ≤ 3
  · exact cerny_le_three M h3 hsync hno2
  by_cases h4 : Fintype.card σ = 4
  · rw [h4]
    by_cases hle5 : ∀ x y : σ, ∃ v : List α, M.evalFrom x v = M.evalFrom y v ∧ v.length ≤ 5
    · simpa using cerny_eq_four_of_pair_le_five M h4 hsync hno2 hle5
    · push_neg at hle5
      obtain ⟨x₀, y₀, h6p⟩ := hle5
      simpa using cerny_eq_four_of_pair_eq_six M h4 hsync hconn hno2 x₀ y₀
        (fun v hv => by have := h6p v hv; omega)
  by_cases h5c : Fintype.card σ = 5
  · exact h5 M h5c hsync hconn hhard hno2
  · have h6c : Fintype.card σ = 6 := by omega
    exact h6 M h6c hsync hconn hhard hno2

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1
