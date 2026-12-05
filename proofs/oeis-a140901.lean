import OMAStatements.S_oeis_a140901

namespace OMA.Proof_oeis_a140901

open OMA.S_oeis_a140901

/-! ### Part 1: Lindström–Gessel–Viennot determinant for 3 × 5 nondecreasing matrices -/

private def countTrue {L : ℕ} (p : Fin L → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true)).card

private def countFalse {L : ℕ} (p : Fin L → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = false)).card

private def height {L : ℕ} (i : ℕ) (p : Fin L → Bool) (t : ℕ) : ℕ :=
  i + countTrue p t

private lemma countTrue_zero {L : ℕ} (p : Fin L → Bool) : countTrue p 0 = 0 := by
  simp [countTrue]

private lemma countTrue_succ {L : ℕ} (p : Fin L → Bool) (t : ℕ) :
    countTrue p (t + 1) =
      countTrue p t + if h : t < L then (if p ⟨t, h⟩ = true then 1 else 0) else 0 := by
  unfold countTrue
  by_cases h : t < L
  · simp only [h, ↓reduceDIte]
    by_cases hp : p ⟨t, h⟩ = true
    · simp only [hp, ↓reduceIte]
      have hset : Finset.univ.filter (fun u : Fin L => u.val < t + 1 ∧ p u = true) =
          insert ⟨t, h⟩ (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hpu⟩
          by_cases hu : u.val = t
          · exact Or.inl hu
          · exact Or.inr ⟨by omega, hpu⟩
        · rintro (hu | ⟨hlt, hpu⟩)
          · have hu' : u = ⟨t, h⟩ := Fin.ext hu
            exact ⟨by omega, by rw [hu']; exact hp⟩
          · exact ⟨by omega, hpu⟩
      rw [hset, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hp, add_zero]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hpu⟩
        refine ⟨?_, hpu⟩
        by_contra hge
        have hu : u = ⟨t, h⟩ := Fin.ext (show u.val = t by omega)
        rw [hu] at hpu
        exact hp hpu
      · rintro ⟨hlt, hpu⟩
        exact ⟨by omega, hpu⟩
  · simp only [h, ↓reduceDIte, add_zero]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hlt, hpu⟩ <;> exact ⟨by omega, hpu⟩

private lemma countTrue_add_countFalse {L : ℕ} (p : Fin L → Bool) (t : ℕ) (ht : t ≤ L) :
    countTrue p t + countFalse p t = t := by
  unfold countTrue countFalse
  have hunion :
      (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true)) ∪
      (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = false)) =
      Finset.univ.filter (fun u : Fin L => u.val < t) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p u <;> simp
  have hdisj :
      Disjoint (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true))
        (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = false)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2.2] at h2
    exact Bool.noConfusion h2.2.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard : (Finset.univ.filter (fun u : Fin L => u.val < t)).card = t := by
    have hbij : (Finset.univ.filter (fun u : Fin L => u.val < t)).card =
        (Finset.univ : Finset (Fin t)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro v _
        exact ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact hcard

private lemma card_paths_countFalse (L k : ℕ) :
    (Finset.univ.filter (fun p : Fin L → Bool => countFalse p L = k)).card = Nat.choose L k := by
  have hbij : (Finset.univ.filter (fun p : Fin L → Bool => countFalse p L = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin L))).card := by
    refine Finset.card_bij
      (fun p _ => Finset.univ.filter (fun u : Fin L => p u = false)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have heq : Finset.univ.filter (fun u : Fin L => u.val < L ∧ p u = false) =
          Finset.univ.filter (fun u : Fin L => p u = false) := by
        ext u; simp [u.isLt]
      rw [← heq]
      exact hp.2
    · intro p₁ _ p₂ _ heq
      funext u
      have hu : u ∈ Finset.univ.filter (fun v : Fin L => p₁ v = false) ↔
          u ∈ Finset.univ.filter (fun v : Fin L => p₂ v = false) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      cases h1 : p₁ u <;> cases h2 : p₂ u <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun u => decide (u ∉ S), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold countFalse
        have heq : Finset.univ.filter (fun u : Fin L => u.val < L ∧ decide (u ∉ S) = false) = S := by
          ext u
          simp [u.isLt]
        rw [heq]
        exact hS.2
      · ext u
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def IsValidTuple (n : ℕ) (σ : Equiv.Perm (Fin 3))
    (P : Fin 3 → Fin (n + 5) → Bool) : Prop :=
  ∀ i : Fin 3, height i.val (P i) (n + 5) = n + (σ i).val

private instance (n : ℕ) (σ : Equiv.Perm (Fin 3)) (P : Fin 3 → Fin (n + 5) → Bool) :
    Decidable (IsValidTuple n σ P) := by
  unfold IsValidTuple
  infer_instance

private lemma isValidTuple_iff_countFalse (n : ℕ) (σ : Equiv.Perm (Fin 3))
    (P : Fin 3 → Fin (n + 5) → Bool) :
    IsValidTuple n σ P ↔ ∀ i : Fin 3, countFalse (P i) (n + 5) = 5 + i.val - (σ i).val := by
  constructor <;> intro h i
  · have hi := h i
    have hsum := countTrue_add_countFalse (P i) (n + 5) le_rfl
    unfold height at hi
    have hlt : (σ i).val < 3 := (σ i).isLt
    omega
  · have hi := h i
    have hsum := countTrue_add_countFalse (P i) (n + 5) le_rfl
    unfold height
    have hlt : (σ i).val < 3 := (σ i).isLt
    omega

private lemma card_validTuple (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter (IsValidTuple n σ)).card =
      ∏ i : Fin 3, Nat.choose (n + 5) (5 + i.val - (σ i).val) := by
  have heq : Finset.univ.filter (IsValidTuple n σ) =
      Fintype.piFinset (fun i : Fin 3 =>
        Finset.univ.filter (fun p : Fin (n + 5) → Bool => countFalse p (n + 5) = 5 + i.val - (σ i).val)) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      isValidTuple_iff_countFalse]
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => card_paths_countFalse (n + 5) (5 + i.val - (σ i).val)

private def HasCross (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) : Prop :=
  ∃ t : Fin (n + 6), ∃ a b : Fin 3, a < b ∧ height a.val (P a) t.val = height b.val (P b) t.val

private instance (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) : Decidable (HasCross n P) := by
  unfold HasCross
  infer_instance

private lemma noCross_strictMono (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) (hnc : ¬ HasCross n P) :
    ∀ t : ℕ, t ≤ n + 5 → ∀ a b : Fin 3, a < b → height a.val (P a) t < height b.val (P b) t := by
  intro t
  induction t with
  | zero =>
    intro _ a b hab
    simp [height, countTrue_zero]
    exact hab
  | succ t ih =>
    intro ht a b hab
    have hprev := ih (by omega) a b hab
    have hne : height a.val (P a) (t + 1) ≠ height b.val (P b) (t + 1) := by
      intro heq
      exact hnc ⟨⟨t + 1, by omega⟩, a, b, hab, heq⟩
    have ha := countTrue_succ (P a) t
    have hb := countTrue_succ (P b) t
    unfold height at hprev hne ⊢
    split_ifs at ha hb <;> omega

private lemma noCross_perm_eq_one (n : ℕ) (σ : Equiv.Perm (Fin 3))
    (P : Fin 3 → Fin (n + 5) → Bool) (hv : IsValidTuple n σ P) (hnc : ¬ HasCross n P) :
    σ = 1 := by
  have h01 := noCross_strictMono n P hnc (n + 5) le_rfl 0 1 (by decide)
  have h12 := noCross_strictMono n P hnc (n + 5) le_rfl 1 2 (by decide)
  rw [hv 0, hv 1] at h01
  rw [hv 1, hv 2] at h12
  have hs0 : (σ 0).val = 0 := by have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; omega
  have hs1 : (σ 1).val = 1 := by have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; omega
  have hs2 : (σ 2).val = 2 := by have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; omega
  ext i
  fin_cases i
  · exact hs0
  · exact hs1
  · exact hs2

private def swapTail {L : ℕ} (p q : Fin L → Bool) (t₀ : ℕ) : Fin L → Bool :=
  fun u => if u.val < t₀ then p u else q u

private lemma countTrue_swapTail_le {L : ℕ} (p q : Fin L → Bool) (t₀ t : ℕ) (ht : t ≤ t₀) :
    countTrue (swapTail p q t₀) t = countTrue p t := by
  unfold countTrue swapTail
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hlt, h⟩
  · have hlt0 : u.val < t₀ := by omega
    simp only [hlt0, ↓reduceIte] at h
    exact ⟨hlt, h⟩
  · have hlt0 : u.val < t₀ := by omega
    simp only [hlt0, ↓reduceIte]
    exact ⟨hlt, h⟩

private lemma countTrue_split {L : ℕ} (p : Fin L → Bool) (t₀ : ℕ) :
    countTrue p L = countTrue p t₀ +
      (Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ p u = true)).card := by
  unfold countTrue
  have hunion :
      (Finset.univ.filter (fun u : Fin L => u.val < t₀ ∧ p u = true)) ∪
      (Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ p u = true)) =
      Finset.univ.filter (fun u : Fin L => u.val < L ∧ p u = true) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : u.val < t₀
    · simp [hlt, u.isLt]
    · simp [hlt, u.isLt, show t₀ ≤ u.val by omega]
  have hdisj :
      Disjoint (Finset.univ.filter (fun u : Fin L => u.val < t₀ ∧ p u = true))
        (Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ p u = true)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma countTrue_swapTail_full {L : ℕ} (p q : Fin L → Bool) (t₀ : ℕ) :
    countTrue (swapTail p q t₀) L + countTrue q t₀ = countTrue p t₀ + countTrue q L := by
  rw [countTrue_split (swapTail p q t₀) t₀, countTrue_split q t₀, countTrue_swapTail_le p q t₀ t₀ le_rfl]
  have hge : Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ swapTail p q t₀ u = true) =
      Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ q u = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold swapTail
    constructor <;> rintro ⟨hge, h⟩
    · have hnot : ¬ u.val < t₀ := by omega
      simp only [hnot, ↓reduceIte] at h
      exact ⟨hge, h⟩
    · have hnot : ¬ u.val < t₀ := by omega
      simp only [hnot, ↓reduceIte]
      exact ⟨hge, h⟩
  rw [hge]
  ring

private lemma swapTail_swapTail {L : ℕ} (p q : Fin L → Bool) (t₀ : ℕ) :
    swapTail (swapTail p q t₀) (swapTail q p t₀) t₀ = p := by
  funext u
  unfold swapTail
  split_ifs <;> rfl

private def crossAt (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) (t : ℕ) : Prop :=
  ∃ a b : Fin 3, a < b ∧ height a.val (P a) t = height b.val (P b) t

private instance (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) (t : ℕ) :
    Decidable (crossAt n P t) := by
  unfold crossAt
  infer_instance

private def firstPair (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) (t : ℕ) : Fin 3 × Fin 3 :=
  if height 0 (P 0) t = height 1 (P 1) t then (0, 1)
  else if height 0 (P 0) t = height 2 (P 2) t then (0, 2)
  else (1, 2)

private lemma firstPair_spec (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) (t : ℕ)
    (hc : crossAt n P t) :
    let ab := firstPair n P t
    ab.1 < ab.2 ∧ height ab.1.val (P ab.1) t = height ab.2.val (P ab.2) t := by
  unfold firstPair
  split_ifs with h01 h02
  · exact ⟨by decide, h01⟩
  · exact ⟨by decide, h02⟩
  · obtain ⟨a, b, hab, heq⟩ := hc
    fin_cases a <;> fin_cases b
    all_goals try exact absurd hab (by decide)
    · exact absurd heq h01
    · exact absurd heq h02
    · exact ⟨by decide, heq⟩

private def swapPair (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool) (t₀ : ℕ) (a b : Fin 3) :
    Fin 3 → Fin (n + 5) → Bool :=
  fun i =>
    if i = a then swapTail (P a) (P b) t₀
    else if i = b then swapTail (P b) (P a) t₀
    else P i

private lemma height_swapPair_le (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool)
    (t₀ : ℕ) (a b : Fin 3) (hab : a ≠ b) (t : ℕ) (ht : t ≤ t₀) (i : Fin 3) :
    height i.val (swapPair n P t₀ a b i) t = height i.val (P i) t := by
  unfold swapPair height
  split_ifs with hia hib
  · subst hia; rw [countTrue_swapTail_le _ _ t₀ t ht]
  · subst hib; rw [countTrue_swapTail_le _ _ t₀ t ht]
  · rfl

private lemma swapPair_invol (n : ℕ) (P : Fin 3 → Fin (n + 5) → Bool)
    (t₀ : ℕ) (a b : Fin 3) (hab : a ≠ b) :
    swapPair n (swapPair n P t₀ a b) t₀ a b = P := by
  funext i
  unfold swapPair
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte, Ne.symm hab, swapTail_swapTail]
  · by_cases hib : i = b
    · subst hib
      simp only [hab, Ne.symm hab, ↓reduceIte, swapTail_swapTail]
    · simp only [hia, hib, ↓reduceIte]

private noncomputable def crossInv (n : ℕ)
    (x : Equiv.Perm (Fin 3) × (Fin 3 → Fin (n + 5) → Bool)) :
    Equiv.Perm (Fin 3) × (Fin 3 → Fin (n + 5) → Bool) :=
  @dite _ (∃ t, crossAt n x.2 t) (Classical.propDecidable _)
    (fun h =>
      let t₀ := Nat.find h
      let ab := firstPair n x.2 t₀
      (x.1 * Equiv.swap ab.1 ab.2, swapPair n x.2 t₀ ab.1 ab.2))
    (fun _ => x)

private lemma crossInv_mem (n : ℕ) (σ : Equiv.Perm (Fin 3))
    (P : Fin 3 → Fin (n + 5) → Bool) (hv : IsValidTuple n σ P) (hc : HasCross n P) :
    let y := crossInv n (σ, P)
    IsValidTuple n y.1 y.2 ∧ HasCross n y.2 ∧
      Equiv.Perm.sign y.1 = - Equiv.Perm.sign σ ∧ crossInv n y = (σ, P) := by
  obtain ⟨t_w, a_w, b_w, hab_w, heq_w⟩ := hc
  have hex : ∃ t, crossAt n P t := ⟨t_w.val, a_w, b_w, hab_w, heq_w⟩
  set t₀ := Nat.find hex
  have ht₀_spec : crossAt n P t₀ := Nat.find_spec hex
  have ht₀_le : t₀ ≤ t_w.val := Nat.find_min' hex ⟨a_w, b_w, hab_w, heq_w⟩
  have ht₀_lt : t₀ < n + 6 := lt_of_le_of_lt ht₀_le t_w.isLt
  set ab := firstPair n P t₀
  have hab_spec := firstPair_spec n P t₀ ht₀_spec
  have hab_lt : ab.1 < ab.2 := hab_spec.1
  have hab_ne : ab.1 ≠ ab.2 := ne_of_lt hab_lt
  have hab_eq : height ab.1.val (P ab.1) t₀ = height ab.2.val (P ab.2) t₀ := hab_spec.2
  set σ' := σ * Equiv.swap ab.1 ab.2
  set P' := swapPair n P t₀ ab.1 ab.2
  have hy_eq : crossInv n (σ, P) = (σ', P') := by
    unfold crossInv
    rw [dif_pos hex]
  rw [hy_eq]
  have hv' : IsValidTuple n σ' P' := by
    intro i
    by_cases hia : i = ab.1
    · subst hia
      have h1 := countTrue_swapTail_full (P ab.1) (P ab.2) t₀
      have hσ : σ' ab.1 = σ ab.2 := by simp [σ']
      have hP' : P' ab.1 = swapTail (P ab.1) (P ab.2) t₀ := by simp [P', swapPair]
      have hv2 := hv ab.2
      rw [hσ, hP']
      unfold height at hab_eq hv2 ⊢
      omega
    · by_cases hib : i = ab.2
      · subst hib
        have h1 := countTrue_swapTail_full (P ab.2) (P ab.1) t₀
        have hσ : σ' ab.2 = σ ab.1 := by simp [σ']
        have hP' : P' ab.2 = swapTail (P ab.2) (P ab.1) t₀ := by
          simp [P', swapPair, Ne.symm hab_ne]
        have hv1 := hv ab.1
        rw [hσ, hP']
        unfold height at hab_eq hv1 ⊢
        omega
      · have hσ : σ' i = σ i := by simp [σ', Equiv.swap_apply_of_ne_of_ne hia hib]
        have hP' : P' i = P i := by simp [P', swapPair, hia, hib]
        rw [hσ, hP']
        exact hv i
  have hsame : ∀ t ≤ t₀, ∀ i : Fin 3, height i.val (P' i) t = height i.val (P i) t :=
    fun t ht i => height_swapPair_le n P t₀ ab.1 ab.2 hab_ne t ht i
  have hc' : HasCross n P' := by
    refine ⟨⟨t₀, ht₀_lt⟩, ab.1, ab.2, hab_lt, ?_⟩
    rw [hsame t₀ le_rfl ab.1, hsame t₀ le_rfl ab.2]
    exact hab_eq
  have hsign : Equiv.Perm.sign σ' = - Equiv.Perm.sign σ := by
    simp [σ', Equiv.Perm.sign_swap hab_ne]
  have hex' : ∃ t, crossAt n P' t := ⟨t₀, ab.1, ab.2, hab_lt, by
    rw [hsame t₀ le_rfl ab.1, hsame t₀ le_rfl ab.2]; exact hab_eq⟩
  have ht₀' : Nat.find hex' = t₀ := by
    apply le_antisymm
    · exact Nat.find_min' hex' ⟨ab.1, ab.2, hab_lt, by
        rw [hsame t₀ le_rfl ab.1, hsame t₀ le_rfl ab.2]; exact hab_eq⟩
    · by_contra hlt
      have hlt' : Nat.find hex' < t₀ := Nat.lt_of_not_ge hlt
      obtain ⟨a, b, hab', heq'⟩ := Nat.find_spec hex'
      have hle : Nat.find hex' ≤ t₀ := le_of_lt hlt'
      rw [hsame _ hle a, hsame _ hle b] at heq'
      exact Nat.find_min hex hlt' ⟨a, b, hab', heq'⟩
  have hab' : firstPair n P' t₀ = ab := by
    have h0 : height 0 (P' 0) t₀ = height 0 (P 0) t₀ := hsame t₀ le_rfl 0
    have h1 : height 1 (P' 1) t₀ = height 1 (P 1) t₀ := hsame t₀ le_rfl 1
    have h2 : height 2 (P' 2) t₀ = height 2 (P 2) t₀ := hsame t₀ le_rfl 2
    simp only [ab, firstPair, h0, h1, h2]
  have hinvol : crossInv n (σ', P') = (σ, P) := by
    unfold crossInv
    rw [dif_pos hex']
    dsimp only
    rw [ht₀', hab']
    ext1
    · simp [σ', mul_assoc]
    · exact swapPair_invol n P t₀ ab.1 ab.2 hab_ne
  exact ⟨hv', hc', hsign, hinvol⟩

private lemma card_noCross_id (n : ℕ) :
    ((Finset.univ.filter (fun P : Fin 3 → Fin (n + 5) → Bool =>
      IsValidTuple n 1 P ∧ ¬ HasCross n P)).card : ℤ) =
    ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) * ((Finset.univ.filter (IsValidTuple n σ)).card : ℤ) := by
  let S_even := (Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Fin (n + 5) → Bool))).filter
    (fun x => IsValidTuple n x.1 x.2 ∧ Equiv.Perm.sign x.1 = 1)
  let S_odd := (Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Fin (n + 5) → Bool))).filter
    (fun x => IsValidTuple n x.1 x.2 ∧ Equiv.Perm.sign x.1 = -1)
  let C_even := S_even.filter (fun x => HasCross n x.2)
  let C_odd := S_odd.filter (fun x => HasCross n x.2)
  let NC_even := S_even.filter (fun x => ¬ HasCross n x.2)
  let NC_odd := S_odd.filter (fun x => ¬ HasCross n x.2)
  have hNC_odd : NC_odd = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ⟨σ, P⟩ h
    simp only [NC_odd, S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at h
    have h1 := noCross_perm_eq_one n σ P h.1.1 h.2
    rw [h1, map_one] at h
    exact absurd h.1.2 (by decide)
  have hC_eq : C_even.card = C_odd.card := by
    refine Finset.card_bij (fun x _ => crossInv n x) ?_ ?_ ?_
    · intro ⟨σ, P⟩ hx
      simp only [C_even, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hm := crossInv_mem n σ P hx.1.1 hx.2
      simp only [C_odd, S_odd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hm.1, by rw [hm.2.2.1, hx.1.2]⟩, hm.2.1⟩
    · intro ⟨σ₁, P₁⟩ hx₁ ⟨σ₂, P₂⟩ hx₂ heq
      simp only [C_even, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hm₁ := (crossInv_mem n σ₁ P₁ hx₁.1.1 hx₁.2).2.2.2
      have hm₂ := (crossInv_mem n σ₂ P₂ hx₂.1.1 hx₂.2).2.2.2
      rw [← hm₁, ← hm₂, heq]
    · intro ⟨σ, P⟩ hy
      simp only [C_odd, S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hm := crossInv_mem n σ P hy.1.1 hy.2
      refine ⟨crossInv n (σ, P), ?_, hm.2.2.2⟩
      simp only [C_even, S_even, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hm.1, by rw [hm.2.2.1, hy.1.2]; decide⟩, hm.2.1⟩
  have hNC_even : NC_even.card =
      (Finset.univ.filter (fun P : Fin 3 → Fin (n + 5) → Bool =>
        IsValidTuple n 1 P ∧ ¬ HasCross n P)).card := by
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro ⟨σ, P⟩ hx
      simp only [NC_even, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h1 := noCross_perm_eq_one n σ P hx.1.1 hx.2
      rw [h1] at hx
      exact ⟨hx.1.1, hx.2⟩
    · intro ⟨σ₁, P₁⟩ hx₁ ⟨σ₂, P₂⟩ hx₂ heq
      simp only [NC_even, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have h1 := noCross_perm_eq_one n σ₁ P₁ hx₁.1.1 hx₁.2
      have h2 := noCross_perm_eq_one n σ₂ P₂ hx₂.1.1 hx₂.2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      refine ⟨(1, P), ?_, rfl⟩
      simp only [NC_even, S_even, Finset.mem_filter, Finset.mem_univ, true_and, map_one]
      exact ⟨⟨hP.1, trivial⟩, hP.2⟩
  have hSe : S_even.card = C_even.card + NC_even.card :=
    (Finset.card_filter_add_card_filter_not (s := S_even) (fun x => HasCross n x.2)).symm
  have hSo : S_odd.card = C_odd.card := by
    have h := (Finset.card_filter_add_card_filter_not (s := S_odd) (fun x => HasCross n x.2)).symm
    change S_odd.card = C_odd.card + NC_odd.card at h
    rw [hNC_odd, Finset.card_empty, add_zero] at h
    exact h
  have hSe_sum : S_even.card =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1),
        (Finset.univ.filter (IsValidTuple n σ)).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := S_even)
      (t := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1))
      (f := Prod.fst) (fun x hx => by
        simp only [Finset.mem_coe, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mem_filter] at hσ
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro ⟨σ', P⟩ hx
      simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hx.2]; exact hx.1.1
    · intro ⟨σ₁, P₁⟩ hx₁ ⟨σ₂, P₂⟩ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (hx₁.2.trans hx₂.2.symm) heq
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      refine ⟨(σ, P), ?_, rfl⟩
      simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hP, hσ.2⟩, trivial⟩
  have hSo_sum : S_odd.card =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1),
        (Finset.univ.filter (IsValidTuple n σ)).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := S_odd)
      (t := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1))
      (f := Prod.fst) (fun x hx => by
        simp only [Finset.mem_coe, S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mem_filter] at hσ
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro ⟨σ', P⟩ hx
      simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hx.2]; exact hx.1.1
    · intro ⟨σ₁, P₁⟩ hx₁ ⟨σ₂, P₂⟩ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (hx₁.2.trans hx₂.2.symm) heq
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      refine ⟨(σ, P), ?_, rfl⟩
      simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hP, hσ.2⟩, trivial⟩
  have hdiff : (NC_even.card : ℤ) = (S_even.card : ℤ) - (S_odd.card : ℤ) := by omega
  rw [← hNC_even, hdiff, hSe_sum, hSo_sum]
  push_cast
  have hsplit : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1) ∪
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hdisj :
      Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by decide)
  conv_rhs => rw [hsplit, Finset.sum_union hdisj]
  have he1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1),
      (Equiv.Perm.sign σ : ℤ) * ((Finset.univ.filter (IsValidTuple n σ)).card : ℤ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1),
        ((Finset.univ.filter (IsValidTuple n σ)).card : ℤ) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mem_filter] at hσ
    rw [hσ.2]; norm_num
  have ho1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1),
      (Equiv.Perm.sign σ : ℤ) * ((Finset.univ.filter (IsValidTuple n σ)).card : ℤ) =
      - ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1),
        ((Finset.univ.filter (IsValidTuple n σ)).card : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mem_filter] at hσ
    rw [hσ.2]; norm_num
  rw [he1, ho1]
  ring

/-! ### Part 2: Bijection between nondecreasing 3 × 5 matrices and non-crossing 3-paths -/

private def rowToPath {n : ℕ} (r : Fin 5 → Fin (n + 1)) : Fin (n + 5) → Bool :=
  fun u => !decide (∃ j : Fin 5, j.val + (r j).val = u.val)

private lemma rowToPath_countFalse {n : ℕ} (r : Fin 5 → Fin (n + 1)) (hr : Monotone r) (t : ℕ) :
    countFalse (rowToPath r) t = (Finset.univ.filter (fun j : Fin 5 => j.val + (r j).val < t)).card := by
  unfold countFalse rowToPath
  symm
  refine Finset.card_bij (fun j _ => ⟨j.val + (r j).val, by have := j.isLt; have := (r j).isLt; omega⟩) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, hj.2, ?_⟩
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨j, rfl⟩
  · intro j₁ _ j₂ _ heq
    have hv : j₁.val + (r j₁).val = j₂.val + (r j₂).val := Fin.mk.inj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (r j₁).val ≤ (r j₂).val := hr (le_of_lt hlt)
      omega
    · have hle : (r j₂).val ≤ (r j₁).val := hr (le_of_lt hgt)
      omega
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hmem := hu.2.2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Fin.ext hj⟩

private lemma rowToPath_inj {n : ℕ} {r₁ r₂ : Fin 5 → Fin (n + 1)}
    (hr₁ : Monotone r₁) (hr₂ : Monotone r₂) (heq : rowToPath r₁ = rowToPath r₂) :
    r₁ = r₂ := by
  have hle : ∀ (f g : Fin 5 → Fin (n + 1)), Monotone f → Monotone g →
      (∀ t, countFalse (rowToPath g) t ≤ countFalse (rowToPath f) t) → ∀ j, f j ≤ g j := by
    intro f g hf hg hcf j
    have h1 := hcf (j.val + (g j).val + 1)
    rw [rowToPath_countFalse f hf, rowToPath_countFalse g hg] at h1
    have hsub : Finset.univ.filter (fun k : Fin 5 => k ≤ j) ⊆
        Finset.univ.filter (fun k : Fin 5 => k.val + (g k).val < j.val + (g j).val + 1) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      have hgk : (g k).val ≤ (g j).val := hg hk.2
      exact ⟨Finset.mem_univ _, by have : k.val ≤ j.val := hk.2; omega⟩
    have hcard_le : j.val + 1 ≤ (Finset.univ.filter (fun k : Fin 5 => k ≤ j)).card := by
      have hbij : (Finset.univ.filter (fun k : Fin 5 => k ≤ j)).card =
          (Finset.univ : Finset (Fin (j.val + 1))).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val, by
            have : k.val ≤ j.val := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro v _
          exact ⟨⟨v.val, by have := j.isLt; have := v.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change v.val ≤ j.val; have := v.isLt; omega⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hcard_f : j.val + 1 ≤ (Finset.univ.filter (fun k : Fin 5 =>
        k.val + (f k).val < j.val + (g j).val + 1)).card :=
      le_trans hcard_le (le_trans (Finset.card_le_card hsub) h1)
    by_contra hgt
    have hgt' : (g j).val < (f j).val := by exact not_le.mp hgt
    have hsub_lt : Finset.univ.filter (fun k : Fin 5 =>
        k.val + (f k).val < j.val + (g j).val + 1) ⊆
        Finset.univ.filter (fun k : Fin 5 => k.val < j.val) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hjk : j ≤ k := by change j.val ≤ k.val; omega
      have hfk : (f j).val ≤ (f k).val := hf hjk
      omega
    have hcard_lt : (Finset.univ.filter (fun k : Fin 5 => k.val < j.val)).card = j.val := by
      have hbij : (Finset.univ.filter (fun k : Fin 5 => k.val < j.val)).card =
          (Finset.univ : Finset (Fin j.val)).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro v _
          exact ⟨⟨v.val, by have := j.isLt; have := v.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub_lt
    omega
  funext j
  apply le_antisymm
  · exact hle r₁ r₂ hr₁ hr₂ (fun t => by rw [heq]) j
  · exact hle r₂ r₁ hr₂ hr₁ (fun t => by rw [heq]) j

private lemma path_to_row {n : ℕ} (p : Fin (n + 5) → Bool) (hp : countFalse p (n + 5) = 5) :
    ∃ r : Fin 5 → Fin (n + 1), Monotone r ∧ rowToPath r = p := by
  let S := Finset.univ.filter (fun u : Fin (n + 5) => p u = false)
  have hScard : S.card = 5 := by
    have heq : Finset.univ.filter (fun u : Fin (n + 5) => u.val < n + 5 ∧ p u = false) = S := by
      ext u; simp [S, u.isLt]
    rw [← heq]
    exact hp
  let e : Fin 5 ↪o Fin (n + 5) := S.orderEmbOfFin hScard
  have he_ge : ∀ j : Fin 5, j.val ≤ (e j).val := by
    intro j
    induction' hj : j.val with k ih generalizing j
    · omega
    · have hlt : (⟨k, by omega⟩ : Fin 5) < j := by change k < j.val; omega
      have h1 := ih ⟨k, by omega⟩ rfl
      have h2 : (e ⟨k, by omega⟩).val < (e j).val := e.strictMono hlt
      omega
  have he_le : ∀ j : Fin 5, (e j).val ≤ j.val + n := by
    intro j
    suffices ∀ d : ℕ, ∀ j : Fin 5, j.val + d = 4 → (e j).val + d ≤ n + 4 by
      have := this (4 - j.val) j (by have := j.isLt; omega)
      omega
    intro d
    induction d with
    | zero =>
      intro j hj
      have := (e j).isLt
      omega
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < 5 := by omega
      have hlt : j < ⟨j.val + 1, hj1⟩ := by change j.val < j.val + 1; omega
      have h1 := ih ⟨j.val + 1, hj1⟩ (by dsimp only; omega)
      have h2 : (e j).val < (e ⟨j.val + 1, hj1⟩).val := e.strictMono hlt
      omega
  refine ⟨fun j => ⟨(e j).val - j.val, by have := he_le j; omega⟩, ?_, ?_⟩
  · intro j₁ j₂ h12
    change (e j₁).val - j₁.val ≤ (e j₂).val - j₂.val
    suffices ∀ d : ℕ, ∀ a b : Fin 5, a.val + d = b.val → (e a).val - a.val ≤ (e b).val - b.val by
      exact this (j₂.val - j₁.val) j₁ j₂ (by change j₁.val + (j₂.val - j₁.val) = j₂.val; have : j₁.val ≤ j₂.val := h12; omega)
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro a b hab
      have ha1 : a.val + 1 < 5 := by have := b.isLt; omega
      have hlt : a < ⟨a.val + 1, ha1⟩ := by change a.val < a.val + 1; omega
      have hstep : (e a).val < (e ⟨a.val + 1, ha1⟩).val := e.strictMono hlt
      have hrest := ih ⟨a.val + 1, ha1⟩ b (by dsimp only; omega)
      have hga := he_ge a
      have hga1 := he_ge ⟨a.val + 1, ha1⟩
      dsimp only at hga1 hstep hrest
      omega
  · funext u
    unfold rowToPath
    have hiff : (∃ j : Fin 5, j.val + ((e j).val - j.val) = u.val) ↔ u ∈ S := by
      constructor
      · rintro ⟨j, hj⟩
        have hgj := he_ge j
        have hu : u = e j := Fin.ext (by omega)
        rw [hu]
        exact Finset.orderEmbOfFin_mem S hScard j
      · intro hu
        have hmem : u ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hScard]
          exact hu
        obtain ⟨j, hj⟩ := hmem
        refine ⟨j, ?_⟩
        have hgj := he_ge j
        have := congrArg Fin.val hj
        omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    cases hpu : p u
    · simp only [Bool.not_eq_false', decide_eq_true_eq]
      exact hiff.mpr hpu
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hex
      have := hiff.mp hex
      rw [hpu] at this
      exact Bool.noConfusion this

private lemma a_eq_card_noCross (n : ℕ) :
    a n = (Finset.univ.filter (fun P : Fin 3 → Fin (n + 5) → Bool =>
      IsValidTuple n 1 P ∧ ¬ HasCross n P)).card := by
  unfold a
  refine Finset.card_bij (fun M _ i => rowToPath (M i)) ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    obtain ⟨hrow, hcol⟩ := hM.2
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [isValidTuple_iff_countFalse]
      intro i
      rw [rowToPath_countFalse (M i) (hrow i)]
      have hall : Finset.univ.filter (fun j : Fin 5 => j.val + (M i j).val < n + 5) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := j.isLt; have := (M i j).isLt; omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
      simp
    · rintro ⟨t, a, b, hab, heq⟩
      have hta := countTrue_add_countFalse (rowToPath (M a)) t.val (by have := t.isLt; omega)
      have htb := countTrue_add_countFalse (rowToPath (M b)) t.val (by have := t.isLt; omega)
      have hcf_le : countFalse (rowToPath (M b)) t.val ≤ countFalse (rowToPath (M a)) t.val := by
        rw [rowToPath_countFalse (M b) (hrow b), rowToPath_countFalse (M a) (hrow a)]
        refine Finset.card_le_card fun j hj => ?_
        rw [Finset.mem_filter] at hj ⊢
        have hle : (M a j).val ≤ (M b j).val := hcol j (le_of_lt hab)
        exact ⟨Finset.mem_univ _, by omega⟩
      unfold height at heq
      dsimp only at heq
      have : a.val < b.val := hab
      omega
  · intro M₁ hM₁ M₂ hM₂ heq
    rw [Finset.mem_filter] at hM₁ hM₂
    funext i
    exact rowToPath_inj (hM₁.2.1 i) (hM₂.2.1 i) (congrFun heq i)
  · intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨hv, hnc⟩ := hP.2
    rw [isValidTuple_iff_countFalse] at hv
    have hex : ∀ i : Fin 3, ∃ r : Fin 5 → Fin (n + 1), Monotone r ∧ rowToPath r = P i := fun i => by
      have hi := hv i
      simp only [Equiv.Perm.coe_one, id_eq, show 5 + i.val - i.val = 5 by omega] at hi
      exact path_to_row (P i) hi
    choose M hrow hMpath using hex
    refine ⟨M, ?_, funext hMpath⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hrow, ?_⟩
    intro j a b hab
    by_cases heq : a = b
    · subst heq; exact le_rfl
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hstep : ∀ (i : Fin 3) (j' : Fin 5) (hi1 : i.val + 1 < 3),
          M i j' ≤ M ⟨i.val + 1, hi1⟩ j' := by
        intro i j' hi1
        let i' : Fin 3 := ⟨i.val + 1, hi1⟩
        have hlt_i : i < i' := by change i.val < i.val + 1; omega
        have ht_le : j'.val + (M i' j').val + 1 ≤ n + 5 := by
          have := j'.isLt; have := (M i' j').isLt; omega
        have hstrict := noCross_strictMono n P hnc (j'.val + (M i' j').val + 1) ht_le i i' hlt_i
        rw [← hMpath i, ← hMpath i'] at hstrict
        have hta := countTrue_add_countFalse (rowToPath (M i)) _ ht_le
        have htb := countTrue_add_countFalse (rowToPath (M i')) _ ht_le
        unfold height at hstrict
        have hcf : countFalse (rowToPath (M i')) (j'.val + (M i' j').val + 1) ≤
            countFalse (rowToPath (M i)) (j'.val + (M i' j').val + 1) := by
          change i.val + countTrue (rowToPath (M i)) _ < (i.val + 1) + countTrue (rowToPath (M i')) _ at hstrict
          omega
        rw [rowToPath_countFalse (M i') (hrow i'), rowToPath_countFalse (M i) (hrow i)] at hcf
        have hsub : Finset.univ.filter (fun k : Fin 5 => k ≤ j') ⊆
            Finset.univ.filter (fun k : Fin 5 => k.val + (M i' k).val < j'.val + (M i' j').val + 1) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          have hgk : (M i' k).val ≤ (M i' j').val := hrow i' hk.2
          exact ⟨Finset.mem_univ _, by have : k.val ≤ j'.val := hk.2; omega⟩
        have hcard_le : j'.val + 1 ≤ (Finset.univ.filter (fun k : Fin 5 => k ≤ j')).card := by
          have hbij : (Finset.univ.filter (fun k : Fin 5 => k ≤ j')).card =
              (Finset.univ : Finset (Fin (j'.val + 1))).card := by
            refine Finset.card_bij (fun k hk => ⟨k.val, by
                have : k.val ≤ j'.val := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro v _
              exact ⟨⟨v.val, by have := j'.isLt; have := v.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change v.val ≤ j'.val; have := v.isLt; omega⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hcard_f : j'.val + 1 ≤ (Finset.univ.filter (fun k : Fin 5 =>
            k.val + (M i k).val < j'.val + (M i' j').val + 1)).card :=
          le_trans hcard_le (le_trans (Finset.card_le_card hsub) hcf)
        by_contra hgt
        have hgt' : (M i' j').val < (M i j').val := not_le.mp hgt
        have hsub_lt : Finset.univ.filter (fun k : Fin 5 =>
            k.val + (M i k).val < j'.val + (M i' j').val + 1) ⊆
            Finset.univ.filter (fun k : Fin 5 => k.val < j'.val) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          have hjk : j' ≤ k := by change j'.val ≤ k.val; omega
          have hfk : (M i j').val ≤ (M i k).val := hrow i hjk
          omega
        have hcard_lt : (Finset.univ.filter (fun k : Fin 5 => k.val < j'.val)).card = j'.val := by
          have hbij : (Finset.univ.filter (fun k : Fin 5 => k.val < j'.val)).card =
              (Finset.univ : Finset (Fin j'.val)).card := by
            refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro v _
              exact ⟨⟨v.val, by have := j'.isLt; have := v.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub_lt
        omega
      fin_cases a <;> fin_cases b
      all_goals try exact absurd hlt (by decide)
      · exact hstep 0 j (by decide)
      · exact le_trans (hstep 0 j (by decide)) (hstep 1 j (by decide))
      · exact hstep 1 j (by decide)

/-! ### Part 3: Closed-form MacMahon polynomial and all 6 empirical product formulas -/

private def macMahon (n : ℕ) : ℚ :=
  let q : ℚ := (n : ℚ)
  ((q + 1) * (q + 2) ^ 2 * (q + 3) ^ 3 * (q + 4) ^ 3 * (q + 5) ^ 3 * (q + 6) ^ 2 * (q + 7)) /
    217728000

private lemma choose_cast_poly (n k : ℕ) :
    (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) =
      ∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h := Nat.choose_succ_right_eq n k
    have hmul : (Nat.choose n (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        (Nat.choose n k : ℚ) * ((n - k : ℕ) : ℚ) := by
      exact_mod_cast (by linarith : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k))
    by_cases hkn : k ≤ n
    · have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hkn
      rw [Nat.factorial_succ]
      push_cast
      rw [hsub] at hmul
      calc
        (Nat.choose n (k + 1) : ℚ) * (((k : ℚ) + 1) * (k.factorial : ℚ))
          = ((Nat.choose n (k + 1) : ℚ) * ((k : ℚ) + 1)) * (k.factorial : ℚ) := by ring
        _ = ((Nat.choose n k : ℚ) * ((n : ℚ) - (k : ℚ))) * (k.factorial : ℚ) := by
            rw [show ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 by push_cast; ring] at hmul; rw [hmul]
        _ = (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n : ℚ) - (k : ℚ)) := by ring
    · have hlt : n < k := by omega
      have h0 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h0' : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [h0, h0']

private lemma choose_3 (m : ℕ) :
    (Nat.choose m 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  have h := choose_cast_poly m 3
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] at h
  push_cast at h
  linarith

private lemma choose_4 (m : ℕ) :
    (Nat.choose m 4 : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) / 24 := by
  have h := choose_cast_poly m 4
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] at h
  push_cast at h
  linarith

private lemma choose_5 (m : ℕ) :
    (Nat.choose m 5 : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) / 120 := by
  have h := choose_cast_poly m 5
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] at h
  push_cast at h
  linarith

private lemma choose_6 (m : ℕ) :
    (Nat.choose m 6 : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) *
        ((m : ℚ) - 5) / 720 := by
  have h := choose_cast_poly m 6
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] at h
  push_cast at h
  linarith

private lemma choose_7 (m : ℕ) :
    (Nat.choose m 7 : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) *
        ((m : ℚ) - 5) * ((m : ℚ) - 6) / 5040 := by
  have h := choose_cast_poly m 7
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] at h
  push_cast at h
  linarith

private lemma det_sum_3 (f : ℕ → ℕ → ℕ → ℤ) :
    ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) * f (σ 0).val (σ 1).val (σ 2).val =
    f 0 1 2 + f 1 2 0 + f 2 0 1 - f 1 0 2 - f 0 2 1 - f 2 1 0 := by
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p0, p1, p2, p3, p4, p5} := by
    decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs0 : (Equiv.Perm.sign p0 : ℤ) = 1 := by decide
  have hs1 : (Equiv.Perm.sign p1 : ℤ) = -1 := by decide
  have hs2 : (Equiv.Perm.sign p2 : ℤ) = -1 := by decide
  have hs3 : (Equiv.Perm.sign p3 : ℤ) = -1 := by decide
  have hs4 : (Equiv.Perm.sign p4 : ℤ) = 1 := by decide
  have hs5 : (Equiv.Perm.sign p5 : ℤ) = 1 := by decide
  have hv0 : (p0 0).val = 0 ∧ (p0 1).val = 1 ∧ (p0 2).val = 2 := by decide
  have hv1 : (p1 0).val = 1 ∧ (p1 1).val = 0 ∧ (p1 2).val = 2 := by decide
  have hv2 : (p2 0).val = 2 ∧ (p2 1).val = 1 ∧ (p2 2).val = 0 := by decide
  have hv3 : (p3 0).val = 0 ∧ (p3 1).val = 2 ∧ (p3 2).val = 1 := by decide
  have hv4 : (p4 0).val = 1 ∧ (p4 1).val = 2 ∧ (p4 2).val = 0 := by decide
  have hv5 : (p5 0).val = 2 ∧ (p5 1).val = 0 ∧ (p5 2).val = 1 := by decide
  rw [hs0, hs1, hs2, hs3, hs4, hs5,
    hv0.1, hv0.2.1, hv0.2.2, hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2,
    hv3.1, hv3.2.1, hv3.2.2, hv4.1, hv4.2.1, hv4.2.2, hv5.1, hv5.2.1, hv5.2.2]
  ring

private lemma a_eq_macMahon (n : ℕ) : (a n : ℚ) = macMahon n := by
  have h1 : (a n : ℤ) =
      ∑ σ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign σ : ℤ) *
          ((∏ i : Fin 3, Nat.choose (n + 5) (5 + i.val - (σ i).val) : ℕ) : ℤ) := by
    rw [a_eq_card_noCross n, card_noCross_id n]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [card_validTuple n σ]
  have hprod : ∀ σ : Equiv.Perm (Fin 3),
      ((∏ i : Fin 3, Nat.choose (n + 5) (5 + i.val - (σ i).val) : ℕ) : ℤ) =
        (Nat.choose (n + 5) (5 - (σ 0).val) : ℤ) *
        (Nat.choose (n + 5) (6 - (σ 1).val) : ℤ) *
        (Nat.choose (n + 5) (7 - (σ 2).val) : ℤ) := fun σ => by
    rw [Fin.prod_univ_three]
    push_cast
    rfl
  simp_rw [hprod] at h1
  have hdet := det_sum_3 (fun x y z =>
    (Nat.choose (n + 5) (5 - x) : ℤ) * (Nat.choose (n + 5) (6 - y) : ℤ) *
      (Nat.choose (n + 5) (7 - z) : ℤ))
  rw [hdet] at h1
  have hq : (a n : ℚ) =
      (Nat.choose (n + 5) 5 : ℚ) * (Nat.choose (n + 5) 5 : ℚ) * (Nat.choose (n + 5) 5 : ℚ) +
      (Nat.choose (n + 5) 4 : ℚ) * (Nat.choose (n + 5) 4 : ℚ) * (Nat.choose (n + 5) 7 : ℚ) +
      (Nat.choose (n + 5) 3 : ℚ) * (Nat.choose (n + 5) 6 : ℚ) * (Nat.choose (n + 5) 6 : ℚ) -
      (Nat.choose (n + 5) 4 : ℚ) * (Nat.choose (n + 5) 6 : ℚ) * (Nat.choose (n + 5) 5 : ℚ) -
      (Nat.choose (n + 5) 5 : ℚ) * (Nat.choose (n + 5) 4 : ℚ) * (Nat.choose (n + 5) 6 : ℚ) -
      (Nat.choose (n + 5) 3 : ℚ) * (Nat.choose (n + 5) 5 : ℚ) * (Nat.choose (n + 5) 7 : ℚ) := by
    exact_mod_cast h1
  rw [hq, choose_3, choose_4, choose_5, choose_6, choose_7, macMahon]
  push_cast
  ring

private lemma empFormula_succ_right (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    empFormula p q (n + 1) =
      empFormula p q n *
        ((Nat.factorial (p + q + n) * Nat.factorial n : ℚ) /
          ((Nat.factorial (p + n) * Nat.factorial (q + n) : ℚ))) := by
  unfold empFormula
  have hs1 : p + q + (n + 1) - 1 = p + q + n := by omega
  simp only [hs1]
  rw [Finset.prod_range_succ]
  have hlast :
      ((Nat.choose (p + q + n) (p + n) * Nat.factorial n : ℚ) /
        (((p + q + n : ℕ) : ℚ) - (n : ℚ)) ^ (n + 1 - n - 1)) =
      (Nat.factorial (p + q + n) * Nat.factorial n : ℚ) /
        (Nat.factorial (p + n) * Nat.factorial q : ℚ) := by
    have hexp : n + 1 - n - 1 = 0 := by omega
    rw [hexp, pow_zero, div_one]
    have hch := Nat.choose_mul_factorial_mul_factorial (show p + n ≤ p + q + n by omega)
    have hsub : p + q + n - (p + n) = q := by omega
    rw [hsub] at hch
    have hchQ : (Nat.choose (p + q + n) (p + n) : ℚ) *
        (Nat.factorial (p + n) : ℚ) * (Nat.factorial q : ℚ) =
        (Nat.factorial (p + q + n) : ℚ) := by exact_mod_cast hch
    have hne1 : (Nat.factorial (p + n) : ℚ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial q : ℚ) ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [hlast]
  have hnum_ratio : ∀ i ∈ Finset.range n,
      (Nat.choose (p + q + n) (p + i) : ℚ) =
        (Nat.choose (p + q + n - 1) (p + i) : ℚ) *
          (((p + q + n : ℕ) : ℚ) / ((q + n - i : ℕ) : ℚ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := Nat.choose_mul_factorial_mul_factorial (show p + i ≤ p + q + n by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p + i ≤ p + q + n - 1 by omega)
    have hs1' : p + q + n - (p + i) = q + n - i := by omega
    have hs2' : p + q + n - 1 - (p + i) = q + n - i - 1 := by omega
    rw [hs1'] at h1
    rw [hs2'] at h2
    have hf1 : (p + q + n).factorial = (p + q + n) * (p + q + n - 1).factorial := by
      have : p + q + n = (p + q + n - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hf2 : (q + n - i).factorial = (q + n - i) * (q + n - i - 1).factorial := by
      have : q + n - i = (q + n - i - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have h1Q : (Nat.choose (p + q + n) (p + i) : ℚ) * ((p + i).factorial : ℚ) *
        ((q + n - i : ℕ) : ℚ) * ((q + n - i - 1).factorial : ℚ) =
        ((p + q + n : ℕ) : ℚ) * ((p + q + n - 1).factorial : ℚ) := by
      rw [hf1, hf2] at h1
      have : Nat.choose (p + q + n) (p + i) * (p + i).factorial * (q + n - i) *
          (q + n - i - 1).factorial = (p + q + n) * (p + q + n - 1).factorial := by linarith
      exact_mod_cast this
    have h2Q : (Nat.choose (p + q + n - 1) (p + i) : ℚ) * ((p + i).factorial : ℚ) *
        ((q + n - i - 1).factorial : ℚ) = ((p + q + n - 1).factorial : ℚ) := by
      exact_mod_cast h2
    have hne1 : ((p + i).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : ((q + n - i - 1).factorial : ℚ) ≠ 0 := by positivity
    have hne3 : ((q + n - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne12 : ((p + i).factorial : ℚ) * ((q + n - i - 1).factorial : ℚ) ≠ 0 := mul_ne_zero hne1 hne2
    field_simp
    apply mul_right_cancel₀ hne12
    calc
      (Nat.choose (p + q + n) (p + i) : ℚ) * ((q + n - i : ℕ) : ℚ) *
          (((p + i).factorial : ℚ) * ((q + n - i - 1).factorial : ℚ))
        = (Nat.choose (p + q + n) (p + i) : ℚ) * ((p + i).factorial : ℚ) *
            ((q + n - i : ℕ) : ℚ) * ((q + n - i - 1).factorial : ℚ) := by ring
      _ = ((p + q + n : ℕ) : ℚ) * ((p + q + n - 1).factorial : ℚ) := h1Q
      _ = ((p + q + n : ℕ) : ℚ) * ((Nat.choose (p + q + n - 1) (p + i) : ℚ) *
            ((p + i).factorial : ℚ) * ((q + n - i - 1).factorial : ℚ)) := by rw [← h2Q]
      _ = (Nat.choose (p + q + n - 1) (p + i) : ℚ) * ((p + q + n : ℕ) : ℚ) *
            (((p + i).factorial : ℚ) * ((q + n - i - 1).factorial : ℚ)) := by ring
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hnum_eq :
      (∏ i ∈ Finset.range n, (Nat.choose (p + q + n) (p + i) * Nat.factorial i : ℚ)) =
      (∏ i ∈ Finset.range n, (Nat.choose (p + q + n - 1) (p + i) * Nat.factorial i : ℚ)) *
        ((((p + q + n : ℕ) : ℚ) ^ n) / (∏ i ∈ Finset.range n, ((q + n - i : ℕ) : ℚ))) := by
    have hcongr :
        (∏ i ∈ Finset.range n, (Nat.choose (p + q + n) (p + i) * Nat.factorial i : ℚ)) =
        ∏ i ∈ Finset.range n,
          ((Nat.choose (p + q + n - 1) (p + i) * Nat.factorial i : ℚ) *
            (((p + q + n : ℕ) : ℚ) / ((q + n - i : ℕ) : ℚ))) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hnum_ratio i hi]
      ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_range]
  have hden_eq :
      (∏ i ∈ Finset.range n, (((p + q + n : ℕ) : ℚ) - (i : ℚ)) ^ (n + 1 - i - 1)) =
      (∏ i ∈ Finset.range n, (((p + q + n - 1 : ℕ) : ℚ) - (i : ℚ)) ^ (n - i - 1)) *
        (((p + q + n : ℕ) : ℚ) ^ n) := by
    have href1 := Finset.prod_range_reflect
      (fun i => (((p + q + n : ℕ) : ℚ) - (i : ℚ)) ^ (n + 1 - i - 1)) n
    have href2 := Finset.prod_range_reflect
      (fun i => (((p + q + n - 1 : ℕ) : ℚ) - (i : ℚ)) ^ (n - i - 1)) n
    rw [← href1, ← href2]
    have h1 : (∏ j ∈ Finset.range n,
        (((p + q + n : ℕ) : ℚ) - ((n - 1 - j : ℕ) : ℚ)) ^ (n + 1 - (n - 1 - j) - 1)) =
        ∏ j ∈ Finset.range n, (((p + q + j + 1 : ℕ) : ℚ) ^ (j + 1)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : ((p + q + n : ℕ) : ℚ) - ((n - 1 - j : ℕ) : ℚ) = ((p + q + j + 1 : ℕ) : ℚ) := by
        have : (n - 1 - j : ℕ) + (p + q + j + 1) = p + q + n := by omega
        have : ((n - 1 - j : ℕ) : ℚ) + ((p + q + j + 1 : ℕ) : ℚ) = ((p + q + n : ℕ) : ℚ) := by
          exact_mod_cast this
        linarith
      rw [hsub, show n + 1 - (n - 1 - j) - 1 = j + 1 by omega]
    have h2 : (∏ j ∈ Finset.range n,
        (((p + q + n - 1 : ℕ) : ℚ) - ((n - 1 - j : ℕ) : ℚ)) ^ (n - (n - 1 - j) - 1)) =
        ∏ j ∈ Finset.range n, (((p + q + j : ℕ) : ℚ) ^ j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : ((p + q + n - 1 : ℕ) : ℚ) - ((n - 1 - j : ℕ) : ℚ) = ((p + q + j : ℕ) : ℚ) := by
        have : (n - 1 - j : ℕ) + (p + q + j) = p + q + n - 1 := by omega
        have : ((n - 1 - j : ℕ) : ℚ) + ((p + q + j : ℕ) : ℚ) = ((p + q + n - 1 : ℕ) : ℚ) := by
          exact_mod_cast this
        linarith
      rw [hsub, show n - (n - 1 - j) - 1 = j by omega]
    rw [h1, h2]
    have hshift : (∏ j ∈ Finset.range (n + 1), (((p + q + j : ℕ) : ℚ) ^ j)) =
        ∏ j ∈ Finset.range n, (((p + q + j + 1 : ℕ) : ℚ) ^ (j + 1)) := by
      rw [Finset.prod_range_succ']
      simp only [pow_zero, mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
    rw [← hshift, Finset.prod_range_succ]
  have hfall : (∏ i ∈ Finset.range n, ((q + n - i : ℕ) : ℚ)) * (Nat.factorial q : ℚ) =
      (Nat.factorial (q + n) : ℚ) := by
    have hnat : ∀ k : ℕ, (∏ i ∈ Finset.range k, (q + k - i)) * Nat.factorial q =
        Nat.factorial (q + k) := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ']
        have hcongr : (∏ i ∈ Finset.range m, (q + (m + 1) - (i + 1))) =
            ∏ i ∈ Finset.range m, (q + m - i) := by
          refine Finset.prod_congr rfl fun i _ => by omega
        rw [hcongr, show q + (m + 1) - 0 = q + m + 1 by omega]
        calc
          ((∏ i ∈ Finset.range m, (q + m - i)) * (q + m + 1)) * q.factorial
            = (q + m + 1) * ((∏ i ∈ Finset.range m, (q + m - i)) * q.factorial) := by ring
          _ = (q + m + 1) * (q + m).factorial := by rw [ihm]
          _ = (q + (m + 1)).factorial := by rw [show q + (m + 1) = (q + m) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast hnat n
  have hden0_ne : (∏ i ∈ Finset.range n, (((p + q + n - 1 : ℕ) : ℚ) - (i : ℚ)) ^ (n - i - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine pow_ne_zero _ ?_
    have : (i : ℚ) < ((p + q + n - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : i < p + q + n - 1)
    linarith
  have hpow_ne : (((p + q + n : ℕ) : ℚ) ^ n) ≠ 0 := by
    refine pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hfall_ne : (∏ i ∈ Finset.range n, ((q + n - i : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Nat.cast_ne_zero.mpr (by omega)
  have hfq_ne : (Nat.factorial q : ℚ) ≠ 0 := by positivity
  have hfpn_ne : (Nat.factorial (p + n) : ℚ) ≠ 0 := by positivity
  have hfqn_ne : (Nat.factorial (q + n) : ℚ) ≠ 0 := by positivity
  rw [hnum_eq, hden_eq]
  field_simp
  rw [← hfall]
  ring

private lemma emp_n_5_3 (n : ℕ) : empFormula n 5 3 = macMahon n := by
  unfold empFormula macMahon
  have hs : n + 5 + 3 - 1 = n + 7 := by omega
  simp only [hs, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial]
  have hc0 : Nat.choose (n + 7) (n + 0) = Nat.choose (n + 7) 7 := by
    rw [← Nat.choose_symm (show 7 ≤ n + 7 by omega), show n + 7 - 7 = n + 0 by omega]
  have hc1 : Nat.choose (n + 7) (n + 1) = Nat.choose (n + 7) 6 := by
    rw [← Nat.choose_symm (show 6 ≤ n + 7 by omega), show n + 7 - 6 = n + 1 by omega]
  have hc2 : Nat.choose (n + 7) (n + 2) = Nat.choose (n + 7) 5 := by
    rw [← Nat.choose_symm (show 5 ≤ n + 7 by omega), show n + 7 - 5 = n + 2 by omega]
  rw [hc0, hc1, hc2, choose_7, choose_6, choose_5]
  push_cast
  have h7 : ((n : ℚ) + 7) ≠ 0 := by positivity
  have h6 : ((n : ℚ) + 7 - 1) ≠ 0 := by linarith
  field_simp
  ring

private lemma emp_n_3_5 (n : ℕ) : empFormula n 3 5 = macMahon n := by
  unfold empFormula macMahon
  have hs : n + 3 + 5 - 1 = n + 7 := by omega
  simp only [hs, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial]
  have hc0 : Nat.choose (n + 7) (n + 0) = Nat.choose (n + 7) 7 := by
    rw [← Nat.choose_symm (show 7 ≤ n + 7 by omega), show n + 7 - 7 = n + 0 by omega]
  have hc1 : Nat.choose (n + 7) (n + 1) = Nat.choose (n + 7) 6 := by
    rw [← Nat.choose_symm (show 6 ≤ n + 7 by omega), show n + 7 - 6 = n + 1 by omega]
  have hc2 : Nat.choose (n + 7) (n + 2) = Nat.choose (n + 7) 5 := by
    rw [← Nat.choose_symm (show 5 ≤ n + 7 by omega), show n + 7 - 5 = n + 2 by omega]
  have hc3 : Nat.choose (n + 7) (n + 3) = Nat.choose (n + 7) 4 := by
    rw [← Nat.choose_symm (show 4 ≤ n + 7 by omega), show n + 7 - 4 = n + 3 by omega]
  have hc4 : Nat.choose (n + 7) (n + 4) = Nat.choose (n + 7) 3 := by
    rw [← Nat.choose_symm (show 3 ≤ n + 7 by omega), show n + 7 - 3 = n + 4 by omega]
  rw [hc0, hc1, hc2, hc3, hc4, choose_7, choose_6, choose_5, choose_4, choose_3]
  push_cast
  have h7 : ((n : ℚ) + 7) ≠ 0 := by positivity
  have h6 : ((n : ℚ) + 7 - 1) ≠ 0 := by linarith
  have h5 : ((n : ℚ) + 7 - 2) ≠ 0 := by linarith
  have h4 : ((n : ℚ) + 7 - 3) ≠ 0 := by linarith
  field_simp
  ring

private lemma emp_5_n_3 (n : ℕ) : empFormula 5 n 3 = macMahon n := by
  unfold empFormula macMahon
  have hs : 5 + n + 3 - 1 = n + 7 := by omega
  simp only [hs, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial]
  rw [show 5 + 0 = 5 by rfl, show 5 + 1 = 6 by rfl, show 5 + 2 = 7 by rfl,
    choose_5, choose_6, choose_7]
  push_cast
  have h7 : ((n : ℚ) + 7) ≠ 0 := by positivity
  have h6 : ((n : ℚ) + 7 - 1) ≠ 0 := by linarith
  field_simp
  ring

private lemma emp_3_n_5 (n : ℕ) : empFormula 3 n 5 = macMahon n := by
  unfold empFormula macMahon
  have hs : 3 + n + 5 - 1 = n + 7 := by omega
  simp only [hs, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial]
  rw [show 3 + 0 = 3 by rfl, show 3 + 1 = 4 by rfl, show 3 + 2 = 5 by rfl,
    show 3 + 3 = 6 by rfl, show 3 + 4 = 7 by rfl,
    choose_3, choose_4, choose_5, choose_6, choose_7]
  push_cast
  have h7 : ((n : ℚ) + 7) ≠ 0 := by positivity
  have h6 : ((n : ℚ) + 7 - 1) ≠ 0 := by linarith
  have h5 : ((n : ℚ) + 7 - 2) ≠ 0 := by linarith
  have h4 : ((n : ℚ) + 7 - 3) ≠ 0 := by linarith
  field_simp
  ring

private lemma emp_5_3_n (n : ℕ) : empFormula 5 3 n = macMahon n := by
  induction n with
  | zero =>
    unfold empFormula macMahon
    norm_num
  | succ n ih =>
    rw [empFormula_succ_right 5 3 n (by decide) (by decide), ih]
    have hf1 : (5 + 3 + n).factorial = (n + 8) * (n + 7) * (n + 6) * (5 + n).factorial := by
      have h1 : 5 + 3 + n = (n + 7) + 1 := by omega
      have h2 : n + 7 = (n + 6) + 1 := by omega
      have h3 : n + 6 = (5 + n) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]
      ring
    have hf2 : (3 + n).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
      have h1 : 3 + n = (n + 2) + 1 := by omega
      have h2 : n + 2 = (n + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hf1, hf2]
    unfold macMahon
    push_cast
    have hne1 : ((5 + n).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : (n.factorial : ℚ) ≠ 0 := by positivity
    have hne3 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hne4 : ((n : ℚ) + 2) ≠ 0 := by positivity
    have hne5 : ((n : ℚ) + 3) ≠ 0 := by positivity
    field_simp
    ring

private lemma emp_3_5_n (n : ℕ) : empFormula 3 5 n = macMahon n := by
  induction n with
  | zero =>
    unfold empFormula macMahon
    norm_num
  | succ n ih =>
    rw [empFormula_succ_right 3 5 n (by decide) (by decide), ih]
    have hf1 : (3 + 5 + n).factorial = (n + 8) * (n + 7) * (n + 6) * (5 + n).factorial := by
      have h1 : 3 + 5 + n = (n + 7) + 1 := by omega
      have h2 : n + 7 = (n + 6) + 1 := by omega
      have h3 : n + 6 = (5 + n) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]
      ring
    have hf2 : (3 + n).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
      have h1 : 3 + n = (n + 2) + 1 := by omega
      have h2 : n + 2 = (n + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hf1, hf2]
    unfold macMahon
    push_cast
    have hne1 : ((5 + n).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : (n.factorial : ℚ) ≠ 0 := by positivity
    have hne3 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hne4 : ((n : ℚ) + 2) ≠ 0 := by positivity
    have hne5 : ((n : ℚ) + 3) ≠ 0 := by positivity
    field_simp
    ring

private lemma emp_all (n : ℕ) :
    (a n : ℚ) = empFormula n 5 3 ∧
    (a n : ℚ) = empFormula n 3 5 ∧
    (a n : ℚ) = empFormula 5 n 3 ∧
    (a n : ℚ) = empFormula 5 3 n ∧
    (a n : ℚ) = empFormula 3 n 5 ∧
    (a n : ℚ) = empFormula 3 5 n := by
  rw [a_eq_macMahon n]
  exact ⟨(emp_n_5_3 n).symm, (emp_n_3_5 n).symm, (emp_5_n_3 n).symm,
    (emp_5_3_n n).symm, (emp_3_n_5 n).symm, (emp_3_5_n n).symm⟩

/-! ### Part 4: Control terms and Berselli's generating function -/

private lemma a_val_0 : a 0 = 1 := by
  have h := a_eq_macMahon 0
  rw [show macMahon 0 = (1 : ℚ) by unfold macMahon; norm_num] at h
  exact_mod_cast h

private lemma a_val_1 : a 1 = 56 := by
  have h := a_eq_macMahon 1
  rw [show macMahon 1 = (56 : ℚ) by unfold macMahon; norm_num] at h
  exact_mod_cast h

private lemma a_val_2 : a 2 = 1176 := by
  have h := a_eq_macMahon 2
  rw [show macMahon 2 = (1176 : ℚ) by unfold macMahon; norm_num] at h
  exact_mod_cast h

private lemma a_val_3 : a 3 = 14112 := by
  have h := a_eq_macMahon 3
  rw [show macMahon 3 = (14112 : ℚ) by unfold macMahon; norm_num] at h
  exact_mod_cast h

private lemma a_val_4 : a 4 = 116424 := by
  have h := a_eq_macMahon 4
  rw [show macMahon 4 = (116424 : ℚ) by unfold macMahon; norm_num] at h
  exact_mod_cast h

private lemma a_val_5 : a 5 = 731808 := by
  have h := a_eq_macMahon 5
  rw [show macMahon 5 = (731808 : ℚ) by unfold macMahon; norm_num] at h
  exact_mod_cast h

private lemma alt_sum_choose_pow_eq_zero : ∀ (d m : ℕ), m < d → ∀ x : ℚ,
    ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) * (x - (j : ℚ)) ^ m = 0
  | 0, _, hm, _ => by omega
  | d + 1, m, hm, x => by
    have hsplit :
        ∑ j ∈ Finset.range (d + 2), (-1 : ℚ) ^ j * (Nat.choose (d + 1) j : ℚ) * (x - (j : ℚ)) ^ m =
        (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) * (x - (j : ℚ)) ^ m) -
        (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) *
          ((x - 1) - (j : ℚ)) ^ m) := by
      have hl :
          ∑ j ∈ Finset.range (d + 2), (-1 : ℚ) ^ j * (Nat.choose (d + 1) j : ℚ) * (x - (j : ℚ)) ^ m =
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * ((Nat.choose d k : ℚ) + (Nat.choose d (k + 1) : ℚ)) *
              (x - ((k + 1 : ℕ) : ℚ)) ^ m) + x ^ m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, sub_zero,
          Nat.choose_succ_succ, Nat.cast_add]
      have hr :
          ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) * (x - (j : ℚ)) ^ m =
          (∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m) + x ^ m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, sub_zero]
      have h1 :
          ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * ((Nat.choose d k : ℚ) + (Nat.choose d (k + 1) : ℚ)) *
              (x - ((k + 1 : ℕ) : ℚ)) ^ m =
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d k : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m) +
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hlast :
          ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m =
          ∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : d < d + 1)]
        simp
      have hneg :
          ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d k : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m =
          - ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ k * (Nat.choose d k : ℚ) * ((x - 1) - (k : ℚ)) ^ m := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]
        push_cast
        ring
      rw [hl, hr, h1, hlast, hneg]
      ring
    rw [hsplit]
    by_cases hmd : m < d
    · rw [alt_sum_choose_pow_eq_zero d m hmd x, alt_sum_choose_pow_eq_zero d m hmd (x - 1),
        sub_self]
    · have hmeq : m = d := by omega
      subst hmeq
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ j : ℕ,
          (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ m -
          (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * ((x - 1) - (j : ℚ)) ^ m =
          ∑ r ∈ Finset.range m,
            (- (Nat.choose m r : ℚ) * (-1 : ℚ) ^ (m - r)) *
              ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ r) := by
        intro j
        have hbin : ((x - 1) - (j : ℚ)) ^ m =
            ∑ r ∈ Finset.range (m + 1), (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ) := by
          rw [show (x - 1) - (j : ℚ) = (x - (j : ℚ)) + (-1) by ring, add_pow]
        rw [hbin, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]
        simp only [Nat.cast_one, mul_one]
        have hstep : (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ m -
            (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
              ((∑ r ∈ Finset.range m, (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ)) +
                (x - (j : ℚ)) ^ m) =
            ∑ r ∈ Finset.range m,
              - ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                ((x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ))) := by
          calc
            (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ m -
                (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                  ((∑ r ∈ Finset.range m, (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ)) +
                    (x - (j : ℚ)) ^ m)
              = - ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                  ∑ r ∈ Finset.range m, (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ)) := by
                ring
            _ = ∑ r ∈ Finset.range m,
                  - ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                    ((x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ))) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [hstep]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.mul_sum, alt_sum_choose_pow_eq_zero m r (Finset.mem_range.mp hr) x, mul_zero]

private lemma diff16_macMahon (n : ℕ) :
    ∑ j ∈ Finset.range 17, (-1 : ℚ) ^ j * (Nat.choose 16 j : ℚ) * macMahon (n + 16 - j) = 0 := by
  have hterm : ∀ j ∈ Finset.range 17,
      (-1 : ℚ) ^ j * (Nat.choose 16 j : ℚ) * macMahon (n + 16 - j) =
      (1 / 217728000 : ℚ) *
        (∑ m ∈ Finset.range 16,
          ((-1 : ℚ) ^ j * (Nat.choose 16 j : ℚ) * (((n + 16 : ℕ) : ℚ) - (j : ℚ)) ^ m) *
            ((Polynomial.C 1 * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 *
              (Polynomial.X + 3) ^ 3 * (Polynomial.X + 4) ^ 3 * (Polynomial.X + 5) ^ 3 *
              (Polynomial.X + 6) ^ 2 * (Polynomial.X + 7) : Polynomial ℚ).coeff m)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set P : Polynomial ℚ :=
      Polynomial.C 1 * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 *
      (Polynomial.X + 3) ^ 3 * (Polynomial.X + 4) ^ 3 * (Polynomial.X + 5) ^ 3 *
      (Polynomial.X + 6) ^ 2 * (Polynomial.X + 7)
    have hdeg : P.natDegree ≤ 15 := by
      simp only [P]
      compute_degree!
    have heval : P.eval (((n + 16 : ℕ) : ℚ) - (j : ℚ)) =
        ∑ m ∈ Finset.range 16, P.coeff m * (((n + 16 : ℕ) : ℚ) - (j : ℚ)) ^ m := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (by decide : 15 < 16))]
    have hsub : ((n + 16 - j : ℕ) : ℚ) = ((n + 16 : ℕ) : ℚ) - (j : ℚ) :=
      Nat.cast_sub (by omega)
    have hPval : macMahon (n + 16 - j) = (1 / 217728000 : ℚ) * P.eval (((n + 16 : ℕ) : ℚ) - (j : ℚ)) := by
      unfold macMahon
      rw [hsub]
      simp only [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
      ring
    rw [hPval, heval, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∀ m ∈ Finset.range 16,
      ∑ j ∈ Finset.range 17,
        ((-1 : ℚ) ^ j * (Nat.choose 16 j : ℚ) * (((n + 16 : ℕ) : ℚ) - (j : ℚ)) ^ m) *
          ((Polynomial.C 1 * (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 *
            (Polynomial.X + 3) ^ 3 * (Polynomial.X + 4) ^ 3 * (Polynomial.X + 5) ^ 3 *
            (Polynomial.X + 6) ^ 2 * (Polynomial.X + 7) : Polynomial ℚ).coeff m) = 0 := by
    intro m hm
    rw [← Finset.sum_mul, alt_sum_choose_pow_eq_zero 16 m (Finset.mem_range.mp hm), zero_mul]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma gf_eq :
    gf * (1 - PowerSeries.X) ^ 16 =
      1 + 40 * PowerSeries.X + 400 * PowerSeries.X ^ 2 + 1456 * PowerSeries.X ^ 3 +
        2212 * PowerSeries.X ^ 4 + 1456 * PowerSeries.X ^ 5 + 400 * PowerSeries.X ^ 6 +
        40 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8 := by
  have hpow : (1 - PowerSeries.X : PowerSeries ℤ) ^ 16 =
      ∑ j ∈ Finset.range 17,
        PowerSeries.C ((-1 : ℤ) ^ j * (Nat.choose 16 j : ℤ)) * PowerSeries.X ^ j := by
    rw [show (1 - PowerSeries.X : PowerSeries ℤ) = (-PowerSeries.X) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hnum : (1 + 40 * PowerSeries.X + 400 * PowerSeries.X ^ 2 + 1456 * PowerSeries.X ^ 3 +
      2212 * PowerSeries.X ^ 4 + 1456 * PowerSeries.X ^ 5 + 400 * PowerSeries.X ^ 6 +
      40 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8 : PowerSeries ℤ) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 40 * PowerSeries.X ^ 1 +
      PowerSeries.C 400 * PowerSeries.X ^ 2 + PowerSeries.C 1456 * PowerSeries.X ^ 3 +
      PowerSeries.C 2212 * PowerSeries.X ^ 4 + PowerSeries.C 1456 * PowerSeries.X ^ 5 +
      PowerSeries.C 400 * PowerSeries.X ^ 6 + PowerSeries.C 40 * PowerSeries.X ^ 7 +
      PowerSeries.C 1 * PowerSeries.X ^ 8 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  rw [hpow, hnum]
  ext n
  have hlhs : PowerSeries.coeff n (gf * ∑ j ∈ Finset.range 17,
      PowerSeries.C ((-1 : ℤ) ^ j * (Nat.choose 16 j : ℤ)) * PowerSeries.X ^ j) =
      ∑ j ∈ Finset.range 17,
        (-1 : ℤ) ^ j * (Nat.choose 16 j : ℤ) * (if j ≤ n then (a (n - j) : ℤ) else 0) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm gf, mul_assoc, PowerSeries.coeff_C_mul, mul_comm gf,
      PowerSeries.coeff_X_pow_mul']
    simp [gf]
  have hrhs : ∀ c : ℤ, ∀ k : ℕ,
      PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) = if n = k then c else 0 := by
    intro c k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [hlhs]
  simp only [map_add, hrhs]
  by_cases hn : n < 16
  · have hQ : ∀ m : ℕ, (a m : ℤ) =
        ((m + 1) * (m + 2) ^ 2 * (m + 3) ^ 3 * (m + 4) ^ 3 * (m + 5) ^ 3 * (m + 6) ^ 2 *
          (m + 7) : ℕ) / 217728000 := by
      intro m
      have h := a_eq_macMahon m
      unfold macMahon at h
      have hmul : (a m : ℚ) * 217728000 =
          (((m + 1) * (m + 2) ^ 2 * (m + 3) ^ 3 * (m + 4) ^ 3 * (m + 5) ^ 3 * (m + 6) ^ 2 *
            (m + 7) : ℕ) : ℚ) := by
        rw [h]; push_cast; ring
      have hnat : a m * 217728000 =
          (m + 1) * (m + 2) ^ 2 * (m + 3) ^ 3 * (m + 4) ^ 3 * (m + 5) ^ 3 * (m + 6) ^ 2 *
            (m + 7) := by exact_mod_cast hmul
      have hdiv : a m = ((m + 1) * (m + 2) ^ 2 * (m + 3) ^ 3 * (m + 4) ^ 3 * (m + 5) ^ 3 *
          (m + 6) ^ 2 * (m + 7)) / 217728000 := by
        rw [← hnat, Nat.mul_div_cancel _ (by decide)]
      exact_mod_cast hdiv
    simp_rw [hQ]
    interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
    have hr0 : (if k + 16 = 0 then (1 : ℤ) else 0) + (if k + 16 = 1 then 40 else 0) +
        (if k + 16 = 2 then 400 else 0) + (if k + 16 = 3 then 1456 else 0) +
        (if k + 16 = 4 then 2212 else 0) + (if k + 16 = 5 then 1456 else 0) +
        (if k + 16 = 6 then 400 else 0) + (if k + 16 = 7 then 40 else 0) +
        (if k + 16 = 8 then 1 else 0) = 0 := by
      simp [show k + 16 ≠ 0 by omega, show k + 16 ≠ 1 by omega, show k + 16 ≠ 2 by omega,
        show k + 16 ≠ 3 by omega, show k + 16 ≠ 4 by omega, show k + 16 ≠ 5 by omega,
        show k + 16 ≠ 6 by omega, show k + 16 ≠ 7 by omega, show k + 16 ≠ 8 by omega]
    rw [hr0]
    have hq0 := diff16_macMahon k
    have hcast : ((∑ j ∈ Finset.range 17,
        (-1 : ℤ) ^ j * (Nat.choose 16 j : ℤ) *
          (if j ≤ k + 16 then (a (k + 16 - j) : ℤ) else 0) : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hq0]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjle : j ≤ k + 16 := by omega
      simp only [hjle, ↓reduceIte, a_eq_macMahon]
    exact_mod_cast hcast

end OMA.Proof_oeis_a140901

theorem OMA.solution : type_of% @OMA.S_oeis_a140901.main :=
  ⟨OMA.Proof_oeis_a140901.emp_all, OMA.Proof_oeis_a140901.gf_eq⟩
