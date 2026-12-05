import OMAReductions.R_oeis_a022558_R1_H2_R1

-- Step oeis-a022558.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a022558.R1.H2.R1
-- Credit: @shtorin

namespace A022558H2

open Equiv

/-- Insert value `b` at position `a`, keeping the relative order of the other entries. -/
def ins {n : ℕ} (a b : Fin (n + 1)) (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' a).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' b).symm)

/-- Delete position `a` (whose value is `b`) and standardize. -/
def del {n : ℕ} (a b : Fin (n + 1)) (τ : Perm (Fin (n + 1))) : Perm (Fin n) :=
  Equiv.removeNone ((finSuccEquiv' a).symm.trans (τ.trans (finSuccEquiv' b)))

lemma ins_at {n : ℕ} (a b : Fin (n + 1)) (σ : Perm (Fin n)) : ins a b σ a = b := by
  simp [ins, finSuccEquiv'_at, finSuccEquiv'_symm_none]

lemma ins_succAbove {n : ℕ} (a b : Fin (n + 1)) (σ : Perm (Fin n)) (i : Fin n) :
    ins a b σ (a.succAbove i) = b.succAbove (σ i) := by
  simp [ins, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

lemma ins_del {n : ℕ} (a b : Fin (n + 1)) (τ : Perm (Fin (n + 1))) (h : τ a = b) :
    ins a b (del a b τ) = τ := by
  ext1 x
  rcases Fin.eq_self_or_eq_succAbove a x with rfl | ⟨i, rfl⟩
  · rw [ins_at, h]
  · rw [ins_succAbove]
    have hne : τ (a.succAbove i) ≠ b := by
      rw [← h]
      exact fun he => Fin.succAbove_ne a i (τ.injective he)
    have hsome : ∃ y, ((finSuccEquiv' a).symm.trans (τ.trans (finSuccEquiv' b))) (some i) = some y := by
      simp only [Equiv.trans_apply, finSuccEquiv'_symm_some]
      cases hc : finSuccEquiv' b (τ (a.succAbove i)) with
      | none => exact absurd ((finSuccEquiv'_eq_none).1 hc).symm hne
      | some y => exact ⟨y, rfl⟩
    have key := Equiv.removeNone_some _ hsome
    simp only [Equiv.trans_apply, finSuccEquiv'_symm_some] at key
    unfold del
    rw [← finSuccEquiv'_symm_some, key, Equiv.symm_apply_apply]

lemma del_ins {n : ℕ} (a b : Fin (n + 1)) (σ : Perm (Fin n)) : del a b (ins a b σ) = σ := by
  have : ((finSuccEquiv' a).symm.trans ((ins a b σ).trans (finSuccEquiv' b))) =
      Equiv.optionCongr σ := by
    ext1 x; simp [ins]
  unfold del
  rw [this, Equiv.removeNone_optionCongr]

/-- Positions `a` with value `b` removed: an equivalence of subtypes. -/
def subEquiv {n : ℕ} (a b : Fin (n + 1)) (P : Perm (Fin (n + 1)) → Prop) (Q : Perm (Fin n) → Prop)
    (hPQ : ∀ σ, P (ins a b σ) ↔ Q σ) :
    {τ : Perm (Fin (n + 1)) // τ a = b ∧ P τ} ≃ {σ : Perm (Fin n) // Q σ} where
  toFun τ := ⟨del a b τ.1, (hPQ _).1 (by rw [ins_del a b τ.1 τ.2.1]; exact τ.2.2)⟩
  invFun σ := ⟨ins a b σ.1, ins_at a b σ.1, (hPQ _).2 σ.2⟩
  left_inv τ := Subtype.ext (ins_del a b τ.1 τ.2.1)
  right_inv σ := Subtype.ext (del_ins a b σ.1)

open OMA.S_oeis_a022558

lemma avoid_of_ins {n k : ℕ} (a b : Fin (n + 1)) (σ : Perm (Fin n)) (pat : Fin k → ℕ)
    (h : AvoidsPattern (ins a b σ) pat) : AvoidsPattern σ pat := by
  rintro ⟨pos, hpos⟩
  apply h
  refine ⟨pos.trans (Fin.succAboveOrderEmb a), fun i j => ?_⟩
  show ins a b σ (a.succAbove (pos i)) < ins a b σ (a.succAbove (pos j)) ↔ _
  rw [ins_succAbove, ins_succAbove, Fin.succAbove_lt_succAbove_iff]
  exact hpos i j

lemma avoid_ins_of {n k : ℕ} (a b : Fin (n + 1)) (σ : Perm (Fin n)) (pat : Fin k → ℕ)
    (hσ : AvoidsPattern σ pat)
    (hno : ∀ pos : Fin k ↪o Fin (n + 1),
      (∀ i j, ins a b σ (pos i) < ins a b σ (pos j) ↔ pat i < pat j) → ∀ i, pos i ≠ a) :
    AvoidsPattern (ins a b σ) pat := by
  rintro ⟨pos, hpos⟩
  have hne := hno pos hpos
  choose q hq using fun i => Fin.exists_succAbove_eq (hne i)
  have hmono : StrictMono q := by
    intro i j hij
    have := pos.strictMono hij
    rw [← hq i, ← hq j] at this
    exact Fin.succAbove_lt_succAbove_iff.1 this
  apply hσ
  refine ⟨OrderEmbedding.ofStrictMono q hmono, fun i j => ?_⟩
  have := hpos i j
  rw [← hq i, ← hq j, ins_succAbove, ins_succAbove, Fin.succAbove_lt_succAbove_iff] at this
  exact this

/-- An occurrence never uses the last position when that position holds one of the two smallest
values and the pattern's last entry sits above two other entries. -/
lemma no_last {n k : ℕ} (τ : Perm (Fin (n + 1))) (hτ : (τ (Fin.last n)).val ≤ 1)
    (pat : Fin (k + 1) → ℕ) (j₁ j₂ : Fin (k + 1)) (hj : j₁ ≠ j₂)
    (h₁ : pat j₁ < pat (Fin.last k)) (h₂ : pat j₂ < pat (Fin.last k))
    (pos : Fin (k + 1) ↪o Fin (n + 1)) (hpos : ∀ i j, τ (pos i) < τ (pos j) ↔ pat i < pat j) :
    ∀ i, pos i ≠ Fin.last n := by
  intro i hi
  have hil : i = Fin.last k := by
    by_contra hne
    have := pos.strictMono (Fin.lt_last_iff_ne_last.2 hne)
    rw [hi] at this
    exact (Fin.le_last _).not_gt this
  subst hil
  have a₁ := (hpos j₁ (Fin.last k)).2 h₁
  have a₂ := (hpos j₂ (Fin.last k)).2 h₂
  rw [hi, Fin.lt_def] at a₁ a₂
  have heq : τ (pos j₁) = τ (pos j₂) := Fin.ext (by omega)
  exact hj (pos.injective (τ.injective heq))

/-- An occurrence never uses the first position when it holds the value `0` and the pattern's
first entry sits above some other entry. -/
lemma no_first {n k : ℕ} (τ : Perm (Fin (n + 1))) (hτ : τ 0 = 0)
    (pat : Fin (k + 1) → ℕ) (j : Fin (k + 1)) (h : pat j < pat 0)
    (pos : Fin (k + 1) ↪o Fin (n + 1)) (hpos : ∀ i j, τ (pos i) < τ (pos j) ↔ pat i < pat j) :
    ∀ i, pos i ≠ 0 := by
  intro i hi
  have hi0 : i = 0 := by
    by_contra hne
    have := pos.strictMono (Fin.pos_iff_ne_zero.2 hne)
    rw [hi] at this
    exact (Fin.zero_le _).not_gt this
  subst hi0
  have := (hpos j 0).2 h
  rw [hi, hτ] at this
  exact (Fin.zero_le _).not_gt this

/-- Avoids both patterns. -/
def C {n : ℕ} (p : Perm (Fin n)) : Prop :=
  AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3]

/-- The first `w` entries increase. -/
def Inc {n : ℕ} (w : ℕ) (p : Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → j.val < w → p i < p j

lemma C_ins_last {n : ℕ} (b : Fin (n + 1)) (hb : b.val ≤ 1) (σ : Perm (Fin n)) :
    C (ins (Fin.last n) b σ) ↔ C σ := by
  have hl : (ins (Fin.last n) b σ (Fin.last n)).val ≤ 1 := by rw [ins_at]; exact hb
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨avoid_of_ins _ _ _ _ h₁, avoid_of_ins _ _ _ _ h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨avoid_ins_of _ _ _ _ h₁ fun pos hpos =>
        no_last _ hl ![2, 1, 4, 3] 0 1 (by decide) (by decide) (by decide) pos hpos,
      avoid_ins_of _ _ _ _ h₂ fun pos hpos =>
        no_last _ hl ![4, 1, 5, 2, 6, 3] 1 3 (by decide) (by decide) (by decide) pos hpos⟩

lemma C_ins_zero {n : ℕ} (σ : Perm (Fin n)) : C (ins 0 0 σ) ↔ C σ := by
  have h0 : ins 0 0 σ 0 = 0 := ins_at _ _ _
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨avoid_of_ins _ _ _ _ h₁, avoid_of_ins _ _ _ _ h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨avoid_ins_of _ _ _ _ h₁ fun pos hpos =>
        no_first _ h0 ![2, 1, 4, 3] 1 (by decide) pos hpos,
      avoid_ins_of _ _ _ _ h₂ fun pos hpos =>
        no_first _ h0 ![4, 1, 5, 2, 6, 3] 1 (by decide) pos hpos⟩

lemma inc_ins_last {n : ℕ} (b : Fin (n + 1)) (σ : Perm (Fin n)) (w : ℕ) (hw : w ≤ n) :
    Inc w (ins (Fin.last n) b σ) ↔ Inc w σ := by
  constructor
  · intro h i j hij hjw
    have := h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij) (by simpa using hjw)
    rwa [← Fin.succAbove_last, ins_succAbove, ins_succAbove,
      Fin.succAbove_lt_succAbove_iff] at this
  · intro h i j hij hjw
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_of_val_ne (by simp; omega) :
      j ≠ Fin.last n)
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_of_val_ne (by
      simp [Fin.lt_def] at hij ⊢; omega) : i ≠ Fin.last n)
    rw [← Fin.succAbove_last, ins_succAbove, ins_succAbove, Fin.succAbove_lt_succAbove_iff]
    exact h i' j' (Fin.castSucc_lt_castSucc_iff.1 hij) (by simpa using hjw)

lemma inc_ins_zero {n : ℕ} (σ : Perm (Fin n)) (w : ℕ) :
    Inc w (ins 0 0 σ) ↔ Inc (w - 1) σ := by
  constructor
  · intro h i j hij hjw
    have := h i.succ j.succ (Fin.succ_lt_succ_iff.2 hij) (by simp; omega)
    rwa [← Fin.succAbove_zero, ins_succAbove, ins_succAbove,
      Fin.succAbove_lt_succAbove_iff] at this
  · intro h i j hij hjw
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
    induction i using Fin.cases with
    | zero =>
      rw [ins_at, ← Fin.succAbove_zero, ins_succAbove, Fin.succAbove_zero]
      exact Fin.succ_pos _
    | succ i' =>
      rw [← Fin.succAbove_zero, ins_succAbove, ins_succAbove, Fin.succAbove_lt_succAbove_iff]
      exact h i' j' (Fin.succ_lt_succ_iff.1 hij) (by simp at hjw; omega)

lemma card_split {α : Type} [Finite α] (P R : α → Prop) :
    Nat.card {x // P x} = Nat.card {x // P x ∧ ¬ R x} + Nat.card {x // P x ∧ R x} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (fun y : {x // P x} => R y.1)), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P R),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => ¬ R x)), add_comm]

lemma U0 (m w : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : N = 0 + 1 + m) :
    Nat.card {p : Perm (Fin N) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin N, i.val = 0 + m → (p i).val = 0) ∧
          (∀ i j : Fin N, i < j → (p i).val < 0 → (p j).val < 0 → p i < p j) ∧
          (0 < 0 → ∀ i : Fin N, i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ N ∧ ∀ i j : Fin N, i < j → j.val < w → p i < p j} =
      Nat.card {p : Perm (Fin m) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ m ∧ ∀ i j : Fin m, i < j → j.val < w → p i < p j} := by
  obtain rfl : N = m + 1 := by omega
  refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans
    ((subEquiv (Fin.last m) 0 (fun τ => C τ ∧ w ≤ m + 1 ∧ Inc w τ)
      (fun σ => C σ ∧ w ≤ m ∧ Inc w σ) ?_).trans (Equiv.subtypeEquivRight ?_)))
  · intro p
    constructor
    · rintro ⟨h₁, h₂, hl, -, -, hw, hinc⟩
      exact ⟨Fin.ext (hl _ (by simp)), ⟨h₁, h₂⟩, hw, hinc⟩
    · rintro ⟨hl, ⟨h₁, h₂⟩, hw, hinc⟩
      refine ⟨h₁, h₂, fun i hi => ?_, fun i j _ h => absurd h (Nat.not_lt_zero _),
        fun h => absurd h (lt_irrefl 0), hw, hinc⟩
      have : i = Fin.last m := Fin.ext (by simp; omega)
      rw [this, hl]; rfl
  · intro σ
    rw [C_ins_last _ (by simp) σ]
    by_cases hw : w ≤ m
    · rw [inc_ins_last _ _ _ hw]
      exact ⟨fun h => ⟨h.1, hw, h.2.2⟩, fun h => ⟨h.1, by omega, h.2.2⟩⟩
    · constructor
      · rintro ⟨-, hw1, hinc⟩
        exfalso
        have := hinc 0 (Fin.last m) (by simp [Fin.lt_def]; omega) (by simp; omega)
        rw [ins_at] at this
        exact Fin.not_lt_zero _ this
      · rintro ⟨-, hw', -⟩
        exact absurd hw' hw
  · intro σ
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

lemma U1 (m w : ℕ) (N : ℕ) (hN : N = 1 + 1 + m) :
    Nat.card {p : Perm (Fin N) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin N, i.val = 1 + m → (p i).val = 1) ∧
          (∀ i j : Fin N, i < j → (p i).val < 1 → (p j).val < 1 → p i < p j) ∧
          (0 < 1 → ∀ i : Fin N, i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ N ∧ ∀ i j : Fin N, i < j → j.val < w → p i < p j} =
      Nat.card {σ : Perm (Fin (m + 1)) // (C σ ∧ w ≤ m + 1 ∧ Inc w σ) ∧ ¬ σ 0 = 0} := by
  obtain rfl : N = m + 1 + 1 := by omega
  refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans
    ((subEquiv (Fin.last (m + 1)) 1 (fun τ => C τ ∧ τ 0 ≠ 0 ∧ w ≤ m + 2 ∧ Inc w τ)
      (fun σ => (C σ ∧ w ≤ m + 1 ∧ Inc w σ) ∧ ¬ σ 0 = 0) ?_)))
  · intro p
    constructor
    · rintro ⟨h₁, h₂, hl, -, h0, hw, hinc⟩
      refine ⟨Fin.ext ?_, ⟨h₁, h₂⟩, fun h => h0 one_pos 0 rfl (by rw [h]; rfl), hw, hinc⟩
      rw [hl _ (by simp; omega)]; simp
    · rintro ⟨hl, ⟨h₁, h₂⟩, h0, hw, hinc⟩
      refine ⟨h₁, h₂, fun i hi => ?_, fun i j hij hi hj => ?_, fun _ i hi => ?_, hw, hinc⟩
      · have : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
        rw [this, hl]; simp
      · exact absurd (p.injective (Fin.ext (by omega))) hij.ne
      · have : i = 0 := Fin.ext hi
        rw [this]
        exact fun h => h0 (Fin.ext h)
  · intro σ
    have hz : ins (Fin.last (m + 1)) 1 σ 0 = (1 : Fin (m + 2)).succAbove (σ 0) := by
      rw [← ins_succAbove, Fin.succAbove_last]; rfl
    have hz' : ins (Fin.last (m + 1)) 1 σ 0 ≠ 0 ↔ ¬ σ 0 = 0 := by
      rw [hz, Ne, Fin.succAbove_eq_zero_iff (by simp)]
    rw [C_ins_last _ (by simp) σ, hz']
    by_cases hw : w ≤ m + 1
    · rw [inc_ins_last _ _ _ hw]
      exact ⟨fun h => ⟨⟨h.1, hw, h.2.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, by omega, h.1.2.2⟩⟩
    · constructor
      · rintro ⟨-, h0, hw1, hinc⟩
        exfalso
        have := hinc 0 (Fin.last (m + 1)) (by simp [Fin.lt_def])
          (by simp; omega)
        rw [ins_at] at this
        rw [← hz'] at h0
        exact h0 (Fin.ext (by rw [Fin.lt_def] at this; simp at this; omega))
      · rintro ⟨⟨-, hw', -⟩, -⟩
        exact absurd hw' hw

lemma U_zero (m w : ℕ) :
    Nat.card {σ : Perm (Fin (m + 1)) // (C σ ∧ w ≤ m + 1 ∧ Inc w σ) ∧ σ 0 = 0} =
      Nat.card {p : Perm (Fin m) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w - 1 ≤ m ∧ ∀ i j : Fin m, i < j → j.val < w - 1 → p i < p j} := by
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun σ => and_comm).trans
    ((subEquiv 0 0 (fun τ => C τ ∧ w ≤ m + 1 ∧ Inc w τ)
      (fun σ => AvoidsPattern σ ![2, 1, 4, 3] ∧ AvoidsPattern σ ![4, 1, 5, 2, 6, 3] ∧
        w - 1 ≤ m ∧ Inc (w - 1) σ) ?_)))
  intro σ
  rw [C_ins_zero, inc_ins_zero]
  exact ⟨fun h => ⟨h.1.1, h.1.2, by omega, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, by omega, h.2.2.2⟩⟩

theorem solution :
  ∀ (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ),
    (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1)) := by
  intro h u hh hu m w hm
  constructor
  · rw [hu, hh]
    exact_mod_cast U0 m w hm _ rfl
  · rw [hu, hh, hh, U1 m w _ rfl, ← U_zero m w]
    have hs := card_split (α := Perm (Fin (m + 1)))
      (fun σ => C σ ∧ w ≤ m + 1 ∧ Inc w σ) (fun σ => σ 0 = 0)
    have he : Nat.card {p : Perm (Fin (m + 1)) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ m + 1 ∧ ∀ i j : Fin (m + 1), i < j → j.val < w → p i < p j} =
        Nat.card {σ : Perm (Fin (m + 1)) // C σ ∧ w ≤ m + 1 ∧ Inc w σ} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun σ => by simp only [C, Inc, and_assoc])
    rw [he, hs]
    push_cast
    ring

end A022558H2

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H2 := A022558H2.solution
