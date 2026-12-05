import OMAStatements.S_mo_507114

open OMA.S_mo_507114 Finset

private lemma trans_cases {A : Type} [PartialOrder A] {x y p q : A}
    (h : Relation.TransGen (fun a b => a ≤ b ∨ (a = x ∧ b = y)) p q) :
    p ≤ q ∨ (p ≤ x ∧ y ≤ q) := by
  induction h with
  | single h => rcases h with h | ⟨rfl, rfl⟩; exact Or.inl h; exact Or.inr ⟨le_rfl, le_rfl⟩
  | tail _ h ih =>
    rcases h with h | ⟨rfl, rfl⟩
    · exact ih.elim (fun e => Or.inl (e.trans h)) (fun e => Or.inr ⟨e.1, e.2.trans h⟩)
    · exact Or.inr ⟨ih.elim id And.left, le_rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_507114.main := by
  classical
  intro n
  have lower : ∀ k, (∃ (A : Type) (P : PartialOrder A) (B : Finset (A × A)),
      Finite A ∧ Nat.card A = n ∧ blocking P.le B ∧ B.card = k) → Nat.clog 2 n ≤ k := by
    rintro k ⟨A, P, B, _, rfl, ⟨miss, cov⟩, rfl⟩
    let code (x : A) : Set B := {e | e.1.1 ≤ x}
    have refl_le {x y : A} (hxy : code x ⊆ code y) : x ≤ y := by
      by_contra h
      obtain ⟨e, he, hp⟩ := cov x y h
      obtain ⟨h1, h2⟩ := (trans_cases hp).resolve_left (miss e he)
      exact miss e he ((hxy (show (⟨e, he⟩ : B) ∈ code x from h1)).trans h2)
    apply Nat.clog_le_of_le_pow
    simpa [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective code fun x y e => le_antisymm (refl_le e.le) (refl_le e.ge)
  have fam : ∀ {t k : ℕ} (F : Finset (Finset (Fin t))), F.card = n →
      ∀ (p q : Fin k → Finset (Fin t)),
        (∀ i, p i ∈ F ∧ q i ∈ F ∧ ¬ p i ⊆ q i) →
        (∀ x ∈ F, ∀ y ∈ F, ¬ x ⊆ y → ∃ i, p i ⊆ x ∧ y ⊆ q i) →
        ∃ z, (∃ (A : Type) (P : PartialOrder A) (B : Finset (A × A)),
          Finite A ∧ Nat.card A = n ∧ blocking P.le B ∧ B.card = z) ∧ z ≤ k := by
    intro t k F hF p q hg hc
    let e (i : Fin k) : F × F := (⟨p i, (hg i).1⟩, ⟨q i, (hg i).2.1⟩)
    let B := univ.image e
    refine ⟨B.card, ⟨F, inferInstance, B, inferInstance, by simpa [Nat.card_eq_fintype_card] using hF,
      ⟨?_, ?_⟩, rfl⟩, by simpa [B] using card_image_le (f := e) (s := univ)⟩
    · intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact (hg i).2.2
    · intro x y hxy
      obtain ⟨i, hi, hj⟩ := hc x.1 x.2 y.1 y.2 hxy
      exact ⟨e i, mem_image_of_mem _ (mem_univ _),
        ((Relation.TransGen.single (r := fun a b : F => a ≤ b ∨ a = x ∧ b = y) (Or.inl hi)).tail
          (Or.inr ⟨rfl, rfl⟩)).tail (Or.inl hj)⟩
  have upper : ∃ z, (∃ (A : Type) (P : PartialOrder A) (B : Finset (A × A)),
      Finite A ∧ Nat.card A = n ∧ blocking P.le B ∧ B.card = z) ∧ z ≤ Nat.clog 2 n := by
    by_cases h6 : n < 6
    · interval_cases n
      · exact fam (t := 0) (k := 0) ∅ (by decide) Fin.elim0 Fin.elim0 (by decide) (by decide)
      · exact fam (t := 0) (k := 0) {∅} (by decide) Fin.elim0 Fin.elim0 (by decide) (by decide)
      · exact fam (t := 1) (k := 1) {∅, {0}} (by decide) ![{0}] ![∅] (by decide) (by decide)
      · exact fam (t := 2) (k := 2) {∅, {0}, {1}} (by decide) ![{0}, {1}] ![{1}, {0}] (by decide) (by decide)
      · exact fam (t := 2) (k := 2) {∅, {0}, {1}, {0, 1}} (by decide) ![{0}, {1}] ![{1}, {0}] (by decide) (by decide)
      · exact fam (t := 3) (k := 3) {∅, {0}, {1}, {0, 1}, {0, 1, 2}} (by decide)
          ![{0}, {1}, {0, 1, 2}] ![{1}, {0}, {0, 1}] (by decide) (by decide)
    · set k := Nat.clog 2 n
      have h2k : 2 * k ≤ n := by
        by_cases hk : k < 4
        · omega
        · have hdb : ∀ m ≥ 4, 2 * m ≤ 2 ^ (m - 1) := fun m hm => by
            induction m, hm using Nat.le_induction with
            | base => decide
            | succ m hm ih => rw [show m + 1 - 1 = m - 1 + 1 by omega, pow_succ]; omega
          exact (hdb k (by omega)).trans (Nat.le_of_lt (Nat.pow_pred_clog_lt_self (by decide) (by omega)))
      let p (i : Fin k) : Finset (Fin k) := {i}
      let q (i : Fin k) : Finset (Fin k) := univ.erase i
      let I := univ.image p ∪ univ.image q
      have hI : I.card ≤ n := (card_union_le _ _).trans (by
        have hp : (univ.image p).card ≤ k := by simpa using card_image_le (f := p) (s := univ)
        have hq : (univ.image q).card ≤ k := by simpa using card_image_le (f := q) (s := univ)
        omega)
      obtain ⟨F, hsub, -, hF⟩ := exists_subsuperset_card_eq (subset_univ I) hI
        (by simpa using Nat.le_pow_clog (by decide) n)
      exact fam F hF p q
        (fun i => ⟨hsub (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
          hsub (mem_union_right _ (mem_image_of_mem _ (mem_univ i))), by simp [p, q]⟩)
        (fun x _ y _ hxy => let ⟨i, hix, hiy⟩ := not_subset.mp hxy
          ⟨i, singleton_subset_iff.mpr hix, fun j hj => mem_erase.mpr ⟨fun e => hiy (e ▸ hj), mem_univ _⟩⟩)
  obtain ⟨z, hz, hle⟩ := upper
  exact ⟨le_antisymm hle (lower z hz) ▸ hz, fun k hk => lower k hk⟩
