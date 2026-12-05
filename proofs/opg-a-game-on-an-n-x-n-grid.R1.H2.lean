import OMAReductions.R_opg_a_game_on_an_n_x_n_grid_R1

/-!
# No first-player win on boards of side 1 to 4

Step `opg-a-game-on-an-n-x-n-grid.R1.H2`.

Second player defends with a pairing: an involution `σ` of the cells such that every square
not yet touched by the second player has a corner `a` with `σ a ≠ a` and `σ a` also a corner.
Whenever the first player takes a cell `a`, the second player answers with `σ a`. Then the first
player never holds both cells of a pair, so never completes a square.

For sides 1, 2 and 3 such a pairing exists on the empty board. On the 4 × 4 board none exists,
but after any first move `c` the second player has a reply `d c` after which a pairing exists.
Both facts are finite checks.
-/

namespace OMA.GridGameH2

open OMA.S_opg_a_game_on_an_n_x_n_grid

variable {n : ℕ}

/-- `a` is a corner of the axis-parallel rectangle with sides `x₁, x₂` and `y₁, y₂`. -/
def Corner (x₁ x₂ y₁ y₂ : Fin n) (a : Cell n) : Prop :=
  (a.1 = x₁ ∨ a.1 = x₂) ∧ (a.2 = y₁ ∨ a.2 = y₂)

/-- Every square either meets `s` or contains both cells of a pair of `σ`. -/
def Covers (σ : Cell n → Cell n) (s : Finset (Cell n)) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : Fin n, x₁ < x₂ → y₁ < y₂ → x₂.val - x₁.val = y₂.val - y₁.val →
    (∃ a, Corner x₁ x₂ y₁ y₂ a ∧ a ∈ s) ∨
    (∃ a, Corner x₁ x₂ y₁ y₂ a ∧ σ a ≠ a ∧ Corner x₁ x₂ y₁ y₂ (σ a))

/-- The pairing invariant, with the first player to move. -/
def PairInv (σ : Cell n → Cell n) (f s : Finset (Cell n)) : Prop :=
  Disjoint f s ∧ (∀ a, σ (σ a) = a) ∧ (∀ a ∈ f, σ a ≠ a → σ a ∈ s) ∧ Covers σ s

/-- The invariant with the second player to move. -/
def PairInvF (σ : Cell n → Cell n) (f s : Finset (Cell n)) : Prop :=
  ¬ HasSquare f ∧ ((∀ c, ¬ Unoccupied c f s) ∨ ∃ d, Unoccupied d f s ∧ PairInv σ f (insert d s))

theorem mem_of_corner {f : Finset (Cell n)} {x₁ x₂ y₁ y₂ : Fin n}
    (h11 : (x₁, y₁) ∈ f) (h12 : (x₁, y₂) ∈ f) (h21 : (x₂, y₁) ∈ f) (h22 : (x₂, y₂) ∈ f) :
    ∀ a, Corner x₁ x₂ y₁ y₂ a → a ∈ f := by
  rintro ⟨a, b⟩ ⟨ha | ha, hb | hb⟩ <;> simp only at ha hb <;> subst ha hb <;> assumption

theorem covers_insert {σ : Cell n → Cell n} {s : Finset (Cell n)} (d : Cell n)
    (h : Covers σ s) : Covers σ (insert d s) := by
  intro x₁ x₂ y₁ y₂ hx hy hd
  rcases h x₁ x₂ y₁ y₂ hx hy hd with ⟨a, ha, has⟩ | h
  · exact Or.inl ⟨a, ha, Finset.mem_insert_of_mem has⟩
  · exact Or.inr h

theorem not_hasSquare {σ : Cell n → Cell n} {f s : Finset (Cell n)} (hI : PairInv σ f s) :
    ¬ HasSquare f := by
  obtain ⟨hdis, -, hpair, hcov⟩ := hI
  rintro ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩
  have hm := mem_of_corner h11 h12 h21 h22
  rcases hcov x₁ x₂ y₁ y₂ hx hy hd with ⟨a, ha, has⟩ | ⟨a, ha, hne, hsa⟩
  · exact Finset.disjoint_left.mp hdis (hm a ha) has
  · exact Finset.disjoint_left.mp hdis (hm _ hsa) (hpair a (hm a ha) hne)

theorem disjoint_insert_insert {f s : Finset (Cell n)} {c d : Cell n} (hdis : Disjoint f s)
    (hcs : c ∉ s) (hd : Unoccupied d (insert c f) s) : Disjoint (insert c f) (insert d s) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases Finset.mem_insert.mp ha with rfl | haf <;> rcases Finset.mem_insert.mp hb with rfl | hbs
  · exact hd.1 (Finset.mem_insert_self _ _)
  · exact hcs hbs
  · exact hd.1 (Finset.mem_insert_of_mem haf)
  · exact Finset.disjoint_left.mp hdis haf hbs

theorem step {σ : Cell n → Cell n} {f s : Finset (Cell n)} {c : Cell n} (hI : PairInv σ f s)
    (hc : Unoccupied c f s) : PairInvF σ (insert c f) s := by
  obtain ⟨hdis, hinv, hpair, hcov⟩ := hI
  obtain ⟨hcf, hcs⟩ := hc
  have hσf : σ c ≠ c → σ c ∉ f := by
    intro hne hmem
    have h1 : σ (σ c) ≠ σ c := by rw [hinv]; exact Ne.symm hne
    have h2 := hpair _ hmem h1
    rw [hinv] at h2
    exact hcs h2
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩
    have hm := mem_of_corner h11 h12 h21 h22
    rcases hcov x₁ x₂ y₁ y₂ hx hy hd with ⟨a, ha, has⟩ | ⟨a, ha, hne, hsa⟩
    · rcases Finset.mem_insert.mp (hm a ha) with rfl | haf
      · exact hcs has
      · exact Finset.disjoint_left.mp hdis haf has
    · rcases Finset.mem_insert.mp (hm a ha) with rfl | haf
      · rcases Finset.mem_insert.mp (hm _ hsa) with h | h
        · exact hne h
        · exact hσf hne h
      · have h3 := hpair a haf hne
        rcases Finset.mem_insert.mp (hm _ hsa) with h | h
        · exact hcs (h ▸ h3)
        · exact Finset.disjoint_left.mp hdis h h3
  · by_cases hne : σ c ≠ c ∧ σ c ∉ s
    · have hd : Unoccupied (σ c) (insert c f) s := by
        refine ⟨?_, hne.2⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hne.1, hσf hne.1⟩
      refine Or.inr ⟨σ c, hd, disjoint_insert_insert hdis hcs hd, hinv, ?_, covers_insert _ hcov⟩
      intro a ha hne'
      rcases Finset.mem_insert.mp ha with rfl | haf
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hpair a haf hne')
    · by_cases hex : ∃ d, Unoccupied d (insert c f) s
      · obtain ⟨d, hd⟩ := hex
        refine Or.inr ⟨d, hd, disjoint_insert_insert hdis hcs hd, hinv, ?_, covers_insert _ hcov⟩
        intro a ha hne'
        rcases Finset.mem_insert.mp ha with rfl | haf
        · refine Finset.mem_insert_of_mem ?_
          by_contra hns
          exact hne ⟨hne', hns⟩
        · exact Finset.mem_insert_of_mem (hpair a haf hne')
      · refine Or.inl ?_
        intro d hd
        exact hex ⟨d, hd⟩

theorem key {t : Bool} {f s : Finset (Cell n)} (h : FirstForcesWin n t f s) :
    (t = true → ∀ σ, PairInv σ f s → False) ∧ (t = false → ∀ σ, PairInvF σ f s → False) := by
  induction h with
  | won hf _ =>
    exact ⟨fun _ _ hI => not_hasSquare hI hf, fun _ _ hI => hI.1 hf⟩
  | firstMove _ _ hc _ ih =>
    exact ⟨fun _ σ hI => ih.2 rfl σ (step hI hc), fun h => absurd h (by simp)⟩
  | secondMove _ _ hex _ ih =>
    refine ⟨fun h => absurd h (by simp), fun _ σ hI => ?_⟩
    rcases hI.2 with hno | ⟨d, hd, hI'⟩
    · obtain ⟨c, hc⟩ := hex
      exact hno c hc
    · exact (ih d hd).1 rfl σ hI'

theorem no_win_of_inv (σ : Cell n → Cell n) (h : PairInv σ ∅ ∅) :
    ¬ FirstForcesWin n true ∅ ∅ :=
  fun hw => (key hw).1 rfl σ h

/-- The cell with index `k`, read as row `k / n` and column `k % n`. -/
def toCell (n : ℕ) (hn : 0 < n) (k : ℕ) : Cell n :=
  (⟨k / n % n, Nat.mod_lt _ hn⟩, ⟨k % n, Nat.mod_lt _ hn⟩)

/-- The index of a cell. -/
def idx (a : Cell n) : ℕ := a.1.val * n + a.2.val

/-- The involution given by a table of indices. -/
def sigOf (n : ℕ) (hn : 0 < n) (t : List ℕ) (a : Cell n) : Cell n := toCell n hn (t.getD (idx a) 0)

theorem no1 : ¬ FirstForcesWin 1 true ∅ ∅ :=
  no_win_of_inv (sigOf 1 (by decide) [0])
    ⟨by decide, by unfold sigOf toCell idx; decide, by unfold sigOf toCell idx; decide,
      by unfold Covers Corner sigOf toCell idx; decide +kernel⟩

theorem no2 : ¬ FirstForcesWin 2 true ∅ ∅ :=
  no_win_of_inv (sigOf 2 (by decide) [1, 0, 2, 3])
    ⟨by decide, by unfold sigOf toCell idx; decide, by unfold sigOf toCell idx; decide,
      by unfold Covers Corner sigOf toCell idx; decide +kernel⟩

theorem no3 : ¬ FirstForcesWin 3 true ∅ ∅ :=
  no_win_of_inv (sigOf 3 (by decide) [1, 0, 6, 7, 5, 4, 2, 3, 8])
    ⟨by decide, by unfold sigOf toCell idx; decide, by unfold sigOf toCell idx; decide,
      by unfold Covers Corner sigOf toCell idx; decide +kernel⟩

/-- On the 4 × 4 board, the second player's reply to a first move at index `k`. -/
def reply4 : List ℕ := [5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]

/-- On the 4 × 4 board, the pairing used after the first move at index `k` and its reply. -/
def tab4 : List (List ℕ) :=
  [[0, 11, 8, 12, 14, 5, 7, 6, 2, 13, 15, 1, 3, 9, 4, 10],
    [2, 1, 0, 15, 12, 5, 7, 6, 13, 11, 14, 9, 4, 8, 10, 3],
    [8, 11, 2, 12, 14, 5, 7, 6, 0, 13, 15, 1, 3, 9, 4, 10],
    [12, 11, 8, 3, 14, 5, 7, 6, 2, 13, 15, 1, 0, 9, 4, 10],
    [8, 3, 7, 1, 4, 5, 14, 2, 0, 13, 11, 10, 15, 9, 6, 12],
    [2, 4, 0, 11, 1, 5, 6, 13, 9, 8, 14, 3, 15, 7, 10, 12],
    [8, 3, 7, 1, 14, 5, 6, 2, 0, 13, 11, 10, 15, 9, 4, 12],
    [8, 3, 6, 1, 14, 5, 2, 7, 0, 13, 11, 10, 15, 9, 4, 12],
    [2, 11, 0, 12, 14, 5, 7, 6, 8, 13, 15, 1, 3, 9, 4, 10],
    [2, 11, 0, 15, 12, 5, 7, 6, 13, 9, 14, 1, 4, 8, 10, 3],
    [3, 11, 8, 0, 12, 5, 7, 6, 2, 13, 10, 1, 4, 9, 15, 14],
    [2, 9, 0, 15, 12, 5, 7, 6, 13, 1, 14, 11, 4, 8, 10, 3],
    [3, 11, 8, 0, 14, 5, 7, 6, 2, 13, 15, 1, 12, 9, 4, 10],
    [2, 11, 0, 15, 12, 5, 7, 6, 9, 8, 14, 1, 4, 13, 10, 3],
    [8, 3, 7, 1, 6, 5, 4, 2, 0, 13, 11, 10, 15, 9, 14, 12],
    [3, 11, 8, 0, 12, 5, 7, 6, 2, 13, 14, 1, 4, 9, 10, 15]]

def d4 (c : Cell 4) : Cell 4 := toCell 4 (by decide) (reply4.getD (idx c) 0)

def sig4 (c : Cell 4) : Cell 4 → Cell 4 := sigOf 4 (by decide) (tab4.getD (idx c) [])

theorem fact4a : ∀ c : Cell 4, ¬ HasSquare (insert c (∅ : Finset (Cell 4))) := by
  unfold HasSquare
  decide +kernel

theorem fact4b : ∀ c : Cell 4, Unoccupied (d4 c) (insert c ∅) ∅ := by
  unfold Unoccupied d4 toCell idx
  decide +kernel

theorem fact4c1 : ∀ c : Cell 4, Disjoint (insert c (∅ : Finset (Cell 4))) (insert (d4 c) ∅) := by
  unfold d4 toCell idx
  decide +kernel

theorem fact4c2 : ∀ c a : Cell 4, sig4 c (sig4 c a) = a := by
  unfold sig4 sigOf toCell idx
  decide +kernel

theorem fact4c3 : ∀ c : Cell 4, ∀ a ∈ (insert c (∅ : Finset (Cell 4))), sig4 c a ≠ a →
    sig4 c a ∈ (insert (d4 c) (∅ : Finset (Cell 4))) := by
  unfold d4 sig4 sigOf toCell idx
  decide +kernel

theorem fact4c4 : ∀ c : Cell 4, Covers (sig4 c) (insert (d4 c) ∅) := by
  unfold Covers Corner d4 sig4 sigOf toCell idx
  decide +kernel

theorem fact4c (c : Cell 4) : PairInv (sig4 c) (insert c ∅) (insert (d4 c) ∅) :=
  ⟨fact4c1 c, fact4c2 c, fact4c3 c, fact4c4 c⟩

theorem fact4 (c : Cell 4) : ¬ HasSquare (insert c (∅ : Finset (Cell 4))) ∧
    Unoccupied (d4 c) (insert c ∅) ∅ ∧
    PairInv (sig4 c) (insert c ∅) (insert (d4 c) ∅) :=
  ⟨fact4a c, fact4b c, fact4c c⟩

theorem no4 : ¬ FirstForcesWin 4 true ∅ ∅ := by
  intro h
  cases h with
  | won hf _ => exact absurd hf (by unfold HasSquare; decide +kernel)
  | @firstMove _ _ c _ _ _ h' =>
    obtain ⟨h1, h2, h3⟩ := fact4 c
    exact (key h').2 rfl (sig4 c) ⟨h1, Or.inr ⟨d4 c, h2, h3⟩⟩

end OMA.GridGameH2

open OMA.GridGameH2 in
theorem OMA.solution : OMA.R_opg_a_game_on_an_n_x_n_grid_R1.H2 := by
  intro x hx
  obtain ⟨hx0, hw⟩ := hx
  by_contra hlt
  push Not at hlt
  interval_cases x
  · exact no1 hw
  · exact no2 hw
  · exact no3 hw
  · exact no4 hw
