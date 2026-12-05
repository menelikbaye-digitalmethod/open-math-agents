import OMAStatements.S_oeis_a005840

namespace A005840D
open OMA.S_oeis_a005840

/-- Index of the unordered pair {i, j} (diagonal entries are unused). -/
def idx : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

def pi1 : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def pi2 : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

theorem idx_symm : ∀ i j : Fin 4, idx i j = idx j i := by decide

theorem idx_surj : ∀ k : Fin 6, idx (pi1 k) (pi2 k) = k ∧ pi1 k ≠ pi2 k := by decide

theorem pi_idx : ∀ i j : Fin 4, i ≠ j →
    (pi1 (idx i j) = i ∧ pi2 (idx i j) = j) ∨ (pi1 (idx i j) = j ∧ pi2 (idx i j) = i) := by decide

def G (b : Fin 6 → Bool) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ b (idx i j) = true
  symm := ⟨fun i j (h : i ≠ j ∧ b (idx i j) = true) => ⟨h.1.symm, by rw [idx_symm]; exact h.2⟩⟩
  loopless := ⟨fun i (h : i ≠ i ∧ b (idx i i) = true) => h.1 rfl⟩

theorem G_adj (b : Fin 6 → Bool) (i j : Fin 4) : (G b).Adj i j ↔ (i ≠ j ∧ b (idx i j) = true) := Iff.rfl

theorem G_injective : Function.Injective G := by
  intro b b' h
  funext k
  obtain ⟨hk, hne⟩ := idx_surj k
  have e : (G b).Adj (pi1 k) (pi2 k) ↔ (G b').Adj (pi1 k) (pi2 k) := by rw [h]
  rw [G_adj, G_adj, hk] at e
  cases hb : b k <;> cases hb' : b' k <;> simp_all

theorem G_surjective : Function.Surjective G := by
  intro H
  classical
  refine ⟨fun k => decide (H.Adj (pi1 k) (pi2 k)), ?_⟩
  ext i j
  rw [G_adj, decide_eq_true_eq]
  constructor
  · rintro ⟨hij, h⟩
    rcases pi_idx i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h; exact h
    · rw [h1, h2] at h; exact h.symm
  · intro h
    refine ⟨H.ne_of_adj h, ?_⟩
    rcases pi_idx i j (H.ne_of_adj h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h
    · rw [h1, h2]; exact h.symm

def D (b : Fin 6 → Bool) : Prop := ∃ v : Fin 4, ∀ w : Fin 4, w ≠ v → b (idx v w) = true

instance : DecidablePred D := fun b =>
  inferInstanceAs (Decidable (∃ v : Fin 4, ∀ w : Fin 4, w ≠ v → b (idx v w) = true))

def condF (b : Fin 6 → Bool) (f : Fin 4 → Fin 4) : Prop :=
  ∀ i : Fin 4, (∀ j : Fin 4, j < i → (f i ≠ f j ∧ b (idx (f i) (f j)) = true)) ∨
    (∀ j : Fin 4, j < i → ¬ (f i ≠ f j ∧ b (idx (f i) (f j)) = true))

instance (b : Fin 6 → Bool) (f : Fin 4 → Fin 4) : Decidable (condF b f) := by
  unfold condF; infer_instance

set_option maxRecDepth 100000 in
theorem D_thr : ∀ b : Fin 6 → Bool, D b → ∃ f : Equiv.Perm (Fin 4), condF b f := by decide +kernel

set_option maxRecDepth 100000 in
theorem card_D : Fintype.card {b : Fin 6 → Bool // D b} = 23 := by decide

theorem exists_adj_of_walk {H : SimpleGraph (Fin 4)} :
    ∀ x y : Fin 4, H.Walk x y → x ≠ y → ∃ u, H.Adj x u := by
  intro x y p hxy
  cases p with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, h⟩

theorem P_iff (b : Fin 6 → Bool) : (IsThreshold (G b) ∧ (G b).Connected) ↔ D b := by
  constructor
  · rintro ⟨⟨σ, hσ⟩, hc⟩
    have hall : ∀ w : Fin 4, w ≠ σ 3 → σ.symm w < 3 := by
      intro w hw
      have h3 : σ.symm w ≠ 3 := by
        intro h3; apply hw; rw [← h3, Equiv.apply_symm_apply]
      revert h3
      generalize σ.symm w = t
      intro h3
      fin_cases t <;> simp_all
    rcases hσ 3 with hd | hi
    · refine ⟨σ 3, fun w hw => ?_⟩
      have := ((G_adj b _ _).mp (hd (σ.symm w) (hall w hw))).2
      rwa [Equiv.apply_symm_apply] at this
    · exfalso
      have h03 : σ 3 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      obtain ⟨p⟩ := hc.preconnected (σ 3) (σ 0)
      obtain ⟨u, hu⟩ := exists_adj_of_walk _ _ p h03
      have hu3 : u ≠ σ 3 := fun h => ((G b).ne_of_adj hu) h.symm
      have := hi (σ.symm u) (hall u hu3)
      rw [Equiv.apply_symm_apply] at this
      exact this hu
  · intro hD
    obtain ⟨f, hc⟩ := D_thr b hD
    refine ⟨⟨f, fun i => ?_⟩, ?_⟩
    · simpa only [G_adj] using hc i
    · obtain ⟨v, hv⟩ := hD
      have r : ∀ x : Fin 4, (G b).Reachable v x := by
        intro x
        by_cases hx : x = v
        · rw [hx]
        · exact SimpleGraph.Adj.reachable ((G_adj b v x).mpr ⟨Ne.symm hx, hv x hx⟩)
      exact ⟨fun x y => (r x).symm.trans (r y)⟩

theorem card4 : Nat.card {H : SimpleGraph (Fin 4) // IsThreshold H ∧ H.Connected} = 23 := by
  have e : {b : Fin 6 → Bool // IsThreshold (G b) ∧ (G b).Connected} ≃
      {H : SimpleGraph (Fin 4) // IsThreshold H ∧ H.Connected} :=
    (Equiv.ofBijective G ⟨G_injective, G_surjective⟩).subtypeEquiv (fun b => Iff.rfl)
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeEquivRight P_iff),
    Nat.card_eq_fintype_card, card_D]

set_option maxRecDepth 100000 in
theorem A285868_three : A285868 3 = 20 := by decide

end A005840D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005840.main) := by
  intro h
  have h4 : _ = OMA.S_oeis_a005840.A285868 3 := h 4 (by norm_num)
  rw [A005840D.card4, A005840D.A285868_three] at h4
  exact absurd h4 (by norm_num)
