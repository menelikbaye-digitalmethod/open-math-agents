import OMAStatements.S_mo_166074

open OMA.S_mo_166074

namespace OMA.X_mo_166074

/-- The cycle on five vertices. -/
def C5 : SimpleGraph (Fin 5) where
  Adj a b := (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

instance : DecidableRel C5.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val))

/-- The path 0 - 1 - 2. -/
def P3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

theorem c5_noindep : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    C5.Adj a b ∨ C5.Adj b c ∨ C5.Adj a c := by decide +kernel

theorem c5_notri : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    ¬ (C5.Adj a b ∧ C5.Adj b c ∧ C5.Adj a c) := by decide +kernel

/-- Edge pattern of a graph on `Fin 5` from ten bits. -/
def tbl : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

def E (x : Fin 10 → Bool) (a b : Fin 5) : Bool :=
  if a = b then false else x (tbl a b)

theorem finite_check : ∀ x : Fin 10 → Bool, ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ((E x a b = true ∧ E x b c = true ∧ E x a c = false) ∨
     (E x a b = false ∧ E x b c = false ∧ E x a c = false) ∨
     (E x a b = true ∧ E x b c = true ∧ E x a c = true)) := by decide +kernel

theorem emb_bot {H : SimpleGraph (Fin 3)} (e : H ↪g (⊥ : SimpleGraph (Fin 5))) :
    ∀ a b, ¬ H.Adj a b := by
  intro a b h
  have := e.map_rel_iff.mpr h
  simp at this

theorem emb_top {H : SimpleGraph (Fin 3)} (e : H ↪g (⊤ : SimpleGraph (Fin 5))) :
    ∀ a b, a ≠ b → H.Adj a b := by
  intro a b hab
  apply e.map_rel_iff.mp
  simp only [SimpleGraph.top_adj]
  exact fun h => hab (e.injective h)

theorem emb_c5 {H : SimpleGraph (Fin 3)} (e : H ↪g C5) :
    ¬ (∀ a b, ¬ H.Adj a b) ∧ ¬ (∀ a b, a ≠ b → H.Adj a b) := by
  have i01 : e 0 ≠ e 1 := fun h => by have := e.injective h; exact absurd this (by decide)
  have i12 : e 1 ≠ e 2 := fun h => by have := e.injective h; exact absurd this (by decide)
  have i02 : e 0 ≠ e 2 := fun h => by have := e.injective h; exact absurd this (by decide)
  constructor
  · intro hb
    rcases c5_noindep _ _ _ i01 i12 i02 with h | h | h
    · exact hb 0 1 (e.map_rel_iff.mp h)
    · exact hb 1 2 (e.map_rel_iff.mp h)
    · exact hb 0 2 (e.map_rel_iff.mp h)
  · intro ht
    exact c5_notri _ _ _ i01 i12 i02 ⟨e.map_rel_iff.mpr (ht 0 1 (by decide)),
      e.map_rel_iff.mpr (ht 1 2 (by decide)), e.map_rel_iff.mpr (ht 0 2 (by decide))⟩

end OMA.X_mo_166074

open OMA.X_mo_166074 in
theorem OMA.solution : type_of% @OMA.S_mo_166074.main := by
  classical
  constructor
  · refine ⟨![P3, ⊥, ⊤], fun G => ?_⟩
    let d : Fin 5 → Fin 5 → Bool := fun a b => decide (G.Adj a b)
    let x : Fin 10 → Bool :=
      ![d 0 1, d 0 2, d 0 3, d 0 4, d 1 2, d 1 3, d 1 4, d 2 3, d 2 4, d 3 4]
    have hE : ∀ a b, E x a b = d a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [E, tbl, x, d, G.adj_comm] <;> exact G.adj_comm _ _
    obtain ⟨a, b, c, hab, hbc, hac, hcase⟩ := finite_check x
    simp only [hE, d, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    let f : Fin 3 → Fin 5 := ![a, b, c]
    have finj : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨0, ⟨⟨⟨f, finj⟩, fun {i j} => ?_⟩⟩⟩
      fin_cases i <;> fin_cases j <;> simp [f, P3, h1, h2, h3, G.adj_comm]
    · refine ⟨1, ⟨⟨⟨f, finj⟩, fun {i j} => ?_⟩⟩⟩
      fin_cases i <;> fin_cases j <;> simp [f, h1, h2, h3, G.adj_comm]
    · refine ⟨2, ⟨⟨⟨f, finj⟩, fun {i j} => ?_⟩⟩⟩
      fin_cases i <;> fin_cases j <;> simp [f, h1, h2, h3, G.adj_comm]
  · rintro t ⟨H, hU⟩
    by_contra hlt
    push_neg at hlt
    by_cases hb : ∃ i, ∀ a b, ¬ (H i).Adj a b
    · obtain ⟨i0, hi0⟩ := hb
      by_cases ht : ∃ i, ∀ a b, a ≠ b → (H i).Adj a b
      · obtain ⟨i1, hi1⟩ := ht
        have hne : i0 ≠ i1 := by
          rintro rfl; exact hi0 0 1 (hi1 0 1 (by decide))
        obtain ⟨i, ⟨e⟩⟩ := hU C5
        have hi : i = i0 ∨ i = i1 := by
          have := i.isLt; have := i0.isLt; have := i1.isLt
          have hv : i0.val ≠ i1.val := fun h => hne (Fin.ext h)
          rcases Nat.lt_or_ge i.val 1 with h | h
          · omega
          · by_cases h0 : i.val = i0.val
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by omega))
        rcases hi with rfl | rfl
        · exact (emb_c5 e).1 hi0
        · exact (emb_c5 e).2 hi1
      · push_neg at ht
        obtain ⟨i, ⟨e⟩⟩ := hU ⊤
        obtain ⟨a, b, hab, hn⟩ := ht i
        exact hn (emb_top e a b hab)
    · push_neg at hb
      obtain ⟨i, ⟨e⟩⟩ := hU ⊥
      obtain ⟨a, b, h⟩ := hb i
      exact emb_bot e a b h
