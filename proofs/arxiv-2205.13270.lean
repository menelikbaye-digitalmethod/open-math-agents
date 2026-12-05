import OMAStatements.S_arxiv_2205_13270

namespace OMA.S_arxiv_2205_13270

/-- A cycle of length at least five has no triangle. -/
theorem cycle_tri (k : ℕ) (hk : 5 ≤ k) (a b c : Fin k)
    (h1 : (SimpleGraph.cycleGraph k).Adj a b) (h2 : (SimpleGraph.cycleGraph k).Adj b c)
    (h3 : (SimpleGraph.cycleGraph k).Adj c a) : False := by
  rw [SimpleGraph.cycleGraph_adj'] at h1 h2 h3
  have key : ∀ x y : Fin k, ((x - y : Fin k).val = x.val - y.val ∧ y.val ≤ x.val) ∨
      ((x - y : Fin k).val = k + x.val - y.val ∧ x.val < y.val) := by
    intro x y
    rcases le_or_gt y x with h | h
    · exact Or.inl ⟨Fin.coe_sub_iff_le.mpr h, h⟩
    · refine Or.inr ⟨?_, h⟩
      have := Fin.coe_sub_iff_lt.mpr h
      omega
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have k1 := key a b
  have k2 := key b a
  have k3 := key b c
  have k4 := key c b
  have k5 := key c a
  have k6 := key a c
  omega

theorem wheel_tri (k : ℕ) (hk : 5 ≤ k) (x y z : Option (Fin k))
    (h1 : (wheel k).Adj x y) (h2 : (wheel k).Adj y z) (h3 : (wheel k).Adj z x) :
    x = none ∨ y = none ∨ z = none := by
  rcases x with _ | a
  · exact Or.inl rfl
  rcases y with _ | b
  · exact Or.inr (Or.inl rfl)
  rcases z with _ | c
  · exact Or.inr (Or.inr rfl)
  exact (cycle_tri k hk a b c h1 h2 h3).elim

theorem wheel_cliqueFree (k : ℕ) (hk : 5 ≤ k) : (wheel k).CliqueFree 4 := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun c => ?_⟩
  have A : ∀ i j : Fin 4, i ≠ j → (wheel k).Adj (c.toHom i) (c.toHom j) :=
    fun i j h => c.toHom.map_adj h
  have N : ∀ i j : Fin 4, i ≠ j → c.toHom i = none → c.toHom j = none → False := by
    intro i j h hi hj
    have h' := A i j h
    rw [hi, hj] at h'
    exact h'
  have T : ∀ i j l : Fin 4, i ≠ j → j ≠ l → l ≠ i →
      c.toHom i = none ∨ c.toHom j = none ∨ c.toHom l = none :=
    fun i j l h1 h2 h3 => wheel_tri k hk _ _ _ (A i j h1) (A j l h2) (A l i h3)
  rcases T 0 1 2 (by decide) (by decide) (by decide) with h | h | h
  · rcases T 1 2 3 (by decide) (by decide) (by decide) with h' | h' | h'
    · exact N 0 1 (by decide) h h'
    · exact N 0 2 (by decide) h h'
    · exact N 0 3 (by decide) h h'
  · rcases T 0 2 3 (by decide) (by decide) (by decide) with h' | h' | h'
    · exact N 1 0 (by decide) h h'
    · exact N 1 2 (by decide) h h'
    · exact N 1 3 (by decide) h h'
  · rcases T 0 1 3 (by decide) (by decide) (by decide) with h' | h' | h'
    · exact N 2 0 (by decide) h h'
    · exact N 2 1 (by decide) h h'
    · exact N 2 3 (by decide) h h'

theorem wheel_colorable (k : ℕ) (hk : 5 ≤ k) : (wheel k).Colorable 4 := by
  let c := SimpleGraph.cycleGraph.tricoloring k (by omega)
  refine ⟨SimpleGraph.Coloring.mk (fun x => x.elim 3 (fun a => (c a).castSucc)) ?_⟩
  intro x y h
  rcases x with _ | a <;> rcases y with _ | b
  · exact h.elim
  · simp only [Option.elim]
    exact (Fin.castSucc_lt_last (c b)).ne'
  · simp only [Option.elim]
    exact (Fin.castSucc_lt_last (c a)).ne
  · simp only [Option.elim]
    intro e
    exact c.valid h (Fin.castSucc_injective _ e)

/-- Clique-freeness pulls back along homomorphisms. -/
theorem cliqueFree_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    {n : ℕ} (h : H.CliqueFree n) : G.CliqueFree n := by
  rw [SimpleGraph.cliqueFree_iff] at h ⊢
  refine ⟨fun c => h.false ⟨f.comp c.toHom, ?_⟩⟩
  exact SimpleGraph.Hom.injective_of_top_hom _

theorem cycle_cliqueFree (k : ℕ) (hk : 5 ≤ k) : (SimpleGraph.cycleGraph k).CliqueFree 3 := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun c => ?_⟩
  refine cycle_tri k hk (c.toHom 0) (c.toHom 1) (c.toHom 2) ?_ ?_ ?_ <;>
    exact c.toHom.map_adj (by decide)

/-- The restriction of the homomorphism to the part not sent to the hub. -/
def rim (k : ℕ) {V : Type*} (G : SimpleGraph V) (φ : G →g wheel k) :
    G.induce {v | φ v ≠ none} →g SimpleGraph.cycleGraph k where
  toFun v := (φ v.1).get (Option.isSome_iff_ne_none.mpr v.2)
  map_rel' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have h' : (wheel k).Adj (φ u) (φ v) := φ.map_adj h
    simp only [Set.mem_ofPred_eq] at hu hv
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hv
    simp only [ha, hb, Option.get_some]
    rw [ha, hb] at h'
    exact h'

end OMA.S_arxiv_2205_13270

open OMA.S_arxiv_2205_13270 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_13270.main := by
  intro k hk hodd V G φ
  have hind : G.IsIndepSet {v | φ v = none} := by
    intro u hu v hv _ hadj
    have h' : (wheel k).Adj (φ u) (φ v) := φ.map_adj hadj
    simp only [Set.mem_ofPred_eq] at hu hv
    rw [hu, hv] at h'
    exact h'
  have hfree : (G.induce {v | φ v ≠ none}).CliqueFree 3 :=
    cliqueFree_of_hom (rim k G φ) (cycle_cliqueFree k hk)
  have hcol : (G.induce {v | φ v ≠ none}).Colorable 3 :=
    ⟨(SimpleGraph.cycleGraph.tricoloring k (by omega)).comp (rim k G φ)⟩
  refine ⟨?_, ?_, hind, ⟨rim k G φ⟩, hcol, hfree⟩
  · obtain ⟨c⟩ := wheel_colorable k hk
    exact ⟨c.comp φ⟩
  · exact cliqueFree_of_hom φ (wheel_cliqueFree k hk)
