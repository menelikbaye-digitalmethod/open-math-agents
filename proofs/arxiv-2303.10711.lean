import OMAStatements.S_arxiv_2303_10711

open OMA.S_arxiv_2303_10711

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_10711.main) := by
  intro h
  let a : Fin 1 → ℕ := fun _ => 0
  let R : (signature a).Relations 0 := ⟨0, rfl⟩
  let φ : (signature a).Formula Unit :=
    FirstOrder.Language.Relations.formula R (fun i => Fin.elim0 i)
  have key : ∀ n, 1 ≤ n → degree φ n = 1/2 := by
    intro n hn
    let T : Bool → Table a n := fun b _ _ => b
    have hT : ∀ M : Table a n, ∃ b, M = T b := by
      intro M
      refine ⟨M 0 (fun j => Fin.elim0 j), ?_⟩
      funext i x
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show M 0 x = M 0 _
      congr 1
      funext j
      exact Fin.elim0 j
    have univ : (Finset.univ : Finset (Table a n)) = {T true, T false} := by
      ext M
      obtain ⟨b, rfl⟩ := hT M
      cases b <;> simp
    have ne : T true ≠ T false := by
      intro hc
      have := congrFun (congrFun hc 0) (fun j => Fin.elim0 j)
      exact Bool.noConfusion this
    have ext : ∀ b, extent φ (T b) = if b = true then n else 0 := by
      intro b
      letI := interpretation (T b)
      have hr : ∀ v : Unit → Fin n, φ.Realize v ↔ b = true := by
        intro v
        refine FirstOrder.Language.Formula.realize_rel.trans ?_
        exact Iff.rfl
      unfold extent
      cases b <;> simp [hr]
    unfold degree
    rw [← Finset.card_univ, univ, Finset.sum_pair ne, Finset.card_pair ne, ext, ext]
    have h2 : n < 2 * n := by omega
    simp [h2]
  have t : Filter.Tendsto (degree φ) Filter.atTop (nhds (1/2)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => (key n hn).symm⟩)
  rcases h 1 a (fun _ => Nat.zero_ne_one) φ with h0 | h0
  · have := tendsto_nhds_unique t h0
    norm_num at this
  · have := tendsto_nhds_unique t h0
    norm_num at this
