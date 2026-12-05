import OMAStatements.S_arxiv_2603_27559

namespace OMA.P_arxiv_2603_27559

open OMA.S_arxiv_2603_27559

abbrev Vertices (n : ℕ) := (Fin 3 × Bool) ⊕ Fin n

def adj {n : ℕ} (opposite extra : Bool) : Vertices n → Vertices n → Prop
  | .inl x, .inl y => x.1 ≠ y.1 ∧
      ((if opposite then x.2 ≠ y.2 else x.2 = y.2) ∨
        (extra = true ∧ ((x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0))))
  | .inl x, .inr y => x.1 = 0 ∧ y.val = 0
  | .inr x, .inl y => y.1 = 0 ∧ x.val = 0
  | .inr x, .inr y => x.val + 1 = y.val ∨ y.val + 1 = x.val

def graph (n : ℕ) (opposite extra : Bool) : SimpleGraph (Vertices n) where
  Adj := adj opposite extra
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · simpa [adj, eq_comm, ne_comm, and_comm, or_comm] using h
    · exact h
    · exact h
    · simpa [adj, or_comm] using h⟩
  loopless := ⟨by intro v; cases v <;> simp [adj]⟩

def flipPair (flip : Fin 3 → Bool) : (Fin 3 × Bool) ≃ (Fin 3 × Bool) where
  toFun x := (x.1, if flip x.1 then !x.2 else x.2)
  invFun x := (x.1, if flip x.1 then !x.2 else x.2)
  left_inv x := by cases h : flip x.1 <;> simp [h]
  right_inv x := by cases h : flip x.1 <;> simp [h]

def flipCore (n : ℕ) (flip : Fin 3 → Bool) : Vertices n ≃ Vertices n :=
  Equiv.sumCongr (flipPair flip) (Equiv.refl _)

lemma twoFold_seed (n : ℕ) :
    TwoFold (graph n false false) (graph n true false) (Equiv.refl _)
      (flipCore n (fun _ => true)) := by
  intro u v
  cases u with
  | inr i => cases v <;> simp [graph, adj, flipCore, flipPair]
  | inl x =>
    cases v with
    | inr j => simp [graph, adj, flipCore, flipPair]
    | inl y =>
      obtain ⟨i, b⟩ := x
      obtain ⟨j, c⟩ := y
      cases b <;> cases c <;> simp [graph, adj, flipCore, flipPair]

lemma no_triangle (n : ℕ) (u v w : Vertices n) :
    (graph n true false).Adj u v → (graph n true false).Adj v w →
      ¬ (graph n true false).Adj w u := by
  intro huv hvw hwu
  rcases u with ⟨i, a⟩ | i <;> rcases v with ⟨j, b⟩ | j <;> rcases w with ⟨k, c⟩ | k
  all_goals simp [graph, adj] at huv hvw hwu
  · cases a <;> cases b <;> cases c <;> simp_all
  all_goals first | solve_by_elim | omega

lemma not_iso (n : ℕ) : ¬ Nonempty (graph n false false ≃g graph n true false) := by
  rintro ⟨e⟩
  let a : Vertices n := .inl (0, false)
  let b : Vertices n := .inl (1, false)
  let c : Vertices n := .inl (2, false)
  have hab : (graph n false false).Adj a b := by simp [graph, adj, a, b]
  have hbc : (graph n false false).Adj b c := by simp [graph, adj, b, c]
  have hca : (graph n false false).Adj c a := by simp [graph, adj, c, a]
  exact no_triangle n (e a) (e b) (e c)
    (e.map_rel_iff.mpr hab) (e.map_rel_iff.mpr hbc) (e.map_rel_iff.mpr hca)

lemma connected (n : ℕ) (hn : 0 < n) (opposite : Bool) :
    (graph n opposite false).Connected := by
  let G := graph n opposite false
  let root : Vertices n := .inr ⟨0, hn⟩
  have pin (i : ℕ) (hi : i < n) : G.Reachable (.inr ⟨i, hi⟩) root := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have hi' : i < n := by omega
      have edge : G.Adj (.inr ⟨i + 1, hi⟩) (.inr ⟨i, hi'⟩) := Or.inr rfl
      exact edge.reachable.trans (ih hi')
  have reach (v : Vertices n) : G.Reachable v root := by
    rcases v with ⟨i, b⟩ | i
    · by_cases h : i = 0
      · exact (show G.Adj (.inl (i, b)) root from ⟨h, rfl⟩).reachable
      · let c : Bool := if opposite then !b else b
        have edge : G.Adj (.inl (i, b)) (.inl (0, c)) := by
          cases opposite <;> cases b <;> simp [G, graph, adj, c, h]
        exact edge.reachable.trans
          (show G.Adj (.inl (0, c)) root from ⟨rfl, rfl⟩).reachable
    · exact pin i i.isLt
  exact { preconnected := fun u v => (reach u).trans (reach v).symm, nonempty := ⟨root⟩ }

lemma unstable (n : ℕ) : Unstable (graph n false true) := by
  let α := flipCore n (fun i => decide (i = 2))
  let β := flipCore n (fun i => decide (i ≠ 2))
  refine ⟨α, β, ?_, ?_⟩
  · intro e
    have h := DFunLike.congr_fun e (.inl (0, false) : Vertices n)
    simp [α, β, flipCore, flipPair] at h
  · intro u v
    rcases u with ⟨i, a⟩ | i <;> rcases v with ⟨j, b⟩ | j
    · fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
        simp [α, β, flipCore, flipPair, graph, adj]
    all_goals simp [α, β, flipCore, flipPair, graph, adj]

end OMA.P_arxiv_2603_27559

open OMA.P_arxiv_2603_27559 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_27559.main := by
  intro n hn
  let k := n - 6
  refine ⟨Vertices k, inferInstance, graph k false false, graph k true false,
    graph k false true, ?_, ⟨_, _, twoFold_seed k⟩, not_iso k, ?_, unstable k⟩
  · simp [Vertices, k]
    omega
  · intro h
    have hk : 0 < k := by dsimp [k]; omega
    exact ⟨connected k hk false, connected k hk true⟩
