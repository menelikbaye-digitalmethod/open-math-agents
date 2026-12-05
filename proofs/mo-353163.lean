import OMAStatements.S_mo_353163

open OMA.S_mo_353163

private def seed : Fin 4 → ℕ := ![241063, 898270, 902713, 888519]

private def orbitAdj (t : Fin 11) (i j : Fin 4) : Bool :=
  decide (i ≠ j ∧
    1 < Nat.gcd ((collatzStep^[t.val]) (seed i)) ((collatzStep^[t.val]) (seed j)))

private theorem orbitAdj_iff (t : Fin 11) (i j : Fin 4) :
    orbitAdj t i j = true ↔ (orbitGraph seed t).Adj i j := by
  simp [orbitAdj, orbitGraph]

/-- An edge code stores the six upper-triangular entries in lexicographic order. -/
private def pairBit (i j : Fin 4) : Fin 6 :=
  match min i.val j.val, max i.val j.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | _, _ => 5

private def codeAdj (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  decide (i ≠ j) && b (pairBit i j)

private theorem encodable (G : SimpleGraph (Fin 4)) :
    ∃ b : Fin 6 → Bool, ∀ i j, codeAdj b i j = true ↔ G.Adj i j := by
  classical
  let b : Fin 6 → Bool :=
    ![decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 0 3),
      decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 2 3)]
  refine ⟨b, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [b, codeAdj, pairBit] <;> exact G.adj_comm _ _

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem coversCodes :
    ∀ b : Fin 6 → Bool, ∃ t : Fin 11, ∃ e : Equiv.Perm (Fin 4), ∀ i j,
      orbitAdj t i j = codeAdj b (e i) (e j) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem distinctOrbits :
    ∀ s t : Fin 11, s ≠ t → ∀ e : Equiv.Perm (Fin 4), ¬ ∀ i j,
      orbitAdj s i j = orbitAdj t (e i) (e j) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_353163.main := by
  refine ⟨seed, ?_, by decide, ?_, ?_⟩
  · change ∀ i j : Fin 4, seed i = seed j → i = j
    decide
  · rintro s t hst ⟨f⟩
    apply distinctOrbits s t hst f.toEquiv
    intro i j
    exact Bool.eq_iff_iff.mpr
      ((orbitAdj_iff s i j).trans (f.map_adj_iff.symm.trans (orbitAdj_iff t _ _).symm))
  · intro G
    obtain ⟨b, hb⟩ := encodable G
    obtain ⟨t, e, he⟩ := coversCodes b
    refine ⟨t, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
    intro i j
    exact ((hb _ _).symm.trans (by rw [he i j])).trans (orbitAdj_iff t i j)
