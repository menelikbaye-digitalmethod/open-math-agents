import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R1.H2
-- Credit: @GoyoBjS
-- Split by edge count. With at most 99 edges, deleting the minimum-degree vertex x and then a
-- minimum-degree vertex y of what is left gives 23 vertices on which every cut is expensive: this
-- is excluded by H1, a statement about 23-vertex induced subgraphs. With at least 100 edges the
-- statement is kept as H2. The two-vertex deletion argument is proved here.

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → ∀ U : Finset (Fin 25), U.card = 23 →
  ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 →
    ∃ c : Fin 25 → Bool, (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38) ∧
  ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 →
    ∃ c : Fin 25 → Bool, (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 40)

def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 25 → Fin 8, ∀ u v, G.Adj u v → (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  ∀ x : Fin 25, (∀ u, G.degree x ≤ G.degree u) → G.degree x ≤ 8 →
  (∀ c : Fin 25 → Bool, 50 < (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x,
    if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x / 2)) →
  200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 50

lemma budget_for_core (d e total core : ℕ) (sparse : total ≤ 198)
    (first : 25 * d ≤ total) (second : 24 * e + 2 * d ≤ total)
    (account : total = core + 2 * d + 2 * e) :
    d / 2 + e / 2 ≤ 6 ∧ (174 < core → d / 2 + e / 2 ≤ 5) := by
  constructor
  · by_cases small : d ≤ 3 <;> omega
  · omega

lemma sparse_core (G : SimpleGraph (Fin 25)) (x : Fin 25)
    (xmin : ∀ u, G.degree x ≤ G.degree u)
    (hard : ∀ c : Fin 25 → Bool, 50 < (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x,
      if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x / 2))
    (sparse : G.edgeFinset.card ≤ 99) :
    ∃ U : Finset (Fin 25), U.card = 23 ∧
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 ∧
      (((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 ∧
          ∀ c : Fin 25 → Bool,
            38 < (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ)) ∨
        (∀ c : Fin 25 → Bool,
            40 < (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ))) := by
  let T : Finset (Fin 25) := univ.erase x
  let w : Fin 25 → Fin 25 → ℕ := fun u v => if G.Adj u v then 1 else 0
  let vol : Finset (Fin 25) → ℕ := fun S => ∑ u ∈ S, ∑ v ∈ S, w u v
  let mono : Finset (Fin 25) → (Fin 25 → Bool) → ℕ :=
    fun S c => ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v ∧ c u = c v then 1 else 0
  have symm (i j : Fin 25) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have diag (i : Fin 25) : w i i = 0 := by simp [w]
  have whole : vol univ = 2 * G.edgeFinset.card :=
    OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
  have first : 25 * G.degree x ≤ 2 * G.edgeFinset.card := calc
    25 * G.degree x = ∑ _i : Fin 25, G.degree x := by
      rw [sum_const, card_univ, Nat.nsmul_eq_mul]
      rfl
    _ ≤ ∑ i : Fin 25, G.degree i := sum_le_sum (fun i _ => xmin i)
    _ = _ := G.sum_degrees_eq_twice_card_edges
  have dx : (∑ j ∈ T, w x j) = G.degree x := by
    calc
      _ = ∑ j, w x j := by simpa [T, diag] using sum_erase_add univ (w x) (mem_univ x)
      _ = _ := by simp only [w, ← G.card_neighborFinset_eq_degree,
                    G.neighborFinset_eq_filter, Finset.card_filter]
  have delx : vol univ = vol T + 2 * G.degree x := by
    rw [← dx]
    exact OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total univ (mem_univ x) w symm (diag x)
  have hT : T.card = 24 := by simp [T]
  let degT (v : Fin 25) := ∑ j ∈ T, w v j
  obtain ⟨y, hy, hmin⟩ := T.exists_min_image degT (card_pos.mp (by omega))
  let U := T.erase y
  let e := ∑ j ∈ U, w y j
  have degy : e = degT y := by simpa [e, U, degT, diag] using sum_erase_add T (w y) hy
  have avg : 24 * e ≤ vol T := by
    rw [degy, ← hT]
    simpa only [sum_const, Nat.nsmul_eq_mul, degT, vol, w] using
      (sum_le_sum (s := T) (f := fun _ => degT y) hmin)
  have dely : vol T = vol U + 2 * e :=
    OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total T hy w symm (diag y)
  obtain ⟨budget, sharp⟩ := budget_for_core (G.degree x) e (2 * G.edgeFinset.card) (vol U)
    (by omega) first (by omega) (by omega)
  have eq (f : Fin 25 → Bool) (i j : Fin 25) :
      (if f i = f j then w i j else 0) = (if G.Adj i j ∧ f i = f j then 1 else 0) := by
    by_cases h : f i = f j <;> simp [w, h]
  have lower (c : Fin 25 → Bool) : 50 < mono U c + 2 * (e / 2) + 2 * (G.degree x / 2) := by
    obtain ⟨f, hf⟩ := OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.extend_color
      (univ.erase x) hy w symm diag c
    simp only [eq] at hf
    exact lt_of_lt_of_le (hard f) (Nat.add_le_add_right hf _)
  refine ⟨U, ?_, ?_, ?_⟩
  · change (T.erase y).card = 23
    rw [card_erase_of_mem hy, hT]
  · change vol U ≤ 198
    omega
  · change (vol U ≤ 174 ∧ ∀ c, 38 < mono U c) ∨ (∀ c, 40 < mono U c)
    by_cases small : vol U ≤ 174
    · exact Or.inl ⟨small, fun c => by have := lower c; omega⟩
    · exact Or.inr (fun c => by have := lower c; have := sharp (by omega); omega)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H2 := by
  intro hs hd G tri hA hB x xmin hx8 hard
  by_cases h : G.edgeFinset.card ≤ 99
  · exfalso
    obtain ⟨U, hcard, hvol, hcase⟩ := sparse_core G x xmin hard h
    have hU := hs G tri U hcard
    rcases hcase with ⟨h174, hall⟩ | hall
    · obtain ⟨c, hc⟩ := hU.1 h174
      have := hall c
      omega
    · obtain ⟨c, hc⟩ := hU.2 hvol
      have := hall c
      omega
  · apply hd G tri hA hB x xmin hx8 hard
    have hsum := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1
