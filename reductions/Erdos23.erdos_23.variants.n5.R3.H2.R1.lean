import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3

/-!
Split the 25-vertex case according to minimum degree and the existence of a
homomorphism to the eight- or eleven-vertex Andrásfai graph. In the
low-degree case a coloring of the other 24 vertices extends by placing the
removed vertex on the cheaper side. The two homomorphic cases admit cuts
with at most 22 monochromatic edges. The sums count each edge twice.

The one-vertex extension argument follows the existing n5.R2 reduction.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ x, 9 ≤ G.degree x) → ∃ f : Fin 25 → Fin 11, ∀ u v, G.Adj u v → (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)

def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 25 → Fin 8, ∀ u v, G.Adj u v → (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  ∀ x : Fin 25, (∀ u, G.degree x ≤ G.degree u) → G.degree x ≤ 8 →
  (∀ c : Fin 25 → Bool, 50 < (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x / 2)) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 50

def H3 : Prop := ∀ G : SimpleGraph (Fin 25),
  (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (∀ u, 9 ≤ G.degree u) →
  ∀ f : Fin 25 → Fin 11, (∀ u v, G.Adj u v → (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 44

def H4 : Prop := ∀ G : SimpleGraph (Fin 25),
  (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  ∀ f : Fin 25 → Fin 8, (∀ u v, G.Adj u v → (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 44

-- The one-vertex extension is copied from the accepted n5.R2 reduction.
lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : V) := if f i=f j then w i j else 0
  have sy (i j : V) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : V) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega

private theorem extend (G : SimpleGraph (Fin 25)) (x : Fin 25) (c : Fin 25 → Bool) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x/2) := by
  let w (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  have sym (u v) : w u v = w v u := by simp only [w,G.adj_comm u v]
  obtain ⟨f,hf⟩ := extend_color univ (mem_univ x) w sym (by simp [w]) c
  have degreeEq : (∑ v ∈ univ.erase x, w x v) = G.degree x := by
    calc
      _ = ∑ v, w x v := by simpa [w] using sum_erase_add univ (w x) (mem_univ x)
      _ = _ := by simp only [w,← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.card_filter]
  have eq (f : Fin 25 → Bool) (i j) : (if f i=f j then w i j else 0) =
      (if G.Adj i j ∧ f i=f j then 1 else 0) := by
    by_cases h : f i=f j <;> simp [h,w]
  exact ⟨f,by simpa only [eq,degreeEq] using hf⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R3.H2 := by
  classical
  intro classification low andrasfai4_cut wagner_cut
  intro G tri hard
  by_cases wag : ∃ f : Fin 25 → Fin 8, ∀ u v, G.Adj u v → (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)
  · obtain ⟨f,hf⟩ := wag
    obtain ⟨c,hc⟩ := wagner_cut G hard f hf
    exact ⟨c, by omega⟩
  obtain ⟨x, hx, minimal⟩ := exists_min_image univ (fun u : Fin 25 => G.degree u) univ_nonempty
  by_cases small : G.degree x ≤ 8
  · by_cases core : ∃ c : Fin 25 → Bool, (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x/2) ≤ 50
    · obtain ⟨c,hc⟩ := core
      obtain ⟨f,hf⟩ := extend G x c
      exact ⟨f,hf.trans hc⟩
    · exact low G tri hard wag x (fun u => minimal u (mem_univ u)) small (by simpa using core)
  · have md (u) : 9 ≤ G.degree u := by have := minimal u (mem_univ u); omega
    obtain ⟨f,hf⟩ := classification G tri md
    obtain ⟨c,hc⟩ := andrasfai4_cut G hard md f hf
    exact ⟨c, by omega⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1
