import OMAStatements.S_mo_310191
import Mathlib.Data.Finset.Powerset

/-! Expanding the factors `1 + v` selects an edge set compatible with the
coloring. Once the edge set is fixed, the compatible colorings are exactly
the functions from its connected components to the color set.
See Sokal, https://arxiv.org/abs/math/0503607. -/

namespace OMA.RandomClusterColorings

open Finset SimpleGraph OMA.S_mo_310191

private theorem not_independent_pair {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    (¬ independent G {a,b}) ↔ G.Adj a b := by
  classical
  constructor
  · intro h
    by_contra hab
    apply h
    intro u hu v hv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.loopless.irrefl _
    · exact hab
    · exact fun e => hab e.symm
    · exact G.loopless.irrefl _
  · exact fun hab h => h a (by simp) b (by simp) hab

private def Compatible {n q : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin q) : Prop :=
  ∀ e ∈ F, c e.1 = c e.2

private theorem mem_monochromatic {n q : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin q)
    (e : Fin n × Fin n) :
    e ∈ monochromaticNonIndependentPairs G c ↔ e ∈ edges G ∧ c e.1 = c e.2 := by
  classical
  simp [monochromaticNonIndependentPairs, edges, not_independent_pair, and_assoc]

open Classical in
private theorem powerset_monochromatic {n q : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin q) :
    (monochromaticNonIndependentPairs G c).powerset =
      (edges G).powerset.filter (fun F => Compatible F c) := by
  classical
  ext F
  constructor
  · intro h
    have hm := Finset.mem_powerset.mp h
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (fun e he => ((mem_monochromatic G c e).mp (hm he)).1),
      fun e he => ((mem_monochromatic G c e).mp (hm he)).2⟩
  · intro h
    obtain ⟨hedges, hc⟩ := Finset.mem_filter.mp h
    exact Finset.mem_powerset.mpr (fun e he =>
      (mem_monochromatic G c e).mpr ⟨Finset.mem_powerset.mp hedges he, hc e he⟩)

private theorem walk_constant {n q : ℕ} {F : Finset (Fin n × Fin n)} {c : Fin n → Fin q}
    (hc : Compatible F c) {a b : Fin n} (w : (edgeGraph F).Walk a b) : c a = c b := by
  induction w with
  | nil => rfl
  | @cons u v w e _ ih =>
      have he : u ≠ v ∧ ((u,v) ∈ F ∨ (v,u) ∈ F) := e
      rcases he.2 with huv | hvu
      · exact (hc (u,v) huv).trans ih
      · exact (hc (v,u) hvu).symm.trans ih

private def coloringEquiv {n q : ℕ} (F : Finset (Fin n × Fin n))
    (hF : ∀ e ∈ F, e.1 ≠ e.2) :
    ((edgeGraph F).ConnectedComponent → Fin q) ≃ {c : Fin n → Fin q // Compatible F c} where
  toFun f := ⟨fun i => f ((edgeGraph F).connectedComponentMk i), fun e he => by
    apply congrArg f
    exact SimpleGraph.ConnectedComponent.sound
      (show (edgeGraph F).Adj e.1 e.2 from ⟨hF e he, Or.inl he⟩).reachable⟩
  invFun c := SimpleGraph.ConnectedComponent.lift c.1 (fun _ _ w _ => walk_constant c.2 w)
  left_inv f := by
    funext x
    induction x using SimpleGraph.ConnectedComponent.ind with
    | h i => rfl
  right_inv c := by apply Subtype.ext; funext i; rfl

open Classical in
private theorem card_compatible {n q : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n × Fin n)) (hF : F ⊆ edges G) :
    (Finset.univ.filter (fun c : Fin n → Fin q => Compatible F c)).card =
      q ^ Nat.card (edgeGraph F).ConnectedComponent := by
  classical
  have hne (e) (he : e ∈ F) : e.1 ≠ e.2 := by
    have hn := hF he
    exact (show e.1 < e.2 from (Finset.mem_filter.mp hn).2.1).ne
  have hcard := Nat.card_congr (coloringEquiv (q := q) F hne)
  rw [Nat.card_fun, Nat.card_fin] at hcard
  rw [hcard]
  symm
  exact Nat.subtype_card _ (by simp)

private theorem expand {E R : Type*} [CommSemiring R] (s : Finset E) (v : R) :
    (1 + v) ^ s.card = ∑ F ∈ s.powerset, v ^ F.card := by
  classical
  simpa using (Finset.prod_one_add (f := fun _ : E => v) s)

private theorem formula (n q : ℕ) (G : SimpleGraph (Fin n)) (v : Polynomial ℤ) :
    randomCluster G q v =
      ∑ c : Fin n → Fin q, (1 + v) ^ (monochromaticNonIndependentPairs G c).card := by
  classical
  symm
  calc
    _ = ∑ c : Fin n → Fin q, ∑ F ∈ (edges G).powerset,
        if Compatible F c then v ^ F.card else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [expand, powerset_monochromatic, Finset.sum_filter]
    _ = ∑ F ∈ (edges G).powerset, ∑ c : Fin n → Fin q,
        if Compatible F c then v ^ F.card else 0 := Finset.sum_comm
    _ = randomCluster G q v := by
      unfold randomCluster
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_compatible G F (mem_powerset.mp hF), Nat.cast_pow]

end OMA.RandomClusterColorings

theorem OMA.solution : type_of% @OMA.S_mo_310191.main := OMA.RandomClusterColorings.formula
