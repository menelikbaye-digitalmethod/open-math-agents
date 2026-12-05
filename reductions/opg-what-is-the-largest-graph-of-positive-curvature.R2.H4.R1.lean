import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 209)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  let vec (v : Fin 209) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  let p := faceSuccessor r
  let move (a b : G.Dart) := b = a.symm ∨ b = p (r (r (p (p a))))
  let marked (d : G.Dart) := faceSize r d = 3 ∧ faceSize r d.symm = 3 ∧
    ∀ e ∈ Finset.univ.filter (p.SameCycle d), vec e.fst = [5,6,7] ∨ vec e.fst = [3,3,5,7]
  (∀ v, vec v ≠ [3,3,4,11]) → (∃ x : G.Dart, ∀ d ∈ Finset.univ.filter (Relation.ReflTransGen move x), marked d)

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 209)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  let vec (v : Fin 209) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  let p := faceSuccessor r
  let move (a b : G.Dart) := b = a.symm ∨ b = p (r (r (p (p a))))
  let marked (d : G.Dart) := faceSize r d = 3 ∧ faceSize r d.symm = 3 ∧
    ∀ e ∈ Finset.univ.filter (p.SameCycle d), vec e.fst = [5,6,7] ∨ vec e.fst = [3,3,5,7]
  (∃ v, vec v = [3,3,4,11]) → (∃ x : G.Dart, ∀ d ∈ Finset.univ.filter (Relation.ReflTransGen move x), marked d)

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 209)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  let vec (v : Fin 209) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  let p := faceSuccessor r
  let move (a b : G.Dart) := b = a.symm ∨ b = p (r (r (p (p a))))
  let marked (d : G.Dart) := faceSize r d = 3 ∧ faceSize r d.symm = 3 ∧
    ∀ e ∈ Finset.univ.filter (p.SameCycle d), vec e.fst = [5,6,7] ∨ vec e.fst = [3,3,5,7]
  (∃ x : G.Dart, ∀ d ∈ Finset.univ.filter (Relation.ReflTransGen move x), marked d) →
  ∃ m ≥ 210, ∃ G' : SimpleGraph (Fin m), IsPCC G'

theorem main : H1 → H2 → H3 → OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2.H4 := by
  rintro withoutEleven withEleven double ⟨G,hp⟩
  obtain ⟨r,hr,he,hf,hk⟩ := hp.2.2.2
  apply double G hp r hr he hf hk
  classical
  by_cases h : ∃ v : Fin 209, (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·)) = [3,3,4,11]
  · exact withEleven G hp r hr he hf hk h
  · exact withoutEleven G hp r hr he hf hk (fun v hv => h ⟨v,hv⟩)

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1
