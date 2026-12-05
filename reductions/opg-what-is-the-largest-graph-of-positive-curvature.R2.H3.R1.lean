import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical

def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G → 210 ≤ n →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  let vec (v : Fin n) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  (∃ v, vec v = [3,3,4,11]) ∨ (∃ a : G.Dart, 106 ≤ faceSize r a) ∨ (∃ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) ∧
    26 ≤ (Finset.univ.filter (fun e : G.Dart =>
      (faceSuccessor r).SameCycle a e ∧ vec e.fst = [3,7,faceSize r a])).card)

def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G → 210 ≤ n →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ¬ (∃ a : G.Dart, 106 ≤ faceSize r a)

def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G → 210 ≤ n →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  let vec (v : Fin n) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  ¬ (∃ v, vec v = [3,3,4,11])

def H4 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G → 210 ≤ n →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  let vec (v : Fin n) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  ¬ (∃ v, vec v = [3,3,4,11]) → ¬ (∃ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) ∧
    26 ≤ (Finset.univ.filter (fun e : G.Dart =>
      (faceSuccessor r).SameCycle a e ∧ vec e.fst = [3,7,faceSize r a])).card)

section

private theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

private theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2.H3 := by
  intro classify noBig noEleven noCrowd n G hp r hr he hf hk
  have bound : n ≤ 209 := by
    by_contra! far
    have no₁₁ := noEleven G hp far r hr he hf hk
    rcases classify G hp far r hr he hf hk with e|b|c
    · exact no₁₁ e
    · exact noBig G hp far r hr he hf hk b
    · exact noCrowd G hp far r hr he hf hk no₁₁ c
  obtain ⟨v⟩ := hp.1.nonempty
  refine ⟨Finset.univ,⟨v,Finset.mem_univ _⟩,by simp,?_⟩
  rw [Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have bn : (n : ℚ) ≤ 209 := by exact_mod_cast bound
  linarith

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1
