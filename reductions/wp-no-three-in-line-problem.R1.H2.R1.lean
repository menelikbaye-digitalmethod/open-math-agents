import OMAReductions.R_wp_no_three_in_line_problem_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
A grid with two points in each row and column is the union of the graphs
of two disjoint permutations. Hall's condition follows by counting each
set of incident points by rows and by columns. Removing the first
permutation leaves one point in each row and column. The relative
permutation records how the two matchings alternate through the grid.
-/

namespace OMA.R_wp_no_three_in_line_problem_R1_H2_R1

open OMA.S_wp_no_three_in_line_problem

open Finset

theorem regular_grid_contains_perm {n d : ℕ} (hd : 0 < d) (S : Finset (Fin n × Fin n))
    (rows : ∀ i, (S.filter fun x => x.1 = i).card = d)
    (cols : ∀ j, (S.filter fun x => x.2 = j).card = d) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ S := by
  let N (i : Fin n) := (S.filter fun x => x.1 = i).image Prod.snd
  have memN {i j : Fin n} : j ∈ N i ↔ (i,j) ∈ S := by
    simp only [N, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩, ⟨hm, rfl⟩, rfl⟩
      exact hm
    · exact fun h => ⟨(i,j), ⟨h,rfl⟩, rfl⟩
  have hall (T : Finset (Fin n)) : T.card ≤ (T.biUnion N).card := by
    let E := S.filter (fun x => x.1 ∈ T)
    have hE : E.card = T.card * d := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := T)
        (fun _ h => (Finset.mem_filter.mp h).2)]
      have hv (i : Fin n) (hi : i ∈ T) : (E.filter fun x => x.1 = i).card = d := by
        have eq : E.filter (fun x => x.1 = i) = S.filter (fun x => x.1 = i) := by
          ext x
          simp only [E, Finset.mem_filter]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · intro h
            exact ⟨⟨h.1, h.2.symm ▸ hi⟩, h.2⟩
        rw [eq, rows]
      rw [Finset.sum_congr rfl hv]
      simp
    have hE' : E.card ≤ (T.biUnion N).card * d := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := T.biUnion N)
        (fun x hx => by
          have hE := Finset.mem_filter.mp hx
          exact Finset.mem_biUnion.mpr ⟨x.1, hE.2, memN.mpr (by simpa using hE.1)⟩)]
      calc
        _ ≤ ∑ _ ∈ T.biUnion N, d := by
          apply Finset.sum_le_sum
          intro j _
          rw [← cols j]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ = _ := by simp
    rw [hE] at hE'
    exact Nat.le_of_mul_le_mul_right hE' hd
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  exact ⟨e, fun i => memN.mp (hf i)⟩


theorem saturated_grid_two_perms {n : ℕ} (S : Finset (Fin n × Fin n))
    (rows : ∀ i, (S.filter fun x => x.1 = i).card = 2)
    (cols : ∀ j, (S.filter fun x => x.2 = j).card = 2) :
    ∃ p q : Equiv.Perm (Fin n), (∀ i, p i ≠ q i) ∧
      ∀ i j, (i,j) ∈ S ↔ j = p i ∨ j = q i := by
  obtain ⟨p,hp⟩ := regular_grid_contains_perm (by decide : 0 < 2) S rows cols
  let M := Finset.univ.image (fun i => (i,p i))
  have hM : M ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  have rowM (i : Fin n) : M.filter (fun x => x.1 = i) = {(i,p i)} := by
    ext x
    simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, rfl⟩, hu⟩
      change u = i at hu
      subst u
      rfl
    · rintro rfl
      exact ⟨⟨i,rfl⟩,rfl⟩
  have colM (j : Fin n) : M.filter (fun x => x.2 = j) = {(p.symm j,j)} := by
    ext x
    simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, rfl⟩, hu⟩
      have eq : p.symm j = u := by rw [← hu, p.symm_apply_apply]
      exact Prod.ext eq.symm hu
    · rintro rfl
      refine ⟨⟨p.symm j, ?_⟩, rfl⟩
      rw [p.apply_symm_apply]
  let T := S \ M
  have card_after (P : Fin n × Fin n → Prop) [DecidablePred P]
      (hs : (S.filter P).card = 2) (hm : (M.filter P).card = 1) :
      (T.filter P).card = 1 := by
    have he : T.filter P = S.filter P \ M.filter P := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [he, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hM), hs, hm]
  have trows (i : Fin n) : (T.filter fun x => x.1 = i).card = 1 :=
    card_after _ (rows i) (by simp [rowM])
  have tcols (j : Fin n) : (T.filter fun x => x.2 = j).card = 1 :=
    card_after _ (cols j) (by simp [colM])
  obtain ⟨q,hq⟩ := regular_grid_contains_perm (by decide : 0 < 1) T trows tcols
  have diff : ∀ i, p i ≠ q i := by
    intro i he
    have ht := (Finset.mem_sdiff.mp (hq i)).2
    apply ht
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [he]⟩
  refine ⟨p,q,diff,?_⟩
  intro i j
  have hr : {(i,p i),(i,q i)} = S.filter (fun x => x.1 = i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨hp i,rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hq i)).1,rfl⟩
    · rw [rows, Finset.card_pair (fun h => diff i (congrArg Prod.snd h))]
  have he : (i,j) ∈ S ↔ (i,j) ∈ ({(i,p i),(i,q i)} : Finset (Fin n × Fin n)) := by
    rw [hr]
    simp
  simpa using he

/-- The case where the relative permutation is one cycle. -/
def H1 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p q : Equiv.Perm (Fin n),
  (∀ i, p i ≠ q i) → Equiv.Perm.IsCycle (q.trans p.symm) →
  NoThreeInLine ((Finset.univ.image fun i => (i,p i)) ∪
    (Finset.univ.image fun i => (i,q i))) → False

/-- The case where the relative permutation is not one cycle. -/
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p q : Equiv.Perm (Fin n),
  (∀ i, p i ≠ q i) → ¬ Equiv.Perm.IsCycle (q.trans p.symm) →
  NoThreeInLine ((Finset.univ.image fun i => (i,p i)) ∪
    (Finset.univ.image fun i => (i,q i))) → False

theorem main : H1 → H2 → OMA.R_wp_no_three_in_line_problem_R1.H2 := by
  rintro ⟨N,hN⟩ ⟨M,hM⟩
  refine ⟨max N M, ?_⟩
  intro n hn S hS hrows hcols
  obtain ⟨p,q,hdiff,hform⟩ := saturated_grid_two_perms S hrows hcols
  have he : S = (Finset.univ.image fun i => (i,p i)) ∪
      (Finset.univ.image fun i => (i,q i)) := by
    ext x
    obtain ⟨i,j⟩ := x
    rw [hform, Finset.mem_union]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨i,rfl,rfl⟩
      · exact Or.inr ⟨i,rfl,rfl⟩
    · rintro (⟨i',rfl,h⟩ | ⟨i',rfl,h⟩)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  rw [he] at hS
  by_cases hcyc : Equiv.Perm.IsCycle (q.trans p.symm)
  · exact hN n ((le_max_left _ _).trans hn) p q hdiff hcyc hS
  · exact hM n ((le_max_right _ _).trans hn) p q hdiff hcyc hS

end OMA.R_wp_no_three_in_line_problem_R1_H2_R1
