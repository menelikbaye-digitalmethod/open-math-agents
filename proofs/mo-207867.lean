import OMAStatements.S_mo_207867

namespace GroupRoute

open Finset

def walkOfLeaves {A : Type*} (last : Leaf A) : List (Leaf A) → List (Option (Leaf A))
  | [] => [some last]
  | a :: rest => some a :: none :: walkOfLeaves last rest

theorem walkOfLeaves_starts {A : Type*} (last : Leaf A) (ls : List (Leaf A)) :
    ∃ a rest, walkOfLeaves last ls = some a :: rest := by
  cases ls <;> exact ⟨_,_,rfl⟩

theorem walkOfLeaves_walk {A : Type*} (last : Leaf A) (ls : List (Leaf A)) :
    StarWalk (walkOfLeaves last ls) := by
  induction ls with
  | nil => trivial
  | cons hd tl ih =>
    obtain ⟨a,rest,h⟩ := walkOfLeaves_starts last tl
    rw [walkOfLeaves, h]
    refine ⟨by simp, by simp, ?_⟩
    rwa [← h]

theorem walkOfLeaves_length {A : Type*} (last : Leaf A) (ls : List (Leaf A)) :
    (walkOfLeaves last ls).length = 2*ls.length+1 := by
  induction ls with
  | nil => rfl
  | cons hd tl ih =>
    simp only [walkOfLeaves, List.length_cons, ih]
    omega

theorem some_mem_walkOfLeaves {A : Type*} (last leaf : Leaf A) (ls : List (Leaf A)) :
    some leaf ∈ walkOfLeaves last ls ↔ leaf = last ∨ leaf ∈ ls := by
  induction ls with
  | nil => simp [walkOfLeaves]
  | cons hd tl ih =>
    simp [walkOfLeaves, ih, or_left_comm]

theorem leaves_count {A : Type*} (w : List (Option (Leaf A))) (hw : StarWalk w) :
    2 * (w.filterMap id).length ≤ w.length + (if (w.head?).join.isSome then 1 else 0) := by
  induction w with
  | nil => simp
  | cons hd tl ih =>
    cases tl with
    | nil => cases hd <;> simp
    | cons a rest =>
      obtain ⟨cross,tailWalk⟩ := hw
      specialize ih tailWalk
      cases hd <;> cases a <;> simp_all
      all_goals omega

theorem leaf_finset_lb {A : Type*} [DecidableEq A] [Fintype A]
    (w : List (Option (Leaf A))) (left : some (.inl false) ∈ w) (right : some (.inl true) ∈ w) :
    ∃ chosen : Finset A,
      (∀ a, a ∈ chosen ↔ some (.inr a) ∈ w) ∧
      chosen.card+2 ≤ (w.filterMap id).length := by
  classical
  let whole := (w.filterMap id).toFinset
  let chosen := Finset.univ.filter (fun a : A => Sum.inr a ∈ whole)
  let embed : A ↪ Leaf A := ⟨Sum.inr, Sum.inr_injective⟩
  have membership (a : A) : a ∈ chosen ↔ some (.inr a) ∈ w := by
    simp [chosen, whole, List.mem_filterMap]
  refine ⟨chosen, membership, ?_⟩
  let marked := insert (Sum.inl false) (insert (Sum.inl true) (chosen.map embed))
  have count : marked.card = chosen.card+2 := by
    dsimp [marked]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_map]
    · simp [embed]
    · simp [embed]
  have subset : marked ⊆ whole := by
    intro x hx
    simp only [marked, Finset.mem_insert, Finset.mem_map] at hx
    rcases hx with rfl | rfl | ⟨a,ha,rfl⟩
    · simp [whole, List.mem_filterMap, left]
    · simp [whole, List.mem_filterMap, right]
    · simpa [chosen, embed] using ha
  rw [← count]
  exact (Finset.card_le_card subset).trans (List.toFinset_card_le _)

theorem cover_from_walk {A G : Type*} [Fintype A] [DecidableEq A]
    (groups : G → Finset A) (w : List (Option (Leaf A))) (hw : StarWalk w)
    (visits : Visits groups w) :
    ∃ chosen : Finset A, Covers groups chosen ∧ 2*chosen.card+2 ≤ w.length-1 := by
  obtain ⟨left,right,hit⟩ := visits
  obtain ⟨chosen,membership,hc⟩ := leaf_finset_lb w left right
  have cover : Covers groups chosen := by
    intro g
    obtain ⟨a,ha,ag⟩ := hit g
    exact ⟨a,(membership a).2 ha,ag⟩
  have counting := leaves_count w hw
  have branch : (if (w.head?).join.isSome then 1 else 0) ≤ 1 := by split <;> decide
  exact ⟨chosen,cover,by omega⟩

theorem walk_from_cover {A G : Type*} [DecidableEq A] (groups : G → Finset A)
    (chosen : Finset A) (covered : Covers groups chosen) :
    ∃ w : List (Option (Leaf A)), StarWalk w ∧ Visits groups w ∧ w.length-1 = 2*chosen.card+2 := by
  let ls := Sum.inl false :: chosen.toList.map (Sum.inr : A → Leaf A)
  let w := walkOfLeaves (Sum.inl true) ls
  have size : ls.length = chosen.card+1 := by simp [ls]
  refine ⟨w, walkOfLeaves_walk _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [w, ls, some_mem_walkOfLeaves]
  · simp [w, some_mem_walkOfLeaves]
  · intro g
    obtain ⟨a,ha,ag⟩ := covered g
    exact ⟨a, by simp [w, ls, some_mem_walkOfLeaves, ha], ag⟩
  · change (walkOfLeaves _ ls).length - 1 = 2*chosen.card+2
    rw [walkOfLeaves_length, size]
    omega

theorem star_route_cover_equivalence {A G : Type*} [Fintype A] [DecidableEq A]
    (groups : G → Finset A) (k : ℕ) :
    (∃ w : List (Option (Leaf A)), StarWalk w ∧ Visits groups w ∧ w.length-1 ≤ 2*k+2) ↔
    ∃ chosen : Finset A, Covers groups chosen ∧ chosen.card ≤ k := by
  constructor
  · rintro ⟨w,hw,visits,cost⟩
    obtain ⟨chosen,hcover,hcost⟩ := cover_from_walk groups w hw visits
    exact ⟨chosen,hcover,by omega⟩
  · rintro ⟨chosen,covered,hc⟩
    obtain ⟨w,hw,hvisit,hcost⟩ := walk_from_cover groups chosen covered
    exact ⟨w,hw,hvisit,by omega⟩

theorem route_approximation_transfers {A G : Type*} [Fintype A] [DecidableEq A]
    (groups : G → Finset A) (w : List (Option (Leaf A))) (hw : StarWalk w)
    (visits : Visits groups w) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε)
    (approx : ((w.length-1 : ℕ) : ℝ) ≤ (1+ε/2) * (2*(k:ℝ)+2)) :
    ∃ chosen : Finset A, Covers groups chosen ∧ (chosen.card:ℝ) ≤ (1+ε)*(k:ℝ) := by
  obtain ⟨chosen,hcover,hcost⟩ := cover_from_walk groups w hw visits
  have kr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have lower : 2*(chosen.card:ℝ)+2 ≤ ((w.length-1 : ℕ):ℝ) := by exact_mod_cast hcost
  have adjustment : 0 ≤ ε*((k:ℝ)-1) := mul_nonneg hε (sub_nonneg.mpr kr)
  exact ⟨chosen,hcover,by nlinarith⟩

end GroupRoute

open GroupRoute in
theorem OMA.solution : type_of% @OMA.S_mo_207867.main := by
  intro A G _ _ groups
  exact ⟨star_route_cover_equivalence groups, route_approximation_transfers groups⟩
