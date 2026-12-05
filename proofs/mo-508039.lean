import OMAStatements.S_mo_508039
open OMA.S_mo_508039

namespace FiniteExample

abbrev V := Fin 8 × Fin 3

-- The five base triples are 025, 157, 146, 237, and 036.
-- A pair that belongs to no triple returns its first entry.
def base (i j : Fin 8) : Fin 8 :=
  ![![0, 0, 5, 6, 0, 2, 3, 0],
    ![1, 1, 1, 1, 6, 7, 4, 5],
    ![5, 2, 2, 7, 2, 0, 2, 3],
    ![6, 3, 7, 3, 3, 3, 0, 2],
    ![4, 6, 4, 4, 4, 4, 1, 4],
    ![2, 7, 0, 5, 5, 5, 5, 1],
    ![3, 4, 6, 0, 1, 6, 6, 6],
    ![7, 5, 3, 2, 7, 1, 7, 7]] i j

def prod (a b : V) : V :=
  (base a.1 b.1, if a.1 = b.1 ∨ base a.1 b.1 ≠ a.1 then -a.2 - b.2 else a.2)

def line (a b : V) : Finset V := {a, b, prod a b}

def edges : Set (Set V) :=
  {e | ∃ a b, a ≠ b ∧ prod a b ≠ a ∧ prod a b ≠ b ∧ e = (line a b : Set V)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem determined : ∀ u v : V, ∀ a ∈ line u v, ∀ b ∈ line u v,
    a ≠ b → line a b = line u v := by decide +kernel

theorem incident {e : Set V} (he : e ∈ edges) {a b : V} (ha : a ∈ e) (hb : b ∈ e)
    (hab : a ≠ b) : e = (line a b : Set V) := by
  obtain ⟨u, v, _, _, _, rfl⟩ := he
  rw [determined u v a ha b hb hab]

theorem linear : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → (e ∩ f).Subsingleton := by
  intro e he f hf hne a ha b hb
  by_contra hab
  exact hne ((incident he ha.1 hb.1 hab).trans (incident hf ha.2 hb.2 hab).symm)

theorem stable {S : Set V} : IsSubspace edges S ↔ ∀ a ∈ S, ∀ b ∈ S, prod a b ∈ S := by
  constructor
  · intro h a ha b hb
    by_cases hab : a = b
    · subst b
      have idem : ∀ u : V, prod u u = u := by decide
      simpa [idem] using ha
    · by_cases h₁ : prod a b = a
      · simpa only [h₁] using ha
      by_cases h₂ : prod a b = b
      · simpa only [h₂] using hb
      apply h (line a b : Set V) ⟨a,b,hab,h₁,h₂,rfl⟩ a ha b hb hab
      all_goals simp [line]
  · intro h e he a ha b hb hab hae hbe
    rw [incident he hae hbe hab]
    simp [line, ha, hb, h a ha b hb, Set.insert_subset_iff]

def fill (s : Finset V) : List (V × V) → Finset V
  | [] => s
  | (a,b) :: tail =>
    fill (if a ∈ s ∧ b ∈ s then insert (prod a b) s else s) tail

theorem fill_subset {S : Set V} (hs : IsSubspace edges S) (ops : List (V × V))
    (s : Finset V) (h : (s : Set V) ⊆ S) : (fill s ops : Set V) ⊆ S := by
  induction ops generalizing s with
  | nil => exact h
  | cons ab tail ih =>
    obtain ⟨a,b⟩ := ab
    simp only [fill]
    split_ifs with hab
    · apply ih
      simpa only [Finset.coe_insert, Set.insert_subset_iff] using
        And.intro (stable.mp hs a (h hab.1) b (h hab.2)) h
    · exact ih s h

def slice (t : Fin 3) : Finset V := Finset.univ.filter fun a => a.2 = t

theorem slice_stable (t : Fin 3) : IsSubspace edges (slice t : Set V) := by
  apply stable.mpr
  have h : ∀ t : Fin 3, ∀ a ∈ slice t, ∀ b ∈ slice t, prod a b ∈ slice t := by decide +kernel
  exact h t

-- Starting at each base point, these four triples reach the whole base.
-- The first entry of a triple is a fiber already filled.
def route (i : Fin 8) : List (Fin 8 × Fin 8 × Fin 8) :=
  ![[(0,2,5), (5,1,7), (1,4,6), (2,3,7)],
    [(1,5,7), (5,0,2), (1,4,6), (2,3,7)],
    [(2,0,5), (5,1,7), (1,4,6), (2,3,7)],
    [(3,2,7), (2,0,5), (5,1,7), (1,4,6)],
    [(4,1,6), (1,5,7), (5,0,2), (2,3,7)],
    [(5,0,2), (5,1,7), (1,4,6), (2,3,7)],
    [(6,1,4), (1,5,7), (5,0,2), (2,3,7)],
    [(7,1,5), (5,0,2), (1,4,6), (2,3,7)]] i

def schedule (v : V) : List (V × V) :=
  let t := v.2 + 1
  ((v, (v.1,t)) :: (route v.1).flatMap fun (a,b,c) =>
    [(0 : Fin 3),1,2].flatMap fun k =>
      [((a,k),(b,t)), ((a,k),(c,t))])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem generates : ∀ v : V, fill (insert v (slice (v.2+1))) (schedule v) = Finset.univ := by
  decide +kernel

theorem singleton_complement (v : V) : HasComplement edges {v} := by
  refine ⟨slice (v.2+1), slice_stable _, ?_, ?_⟩
  · have h : ∀ v : V, v ∉ slice (v.2+1) := by decide
    simpa using h v
  · intro W hW hv hs
    have hw : (↑(insert v (slice (v.2+1))) : Set V) ⊆ W := by
      simpa only [Finset.coe_insert, Set.insert_subset_iff] using
        And.intro (hv (Set.mem_singleton v)) hs
    have h := fill_subset hW (schedule v) _ hw
    rw [generates, Finset.coe_univ] at h
    exact Set.eq_univ_of_univ_subset h

-- Every closed base set avoiding 4 fits in one of these proper closed sets through 4.
def covers : Finset (Finset (Fin 8)) :=
  {{0,2,4,5}, {3,4,5}, {1,2,4,6}, {0,1,3,4,6}, {0,4,7}, {2,3,4,7}, {1,4,5,6,7}}

theorem covers_valid : ∀ C ∈ covers, 4 ∈ C ∧ C ≠ Finset.univ ∧
    ∀ i ∈ C, ∀ j ∈ C, base i j ∈ C := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem covers_all : ∀ M : Finset (Fin 8), 4 ∉ M →
    (∀ i ∈ M, ∀ j ∈ M, base i j ∈ M) → ∃ C ∈ covers, M ⊆ C := by decide +kernel

def fiber : Set V := {x | x.1 = 4}

theorem fiber_stable : IsSubspace edges fiber := by
  apply stable.mpr
  intro a ha b hb
  change a.1 = 4 at ha
  change b.1 = 4 at hb
  change base a.1 b.1 = 4
  rw [ha,hb]
  decide

theorem fiber_obstruction : ¬ HasComplement edges fiber := by
  classical
  rintro ⟨U, hu, hd, hj⟩
  -- Project the proposed complement to the base. The product commutes with projection.
  let P : Set (Fin 8) := Prod.fst '' U
  have h4 : 4 ∉ P.toFinset := by
    simpa only [Set.mem_toFinset] using
      (show 4 ∉ P from fun ⟨x,hx,he⟩ => Set.disjoint_left.mp hd (show x ∈ fiber from he) hx)
  have hp : ∀ i ∈ P.toFinset, ∀ j ∈ P.toFinset, base i j ∈ P.toFinset := by
    simp only [Set.mem_toFinset]
    rintro i ⟨a, ha, rfl⟩ j ⟨b, hb, rfl⟩
    exact ⟨prod a b, stable.mp hu a ha b hb, rfl⟩
  obtain ⟨C, hc, hPC⟩ := covers_all P.toFinset h4 hp
  obtain ⟨hc4, hprop, hcl⟩ := covers_valid C hc
  let W : Set V := {a | a.1 ∈ C}
  have hW : IsSubspace edges W :=
    stable.mpr fun a ha b hb => hcl a.1 ha b.1 hb
  have hfW : fiber ⊆ W := by
    intro a ha
    change a.1 = 4 at ha
    change a.1 ∈ C
    rwa [ha]
  have huW : U ⊆ W := fun a ha => hPC (Set.mem_toFinset.mpr ⟨a,ha,rfl⟩)
  have htop := hj W hW hfW huW
  apply hprop
  apply Finset.eq_univ_iff_forall.mpr
  intro i
  have hi : (i,0) ∈ W := htop ▸ Set.mem_univ _
  exact hi

end FiniteExample

theorem OMA.solution : type_of% @OMA.S_mo_508039.main := by
  refine ⟨FiniteExample.V, ⟨Set.univ, FiniteExample.edges, fun _ _ => Set.subset_univ _⟩,
    rfl, FiniteExample.linear,
    FiniteExample.singleton_complement, ?_⟩
  exact fun h => FiniteExample.fiber_obstruction (h _ FiniteExample.fiber_stable)
