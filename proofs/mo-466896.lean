import OMAStatements.S_mo_466896

-- Problem: AT-free comparability graphs and two-dimensional posets (MathOverflow 466896)
-- Upstream: statements/mo-466896.lean (declaration OMA.S_mo_466896.main)
-- Credit: @marcusbuffett
-- Counterexample: the 7-element poset with cover relations 0 < 3 < 6, 0 < 4, 0 < 5, 1 < 5,
-- 1 < 6, 2 < 6. Its comparability graph has no asteroidal triple (each walk avoiding a closed
-- neighbourhood stays in a reachable set that a kernel check computes), but its incomparability
-- graph is not transitively orientable (a chain of Gamma-forcing steps reverses the pair 0, 1),
-- so it is not the intersection of two linear orders.

namespace OMA.P466896

open OMA.S_mo_466896

/-- The strict relations of the counterexample. -/
def lt7 (x y : Fin 7) : Bool :=
  match x.val, y.val with
  | 0, 3 => true | 0, 4 => true | 0, 5 => true | 0, 6 => true
  | 1, 5 => true | 1, 6 => true | 2, 6 => true | 3, 6 => true
  | _, _ => false

/-- The partial order of the counterexample. -/
def R (x y : Fin 7) : Prop := x = y ∨ lt7 x y = true

instance : DecidableRel R := fun x y => by unfold R; infer_instance

theorem R_partial : IsPartialOrder (Fin 7) R where
  refl := fun x => Or.inl rfl
  trans := by
    have h : ∀ a b c : Fin 7, R a b → R b c → R a c := by unfold R; decide
    exact h
  antisymm := by
    have h : ∀ a b : Fin 7, R a b → R b a → a = b := by unfold R; decide
    exact h

/-- Adjacency in the comparability graph, as a Boolean. -/
def adjb (x y : Fin 7) : Bool := decide (x ≠ y) && (lt7 x y || lt7 y x)

theorem adj_iff (x y : Fin 7) : (comparabilityGraph R).Adj x y ↔ adjb x y = true := by
  show (x ≠ y ∧ (R x y ∨ R y x)) ↔ _
  unfold adjb R
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- One closure step: add every vertex outside the closed neighbourhood of `c` adjacent to the
current set. -/
def step (c : Fin 7) (S : Finset (Fin 7)) : Finset (Fin 7) :=
  S ∪ Finset.univ.filter (fun y => y ≠ c ∧ adjb y c = false ∧ ∃ x ∈ S, adjb x y = true)

/-- The vertices reachable from `a` while avoiding the closed neighbourhood of `c`. -/
def reach (a c : Fin 7) : Finset (Fin 7) := (step c)^[7] {a}

theorem reach_closed : ∀ a c : Fin 7, ∀ x ∈ reach a c, ∀ y : Fin 7,
    adjb x y = true → y ≠ c → adjb y c = false → y ∈ reach a c := by
  decide

theorem self_mem_reach : ∀ a c : Fin 7, a ∈ reach a c := by decide

theorem walk_mem {a b c : Fin 7} (p : (comparabilityGraph R).Walk a b)
    (hp : ∀ v ∈ p.support, v ≠ c ∧ ¬ (comparabilityGraph R).Adj v c) (a₀ : Fin 7)
    (ha : a ∈ reach a₀ c) : b ∈ reach a₀ c := by
  induction p with
  | nil => exact ha
  | @cons u v w huv q ih =>
    apply ih
    · intro x hx
      exact hp x (List.mem_cons_of_mem _ hx)
    · have hv := hp v (List.mem_cons_of_mem _ q.start_mem_support)
      refine reach_closed a₀ c u ha v ((adj_iff u v).1 huv) hv.1 ?_
      have := hv.2
      rw [adj_iff] at this
      simpa using this

theorem no_triple : ∀ a b c : Fin 7, adjb a b = false → adjb a c = false → adjb b c = false →
    a ≠ b → a ≠ c → b ≠ c →
    ¬ (b ∈ reach a c ∧ c ∈ reach a b ∧ c ∈ reach b a) := by
  decide

theorem at_free (a b c : Fin 7) : ¬ IsAsteroidalTriple (comparabilityGraph R) a b c := by
  rintro ⟨hab, hac, hbc, nab, nac, nbc, ⟨p, hp⟩, ⟨q, hq⟩, ⟨s, hs⟩⟩
  rw [adj_iff] at nab nac nbc
  simp only [Bool.not_eq_true] at nab nac nbc
  refine no_triple a b c nab nac nbc hab hac hbc ⟨?_, ?_, ?_⟩
  · exact walk_mem p hp a (self_mem_reach a c)
  · exact walk_mem q hq a (self_mem_reach a b)
  · have : ∀ v ∈ s.support, v ≠ a ∧ ¬ (comparabilityGraph R).Adj v a := hs
    exact walk_mem s this b (self_mem_reach b a)

section Forcing

variable {l₁ l₂ : Fin 7 → Fin 7 → Prop} [IsLinearOrder (Fin 7) l₁] [IsLinearOrder (Fin 7) l₂]
  (hR : ∀ x y, R x y ↔ l₁ x y ∧ l₂ x y)
include hR

/-- Gamma forcing at a common head: edges `xy` and `zy` of the incomparability graph with `x, z`
comparable are oriented the same way by `l₁`. -/
theorem force_in {x y z : Fin 7} (h : l₁ x y) (hxy : ¬ R x y ∧ ¬ R y x := by decide)
    (hzy : ¬ R z y ∧ ¬ R y z := by decide) (hxz : R x z ∨ R z x := by decide)
    (hne : x ≠ z := by decide) : l₁ z y := by
  by_contra hzy'
  have h1 : l₁ y z := (total_of l₁ z y).resolve_left hzy'
  have h2 : l₂ y x := (total_of l₂ x y).resolve_left (fun h' => hxy.1 ((hR x y).2 ⟨h, h'⟩))
  have h3 : l₂ z y := (total_of l₂ y z).resolve_left (fun h' => hzy.2 ((hR y z).2 ⟨h1, h'⟩))
  have h4 : l₁ x z := trans_of l₁ h h1
  have h5 : l₂ z x := trans_of l₂ h3 h2
  rcases hxz with hxz | hxz
  · exact hne (antisymm_of l₂ ((hR x z).1 hxz).2 h5)
  · exact hne (antisymm_of l₁ h4 ((hR z x).1 hxz).1)

/-- Gamma forcing at a common tail. -/
theorem force_out {x y z : Fin 7} (h : l₁ x y) (hxy : ¬ R x y ∧ ¬ R y x := by decide)
    (hxz : ¬ R x z ∧ ¬ R z x := by decide) (hyz : R y z ∨ R z y := by decide)
    (hne : y ≠ z := by decide) : l₁ x z := by
  by_contra hxz'
  have h1 : l₁ z x := (total_of l₁ x z).resolve_left hxz'
  have h2 : l₂ y x := (total_of l₂ x y).resolve_left (fun h' => hxy.1 ((hR x y).2 ⟨h, h'⟩))
  have h3 : l₂ x z := (total_of l₂ z x).resolve_left (fun h' => hxz.2 ((hR z x).2 ⟨h1, h'⟩))
  have h4 : l₁ z y := trans_of l₁ h1 h
  have h5 : l₂ y z := trans_of l₂ h2 h3
  rcases hyz with hyz | hyz
  · exact hne (antisymm_of l₁ ((hR y z).1 hyz).1 h4)
  · exact hne (antisymm_of l₂ h5 ((hR z y).1 hyz).2)

theorem contradiction : False := by
  rcases total_of l₁ (0 : Fin 7) 1 with h | h
  · have h : l₁ 3 1 := force_in hR h
    have h : l₁ 3 5 := force_out hR h
    have h : l₁ 6 5 := force_in hR h
    have h : l₁ 2 5 := force_in hR h
    have h : l₁ 2 0 := force_out hR h
    have h : l₁ 2 4 := force_out hR h
    have h : l₁ 6 4 := force_in hR h
    have h : l₁ 1 4 := force_in hR h
    have h : l₁ 1 0 := force_out hR h
    exact absurd (antisymm_of l₁ ‹l₁ 0 1› h) (by decide)
  · have h : l₁ 1 4 := force_out hR h
    have h : l₁ 6 4 := force_in hR h
    have h : l₁ 2 4 := force_in hR h
    have h : l₁ 2 0 := force_out hR h
    have h : l₁ 2 5 := force_out hR h
    have h : l₁ 6 5 := force_in hR h
    have h : l₁ 3 5 := force_in hR h
    have h : l₁ 3 1 := force_out hR h
    have h : l₁ 0 1 := force_in hR h
    exact absurd (antisymm_of l₁ ‹l₁ 1 0› h) (by decide)

end Forcing

theorem not_dim_two : ¬ DimAtMostTwo R := by
  rintro ⟨l₁, l₂, h₁, h₂, hR⟩
  exact contradiction hR

end OMA.P466896

open OMA.P466896 OMA.S_mo_466896 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466896.main) := by
  intro h
  exact not_dim_two (h (Fin 7) R R_partial at_free)
