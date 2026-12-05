import OMAStatements.S_mo_290901
import Mathlib
open OMA.S_mo_290901

private def graph {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Complex V where
  faces := {s | s.card ≤ 1 ∨ ∃ e ∈ E, s ⊆ e}
  empty_mem := Or.inl (by simp)
  singleton_mem _ := Or.inl (by simp)
  downward hs hts := hs.elim (fun h => Or.inl ((Finset.card_le_card hts).trans h))
    (fun ⟨e, he, hse⟩ => Or.inr ⟨e, he, hts.trans hse⟩)
private def path : Finset (Finset (Fin 4)) := {{0,1}, {1,2}, {2,3}}
private def triangleEdge : Finset (Finset (Fin 5)) := {{0,1}, {1,2}, {0,2}, {3,4}}
private def shortPath : Finset (Finset (Fin 3)) := {{0,1}, {1,2}}
private def matching : Finset (Finset (Fin 4)) := {{0,1}, {2,3}}

private theorem graph_map {V W : Type} [DecidableEq V] [DecidableEq W]
    {E : Finset (Finset V)} {F : Finset (Finset W)} (f : V ↪ W)
    (h : ∀ e ∈ E, e.map f ∈ F) : Embeds (graph E) (graph F) := by
  refine ⟨f, ?_⟩
  intro s hs
  change s.card ≤ 1 ∨ ∃ e ∈ E, s ⊆ e at hs
  change (s.map f).card ≤ 1 ∨ ∃ e ∈ F, s.map f ⊆ e
  rcases hs with hs | ⟨e, he, hse⟩
  · exact Or.inl (by simpa using hs)
  · exact Or.inr ⟨e.map f, h e he, Finset.map_subset_map.mpr hse⟩
private theorem edge_face {V : Type} [DecidableEq V] {E : Finset (Finset V)}
    {e : Finset V} (h : e ∈ E) : e ∈ (graph E).faces :=
  Or.inr ⟨e, h, Finset.Subset.rfl⟩
private theorem face_edge {V : Type} [DecidableEq V] {E : Finset (Finset V)}
    (hE : ∀ e ∈ E, e.card ≤ 2) {s : Finset V} (hs : s ∈ (graph E).faces)
    (hc : s.card = 2) : s ∈ E := by
  change s.card ≤ 1 ∨ ∃ e ∈ E, s ⊆ e at hs
  rcases hs with hs | ⟨e, he, hse⟩
  · omega
  · have hh : e.card ≤ s.card := by rw [hc]; exact hE e he
    rwa [Finset.eq_of_subset_of_card_le hse hh]
private theorem map_pair {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (a b : V) : ({a,b} : Finset V).map f = {f a, f b} := by simp
private def fst4 (i : Fin 3) : Fin 4 := ⟨i.val, by omega⟩
private def fst5 (i : Fin 3) : Fin 5 := ⟨i.val, by omega⟩
private def match5 (i : Fin 4) : Fin 5 := ⟨i.val + (if 2 ≤ i.val then 1 else 0), by split <;> omega⟩
private theorem short_path : Embeds (graph shortPath) (graph path) := by
  refine graph_map ⟨fst4, ?_⟩ ?_
  · intro a b h; apply Fin.ext; exact congrArg (fun x : Fin 4 => x.val) h
  · have h : ∀ e ∈ shortPath, e.image fst4 ∈ path := by decide
    intro e he
    rw [Finset.map_eq_image]
    exact h e he
private theorem short_triangle : Embeds (graph shortPath) (graph triangleEdge) := by
  refine graph_map ⟨fst5, ?_⟩ ?_
  · intro a b h; apply Fin.ext; exact congrArg (fun x : Fin 5 => x.val) h
  · have h : ∀ e ∈ shortPath, e.image fst5 ∈ triangleEdge := by decide
    intro e he
    rw [Finset.map_eq_image]
    exact h e he
private theorem match_path : Embeds (graph matching) (graph path) := by
  refine graph_map (Function.Embedding.refl _) ?_
  have h : ∀ e ∈ matching, e ∈ path := by decide
  simpa using h
private theorem match_triangle : Embeds (graph matching) (graph triangleEdge) := by
  refine graph_map ⟨match5, ?_⟩ ?_
  · intro a b; fin_cases a <;> fin_cases b <;> decide
  · have h : ∀ e ∈ matching, e.image match5 ∈ triangleEdge := by decide
    intro e he
    rw [Finset.map_eq_image]
    exact h e he
private theorem middle_used : ∀ a b c : Fin 4, a ≠ c →
    ({a,b} : Finset _) ∈ path → ({b,c} : Finset _) ∈ path →
    ({a,b} : Finset _) = {1,2} ∨ ({b,c} : Finset _) = {1,2} := by decide
private theorem ends_used : ∀ a b c d : Fin 4, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ({a,b} : Finset _) ∈ path → ({c,d} : Finset _) ∈ path →
    (({a,b} : Finset _) = {0,1} ∧ ({c,d} : Finset _) = {2,3}) ∨
    (({a,b} : Finset _) = {2,3} ∧ ({c,d} : Finset _) = {0,1}) := by decide
set_option maxHeartbeats 1200000 in
private theorem no_path_in_triangle : ∀ a b c d : Fin 5, a ≠ c → a ≠ d → b ≠ d →
    ({a,b} : Finset _) ∈ triangleEdge → ({b,c} : Finset _) ∈ triangleEdge →
    ({c,d} : Finset _) ∉ triangleEdge := by decide
private theorem path_size : ∀ e ∈ path, Finset.card e ≤ 2 := by decide
private theorem triangle_size : ∀ e ∈ triangleEdge, Finset.card e ≤ 2 := by decide
private theorem mapped_edge {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : Complex V} {E : Finset (Finset W)} {f : V ↪ W}
    (hf : ∀ s ∈ A.faces, s.map f ∈ (graph E).faces)
    (hE : ∀ e ∈ E, e.card ≤ 2) {a b : V} (hne : a ≠ b)
    (h : ({a,b} : Finset V) ∈ A.faces) : ({f a,f b} : Finset W) ∈ E := by
  rw [← map_pair]
  apply face_edge hE (hf _ h)
  rw [Finset.card_map]; simp [hne]
private theorem lift_edge {V : Type} [DecidableEq V] {A : Complex V} {f : V ↪ Fin 4}
    {i j : Fin 4} (h : ∃ s ∈ A.faces, s.map f = {i,j}) {a b : V}
    (ha : f a = i) (hb : f b = j) : ({a,b} : Finset V) ∈ A.faces := by
  obtain ⟨s, hs, hmap⟩ := h
  apply A.downward hs
  apply (Finset.map_subset_map (f := f)).mp
  rw [map_pair, ha, hb, hmap]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290901.main) := by
  classical
  intro H
  obtain ⟨V, A, ⟨f, hf⟩, ⟨g, hg⟩, hall⟩ := H (graph path) (graph triangleEdge)
  obtain ⟨p, hp⟩ := hall _ _ short_path short_triangle
  obtain ⟨m, hm⟩ := hall _ _ match_path match_triangle
  have pf (a b : Fin 3) (he : ({a,b} : Finset _) ∈ shortPath) :
      ({p a,p b} : Finset _) ∈ A.faces := by rw [← map_pair]; exact hp _ (edge_face he)
  have mf (a b : Fin 4) (he : ({a,b} : Finset _) ∈ matching) :
      ({m a,m b} : Finset _) ∈ A.faces := by rw [← map_pair]; exact hm _ (edge_face he)
  have liftP (a b : Fin 3) (he : ({a,b} : Finset _) ∈ shortPath) :
      ∃ s ∈ A.faces, s.map f = {f (p a), f (p b)} := ⟨_, pf a b he, map_pair _ _ _⟩
  have liftM (a b : Fin 4) (he : ({a,b} : Finset _) ∈ matching) :
      ∃ s ∈ A.faces, s.map f = {f (m a), f (m b)} := ⟨_, mf a b he, map_pair _ _ _⟩
  have gp (a b : Fin 3) (hne : a ≠ b) (he : ({a,b} : Finset _) ∈ shortPath) :
      ({f (p a), f (p b)} : Finset _) ∈ path :=
    mapped_edge hf path_size (fun h => hne (p.injective h)) (pf a b he)
  have gm (a b : Fin 4) (hne : a ≠ b) (he : ({a,b} : Finset _) ∈ matching) :
      ({f (m a), f (m b)} : Finset _) ∈ path :=
    mapped_edge hf path_size (fun h => hne (m.injective h)) (mf a b he)
  have mid : ∃ s ∈ A.faces, s.map f = {1,2} := by
    rcases middle_used _ _ _ (fun h => (by decide : (0 : Fin 3) ≠ 2) ((p.trans f).injective h))
      (gp 0 1 (by decide) (by decide)) (gp 1 2 (by decide) (by decide)) with h | h
    · rw [← h]; exact liftP 0 1 (by decide)
    · rw [← h]; exact liftP 1 2 (by decide)
  have mn (a b : Fin 4) (h : a ≠ b) : f (m a) ≠ f (m b) :=
    fun he => h ((m.trans f).injective he)
  have ends : (∃ s ∈ A.faces, s.map f = {0,1}) ∧ (∃ s ∈ A.faces, s.map f = {2,3}) := by
    rcases ends_used _ _ _ _ (mn 0 2 (by decide)) (mn 0 3 (by decide))
      (mn 1 2 (by decide)) (mn 1 3 (by decide))
      (gm 0 1 (by decide) (by decide)) (gm 2 3 (by decide) (by decide)) with ⟨h,k⟩ | ⟨h,k⟩
    · constructor
      · rw [← h]; exact liftM 0 1 (by decide)
      · rw [← k]; exact liftM 2 3 (by decide)
    · constructor
      · rw [← k]; exact liftM 2 3 (by decide)
      · rw [← h]; exact liftM 0 1 (by decide)
  have surj : Function.Surjective (m.trans f) :=
    Finite.surjective_of_injective (m.trans f).injective
  obtain ⟨a, ha⟩ := surj 0
  obtain ⟨b, hb⟩ := surj 1
  obtain ⟨c, hc⟩ := surj 2
  obtain ⟨d, hd⟩ := surj 3
  change f (m a) = 0 at ha
  change f (m b) = 1 at hb
  change f (m c) = 2 at hc
  change f (m d) = 3 at hd
  have distinct {x y : V} {i j : Fin 4} (hx : f x = i) (hy : f y = j) (h : i ≠ j) : x ≠ y :=
    fun he => h (hx.symm.trans ((congrArg f he).trans hy))
  apply no_path_in_triangle (g (m a)) (g (m b)) (g (m c)) (g (m d))
  · exact fun h => distinct ha hc (by decide) (g.injective h)
  · exact fun h => distinct ha hd (by decide) (g.injective h)
  · exact fun h => distinct hb hd (by decide) (g.injective h)
  · exact mapped_edge hg triangle_size (distinct ha hb (by decide)) (lift_edge ends.1 ha hb)
  · exact mapped_edge hg triangle_size (distinct hb hc (by decide)) (lift_edge mid hb hc)
  · exact mapped_edge hg triangle_size (distinct hc hd (by decide)) (lift_edge ends.2 hc hd)
