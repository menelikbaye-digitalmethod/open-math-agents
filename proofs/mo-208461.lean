import OMAStatements.S_mo_208461
import Mathlib

open OMA.S_mo_208461

private theorem dist_edge {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    graphDistance G u v ≤ 1 := by
  exact Nat.sInf_le ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, rfl⟩

private theorem short_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hex : Nonempty (G.Walk u v)) (h : graphDistance G u v ≤ 1) : G.Adj u v := by
  obtain ⟨p⟩ := hex
  obtain ⟨q, hq⟩ := Nat.sInf_mem (show {k | ∃ p : G.Walk u v, p.length = k}.Nonempty from ⟨p.length, p, rfl⟩)
  change q.length = graphDistance G u v at hq
  have hh : q.length ≤ 1 := hq.le.trans h
  cases q with
  | nil => exact (hne rfl).elim
  | cons e q =>
    cases q with
    | nil => exact e
    | cons f q => simp [SimpleGraph.Walk.length] at hh

private theorem no_resolve {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hau : G.Adj a u) (hvb : G.Adj v b)
    (hav : a ≠ v) (hub : u ≠ b) (h : (strongResolving G).Adj u v) :
    G.Adj a v ∧ G.Adj u b := by
  refine ⟨short_adj hav ⟨.cons hau (.cons huv .nil)⟩ ((h.2.1 a hau.symm).trans (dist_edge huv)), ?_⟩
  exact (short_adj hub.symm ⟨.cons hvb.symm (.cons huv.symm .nil)⟩
    ((h.2.2 b hvb).trans (dist_edge huv.symm))).symm

private theorem forward {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 4 ≤ n)
    (H : Noncrossing G) {u v : Fin n} (h₁ : u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val + 1 = n)) :
    (strongResolving G)ᶜ.Adj u v := by
  have huv : Boundary u v := by unfold Boundary; tauto
  change u ≠ v ∧ ¬ (strongResolving G).Adj u v
  refine ⟨(H.1 huv).ne, ?_⟩
  intro h
  have up := u.isLt
  have vp := v.isLt
  rcases h₁ with h₁ | ⟨hz, hl⟩
  · let a : Fin n := ⟨if u.val = 0 then n-1 else u.val-1, by split <;> omega⟩
    let b : Fin n := ⟨if v.val+1 = n then 0 else v.val+1, by split <;> omega⟩
    have ha : Boundary a u := by
      unfold Boundary
      dsimp [a]
      split <;> omega
    have hb : Boundary v b := by
      unfold Boundary
      dsimp [b]
      split <;> omega
    have hav : a ≠ v := by
      intro e
      have ee := congrArg Fin.val e
      dsimp [a] at ee
      split at ee <;> omega
    have hub : u ≠ b := by
      intro e
      have ee := congrArg Fin.val e
      dsimp [b] at ee
      split at ee <;> omega
    obtain ⟨e, f⟩ := no_resolve (H.1 huv) (H.1 ha) (H.1 hb) hav hub h
    by_cases hz : u.val = 0 <;> by_cases hl : v.val+1 = n
    · omega
    · exact H.2 (show u < v by change u.val < v.val; omega)
        (show v < b by change v.val < b.val; simp [b, hl])
        (show b < a by change b.val < a.val; simp [a, b, hz, hl]; omega) f e.symm
    · exact H.2 (show b < a by change b.val < a.val; simp [a, b, hz, hl]; omega)
        (show a < u by change a.val < u.val; simp [a, hz]; omega)
        (show u < v by change u.val < v.val; omega) f.symm e
    · exact H.2 (show a < u by change a.val < u.val; simp [a, hz]; omega)
        (show u < v by change u.val < v.val; omega)
        (show v < b by change v.val < b.val; simp [b, hl]) e f
  · let a : Fin n := ⟨1, by omega⟩
    let b : Fin n := ⟨n-2, by omega⟩
    have ha : Boundary a u := by unfold Boundary; dsimp [a]; omega
    have hb : Boundary v b := by unfold Boundary; dsimp [b]; omega
    have hav : a ≠ v := by intro e; have := congrArg Fin.val e; dsimp [a] at this; omega
    have hub : u ≠ b := by intro e; have := congrArg Fin.val e; dsimp [b] at this; omega
    obtain ⟨e, f⟩ := no_resolve (H.1 huv) (H.1 ha) (H.1 hb) hav hub h
    exact H.2 (show u < a by change u.val < a.val; dsimp [a]; omega)
      (show a < b by change a.val < b.val; dsimp [a,b]; omega)
      (show b < v by change b.val < v.val; dsimp [b]; omega) f e

theorem OMA.solution : type_of% @OMA.S_mo_208461.main := by
  intro n G hn H
  by_cases ht : n = 3
  · subst n
    left
    refine ⟨rfl, ?_⟩
    have allAdj (u v : Fin 3) (h : u ≠ v) : G.Adj u v := by
      apply H.1
      have hu := u.isLt
      have hv := v.isLt
      have hvu : u.val ≠ v.val := fun e => h (Fin.ext e)
      unfold Boundary
      omega
    have leOne (u v : Fin 3) : graphDistance G u v ≤ 1 := by
      by_cases h : u = v
      · subst v
        exact (Nat.sInf_le ⟨SimpleGraph.Walk.nil, rfl⟩ : graphDistance G u u ≤ 0).trans (by decide)
      · exact dist_edge (allAdj u v h)
    have one (u v : Fin 3) (h : u ≠ v) : 1 ≤ graphDistance G u v := by
      obtain ⟨p, hp⟩ := Nat.sInf_mem (show {k | ∃ p : G.Walk u v, p.length = k}.Nonempty from
        ⟨1, .cons (allAdj u v h) .nil, rfl⟩)
      change p.length = graphDistance G u v at hp
      rw [← hp]
      cases p with
      | nil => exact (h rfl).elim
      | cons a p => simp [SimpleGraph.Walk.length]
    ext u v
    change (u ≠ v ∧ _ ∧ _) ↔ u ≠ v
    exact ⟨And.left, fun h => ⟨h, fun w _ => (leOne w v).trans (one u v h),
      fun w _ => (leOne w u).trans (one v u h.symm)⟩⟩
  · right
    have h4 : 4 ≤ n := by omega
    refine ⟨h4, ?_⟩
    intro u v h
    rcases h with h | h | h | h
    · exact forward h4 H (Or.inl h)
    · exact (forward h4 H (Or.inl h)).symm
    · exact forward h4 H (Or.inr h)
    · exact (forward h4 H (Or.inr h)).symm
