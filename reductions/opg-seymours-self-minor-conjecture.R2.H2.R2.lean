import OMAReductions.R_opg_seymours_self_minor_conjecture_R2

/-!
After deleting a finite vertex set, components of a fixed positive finite size have
only finitely many possible internal graphs and attachments to the deleted vertices.
If infinitely many occur, shifting an infinite subsequence with identical patterns
omits one whole component. The residual case therefore has only finitely many
components of each bounded finite size after every finite vertex deletion.

A second construction contracts a finite-width strip of parallel rails with arbitrary
rungs and diagonal edges between consecutive layers. The finite colour records the
internal, outgoing and boundary edges of a layer. Matching that colour at the last
vertex of each contracted interval preserves even the diagonal edges across cuts.
This extends the single-rail interval construction of reduction R2.H2.R1.
The residual therefore also excludes any such strip with a finite exterior boundary.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Match each finite interface colour at the last position of its own interval.
An interval of length greater than one supplies a genuine contraction. -/
theorem matchingCuts {C : Type*} [Finite C] (c : ℕ → C) :
    ∃ b : ℕ → ℕ, b 0 = 0 ∧ StrictMono b ∧ (∃ n, b n + 1 < b (n+1)) ∧
      ∀ n, c (b (n+1) - 1) = c n := by
  classical
  let last (a : C) : ℕ := if h : BddAbove {j : ℕ | c j = a} then h.choose else 0
  obtain ⟨N, hN⟩ := (Set.finite_range last).bddAbove
  have later (i : ℕ) (large : N < i) (m : ℕ) : ∃ j > m, c j = c i := by
    by_contra! no
    have hb : BddAbove {j : ℕ | c j = c i} := ⟨m, fun j hj => by
      by_contra! gt
      exact no j gt hj⟩
    have hi : i ≤ last (c i) := by
      simpa only [last, dif_pos hb] using hb.choose_spec (show c i = c i from rfl)
    have bound := hN (Set.mem_range_self (c i))
    omega
  let b : ℕ → ℕ := Nat.rec 0 (fun i old =>
    if h : N < i then (later i h old).choose + 1 else i+1)
  have initial (n : ℕ) (hn : n ≤ N+1) : b n = n := by
    cases n with
    | zero => rfl
    | succ n => exact dif_neg (by omega : ¬ N < n)
  have recStep (i : ℕ) : b (i+1) =
      (if h : N < i then (later i h (b i)).choose + 1 else i+1) := rfl
  refine ⟨b,rfl,strictMono_nat_of_lt_succ (fun i => ?_),⟨N+1,?_⟩,?_⟩
  · rw [recStep]
    split_ifs with h
    · have := (later i h (b i)).choose_spec.1
      omega
    · rw [initial i (by omega)]
      omega
  · rw [recStep (N+1), dif_pos (Nat.lt_succ_self N)]
    have := (later (N+1) (Nat.lt_succ_self N) (b (N+1))).choose_spec.1
    omega
  · intro i
    rw [recStep]
    split_ifs with h
    · exact (later i h (b i)).choose_spec.2
    · rfl

/-- The vertices on a finite interval of one rail induce a connected graph. -/
theorem railInterval {V : Type*} (G : SimpleGraph V) (r : ℕ → V)
    (rail : ∀ n, G.Adj (r n) (r (n+1))) {l h : ℕ} (nonempty : l < h) :
    (G.induce (r '' Set.Ico l h)).Connected := by
  let S := r '' Set.Ico l h
  let x (i : ℕ) (lo : l ≤ i) (hi : i < h) : S := ⟨r i,i,⟨lo,hi⟩,rfl⟩
  have path (i : ℕ) (lo : l ≤ i) (hi : i < h) :
      (G.induce S).Reachable (x l le_rfl nonempty) (x i lo hi) := by
    induction i, lo using Nat.le_induction with
    | base => exact .rfl
    | succ i hlo ih =>
      have step : (G.induce S).Adj (x i hlo (by omega)) (x (i+1) (by omega) hi) := rail i
      exact (ih (by omega)).trans step.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨x l le_rfl nonempty, ?_⟩
  rintro ⟨_, i, hi, rfl⟩
  exact path i hi.1 hi.2

/-- A finite-width strip with straight rails and arbitrary within-layer and consecutive-layer
edges admits a proper self-minor. Vertices off the strip may have arbitrary edges among
themselves. Their neighbours on the positive layers attach through a fixed finite boundary. -/
theorem finiteWidthStrip {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (p : ℕ × Fin (k+1) ↪ V) (F : Finset V)
    (rail : ∀ n a, G.Adj (p (n,a)) (p (n+1,a)))
    (shortEdges : ∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1)
    (boundary : ∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let colour (i : ℕ) :
      (Fin (k+1) → Fin (k+1) → Bool) ×
      (Fin (k+1) → Fin (k+1) → Bool) × (Fin (k+1) → F → Bool) :=
    (fun a d => decide (G.Adj (p (i,a)) (p (i,d))),
     fun a d => decide (G.Adj (p (i,a)) (p (i+1,d))),
     fun a y => decide (G.Adj (p (i,a)) y.val))
  obtain ⟨b, zero, mono, wide, colours⟩ := matchingCuts colour
  let last (i : ℕ) := b (i+1)-1
  have endEq (i) : last i + 1 = b (i+1) := by
    have hinc : b i < b (i+1) := mono (Nat.lt_succ_self i)
    dsimp [last]
    omega
  have inside (i) : b i ≤ last i ∧ last i < b (i+1) := by
    have hinc : b i < b (i+1) := mono (Nat.lt_succ_self i)
    have := endEq i
    omega
  let segment (w : ℕ × Fin (k+1)) := (fun j => p (j,w.2)) '' Set.Ico (b w.1) (b (w.1+1))
  let B : V → Set V := Function.extend p segment (fun v => {v})
  have onStrip (w) : B (p w) = segment w := p.injective.extend_apply _ _ w
  have offStrip {v} (h : v ∉ Set.range p) : B v = {v} := Function.extend_apply' _ _ v h
  have mem (i a j) (lo : b i ≤ j) (hi : j < b (i+1)) : p (j,a) ∈ segment (i,a) :=
    ⟨j,⟨lo,hi⟩,rfl⟩
  have inStrip {w v} (h : v ∈ segment w) : v ∈ Set.range p := by
    obtain ⟨j, _, rfl⟩ := h
    exact ⟨_,rfl⟩
  have lastMem (i a) := mem i a (last i) (inside i).1 (inside i).2
  have firstMem (i a) := mem i a (b i) le_rfl (mono (Nat.lt_succ_self i))
  have endColour (i) : colour (last i) = colour i := colours i
  have segmentsDisjoint {w z : ℕ × Fin (k+1)} (ne : w ≠ z) :
      Disjoint (segment w) (segment z) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, ⟨slo,shi⟩, rfl⟩ ⟨t, ⟨tlo,thi⟩, he⟩
    have pairEq := p.injective he
    have time : t = s := congrArg Prod.fst pairEq
    have railEq := congrArg (Prod.snd : ℕ × Fin (k+1) → _) pairEq
    rcases lt_trichotomy w.1 z.1 with lt | eq | gt
    · have := mono.monotone (show w.1+1 ≤ z.1 by omega)
      omega
    · exact ne (Prod.ext eq railEq.symm)
    · have := mono.monotone (show z.1+1 ≤ w.1 by omega)
      omega
  have intEdge (i j : ℕ) (a d : Fin (k+1)) (ordered : i ≤ j)
      (edge : G.Adj (p (i,a)) (p (j,d))) :
      ∃ x ∈ segment (i,a), ∃ y ∈ segment (j,d), G.Adj x y := by
    have bound := shortEdges i j a d edge
    rcases (show j = i ∨ j = i+1 by omega) with hj | hj
    · subst j
      refine ⟨_, lastMem i a, _, lastMem i d, ?_⟩
      have h := congrArg (fun c => c.1 a d) (endColour i)
      exact of_decide_eq_true (h.trans (decide_eq_true edge))
    · subst j
      refine ⟨_, lastMem i a, _, firstMem (i+1) d, ?_⟩
      rw [← endEq i]
      have h := congrArg (fun c => c.2.1 a d) (endColour i)
      exact of_decide_eq_true (h.trans (decide_eq_true edge))
  have extEdge (i a y) (off : y ∉ Set.range p) (edge : G.Adj (p (i,a)) y) :
      ∃ x ∈ segment (i,a), G.Adj x y := by
    cases i with
    | zero => exact ⟨_, firstMem 0 a, by simpa only [zero] using edge⟩
    | succ i =>
      let Y : F := ⟨y, boundary i a y off edge⟩
      have h := congrArg (fun c => c.2.2 a Y) (endColour (i+1))
      exact ⟨_, lastMem (i+1) a, of_decide_eq_true (h.trans (decide_eq_true edge))⟩
  refine ⟨B, ⟨?_, ?_, ?_⟩, Or.inr (Or.inl ?_)⟩
  · intro v
    by_cases hv : v ∈ Set.range p
    · obtain ⟨⟨i,a⟩,rfl⟩ := hv
      rw [onStrip]
      exact railInterval G (fun j => p (j,a)) (fun j => rail j a) (mono (Nat.lt_succ_self i))
    · rw [offStrip hv]
      exact Connected.of_subsingleton
  · intro u v ne
    by_cases hu : u ∈ Set.range p <;> by_cases hv : v ∈ Set.range p
    · obtain ⟨w,rfl⟩ := hu
      obtain ⟨z,rfl⟩ := hv
      rw [onStrip,onStrip]
      exact segmentsDisjoint (fun h => ne (congrArg p h))
    · obtain ⟨w,rfl⟩ := hu
      rw [onStrip,offStrip hv]
      exact Set.disjoint_singleton_right.mpr (fun h => hv (inStrip h))
    · obtain ⟨z,rfl⟩ := hv
      rw [offStrip hu,onStrip]
      exact Set.disjoint_singleton_left.mpr (fun h => hu (inStrip h))
    · rwa [offStrip hu,offStrip hv,Set.disjoint_singleton]
  · intro u v uv
    by_cases hu : u ∈ Set.range p <;> by_cases hv : v ∈ Set.range p
    · obtain ⟨⟨i,a⟩,rfl⟩ := hu
      obtain ⟨⟨j,d⟩,rfl⟩ := hv
      rw [onStrip,onStrip]
      rcases le_total i j with h | h
      · exact intEdge i j a d h uv
      · obtain ⟨y,hy,x,hx,e⟩ := intEdge j i d a h uv.symm
        exact ⟨x,hx,y,hy,e.symm⟩
    · obtain ⟨⟨i,a⟩,rfl⟩ := hu
      obtain ⟨x,hx,e⟩ := extEdge i a v hv uv
      exact ⟨x, by rwa [onStrip], v, by rw [offStrip hv]; rfl, e⟩
    · obtain ⟨⟨j,d⟩,rfl⟩ := hv
      obtain ⟨y,hy,e⟩ := extEdge j d u hu uv.symm
      exact ⟨u, by rw [offStrip hu]; rfl, y, by rwa [onStrip], e.symm⟩
    · exact ⟨u, by rw [offStrip hu]; rfl, v, by rw [offStrip hv]; rfl, uv⟩
  · obtain ⟨i, gap⟩ := wide
    refine ⟨p (i,0), ?_⟩
    rw [onStrip]
    refine ⟨_, firstMem i 0, _, mem i 0 (b i+1) (by omega) gap, ?_⟩
    intro he
    have eq := congrArg Prod.fst (p.injective he)
    omega


/-- Infinitely many equally large finite components behind a finite boundary suffice. -/
def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) (F : Finset V) (k : ℕ),
    {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
      Nonempty (Fin (k+1) ≃ C.supp)}.Infinite →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Connected graphs with a ray for which each finite deletion leaves only finitely
many components of each fixed positive finite size, and which have no finite-width
strip of the type contracted above. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    G.Connected → (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (∀ (F : Finset V) (k : ℕ),
      {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
        Nonempty (Fin (k+1) ≃ C.supp)}.Finite) →
    (¬ ∃ (k : ℕ) (p : ℕ × Fin (k+1) ↪ V) (F : Finset V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1) ∧
      (∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F)) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2.H2 := by
  classical
  intro pieces residual V _ _ G connected ray
  by_cases h : ∀ (F : Finset V) (k : ℕ),
      {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
        Nonempty (Fin (k+1) ≃ C.supp)}.Finite
  · by_cases strip : ∃ (k : ℕ) (p : ℕ × Fin (k+1) ↪ V) (F : Finset V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1) ∧
      (∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F)
    · obtain ⟨k, p, F, rails, shortEdges, boundary⟩ := strip
      exact finiteWidthStrip G k p F rails shortEdges boundary
    · exact residual V G connected ray h strip
  · push_neg at h
    obtain ⟨F, k, infinite⟩ := h
    exact pieces V G F k infinite

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2
