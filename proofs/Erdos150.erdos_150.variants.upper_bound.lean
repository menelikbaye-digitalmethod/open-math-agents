import FormalConjectures.ErdosProblems.«150»

/-!
Upper bound (1 + √5) / 2 for the growth rate of the number of minimal cuts.

Argument (a percolation / Kraft type count). Let a = 1 / φ, so a + a ^ 2 = 1. For a minimal cut T let C be a
nonempty set disjoint from T and closed under G-adjacency outside T, of least cardinality. Then 2 * #C + #T ≤ n,
because a component of G - T and the remaining part of G - T are both such sets. Colour every vertex
independently: true with weight a, false with weight a ^ 2. The colourings that are true on C and false on T have
total weight a ^ (2 * #C + #T) ≥ a ^ n. If one colouring serves T and S and the chosen sets share their base
point, then minimality gives C T ⊆ C S, and a vertex v of T outside S would contradict connectedness of
G - (T \ {v}). So each colouring serves at most n cuts, which gives at most n / a ^ n minimal cuts.

Reused from the incumbent proof: the frame of the final limit step (comparison of limits by
`le_of_tendsto_of_tendsto` with `tendsto_rpow_div`, the floor and `csSup_le` bound for `maxMinimalCuts`, the
bound n * φ ^ n and the use of real powers); taking a reachability class of G - T with respect to x, y not
reachable from each other; the smaller-side inequality 2 * #C + #T ≤ n (the size condition of its `Ext`);
the recovery of T from the small side; and the idea of leaving a set along a walk (its `reach_exit`, here
`exists_boundary_dart` of Mathlib). The weights φ ^ (-2), φ ^ (-1) correspond to the branching on one boundary
vertex in its `card_ext_le`; the induction is replaced by the weighted count.
-/

open Finset SimpleGraph Filter Real in
theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.upper_bound := by
  classical
  intro α hα
  obtain ⟨a, ha, h0, e⟩ : ∃ a, a + a ^ 2 = 1 ∧ 0 < a ∧ (1 + √5) / 2 = a⁻¹ :=
    ⟨-goldenConj, by linarith [goldenConj_sq], by linarith [goldenConj_neg], by rw [← inv_goldenRatio, inv_inv]⟩
  rw [e]
  refine le_of_tendsto_of_tendsto hα
    (by simpa using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).div_const a)
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  suffices h : Erdos150.maxMinimalCuts n ≤ ⌊n / a ^ n⌋₊ by
    have := rpow_le_rpow (z := (n : ℝ)⁻¹) (by simp) ((Nat.le_floor_iff (by positivity)).1 h) (by simp)
    rw [div_rpow (by simp) (by positivity), pow_rpow_inv_natCast (by positivity) (by omega)] at this
    simpa
  refine csSup_le ⟨_, ⊥, rfl⟩ fun _ ⟨G, e⟩ => e ▸ Nat.le_floor ?_
  let Q (T : Set _) (D : Finset _) := D.Nonempty ∧ ∀ u ∈ D, u ∉ T ∧ ∀ v ∉ T, G.Adj u v → v ∈ D
  choose C hC hm hs using show ∀ T : {T | Erdos150.IsMinimalCut G T}, ∃ C, Q T.1 C ∧ (∀ D, Q T.1 D → #C ≤ #D) ∧
      2 * #C + #{v | v ∈ T.1} ≤ n from fun ⟨T, hT, _⟩ => by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ : ∃ x y, ¬ (G.induce Tᶜ).Reachable x y := by simpa [Preconnected] using hT
    let P v := ∀ h : v ∉ T, (G.induce Tᶜ).Reachable ⟨x, hx⟩ ⟨v, h⟩
    have s {u v} (hu : u ∉ T) (h : G.Adj u v) (w : P u) : P v := fun _ => (w hu).trans (Adj.reachable (G := G.induce Tᶜ) h)
    let A : Finset (Fin n) := {v | v ∉ T}
    have q : Q T (A.filter P) := ⟨⟨x, by simpa [A, P] using hx⟩, by grind⟩
    obtain ⟨C, c, h⟩ := Set.exists_min_image {D | Q T D} card (Set.toFinite _) ⟨_, q⟩
    refine ⟨C, c, h, ?_⟩
    have := h _ q
    have := h (A.filter (¬ P ·)) ⟨⟨y, by simpa [A, P, hxy] using hy⟩, by grind [G.adj_symm]⟩
    have := card_filter_add_card_filter_not (s := A) P
    have := card_filter_add_card_filter_not (s := univ) (· ∈ T)
    simp [A] at *; omega
  choose x hx using fun T => (hC T).1
  let t T v : Finset Bool := {b | if b then v ∉ C T else v ∉ T.1}
  let F p : Finset _ := {T | p ∈ Fintype.piFinset (t T)}
  rw [le_div_iff₀ (by positivity), ← Set.fintypeCard_eq_ncard,
    ← card_univ, ← nsmul_eq_mul]
  calc
    _ ≤ ∑ T, ∏ v, ∑ b ∈ t T v, if b then a else a ^ 2 := by
      refine card_nsmul_le_sum _ _ _ fun T _ => ?_
      rw [prod_congr rfl fun v _ => show _ = a ^ ((if v ∈ C T then 2 else 0) + if v ∈ T.1 then 1 else 0) by
        have := (hC T).2 v
        by_cases v ∈ C T <;> by_cases v ∈ T.1 <;> simp_all [t, sum_filter], prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one h0.le (by nlinarith) (by simpa [sum_add_distrib, mul_comm] using hs T)
    _ ≤ ∑ p : Fin n → Bool, n * ∏ v, if p v then a else a ^ 2 := by
      simp_rw [prod_univ_sum]
      rw [sum_comm' (t' := univ) (s' := F) (by simp [F])]
      refine sum_le_sum fun p _ => ?_
      rw [sum_const, nsmul_eq_mul]
      gcongr
      have k {T S} (i : T ∈ F p) (j : S ∈ F p)
          (e : x T = x S) : T.1 ⊆ S.1 := by
        intro v hv
        by_contra
        simp [F, t] at i j
        have := eq_of_subset_of_card_le inter_subset_left
          (hm T (C T ∩ C S) ⟨⟨x T, by grind⟩, by grind⟩)
        obtain ⟨p⟩ := T.2.2 _ (Set.sdiff_singleton_ssubset.2 hv) ⟨x T, by simp; grind⟩ ⟨v, by simp⟩
        obtain ⟨⟨⟨⟨a, _⟩, ⟨b, l⟩⟩, (h : G.Adj a b)⟩, _⟩ := p.exists_boundary_dart {w | w.1 ∈ C T} (hx T) (by simp; grind)
        simp at l
        grind
      exact (card_le_card_of_injOn x (by simp) fun T i S j e =>
        Subtype.ext ((k i j e).antisymm (k j i e.symm))).trans_eq (card_fin n)
    _ = _ := by
      rw [← mul_sum, ← Fintype.sum_pow fun b : Bool => (if b then a else a ^ 2 : ℝ)]
      simp [ha]
