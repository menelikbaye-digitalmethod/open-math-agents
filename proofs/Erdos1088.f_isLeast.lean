import FormalConjectures.ErdosProblems.«1088»

/-! Proof of Erdos1088.f_isLeast via 4-uniform Ramsey and orthogonal vectors. -/

open Finset
open scoped RealInnerProductSpace EuclideanGeometry

private lemma ramsey {α C : Type*} [LinearOrder α] [Fintype C] [Nonempty C] :
    ∀ r k, ∃ N, ∀ s : Finset α, N ≤ s.card → ∀ f : (Fin r → α) → C,
      ∃ t ⊆ s, k ≤ t.card ∧ ∃ c, ∀ v : Fin r → α, StrictMono v → (∀ i, v i ∈ t) → f v = c := by
  classical
  intro r
  induction r with
  | zero =>
    exact fun k => ⟨k, fun s hs f =>
      ⟨s, Subset.rfl, hs, f Fin.elim0, fun v _ _ => congrArg f (Subsingleton.elim v _)⟩⟩
  | succ r ih =>
    have step : ∀ M, ∃ N, ∀ s : Finset α, N ≤ s.card → ∀ f : (Fin (r + 1) → α) → C,
        ∃ u ⊆ s, M ≤ u.card ∧ ∃ g : α → C,
          ∀ v : Fin (r + 1) → α, StrictMono v → (∀ i, v i ∈ u) → f v = g (v 0) := by
      intro M
      induction M with
      | zero => exact ⟨0, fun _ _ _ => ⟨∅, by simp, le_rfl, fun _ => Classical.arbitrary C, fun _ _ hv => by cases hv 0⟩⟩
      | succ M ihM =>
        obtain ⟨N₁, hN₁⟩ := ihM
        obtain ⟨N₂, hN₂⟩ := ih N₁
        refine ⟨N₂ + 1, fun s hs f => ?_⟩
        have hne : s.Nonempty := card_pos.mp (by omega)
        set x := s.min' hne
        have hx := min'_mem s hne
        obtain ⟨s₁, hs₁, hs₁c, c₀, hc₀⟩ :=
          hN₂ (s.erase x) (by rw [card_erase_of_mem hx]; omega) (fun w => f (Fin.cons x w))
        obtain ⟨u₁, hu₁, hu₁c, g₁, hg₁⟩ := hN₁ s₁ hs₁c f
        have hxlt {y} (hy : y ∈ u₁) : x < y := s.min'_lt_of_mem_erase_min' hne (hs₁ (hu₁ hy))
        refine ⟨insert x u₁, insert_subset hx (hu₁.trans (hs₁.trans (erase_subset x s))),
          by rw [card_insert_of_notMem (fun h => lt_irrefl x (hxlt h))]; omega,
          fun z => if z = x then c₀ else g₁ z, fun v hv hvu => ?_⟩
        dsimp only
        rcases mem_insert.mp (hvu 0) with h0 | h0
        · rw [if_pos h0, ← Fin.cons_self_tail v, h0]
          exact hc₀ _ (hv.comp Fin.strictMono_succ) (fun i =>
            hu₁ ((mem_insert.mp (hvu i.succ)).resolve_left (h0 ▸ (hv (Fin.succ_pos i)).ne')))
        · rw [if_neg (hxlt h0).ne']
          exact hg₁ v hv (fun i => (mem_insert.mp (hvu i)).resolve_left
            (lt_of_lt_of_le (hxlt h0) (hv.monotone (Fin.zero_le i))).ne')
    intro k
    obtain ⟨N, hN⟩ := step (Fintype.card C * k)
    refine ⟨N, fun s hs f => ?_⟩
    obtain ⟨u, hus, hu, g, hg⟩ := hN s hs f
    obtain ⟨c, -, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := u) (f := g) (n := k)
      (fun _ _ => mem_univ _) univ_nonempty (by rwa [card_univ])
    exact ⟨u.filter (g · = c), (filter_subset _ u).trans hus, hc, c, fun v hv hvt => by
      rw [hg v hv (fun i => filter_subset _ u (hvt i)), (mem_filter.mp (hvt 0)).2]⟩

/- A squared distance matrix has a mixed difference equal to an inner product.
Moving both endpoints of one edge leaves at least one endpoint move invisible
to any distinct edge. A fixed equality pattern would therefore give too many
mutually orthogonal nonzero vectors. -/

set_option maxHeartbeats 600000 in
private lemma no_pattern {d : ℕ} {z : Fin (8 * d + 16) → ℝ^d} (hz : Function.Injective z)
    {a b c g : Fin 4} (hab : a < b) (hcg : c < g) (hne : b = g → a ≠ c)
    (hdist : ∀ φ : Fin 4 → Fin (8 * d + 16), StrictMono φ →
      dist (z (φ a)) (z (φ b)) = dist (z (φ c)) (z (φ g))) : False := by
  let pt (r : Fin (d + 1)) (i : Fin 2) : Fin (8 * d + 16) := ⟨8 * r.val + 4 + i.val, by omega⟩
  let w (r : Fin (d + 1)) := z (pt r 1) - z (pt r 0)
  suffices LinearIndependent ℝ w by simpa using this.fintype_card_le_finrank
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro r hr
    have := congrArg Fin.val (hz (sub_eq_zero.mp hr))
    simp [pt] at this
  · intro r s hrs
    wlog h : r < s generalizing r s
    · rw [real_inner_comm]
      exact this hrs.symm (by omega)
    let pos (i j : Fin 2) (t : Fin 4) : Fin (8 * d + 16) := ⟨
      if t < a then t.val else if t = a then (pt r i).val else if t < b then 8*r.val + 6 + t.val
      else if t = b then (pt s j).val else 8*s.val + 6 + t.val,
      by dsimp [pt]; split_ifs <;> omega⟩
    have mono i j : StrictMono (pos i j) := by
      intro t u htu
      simp only [Fin.lt_def, pos, pt]
      split_ifs <;> omega
    let D (i j : Fin 2) := dist (z (pos i j c)) (z (pos i j g)) ^ 2
    have edge (i j : Fin 2) : ‖z (pt r i) - z (pt s j)‖ ^ 2 = D i j := by
      apply congrArg (fun x : ℝ => x ^ 2)
      simpa [pos, hab.not_gt, hab.ne', dist_eq_norm] using hdist _ (mono i j)
    have mixed : D 0 0 + D 1 1 = D 0 1 + D 1 0 := by
      by_cases hb : b = c ∨ b = g
      · have hc : c ≠ a := by omega
        have hg : g ≠ a := by omega
        simp only [D, pos, if_neg hc, if_neg hg]
        apply add_comm
      · push Not at hb
        simp only [D, pos, if_neg (Ne.symm hb.1), if_neg (Ne.symm hb.2)]
    simp only [← edge, norm_sub_sq_real] at mixed
    simp only [w, inner_sub_left, inner_sub_right]
    linarith

theorem OMA.solution : type_of% @Erdos1088.f_isLeast := by
  intro d n
  suffices hne : (Erdos1088.cardSet d n).Nonempty from
    ⟨Nat.sInf_mem hne, fun _ => Nat.sInf_le⟩
  classical
  let : LinearOrder (ℝ^d) := linearOrderOfSTO WellOrderingRel
  obtain ⟨N, hN⟩ := ramsey (α := ℝ^d) (C := Fin 4 × Fin 4 × Fin 4 × Fin 4 → Bool) 4 (max n (8 * d + 16))
  refine ⟨max n N, le_max_left _ _, fun S hS => ?_⟩
  obtain ⟨t, hts, ht, _, hcol⟩ := hN S (by omega)
    (fun v q => decide (dist (v q.1) (v q.2.1) = dist (v q.2.2.1) (v q.2.2.2)))
  obtain ⟨u, hut, huc⟩ := exists_subset_card_eq (show n ≤ t.card by omega)
  refine ⟨u, hut.trans hts, huc, ?_⟩
  rw [Erdos1088.PairwiseDistancesDistinct, distinctDistances, ← Sym2.card_image_offDiag,
    show distanceSet u = (u.offDiag.image (Function.uncurry Sym2.mk)).image (Sym2.lift ⟨dist, dist_comm⟩)
      by rw [distanceSet, image_image]; rfl,
    card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ hdeq
  simp only [mem_coe, mem_image, mem_offDiag, Prod.exists, Function.uncurry] at hp₁ hp₂
  rcases hp₁ with ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
  rcases hp₂ with ⟨c, g, ⟨hc, hg, hcg⟩, rfl⟩
  dsimp only [Sym2.lift_mk] at hdeq
  wlog h1 : a < b generalizing a b
  · exact Sym2.eq_swap.trans (this b a hb ha hab.symm (by rwa [dist_comm]) (lt_of_le_of_ne (not_lt.mp h1) hab.symm))
  wlog h2 : c < g generalizing c g
  · exact (this g c hg hc hcg.symm (by rwa [dist_comm g]) (lt_of_le_of_ne (not_lt.mp h2) hcg.symm)).trans Sym2.eq_swap
  by_contra hne
  let v := univ.image ![a, b, c, g]
  have hvt : v ⊆ t := image_subset_iff.mpr fun i _ => by fin_cases i <;> exact hut ‹_›
  obtain ⟨e, hve, het, he⟩ := exists_subsuperset_card_eq (n := 4) hvt (card_image_le.trans (by simp)) (by omega)
  let φ := e.orderIsoOfFin he
  have hm (k : Fin 4) : ![a, b, c, g] k ∈ e := hve (mem_image_of_mem _ (mem_univ k))
  obtain ⟨t', ht', ht'c⟩ := exists_subset_card_eq (show 8 * d + 16 ≤ t.card by omega)
  let ψ := t'.orderEmbOfFin ht'c
  exact no_pattern ψ.injective (φ.symm.lt_iff_lt.mpr h1) (φ.symm.lt_iff_lt.mpr h2)
    (fun hbg hac => hne (by simp [Subtype.ext_iff] at hbg hac; rw [hac, hbg])) fun ρ hρ =>
    of_decide_eq_true ((congrFun ((hcol (ψ ∘ ρ) (ψ.strictMono.comp hρ)
      (fun _ => ht' (t'.orderEmbOfFin_mem ht'c _))).trans
      (hcol (fun i => (φ i : ℝ^d)) (fun _ _ h => φ.strictMono h) (fun i => het (φ i).2)).symm)
      (φ.symm ⟨a, hm 0⟩, φ.symm ⟨b, hm 1⟩, φ.symm ⟨c, hm 2⟩, φ.symm ⟨g, hm 3⟩)).trans
      (decide_eq_true (by simpa using hdeq)))
