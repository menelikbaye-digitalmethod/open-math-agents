import FormalConjectures.ErdosProblems.«619»

/-!
# The diameter-three extension bound for triangle-free graphs

Choose an idempotent `c : V → V` making `G ⊔ star(c)` triangle-free and maximizing
`∑ u, 2 ^ |c⁻¹(u)|`. Any pair at distance `> 3` allows retargeting one endpoint to the
other's center, strictly increasing the potential without creating triangles.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.h_three_le := by
  intro V _ G _ hG
  classical
  let H (c : V → V) := G ⊔ fromRel (c · = ·)
  let F (c : V → V) u := univ.filter (c · = u)
  let g c u := 2 ^ (F c u).card
  let P (c : V → V) := (∀ v, c (c v) = c v) ∧ (H c).CliqueFree 3
  have : Nonempty (Subtype P) := ⟨⟨id, fun _ => rfl, by convert hG; ext; simp [H]; tauto⟩⟩
  obtain ⟨⟨c, hc, hH⟩, hmax⟩ := Finite.exists_max fun c : Subtype P => ∑ u, g c.1 u
  refine le_trans (Nat.sInf_le ⟨H c, le_sup_left, hH, ediam_le_iff.2 fun x y => ?_, rfl⟩) ?_
  · by_contra! hxy
    wlog hle : g c (c y) ≤ g c (c x) generalizing x y
    · exact this y x (by rwa [edist_comm]) (by omega)
    set a := c x; set b := c y
    have h1 v : (H c).edist v (c v) ≤ 1 := edist_le_one_iff_adj_or_eq.2 (by simp [H]; tauto)
    have h2 : 2 < (H c).edist a y := lt_of_not_ge fun h =>
      hxy.not_ge (((H c).edist_triangle.trans (add_le_add (h1 x) h)).trans_eq (by decide))
    have hab : a ≠ b := fun h => h2.not_ge <| by rw [h, (H c).edist_comm]; exact (h1 y).trans one_le_two
    let c' v := if v = y then a else if c v = y then v else c v
    refine (hmax ⟨c', fun v => by dsimp [c']; grind, fun t ht => by
      obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.1 ht
      have ht' h1 h2 h3 := hH {u, v, w} (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
      have hp {z} h1 h3 := h2.not_ge (edist_le (p := Walk.cons (v := z) h1 (.cons h3 .nil)))
      have hs {p q} (h : (H c').Adj p q) : (H c).Adj p q ∨ p = a ∧ q = y ∨ p = y ∧ q = a := by
        simp [H, c'] at h ⊢; grind
      grind [hs huv, hs huw, hs hvw, (H c).adj_comm, (H c).irrefl]⟩).not_gt ?_
    have hsub {u} (hu : u ≠ b) : F c u ⊆ F c' u := fun v hv => by simp [F, c'] at hv ⊢; grind
    have hsum f : ∑ u, g f u = g f a + (g f b + ∑ u ∈ (univ.erase a).erase b, g f u) := by
      rw [add_sum_erase _ (g f) (by simp [hab.symm]), add_sum_erase _ (g f) (mem_univ a)]
    rw [hsum c, hsum c']
    have hpow {m n} (h : m ≤ n) := Nat.pow_le_pow_right (n := 2) (by omega) h
    have := hpow (card_lt_card ⟨hsub hab, fun h => hab.symm (by simpa [F] using h (by simp [F, c'] : y ∈ F c' a))⟩)
    rw [pow_succ'] at this
    have := sum_le_sum (s := (univ.erase a).erase b) fun u hu => hpow (card_le_card (hsub (mem_erase.1 hu).1))
    have := Nat.two_pow_pos (F c' b).card
    dsimp [g] at hle ⊢; omega
  · refine (Set.ncard_le_ncard (t := ↑(univ.image fun v => s(v, c v))) ?_).trans
      (by rw [Set.ncard_coe_finset, ← card_univ]; exact card_image_le)
    rintro ⟨u, v⟩ he
    simp [H] at he ⊢
    grind [Sym2.eq_swap]
