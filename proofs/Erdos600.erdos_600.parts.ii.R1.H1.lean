import OMAReductions.R_Erdos600_erdos_600_parts_ii_R1

-- Credit: @Oceanswave
/-! Disjoint-triangle linear lower bound `3 * (n / 3) < eFunction n r`, monotonicity
`eFunction n r ≤ eFunction n (r + 1)`, and ratio-limit bridge (`Erdos600.erdos_600.parts.ii.R1.H1`). -/

open Filter SimpleGraph
open scoped Topology Classical

private lemma card_trianglesContaining_eq {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : G.Adj u v) :
    (G.trianglesContaining s(u, v)).card =
    (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let W := Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w
  have heq : G.trianglesContaining s(u, v) = W.image (fun w => ({u, v, w} : Finset (Fin n))) := by
    ext t
    simp only [SimpleGraph.trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff, Finset.mem_image, W, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hclq, hcard3⟩, hsub⟩
      have hu_t : u ∈ t := hsub (by simp)
      have hv_t : v ∈ t := hsub (by simp)
      have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdiff_card : (t \ {u, v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, hcard3, Finset.card_pair huv_ne]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hw_mem : w ∈ t \ {u, v} := by rw [hw_eq]; exact Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
      obtain ⟨hw_t, hwu, hwv⟩ := hw_mem
      refine ⟨w, ⟨hclq hu_t hw_t (Ne.symm hwu), hclq hv_t hw_t (Ne.symm hwv)⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> assumption
      · intro hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · have hx_diff : x ∈ t \ {u, v} := by
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨hx, by push Not; exact ⟨hxu, hxv⟩⟩
            rw [hw_eq, Finset.mem_singleton] at hx_diff
            exact Or.inr (Or.inr hx_diff)
    · rintro ⟨w, ⟨huw, hvw⟩, rfl⟩
      have hwu : w ≠ u := (G.ne_of_adj huw).symm
      have hwv : w ≠ v := (G.ne_of_adj hvw).symm
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals try exact (hxy rfl).elim
        · exact huv
        · exact huw
        · exact huv.symm
        · exact hvw
        · exact huw.symm
        · exact hvw.symm
      · rw [Finset.card_insert_of_notMem (by simp [huv_ne, hwu.symm]),
          Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
      · intro x hx
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp
  rw [heq]
  refine Finset.card_image_of_injOn ?_
  intro w₁ hw₁ w₂ hw₂ heq_set
  dsimp only at heq_set
  have hw₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
  have h1 : w₁ ∈ ({u, v, w₂} : Finset (Fin n)) := by rw [← heq_set]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with rfl | rfl | h12
  · exact (G.loopless.irrefl w₁ hw₁'.1).elim
  · exact (G.loopless.irrefl w₁ hw₁'.2).elim
  · exact h12

private lemma eFunction_set_nonempty (n r : ℕ) : {e : ℕ | Erdos600.Erdos600Prop n e r}.Nonempty := by
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, fun G hG _ => ?_⟩
  have hle : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  omega

private lemma eFunction_mono (n r : ℕ) : Erdos600.eFunction n r ≤ Erdos600.eFunction n (r + 1) := by
  unfold Erdos600.eFunction
  refine Nat.sInf_le ?_
  have hmem := Nat.sInf_mem (eFunction_set_nonempty n (r + 1))
  intro G hG htri
  obtain ⟨uv, huv, hge⟩ := hmem G hG htri
  exact ⟨uv, huv, by omega⟩

private lemma disjoint_triangles_lower_bound (n r : ℕ) (hr : 2 ≤ r) :
    3 * (n / 3) < Erdos600.eFunction n r := by
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n),
      ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ x.1 / 3 = y.1 / 3 ∧ x.1 / 3 < n / 3 :=
    ⟨{ Adj := fun x y => x ≠ y ∧ x.1 / 3 = y.1 / 3 ∧ x.1 / 3 < n / 3
       symm := ⟨fun _ _ ⟨hne, hq, hlt⟩ => ⟨hne.symm, hq.symm, by omega⟩⟩
       loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have hdeg : ∀ v : Fin n, G.degree v = if v.1 / 3 < n / 3 then 2 else 0 := by
    intro v
    have hdeg_eq : G.degree v = (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
      rw [SimpleGraph.degree]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg_eq]
    split_ifs with hlt
    · let q := v.1 / 3
      let r0 := v.1 % 3
      let a : Fin n := ⟨3 * q + (r0 + 1) % 3, by omega⟩
      let b : Fin n := ⟨3 * q + (r0 + 2) % 3, by omega⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hset : (Finset.univ.filter fun w : Fin n => G.Adj v w) = {a, b} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hG]
        constructor
        · rintro ⟨hvw, hqw, _⟩
          have hne_val : v.1 ≠ w.1 := fun h => hvw (Fin.ext h)
          have hcases : w.1 = 3 * q + (r0 + 1) % 3 ∨ w.1 = 3 * q + (r0 + 2) % 3 := by omega
          rcases hcases with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
        · rintro (rfl | rfl)
          · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega, by dsimp [a]; omega, hlt⟩
          · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega, by dsimp [b]; omega, hlt⟩
      rw [hset, Finset.card_pair hab]
    · have hset : (Finset.univ.filter fun w : Fin n => G.Adj v w) = ∅ := by
        ext w; simp [hG, hlt]
      rw [hset, Finset.card_empty]
  have hedge_card : G.edgeFinset.card = 3 * (n / 3) := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin n, G.degree v = 2 * (3 * (n / 3)) := by
      simp_rw [hdeg]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcnt : (Finset.univ.filter fun v : Fin n => v.1 / 3 < n / 3).card = 3 * (n / 3) := by
        have hbij : (Finset.univ.filter fun v : Fin n => v.1 / 3 < n / 3) =
            (Finset.range (3 * (n / 3))).attach.image (fun x => ⟨x.1, by
              have hx := Finset.mem_range.mp x.2; omega⟩) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hv
            exact ⟨v.1, by omega, rfl⟩
          · rintro ⟨k, hk, hv⟩
            have : v.1 = k := (congrArg Fin.val hv).symm
            omega
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      rw [hcnt]
      ring
    omega
  have hcommon1 : ∀ u v : Fin n, G.Adj u v →
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card = 1 := by
    intro u v huv_adj
    obtain ⟨huv, hquv, hlt⟩ := (hG u v).mp huv_adj
    let q := u.1 / 3
    let c : Fin n := ⟨3 * q + (3 - u.1 % 3 - v.1 % 3), by
      have hne_val : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      omega⟩
    have hset : (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w) = {c} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hG]
      have hne_uv : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      constructor
      · rintro ⟨⟨huw, hquw, _⟩, ⟨hvw, _, _⟩⟩
        have hne_uw : u.1 ≠ w.1 := fun h => huw (Fin.ext h)
        have hne_vw : v.1 ≠ w.1 := fun h => hvw (Fin.ext h)
        apply Fin.ext
        dsimp [c]
        omega
      · rintro rfl
        refine ⟨⟨fun h => ?_, by dsimp [c]; omega, hlt⟩, ⟨fun h => ?_, by dsimp [c]; omega, by omega⟩⟩
        · have := congrArg Fin.val h; dsimp [c] at this; omega
        · have := congrArg Fin.val h; dsimp [c] at this; omega
    rw [hset, Finset.card_singleton]
  by_contra hle
  have hle' : Erdos600.eFunction n r ≤ 3 * (n / 3) := by omega
  unfold Erdos600.eFunction at hle'
  have hmem := Nat.sInf_mem (eFunction_set_nonempty n r)
  obtain ⟨uv, huv, hge⟩ := hmem G (by omega) (by
    intro uv huv
    have hout : s(uv.out.1, uv.out.2) = uv := Quot.out_eq uv
    have hmem_e : s(uv.out.1, uv.out.2) ∈ G.edgeFinset := by rwa [hout]
    have hadj : G.Adj uv.out.1 uv.out.2 := SimpleGraph.mem_edgeFinset.mp hmem_e
    have h1 := hcommon1 _ _ hadj
    have hct := card_trianglesContaining_eq G hadj
    rw [← hout]
    exact Finset.card_pos.mp (by rw [hct, h1]; omega))
  have hout : s(uv.out.1, uv.out.2) = uv := Quot.out_eq uv
  have hmem_e : s(uv.out.1, uv.out.2) ∈ G.edgeFinset := by rwa [hout]
  have hadj : G.Adj uv.out.1 uv.out.2 := SimpleGraph.mem_edgeFinset.mp hmem_e
  have h1 := hcommon1 _ _ hadj
  have hct := card_trianglesContaining_eq G hadj
  rw [← hout, hct, h1] at hge
  omega

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_ii_R1.H1 := by
  intro h2 r hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm1 : 1 ≤ m := by
    have h1 : (0 : ℝ) < 2 / ε := by positivity
    have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
    have : 0 < m := by exact_mod_cast h2'
    omega
  obtain ⟨N, hN⟩ := h2 r m hr hm1
  refine ⟨max N (3 * m + 3), fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn_big : 3 * m + 3 ≤ n := (le_max_right _ _).trans hn
  have hlb : m < Erdos600.eFunction n r := by
    have h := disjoint_triangles_lower_bound n r hr
    omega
  have hmem_r := Nat.sInf_mem (eFunction_set_nonempty n r)
  have hfor_r : ∀ G : SimpleGraph (Fin n), Erdos600.eFunction n r ≤ G.edgeFinset.card →
      (∀ u v : Fin n, G.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card) →
      ∃ u v : Fin n, G.Adj u v ∧
        r ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card := by
    intro G hGe hGtri
    have htri' : ∀ uv ∈ G.edgeFinset, (G.trianglesContaining uv).Nonempty := by
      intro uv huv
      have hout : s(uv.out.1, uv.out.2) = uv := Quot.out_eq uv
      have hmem_e : s(uv.out.1, uv.out.2) ∈ G.edgeFinset := by rwa [hout]
      have hadj : G.Adj uv.out.1 uv.out.2 := SimpleGraph.mem_edgeFinset.mp hmem_e
      rw [← hout]
      exact Finset.card_pos.mp (by rw [card_trianglesContaining_eq G hadj]; exact hGtri _ _ hadj)
    obtain ⟨uv, huv, hge⟩ := hmem_r G hGe htri'
    have hout : s(uv.out.1, uv.out.2) = uv := Quot.out_eq uv
    have hmem_e : s(uv.out.1, uv.out.2) ∈ G.edgeFinset := by rwa [hout]
    have hadj : G.Adj uv.out.1 uv.out.2 := SimpleGraph.mem_edgeFinset.mp hmem_e
    rw [← hout, card_trianglesContaining_eq G hadj] at hge
    exact ⟨uv.out.1, uv.out.2, hadj, hge⟩
  have hstep := hN n hnN (Erdos600.eFunction n r) hfor_r
  let E := ((m + 1) * Erdos600.eFunction n r + m - 1) / m
  have hE_mul : (m + 1) * Erdos600.eFunction n r ≤ m * E := by
    dsimp only [E]
    have h1 := Nat.div_add_mod ((m + 1) * Erdos600.eFunction n r + m - 1) m
    have h2' := Nat.mod_lt ((m + 1) * Erdos600.eFunction n r + m - 1) (by omega : 0 < m)
    omega
  have he1_le : Erdos600.eFunction n (r + 1) ≤ E := by
    unfold Erdos600.eFunction
    refine Nat.sInf_le fun H hHe hHtri => ?_
    have hHmul : (m + 1) * Erdos600.eFunction n r ≤ m * H.edgeFinset.card :=
      hE_mul.trans (Nat.mul_le_mul_left m hHe)
    have hHtri' : ∀ u v : Fin n, H.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card := by
      intro u v huv
      rw [← card_trianglesContaining_eq H huv]
      exact Finset.card_pos.mpr (hHtri s(u, v) (SimpleGraph.mem_edgeFinset.mpr huv))
    obtain ⟨u, v, huv, hge⟩ := hstep H hHmul hHtri'
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, by rw [card_trianglesContaining_eq H huv]; exact hge⟩
  have hE_upper : m * Erdos600.eFunction n (r + 1) ≤ (m + 2) * Erdos600.eFunction n r := by
    have h1 : m * E ≤ (m + 1) * Erdos600.eFunction n r + m - 1 := by
      dsimp only [E]
      rw [mul_comm]
      exact Nat.div_mul_le_self _ m
    have h2' : m * Erdos600.eFunction n (r + 1) ≤ m * E := Nat.mul_le_mul_left m he1_le
    have h3 : (m + 1) * Erdos600.eFunction n r + m - 1 ≤ (m + 1) * Erdos600.eFunction n r + Erdos600.eFunction n r := by
      omega
    have h4 : (m + 1) * Erdos600.eFunction n r + Erdos600.eFunction n r = (m + 2) * Erdos600.eFunction n r := by
      ring
    omega
  have hmono : Erdos600.eFunction n r ≤ Erdos600.eFunction n (r + 1) := eFunction_mono n r
  have her_pos : (0 : ℝ) < (Erdos600.eFunction n r : ℝ) := by exact_mod_cast (by omega : 0 < Erdos600.eFunction n r)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hratio_ge1 : (1 : ℝ) ≤ (Erdos600.eFunction n (r + 1) : ℝ) / (Erdos600.eFunction n r : ℝ) := by
    rw [one_le_div her_pos]
    exact_mod_cast hmono
  have hratio_le : (Erdos600.eFunction n (r + 1) : ℝ) / (Erdos600.eFunction n r : ℝ) ≤ 1 + 2 / (m : ℝ) := by
    rw [div_le_iff₀ her_pos]
    have hreal : (m : ℝ) * (Erdos600.eFunction n (r + 1) : ℝ) ≤
        ((m : ℝ) + 2) * (Erdos600.eFunction n r : ℝ) := by exact_mod_cast hE_upper
    have hdiv : (Erdos600.eFunction n (r + 1) : ℝ) ≤ ((m : ℝ) + 2) / (m : ℝ) * (Erdos600.eFunction n r : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos_r]
      linarith
    have hsplit : ((m : ℝ) + 2) / (m : ℝ) = 1 + 2 / (m : ℝ) := by field_simp
    rw [hsplit] at hdiv
    exact hdiv
  have h2m_lt : 2 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos_r]
    have h1 := (div_lt_iff₀ hε).mp hm
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith
