import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-caccetta-haggkvist-conjecture.R3.H2.R1.H1`

We prove all four classical normalizations for Caccetta–Häggkvist in the non-semicomplete branch:
1. `directed_cycle_of_pos_outdegree`: when every vertex has outdegree `≥ 1` and `G` is loopless,
   pigeonhole on `|V| + 1` steps of an out-neighbor walk extracts a minimal positive period `k`
   (`2 ≤ k ≤ |V|`) giving an injective directed cycle of length `k`.
2. Digon discharge: if `G.Adj u v ∧ G.Adj v u`, then `u ≠ v` and `![u, v]` is a directed 2-cycle;
   looplessness gives `r ≤ |V| - 1 < |V|`, hence `2 ≤ ⌈|V| / r⌉₊`.
3. `oriented_nonsemicomplete_card_bound`: in an oriented loopless non-semicomplete digraph with
   minimum outdegree `r`, doubling the arc count yields `2 * n * r + 2 ≤ n * (n - 1)`, forcing
   `2 * r + 2 ≤ n`.
4. Outdegree thinning via `Finset.exists_subset_card_eq` and transport along `Fintype.equivFin V`
   yield an oriented, loopless, `r`-out-regular, non-semicomplete digraph on `Fin n`, whose
   directed cycles pull back directly to `G`.
-/

private lemma directed_cycle_of_pos_outdegree {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloopless : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, 1 ≤ OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G v) :
    ∃ k : ℕ, k ≤ Fintype.card V ∧
      OMA.S_opg_caccetta_haggkvist_conjecture.HasDirectedCycleOfLength G k := by
  classical
  have hex_out : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
      have h := hdeg v
      unfold OMA.S_opg_caccetta_haggkvist_conjecture.outdegree at h
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose f hf using hex_out
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let w : ℕ → V := fun t => f^[t] v₀
  have hw_step : ∀ t : ℕ, G.Adj (w t) (w (t + 1)) := by
    intro t
    dsimp only [w]
    rw [Function.iterate_succ_apply']
    exact hf (f^[t] v₀)
  have hlt_card : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hwab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card V + 1) => w t.val) hlt_card
  have hex_per : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card V ∧ ∃ i : ℕ, w i = w (i + k) := by
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · refine ⟨b.val - a.val, by omega, by omega, a.val, ?_⟩
      have hadd : a.val + (b.val - a.val) = b.val := by omega
      rw [hadd]
      exact hwab
    · refine ⟨a.val - b.val, by omega, by omega, b.val, ?_⟩
      have hadd : b.val + (a.val - b.val) = a.val := by omega
      rw [hadd]
      exact hwab.symm
  let k : ℕ := Nat.find hex_per
  obtain ⟨hk1, hk_le, i, hi_eq⟩ := Nat.find_spec hex_per
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    have hk_eq1 : k = 1 := by omega
    dsimp only [k] at hk_eq1
    rw [hk_eq1] at hi_eq
    have hadj := hw_step i
    rw [← hi_eq] at hadj
    exact hloopless (w i) hadj
  refine ⟨k, hk_le, hk2, fun t : Fin k => w (i + t.val), ?_, ?_⟩
  · intro t₁ t₂ ht
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hmin := Nat.find_min hex_per (m := t₂.val - t₁.val) (by omega)
      apply hmin
      refine ⟨by omega, by omega, i + t₁.val, ?_⟩
      have hadd : i + t₁.val + (t₂.val - t₁.val) = i + t₂.val := by omega
      rw [hadd]
      exact ht
    · have hmin := Nat.find_min hex_per (m := t₁.val - t₂.val) (by omega)
      apply hmin
      refine ⟨by omega, by omega, i + t₂.val, ?_⟩
      have hadd : i + t₂.val + (t₁.val - t₂.val) = i + t₁.val := by omega
      rw [hadd]
      exact ht.symm
  · intro t
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hrot_val : (finRotate k t).val = if t.val + 1 = k then 0 else t.val + 1 := by
      have hcase : ∀ (m : ℕ) (x : Fin (m + 1)),
          (finRotate (m + 1) x).val = if x.val + 1 = m + 1 then 0 else x.val + 1 := by
        intro m x
        rw [coe_finRotate x]
        by_cases hx : x = Fin.last m
        · rw [if_pos hx, hx]
          simp
        · rw [if_neg hx]
          have hne : x.val + 1 ≠ m + 1 := by
            intro h
            apply hx
            exact Fin.ext (by rw [Fin.val_last]; omega)
          rw [if_neg hne]
      revert t
      rw [hm]
      intro t
      exact hcase m t
    dsimp only
    rw [hrot_val]
    by_cases hlast : t.val + 1 = k
    · rw [if_pos hlast, add_zero, hi_eq]
      have heq : i + t.val + 1 = i + k := by omega
      rw [← heq]
      exact hw_step (i + t.val)
    · rw [if_neg hlast]
      have heq : i + (t.val + 1) = i + t.val + 1 := by omega
      rw [heq]
      exact hw_step (i + t.val)

private lemma oriented_nonsemicomplete_card_bound {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (r : ℕ)
    (hloopless : ∀ v : V, ¬ G.Adj v v)
    (horient : ∀ u v : V, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v : V, r ≤ OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G v)
    (u₀ v₀ : V) (huv : u₀ ≠ v₀) (hno1 : ¬ G.Adj u₀ v₀) (hno2 : ¬ G.Adj v₀ u₀) :
    2 * r + 2 ≤ Fintype.card V := by
  classical
  let n : ℕ := Fintype.card V
  have hsum_deg_ge : n * r ≤ ∑ u : V, OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G u := by
    calc n * r = ∑ _u : V, r := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ u : V, OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G u :=
          Finset.sum_le_sum (fun u _ => hdeg u)
  have hdeg_eq : ∀ u : V,
      OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G u =
        ∑ v : V, if G.Adj u v then 1 else 0 := by
    intro u
    unfold OMA.S_opg_caccetta_haggkvist_conjecture.outdegree
    rw [Finset.card_filter]
  have htwo_sum : 2 * ∑ u : V, OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G u =
      ∑ u : V, ∑ v : V, ((if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0)) := by
    simp_rw [hdeg_eq]
    rw [two_mul]
    have hswap : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) =
        ∑ u : V, ∑ v : V, if G.Adj v u then 1 else 0 := Finset.sum_comm
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
  have hpair_sum :
      (∑ u : V, ∑ v : V, if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then (1 : ℕ) else 0) = 2 := by
    have hrow : ∀ u : V,
        (∑ v : V, if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then (1 : ℕ) else 0) =
          if u = u₀ ∨ u = v₀ then 1 else 0 := by
      intro u
      by_cases hu1 : u = u₀
      · rw [hu1, if_pos (Or.inl rfl)]
        have hrew : (∑ v : V, if (u₀ = u₀ ∧ v = v₀) ∨ (u₀ = v₀ ∧ v = u₀) then (1 : ℕ) else 0) =
            ∑ v : V, if v = v₀ then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v = v₀
          · rw [if_pos (Or.inl ⟨rfl, hv⟩), if_pos hv]
          · rw [if_neg (fun h => h.elim (fun h1 => hv h1.2) (fun h2 => huv h2.1)),
              if_neg hv]
        rw [hrew, Finset.sum_ite_eq' Finset.univ v₀ (fun _ => (1 : ℕ)), if_pos (Finset.mem_univ v₀)]
      · by_cases hu2 : u = v₀
        · rw [hu2, if_pos (Or.inr rfl)]
          have hrew : (∑ v : V, if (v₀ = u₀ ∧ v = v₀) ∨ (v₀ = v₀ ∧ v = u₀) then (1 : ℕ) else 0) =
              ∑ v : V, if v = u₀ then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v = u₀
            · rw [if_pos (Or.inr ⟨rfl, hv⟩), if_pos hv]
            · rw [if_neg (fun h => h.elim (fun h1 => huv h1.1.symm) (fun h2 => hv h2.2)),
                if_neg hv]
          rw [hrew, Finset.sum_ite_eq' Finset.univ u₀ (fun _ => (1 : ℕ)), if_pos (Finset.mem_univ u₀)]
        · rw [if_neg (fun h => h.elim hu1 hu2)]
          apply Finset.sum_eq_zero
          intro v _
          rw [if_neg (fun h => h.elim (fun h1 => hu1 h1.1) (fun h2 => hu2 h2.1))]
    simp_rw [hrow]
    rw [← Finset.card_filter]
    have hfilt : Finset.univ.filter (fun u : V => u = u₀ ∨ u = v₀) = {u₀, v₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    rw [hfilt, Finset.card_pair huv]
  have hoff_diag : (∑ u : V, ∑ v : V, if u = v then (0 : ℕ) else 1) = n * (n - 1) := by
    have hrow : ∀ u : V, (∑ v : V, if u = v then (0 : ℕ) else 1) = n - 1 := by
      intro u
      have hrew : (∑ v : V, if u = v then (0 : ℕ) else 1) =
          (Finset.univ.filter (fun v : V => v ≠ u)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : u = v
        · rw [if_pos h, if_neg (by intro hne; exact hne h.symm)]
        · rw [if_neg h, if_pos (Ne.symm h)]
      rw [hrew]
      have hfilt : Finset.univ.filter (fun v : V => v ≠ u) = Finset.univ.erase u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpt : ∀ u v : V,
      ((if G.Adj u v then (1 : ℕ) else 0) + (if G.Adj v u then 1 else 0)) +
        (if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then 1 else 0) ≤
        if u = v then 0 else 1 := by
    intro u v
    by_cases heq : u = v
    · rw [heq, if_pos rfl, if_neg (hloopless v)]
      have hnotp : ¬ ((v = u₀ ∧ v = v₀) ∨ (v = v₀ ∧ v = u₀)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)
      rw [if_neg hnotp]
    · rw [if_neg heq]
      by_cases hp : (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)
      · rw [if_pos hp]
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [if_neg hno1, if_neg hno2]
        · rw [if_neg hno2, if_neg hno1]
      · rw [if_neg hp]
        by_cases h1 : G.Adj u v
        · rw [if_pos h1, if_neg (horient u v h1)]
        · rw [if_neg h1]
          by_cases h2 : G.Adj v u
          · rw [if_pos h2]
          · rw [if_neg h2]; omega
  have hsum_le :
      (∑ u : V, ∑ v : V, ((if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0))) +
        (∑ u : V, ∑ v : V, if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then (1 : ℕ) else 0) ≤
        ∑ u : V, ∑ v : V, if u = v then (0 : ℕ) else 1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => hpt u v
  rw [← htwo_sum, hpair_sum, hoff_diag] at hsum_le
  have hkey : 2 * n * r + 2 ≤ n * (n - 1) := by
    have : 2 * (n * r) ≤ 2 * ∑ u : V, OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G u :=
      Nat.mul_le_mul_left 2 hsum_deg_ge
    nlinarith
  have hn2 : 2 ≤ n := by
    have hsub : ({u₀, v₀} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair huv, Finset.card_univ] at hcard
    exact hcard
  by_contra hlt
  have hle1 : n - 1 ≤ 2 * r := by omega
  have hmul : n * (n - 1) ≤ n * (2 * r) := Nat.mul_le_mul_left n hle1
  nlinarith

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1.H1 := by
  intro hfin V _ _ G _ r hr hloopless hdeg hnonsemi
  classical
  by_cases hr1 : r = 1
  · rw [hr1] at hdeg ⊢
    obtain ⟨k, hk_le, hcyc⟩ := directed_cycle_of_pos_outdegree G hloopless hdeg
    refine ⟨k, ?_, hcyc⟩
    simp only [Nat.cast_one, div_one, Nat.ceil_natCast]
    exact hk_le
  · have hr2 : 2 ≤ r := by omega
    by_cases hdigon : ∃ u v : V, G.Adj u v ∧ G.Adj v u
    · obtain ⟨u, v, huv, hvu⟩ := hdigon
      have hne : u ≠ v := fun h => hloopless u (h ▸ huv)
      have hr_lt_n : r < Fintype.card V := by
        have hle := hdeg u
        unfold OMA.S_opg_caccetta_haggkvist_conjecture.outdegree at hle
        have hsub : Finset.univ.filter (fun w => G.Adj u w) ⊆ Finset.univ.erase u := by
          intro w hw
          have hadj := (Finset.mem_filter.mp hw).2
          have hwu : w ≠ u := fun h => hloopless u (h ▸ hadj)
          exact Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        have hcard : (Finset.univ.filter (fun w => G.Adj u w)).card ≤ Fintype.card V - 1 := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at this
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      have hceil_ge2 : 2 ≤ ⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ := by
        have hr_pos : (0 : ℚ) < (r : ℚ) := by positivity
        have hgt1 : (1 : ℚ) < (Fintype.card V : ℚ) / (r : ℚ) := by
          rw [one_lt_div hr_pos]
          exact_mod_cast hr_lt_n
        have hle_c : (Fintype.card V : ℚ) / (r : ℚ) ≤ (⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ : ℚ) :=
          Nat.le_ceil _
        have hgt1_nat : (1 : ℚ) < (⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ : ℚ) :=
          lt_of_lt_of_le hgt1 hle_c
        have h1lt : 1 < ⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ := by exact_mod_cast hgt1_nat
        omega
      let c : Fin 2 → V := fun i => if i.val = 0 then u else v
      refine ⟨2, hceil_ge2, le_refl 2, c, ?_, ?_⟩
      · intro i j hij
        fin_cases i
        · fin_cases j
          · rfl
          · dsimp only [c] at hij
            exact absurd hij hne
        · fin_cases j
          · dsimp only [c] at hij
            exact absurd hij hne.symm
          · rfl
      · intro i
        fin_cases i
        · simpa [c] using huv
        · simpa [c] using hvu
    · have horient : ∀ u v : V, G.Adj u v → ¬ G.Adj v u := fun u v huv hvu =>
        hdigon ⟨u, v, huv, hvu⟩
      have hex_nonadj : ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ ¬ G.Adj u₀ v₀ ∧ ¬ G.Adj v₀ u₀ := by
        by_contra hnone
        apply hnonsemi
        intro u v huv
        by_contra hneither
        apply hnone
        exact ⟨u, v, huv, fun h => hneither (Or.inl h), fun h => hneither (Or.inr h)⟩
      obtain ⟨u₀, v₀, huv_ne, hno1, hno2⟩ := hex_nonadj
      have hcard_ge : 2 * r + 2 ≤ Fintype.card V :=
        oriented_nonsemicomplete_card_bound G r hloopless horient hdeg u₀ v₀ huv_ne hno1 hno2
      have hsub_ex : ∀ v : V,
          ∃ N : Finset V, N ⊆ Finset.univ.filter (fun w => G.Adj v w) ∧ N.card = r :=
        fun v => Finset.exists_subset_card_eq (hdeg v)
      choose N hN_sub hN_card using hsub_ex
      let n : ℕ := Fintype.card V
      let e : V ≃ Fin n := Fintype.equivFin V
      let G' : Digraph (Fin n) := { Adj := fun i j => e.symm j ∈ N (e.symm i) }
      have hG'_sub : ∀ i j : Fin n, G'.Adj i j → G.Adj (e.symm i) (e.symm j) := fun i j h =>
        (Finset.mem_filter.mp (hN_sub (e.symm i) h)).2
      have hG'_loopless : ∀ i : Fin n, ¬ G'.Adj i i := fun i h =>
        hloopless (e.symm i) (hG'_sub i i h)
      have hG'_orient : ∀ i j : Fin n, G'.Adj i j → ¬ G'.Adj j i := fun i j hij hji =>
        horient (e.symm i) (e.symm j) (hG'_sub i j hij) (hG'_sub j i hji)
      have hG'_deg : ∀ i : Fin n,
          OMA.S_opg_caccetta_haggkvist_conjecture.outdegree G' i = r := by
        intro i
        unfold OMA.S_opg_caccetta_haggkvist_conjecture.outdegree
        have hfilt : Finset.univ.filter (fun j : Fin n => G'.Adj i j) =
            (N (e.symm i)).image e := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj
            exact ⟨e.symm j, hj, e.apply_symm_apply j⟩
          · rintro ⟨w, hw, rfl⟩
            change e.symm (e w) ∈ N (e.symm i)
            rwa [e.symm_apply_apply]
        rw [hfilt, Finset.card_image_of_injective _ e.injective, hN_card (e.symm i)]
      have hG'_nonsemi : ∃ i j : Fin n, i ≠ j ∧ ¬ G'.Adj i j ∧ ¬ G'.Adj j i := by
        refine ⟨e u₀, e v₀, fun h => huv_ne (e.injective h), ?_, ?_⟩
        · intro h
          have h1 := hG'_sub (e u₀) (e v₀) h
          rw [e.symm_apply_apply, e.symm_apply_apply] at h1
          exact hno1 h1
        · intro h
          have h1 := hG'_sub (e v₀) (e u₀) h
          rw [e.symm_apply_apply, e.symm_apply_apply] at h1
          exact hno2 h1
      obtain ⟨k, hk_le, hk2, c, hc_inj, hc_adj⟩ :=
        hfin n r G' hr2 hcard_ge hG'_loopless hG'_orient hG'_deg hG'_nonsemi
      refine ⟨k, hk_le, hk2, fun t => e.symm (c t), ?_, ?_⟩
      · intro t₁ t₂ h
        exact hc_inj (e.symm.injective h)
      · intro t
        exact hG'_sub (c t) (c (finRotate k t)) (hc_adj t)
