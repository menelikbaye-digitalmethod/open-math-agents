import OMAReductions.R_mo_77804_R1

open OMA.S_mo_77804

private lemma exists_source {N : ℕ} (E : Finset (Fin (N + 1) × Fin (N + 1)))
    (hacyc : IsAcyclic (N + 1) E) :
    ∃ v₀ : Fin (N + 1), ∀ u : Fin (N + 1), (u, v₀) ∉ E := by
  by_contra hno
  push_neg at hno
  choose f hf using hno
  let g : Fin (N + 2) → Fin (N + 1) := fun i => f^[i.val] 0
  have hlt : Fintype.card (Fin (N + 1)) < Fintype.card (Fin (N + 2)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hiter : ∀ d : ℕ, 0 < d → ∀ x : Fin (N + 1),
      Relation.TransGen (fun a b => (a, b) ∈ E) (f^[d] x) x := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
      intro _ x
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Relation.TransGen.single (hf x)
      · rw [Function.iterate_succ_apply']
        exact Relation.TransGen.head (hf (f^[d] x)) (ih hd x)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_ij | hlt_ji
  · have hstep : f^[j.val - i.val] (f^[i.val] 0) = f^[i.val] 0 := by
      rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega]
      exact heq.symm
    have hcyc := hiter (j.val - i.val) (by omega) (f^[i.val] 0)
    rw [hstep] at hcyc
    exact hacyc (f^[i.val] 0) hcyc
  · have hstep : f^[i.val - j.val] (f^[j.val] 0) = f^[j.val] 0 := by
      rw [← Function.iterate_add_apply, show i.val - j.val + j.val = i.val by omega]
      exact heq
    have hcyc := hiter (i.val - j.val) (by omega) (f^[j.val] 0)
    rw [hstep] at hcyc
    exact hacyc (f^[j.val] 0) hcyc

private lemma card_le_bound : ∀ N k : ℕ, k ≤ N →
    ∀ E : Finset (Fin N × Fin N), IsAcyclic N E → OutDegLe N k E →
      E.card ≤ k * (N - k) + k * (k - 1) / 2 := by
  intro N
  induction N with
  | zero =>
    intro k hk E _ _
    have hE : E = ∅ := by
      ext e; exact Fin.elim0 e.1
    subst hE; simp
  | succ N ih =>
    intro k hk E hacyc hdeg
    obtain ⟨v₀, hv₀⟩ := exists_source E hacyc
    let E' : Finset (Fin N × Fin N) :=
      Finset.univ.filter (fun e => (v₀.succAbove e.1, v₀.succAbove e.2) ∈ E)
    have hacyc' : IsAcyclic N E' := by
      intro u hu
      have hlift : ∀ a b : Fin N, Relation.TransGen (fun x y => (x, y) ∈ E') a b →
          Relation.TransGen (fun x y => (x, y) ∈ E) (v₀.succAbove a) (v₀.succAbove b) := by
        intro a b h
        induction h with
        | single hab =>
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at hab
          exact Relation.TransGen.single hab
        | tail _ hbc ih' =>
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at hbc
          exact Relation.TransGen.tail ih' hbc
      exact hacyc (v₀.succAbove u) (hlift u u hu)
    have hdeg' : OutDegLe N (min k N) E' := by
      intro u
      rw [le_min_iff]
      constructor
      · refine le_trans ?_ (hdeg (v₀.succAbove u))
        refine Finset.card_le_card_of_injOn (fun e => (v₀.succAbove e.1, v₀.succAbove e.2)) ?_ ?_
        · intro e he
          simp only [E', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he.1, by rw [he.2]⟩
        · intro e₁ _ e₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.succAbove_right_injective h2)
      · have hle : (E'.filter (fun e => e.1 = u)).card ≤ (Finset.univ : Finset (Fin N)).card := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
          exact Prod.ext (he₁.2.trans he₂.2.symm) heq
        rw [Finset.card_univ, Fintype.card_fin] at hle
        exact hle
    have hE_split : E.card = (E.filter (fun e => e.1 = v₀)).card + (E.filter (fun e => e.1 ≠ v₀)).card := by
      have hunion : E = E.filter (fun e => e.1 = v₀) ∪ E.filter (fun e => e.1 ≠ v₀) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : e.1 = v₀ <;> simp [h]
      have hdisj : Disjoint (E.filter (fun e => e.1 = v₀)) (E.filter (fun e => e.1 ≠ v₀)) := by
        rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hrest : (E.filter (fun e => e.1 ≠ v₀)).card = E'.card := by
      symm
      refine Finset.card_bij (fun e _ => (v₀.succAbove e.1, v₀.succAbove e.2)) ?_ ?_ ?_
      · intro e he
        simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he, Fin.succAbove_ne v₀ e.1⟩
      · intro e₁ _ e₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.succAbove_right_injective h2)
      · intro e he
        simp only [Finset.mem_filter] at he
        have hb : e.2 ≠ v₀ := by
          intro h
          have : (e.1, v₀) ∈ E := by rw [← h]; exact he.1
          exact hv₀ e.1 this
        obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq he.2
        obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hb
        refine ⟨(u, w), ?_, Prod.ext hu hw⟩
        simp only [E', Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hu, hw]
        exact he.1
    have hv0_deg : (E.filter (fun e => e.1 = v₀)).card ≤ min k N := by
      rw [le_min_iff]
      refine ⟨hdeg v₀, ?_⟩
      have hle : (E.filter (fun e => e.1 = v₀)).card ≤ (Finset.univ.erase v₀).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, Finset.mem_filter] at he
          refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
          intro h
          have hmem : (e.1, e.2) ∈ E := he.1
          rw [he.2, h] at hmem
          exact hv₀ v₀ hmem
        · intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
          exact Prod.ext (he₁.2.trans he₂.2.symm) heq
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hle
      simpa using hle
    have hIH := ih (min k N) (min_le_right k N) E' hacyc' hdeg'
    rw [hE_split, hrest]
    by_cases hle : k ≤ N
    · rw [min_eq_left hle] at hv0_deg hIH
      have : k * (N + 1 - k) = k * (N - k) + k := by
        rw [show N + 1 - k = (N - k) + 1 by omega, mul_add, mul_one]
      omega
    · have hk_eq : k = N + 1 := by omega
      subst hk_eq
      rw [min_eq_right (by omega : N ≤ N + 1)] at hv0_deg hIH
      have h1 : (N + 1) * N = N * (N - 1) + 2 * N := by
        cases N with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have h2 : (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      simp only [Nat.sub_self, mul_zero, zero_add, Nat.add_sub_cancel] at hIH ⊢
      omega

theorem OMA.solution : OMA.R_mo_77804_R1.H2 := by
  intro N k hk m hm
  rcases hm with ⟨E, hacyc, hdeg, rfl⟩
  exact card_le_bound N k hk E hacyc hdeg
