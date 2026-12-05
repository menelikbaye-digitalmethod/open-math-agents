import OMAStatements.S_mo_107955

open OMA.S_mo_107955

private theorem gain_step (k d : ℕ) :
    gain k d + d * (gain k d - gain k (d-1)) = (min k d : ℕ) := by
  cases d with
  | zero => simp [gain]
  | succ d =>
    simp only [Nat.succ_sub_one, gain, Finset.sum_range_succ (n := d+1)]
    push_cast
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_107955.main := by
  intro n k G inst
  classical
  let nbr (s : Finset (Fin n)) (u : Fin n) := s.filter (G.Adj u)
  let d (s : Finset (Fin n)) (u : Fin n) := (nbr s u).card
  let pot (s : Finset (Fin n)) := ∑ u ∈ s, gain k (d s u)
  have build (s : Finset (Fin n)) :
      ∃ (r : Fin n → ℕ) (b : Fin n → Finset (Fin n)),
        (∀ u ∈ s, r u < s.card ∧ (b u).card ≤ k ∧
          ∀ w ∈ b u, w ∈ s ∧ G.Adj u w ∧ r w < r u) ∧
        pot s ≤ ∑ u ∈ s, ((b u).card : ℚ) := by
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases hs : s.Nonempty
      · let loss (u : Fin n) := gain k (d s u) - gain k (d s u - 1)
        have eraseVal (v u : Fin n) (hv : v ∈ s) :
            gain k (d (s.erase v) u) =
              gain k (d s u) - (if G.Adj u v then loss u else 0) := by
          have hn : nbr (s.erase v) u = (nbr s u).erase v := by ext; simp [nbr]; tauto
          change gain k (nbr (s.erase v) u).card = _
          rw [hn]
          by_cases h : G.Adj u v
          · have hv' : v ∈ nbr s u := Finset.mem_filter.mpr ⟨hv,h⟩
            simp [h, Finset.card_erase_of_mem hv', loss, d]
          · have hv' : v ∉ nbr s u := by simp [nbr,h]
            simp [h, Finset.erase_eq_of_notMem hv', d]
        have bal (v : Fin n) (hv : v ∈ s) :
            pot s - pot (s.erase v) =
              gain k (d s v) + ∑ u ∈ s, if G.Adj u v then loss u else 0 := by
          have h0 := Finset.sum_erase_add _ (fun u => gain k (d s u)) hv
          have h1 := Finset.sum_erase_add _ (fun u => if G.Adj u v then loss u else 0) hv
          simp only [G.loopless.irrefl, if_false, add_zero] at h1
          unfold pot
          simp_rw [eraseVal v _ hv, Finset.sum_sub_distrib]
          linarith
        have total : (∑ v ∈ s, (pot s - pot (s.erase v))) =
            ∑ v ∈ s, ((min k (d s v) : ℕ) : ℚ) := by
          rw [Finset.sum_congr rfl bal, Finset.sum_add_distrib, Finset.sum_comm (s := s) (t := s)]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro u hu
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact gain_step k (d s u)
        obtain ⟨v,hv,hle⟩ := Finset.exists_le_of_sum_le hs total.le
        obtain ⟨r,b,hb,hpot⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
        obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq (s := nbr s v) (min_le_right k _)
        let r' := Function.update r v (s.erase v).card
        let b' := Function.update b v B
        refine ⟨r', b', ?_, ?_⟩
        · intro u hu
          by_cases he : u = v
          · subst u
            simp only [r',b',Function.update_self]
            refine ⟨Finset.card_lt_card (Finset.erase_ssubset hv), hcard.le.trans (min_le_left _ _), ?_⟩
            intro w hw
            obtain ⟨hws,hadj⟩ := Finset.mem_filter.mp (hB hw)
            have hwv : w ≠ v := fun h => (G.ne_of_adj hadj) h.symm
            simpa [hwv] using And.intro hws (And.intro hadj ((hb w (Finset.mem_erase.mpr ⟨hwv,hws⟩)).1))
          · have hu' := Finset.mem_erase.mpr ⟨he,hu⟩
            obtain ⟨hr,hk,hh⟩ := hb u hu'
            simp only [r', b', Function.update_of_ne he]
            refine ⟨hr.trans (Finset.card_lt_card (Finset.erase_ssubset hv)), hk, ?_⟩
            intro w hw
            obtain ⟨hw',ha,ho⟩ := hh w hw
            simpa [(Finset.mem_erase.mp hw').1] using
              And.intro (Finset.mem_of_mem_erase hw') (And.intro ha ho)
        · have hsum := Finset.sum_erase_add s (fun u => ((b' u).card : ℚ)) hv
          have hsame : (∑ u ∈ s.erase v, ((b' u).card : ℚ)) =
              ∑ u ∈ s.erase v, ((b u).card : ℚ) := by
            apply Finset.sum_congr rfl
            intro u hu
            simp [b', (Finset.mem_erase.mp hu).1]
          rw [hsame] at hsum
          have hbv : (b' v).card = min k (d s v) := by
            change (Function.update b v B v).card = _
            rw [Function.update_self]
            exact hcard
          simp only [hbv] at hsum
          calc
            pot s ≤ pot (s.erase v) + ((min k (d s v) : ℕ) : ℚ) :=
              (sub_le_iff_le_add'.mp hle)
            _ ≤ (∑ u ∈ s.erase v, ((b u).card : ℚ)) + ((min k (d s v) : ℕ) : ℚ) :=
              add_le_add hpot le_rfl
            _ = _ := hsum
      · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        exact ⟨fun _ => 0, fun _ => ∅, by simp, by simp [pot]⟩
  obtain ⟨r,b,hb,h⟩ := build Finset.univ
  refine ⟨r,b,fun v => ⟨(hb v (Finset.mem_univ _)).2.1, fun u hu =>
    ((hb v (Finset.mem_univ _)).2.2 u hu).2⟩, ?_⟩
  have hd (v : Fin n) : d Finset.univ v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]
    change (nbr Finset.univ v).card = _
    congr 1
    ext u
    simp [nbr]
  simpa [pot, hd] using h
