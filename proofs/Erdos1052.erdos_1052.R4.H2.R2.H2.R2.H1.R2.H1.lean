import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2
import Mathlib

/-! Subset max-cut averaging via single-element flip involutions on the powerset. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2.H1 := by
  classical
  intro s t f _
  let P := s.powerset
  let G := t.filter (fun p => 2 ≤ (s.filter (fun q => p ∣ f q)).card)
  let cut (u : Finset ℕ) (p : ℕ) : Prop :=
    p ∣ Nat.gcd (∏ q ∈ u, f q) (∏ q ∈ s \ u, f q)
  let ind (u : Finset ℕ) (p : ℕ) : ℕ := if cut u p then 1 else 0
  have sep_cut {w : Finset ℕ} {p x y : ℕ} (hx : x ∈ w) (hyS : y ∈ s) (hy : y ∉ w)
      (hpx : p ∣ f x) (hpy : p ∣ f y) : ind w p = 1 := by
    have hc : cut w p := Nat.dvd_gcd
      (hpx.trans (Finset.dvd_prod_of_mem f hx))
      (hpy.trans (Finset.dvd_prod_of_mem f (Finset.mem_sdiff.mpr ⟨hyS, hy⟩)))
    dsimp only [ind]
    exact if_pos hc
  have hp_avg : ∀ p ∈ G, P.card ≤ 2 * ∑ u ∈ P, ind u p := by
    intro p hpG
    have h2 : 1 < (s.filter (fun q => p ∣ f q)).card := by
      have := (Finset.mem_filter.mp hpG).2
      omega
    obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp h2
    obtain ⟨haS, hpfa⟩ := Finset.mem_filter.mp haF
    obtain ⟨hbS, hpfb⟩ := Finset.mem_filter.mp hbF
    let τ : Finset ℕ → Finset ℕ := fun u => if a ∈ u then u.erase a else insert a u
    have hτP : ∀ u ∈ P, τ u ∈ P := by
      intro u hu
      have hus : u ⊆ s := Finset.mem_powerset.mp hu
      dsimp only [P, τ]
      split_ifs with ha
      · exact Finset.mem_powerset.mpr ((Finset.erase_subset a u).trans hus)
      · exact Finset.mem_powerset.mpr (Finset.insert_subset haS hus)
    have hτ_inv : ∀ u ∈ P, τ (τ u) = u := by
      intro u _
      dsimp only [τ]
      by_cases ha : a ∈ u
      · rw [if_pos ha, if_neg (Finset.notMem_erase a u), Finset.insert_erase ha]
      · rw [if_neg ha, if_pos (Finset.mem_insert_self a u), Finset.erase_insert ha]
    have hsum_eq : ∑ u ∈ P, ind (τ u) p = ∑ v ∈ P, ind v p :=
      Finset.sum_nbij' τ τ hτP hτP hτ_inv hτ_inv (fun _ _ => rfl)
    have hpair_ge : ∀ u ∈ P, 1 ≤ ind u p + ind (τ u) p := by
      intro u _
      by_cases ha : a ∈ u <;> by_cases hb : b ∈ u
      · have hb_τ : b ∈ τ u := by
          dsimp only [τ]; rw [if_pos ha]
          exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have ha_τ : a ∉ τ u := by
          dsimp only [τ]; rw [if_pos ha]
          exact Finset.notMem_erase a u
        have h1 := sep_cut hb_τ haS ha_τ hpfb hpfa
        omega
      · have h1 := sep_cut ha hbS hb hpfa hpfb
        omega
      · have h1 := sep_cut hb haS ha hpfb hpfa
        omega
      · have ha_τ : a ∈ τ u := by
          dsimp only [τ]; rw [if_neg ha]
          exact Finset.mem_insert_self a u
        have hb_τ : b ∉ τ u := by
          dsimp only [τ]; rw [if_neg ha]
          intro hm
          rcases Finset.mem_insert.mp hm with hba | hbu
          · exact hab hba.symm
          · exact hb hbu
        have h1 := sep_cut ha_τ hbS hb_τ hpfa hpfb
        omega
    have hsum_ge : P.card ≤ ∑ u ∈ P, (ind u p + ind (τ u) p) := by
      calc P.card = ∑ _u ∈ P, 1 := by simp
        _ ≤ ∑ u ∈ P, (ind u p + ind (τ u) p) := Finset.sum_le_sum hpair_ge
    rw [Finset.sum_add_distrib, hsum_eq] at hsum_ge
    omega
  have htotal : G.card * P.card ≤ ∑ u ∈ P, 2 * ∑ p ∈ G, ind u p := by
    calc G.card * P.card
        = ∑ _p ∈ G, P.card := by simp
      _ ≤ ∑ p ∈ G, 2 * ∑ u ∈ P, ind u p := Finset.sum_le_sum hp_avg
      _ = ∑ p ∈ G, ∑ u ∈ P, 2 * ind u p := by
          refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
      _ = ∑ u ∈ P, ∑ p ∈ G, 2 * ind u p := Finset.sum_comm
      _ = ∑ u ∈ P, 2 * ∑ p ∈ G, ind u p := by
          refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset s⟩
  by_contra! hbad
  have hub : ∀ u ∈ P, 2 * (∑ p ∈ G, ind u p) + 1 ≤ G.card := by
    intro u huP
    have hlt := hbad u (Finset.mem_powerset.mp huP)
    have hle_t : ∑ p ∈ G, ind u p ≤ (t.filter (fun p => cut u p)).card := by
      have heq : ∑ p ∈ G, ind u p = (G.filter (fun p => cut u p)).card := by
        simp [ind, Finset.card_filter]
      rw [heq]
      exact Finset.card_le_card fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2⟩
    change 2 * (t.filter (fun p => cut u p)).card < G.card at hlt
    omega
  have hsum_ub := Finset.sum_le_sum hub
  rw [Finset.sum_add_distrib] at hsum_ub
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_ub
  rw [Nat.mul_comm P.card G.card] at hsum_ub
  omega
