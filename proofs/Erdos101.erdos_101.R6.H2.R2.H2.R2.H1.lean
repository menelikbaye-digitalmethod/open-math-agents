import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R6.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Repeatedly delete a point of degree below c |S| / 2 together with its incidences, losing at most c |S| ^ 2 / 2 of Q; two distinct points share at most one incidence, so the 12 ordered pairs inside each remaining 4-point fibre are distinct pairs of S prime, giving 12 |Q prime| <= |S prime| ^ 2.

open EuclideanGeometry

lemma oma_prune {α : Type*} [DecidableEq α] (inc : α → α → Prop) [DecidableRel inc]
    (S Q : Finset α) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∀ n : ℕ, ∀ S0 ⊆ S, S0.card = n →
      ((Q.filter (fun q => ¬ S.filter (fun a => inc a q) ⊆ S0)).card : ℝ) ≤ ((S.card : ℝ) - S0.card) * θ →
      ∃ S' ⊆ S0, (∀ a ∈ S', θ ≤ (((Q.filter (fun q => S.filter (fun b => inc b q) ⊆ S')).filter (fun q => inc a q)).card : ℝ)) ∧
        ((Q.filter (fun q => ¬ S.filter (fun a => inc a q) ⊆ S')).card : ℝ) ≤ ((S.card : ℝ) - S'.card) * θ := by
  intro n
  induction n with
  | zero =>
    intro S0 _ hc hl
    refine ⟨S0, subset_rfl, ?_, hl⟩
    intro a ha
    rw [Finset.card_eq_zero.mp hc] at ha
    simp at ha
  | succ n ih =>
    intro S0 hS0 hc hl
    by_cases hall : ∀ a ∈ S0, θ ≤ (((Q.filter (fun q => S.filter (fun b => inc b q) ⊆ S0)).filter (fun q => inc a q)).card : ℝ)
    · exact ⟨S0, subset_rfl, hall, hl⟩
    push_neg at hall
    obtain ⟨a, ha, hlt⟩ := hall
    have hc1 : (S0.erase a).card = n := by
      rw [Finset.card_erase_of_mem ha]
      omega
    have hsub : Q.filter (fun q => ¬ S.filter (fun b => inc b q) ⊆ S0.erase a) ⊆
        Q.filter (fun q => ¬ S.filter (fun b => inc b q) ⊆ S0) ∪
          (Q.filter (fun q => S.filter (fun b => inc b q) ⊆ S0)).filter (fun q => inc a q) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      by_cases h0 : S.filter (fun b => inc b q) ⊆ S0
      · right
        refine ⟨⟨hq.1, h0⟩, ?_⟩
        by_contra hna
        apply hq.2
        intro b hb
        have hb' := Finset.mem_filter.mp hb
        rw [Finset.mem_erase]
        refine ⟨?_, h0 hb⟩
        rintro rfl
        exact hna hb'.2
      · left
        exact ⟨hq.1, h0⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : ((Q.filter (fun q => ¬ S.filter (fun b => inc b q) ⊆ S0.erase a)).card : ℝ) ≤
        ((Q.filter (fun q => ¬ S.filter (fun b => inc b q) ⊆ S0)).card : ℝ) +
          (((Q.filter (fun q => S.filter (fun b => inc b q) ⊆ S0)).filter (fun q => inc a q)).card : ℝ) := by
      exact_mod_cast hcard
    have he : ((S0.erase a).card : ℝ) + 1 = S0.card := by exact_mod_cast Finset.card_erase_add_one ha
    have hm : ((S.card : ℝ) - (S0.erase a).card) * θ = ((S.card : ℝ) - S0.card) * θ + θ := by
      rw [← he]
      ring
    obtain ⟨S', hS', h1, h2⟩ := ih (S0.erase a) ((Finset.erase_subset a S0).trans hS0) hc1 (by linarith)
    exact ⟨S', hS'.trans (Finset.erase_subset a S0), h1, h2⟩

lemma oma_pairs {α : Type*} [DecidableEq α] (inc : α → α → Prop) [DecidableRel inc] (S' Q' : Finset α)
    (h4 : ∀ q ∈ Q', (S'.filter (fun a => inc a q)).card = 4)
    (hu : ∀ a b q q', a ≠ b → inc a q → inc b q → inc a q' → inc b q' → q = q') :
    12 * Q'.card ≤ S'.card ^ 2 := by
  have hsig : (Q'.sigma (fun q => (S'.filter (fun a => inc a q)).offDiag)).card = 12 * Q'.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 12)]
    · simp [mul_comm]
    · intro q hq
      rw [Finset.offDiag_card, h4 q hq]
  have hinj : (Q'.sigma (fun q => (S'.filter (fun a => inc a q)).offDiag)).card ≤ (S' ×ˢ S').card := by
    apply Finset.card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      try simp only [Finset.mem_coe] at hx ⊢
      rw [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter] at hx
      exact Finset.mem_product.mpr ⟨hx.2.1.1, hx.2.2.1.1⟩
    · intro x hx y hy hxy
      try simp only [Finset.mem_coe] at hx hy
      rw [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter] at hx hy
      rcases x with ⟨q, a, b⟩
      rcases y with ⟨q', a', b'⟩
      have hh : (a, b) = (a', b') := hxy
      obtain ⟨e1, e2⟩ := Prod.mk.inj hh
      subst e1
      subst e2
      have := hu a b q q' hx.2.2.2 hx.2.1.2 hx.2.2.1.2 hy.2.1.2 hy.2.2.1.2
      subst this
      rfl
  rw [Finset.card_product] at hinj
  rw [sq]
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R2.H1 := by
  classical
  intro c hc0 _ S Q hQ hcQ
  set inc : ℝ² → ℝ² → Prop := fun a q => q 1 = a 0 * q 0 - a 1 with hinc
  have hθ0 : 0 ≤ c / 2 * (S.card : ℝ) := by positivity
  obtain ⟨S', hS'S, hdeg, hloss⟩ := oma_prune inc S Q (c / 2 * (S.card : ℝ)) hθ0 S.card S subset_rfl rfl (by
    have : Q.filter (fun q => ¬ S.filter (fun a => inc a q) ⊆ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ h
      exact h (Finset.filter_subset _ _)
    rw [this]
    simp)
  have h4 : ∀ q ∈ Q.filter (fun q => S.filter (fun a => inc a q) ⊆ S'), (S'.filter (fun a => inc a q)).card = 4 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have : S'.filter (fun a => inc a q) = S.filter (fun a => inc a q) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hS'S h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hq.2 (Finset.mem_filter.mpr ⟨h1, h2⟩), h2⟩
    rw [this]
    exact hQ q hq.1
  have hu : ∀ a b q q' : ℝ², a ≠ b → inc a q → inc b q → inc a q' → inc b q' → q = q' := by
    intro a b q q' hab h1 h2 h3 h4
    simp only [inc] at h1 h2 h3 h4
    have hne : a 0 ≠ b 0 := by
      intro h0
      apply hab
      have h01 : a 1 = b 1 := by
        rw [h0] at h1
        linarith
      ext i
      fin_cases i <;> simp [h0, h01]
    have e0 : q 0 = q' 0 := by
      have hm : (a 0 - b 0) * (q 0 - q' 0) = 0 := by linear_combination h2 - h1 + h3 - h4
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · linarith
    have e1 : q 1 = q' 1 := by rw [h1, h3, e0]
    ext i
    fin_cases i <;> simp [e0, e1]
  have hpair := oma_pairs inc S' _ h4 hu
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q => S.filter (fun a => inc a q) ⊆ S')
  have hpairR : (12 : ℝ) * ((Q.filter (fun q => S.filter (fun a => inc a q) ⊆ S')).card : ℝ) ≤ (S'.card : ℝ) ^ 2 := by
    exact_mod_cast hpair
  have hsplitR : ((Q.filter (fun q => S.filter (fun a => inc a q) ⊆ S')).card : ℝ) +
      ((Q.filter (fun q => ¬ S.filter (fun a => inc a q) ⊆ S')).card : ℝ) = Q.card := by
    exact_mod_cast hsplit
  have hS'0 : 0 ≤ (S'.card : ℝ) * (c / 2 * (S.card : ℝ)) := by positivity
  have hQ' : c / 2 * (S.card : ℝ) ^ 2 ≤ ((Q.filter (fun q => S.filter (fun a => inc a q) ⊆ S')).card : ℝ) := by
    nlinarith
  refine ⟨S', Q.filter (fun q => S.filter (fun a => inc a q) ⊆ S'), hS'S, Finset.filter_subset _ _, ?_, hQ', ?_, ?_⟩
  · intro q hq
    convert h4 q hq using 2
  · nlinarith
  · intro a ha
    convert hdeg a ha using 3
