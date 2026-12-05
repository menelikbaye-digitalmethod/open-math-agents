import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R3
-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R3
-- Credit: @josusanmartin
-- Repeatedly deleting every vertex of degree below eta0 |S| / 6 in some coordinate removes at most 3 |S| times that many triples, and the barycentric relation with nonzero weights keeps the x coordinates distinct.
lemma oma_remove {E W : Type*} [DecidableEq E] [DecidableEq W] (π : E → W) (T : Finset E) (x : W)
    (hx : x ∈ T.image π) :
    T.filter (fun e => π e ≠ x) ⊂ T ∧
    ((T.filter (fun e => π e ≠ x)).image π).card + 1 ≤ (T.image π).card ∧
    (T.filter (fun e => π e ≠ x)).card + (T.filter (fun e => π e = x)).card = T.card := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.filter_ssubset]
    exact ⟨e, he, by simp⟩
  · have hsub : (T.filter (fun e' => π e' ≠ π e)).image π ⊆ (T.image π).erase (π e) := by
      intro w hw
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨he'T, hne⟩ := Finset.mem_filter.mp he'
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem π he'T⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at h1
    have h2 : 0 < (T.image π).card := Finset.card_pos.mpr ⟨_, hx⟩
    omega
  · rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun e' => π e' = π e)
def oma_phi {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Finset (X × Y × Z)) : ℕ :=
  (T.image (fun e => e.1)).card + (T.image (fun e => e.2.1)).card + (T.image (fun e => e.2.2)).card
lemma oma_prune {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (t : ℝ) (ht : 0 ≤ t)
    (T : Finset (X × Y × Z)) :
    ∃ T' ⊆ T, (∀ x ∈ T'.image (fun e => e.1), t ≤ ((T'.filter (fun e => e.1 = x)).card : ℝ)) ∧
      (∀ y ∈ T'.image (fun e => e.2.1), t ≤ ((T'.filter (fun e => e.2.1 = y)).card : ℝ)) ∧
      (∀ z ∈ T'.image (fun e => e.2.2), t ≤ ((T'.filter (fun e => e.2.2 = z)).card : ℝ)) ∧
      (T.card : ℝ) ≤ T'.card + t * ((oma_phi T : ℝ) - oma_phi T') := by
  induction T using Finset.strongInduction with
  | H T ih =>
    have step : ∀ T₂ : Finset (X × Y × Z), T₂ ⊂ T → oma_phi T₂ + 1 ≤ oma_phi T →
        ∀ k : ℕ, T₂.card + k = T.card → (k : ℝ) < t →
        ∃ T' ⊆ T, (∀ x ∈ T'.image (fun e => e.1), t ≤ ((T'.filter (fun e => e.1 = x)).card : ℝ)) ∧
          (∀ y ∈ T'.image (fun e => e.2.1), t ≤ ((T'.filter (fun e => e.2.1 = y)).card : ℝ)) ∧
          (∀ z ∈ T'.image (fun e => e.2.2), t ≤ ((T'.filter (fun e => e.2.2 = z)).card : ℝ)) ∧
          (T.card : ℝ) ≤ T'.card + t * ((oma_phi T : ℝ) - oma_phi T') := by
      intro T₂ hss hphi k hk hkt
      obtain ⟨T', hT', g1, g2, g3, hb⟩ := ih T₂ hss
      refine ⟨T', hT'.trans hss.subset, g1, g2, g3, ?_⟩
      have hphi' : ((oma_phi T₂ : ℝ) + 1) ≤ oma_phi T := by exact_mod_cast hphi
      have hk' : (T₂.card : ℝ) + k = T.card := by exact_mod_cast hk
      have := mul_le_mul_of_nonneg_left hphi' ht
      nlinarith
    by_cases h1 : ∃ x ∈ T.image (fun e => e.1), ((T.filter (fun e => e.1 = x)).card : ℝ) < t
    · obtain ⟨x, hx, hlt⟩ := h1
      obtain ⟨hss, him, hc⟩ := oma_remove (fun e : X × Y × Z => e.1) T x hx
      refine step _ hss ?_ _ hc hlt
      have m2 := Finset.card_le_card (Finset.image_subset_image
        (f := fun e : X × Y × Z => e.2.1) hss.subset)
      have m3 := Finset.card_le_card (Finset.image_subset_image
        (f := fun e : X × Y × Z => e.2.2) hss.subset)
      unfold oma_phi; omega
    by_cases h2 : ∃ y ∈ T.image (fun e => e.2.1), ((T.filter (fun e => e.2.1 = y)).card : ℝ) < t
    · obtain ⟨y, hy, hlt⟩ := h2
      obtain ⟨hss, him, hc⟩ := oma_remove (fun e : X × Y × Z => e.2.1) T y hy
      refine step _ hss ?_ _ hc hlt
      have m2 := Finset.card_le_card (Finset.image_subset_image
        (f := fun e : X × Y × Z => e.1) hss.subset)
      have m3 := Finset.card_le_card (Finset.image_subset_image
        (f := fun e : X × Y × Z => e.2.2) hss.subset)
      unfold oma_phi; omega
    by_cases h3 : ∃ z ∈ T.image (fun e => e.2.2), ((T.filter (fun e => e.2.2 = z)).card : ℝ) < t
    · obtain ⟨z, hz, hlt⟩ := h3
      obtain ⟨hss, him, hc⟩ := oma_remove (fun e : X × Y × Z => e.2.2) T z hz
      refine step _ hss ?_ _ hc hlt
      have m2 := Finset.card_le_card (Finset.image_subset_image
        (f := fun e : X × Y × Z => e.1) hss.subset)
      have m3 := Finset.card_le_card (Finset.image_subset_image
        (f := fun e : X × Y × Z => e.2.1) hss.subset)
      unfold oma_phi; omega
    push_neg at h1 h2 h3
    exact ⟨T, subset_rfl, h1, h2, h3, by simp⟩
lemma oma_coord (A B x y z : ℝ) (hs : A + B = 1) (h0 : A * x + B * y = z) (hA : A ≠ 0)
    (hB : B ≠ 0) (hxy : x ≠ y) : x ≠ z ∧ y ≠ z := by
  constructor
  · intro heq
    have : B * (y - x) = 0 := by linear_combination h0 - heq - x * hs
    rcases mul_eq_zero.mp this with h | h
    · exact hB h
    · exact hxy (by linarith)
  · intro heq
    have : A * (x - y) = 0 := by linear_combination h0 - heq - y * hs
    rcases mul_eq_zero.mp this with h | h
    · exact hA h
    · exact hxy (by linarith)
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R3.H1 := by
  intro η₀ hη₀ S T₁ _ hT₁ hne a b d hab
  obtain ⟨T', hT', g1, g2, g3, hb⟩ := oma_prune (η₀ / 6 * S.card) (by positivity) T₁
  have hphi : (oma_phi T₁ : ℝ) ≤ 3 * S.card := by
    have h1 := Finset.card_le_univ (T₁.image (fun e => e.1))
    have h2 := Finset.card_le_univ (T₁.image (fun e => e.2.1))
    have h3 := Finset.card_le_univ (T₁.image (fun e => e.2.2))
    rw [Fintype.card_coe] at h1 h2 h3
    have : oma_phi T₁ ≤ 3 * S.card := by unfold oma_phi; omega
    exact_mod_cast this
  have hphi0 : (0 : ℝ) ≤ oma_phi T' := Nat.cast_nonneg _
  refine ⟨T', hT', T'.image (fun e => e.1), T'.image (fun e => e.2.1), T'.image (fun e => e.2.2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : 0 ≤ η₀ / 6 * (S.card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left (show (oma_phi T₁ : ℝ) - oma_phi T' ≤ 3 * S.card by linarith) ht
    nlinarith
  · intro e he
    exact ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩
  · intro x hx
    first
    | exact g1 x hx
    | convert g1 x hx
  · intro y hy
    first
    | exact g2 y hy
    | convert g2 y hy
  · intro z hz
    first
    | exact g3 z hz
    | convert g3 z hz
  · intro e he
    obtain ⟨hs, hv, _⟩ := hab e (hT' he)
    have hx := hne e (hT' he)
    have h0 := congrArg (fun v => v 0) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have ha0 : (a e.1 e.2.2 : ℝ) ≠ 0 := Units.ne_zero _
    have hb0 : (b e.2.1 e.2.2 : ℝ) ≠ 0 := Units.ne_zero _
    exact oma_coord _ _ _ _ _ hs h0 ha0 hb0 hx