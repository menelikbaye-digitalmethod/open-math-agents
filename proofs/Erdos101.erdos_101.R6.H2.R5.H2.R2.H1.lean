import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5_H2_R2
-- Credit: @Oceanswave
/-! Double counting length-2 paths through `AR` and applying Cauchy-Schwarz yields a vertex `a0 ∈ AL` whose neighborhood receives at least `4 * δ ^ 2 * n * |AL|` edges. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R2.H1 := by
  classical
  intro δ hδ n hn AL AR E hE hAR hAL hdeg
  let N : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun a => AR.filter (fun b => (a, b) ∈ E)
  let dR : EuclideanSpace ℝ (Fin 2) → ℕ :=
    fun b => (E.filter (fun e => e.2 = b)).card
  have hNcard : ∀ a ∈ AL, (N a).card = (E.filter (fun e => e.1 = a)).card := by
    intro a _
    have heq : E.filter (fun e => e.1 = a) = (N a).image (fun b => (a, b)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_image, N, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hx⟩
        subst hx
        exact ⟨y, ⟨(Finset.mem_product.mp (hE hxy)).2, hxy⟩, rfl, rfl⟩
      · rintro ⟨b, ⟨_, hab⟩, hx, hy⟩
        subst hx; subst hy
        exact ⟨hab, rfl⟩
    have hinj : Function.Injective (fun b : EuclideanSpace ℝ (Fin 2) => (a, b)) :=
      fun _ _ h => congrArg Prod.snd h
    rw [heq, Finset.card_image_of_injective _ hinj]
  have hdR_eq : ∀ b : EuclideanSpace ℝ (Fin 2),
      (AL.filter (fun a => (a, b) ∈ E)).card = dR b := by
    intro b
    have heq : E.filter (fun e => e.2 = b) =
        (AL.filter (fun a => (a, b) ∈ E)).image (fun a => (a, b)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hy⟩
        subst hy
        exact ⟨x, ⟨(Finset.mem_product.mp (hE hxy)).1, hxy⟩, rfl, rfl⟩
      · rintro ⟨a, ⟨_, hab⟩, hx, hy⟩
        subst hx; subst hy
        exact ⟨hab, rfl⟩
    have hinj : Function.Injective (fun a : EuclideanSpace ℝ (Fin 2) => (a, b)) :=
      fun _ _ h => congrArg Prod.fst h
    dsimp only [dR]
    rw [heq, Finset.card_image_of_injective _ hinj]
  have hsumL : ∑ a ∈ AL, (E.filter (fun e => e.1 = a)).card = E.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter E AL (fun e => e.1),
      Finset.filter_true_of_mem fun e he => (Finset.mem_product.mp (hE he)).1]
  have hsumR : ∑ b ∈ AR, dR b = E.card := by
    dsimp only [dR]
    rw [Finset.sum_card_fiberwise_eq_card_filter E AR (fun e => e.2),
      Finset.filter_true_of_mem fun e he => (Finset.mem_product.mp (hE he)).2]
  have hdouble : ∑ a ∈ AL, (E.filter (fun e => e.2 ∈ N a)).card = ∑ b ∈ AR, dR b ^ 2 := by
    calc ∑ a ∈ AL, (E.filter (fun e => e.2 ∈ N a)).card
        = ∑ a ∈ AL, ∑ b ∈ N a, dR b :=
            Finset.sum_congr rfl fun a _ =>
              (Finset.sum_card_fiberwise_eq_card_filter E (N a) (fun e => e.2)).symm
      _ = ∑ a ∈ AL, ∑ b ∈ AR, if (a, b) ∈ E then dR b else 0 :=
            Finset.sum_congr rfl fun a _ =>
              Finset.sum_filter (s := AR) (p := fun b => (a, b) ∈ E) (f := dR)
      _ = ∑ b ∈ AR, ∑ a ∈ AL, if (a, b) ∈ E then dR b else 0 := Finset.sum_comm
      _ = ∑ b ∈ AR, ∑ _a ∈ AL.filter (fun a => (a, b) ∈ E), dR b :=
            Finset.sum_congr rfl fun b _ =>
              (Finset.sum_filter (s := AL) (p := fun a => (a, b) ∈ E) (f := fun _ => dR b)).symm
      _ = ∑ b ∈ AR, (AL.filter (fun a => (a, b) ∈ E)).card * dR b :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ b ∈ AR, dR b ^ 2 :=
            Finset.sum_congr rfl fun b _ => by rw [hdR_eq b, sq]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hAL_pos : (0 : ℝ) < (AL.card : ℝ) := lt_of_lt_of_le (by positivity) hAL
  have hAL_ne : AL.Nonempty := Finset.card_pos.mp (by exact_mod_cast hAL_pos)
  have hE_lb : (AL.card : ℝ) * (2 * δ * (n : ℝ)) ≤ (E.card : ℝ) := by
    have h1 : (AL.card : ℝ) * (2 * δ * (n : ℝ)) ≤
        ∑ a ∈ AL, ((E.filter (fun e => e.1 = a)).card : ℝ) := by
      calc (AL.card : ℝ) * (2 * δ * (n : ℝ))
          = ∑ _a ∈ AL, (2 * δ * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ AL, ((E.filter (fun e => e.1 = a)).card : ℝ) := Finset.sum_le_sum hdeg
    have hsumL_R : (∑ a ∈ AL, ((E.filter (fun e => e.1 = a)).card : ℝ)) = (E.card : ℝ) := by
      exact_mod_cast hsumL
    linarith
  let S_edge : ℝ := ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ N a)).card : ℝ)
  have hdoubleR : S_edge = ∑ b ∈ AR, (dR b : ℝ) ^ 2 := by
    dsimp only [S_edge]
    exact_mod_cast hdouble
  have hsumR_R : ∑ b ∈ AR, (dR b : ℝ) = (E.card : ℝ) := by exact_mod_cast hsumR
  have hcs : (E.card : ℝ) ^ 2 ≤ (AR.card : ℝ) * S_edge := by
    rw [← hsumR_R, hdoubleR]
    exact sq_sum_le_card_mul_sum_sq
  have hS_nn : 0 ≤ S_edge := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAR_R : (AR.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hAR
  have hnS : (n : ℝ) * (4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ) ^ 2) ≤ (n : ℝ) * S_edge := by
    have hsq : ((AL.card : ℝ) * (2 * δ * (n : ℝ))) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_lb 2
    have hAR_mul : (AR.card : ℝ) * S_edge ≤ (n : ℝ) * S_edge :=
      mul_le_mul_of_nonneg_right hAR_R hS_nn
    have hring : (n : ℝ) * (4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ) ^ 2) =
        ((AL.card : ℝ) * (2 * δ * (n : ℝ))) ^ 2 := by ring
    linarith
  have hS_lb : 4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ) ^ 2 ≤ S_edge :=
    le_of_mul_le_mul_left hnS hnR
  obtain ⟨a0, ha0, hmax⟩ :=
    Finset.exists_max_image AL (fun a => (E.filter (fun e => e.2 ∈ N a)).card) hAL_ne
  have htop : S_edge ≤ (AL.card : ℝ) * ((E.filter (fun e => e.2 ∈ N a0)).card : ℝ) := by
    calc S_edge
        ≤ ∑ _a ∈ AL, ((E.filter (fun e => e.2 ∈ N a0)).card : ℝ) :=
            Finset.sum_le_sum fun a ha => by exact_mod_cast hmax a ha
      _ = (AL.card : ℝ) * ((E.filter (fun e => e.2 ∈ N a0)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hmul : (AL.card : ℝ) * (4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ)) ≤
      (AL.card : ℝ) * ((E.filter (fun e => e.2 ∈ N a0)).card : ℝ) := by
    have hring : (AL.card : ℝ) * (4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ)) =
        4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ) ^ 2 := by ring
    linarith
  refine ⟨a0, ha0, ?_, le_of_mul_le_mul_left hmul hAL_pos⟩
  change 2 * δ * (n : ℝ) ≤ ((N a0).card : ℝ)
  rw [hNcard a0 ha0]
  exact hdeg a0 ha0
