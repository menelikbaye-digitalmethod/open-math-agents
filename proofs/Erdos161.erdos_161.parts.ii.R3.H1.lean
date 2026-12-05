import OMAReductions.R_Erdos161_erdos_161_parts_ii_R3

-- Credit: @Oceanswave
/-! Threshold nonemptiness (`n + 1`), density-monotonicity, and `=Θ`-synthesis bridge
(`Erdos161.erdos_161.parts.ii.R3.H1`). -/

open Filter Asymptotics

private lemma balancedColoringThreshold_mono {n t : ℕ} {α β : ℝ} (hαβ : α ≤ β) :
    Hypergraph.balancedColoringThreshold n t α ≤ Hypergraph.balancedColoringThreshold n t β := by
  unfold Hypergraph.balancedColoringThreshold
  have hne : {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
      0 < count ∧ β * (X.card.choose t : ℝ) ≤ count}.Nonempty := by
    refine ⟨n + 1, fun _ => true, fun X hX => ?_⟩
    have hle : X.card ≤ n := by
      simpa using Finset.card_le_univ X
    omega
  have hsub :
      {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ β * (X.card.choose t : ℝ) ≤ count} ⊆
      {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ α * (X.card.choose t : ℝ) ≤ count} := by
    rintro m ⟨c, hc⟩
    refine ⟨c, fun X hX b => ?_⟩
    obtain ⟨hpos, hβ⟩ := hc X hX b
    refine ⟨hpos, ?_⟩
    exact (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)).trans hβ
  exact csInf_le_csInf (OrderBot.bddBelow _) hne hsub

theorem OMA.solution : OMA.R_Erdos161_erdos_161_parts_ii_R3.H1 := by
  intro h2 t ht α β hα0 hα1 hβ0 hβ1
  set δ : ℝ := min (min α β) (min (1 / 2 - α) (1 / 2 - β))
  have hδ_pos : 0 < δ := lt_min (lt_min hα0 hβ0) (lt_min (by linarith) (by linarith))
  set k : ℕ := max 3 ⌈1 / δ⌉₊
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_inv : 1 / (k : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / δ⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 3 _
    have h3 : 1 / δ ≤ (k : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hδ_pos] at h3
    rw [div_le_iff₀ hk_pos]
    linarith
  have hα_lo : 1 / (k : ℝ) ≤ α := hk_inv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ_lo : 1 / (k : ℝ) ≤ β := hk_inv.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα_hi : α ≤ 1 / 2 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 - α := hk_inv.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hβ_hi : β ≤ 1 / 2 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 - β := hk_inv.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨C, N, hCN⟩ := h2 t ht k hk3
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : Hypergraph.balancedColoringThreshold n t α ≤
        Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) :=
      balancedColoringThreshold_mono hα_hi
    have h2' : Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ)) ≤
        Hypergraph.balancedColoringThreshold n t β :=
      balancedColoringThreshold_mono hβ_lo
    have hnat : Hypergraph.balancedColoringThreshold n t α ≤
        C * Hypergraph.balancedColoringThreshold n t β :=
      h1.trans ((hCN n hn).trans (Nat.mul_le_mul_left C h2'))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hnat
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : Hypergraph.balancedColoringThreshold n t β ≤
        Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) :=
      balancedColoringThreshold_mono hβ_hi
    have h2' : Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ)) ≤
        Hypergraph.balancedColoringThreshold n t α :=
      balancedColoringThreshold_mono hα_lo
    have hnat : Hypergraph.balancedColoringThreshold n t β ≤
        C * Hypergraph.balancedColoringThreshold n t α :=
      h1.trans ((hCN n hn).trans (Nat.mul_le_mul_left C h2'))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hnat
