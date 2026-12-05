import OMAReductions.R_Erdos354_erdos_354_parts_ii_R1

-- Step Erdos354.erdos_354.parts.ii.R1.H1: hypothesis H1 of reduction Erdos354.erdos_354.parts.ii.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos354_erdos_354_parts_ii_R1.H1 := by
  intro h
  obtain ⟨γ, hγ1, hγ2, hγ⟩ := h
  refine ⟨γ, ⟨hγ1, hγ2⟩, ?_⟩
  intro α hα β hβ hirr
  have hinc : ∀ p q : ℕ, 1 ≤ q → (q : ℝ) * α ≠ (p : ℝ) * β := by
    intro p q hq heq
    apply hirr
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hβ' : β ≠ 0 := ne_of_gt hβ
    push_cast
    field_simp
    linarith
  obtain ⟨K₀, hK⟩ := hγ α β hα hβ hinc
  have hγ0 : 0 ≤ γ := by linarith
  unfold IsAddCompleteNatSeq'
  rw [Filter.eventually_atTop]
  refine ⟨(K₀ : ℤ), fun k hk => ?_⟩
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hkn : K₀ ≤ k.toNat := by omega
  obtain ⟨S, T, hST⟩ := hK k.toNat hkn
  let e1 : ℕ ↪ ℕ := ⟨fun i => 2 * i, fun a b hab => by simp only at hab; omega⟩
  let e2 : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun a b hab => by simp only at hab; omega⟩
  have hdisj : Disjoint (S.map e1) (T.map e2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map] at hx1 hx2
    obtain ⟨a, _, rfl⟩ := hx1
    obtain ⟨b, _, hb⟩ := hx2
    change 2 * b + 1 = 2 * a at hb
    omega
  refine ⟨(S.map e1).disjUnion (T.map e2) hdisj, ?_⟩
  rw [Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  have h1 : ∀ i ∈ S, Erdos354.FloorMultiples.interleave α β γ (e1 i)
      = ((⌊γ ^ i * α⌋₊ : ℕ) : ℤ) := by
    intro i _
    have hpar : (2 * i) % 2 = 0 := by omega
    have hdiv : (2 * i) / 2 = i := by omega
    change Erdos354.FloorMultiples.interleave α β γ (2 * i) = _
    rw [Erdos354.FloorMultiples.interleave, if_pos hpar, hdiv, Erdos354.FloorMultiples,
      Int.natCast_floor_eq_floor (by positivity)]
  have h2 : ∀ j ∈ T, Erdos354.FloorMultiples.interleave α β γ (e2 j)
      = ((⌊γ ^ j * β⌋₊ : ℕ) : ℤ) := by
    intro j _
    have hpar : (2 * j + 1) % 2 = 1 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    change Erdos354.FloorMultiples.interleave α β γ (2 * j + 1) = _
    rw [Erdos354.FloorMultiples.interleave, if_neg (by omega), hdiv, Erdos354.FloorMultiples,
      Int.natCast_floor_eq_floor (by positivity)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hkk : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hk0).symm
  rw [hkk, hST]
  push_cast
  ring
