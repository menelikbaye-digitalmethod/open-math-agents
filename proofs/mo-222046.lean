import OMAStatements.S_mo_222046

open Filter Topology

/-- Alternate the indicators of the irrationals and the rationals.  A subsequence
of constant parity vanishes on a dense set, but the full sequence oscillates everywhere. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222046.main) := by
  classical
  intro principle
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let f (n : ℕ) (x : ℝ) : ℝ :=
    if n % 2 = 0 then (if x ∈ Q then 0 else 1) else (if x ∈ Q then 1 else 0)
  have zero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have sub (φ : ℕ → ℕ) (_ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ D : Set ℝ, Dense D ∧
        ∀ x ∈ D, Tendsto (fun j => f (φ (ψ j)) x) atTop (𝓝 0) := by
    by_cases even : ∃ᶠ j in atTop, φ j % 2 = 0
    · obtain ⟨ψ, inc, parity⟩ := extraction_of_frequently_atTop even
      refine ⟨ψ, inc, Q, Rat.denseRange_cast, ?_⟩
      intro x hx
      simpa only [f, parity, if_true, hx] using zero
    · obtain ⟨ψ, inc, parity⟩ := extraction_of_frequently_atTop
        (not_frequently.mp even).frequently
      refine ⟨ψ, inc, Qᶜ, dense_irrational, ?_⟩
      intro x hx
      change x ∉ Q at hx
      simpa only [f, parity, if_false, hx] using zero
  obtain ⟨D, dense, conv⟩ := principle f (fun _ => 0) sub
  obtain ⟨x, hx⟩ := dense.nonempty
  have h := (conv x hx) (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [Filter.mem_map, Filter.mem_atTop_sets] at h
  obtain ⟨N, after⟩ := h
  by_cases rational : x ∈ Q
  · have h₁ : f (2 * N + 1) x < 1 := after (2 * N + 1) (by omega)
    have odd : (2 * N + 1) % 2 ≠ 0 := by omega
    simpa [f, odd, rational] using h₁
  · have h₀ : f (2 * N) x < 1 := after (2 * N) (by omega)
    have even : (2 * N) % 2 = 0 := by omega
    simpa [f, even, rational] using h₀

