import OMAStatements.S_mo_154784

open Set Topology

private lemma const_of_continuous_range_int_mul {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (hZ : ∀ t, ∃ z : ℤ, g t = c * z) :
    ∀ t₁ t₂, g t₁ = g t₂ := by
  suffices ∀ t₁ t₂, g t₁ ≤ g t₂ → g t₁ = g t₂ by
    intro t₁ t₂
    rcases le_total (g t₁) (g t₂) with h | h
    · exact this t₁ t₂ h
    · exact (this t₂ t₁ h).symm
  intro t₁ t₂ hle
  by_contra hne
  have hlt : g t₁ < g t₂ := lt_of_le_of_ne hle hne
  obtain ⟨z₁, hz₁⟩ := hZ t₁
  obtain ⟨z₂, hz₂⟩ := hZ t₂
  have hzlt : z₁ < z₂ := by
    have : (z₁ : ℝ) < (z₂ : ℝ) := by nlinarith
    exact_mod_cast this
  have h1 : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hzlt
  have hmem : c * (z₁ : ℝ) + c / 2 ∈ Set.uIcc (g t₁) (g t₂) := by
    rw [Set.uIcc_of_le hle]
    constructor <;> nlinarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := t₁) (b := t₂) hg.continuousOn hmem
  obtain ⟨z, hz⟩ := hZ t
  have hreal : (z : ℝ) * 2 = (z₁ : ℝ) * 2 + 1 := by nlinarith
  have hint : z * 2 = z₁ * 2 + 1 := by exact_mod_cast hreal
  omega

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hcov : ∀ x : L, ∃ α : ι, x ∈ Λ α := by
    intro x
    have hx : x ∈ ⋃ α, Λ α := by rw [hΛcover]; trivial
    exact mem_iUnion.mp hx
  let idx : L → ι := fun x => Classical.choose (hcov x)
  have hidx : ∀ x : L, x ∈ Λ (idx x) := fun x => Classical.choose_spec (hcov x)
  let F : ℝ → L → ℝ := fun t x => deriv (fun s => S (idx x) s x) t
  have hF_deriv : ∀ α t x, x ∈ Λ α → HasDerivAt (fun s => S α s x) (F t x) t := by
    intro α t x hxα
    let β := idx x
    have hxβ : x ∈ Λ β := hidx x
    let g : ℝ → ℝ := fun s => S α s x - S β s x
    have hg_cont : Continuous g := ((hS α x hxα).sub (hS β x hxβ)).continuous
    have hc : 0 < Real.pi * ℏ / 2 := by positivity
    have hgZ : ∀ s, ∃ z : ℤ, g s = (Real.pi * ℏ / 2) * (z : ℝ) := by
      intro s
      obtain ⟨k, hk⟩ := hBS α β s x hxα hxβ
      refine ⟨m α β s x + 4 * k, ?_⟩
      change S α s x - S β s x = _
      rw [hk]
      push_cast
      ring
    have hg_const : ∀ s, g s = g t := fun s => const_of_continuous_range_int_mul hc hg_cont hgZ s t
    have hfun : (fun s => S α s x) = (fun s => S β s x + g t) := by
      funext s
      have hs := hg_const s
      dsimp only [g] at hs
      linarith
    rw [hfun]
    exact ((hS β x hxβ).differentiableAt.hasDerivAt).add_const (g t)
  refine ⟨F, hF_deriv, ?_⟩
  intro hcont
  rw [continuous_iff_continuousAt]
  intro p
  let α := idx p.2
  have hp : p ∈ (Set.univ : Set ℝ) ×ˢ Λ α := ⟨trivial, hidx p.2⟩
  have hUopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Λ α) := isOpen_univ.prod (hΛopen α)
  have hcat : ContinuousAt (fun q : ℝ × L => deriv (fun s => S α s q.2) q.1) p :=
    (hcont α).continuousAt (hUopen.mem_nhds hp)
  refine hcat.congr ?_
  filter_upwards [hUopen.mem_nhds hp] with q hq
  exact (hF_deriv α q.1 q.2 hq.2).deriv
