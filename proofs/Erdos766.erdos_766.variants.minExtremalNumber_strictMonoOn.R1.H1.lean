import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1

/-!
Discharges `k ≤ 4` (empty interval `Set.Ioc k (k ^ 2 / 4)`), derives the adjacent-step strict
inequality `minExtremalNumber n k l < minExtremalNumber n k (l + 1)` in `ℕ∞` via `iInf₂_le` and
`le_iInf₂`, and lifts adjacent steps to `StrictMonoOn` on `Set.Ioc k (k ^ 2 / 4)`.
-/

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1

private lemma strictMonoOn_Ioc_of_step {f : ℕ → ℕ∞} {a b : ℕ}
    (hstep : ∀ l : ℕ, a < l → l + 1 ≤ b → f l < f (l + 1)) :
    StrictMonoOn f (Set.Ioc a b) := by
  intro x hx y hy hxy
  obtain ⟨d, rfl⟩ : ∃ d, y = x + (d + 1) := ⟨y - x - 1, by omega⟩
  induction d with
  | zero =>
    exact hstep x hx.1 (by have := hy.2; omega)
  | succ d ih =>
    have hx1 := hx.1
    have hy2 := hy.2
    have hprev : f x < f (x + (d + 1)) := ih ⟨by omega, by omega⟩ (by omega)
    have hlast : f (x + (d + 1)) < f (x + (d + 1) + 1) :=
      hstep (x + (d + 1)) (by omega) (by omega)
    exact lt_trans hprev hlast

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1

theorem OMA.solution : OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.H1 := by
  intro h2 k
  by_cases hk5 : 5 ≤ k
  · obtain ⟨N₀, hN₀⟩ := h2 k hk5
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
    refine OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.strictMonoOn_Ioc_of_step
      fun l hl1 hl2 => ?_
    obtain ⟨G₁, hG₁, hlt⟩ := hN₀ n hn l hl1 hl2
    have h1 : Erdos766.minExtremalNumber n k l ≤ (SimpleGraph.extremalNumber n G₁ : ℕ∞) :=
      Erdos766.minExtremalNumber_le n G₁ hG₁
    have h2' : ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) ≤
        Erdos766.minExtremalNumber n k (l + 1) := by
      unfold Erdos766.minExtremalNumber
      refine le_iInf₂ fun G₂ hG₂ => ?_
      exact_mod_cast (hlt G₂ hG₂)
    have hstrict : (SimpleGraph.extremalNumber n G₁ : ℕ∞) <
        ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self (SimpleGraph.extremalNumber n G₁)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hstrict h2')
  · refine Filter.eventually_atTop.mpr ⟨0, fun n _ x hx y hy hxy => ?_⟩
    have hk4 : k ≤ 4 := by omega
    have hle : k ^ 2 / 4 ≤ k := by interval_cases k <;> omega
    have h1 := hx.1
    have h2' := hx.2
    omega
