import OMAStatements.S_mo_426045

open Metric Set OMA.S_mo_426045

theorem OMA.solution : type_of% @OMA.S_mo_426045.main := by
  have p1 {X : Type} [MetricSpace X] (K : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (x : X) :
      infDist x K < s + ε ↔ ∃ f : X → ℝ,
        LipschitzWith 1 f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ K, f y = 0) ∧ UniformError K ε f ∧ f x ≤ s := by
    refine ⟨fun hx => ?_, fun ⟨f, _, _, _, ⟨δ, hδ, hf⟩, hx⟩ => by linarith [(abs_le.1 (hf x)).1]⟩
    let δ := max (infDist x K - s) 0
    refine ⟨fun y => max (infDist y K - δ) 0, LipschitzWith.of_le_add fun u v => max_le
        (by linarith [infDist_le_infDist_add_dist (s := K) (x := u) (y := v), le_max_left (infDist v K - δ) 0])
        (by linarith [dist_nonneg (x := u) (y := v), le_max_right (infDist v K - δ) 0]),
      fun _ => le_max_right _ _, fun y hy => by dsimp only; rw [infDist_zero_of_mem hy]; exact max_eq_right (by linarith [le_max_right (infDist x K - s) 0]),
      ⟨δ, max_lt (by linarith) hε, fun y => ?_⟩, max_le (by linarith [le_max_left (infDist x K - s) 0]) hs⟩
    dsimp only; rw [abs_le]
    have h0 : 0 ≤ δ := le_max_right _ _
    have hi : 0 ≤ infDist y K := infDist_nonneg
    rcases max_cases (infDist y K - δ) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor <;> linarith
  have p2 {X : Type} [MetricSpace X] (K Y : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
      Safe K Y s ε ↔ {x | infDist x K < s + ε} ⊆ Y :=
    ⟨fun hS x hx => by
      obtain ⟨f, hl, hn, _, hU, hfx⟩ := (p1 K hs hε x).1 hx
      exact hS f hl.continuous.lowerSemicontinuous hn hU ⟨x, hfx⟩ hfx,
     fun h f _ _ ⟨δ, hδ, hf⟩ _ y hy => h (by change f y ≤ s at hy; change infDist y K < _; linarith [(abs_le.1 (hf y)).1])⟩
  refine fun X _ K s ε hs hε => ⟨p1 K hs hε, fun Y => p2 K Y hs hε, fun Y => ?_⟩
  intro r hr
  simpa [add_halves] using p2 K Y (s := r / 2) (ε := r / 2) (by linarith) (by linarith)
