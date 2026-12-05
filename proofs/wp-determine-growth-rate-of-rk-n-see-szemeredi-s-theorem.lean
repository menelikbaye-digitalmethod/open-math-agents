import OMAStatements.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem

/-!
# The base-3 numbers with digits `0, 1` form a 3-AP-free set of size `2ⁿ` in `[0, 3ⁿ)`

By induction on `n`. The two images `3x` and `3x + 1` are disjoint and injective, which gives the
count, and `3x + 1 ≤ 3(3ⁿ - 1) + 1 < 3ⁿ⁺¹` gives the range. For progression-freeness, write
`a = 3a' + α`, `b = 3b' + β`, `c = 3c' + γ` with `α, β, γ ∈ {0, 1}`. Then `a + c = 2b` forces
`α + γ ≡ 2β (mod 3)`, so `α = β = γ` and `a' + c' = 2b'`, and induction gives `a' = b' = c'`.
-/

-- Problem: Wikipedia, growth rate of r_k(n) (Szemerédi's theorem): a 3-AP-free set of size 2ⁿ
-- Credit: @SulkBash

open OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem

theorem OMA.solution :
    type_of% @OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem.main := by
  intro n
  induction n with
  | zero => simp [ternary]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hdisj : Disjoint ((ternary n).image (fun x => 3 * x))
        ((ternary n).image (fun x => 3 * x + 1)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image] at hz1 hz2
      obtain ⟨x, _, rfl⟩ := hz1
      obtain ⟨y, _, hy⟩ := hz2
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [ternary]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun x y h => by omega),
        Finset.card_image_of_injective _ (fun x y h => by omega), ih1]
      ring
    · intro z hz
      simp only [ternary, Finset.mem_union, Finset.mem_image] at hz
      simp only [Finset.mem_range]
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
        have := Finset.mem_range.mp (ih2 hx) <;> rw [pow_succ] <;> omega
    · intro a ha b hb c hc habc
      simp only [ternary, Finset.mem_union, Finset.mem_image] at ha hb hc
      rcases ha with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩ <;>
        rcases hb with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩ <;>
        rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
        first
        | omega
        | (have := ih3 a' ha' b' hb' c' hc' (by omega); omega)
