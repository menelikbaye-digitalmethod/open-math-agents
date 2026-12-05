import FormalConjectures.ErdosProblems.«535»

/-!
Erdős 535: a large set with no three elements of constant pairwise gcd

Let `L = log N`, `m = ⌈L / (4 log L)⌉`. Chebyshev's bound gives at least `2m` primes up to `L ^ 2`, so there is
an injection `e` of `Fin m × Bool` into them. The `2 ^ m` products `∏ i, e (i, σ i)` are at most
`(L ^ 2) ^ m ≤ N`. If `gcd(σ, ρ) = gcd(τ, ρ)`, then the prime `e (i, ρ i)` shows `ρ i = σ i ↔ ρ i = τ i`,
hence `σ i = τ i` for every `i`.

Credit: the incumbent proof by @senamakel (Erdős's 1964 construction). Reused from it: the construction
(one prime from each of `m` pairs, indexed by `Fin m → Bool`), the divisibility criterion for the chosen primes and
the injectivity deduced from it, the gcd argument at a coordinate where two elements differ, the
`le_csSup` bound bounded by `N`, the use of Mathlib's Chebyshev lower bound for `π` (here `pi_ge'`), and the final
passage to logarithms. New: an embedding from cardinality instead of `Nat.nth`, the crude bound
`y ^ m` with `y = L ^ 2` instead of the primorial bound with `y = L / log 4`, and the two-gcd argument.
-/
open Real Finset

theorem OMA.solution : type_of% @Erdos535.erdos_535.variants.lower_bound := by
  refine ⟨log 2 / 4, by positivity, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 99,
    Filter.eventually_gt_atTop 0] with N (h : 99 ≤ log N) n
  generalize hL : log N = L at *
  have n : (0 : ℝ) < N := by simpa
  have l := log_pos (by linarith : 1 < L)
  have s z (_ : 99 ≤ z) : log z ≤ z / 4 := (log_le_iff_le_exp (by linarith)).2
    (by nlinarith [quadratic_le_exp_of_nonneg (by linarith : 0 ≤ z / 4)])
  have t : 99 * L ≤ L ^ 2 := by nlinarith
  have q := Chebyshev.pi_ge' (by linarith : 1 < L ^ 2)
  rw [log_pow, div_le_iff₀ (by positivity)] at q
  have a := Nat.le_ceil (L / log L / 4)
  have b := Nat.ceil_le_two_mul (by field_simp; linarith [s L h] : 2⁻¹ ≤ L / log L / 4)
  generalize ⌈L / log L / 4⌉₊ = m at a b
  field_simp at b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m × Bool)
    (β := ⌊L ^ 2⌋₊.primesLE) (by
      simp
      rify at q ⊢
      refine le_of_mul_le_mul_right ?_ l
      nlinarith [s (L ^ 2 + 2) (by linarith), log_two_gt_d9])
  have P x := Nat.mem_primesLE.1 (e x).2
  obtain ⟨g, G, H⟩ : ∃ g : (Fin m → Bool) → ℕ, (∀ σ, g σ ∈ Icc 1 N) ∧
      ∀ σ i b, (e (i, b) : ℕ) ∣ g σ ↔ b = σ i := by
    refine ⟨fun σ ↦ ∏ i, e (i, σ i), fun σ ↦ mem_Icc.2 ⟨prod_pos fun i _ ↦ (P _).2.pos,
      (prod_le_pow_card _ _ _ fun i _ ↦ (P _).1).trans ?_⟩, fun σ i b ↦ ?_⟩
    · rify
      grw [Nat.floor_le (sq_nonneg L), ← log_le_log_iff (by positivity) n, hL]
      simp
      linarith
    · simp [(P _).2.prime.dvd_finsetProd_iff, Nat.prime_dvd_prime_iff_eq (P _).2 (P _).2]
  trans ((2 ^ m : ℕ) : ℝ)
  · rw [rpow_def_of_pos n, hL, ← le_log_iff_exp_le (by positivity)]
    push_cast [log_pow]
    linear_combination log 2 * a
  · refine Nat.cast_le.2 (le_csSup ⟨N, fun k ⟨A, t, _, h⟩ ↦ by simpa [h] using card_le_card t⟩
      ⟨univ.image g, by grind, fun S t o ⟨d, D⟩ ↦ ?_, ?_⟩)
    · obtain ⟨x, y, z, a, b, c, rfl⟩ := card_eq_three.1 o
      simp [insert_subset_iff] at t
      obtain ⟨⟨σ, rfl⟩, ⟨τ, rfl⟩, ρ, rfl⟩ := t
      refine a (congrArg g (funext fun i ↦ ?_))
      have r := congrArg ((e (i, ρ i) : ℕ) ∣ ·)
        ((D (by simp) (by simp) b).trans (D (by simp) (by simp) c).symm)
      simp [Nat.dvd_gcd_iff, H] at r
      revert r
      cases σ i <;> cases τ i <;> simp
    · rw [card_image_of_injective _ fun σ τ h ↦ funext fun i ↦ by rw [← H, ← h, H]]
      simp
