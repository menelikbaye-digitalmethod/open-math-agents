import OMAReductions.R_Erdos1061_erdos_1061_R1

/-!
# A linear lower bound for solutions of `σ(a) + σ(b) = σ(a + b)`

If `b` is coprime to `6` then, by multiplicativity of `σ`,
`σ(2b) = σ(2) σ(b) = 3 σ(b)` and `σ(3b) = σ(3) σ(b) = 4 σ(b)`, so
`σ(b) + σ(2b) = 4 σ(b) = σ(3b)`: the ordered pair `(b, 2b)` is a solution.
Taking `b = 6m + 1` with `m < ⌊x⌋₊ / 18` gives pairs with `b + 2b = 18m + 3 ≤ ⌊x⌋₊ ≤ x`, and
`m ↦ (6m + 1, 12m + 2)` is injective. Hence `S x ≥ ⌊x⌋₊ / 18 > (x - 18) / 18 ≥ x / 36` for
`x ≥ 36`, so `c = 1/36` works.
-/

namespace OMAProof.Erdos1061Linear

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sigma_two : σ 1 2 = 3 := by
  rw [sigma_one_apply]; decide

theorem sigma_three : σ 1 3 = 4 := by
  rw [sigma_one_apply]; decide

/-- For `b = 6m + 1` the pair `(b, 2b)` solves `σ(a) + σ(b) = σ(a + b)`. -/
theorem pair_sol (m : ℕ) :
    σ 1 (6 * m + 1) + σ 1 (12 * m + 2) = σ 1 (6 * m + 1 + (12 * m + 2)) := by
  have h2 : Nat.Coprime 2 (6 * m + 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have h3 : Nat.Coprime 3 (6 * m + 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  have e2 : 12 * m + 2 = 2 * (6 * m + 1) := by ring
  have e3 : 6 * m + 1 + (12 * m + 2) = 3 * (6 * m + 1) := by ring
  rw [e3, e2, isMultiplicative_sigma.map_mul_of_coprime h2,
    isMultiplicative_sigma.map_mul_of_coprime h3, sigma_two, sigma_three]
  ring

end OMAProof.Erdos1061Linear

open Filter in
theorem OMA.solution : OMA.R_Erdos1061_erdos_1061_R1.H2 := by
  refine ⟨1 / 36, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (36 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [le_div_iff₀ hx0]
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hcard : (Finset.range (⌊x⌋₊ / 18)).card ≤
      ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a, b) ↦
      a + b ≤ x ∧ ArithmeticFunction.sigma 1 a + ArithmeticFunction.sigma 1 b =
        ArithmeticFunction.sigma 1 (a + b)).card := by
    refine Finset.card_le_card_of_injOn (fun m : ℕ => (6 * m + 1, 12 * m + 2)) ?_ ?_
    · intro m hm
      have hm' : m < ⌊x⌋₊ / 18 := Finset.mem_range.mp hm
      have hb : 18 * m + 3 ≤ ⌊x⌋₊ := by
        have := Nat.div_mul_le_self ⌊x⌋₊ 18
        nlinarith
      have hreal : ((18 * m + 3 : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hb) hNx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · push_cast at hreal ⊢
        linarith
      · exact OMAProof.Erdos1061Linear.pair_sol m
    · intro m _ m' _ h
      simp only [Prod.mk.injEq] at h
      omega
  rw [Finset.card_range] at hcard
  have hdiv : ⌊x⌋₊ ≤ 18 * (⌊x⌋₊ / 18) + 17 := by omega
  have hdivR : (⌊x⌋₊ : ℝ) ≤ 18 * ((⌊x⌋₊ / 18 : ℕ) : ℝ) + 17 := by exact_mod_cast hdiv
  have hS : ((⌊x⌋₊ / 18 : ℕ) : ℝ) ≤ Erdos1061.S x := by
    unfold Erdos1061.S
    exact_mod_cast hcard
  linarith
