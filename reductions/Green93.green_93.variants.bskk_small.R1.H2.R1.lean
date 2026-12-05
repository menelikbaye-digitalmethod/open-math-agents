import OMAReductions.R_Green93_green_93_variants_bskk_small_R1

-- Reduction Green93.green_93.variants.bskk_small.R1.H2.R1 of step Green93.green_93.variants.bskk_small.R1.H2
-- Credit: @Nekonomist

/-!
Reduction of `Green93.green_93.variants.bskk_small.R1.H2` (no monic divisor of degree in
`(√n, θn)`, for some `θ ∈ (0, 1/2)` depending on `M`) along Bary-Soroker, Koukoulopoulos and
Kozma, *Irreducibility of random polynomials: general measures*, Invent. Math. 233 (2023),
arXiv:2007.14567, with `𝒫 = {2, 3, 5, 7}` (so `P = 210`) and the coefficient laws
`μ_j = uniform on {0, …, M}` (`a₀ ≠ 0`):

* `H1`: the numerical Fourier condition of Theorem 1(b) (§3.2, the table of `s` and `γ`):
  for each `1 ≤ M ≤ 33` there are `s ≥ 1` and `1/2 ≤ γ < s/2` (so `θ = γ/s < 1/2`) with
  `∑_{k mod Q} |μ̂(k/Q + ℓ/R)|^s < Q^{1-γ}` for all `QR = 210`, `Q > 1`, `ℓ < R`
  (Remark 2.1(b) form of the hypothesis of Proposition 2.3).
* `H2`: Proposition 2.3 for these laws: the Fourier condition implies
  `Δ_𝒫(n; (γ/s)n + n^{0.88}) ≤ n^{-30}` for all large `n`, where `Δ_𝒫` is (2.6).
* `H3`: Proposition 2.2 restricted to divisors of degree in `(√n, θn]`: if
  `Δ_𝒫(n; θn + n^{0.88}) ≤ n^{-30}` for all large `n`, the proportion of such polynomials is
  at most `C n^{-c}`.

`Δ_𝒫(n; m)` is written out in each hypothesis (no new definitions are allowed):
the sum over `D = (D_p)_{p ∈ 𝒫}`, `D_p ∈ 𝔽_p[T]` monic of degree `≤ m` with `T ∤ D_p`, of
`max_{C mod D} |ℙ(A ≡ C mod D) - 1/‖D‖_𝒫|`, `‖D‖_𝒫 = ∏_p p^{deg D_p}`. A monic `D_p` of degree
`d` is `X^d + ∑_{j<d} c_j X^j` and a class `C_p mod D_p` is represented by
`∑_{j<d} e_j X^j`, with `c_j, e_j ∈ {0, …, p-1}`.
-/

namespace OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1

open Polynomial

/-- The Fourier condition of BSKK23 Theorem 1(b) for the uniform law on `{0, …, M}`,
`1 ≤ M ≤ 33`, with `P = 210`: `e(k/Q + l/R) = exp(iπ/105)^(kR + lQ)`. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → M ≤ 33 → ∃ s : ℕ, 1 ≤ s ∧ ∃ γ : ℝ, 1 / 2 ≤ γ ∧ γ < (s : ℝ) / 2 ∧
    ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖(∑ j ∈ Finset.range (M + 1),
        (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
          ((M + 1 : ℕ) : ℂ)‖ ^ s < (Q : ℝ) ^ (1 - γ)

/-- BSKK23 Proposition 2.3 for the uniform law on `{0, …, M}` and `𝒫 = {2, 3, 5, 7}`:
the Fourier condition gives `Δ_𝒫(n; (γ/s)n + n^{0.88}) ≤ n^{-30}` for all large `n`. -/
def H2 : Prop := by
  classical
  exact ∀ M : ℕ, 1 ≤ M → ∀ s : ℕ, 1 ≤ s → ∀ γ : ℝ, 1 / 2 ≤ γ →
    (∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖(∑ j ∈ Finset.range (M + 1),
        (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
          ((M + 1 : ℕ) : ℂ)‖ ^ s < (Q : ℝ) ^ (1 - γ)) →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let p : Fin 4 → ℕ := ![2, 3, 5, 7]
      let m : ℕ := ⌊(γ / s) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p i),
        let D : (i : Fin 4) → (ZMod (p i))[X] := fun i ↦
          (X : (ZMod (p i))[X]) ^ (d i : ℕ) +
            ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p i)) * (X : (ZMod (p i))[X]) ^ (j : ℕ)
        if ∀ i, (D i).coeff 0 ≠ 0 then
          ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p i),
            |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a ↦
                (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
                ∀ i, D i ∣ (Green93.monicPoly fun j ↦ (a j : ℕ)).map (Int.castRingHom (ZMod (p i))) -
                  ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p i)) * X ^ (j : ℕ)).card : ℝ) /
                ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
              1 / ∏ i, ((p i : ℝ) ^ (d i : ℕ))|
        else 0) ≤ (n : ℝ) ^ (-30 : ℝ)

/-- BSKK23 Proposition 2.2 for the uniform law on `{0, …, M}` and `𝒫 = {2, 3, 5, 7}`, restricted
to divisors of degree in `(√n, θn]`: eventual `Δ_𝒫(n; θn + n^{0.88}) ≤ n^{-30}` gives a
proportion at most `C n^{-c}` of such polynomials, for all large `n`. -/
def H3 : Prop := by
  classical
  exact ∀ M : ℕ, 1 ≤ M → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let p : Fin 4 → ℕ := ![2, 3, 5, 7]
      let m : ℕ := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p i),
        let D : (i : Fin 4) → (ZMod (p i))[X] := fun i ↦
          (X : (ZMod (p i))[X]) ^ (d i : ℕ) +
            ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p i)) * (X : (ZMod (p i))[X]) ^ (j : ℕ)
        if ∀ i, (D i).coeff 0 ≠ 0 then
          ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p i),
            |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a ↦
                (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
                ∀ i, D i ∣ (Green93.monicPoly fun j ↦ (a j : ℕ)).map (Int.castRingHom (ZMod (p i))) -
                  ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p i)) * X ^ (j : ℕ)).card : ℝ) /
                ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
              1 / ∏ i, ((p i : ℝ) ^ (d i : ℕ))|
        else 0) ≤ (n : ℝ) ^ (-30 : ℝ)) →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      (({a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ θ * (n : ℝ) ∧
            g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) ≤
        C * (n : ℝ) ^ (-c) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_Green93_green_93_variants_bskk_small_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Green93_green_93_variants_bskk_small_R1.H2
  intro M hM1 hM33
  obtain ⟨s, hs, γ, hγ, hγs, hF⟩ := h1 M hM1 hM33
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hθpos : 0 < γ / s := div_pos (by linarith) hspos
  have hθlt : γ / s < 1 / 2 := by
    rw [div_lt_iff₀ hspos]; linarith
  refine ⟨γ / s, hθpos, hθlt, ?_⟩
  intro ε hε
  have hΔ := h2 M hM1 s hs γ hγ hF
  obtain ⟨C, c, hC, hc, n₁, hbound⟩ := h3 M hM1 (γ / s) hθpos hθlt.le hΔ
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-c)) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul C
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp (htend.eventually (ge_mem_nhds hε))
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have hb := hbound n (le_of_max_le_left hn)
  have hε' : C * (n : ℝ) ^ (-c) ≤ ε := hn₂ n (le_of_max_le_right hn)
  have hsub :
      {a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) < γ / s * (n : ℝ) ∧
            g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)} ⊆
        {a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ γ / s * (n : ℝ) ∧
            g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)} := by
    rintro a ⟨h0, g, hg, hlo, hhi, hdvd⟩
    exact ⟨h0, g, hg, hlo, hhi.le, hdvd⟩
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  calc _ ≤ (({a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ γ / s * (n : ℝ) ∧
            g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ)) := by exact_mod_cast hcard
    _ ≤ C * (n : ℝ) ^ (-c) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := hb
    _ ≤ ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg _)

end OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1
