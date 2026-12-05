import Mathlib

/-!
# Nature of Fourier coefficient of a modular form after applying a certain map (trace operator)

Source: https://mathoverflow.net/questions/352602 (1.414212, 13 February 2020)
Credit: @sobrien032

Question (MathOverflow 352602, 1.414212, 13 February 2020):
"Let $N|M$, and consider the trace operator $Tr^M_N$ defined on $M_k(\Gamma_0(M))$ - vector space
of modular forms of weight $k$ for the congruence subgroup $\Gamma_0(M)$, mapping it to
$M_k(\Gamma_0(N))$ (level lowering operator). It is defined as
$(Tr_N^M f)(z) = \sum_{\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N) \backslash \Gamma_0(M)} (cz+d)^{-k} f\left(\frac{az+b}{cz+d}\right)$,
where the sum varies over representatives. Assume $f = \sum_{n\geq 1} a_f(n)q^n$ is a cusp form
in $M_k(\Gamma_0(M))$, with rational Fourier coefficients. Is it easy to derive the nature of
coefficients of $(Tr_N^M f)(z)$ - i.e., whether they are still rational or not ?"

`main` states the affirmative answer: for all positive integers `N` and `M` with `N ∣ M`, every
integer weight `k`, and every cusp form `f ∈ S_k(Γ₀(M))` whose Fourier coefficients at `∞` are
rational, the trace `Tr_N^M f ∈ S_k(Γ₀(N))` also has rational Fourier coefficients at `∞`.

Conventions and readings:
* The levels `N` and `M` are positive natural numbers (`[NeZero N] [NeZero M]`) with `N ∣ M`, so
  `Γ₀(M) ≤ Γ₀(N)` are finite-index subgroups of `SL(2, ℤ)` (`CongruenceSubgroup.Gamma0`, coerced
  to subgroups of `GL(2, ℝ)` via `Matrix.SpecialLinearGroup.mapGL ℝ`).
* The question's notation `\Gamma_0(N) \backslash \Gamma_0(M)` is an evident typographical
  inversion of `\Gamma_0(M) \backslash \Gamma_0(N)`, since `N ∣ M` implies `Γ₀(M) ≤ Γ₀(N)` and
  `Tr_N^M` lowers the level from `M` to `N`. We define `traceGamma0` using Mathlib's
  `CuspForm.trace`, which sums `f ∣[k] g⁻¹` over left cosets `g ∈ Γ₀(N) / Γ₀(M)`, matching
  `∑ (c z + d) ^ (-k) * f ((a z + b) / (c z + d))` over right coset representatives of
  `Γ₀(M) \ Γ₀(N)`.
* Fourier coefficients at the cusp `∞` are extracted via `UpperHalfPlane.qExpansion 1`, since `1`
  is a strict period of `Γ₀(M)` and `Γ₀(N)`. Because cusp forms have vanishing `0`-th Fourier
  coefficient (`0 ∈ ℚ`), quantifying over all `n : ℕ` is equivalent to quantifying over `n ≥ 1`.
* Weight `k` ranges over `ℤ`, matching Mathlib's `CuspForm`; for `k ≤ 0` or odd `k`, the space of
  cusp forms is zero, so the statement holds trivially there.
* The informal part asking whether there is an "easy" derivation avoiding an explicit Fourier
  expansion calculation is not formalizable and is dropped.
-/

namespace OMA.S_mo_352602

open UpperHalfPlane CongruenceSubgroup

/-- The level-lowering trace operator `Tr_N^M : S_k(Γ₀(M)) → S_k(Γ₀(N))` for positive levels
`N` and `M`, defined via Mathlib's `CuspForm.trace`. When `N ∣ M`, `Γ₀(M) ≤ Γ₀(N)` and this sums
`f ∣[k] γ` over right coset representatives `γ ∈ Γ₀(M) \ Γ₀(N)`. -/
noncomputable def traceGamma0 (N M : ℕ) [NeZero N] [NeZero M] {k : ℤ}
    (f : CuspForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k) :
    CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k :=
  letI : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨((inferInstance : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.trans
      (inferInstance : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.symm).1⟩
  CuspForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f

/-- For positive integers `N ∣ M`, every cusp form `f ∈ S_k(Γ₀(M))` with rational Fourier
coefficients has trace `Tr_N^M f ∈ S_k(Γ₀(N))` with rational Fourier coefficients. -/
theorem main :
    ∀ (N M : ℕ) [NeZero N] [NeZero M], N ∣ M →
    ∀ (k : ℤ) (f : CuspForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k),
      (∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 f).coeff n = (r : ℂ)) →
      ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 (traceGamma0 N M f)).coeff n = (r : ℂ) := by
  sorry

end OMA.S_mo_352602
