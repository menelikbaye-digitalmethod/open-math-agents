import OMAStatements.S_mo_422457

/-!
Disproof of MathOverflow 422457 (generalization of Sinnott's lemma to arbitrary formal power
series in `ℤ_[p][[T]]`).

Following Z. M's counterexample construction in the comments on MathOverflow 422457:
take `p = 5` and use Hensel's lemma to obtain a root `α ∈ ℤ_[5]` of `X^2 + 1 = 0`.
Then `α^4 = 1`, so `1, -1, α, -α` are distinct `4`-th roots of unity in `ℤ_[5]`.
Define `F_1(T) = -((1 + T)^α - 1)`, `F_α(T) = T`, and `F_β(T) = 0` for all other `β`.
Then `∑_{β ∈ μ_4} F_β((1 + T)^β - 1) = -((1 + T)^α - 1) + ((1 + T)^α - 1) = 0 ∈ 5ℤ_[5][[T]]`,
while at `β = α` we have `F_{-α} = 0` and hence
`F_α(T) - F_{-α}((1 + T)^{-1} - 1) = T`, whose linear coefficient is `1 ≢ 0 (mod 5)`,
contradicting congruence to a constant modulo `5ℤ_[5][[T]]`.
(Note that because `F_{-α} = 0`, the exact same counterexample also refutes the `+` variant
`F_α(T) + F_{-α}((1 + T)^{-1} - 1) ≡ constant (mod pℤ_[p][[T]])`.)
-/

private lemma exists_sq_eq_neg_one_padicInt5 [Fact (Nat.Prime 5)] :
    ∃ α : ℤ_[5], α ^ 2 = -1 := by
  let P : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
  have hP2 : P.aeval (2 : ℤ_[5]) = 5 := by
    simp [P]
    norm_num
  have hdP2 : P.derivative.aeval (2 : ℤ_[5]) = 4 := by
    simp [P]
    norm_num
  have hnorm5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 5))
  have hnorm4 : ‖(4 : ℤ_[5])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [PadicInt.norm_lt_one_iff_dvd]
    rintro ⟨k, hk⟩
    have hmod := congrArg (PadicInt.toZMod (p := 5)) hk
    simp only [map_ofNat, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at hmod
    have hval := congrArg ZMod.val hmod
    rw [show (4 : ZMod 5) = ((4 : ℕ) : ZMod 5) from rfl,
      ZMod.val_natCast_of_lt (by norm_num), ZMod.val_zero] at hval
    omega
  have hnorm : ‖P.aeval (2 : ℤ_[5])‖ < ‖P.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    rw [hP2, hdP2, hnorm5, hnorm4]
    norm_num
  obtain ⟨α, hα, -, -, -⟩ := hensels_lemma hnorm
  refine ⟨α, ?_⟩
  simp only [P, map_add, map_pow, Polynomial.aeval_X, map_one] at hα
  exact eq_neg_of_add_eq_zero_left hα

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422457.main) := by
  intro hmain
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hodd : Odd (5 : ℕ) := ⟨2, by norm_num⟩
  obtain ⟨α, hα2⟩ := exists_sq_eq_neg_one_padicInt5
  have h2ne0 : (2 : ℤ_[5]) ≠ 0 := by norm_num
  have hα_ne_one : α ≠ 1 := by
    intro h
    rw [h, one_pow] at hα2
    have : (2 : ℤ_[5]) = 0 := by linear_combination hα2
    exact h2ne0 this
  have hnegα_ne_one : -α ≠ 1 := by
    intro h
    have hα_eq : α = -1 := by linear_combination -h
    rw [hα_eq, neg_one_sq] at hα2
    have : (2 : ℤ_[5]) = 0 := by linear_combination hα2
    exact h2ne0 this
  have hnegα_ne_α : -α ≠ α := by
    intro h
    have h2α : (2 : ℤ_[5]) * α = 0 := by linear_combination -h
    have hα0 : α = 0 := (mul_eq_zero.mp h2α).resolve_left h2ne0
    rw [hα0] at hα2
    norm_num at hα2
  have hpos : (0 : ℕ) < 5 - 1 := by norm_num
  have h1_mem : (1 : ℤ_[5]) ∈ Polynomial.nthRootsFinset (5 - 1) (1 : ℤ_[5]) := by
    rw [Polynomial.mem_nthRootsFinset hpos]
    norm_num
  have hα_mem : α ∈ Polynomial.nthRootsFinset (5 - 1) (1 : ℤ_[5]) := by
    rw [Polynomial.mem_nthRootsFinset hpos]
    calc
      α ^ (5 - 1) = (α ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hα2]
      _ = 1 := by norm_num
  classical
  let gα : PowerSeries ℤ_[5] := PowerSeries.binomialSeries ℤ_[5] α - 1
  let F : ℤ_[5] → PowerSeries ℤ_[5] := fun β =>
    if β = 1 then -gα else if β = α then PowerSeries.X else 0
  have hF1 : F 1 = -gα := by simp [F]
  have hFα : F α = PowerSeries.X := by simp [F, hα_ne_one]
  have hFnegα : F (-α) = 0 := by simp [F, hnegα_ne_one, hnegα_ne_α]
  have hHasSubst : ∀ β : ℤ_[5],
      PowerSeries.HasSubst (PowerSeries.binomialSeries ℤ_[5] β - 1) := by
    intro β
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    simp [PowerSeries.binomialSeries_constantCoeff]
  have hsubst_zero : ∀ a : PowerSeries ℤ_[5], (0 : PowerSeries ℤ_[5]).subst a = 0 := by
    intro a
    rw [← map_zero (PowerSeries.C (R := ℤ_[5])), PowerSeries.subst_C]
    rfl
  have hbin1 : PowerSeries.binomialSeries ℤ_[5] (1 : ℤ_[5]) - 1 = PowerSeries.X := by
    have h1 : PowerSeries.binomialSeries ℤ_[5] ((1 : ℕ) : ℤ_[5]) = (1 + PowerSeries.X) ^ 1 :=
      PowerSeries.binomialSeries_nat (R := ℤ_[5]) (A := ℤ_[5]) 1
    simp only [Nat.cast_one, pow_one] at h1
    rw [h1]
    ring
  have hsum_eq :
      (∑ β ∈ Polynomial.nthRootsFinset (5 - 1) (1 : ℤ_[5]),
        (F β).subst (PowerSeries.binomialSeries ℤ_[5] β - 1)) = 0 := by
    have hsub : ({1, α} : Finset ℤ_[5]) ⊆ Polynomial.nthRootsFinset (5 - 1) (1 : ℤ_[5]) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1_mem
      · exact hα_mem
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hα_ne_one.symm, hF1, hFα, hbin1, PowerSeries.X_subst,
        PowerSeries.subst_X (hHasSubst α)]
      exact neg_add_cancel gα
    · intro β _ hβ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hβ
      have hFβ : F β = 0 := by simp [F, hβ.1, hβ.2]
      rw [hFβ, hsubst_zero]
  have hsum_mem :
      (∑ β ∈ Polynomial.nthRootsFinset (5 - 1) (1 : ℤ_[5]),
        (F β).subst (PowerSeries.binomialSeries ℤ_[5] β - 1)) ∈
          Ideal.span {((5 : ℕ) : PowerSeries ℤ_[5])} := by
    rw [hsum_eq]
    exact Submodule.zero_mem _
  obtain ⟨c, hc⟩ := hmain 5 hodd F hsum_mem α hα_mem
  rw [hFα, hFnegα, hsubst_zero, sub_zero] at hc
  rcases Ideal.mem_span_singleton.mp hc with ⟨q, hq⟩
  have hcoeff := congrArg (PowerSeries.coeff 1) hq
  simp only [map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
    sub_zero] at hcoeff
  have h5C : ((5 : ℕ) : PowerSeries ℤ_[5]) = PowerSeries.C ((5 : ℕ) : ℤ_[5]) :=
    (map_natCast (PowerSeries.C (R := ℤ_[5])) 5).symm
  rw [h5C, PowerSeries.coeff_C_mul] at hcoeff
  have hmod := congrArg (PadicInt.toZMod (p := 5)) hcoeff
  simp only [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at hmod
  exact one_ne_zero hmod
