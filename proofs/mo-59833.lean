import OMAStatements.S_mo_59833
import Mathlib

open OMA.S_mo_59833

private theorem coeff_trunc {ℓ : ℕ} (h : (Fin ℓ →₀ ℕ) → ℕ)
    (D : Finset (Fin ℓ →₀ ℕ)) (n : Fin ℓ →₀ ℕ) :
    MvPolynomial.coeff n (trunc h D) = if n ∈ D then (h n : ℂ) else 0 := by
  classical
  rw [trunc, MvPolynomial.coeff_sum]
  by_cases hn : n ∈ D
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp [MvPolynomial.coeff_monomial]
    · intro b hb hbn
      simp [MvPolynomial.coeff_monomial, hbn]
    · exact fun hh => (hh hn).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ n := fun e => hn (e ▸ hb)
    simp [MvPolynomial.coeff_monomial, hbn]

private theorem sparse_not_rat :
    ∃ h : ℕ → ℕ, ¬ ∃ p q : Polynomial ℂ, q.coeff 0 ≠ 0 ∧
      (q : PowerSeries ℂ) * PowerSeries.mk (fun n => (h n : ℂ)) = (p : PowerSeries ℂ) := by
  classical
  refine ⟨fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0, ?_⟩
  rintro ⟨p, q, hq, he⟩
  let k := p.natDegree + q.natDegree + 1
  have hk₀ (t : ℕ) : t < 2 ^ t := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  have hk := hk₀ k
  let N := 2 ^ (k + 1)
  have hN : N = 2 ^ k * 2 := pow_succ _ _
  have hk₁ : p.natDegree ≤ k := by dsimp [k]; omega
  have hk₂ : q.natDegree ≤ k := by dsimp [k]; omega
  have hp : p.natDegree < N := by omega
  have hv := congrArg (PowerSeries.coeff N) he
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hp] at hv
  have hs : (0, N) ∈ Finset.HasAntidiagonal.antidiagonal N := by simp
  rw [Finset.sum_eq_single (0, N)] at hv
  · apply hq
    simpa [Polynomial.coeff_coe, PowerSeries.coeff_mk, show ∃ j : ℕ, N = 2 ^ j from ⟨k+1, rfl⟩] using hv
  · rintro ⟨a,b⟩ hab hne
    have hab' : a + b = N := by simpa using hab
    by_cases ha : q.natDegree < a
    · simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt ha]
    · have ha0 : 0 < a := by
        by_contra! hh
        have : a = 0 := by omega
        have : b = N := by omega
        exact hne (by simp_all)
      have hb₁ : 2 ^ k < b := by omega
      have hb₂ : b < 2 ^ (k+1) := by change b < N; omega
      have hno : ¬ ∃ j : ℕ, b = 2 ^ j := by
        rintro ⟨j, rfl⟩
        rcases le_or_gt j k with hj | hj
        · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hj)) hb₁
        · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hj)) hb₂
      simp [PowerSeries.coeff_mk, hno]
  · exact fun hh => (hh hs).elim

theorem OMA.solution : type_of% @OMA.S_mo_59833.main := by
  classical
  refine ⟨fun _ => coeff_trunc, ?_, sparse_not_rat, ?_⟩
  · intro ℓ h
    constructor
    · rintro ⟨D₀, hs⟩
      refine D₀.finite_toSet.subset ?_
      intro n hn
      change n ∈ D₀
      by_contra hnot
      have hh := congrArg (MvPolynomial.coeff n) (hs (insert n D₀) (Finset.subset_insert _ _))
      rw [coeff_trunc, coeff_trunc] at hh
      simp [hnot] at hh
      exact hn hh
    · intro hh
      refine ⟨hh.toFinset, ?_⟩
      intro D hD
      apply MvPolynomial.ext
      intro n
      rw [coeff_trunc, coeff_trunc]
      by_cases hn : n ∈ hh.toFinset
      · simp [hn, hD hn]
      · have hz : h n = 0 := by simpa using hn
        simp [hz]
  · intro ℓ W _ _ _ U
    have hadd (n) := (U n).finrank_quotient_add_finrank
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · have e := hadd n
      omega
    · have e := hadd n
      omega
    · intro D
      unfold trunc
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have e := hadd n
      have e' : Module.finrank ℂ (W n) = Module.finrank ℂ (U n) + Module.finrank ℂ (W n ⧸ U n) := by omega
      simp only [e', Nat.cast_add, map_add]
