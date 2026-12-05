import OMAStatements.S_mo_366212

-- Problem: infinite sum in power series ring (MathOverflow 366212)
-- Credit: @yhay81
-- Counterexample: R = ℕ → ℚ, so R[[x]] is the product of countably many copies of ℚ[[x]]. For a
-- nonprincipal ultrafilter U on ℕ, the series F with {n | F_n = 0} ∈ U form a prime ideal A
-- (each ℚ[[x]] is a domain), and x ∉ A. The constants f_i = e_i (the i-th unit vector) lie in A,
-- but the n-th component of f_0 + x f_1 + x² f_2 + ⋯ is x^n ≠ 0 for every n, so the sum is not in A.

namespace OMA.P366212

open PowerSeries OMA.S_mo_366212

abbrev R := ℕ → ℚ

/-- The `n`-th component `R[[x]] → ℚ[[x]]`. -/
noncomputable def π (n : ℕ) : PowerSeries R →+* PowerSeries ℚ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℕ => ℚ) n)

/-- The ideal of series whose components vanish along the hyperfilter. -/
noncomputable def A : Ideal (PowerSeries R) where
  carrier := {F | {n | π n F = 0} ∈ Filter.hyperfilter ℕ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    filter_upwards [ha, hb] with n h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero]
    exact Filter.univ_mem
  smul_mem' c {a} ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul] at *
    filter_upwards [ha] with n h1
    rw [map_mul, h1, mul_zero]

theorem A_prime : A.IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    change {n | π n 1 = 0} ∈ Filter.hyperfilter ℕ at h
    simp only [map_one, one_ne_zero, Set.setOf_false] at h
    exact Filter.empty_notMem _ h
  · intro a b hab
    change {n | π n (a * b) = 0} ∈ Filter.hyperfilter ℕ at hab
    simp only [map_mul, mul_eq_zero] at hab
    exact (Ultrafilter.union_mem_iff.1 hab)

theorem X_notMem : (X : PowerSeries R) ∉ A := by
  intro h
  change {n | π n X = 0} ∈ Filter.hyperfilter ℕ at h
  simp only [π, map_X, X_ne_zero, Set.setOf_false] at h
  exact Filter.empty_notMem _ h

noncomputable def f (i : ℕ) : PowerSeries R := C (Pi.single i (1 : ℚ))

theorem f_mem (i : ℕ) : f i ∈ A := by
  change {n | π n (f i) = 0} ∈ Filter.hyperfilter ℕ
  have h : ({i} : Set ℕ)ᶜ ∈ Filter.hyperfilter ℕ :=
    Filter.compl_mem_hyperfilter_of_finite (Set.finite_singleton i)
  filter_upwards [h] with n hn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
  simp [π, f, map_C, Pi.single_apply, hn]

theorem sum_coeff (n : ℕ) : coeff n (π n (seriesSum f)) = 1 := by
  rw [π, coeff_map, seriesSum, coeff_mk]
  simp only [Pi.evalRingHom_apply, Finset.sum_apply, f, coeff_C]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have : n - i ≠ 0 := by omega
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

end OMA.P366212

open OMA.S_mo_366212 OMA.P366212 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366212.main) := by
  intro h
  have hm := h R A A_prime X_notMem f f_mem
  change {n | π n (seriesSum f) = 0} ∈ Filter.hyperfilter ℕ at hm
  have he : {n | π n (seriesSum f) = 0} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h0
    have := sum_coeff n
    rw [h0, map_zero] at this
    exact zero_ne_one this
  rw [he] at hm
  exact Filter.empty_notMem _ hm
