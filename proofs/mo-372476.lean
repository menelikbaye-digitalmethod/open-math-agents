import OMAStatements.S_mo_372476

open Finset OMA.S_mo_372476

private def upto (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => acc + g (k+1)) n

private theorem sum_upto (g : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, g k = upto g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; rfl

private theorem sigma_upto (n : ℕ) :
    ArithmeticFunction.sigma 1 n = upto (fun k => if n%k = 0 then k else 0) n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors, sum_filter, ←sum_upto]
  simp [Nat.dvd_iff_mod_eq_zero, ← Finset.Ico_succ_right_eq_Icc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372476.main) := by
  intro h
  have e := h 945 ⟨472,rfl⟩ (by decide)
  simp only [f, a, sum_upto, sigma_upto] at e
  revert e
  set_option maxRecDepth 100000 in
  decide +kernel
