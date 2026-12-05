import OMAStatements.S_oeis_a112647

/-
Disproof. The conjectured list has a(62) = 0, but x = 1159742042 is a solution for n = 62:
x = 2 * 579871021 and x + 1 = 3^9 * 58921 with 579871021 and 58921 prime, so
sigma(x) = 3 * 579871022 = 1739613066 and sigma(x + 1) = 29524 * 58922 = 1739613128,
whose difference is 62. Hence the solution set for n = 62 is nonempty and a(62) is positive.
(This value is recorded in the entry by Giovanni Resta, Oct 29 2019.)
-/

namespace OMA.Aux_oeis_a112647
open ArithmeticFunction OMA.S_oeis_a112647
open scoped ArithmeticFunction.sigma

set_option maxRecDepth 100000 in
theorem p1 : Nat.Prime 579871021 := by norm_num

theorem p2 : Nat.Prime 58921 := by norm_num

theorem sp {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at this
  rw [this]; ring

theorem s0 : σ 1 1159742042 = 1739613066 := by
  have hc : Nat.Coprime 2 579871021 := by norm_num
  have h := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  have h2 : σ 1 2 = 2 + 1 := sp Nat.prime_two
  have h3 : σ 1 579871021 = 579871021 + 1 := sp p1
  rw [show (1159742042 : ℕ) = 2 * 579871021 by norm_num, h]
  simp only [h2, h3]
  norm_num

theorem s3 : σ 1 (3 ^ 9) = 29524 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem s1 : σ 1 1159742043 = 1739613128 := by
  have hc : Nat.Coprime (3 ^ 9) 58921 := by norm_num
  have h := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  have h3 : σ 1 58921 = 58921 + 1 := sp p2
  rw [show (1159742043 : ℕ) = 3 ^ 9 * 58921 by norm_num, h]
  simp only [s3, h3]
  norm_num

theorem a62 : a 62 ≠ 0 := by
  have hmem : 1159742042 ∈ {x : ℕ | 0 < x ∧ Int.natAbs ((σ 1 (x + 1) : ℤ) - (σ 1 x : ℤ)) = 62} := by
    refine ⟨by norm_num, ?_⟩
    rw [show (1159742042 : ℕ) + 1 = 1159742043 by norm_num]
    simp only [s0, s1]
    norm_num
  intro h0
  have := Nat.sInf_mem ⟨_, hmem⟩
  unfold a at h0
  rw [h0] at this
  exact (lt_irrefl 0) this.1

end OMA.Aux_oeis_a112647

open OMA.S_oeis_a112647 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a112647.main) := by
  intro h
  have := congrArg (fun l => l.getD 62 1) h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
  simp at this
  exact OMA.Aux_oeis_a112647.a62 this

-- The statement statements/oeis-a112647.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
