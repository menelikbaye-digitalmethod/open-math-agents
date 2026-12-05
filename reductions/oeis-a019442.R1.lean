import OMAStatements.S_oeis_a019442

/-!
# Hadamard orders and their generating function

Kronecker doubling removes the even factors of the order divided by four.
The integer Hadamard divisibility obstruction gives the converse, and
enumerating the resulting orders determines the power series coefficientwise.
-/

namespace OMA.R_oeis_a019442_R1
open OMA.S_oeis_a019442

def H1 : Prop := ∀ p : ℕ, 3 < p → p.Prime → p % 8 = 3 → HasHadamard (p+1)

def H2 : Prop := ∀ q : ℕ, 1 < q → Odd q → ¬ (4*q-1).Prime → HasHadamard (4*q)

lemma matrix_iff {m : ℕ} (hm : 0 < m) :
    HasHadamard m ↔ ∃ A : Matrix (Fin m) (Fin m) ℤ, A.IsHadamard := by
  constructor
  · rintro ⟨A,entries,orth⟩
    refine ⟨A, Matrix.IsHadamard.of_mul_conjTranspose
      (fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (entries i j)) ?_ ?_⟩
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using orth
    · apply isRegular_iff_ne_zero.mpr
      simpa using (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne')
  · rintro ⟨A,hA⟩
    exact ⟨A, fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hA.apply_mem i j),
      by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_conjTranspose⟩

lemma order_one : HasHadamard 1 := by
  refine ⟨!![1], ?_, by decide⟩
  intro i j
  fin_cases i
  fin_cases j
  decide

lemma order_two : HasHadamard 2 := by
  refine ⟨!![1,1; 1,-1], ?_, by decide⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma double_order {m : ℕ} (hm : 0 < m) (h : HasHadamard m) : HasHadamard (2*m) := by
  obtain ⟨A,hA⟩ := (matrix_iff (by decide)).mp order_two
  obtain ⟨B,hB⟩ := (matrix_iff hm).mp h
  apply (matrix_iff (by omega)).mpr
  exact ⟨_, (hA.kronecker hB).reindex finProdFinEquiv finProdFinEquiv⟩

lemma multiple_order (h₁ : H1) (h₂ : H2) (q : ℕ) (hq : 0 < q) : HasHadamard (4*q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases one : q = 1
    · subst q
      exact double_order (by decide) order_two
    by_cases even : 2 ∣ q
    · obtain ⟨t,rfl⟩ := even
      have dbl := double_order (m := 4*t) (by omega) (ih t (by omega) (by omega))
      simpa only [show 4*(2*t) = 2*(4*t) by ring] using dbl
    have ho : Odd q := Nat.not_even_iff_odd.mp (fun e => even (even_iff_two_dvd.mp e))
    by_cases hp : (4*q-1).Prime
    · obtain ⟨k,hk⟩ := ho
      simpa only [show 4*q-1+1 = 4*q by omega] using h₁ (4*q-1) (by omega) hp (by omega)
    · exact h₂ q (by omega) ho hp

lemma order_set (h₁ : H1) (h₂ : H2) : S = {m | m = 1 ∨ m = 2 ∨ (0 < m ∧ 4 ∣ m)} := by
  ext m
  change (0 < m ∧ HasHadamard m) ↔ _
  constructor
  · rintro ⟨hm,h⟩
    by_cases hsmall : m ≤ 2
    · change m = 1 ∨ m = 2 ∨ _
      omega
    · obtain ⟨A,hA⟩ := (matrix_iff hm).mp h
      exact Or.inr (Or.inr ⟨hm, by simpa using hA.four_dvd_card (by simpa using lt_of_not_ge hsmall)⟩)
  · rintro (rfl | rfl | ⟨hm,t,rfl⟩)
    · exact ⟨by decide, order_one⟩
    · exact ⟨by decide, order_two⟩
    · exact ⟨hm,multiple_order h₁ h₂ t (by omega)⟩

lemma series_of_orders (orders : S = {m | m = 1 ∨ m = 2 ∨ (0 < m ∧ 4 ∣ m)}) :
    PowerSeries.mk (fun n => (Nat.nth (· ∈ S) n : ℤ)) * (PowerSeries.X - 1)^2 =
      2 * PowerSeries.X^3 + PowerSeries.X^2 + 1 := by
  let g (n : ℕ) := if n = 0 then 1 else if n = 1 then 2 else 4*(n-1)
  have strict : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [g]
    split_ifs <;> omega
  have ran : Set.range g = S := by
    rw [orders]
    ext m
    change (∃ n, g n = m) ↔ m = 1 ∨ m = 2 ∨ (0 < m ∧ 4 ∣ m)
    constructor
    · rintro ⟨n,rfl⟩
      dsimp [g]
      split_ifs <;> omega
    · rintro (rfl | rfl | ⟨h,t,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · use t+1
        dsimp [g]
        split_ifs <;> omega
  have inf : (Set.ofPred (· ∈ S)).Infinite := by
    change S.Infinite
    rw [← ran]
    exact Set.infinite_range_of_injective strict.injective
  have nth : Nat.nth (· ∈ S) = g :=
    ((Nat.nth_strictMono inf).range_inj strict).mp ((Nat.range_nth_of_infinite inf).trans ran.symm)
  rw [nth]
  let P := PowerSeries.mk (fun n => (g n : ℤ))
  let X := (PowerSeries.X : PowerSeries ℤ)
  change P*(X-1)^2 = 2*X^3 + X^2 + 1
  rw [show P*(X-1)^2 = P*X^2 - (P*X^1 + P*X^1) + P by ring,
    show 2*X^3 = X^3+X^3 by ring]
  apply PowerSeries.ext
  intro n
  simp only [P,X,map_add,map_sub,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow,PowerSeries.coeff_one]
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [g]
  · simp only [g]
    split_ifs <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019442.main := by
  intro h₁ h₂
  have orders := order_set h₁ h₂
  exact ⟨orders, series_of_orders orders⟩

end OMA.R_oeis_a019442_R1
