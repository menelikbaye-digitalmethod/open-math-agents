import OMAStatements.S_oeis_a367857
import Mathlib

/-!
# Palindromes in the binomial expansion of a power

The natural coefficients of the binomial expansion form a palindrome. If its
base-b digits also form a palindrome of the same length, the leading digit
bounds the outer coefficient from above. The units digit agrees with this
coefficient modulo b. Together these force equality, and deleting both outer
entries gives the same argument for the shorter lists.

This proves the exact threshold for every base b at least n, with n greater
than three. The two hypotheses concern the remaining smaller bases.
-/

namespace OMA.R_oeis_a367857_R1

lemma palindrome_unique {b : ℕ} (hb : 1 < b) {A D : List ℕ}
    (ha : A.Palindrome) (hd : D.Palindrome) (hl : A.length = D.length)
    (small : ∀ x ∈ D, x < b) (he : Nat.ofDigits b A = Nat.ofDigits b D) : A = D := by
  induction ha generalizing D with
  | nil => simpa using hl.symm
  | singleton a =>
    cases hd with
    | nil => simp at hl
    | singleton d => simpa [Nat.ofDigits_singleton] using he
    | cons_concat => simp at hl
  | cons_concat a ha ih =>
    rename_i A
    cases hd with
    | nil => simp at hl
    | singleton d => simp at hl
    | cons_concat d hd =>
      rename_i D
      have lens : A.length = D.length := by simpa using hl
      have low : a % b = d := by
        have hc := congrArg (· % b) he
        simp only [Nat.ofDigits_cons, Nat.add_mul_mod_self_left] at hc
        exact hc.trans (Nat.mod_eq_of_lt (small d (by simp)))
      have headBound : Nat.ofDigits b (d :: D) < b ^ (D.length + 1) :=
        Nat.ofDigits_lt_base_pow_length hb (by
          intro x hx
          apply small x
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · simp [hx])
      change Nat.ofDigits b ((a :: A) ++ [a]) = Nat.ofDigits b ((d :: D) ++ [d]) at he
      rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.ofDigits_singleton,
        List.length_cons, List.length_cons, lens] at he
      have le : a ≤ d := by
        by_contra! hh
        have := Nat.mul_le_mul_left (b ^ (D.length + 1)) (show d+1 ≤ a by omega)
        rw [Nat.mul_succ] at this
        omega
      have eq : a = d := by have := Nat.mod_le a b; omega
      clear low
      subst d
      have hv : Nat.ofDigits b A = Nat.ofDigits b D := by
        simp only [Nat.ofDigits_cons] at he
        nlinarith
      rw [ih hd lens (fun x hx => small x (by simp [hx])) hv]

lemma row_pal (n : ℕ) : (List.ofFn fun i : Fin (n+1) => n.choose i).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Nat.add_sub_cancel]
  apply Nat.choose_symm
  simpa using (show i < n+1 by simpa using hj)

lemma row_val (b n : ℕ) : Nat.ofDigits b (List.ofFn fun i : Fin (n+1) => n.choose i) = (b+1)^n := by
  rw [Nat.ofDigits_eq_sum_mapIdx]
  have eq : ((List.ofFn fun i : Fin (n+1) => n.choose i).mapIdx fun i x => x*b^i) =
      List.ofFn (fun i : Fin (n+1) => n.choose i*b^(i:ℕ)) := by
    apply List.ext_getElem (by simp)
    intros
    simp only [List.getElem_mapIdx, List.getElem_ofFn]
  rw [eq, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun k : ℕ => n.choose k*b^k) (n+1), add_pow]
  simp [mul_comm]

lemma mid_mem (n : ℕ) : n.choose (n / 2) ∈ (List.ofFn fun i : Fin (n+1) => n.choose i) :=
  List.mem_ofFn.mpr ⟨⟨n/2, by omega⟩, rfl⟩

lemma row_repr (n b : ℕ) (hb : 1 < b) (hn : n.choose (n/2) < b) :
    Nat.digits b ((b+1)^n) = List.ofFn fun i : Fin (n+1) => n.choose i := by
  rw [← row_val, Nat.digits_ofDigits _ hb]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact lt_of_le_of_lt (Nat.choose_le_middle _ _) hn
  · intro h
    rw [List.getLast_ofFn]
    simp

lemma full_length_criterion (n b : ℕ) (hb : 1 < b)
    (hl : (Nat.digits b ((b+1)^n)).length = n+1) :
    (Nat.digits b ((b+1)^n)).Palindrome ↔ n.choose (n/2) < b := by
  constructor
  · intro hp
    have h := palindrome_unique hb (row_pal n) hp (by simpa using hl.symm)
      (fun x hx => Nat.digits_lt_base hb hx)
      (by rw [row_val, Nat.ofDigits_digits])
    exact Nat.digits_lt_base hb (h ▸ mid_mem n)
  · intro hc
    rw [row_repr n b hb hc]
    exact row_pal n

lemma large_base_length (n b : ℕ) (hn : 3 < n) (h : n ≤ b) :
    (Nat.digits b ((b+1)^n)).length = n+1 := by
  have hb : 1 < b := by omega
  have lb := (Nat.lt_digits_length_iff hb ((b+1)^n)).2
    (Nat.pow_le_pow_left (show b ≤ b+1 by omega) n)
  have realb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have expbound : (1 / (b:ℝ) + 1)^n ≤ Real.exp ((n : ℝ) / b) := by
    rw [div_eq_mul_inv (n:ℝ), Real.exp_nat_mul]
    simpa [one_div] using pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / b + 1) (Real.add_one_le_exp (1 / (b:ℝ))) n
  have ratio : (n:ℝ)/b ≤ 1 := (div_le_one realb).2 (by exact_mod_cast h)
  have lt : (1 / (b:ℝ) + 1)^n < b := calc
    _ ≤ Real.exp ((n : ℝ) / b) := expbound
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ratio
    _ < 3 := Real.exp_one_lt_three
    _ < b := by exact_mod_cast (show 3 < b by omega)
  have pos : (0 : ℝ) < (b : ℝ)^n := pow_pos realb _
  have hr : (((b:ℝ)+1)/b)^n < b := by
    rwa [add_div, div_self realb.ne', add_comm]
  rw [div_pow] at hr
  have hu := (div_lt_iff₀ pos).mp hr
  rw [← pow_succ'] at hu
  have upper := (Nat.digits_length_le_iff hb ((b+1)^n)).2 (show (b+1)^n < b^(n+1) by exact_mod_cast hu)
  omega

/-- Binary palindromes among powers of three beyond the classical small cases. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → ¬ (Nat.digits 2 (3^n)).Palindrome

/-- Bases between three and the exponent only need attention when carrying
adds at least one digit to the binomial expansion. -/
def H2 : Prop := ∀ n b : ℕ, 3 < n → 3 ≤ b → b < n →
    n+1 < (Nat.digits b ((b+1)^n)).length → ¬ (Nat.digits b ((b+1)^n)).Palindrome

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367857.main := by
  intro binary longer n hn
  change sInf {b : ℕ | 2 ≤ b ∧ (Nat.digits b ((b+1)^n)).reverse = Nat.digits b ((b+1)^n)} = _
  apply IsLeast.csInf_eq
  have hnmid : n ≤ n.choose (n/2) := by simpa using Nat.choose_le_middle 1 n
  constructor
  · refine ⟨by omega, ?_⟩
    rw [row_repr n _ (by omega) (by omega)]
    exact (row_pal n).reverse_eq
  · intro b ⟨hb, hp⟩
    have hpal := List.Palindrome.of_reverse_eq hp
    have lb := (Nat.lt_digits_length_iff hb ((b+1)^n)).2
      (Nat.pow_le_pow_left (show b ≤ b+1 by omega) n)
    by_cases hl : (Nat.digits b ((b+1)^n)).length = n+1
    · exact (full_length_criterion n b hb hl).mp hpal
    · by_cases h : b = 2
      · subst b
        exact False.elim (binary n hn hpal)
      · have hbn : b < n := by
          by_contra! hh
          exact hl (large_base_length n b hn hh)
        exact False.elim (longer n b hn (by omega) hbn (by omega) hpal)

end OMA.R_oeis_a367857_R1
