import FormalConjectures.OEIS.«259667»
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Catalan residues and a two-ended ternary sieve

Credit: @julianibarz

Lucas's theorem reduces residue 5 to the absence of the digit 2 in an even
power of two. For large exponents the two outer blocks are screened before
testing the middle. The low block depends only on a small exponent residue.
-/

namespace OMA.R_OeisA259667_conjecture_2_R2

open Nat

-- Lucas digit bridge adapted from reductions/OeisA259667.conjecture_2.R1.lean.
private lemma cb3 (n : ℕ) : n.centralBinom % 3 =
    if 2 ∈ digits 3 n then 0 else if n%2 = 0 then 1 else 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have step := ih (n/3) (Nat.div_lt_self hn (by norm_num))
    have luc : n.centralBinom % 3 =
        (((2*n)%3).choose (n%3) * ((2*n)/3).choose (n/3)) % 3 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [luc, Nat.digits_def' (by norm_num) hn]
    simp only [List.mem_cons]
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with r | r | r
    · have h : (2*n)/3 = 2*(n/3) := by omega
      rw [r,h,show (2*n)%3=0 by omega]
      simp only [Nat.choose_zero_right, one_mul, Nat.reduceEqDiff, false_or]
      exact step.trans (by rw [show n%2=(n/3)%2 by omega])
    · rw [r,show (2*n)/3 = 2*(n/3) by omega, show (2*n)%3=2 by omega]
      change (2*(n/3).centralBinom)%3 = _
      rw [Nat.mul_mod, step]
      by_cases d : 2 ∈ digits 3 (n/3) <;> by_cases e : (n/3)%2=0 <;>
        simp [d,e, show n%2 = (if (n/3)%2=0 then 1 else 0) by split <;> omega]
    · rw [r,show (2*n)%3=1 by omega]
      simp

private lemma chooseOdd (k j : ℕ) (hj : j < 2^k) :
    (2^k-1).choose j % 2 = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction k generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    subst j
    exact rfl
  | succ k ih =>
    have p : 0 < 2^k := by positivity
    have luc : (2^(k+1)-1).choose j % 2 =
      (((2^(k+1)-1)%2).choose (j%2) * ((2^(k+1)-1)/2).choose (j/2)) % 2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [pow_succ] at hj luc ⊢
    rw [luc,show (2^k*2-1)%2=1 by omega,show (2^k*2-1)/2=2^k-1 by omega]
    have one : (1:ℕ).choose (j%2) = 1 := by
      rcases (show j%2=0 ∨ j%2=1 by omega) with e|e <;> rw [e] <;> rfl
    rw [one, one_mul, ih (j/2) (by omega)]

private lemma catOdd (k : ℕ) : catalan (2^k-1) % 2 = 1 := by
  let n := 2^k-1
  have pos : 0<2^k := by positivity
  have h : (2*n+1)*catalan n = (2*n+1).choose (n+1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    calc
      (2*n+1)*catalan n*(n+1) = (2*n+1)*n.centralBinom := by
        rw [← succ_mul_catalan_eq_centralBinom]; ring
      _ = _ := Nat.add_one_mul_choose_eq (2*n) n
  have eq : 2*n+1 = 2^(k+1)-1 := by dsimp [n]; rw [pow_succ]; omega
  have c := chooseOdd (k+1) (n+1) (by dsimp [n]; rw [pow_succ]; omega)
  rw [← eq, ← h, Nat.mul_mod, show (2*n+1)%2=1 by omega,one_mul,Nat.mod_mod] at c
  exact c

private lemma twoModThree (k : ℕ) : 2^k%3 = (if k%2=0 then 1 else 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> first | rfl | omega

theorem catFive (k : ℕ) :
    OeisA259667.a (2^k-1) = 5 ↔ 0 < k ∧ 2 ∉ digits 3 (2^k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [OeisA259667.a_0]
  let n := 2^k-1
  have pn : 1 < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have e : n+1 = 2^k := by dsimp [n]; omega
  have e2 : 2^k % 2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp [pow_succ]
  have p2 : n%2=1 := by dsimp [n]; omega
  have eq := congrArg (· % 3) (succ_mul_catalan_eq_centralBinom n)
  change ((n+1)*catalan n)%3 = n.centralBinom%3 at eq
  rw [Nat.mul_mod, e, twoModThree, cb3, if_neg (by omega : ¬n%2=0)] at eq
  have odd := catOdd k
  change catalan n % 2 = 1 at odd
  change catalan n%6 = 5 ↔ _
  rw [Nat.digits_def' (by norm_num) (show 0<2^k by omega), List.mem_cons, twoModThree]
  have dig : digits 3 n = n%3 :: digits 3 (n/3) := Nat.digits_def' (by norm_num) (by omega)
  simp only [dig, List.mem_cons] at eq
  have z := twoModThree k
  have q : n/3 = 2^k/3 := by split at z <;> omega
  rw [q] at eq
  have con : catalan n % 3 = (catalan n % 6) % 3 := (Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 6)).symm
  rw [con] at eq
  have cmax := Nat.mod_lt (catalan n) (by norm_num : 0<6)
  by_cases even : k%2=0 <;> by_cases bad : 2 ∈ digits 3 (2^k/3) <;>
    simp [even,bad,hk] at eq z ⊢ <;> (try split_ifs at eq) <;> omega


private lemma digitLt (n : ℕ) (h : 2 ∉ digits 3 n) :
    n%3 < 2 ∧ 2 ∉ digits 3 (n/3) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [Nat.digits_def' (by norm_num) hn, List.mem_cons, not_or] at h
  exact ⟨by have := h.1; omega, h.2⟩

private lemma noTwoDiv {x : ℕ} (h : 2 ∉ digits 3 x) (j : ℕ) :
    2 ∉ digits 3 (x/3^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa [pow_succ,Nat.div_div_eq_div_mul] using (digitLt _ ih).2

private lemma noTwoMod {x : ℕ} (h : 2 ∉ digits 3 x) (j : ℕ) :
    2 ∉ digits 3 (x%3^j) := by
  induction j generalizing x with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rcases (x%3^(j+1)).eq_zero_or_pos with z|hp
    · simp [z]
    rw [Nat.digits_def' (by norm_num) hp,List.mem_cons,not_or]
    rw [_root_.pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      Nat.mod_mul_right_div_self]
    exact ⟨by have := (digitLt x h).1; omega, ih (digitLt x h).2⟩

/-- Raising the base to the next power of three preserves one more ternary digit. -/
private lemma fourPeriod (d : ℕ) : ∃ u : ℕ, 4 ^ (3 ^ d) = 1 + 3 ^ (d + 1) * u := by
  induction d with
  | zero => exact ⟨1, by norm_num⟩
  | succ d ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + 3 ^ (d + 1) * u ^ 2 + 3 ^ (2 * d + 1) * u ^ 3, ?_⟩
    rw [pow_succ 3 d, pow_mul, hu]
    ring

private lemma reduceExponent (d j : ℕ) :
    4 ^ (j % 3 ^ d) % 3 ^ (d + 1) = 4 ^ j % 3 ^ (d + 1) := by
  obtain ⟨u, hu⟩ := fourPeriod d
  have period : 4 ^ (3 ^ d) ≡ 1 [MOD 3 ^ (d + 1)] := by
    rw [hu]
    simp [Nat.ModEq]
  change 4 ^ (j % 3 ^ d) ≡ 4 ^ j [MOD 3 ^ (d + 1)]
  calc
    4 ^ (j % 3 ^ d) = 4 ^ (j % 3 ^ d) * 1 ^ (j / 3 ^ d) := by simp
    _ ≡ 4 ^ (j % 3 ^ d) * (4 ^ (3 ^ d)) ^ (j / 3 ^ d) [MOD 3 ^ (d + 1)] :=
      (period.symm.pow _).mul_left _
    _ = 4 ^ j := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- A finite certificate using the lowest twenty-two ternary digits.
The modular digit search follows Robert I. Saye, On Two Conjectures Concerning
the Ternary Digits of Powers of Two, J. Integer Sequences 25 (2022). -/
def H1 : Prop :=
  ∀ j : ℕ, j < 3 ^ 8 → j ≠ 0 → j ≠ 1 → j ≠ 4 →
    2 ∈ Nat.digits 3 (4 ^ j % 3 ^ 22)

/-- For larger exponents, examine the middle block only after both end blocks pass.
Their length grows from nine digits with the exponent. The low block is tested
on the canonical exponent modulo the corresponding power of three. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ^ 8 ≤ j →
    let d := Nat.log 9 j + 4
    2 ∉ Nat.digits 3 (4 ^ (j % 3 ^ d) % 3 ^ (d + 1)) →
    let cut := Nat.log 3 (4 ^ j) - d
    2 ∉ Nat.digits 3 (4 ^ j / 3 ^ cut) →
    2 ∈ Nat.digits 3 ((4 ^ j % 3 ^ cut) / 3 ^ (d + 1))

theorem main : H1 → H2 → type_of% @OeisA259667.conjecture_2 := by
  intro finite middle k
  rw [catFive]
  constructor
  · rintro ⟨pos, noTwo⟩
    have low := (digitLt _ noTwo).1
    have even : k % 2 = 0 := by
      have z := twoModThree k
      split at z <;> omega
    let j := k / 2
    have hk : k = 2 * j := by dsimp [j]; omega
    have hj : 4 ^ j = 2 ^ k := by
      rw [hk, pow_mul]
      rfl
    rw [← hj] at noTwo
    by_cases small : j < 3 ^ 8
    · by_contra! exceptions
      exact noTwoMod noTwo 22 (finite j small (by omega) (by omega) (by omega))
    · let d := log 9 j + 4
      have lowBlock : 2 ∉ digits 3 (4 ^ (j % 3 ^ d) % 3 ^ (d + 1)) := by
        rw [reduceExponent]
        exact noTwoMod noTwo (d + 1)
      let cut := log 3 (4 ^ j) - d
      have highBlock : 2 ∉ digits 3 (4 ^ j / 3 ^ cut) := noTwoDiv noTwo cut
      exact False.elim (noTwoDiv (noTwoMod noTwo cut) (d + 1)
        (middle j (by omega) lowBlock highBlock))
  · rintro (rfl | rfl)
    · have h : digits 3 (2 ^ 2) = [1, 1] := rfl
      rw [h]
      simp
    · have h : digits 3 (2 ^ 8) = [1, 1, 1, 0, 0, 1] := rfl
      rw [h]
      simp

end OMA.R_OeisA259667_conjecture_2_R2

