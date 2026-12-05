import OMAStatements.S_oeis_a393111
import Mathlib

namespace OMA.R_oeis_a393111_R1

/-- Finite coprime/non-divisible-by-10 box `2 ≤ b ≤ 20`, `5 ≤ k ≤ 10`. -/
def H1 : Prop :=
  ∀ b k : ℕ, 2 ≤ b → b ≤ 20 → 5 ≤ k → k ≤ 10 → b % 10 ≠ 0 →
    ¬ (Nat.digits 10 (b ^ k)).Palindrome

/-- Asymptotic non-divisible-by-10 region `20 < b ∨ 10 < k` with `b % 10 ≠ 0`. -/
def H2 : Prop :=
  ∀ b k : ℕ, 2 ≤ b → 5 ≤ k → (20 < b ∨ 10 < k) → b % 10 ≠ 0 →
    ¬ (Nat.digits 10 (b ^ k)).Palindrome

lemma palindrome_pos_mod10_ne_zero {m : ℕ} (hm : 0 < m)
    (hpal : (Nat.digits 10 m).Palindrome) : m % 10 ≠ 0 := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hlast_nz : (Nat.digits 10 m).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hm.ne'
  obtain ⟨d, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hrev : (Nat.digits 10 m).reverse = Nat.digits 10 m := List.Palindrome.iff_reverse_eq.mp hpal
  have hhead : ((Nat.digits 10 m).reverse).head? = (Nat.digits 10 m).head? := by rw [hrev]
  have hhd : (Nat.digits 10 m).head? = some d := by rw [hcons]; rfl
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, hhd] at hhead
  injection hhead with hlast_eq
  have hd_lt : d < 10 := by
    apply Nat.digits_lt_base (by decide : 1 < 10)
    rw [hcons]
    exact List.mem_cons_self
  have hval : m = Nat.ofDigits 10 (Nat.digits 10 m) := (Nat.ofDigits_digits 10 m).symm
  rw [hcons, Nat.ofDigits_cons] at hval
  have hmod : m % 10 = d := by
    rw [hval, Nat.mul_comm 10 _, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hd_lt
  omega

lemma pow_not_pal_of_mod10_zero {b k : ℕ} (hb : 2 ≤ b) (hk : 5 ≤ k) (hb0 : b % 10 = 0) :
    ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
  intro hpal
  have hpos : 0 < b ^ k := pow_pos (by omega) k
  have hnz := palindrome_pos_mod10_ne_zero hpos hpal
  have hdvd : 10 ∣ b ^ k := dvd_pow (Nat.dvd_of_mod_eq_zero hb0) (by omega)
  exact hnz (Nat.mod_eq_zero_of_dvd hdvd)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393111.main := by
  intro h1 h2 b k hb hk
  by_cases hb0 : b % 10 = 0
  · exact pow_not_pal_of_mod10_zero hb hk hb0
  · by_cases hbox : b ≤ 20 ∧ k ≤ 10
    · exact h1 b k hb hbox.1 hk hbox.2 hb0
    · have htail : 20 < b ∨ 10 < k := by omega
      exact h2 b k hb hk htail hb0

end OMA.R_oeis_a393111_R1
