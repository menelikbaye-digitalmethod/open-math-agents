import OMAReductions.R_oeis_a317688_R1
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_oeis_a317688_R1_H2_R1
open OMA.S_oeis_a317688

private theorem digits_length {n : ℕ} (hn : 9 < n) :
    1 < (Nat.digits 10 n).length := by
  by_contra hh
  have hpow : (10:ℕ)^(Nat.digits 10 n).length ≤ 10^1 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have ht := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  norm_num at hpow
  omega

private theorem no_zero {n : ℕ} (h : IsAbsolutePrime n) : 0 ∉ Nat.digits 10 n := by
  intro hz
  have hp := h _ (List.perm_cons_erase hz).symm
  rw [Nat.ofDigits_cons, zero_add] at hp
  have h2 : 2 ∣ 10 * Nat.ofDigits 10 ((Nat.digits 10 n).erase 0) := ⟨5 * Nat.ofDigits 10 ((Nat.digits 10 n).erase 0), by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2 with he | he <;> omega

private theorem digit_choices {n d : ℕ} (hn : 9 < n) (h : IsAbsolutePrime n)
    (hd : d ∈ Nat.digits 10 n) : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
  let rest := (Nat.digits 10 n).erase d
  have hp : (d :: rest).Perm (Nat.digits 10 n) := (List.perm_cons_erase hd).symm
  have hprime := h _ hp
  have hr : 0 < Nat.ofDigits 10 rest := by
    have hlen := hp.length_eq
    have hlong := digits_length hn
    cases he : rest with
    | nil => simp [he] at hlen; omega
    | cons a l =>
      have ha : a ∈ Nat.digits 10 n := hp.mem_iff.mp (by simp [he])
      have hne : a ≠ 0 := fun e => no_zero h (e ▸ ha)
      rw [Nat.ofDigits_cons]
      omega
  have hlarge : 10 ≤ Nat.ofDigits 10 (d :: rest) := by
    rw [Nat.ofDigits_cons]
    omega
  have h2 : d % 2 ≠ 0 := by
    intro hzero
    have hdiv : 2 ∣ Nat.ofDigits 10 (d :: rest) := by
      rw [Nat.ofDigits_cons]
      omega
    rcases hprime.eq_one_or_self_of_dvd 2 hdiv with he | he <;> omega
  have h5 : d % 5 ≠ 0 := by
    intro hzero
    have hdiv : 5 ∣ Nat.ofDigits 10 (d :: rest) := by
      rw [Nat.ofDigits_cons]
      omega
    rcases hprime.eq_one_or_self_of_dvd 5 hdiv with he | he <;> omega
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hd
  omega

private theorem sum_mod_three (n : ℕ) :
    n % 3 = (Nat.digits 10 n).sum % 3 := by
  conv_lhs => rw [← Nat.ofDigits_digits 10 n, Nat.ofDigits_mod, show 10 % 3 = 1 by decide,
    Nat.ofDigits_one]

private theorem at_least_four {n : ℕ} (hn : 991 < n) (hp : IsAbsolutePrime n) :
    1000 ≤ n := by
  by_contra hsmall
  have hp' := hp _ (List.Perm.refl _)
  rw [Nat.ofDigits_digits] at hp'
  have hbad : n ≠ 997 := by
    intro e
    subst n
    have hh : ([9,9,7] : List ℕ).Perm (Nat.digits 10 997) := by decide +kernel
    have hc := hp _ hh
    have hn : ¬ (Nat.ofDigits 10 [9,9,7]).Prime := by decide +kernel
    exact hn hc
  interval_cases n <;> norm_num at hp' <;> exact hbad rfl

private theorem dvd_value_of_constant (d : ℕ) (l : List ℕ)
    (hc : ∀ a ∈ l, a = d) : d ∣ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    have ha : a = d := hc a (by simp)
    have hl : d ∣ Nat.ofDigits 10 l := ih fun b hb => hc b (by simp [hb])
    rw [Nat.ofDigits_cons, ha]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hl 10)

private theorem distinct_digits {n : ℕ} (hn : 9 < n) (hp : n.Prime) (hr : ¬ IsRepunit n) :
    ∃ a b : ℕ, a ∈ Nat.digits 10 n ∧ b ∈ Nat.digits 10 n ∧ a ≠ b := by
  by_contra h
  apply hr
  intro d hd
  have hc : ∀ b ∈ Nat.digits 10 n, b = d := by
    intro b hb
    by_contra hne
    exact h ⟨b,d,hb,hd,hne⟩
  have hv := dvd_value_of_constant d (Nat.digits 10 n) hc
  rw [Nat.ofDigits_digits] at hv
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hd
  rcases hp.eq_one_or_self_of_dvd d hv with he | he
  · exact he
  · omega

/-- Remaining digit multisets of digit-sum residue one. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n →
    (∃ a b : ℕ, a ∈ Nat.digits 10 n ∧ b ∈ Nat.digits 10 n ∧ a ≠ b) →
    (∀ d ∈ Nat.digits 10 n, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) →
    (Nat.digits 10 n).sum % 3 = 1 → ¬ IsAbsolutePrime n

/-- Remaining digit multisets of digit-sum residue two. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n →
    (∃ a b : ℕ, a ∈ Nat.digits 10 n ∧ b ∈ Nat.digits 10 n ∧ a ≠ b) →
    (∀ d ∈ Nat.digits 10 n, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) →
    (Nat.digits 10 n).sum % 3 = 2 → ¬ IsAbsolutePrime n

theorem main : H1 → H2 → OMA.R_oeis_a317688_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨hp,hr⟩ := hn
  by_contra hh
  have h1000 := at_least_four (by omega) hp
  have hprime := hp _ (List.Perm.refl _)
  rw [Nat.ofDigits_digits] at hprime
  have hnon : n % 3 ≠ 0 := by
    intro he
    rcases hprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he) with ha | ha <;> omega
  have hd : ∀ d ∈ Nat.digits 10 n, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
    intro d hm
    exact digit_choices (by omega) hp hm
  have hdiff := distinct_digits (by omega) hprime hr
  have he := sum_mod_three n
  by_cases hres : (Nat.digits 10 n).sum % 3 = 1
  · exact h1 n h1000 hdiff hd hres hp
  · exact h2 n h1000 hdiff hd (by omega) hp

end OMA.R_oeis_a317688_R1_H2_R1


