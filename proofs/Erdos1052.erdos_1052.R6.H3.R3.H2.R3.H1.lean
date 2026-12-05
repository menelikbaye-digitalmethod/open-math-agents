import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

/-! Proof of Erdos1052.erdos_1052.R6.H3.R3.H2.R3.H1. -/

namespace OMA.P_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H1

open Finset
open scoped BigOperators

private lemma prod_mod_const (s : Finset ℕ) (f : ℕ → ℕ) (c m : ℕ)
    (h : ∀ x ∈ s, f x % m = c % m) :
    (∏ x ∈ s, f x) % m = (c ^ s.card) % m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ',
      Nat.mul_mod, h a (Finset.mem_insert_self a t),
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx)),
      Nat.mul_mod c (c ^ t.card) m]

theorem h1_93704 :
    ∀ a : ℕ, 0 < a → 4 ∣ a →
      ∃ q ∈ (1 + 2 ^ a).primeFactors, q % 24 = 17 ∧
        Odd ((1 + 2 ^ a).factorization q) := by
  intro a ha h4
  rcases h4 with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  set N := 1 + 2 ^ (4 * k)
  have hN_pos : 0 < N := by positivity
  have hN_mod3 : N % 3 = 2 := by
    have hpow : 2 ^ (4 * k) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    omega
  have hq_mod8 : ∀ q ∈ N.primeFactors, q % 8 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqN := Nat.dvd_of_mem_primeFactors hq
    have hN_odd : N % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      omega
    have hq2 : q ≠ 2 := by
      rintro rfl
      rcases hqN with ⟨t, ht⟩
      omega
    have : Fact q.Prime := ⟨hqp⟩
    have hpow4 : ((2 ^ k : ℕ) : ZMod q) ^ 4 = -1 := by
      have h0 : ((N : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
      have hcast : ((N : ℕ) : ZMod q) = 1 + ((2 ^ k : ℕ) : ZMod q) ^ 4 := by
        dsimp only [N]
        push_cast
        rw [← pow_mul, mul_comm k 4]
      rw [hcast] at h0
      linear_combination h0
    have h2k_ne0 : ((2 ^ k : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      rw [h0] at hpow4
      norm_num at hpow4
    set u : (ZMod q)ˣ := Units.mk0 ((2 ^ k : ℕ) : ZMod q) h2k_ne0
    have hu8 : u ^ 8 = 1 := by
      ext
      change ((2 ^ k : ℕ) : ZMod q) ^ 8 = 1
      calc ((2 ^ k : ℕ) : ZMod q) ^ 8 = (((2 ^ k : ℕ) : ZMod q) ^ 4) ^ 2 := by ring
        _ = (-1 : ZMod q) ^ 2 := by rw [hpow4]
        _ = 1 := by ring
    have hu4_ne : u ^ 4 ≠ 1 := by
      intro h1
      have h1' : ((2 ^ k : ℕ) : ZMod q) ^ 4 = 1 := by
        have := congrArg Units.val h1; simpa [u] using this
      have h2z : ((2 : ℕ) : ZMod q) = 0 := by
        push_cast; linear_combination hpow4 - h1'
      have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
      have := Nat.le_of_dvd (by decide) h2d
      have := hqp.two_le
      omega
    have hord_dvd : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
    have hord_eq8 : orderOf u = 8 := by
      have hpos : 0 < orderOf u := orderOf_pos u
      have hle8 : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd
      rcases hord_dvd with ⟨d, hd⟩
      have hd_le : d ≤ 8 := by nlinarith
      have hnot_dvd4 : ¬ orderOf u ∣ 4 := fun hd4 =>
        hu4_ne (orderOf_dvd_iff_pow_eq_one.mp hd4)
      have hne1 : orderOf u ≠ 1 := fun h => hnot_dvd4 (h ▸ one_dvd 4)
      have hne2 : orderOf u ≠ 2 := fun h => hnot_dvd4 (h ▸ ⟨2, rfl⟩)
      have hne4 : orderOf u ≠ 4 := fun h => hnot_dvd4 (h ▸ dvd_rfl)
      interval_cases d <;> omega
    have h8_dvd : 8 ∣ q - 1 := by
      rw [← hord_eq8, ← Nat.totient_prime hqp, ← ZMod.card_units_eq_totient q]
      exact orderOf_dvd_card
    rcases h8_dvd with ⟨t, ht⟩
    have := hqp.two_le
    omega
  have hex : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q) := by
    by_contra hall
    push Not at hall
    have hterm : ∀ q ∈ N.primeFactors, (q ^ N.factorization q) % 3 = 1 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq3 : q ≠ 3 := by
        rintro rfl
        have h3N := Nat.dvd_of_mem_primeFactors hq
        omega
      have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by
        have : q % 3 ≠ 0 := fun h0 => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      rcases hq_mod with h1 | h2
      · rw [Nat.pow_mod, h1, one_pow]; norm_num
      · have hev : Even (N.factorization q) := Nat.not_odd_iff_even.mp (hall q hq h2)
        rcases hev with ⟨m, hm⟩
        rw [hm, ← two_mul, pow_mul, Nat.pow_mod]
        have hq2 : (q ^ 2) % 3 = 1 := by rw [Nat.pow_mod, h2]
        rw [hq2, one_pow]; norm_num
    have hprod_mod : (∏ q ∈ N.primeFactors, q ^ N.factorization q) % 3 = 1 := by
      have h := prod_mod_const N.primeFactors (fun q => q ^ N.factorization q) 1 3 hterm
      simpa using h
    rw [← Nat.prod_primeFactors_pow_factorization hN_pos.ne'] at hprod_mod
    omega
  obtain ⟨q, hq, hq3, hqodd⟩ := hex
  have hq8 := hq_mod8 q hq
  exact ⟨q, hq, by omega, hqodd⟩

end OMA.P_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3.H1 :=
  OMA.P_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H1.h1_93704
