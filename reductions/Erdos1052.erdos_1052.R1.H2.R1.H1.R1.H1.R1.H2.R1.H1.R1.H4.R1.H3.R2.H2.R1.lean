import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2

-- Credit: @maxkrut
-- The factor of the 37th Fermat number comes from the Fermat Search factor table.
-- Its primality and divisibility are certified below.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1 (dvd_two_pow_two_pow_add_one)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 34 = 2 ^ 33 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 35 = 2 ^ 34 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 36 = 2 ^ 35 →
    padicValNat 2 n ≤ A

theorem prime_139837 : Nat.Prime 139837 := by
  refine lucas_primality 139837 (2 : ZMod 139837) ?_ (fun p hp hd => ?_)
  · rw [show 139837 - 1 = 139836 from by norm_num]
    reduce_mod_char
  · rw [show 139837 - 1 = [2 ^ 2, 3 ^ 1, 43 ^ 1, 271 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 2 = 69918 from by norm_num]
      have h : (2 : ZMod 139837) ^ 69918 = ((139836 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 3 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 3 = 46612 from by norm_num]
      have h : (2 : ZMod 139837) ^ 46612 = ((70733 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 43 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 43 = 3252 from by norm_num]
      have h : (2 : ZMod 139837) ^ 3252 = ((116211 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 271 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (139837 - 1) / 271 = 516 from by norm_num]
      have h : (2 : ZMod 139837) ^ 516 = ((79773 : ℕ) : ZMod 139837) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem prime_21534899 : Nat.Prime 21534899 := by
  refine lucas_primality 21534899 (2 : ZMod 21534899) ?_ (fun p hp hd => ?_)
  · rw [show 21534899 - 1 = 21534898 from by norm_num]
    reduce_mod_char
  · rw [show 21534899 - 1 = [2 ^ 1, 7 ^ 1, 11 ^ 1, 139837 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 2 = 10767449 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 10767449 = ((21534898 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 7 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 7 = 3076414 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 3076414 = ((9529529 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 11 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 11 = 1957718 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 1957718 = ((15642970 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 139837 :=
        (Nat.prime_dvd_prime_iff_eq hp prime_139837).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (21534899 - 1) / 139837 = 154 from by norm_num]
      have h : (2 : ZMod 21534899) ^ 154 = ((20516640 : ℕ) : ZMod 21534899) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem prime_43069799 : Nat.Prime 43069799 := by
  refine lucas_primality 43069799 (11 : ZMod 43069799) ?_ (fun p hp hd => ?_)
  · rw [show 43069799 - 1 = 43069798 from by norm_num]
    reduce_mod_char
  · rw [show 43069799 - 1 = [2 ^ 1, 21534899 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (43069799 - 1) / 2 = 21534899 from by norm_num]
      have h : (11 : ZMod 43069799) ^ 21534899 = ((43069798 : ℕ) : ZMod 43069799) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 21534899 :=
        (Nat.prime_dvd_prime_iff_eq hp prime_21534899).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (43069799 - 1) / 21534899 = 2 from by norm_num]
      have h : (11 : ZMod 43069799) ^ 2 = ((121 : ℕ) : ZMod 43069799) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem prime_701179711390136401921 : Nat.Prime 701179711390136401921 := by
  refine lucas_primality 701179711390136401921 (37 : ZMod 701179711390136401921) ?_ (fun p hp hd => ?_)
  · rw [show 701179711390136401921 - 1 = 701179711390136401920 from by norm_num]
    reduce_mod_char
  · rw [show 701179711390136401921 - 1 = [2 ^ 39, 3 ^ 2, 5 ^ 1, 7 ^ 1, 67 ^ 1, 223 ^ 1, 271 ^ 1].prod from by norm_num] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp' : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 2 = 350589855695068200960 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 350589855695068200960 = ((701179711390136401920 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 3 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 3 = 233726570463378800640 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 233726570463378800640 = ((200500914508516700030 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 5 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 5 = 140235942278027280384 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 140235942278027280384 = ((4753412749494776899 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 7 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 7 = 100168530198590914560 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 100168530198590914560 = ((569851794046179248588 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 67 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 67 = 10465368826718453760 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 10465368826718453760 = ((329653817192780855444 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 223 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 223 = 3144303638520791040 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 3144303638520791040 = ((554322163265827784325 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)
    · have hp' : p = 271 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst p
      rw [show (701179711390136401921 - 1) / 271 = 2587379008819691520 from by norm_num]
      have h : (37 : ZMod 701179711390136401921) ^ 2587379008819691520 = ((565213432032801177579 : ℕ) : ZMod 701179711390136401921) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact zmod_ne_one (by norm_num)

theorem fermat37_factor : 701179711390136401921 ∣ 2 ^ (2 ^ 37 : ℕ) + 1 := by
  apply dvd_two_pow_two_pow_add_one (by norm_num)
  rw [show (2 : ℕ) ^ 37 = 137438953472 by norm_num,
    show 701179711390136401921 - 1 = 701179711390136401920 from by norm_num]
  push_cast
  reduce_mod_char

theorem fermat37_impossible {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 ^ 38 = 2 ^ 37) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hF : 2 ^ (2 ^ 37 : ℕ) + 1 ∣ 2 ^ m + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by simpa using hm)
  have hq : 701179711390136401921 ∈ P :=
    S2 _ prime_701179711390136401921 (by norm_num) (by simp) (fermat37_factor.trans hF)
  have hp : 43069799 ∈ P :=
    S1 _ prime_43069799 (by norm_num) (by simp) _ hq (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (by simp) 43069799 hp (by norm_num)

theorem unitary_residue37_impossible {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (h37 : padicValNat 2 n % 2 ^ 38 = 2 ^ 37) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  exact fermat37_impossible hP E h37

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hs he hm
  rcases hm with h33 | h34 | h35 | h37
  · exact (hA n hn hs he h33).trans (le_max_left _ _)
  · exact (hB n hn hs he h34).trans ((le_max_left B C).trans (le_max_right A _))
  · exact (hC n hn hs he h35).trans ((le_max_right B C).trans (le_max_right A _))
  · exact (unitary_residue37_impossible hn hs he h37).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H2_R1
