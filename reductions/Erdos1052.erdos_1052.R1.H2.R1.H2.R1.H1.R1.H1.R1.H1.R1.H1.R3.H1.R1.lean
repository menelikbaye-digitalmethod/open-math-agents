import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1
-- Credit: @survexman
-- The primality certificates are copied from the parent reduction (PR 44141, @Pixelstorm44).
-- The kills 193 | 2^48+1 and 449 | 2^112+1 were pointed out in a desk note by @596050.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 14379237889-1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_primality 2478250459649 (3 : ZMod 2478250459649) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2478250459649-1 = [2^9, 47^1, 241^1, 427327^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^1239125229824 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^52728733184 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^10283196928 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 427327)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^5799424 ≠ 1
    reduce_mod_char
    decide

private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_primality 341114881 (11 : ZMod 341114881) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 341114881-1 = [2^16, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^170557440 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^113704960 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^68222976 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^983040 ≠ 1
    reduce_mod_char
    decide

private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441-1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^491520 ≠ 1
    reduce_mod_char
    decide

private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_primality 730882049 (3 : ZMod 730882049) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 730882049-1 = [2^13, 13^1, 6863^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^365441024 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^56221696 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6863)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^106496 ≠ 1
    reduce_mod_char
    decide

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

-- If p has odd multiplicity in n, every odd divisor of p+1 divides n.
private theorem oddq {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hs : p^2 ∣ n) (ho : Odd (n.factorization p)) (hq : q ∣ p+1) (hc : q.Coprime 2) : q ∣ n := by
  have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
  have h1 : p+1 ∣ p^n.factorization p+1 := by
    simpa using ho.nat_add_dvd_pow_add_pow p 1
  exact hc.dvd_of_dvd_mul_left ((hq.trans h1).trans (comp hn hp hd))

-- An odd q dividing 2^k+1 divides n as soon as v_2(n) is an odd multiple of k.
private theorem twoq {n k q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h48 : 48 ≤ padicValNat 2 n) (he : padicValNat 2 n % (2*k) = k)
    (hq : q ∣ 2^k+1) (hc : q.Coprime 2) : q ∣ n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hcomp := comp hn Nat.prime_two h2
  rw [Nat.factorization_def n Nat.prime_two] at hcomp
  have eqn := Nat.div_add_mod (padicValNat 2 n) (2*k)
  rw [he] at eqn
  have heq : k*(2*(padicValNat 2 n/(2*k))+1) = padicValNat 2 n := by
    calc
      _ = (2*k)*(padicValNat 2 n/(2*k))+k := by ring
      _ = padicValNat 2 n := eqn
  have ho : Odd (2*(padicValNat 2 n/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((2:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hc.dvd_of_dvd_mul_left ((hq.trans hd).trans hcomp)

-- Even branch: a listed repeated prime has even multiplicity; also 3 and 7 do not divide v_2(n).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n ∧ Even (n.factorization p)) →
    padicValNat 2 n ≤ A

-- Odd branch: 341114881 is repeated with odd multiplicity, which forces 170557441 = (341114881+1)/2 into n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    341114881^2 ∣ n → Odd (n.factorization 341114881) → 170557441 ∣ n →
    padicValNat 2 n ≤ A

private theorem m3 {a : ℕ} (h : a % 32 = 16) (hd : 3 ∣ a) : a % (2*48) = 48 := by omega

private theorem m7 {a : ℕ} (h : a % 32 = 16) (hd : 7 ∣ a) : a % (2*112) = 112 := by omega

private theorem d193 : 193 ∣ 2^48+1 := by norm_num

private theorem d449 : 449 ∣ 2^112+1 := by norm_num

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF high hcard hex
  have n3 : ¬ 3 ∣ padicValNat 2 n := by
    intro hd
    have hq : 193 ∣ n := twoq (k := 48) hn h48 (m3 h32 hd) d193 (by norm_num)
    exact absurd (hlist 193 (by norm_num) hq (by norm_num)) (by norm_num)
  have n7 : ¬ 7 ∣ padicValNat 2 n := by
    intro hd
    have hq : 449 ∣ n := twoq (k := 112) hn h48 (m7 h32 hd) d449 (by norm_num)
    exact absurd (hlist 449 (by norm_num) hq (by norm_num)) (by norm_num)
  have evS : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hN S (Finset.Subset.refl S) (fun z hz => ⟨((hS z).mp hz).1, hl z hz⟩) hw).2
  have fin : ∀ p : ℕ, p.Prime → p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ) → p^2 ∣ n → Even (n.factorization p) →
      padicValNat 2 n ≤ max A B := fun p _ hm hs ev =>
    (hA n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF high hcard n3 n7 ⟨p,hm,hs,ev⟩).trans (le_max_left _ _)
  obtain ⟨p,hm,hs⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fin _ (by norm_num : Nat.Prime 4365089) (by simp) hs (evS _ ((hS _).mpr ⟨(by norm_num : Nat.Prime 4365089), by norm_num, hs⟩) (by norm_num))
  · by_cases ev : Even (n.factorization 14379237889)
    · exact fin _ (prime_14379237889) (by simp) hs ev
    · exfalso
      have hq : 83 ∣ n := oddq hn (prime_14379237889) hs (Nat.not_even_iff_odd.mp ev) (by norm_num) (by norm_num)
      exact absurd (hlist 83 (by norm_num) hq (by norm_num)) (by norm_num)
  · exact fin _ (prime_2478250459649) (by simp) hs (evS _ ((hS _).mpr ⟨prime_2478250459649, by norm_num, hs⟩) (by norm_num))
  · by_cases ev : Even (n.factorization 70657)
    · exact fin _ (by norm_num : Nat.Prime 70657) (by simp) hs ev
    · exfalso
      have hq : 103 ∣ n := oddq hn (by norm_num : Nat.Prime 70657) hs (Nat.not_even_iff_odd.mp ev) (by norm_num) (by norm_num)
      exact absurd (hlist 103 (by norm_num) hq (by norm_num)) (by norm_num)
  · by_cases ev : Even (n.factorization 341114881)
    · exact fin _ prime_341114881 (by simp) hs ev
    · have ho := Nat.not_even_iff_odd.mp ev
      exact (hB n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF high hcard n3 n7 hs ho
        (oddq hn prime_341114881 hs ho (by norm_num) (by norm_num))).trans (le_max_right _ _)
  · by_cases ev : Even (n.factorization 170557441)
    · exact fin _ (prime_170557441) (by simp) hs ev
    · exfalso
      have hq : 11 ∣ n := oddq hn (prime_170557441) hs (Nat.not_even_iff_odd.mp ev) (by norm_num) (by norm_num)
      exact absurd (hlist 11 (by norm_num) hq (by norm_num)) (by norm_num)
  · exact fin _ (prime_730882049) (by simp) hs (evS _ ((hS _).mpr ⟨prime_730882049, by norm_num, hs⟩) (by norm_num))
  · exact fin _ (by norm_num : Nat.Prime 4513793) (by simp) hs (evS _ ((hS _).mpr ⟨(by norm_num : Nat.Prime 4513793), by norm_num, hs⟩) (by norm_num))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1
