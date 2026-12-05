import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2
import Mathlib

/-!
Lucas-coprimality cancellation and prime/composite structural split for
Erdos1052.erdos_1052.R2.H2.R4.H1.R2.H2:

1. Prove Lucas divisibility inline: for every k >= 2 and every prime factor q | F_k = 2^(2^k) + 1,
   2^(k + 2) | q - 1.
2. Discarding the finitely many indices k < max 5 A forces every prime factor q | F_k to satisfy
   q > A, hence Nat.Coprime F_k A and Nat.Coprime F_k (2^(2^k)). From
     B * F_k * sigma(s) = A * 2^(2^k) * s
   we deduce unconditionally that F_k | s, Squarefree F_k, and s = F_k * m with Odd m,
   Squarefree m, and Nat.Coprime F_k m.
3. Factoring sigma(s) = (prod_{q | F_k} (q + 1)) * sigma(m) and cancelling F_k from both sides
   eliminates F_k from the RHS:
     B * (prod_{q | F_k} (q + 1)) * sigma(m) = A * 2^(2^k) * m,
   yielding odd-prime shifted-divisor budgets across B, F_k, and m.
4. Splitting on primality of F_k gives:
   - H1 (F_k prime): cancels a further factor of 2 via F_k + 1 = 2 * (2^(2^k - 1) + 1),
     giving B * (2^(2^k - 1) + 1) * sigma(m) = A * 2^(2^k - 1) * m, odd-prime valuation
     budgets, and Even k -> 1 + B.factorization 3 <= A.factorization 3 via 9 | 2^(2^k - 1) + 1;
   - H2 (F_k composite): squarefree composite F_k with >= 2 prime factors, Lucas congruences
     2^(k + 2) | q - 1 and half-successor structure, odd count of q % 3 = 2 factors, and the
     cancelled divisor-sum equation with odd-prime budgets.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2_H2_R2

/-- Prime Fermat case (k >= 5): cancelling F_k and a factor of 2 from F_k + 1 = 2 * (2^(2^k - 1) + 1)
reduces the divisor-sum equation to the coprime odd squarefree cofactor m, with odd-prime
budgets and the even-k 3-adic obstruction 1 + B.factorization 3 <= A.factorization 3. -/
def H1 : Prop :=
  ∀ A B : ℕ, 0 < A → 0 < B →
    {k : ℕ | 5 ≤ k ∧
      let x := 2 ^ (2 ^ k : ℕ) + 1
      let y := 2 ^ (2 ^ k - 1 : ℕ) + 1
      Nat.Prime x ∧ (Even k → 1 + B.factorization 3 ≤ A.factorization 3) ∧
      ∃ m : ℕ, Odd m ∧ Squarefree m ∧ Nat.Coprime x m ∧
        B * y * (∑ j ∈ m.divisors, j) = A * 2 ^ (2 ^ k - 1 : ℕ) * m ∧
        ∀ r, Nat.Prime r → r ≠ 2 →
          B.factorization r + y.factorization r +
            (m.primeFactors.filter fun p => r ∣ p + 1).card ≤ 1 + A.factorization r}.Finite

/-- Composite Fermat case (k >= 5): squarefree composite F_k with Lucas congruences
2^(k + 2) | q - 1, odd parity of 2-mod-3 prime factors, coprime odd squarefree cofactor m,
cancelled divisor-sum equation, and odd-prime shifted-divisor budgets. -/
def H2 : Prop :=
  ∀ A B : ℕ, 0 < A → 0 < B →
    {k : ℕ | 5 ≤ k ∧
      let x := 2 ^ (2 ^ k : ℕ) + 1
      Squarefree x ∧ 2 ≤ x.primeFactors.card ∧
      (∀ q ∈ x.primeFactors, 2 ^ (k + 2) ∣ q - 1 ∧
        Odd ((q + 1) / 2) ∧ 2 ^ (k + 1) ∣ (q + 1) / 2 - 1) ∧
      Odd (x.primeFactors.filter fun q => q % 3 = 2).card ∧
      ∃ m : ℕ, Odd m ∧ Squarefree m ∧ Nat.Coprime x m ∧
        B * (∏ q ∈ x.primeFactors, (q + 1)) * (∑ j ∈ m.divisors, j) =
          A * 2 ^ (2 ^ k : ℕ) * m ∧
        ∀ r, Nat.Prime r → r ≠ 2 →
          B.factorization r + (∑ q ∈ x.primeFactors, (q + 1).factorization r) +
            (m.primeFactors.filter fun p => r ∣ p + 1).card ≤ 1 + A.factorization r}.Finite

theorem lucas_fermat_factor {k q : ℕ} (hk : 2 ≤ k)
    (hq : q ∈ (2 ^ (2 ^ k : ℕ) + 1).primeFactors) :
    2 ^ (k + 2) ∣ q - 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ 2 ^ (2 ^ k : ℕ) + 1 := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ (2 ^ k : ℕ) := dvd_pow_self 2 (by positivity)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hqdvd
    omega
  have : Fact q.Prime := ⟨hqp⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hqd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hqd2)
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne0 this
  have h2pow_neg : (2 : ZMod q) ^ (2 ^ k : ℕ) = -1 := by
    have h0 : ((2 ^ (2 ^ k : ℕ) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
    push_cast at h0
    linear_combination h0
  have h2pow_one : (2 : ZMod q) ^ (2 ^ (k + 1) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, h2pow_neg]
    norm_num
  have hord2 : orderOf (2 : ZMod q) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (h2pow_neg ▸ hneg_ne) h2pow_one
  have hdvd1 : 2 ^ (k + 1) ∣ q - 1 := by
    rw [← hord2]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
  have h8 : 8 ∣ q - 1 :=
    (show 8 ∣ 2 ^ (k + 1) from by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact Nat.pow_dvd_pow 2 (by omega)).trans hdvd1
  have hqmod8 : q % 8 = 1 := by
    have hqgt : 1 < q := hqp.one_lt
    omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hqmod8)
  have hs2 : s ^ 2 = 2 := by rw [sq, ← hs]
  have hsne0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs2
    exact h2ne0 hs2.symm
  have hspow_neg : s ^ (2 ^ (k + 1) : ℕ) = -1 := by
    rw [pow_succ', pow_mul, hs2, h2pow_neg]
  have hspow_one : s ^ (2 ^ (k + 2) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, hspow_neg]
    norm_num
  have hords : orderOf s = 2 ^ (k + 2) :=
    orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (hspow_neg ▸ hneg_ne) hspow_one
  rw [← hords]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hsne0)

theorem sum_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∑ j ∈ (a * b).divisors, j) = (∑ j ∈ a.divisors, j) * (∑ j ∈ b.divisors, j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Nat.mem_divisors.mp hp1 with ⟨hd1, ha0⟩
    rcases Nat.mem_divisors.mp hp2 with ⟨hd2, hb0⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hd1 hd2, mul_ne_zero ha0 hb0⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
    have hd1a : p1.1 ∣ a := (Nat.mem_divisors.mp h1a).1
    have hd1b : p1.2 ∣ b := (Nat.mem_divisors.mp h1b).1
    have hd2a : p2.1 ∣ a := (Nat.mem_divisors.mp h2a).1
    have hd2b : p2.2 ∣ b := (Nat.mem_divisors.mp h2b).1
    have hcop12 : Nat.Coprime p1.1 p2.2 := hcop.coprime_dvd_left hd1a |>.coprime_dvd_right hd2b
    have hcop21 : Nat.Coprime p2.1 p1.2 := hcop.coprime_dvd_left hd2a |>.coprime_dvd_right hd1b
    have h12 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have h21 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have hf1 : p1.1 = p2.1 := Nat.dvd_antisymm h12 h21
    have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hd1a (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h1a).2)
    have hf2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hf1 ▸ heq)
    exact Prod.ext hf1 hf2
  · intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdab, hab0⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    refine ⟨(Nat.gcd d a, Nat.gcd d b),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
    rw [← hcop.gcd_mul d, Nat.gcd_eq_left hdab]

theorem sum_divisors_eq_prod_succ_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    (∑ j ∈ n.divisors, j) = ∏ p ∈ n.primeFactors, (p + 1) := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hall : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  conv_lhs => rw [← hprod]
  generalize n.primeFactors = S at hall ⊢
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hap : a.Prime := hall a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hall p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => has (h ▸ hp)
      exact (Nat.coprime_primes hap (hs p hp)).mpr hne
    rw [Finset.prod_insert has, sum_divisors_mul_of_coprime hcop, ih hs, Finset.prod_insert has]
    congr 1
    rw [hap.divisors, Finset.sum_pair hap.ne_one.symm, add_comm]

theorem fermat_mod_three {k : ℕ} (hk : 1 ≤ k) : (2 ^ (2 ^ k : ℕ) + 1) % 3 = 2 := by
  have heven : Even (2 ^ k : ℕ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨2 ^ m, by rw [pow_succ, mul_two]⟩
  obtain ⟨t, ht⟩ := heven
  have hpow : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  rw [ht, ← two_mul, Nat.add_mod, hpow t]

theorem odd_filter_mod_three_of_squarefree {x : ℕ} (hsq : Squarefree x)
    (hx3 : x % 3 = 2) :
    Odd (x.primeFactors.filter fun q => q % 3 = 2).card := by
  have hprod : ∏ q ∈ x.primeFactors, q = x := Nat.prod_primeFactors_of_squarefree hsq
  have hmod : ∀ S : Finset ℕ, (∀ q ∈ S, q % 3 = 1 ∨ q % 3 = 2) →
      (∏ q ∈ S, q) % 3 = if Even (S.filter fun q => q % 3 = 2).card then 1 else 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hall
      have hs : ∀ q ∈ s, q % 3 = 1 ∨ q % 3 = 2 :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have ha := hall a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert has, Nat.mul_mod, ih hs]
      rcases ha with ha1 | ha2
      · have hfilt : (insert a s).filter (fun q => q % 3 = 2) =
            s.filter (fun q => q % 3 = 2) := by
          rw [Finset.filter_insert, if_neg (by omega)]
        rw [hfilt, ha1]
        split_ifs <;> decide
      · have hfilt : (insert a s).filter (fun q => q % 3 = 2) =
            insert a (s.filter (fun q => q % 3 = 2)) := by
          rw [Finset.filter_insert, if_pos ha2]
        have ha_not : a ∉ s.filter (fun q => q % 3 = 2) := fun h =>
          has (Finset.mem_filter.mp h).1
        rw [hfilt, Finset.card_insert_of_notMem ha_not, ha2]
        by_cases he : Even (s.filter fun q => q % 3 = 2).card
        · have hne : ¬ Even ((s.filter fun q => q % 3 = 2).card + 1) := by
            rw [Nat.even_add_one]
            exact not_not.mpr he
          rw [if_pos he, if_neg hne]
        · have he1 : Even ((s.filter fun q => q % 3 = 2).card + 1) := by
            rw [Nat.even_add_one]
            exact he
          rw [if_neg he, if_pos he1]
  have hall : ∀ q ∈ x.primeFactors, q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq
    have hq3 : q ≠ 3 := by
      rintro rfl
      have h3x : 3 ∣ x := Nat.dvd_of_mem_primeFactors hq
      omega
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hndvd : ¬ 3 ∣ q := fun hd =>
      hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqp).mp hd).symm
    omega
  have hres := hmod x.primeFactors hall
  rw [hprod, hx3] at hres
  by_contra hnot
  have hev : Even (x.primeFactors.filter fun q => q % 3 = 2).card :=
    Nat.not_odd_iff_even.mp hnot
  rw [if_pos hev] at hres
  omega

theorem nine_dvd_half_fermat_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    9 ∣ 2 ^ (2 ^ k - 1 : ℕ) + 1 := by
  obtain ⟨m, hm⟩ := heven
  have hpow3 : 3 ∣ 2 ^ k - 1 := by
    have h4 : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have hmod : 2 ^ k % 3 = 1 := by rw [hm, ← two_mul]; exact h4 m
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  obtain ⟨t, ht⟩ := hpow3
  have hodd_exp : Odd (2 ^ k - 1) := by
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    obtain ⟨u, hu⟩ := h2
    have hu1 : 1 ≤ u := by
      have : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨u - 1, by omega⟩
  have ht_odd : Odd t := by
    rw [ht] at hodd_exp
    exact (Nat.odd_mul.mp hodd_exp).2
  rw [ht, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
  simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow 8 1

theorem two_le_card_of_squarefree_not_prime {x : ℕ} (hsq : Squarefree x)
    (hnp : ¬ x.Prime) (hx2 : 2 ≤ x) : 2 ≤ x.primeFactors.card := by
  by_contra hlt
  have hle1 : x.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hemp : x.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ x.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2.H2 := by
  intro hH1 hH2 A B hA hB
  let M := max 5 A
  refine (((hH1 A B hA hB).union (hH2 A B hA hB)).union (Set.finite_lt_nat M)).subset ?_
  intro k hk
  by_cases hkm : k < M
  · exact Or.inr hkm
  · left
    have hk5 : 5 ≤ k := le_trans (le_max_left 5 A) (not_lt.mp hkm)
    have hkA : A ≤ k := le_trans (le_max_right 5 A) (not_lt.mp hkm)
    rcases hk with ⟨s, hs_odd, hs_sq, heq⟩
    set x := 2 ^ (2 ^ k : ℕ) + 1
    have hx_odd : Odd x := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      refine ⟨2 ^ (2 ^ k - 1 : ℕ), ?_⟩
      have hpow : 2 ^ (2 ^ k : ℕ) = 2 * 2 ^ (2 ^ k - 1 : ℕ) := by
        conv_lhs => rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 by omega, pow_succ']
      dsimp only [x]
      omega
    have hx_ne0 : x ≠ 0 := by positivity
    have hx2 : 2 ≤ x := by
      have : 1 ≤ 2 ^ (2 ^ k : ℕ) := Nat.one_le_two_pow
      dsimp only [x]
      omega
    have hcop_xA : Nat.Coprime x A := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      let q := (Nat.gcd x A).minFac
      have hqp : q.Prime := Nat.minFac_prime hg
      have hqx : q ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left x A)
      have hqA : q ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right x A)
      have hq_mem : q ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqx, hx_ne0⟩
      have hluc := lucas_fermat_factor (by omega) hq_mem
      have hqgt : 1 < q := hqp.one_lt
      have hpow_le : 2 ^ (k + 2) ≤ q - 1 := Nat.le_of_dvd (by omega) hluc
      have hlt : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
      have hq_le_A : q ≤ A := Nat.le_of_dvd hA hqA
      omega
    have hcop_x2 : Nat.Coprime x (2 ^ (2 ^ k : ℕ)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hx_odd.not_two_dvd_nat).symm.pow_right _
    have hx_dvd_s : x ∣ s := by
      have hdvd_rhs : x ∣ (A * 2 ^ (2 ^ k : ℕ)) * s := by
        refine ⟨B * ∑ j ∈ s.divisors, j, ?_⟩
        linarith
      exact (hcop_xA.mul_right hcop_x2).dvd_of_dvd_mul_left hdvd_rhs
    have hx_sq : Squarefree x := hs_sq.squarefree_of_dvd hx_dvd_s
    set m := s / x
    have hxm : x * m = s := Nat.mul_div_cancel' hx_dvd_s
    have hm_odd : Odd m := (Nat.odd_mul.mp (hxm ▸ hs_odd)).2
    have hm_sq : Squarefree m := hs_sq.squarefree_of_dvd ⟨x, by rw [mul_comm, hxm]⟩
    have hm_ne0 : m ≠ 0 := by obtain ⟨t, ht⟩ := hm_odd; omega
    have hcop_xm : Nat.Coprime x m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      let q := (Nat.gcd x m).minFac
      have hqp : q.Prime := Nat.minFac_prime hg
      have hqx : q ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left x m)
      have hqm : q ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right x m)
      have hq2s : q * q ∣ s := hxm ▸ mul_dvd_mul hqx hqm
      exact hqp.ne_one (Nat.isUnit_iff.mp (hs_sq q hq2s))
    have hcancel : B * (∏ q ∈ x.primeFactors, (q + 1)) * (∑ j ∈ m.divisors, j) =
        A * 2 ^ (2 ^ k : ℕ) * m := by
      have hsig : (∑ j ∈ s.divisors, j) =
          (∏ q ∈ x.primeFactors, (q + 1)) * (∑ j ∈ m.divisors, j) := by
        rw [← hxm, sum_divisors_mul_of_coprime hcop_xm, sum_divisors_eq_prod_succ_of_squarefree hx_sq]
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx_ne0)
      calc
        x * (B * (∏ q ∈ x.primeFactors, (q + 1)) * (∑ j ∈ m.divisors, j))
            = B * x * ((∏ q ∈ x.primeFactors, (q + 1)) * (∑ j ∈ m.divisors, j)) := by ring
        _ = B * x * (∑ j ∈ s.divisors, j) := by rw [← hsig]
        _ = A * 2 ^ (2 ^ k : ℕ) * s := heq
        _ = x * (A * 2 ^ (2 ^ k : ℕ) * m) := by rw [← hxm]; ring
    have hsig_m_eq : (∑ j ∈ m.divisors, j) = ∏ p ∈ m.primeFactors, (p + 1) :=
      sum_divisors_eq_prod_succ_of_squarefree hm_sq
    have hsig_m_nz : (∑ j ∈ m.divisors, j) ≠ 0 := by
      rw [hsig_m_eq]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => by omega
    have hprod_x_nz : (∏ q ∈ x.primeFactors, (q + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q _ => by omega
    have hvr : ∀ r, Nat.Prime r → r ≠ 2 →
        B.factorization r + (∑ q ∈ x.primeFactors, (q + 1).factorization r) +
          (m.primeFactors.filter fun p => r ∣ p + 1).card ≤ 1 + A.factorization r := by
      intro r hrp hr2
      have hfac := congrArg (fun n : ℕ => n.factorization r) hcancel
      rw [Nat.factorization_mul (mul_ne_zero hB.ne' hprod_x_nz) hsig_m_nz, Finsupp.add_apply,
        Nat.factorization_mul hB.ne' hprod_x_nz, Finsupp.add_apply,
        Nat.factorization_mul (mul_ne_zero hA.ne' (by positivity)) hm_ne0, Finsupp.add_apply,
        Nat.factorization_mul hA.ne' (by positivity), Finsupp.add_apply,
        Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply] at hfac
      have h2r : (2 : ℕ).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
      have h2kr : (2 ^ (2 ^ k : ℕ)).factorization r = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h2r, mul_zero]
      have hm_le : m.factorization r ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm_ne0).mp hm_sq r
      have hcard_le : (m.primeFactors.filter fun p => r ∣ p + 1).card ≤
          (∑ j ∈ m.divisors, j).factorization r := by
        rw [hsig_m_eq, Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
        calc
          (m.primeFactors.filter fun p => r ∣ p + 1).card
              = ∑ _p ∈ m.primeFactors.filter (fun p => r ∣ p + 1), 1 := by simp
          _ ≤ ∑ p ∈ m.primeFactors.filter (fun p => r ∣ p + 1), (p + 1).factorization r := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact Nat.Prime.factorization_pos_of_dvd hrp (by omega) (Finset.mem_filter.mp hp).2
          _ ≤ ∑ p ∈ m.primeFactors, (p + 1).factorization r :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      rw [h2kr, add_zero] at hfac
      omega
    by_cases hxp : Nat.Prime x
    · left
      set y := 2 ^ (2 ^ k - 1 : ℕ) + 1
      have hpow_split : 2 ^ (2 ^ k : ℕ) = 2 * 2 ^ (2 ^ k - 1 : ℕ) := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        conv_lhs => rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 by omega, pow_succ']
      have hx1_eq : x + 1 = 2 * y := by dsimp only [x, y]; omega
      have hprod_eq : ∏ q ∈ x.primeFactors, (q + 1) = 2 * y := by
        rw [Nat.Prime.primeFactors hxp, Finset.prod_singleton, hx1_eq]
      have hcancel_p : B * y * (∑ j ∈ m.divisors, j) = A * 2 ^ (2 ^ k - 1 : ℕ) * m := by
        rw [hprod_eq, hpow_split] at hcancel
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        linarith
      have hvr_p : ∀ r, Nat.Prime r → r ≠ 2 →
          B.factorization r + y.factorization r +
            (m.primeFactors.filter fun p => r ∣ p + 1).card ≤ 1 + A.factorization r := by
        intro r hrp hr2
        have h := hvr r hrp hr2
        rw [Nat.Prime.primeFactors hxp, Finset.sum_singleton, hx1_eq,
          Nat.factorization_mul two_ne_zero (by positivity), Finsupp.add_apply] at h
        have h2r : (2 : ℕ).factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
        rw [h2r, zero_add] at h
        exact h
      have heven_obs : Even k → 1 + B.factorization 3 ≤ A.factorization 3 := by
        intro hev
        have h9 : 9 ∣ y := nine_dvd_half_fermat_of_even (by omega) hev
        have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
        rw [h9eq] at h9
        have hv3y : 2 ≤ y.factorization 3 :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (by positivity)).mp h9
        have h3 := hvr_p 3 (by decide) (by decide)
        omega
      exact ⟨hk5, hxp, heven_obs, m, hm_odd, hm_sq, hcop_xm, hcancel_p, hvr_p⟩
    · right
      have hcard2 : 2 ≤ x.primeFactors.card :=
        two_le_card_of_squarefree_not_prime hx_sq hxp hx2
      have hq_props : ∀ q ∈ x.primeFactors, 2 ^ (k + 2) ∣ q - 1 ∧
          Odd ((q + 1) / 2) ∧ 2 ^ (k + 1) ∣ (q + 1) / 2 - 1 := by
        intro q hq
        have hluc := lucas_fermat_factor (by omega) hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqgt : 1 < q := hqp.one_lt
        obtain ⟨u, hu⟩ := hluc
        have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
        have hu2 : q - 1 = 2 * (2 ^ (k + 1) * u) := by rw [hu, hpow2, mul_assoc]
        have hhalf_eq : (q + 1) / 2 = 1 + 2 ^ (k + 1) * u := by omega
        have hhalf_odd : Odd ((q + 1) / 2) := by
          have h2d : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
          obtain ⟨t, ht⟩ := h2d
          exact ⟨t * u, by rw [hhalf_eq, ht]; ring⟩
        exact ⟨⟨u, hu⟩, hhalf_odd, ⟨u, by omega⟩⟩
      exact ⟨hk5, hx_sq, hcard2, hq_props,
        odd_filter_mod_three_of_squarefree hx_sq (fermat_mod_three (by omega)),
        m, hm_odd, hm_sq, hcop_xm, hcancel, hvr⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2_H2_R2
