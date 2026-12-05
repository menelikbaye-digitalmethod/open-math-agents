import OMAStatements.S_oeis_a346485
import Mathlib

namespace OMA.P_oeis_a346485
open OMA.S_oeis_a346485

def C (m : ℕ) : ℕ := if Squarefree m then Nat.totient m else 0
def F (n : ℕ) : ℕ := ∑ q ∈ n.primeFactors, C (n / q ^ n.factorization q)
def G (n : ℕ) : ℕ := ∑ q ∈ n.primeFactors, n.factorization q * rad (n / q ^ n.factorization q)

lemma primeFactors_ordCompl (n q : ℕ) :
    (n / q ^ n.factorization q).primeFactors = n.primeFactors.erase q := by
  rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
    Nat.support_factorization]

lemma rad_eq (n q : ℕ) (hq : q ∈ n.primeFactors) :
    rad n = q * rad (n / q ^ n.factorization q) := by
  unfold rad
  rw [primeFactors_ordCompl, Finset.mul_prod_erase _ (fun p => p) hq]

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma deriv_eq (n : ℕ) : S_oeis_a346485.deriv n = a003557 n * G n := by
  unfold S_oeis_a346485.deriv G a003557
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨k, hk⟩ := rad_dvd n
  have hq0 : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
  have hr : 0 < rad n := by
    unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : n / rad n = k := Nat.div_eq_of_eq_mul_left hr (by rw [mul_comm]; exact hk)
  have h2 : n / q = rad (n / q ^ n.factorization q) * k := by
    apply Nat.div_eq_of_eq_mul_left hq0
    have := rad_eq n q hq
    calc n = rad n * k := hk
      _ = _ := by rw [this]; ring
  rw [h1, h2]
  ring

lemma a342001_eq (n : ℕ) (hn : n ≠ 0) : a342001 n = (G n : ℚ) := by
  unfold a342001
  have hk : a003557 n ≠ 0 := by
    unfold a003557
    intro h
    rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · unfold rad at h
      exact (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne' h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd n)) (by omega)
  rw [deriv_eq]
  push_cast
  field_simp

lemma squarefree_rad (m : ℕ) : Squarefree (rad m) := by
  unfold rad
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hpr
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hr)).mpr hpr)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree

lemma sum_C (m : ℕ) (hm : m ≠ 0) : ∑ d ∈ m.divisors, C d = rad m := by
  have hr : rad m ≠ 0 := by
    unfold rad; exact (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  unfold C
  rw [← Finset.sum_filter]
  have : m.divisors.filter Squarefree = (rad m).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hs⟩
      refine ⟨?_, hr⟩
      rw [← Nat.prod_primeFactors_of_squarefree hs]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hm)
    · rintro ⟨hd, -⟩
      exact ⟨⟨hd.trans (rad_dvd m), hm⟩, (squarefree_rad m).squarefree_of_dvd hd⟩
  rw [this, Nat.sum_totient]


lemma inner_sum (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) :
    ∑ d ∈ n.divisors with q ∣ d, C (d / q ^ d.factorization q) =
      n.factorization q * ∑ d ∈ (n / q ^ n.factorization q).divisors, C d := by
  set e := n.factorization q with he
  set m := n / q ^ e with hm
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos q hn).ne'
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  have hnm : q ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hR : (e : ℕ) * ∑ d ∈ m.divisors, C d = ∑ x ∈ Finset.Icc 1 e ×ˢ m.divisors, C x.2 := by
    simp [Finset.sum_product, Finset.sum_const, Nat.card_Icc]
  rw [hR]
  refine Finset.sum_nbij' (fun d => (d.factorization q, d / q ^ d.factorization q))
    (fun x => q ^ x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hqd⟩ := hd
    have hd0 : d ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdn))
    simp only [Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨⟨hq.factorization_pos_of_dvd hd0 hqd, ?_⟩, ?_, hm0⟩
    · exact (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn q
    · exact Nat.ordCompl_dvd_ordCompl_of_dvd hdn q
  · rintro ⟨j, d'⟩ hx
    simp only [Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨⟨hj1, hje⟩, hd', -⟩ := hx
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hn⟩, ?_⟩
    · rw [← hnm]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow q hje) hd'
    · exact Dvd.dvd.mul_right (dvd_pow_self q (by omega)) _
  · intro d hd
    exact Nat.ordProj_mul_ordCompl_eq_self d q
  · rintro ⟨j, d'⟩ hx
    simp only [Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨⟨hj1, hje⟩, hd', -⟩ := hx
    have hd'0 : d' ≠ 0 := fun h => hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hd'))
    have hqd' : ¬ q ∣ d' := fun h => hqm (h.trans hd')
    have hf : (q ^ j * d').factorization q = j := by
      rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hd'0, Finsupp.add_apply,
        hq.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hqd', add_zero]
    simp only [hf]
    rw [Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
  · intro d hd
    rfl

lemma sum_F (n : ℕ) (hn : n ≠ 0) : ∑ d ∈ n.divisors, F d = G n := by
  unfold F G
  rw [Finset.sum_comm' (t' := n.primeFactors) (s' := fun q => n.divisors.filter (q ∣ ·))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [inner_sum n q hn hqp, sum_C _ (Nat.ordCompl_pos q hn).ne']
  · intro d q
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hdn, -⟩, hq, hqd, hd0⟩
      exact ⟨⟨⟨hdn, hn⟩, hqd⟩, hq, hqd.trans hdn, hn⟩
    · rintro ⟨⟨⟨hdn, -⟩, hqd⟩, hq, -, -⟩
      exact ⟨⟨hdn, hn⟩, hq, hqd, fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdn))⟩

lemma a_eq (n : ℕ) (hn : 0 < n) : a n = (F n : ℚ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k => (F k : ℚ)) (g := a342001)).mp (by
      intro k hk
      rw [a342001_eq k hk.ne', ← sum_F k hk.ne']
      push_cast
      rfl) n hn
  rw [← key]
  unfold a
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℚ) * a342001 y)]


lemma C_eq_zero (m : ℕ) (hm : m ≠ 0) : C m = 0 ↔ ¬ Squarefree m := by
  unfold C
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    exact (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)).ne'
  · simp [h]

lemma F_eq_zero (n : ℕ) (hn : n ≠ 0) :
    F n = 0 ↔ ∀ q ∈ n.primeFactors, ¬ Squarefree (n / q ^ n.factorization q) := by
  unfold F
  rw [Finset.sum_eq_zero_iff]
  refine forall₂_congr fun q hq => ?_
  exact C_eq_zero _ (Nat.ordCompl_pos q hn).ne'

lemma not_sqf (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) :
    ¬ Squarefree (n / q ^ n.factorization q) ↔ ∃ p, p.Prime ∧ p ≠ q ∧ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  constructor
  · rintro ⟨x, hx, hxx⟩
    have hxp : x.Prime := hx
    refine ⟨x, hxp, ?_, ?_⟩
    · rintro rfl
      exact Nat.not_dvd_ordCompl hq hn ((Dvd.intro x rfl).trans hxx)
    · rw [pow_two]
      exact hxx.trans (Nat.ordCompl_dvd n q)
  · rintro ⟨p, hp, hpq, hpn⟩
    refine ⟨p, hp, ?_⟩
    rw [← pow_two]
    apply Nat.dvd_ordCompl_of_dvd_not_dvd hpn
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    exact hpq this.symm

lemma zero_iff (n : ℕ) (hn : 2 ≤ n) : F n = 0 ↔ n ∈ A036785 := by
  have hn0 : n ≠ 0 := by omega
  rw [F_eq_zero n hn0]
  simp only [A036785, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq0 : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmf, Nat.minFac_dvd n, hn0⟩
    obtain ⟨p, hp, -, hpn⟩ := (not_sqf n _ hn0 hmf).mp (h _ hq0)
    have hpf : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans hpn, hn0⟩
    obtain ⟨r, hr, hrp, hrn⟩ := (not_sqf n _ hn0 hp).mp (h _ hpf)
    exact ⟨by omega, p, r, hp, hr, hrp.symm, hpn, hrn⟩
  · rintro ⟨-, p, r, hp, hr, hpr, hpn, hrn⟩ q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [not_sqf n q hn0 hqp]
    by_cases hpq : p = q
    · subst hpq
      exact ⟨r, hr, fun h => hpr h.symm, hrn⟩
    · exact ⟨p, hp, hpq, hpn⟩

theorem main' :
    (a 1 = 0 ∧ ∀ n : ℕ, 2 ≤ n → (a n = 0 ↔ n ∈ A036785)) ∧ ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := by
  refine ⟨⟨?_, fun n hn => ?_⟩, fun n hn => ?_⟩
  · rw [a_eq 1 one_pos]
    simp [F]
  · rw [a_eq n (by omega), Nat.cast_eq_zero]
    exact zero_iff n hn
  · rw [a_eq n (by omega)]
    exact Nat.cast_nonneg _

end OMA.P_oeis_a346485

theorem OMA.solution : type_of% @OMA.S_oeis_a346485.main := OMA.P_oeis_a346485.main'
