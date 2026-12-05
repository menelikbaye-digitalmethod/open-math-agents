import OMAReductions.R_oeis_a254576_R1

-- Reduction oeis-a254576.R1.H2.R2 of step oeis-a254576.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a254576_R1_H2_R2

open scoped BigOperators

/-- Minimal power of two in the successor of the prime product. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ),
    4 ≤ s.card →
    (∀ q ∈ s, q.Prime ∧ q % 4 = 3) →
    (∏ q ∈ s, q) + 1 = 2 ^ s.card * m →
    Nat.Prime ((∏ q ∈ s, q) + 2) →
    Odd m →
    let d := ∏ q ∈ s, (q - 1) / 2
    d ∣ m → m < 5 * d

/-- Excess powers of two in the successor of the prime product. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ),
    4 ≤ s.card →
    (∀ q ∈ s, q.Prime ∧ Odd q) →
    (∏ q ∈ s, q) + 1 = 2 ^ s.card * m →
    Nat.Prime ((∏ q ∈ s, q) + 2) →
    Even m →
    let d := ∏ q ∈ s, (q - 1) / 2
    Nat.Coprime (∏ q ∈ s, q) d → d ∣ m → m < 4 * d

private theorem squarefree_of_totient_dvd_succ {n : ℕ}
    (h : n.totient ∣ n + 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hsq
  have hpow : q ^ 2 ∣ n := by simpa [pow_two] using hsq
  have hqt : q ∣ (q ^ 2).totient := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp
  have hsucc := hqt.trans ((Nat.totient_dvd_of_dvd hpow).trans h)
  have hn : q ∣ n := (dvd_mul_right q q).trans hsq
  exact hq.not_dvd_one (by simpa using Nat.dvd_sub hsucc hn)

private theorem four_le_card {s : Finset ℕ} (hodd : ∀ q ∈ s, q.Prime ∧ Odd q)
    (hlarge : 4 * (∏ q ∈ s, (q - 1)) ≤ (∏ q ∈ s, q) + 1) : 4 ≤ s.card := by
  have hge : ∀ q ∈ s, 3 ≤ q := by
    intro q hq
    obtain ⟨hp, ho⟩ := hodd q hq
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  have hratio :
      2 ^ s.card * (∏ q ∈ s, q) ≤ 3 ^ s.card * (∏ q ∈ s, (q - 1)) := by
    calc
      _ = ∏ q ∈ s, 2 * q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ q ∈ s, 3 * (q - 1) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => by
          have := hge q hq
          omega)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpow : 2 ^ s.card ≤ ∏ q ∈ s, (q - 1) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (s := s) (f := fun _ => 2) (g := fun q => q - 1)
        (fun _ _ => Nat.zero_le _) (fun q hq => by have := hge q hq; omega))
  by_contra hsmall
  generalize s.card = k at hratio hpow hsmall
  interval_cases k <;> norm_num at hratio hpow <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1.H2 := by
  intro h1 h2 p c hp hc heq
  by_cases hp2 : p = 2
  · subst p
    simp at heq
  let n := p - 2
  have hple := hp.two_le
  have hn1 : n + 1 = p - 1 := by dsimp [n]; omega
  have hn2 : n + 2 = p := by dsimp [n]; omega
  have hneq : n + 1 = n.totient * c := hn1.trans heq
  have hnodd : Odd n := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    rw [Nat.odd_iff]
    dsimp [n]
    omega
  have hsf := squarefree_of_totient_dvd_succ (n := n) ⟨c, hneq⟩
  let s := n.primeFactors
  have hs : (∏ q ∈ s, q) = n := Nat.prod_primeFactors_of_squarefree hsf
  have hodd : ∀ q ∈ s, q.Prime ∧ Odd q := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    refine ⟨hq', hq'.odd_of_ne_two ?_⟩
    rintro rfl
    exact hnodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have ht : n.totient = ∏ q ∈ s, (q - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change n / (∏ q ∈ s, q) * (∏ q ∈ s, (q - 1)) = _
    rw [hs, Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero), one_mul]
  have hcard : 4 ≤ s.card := by
    apply four_le_card hodd
    rw [hs, ← ht, hneq, mul_comm 4]
    exact Nat.mul_le_mul_left _ hc
  let d := ∏ q ∈ s, (q - 1) / 2
  have hsplit : n.totient = 2 ^ s.card * d := by
    rw [ht]
    calc
      _ = ∏ q ∈ s, 2 * ((q - 1) / 2) := by
        apply Finset.prod_congr rfl
        intro q hq
        have := Nat.odd_iff.mp (hodd q hq).2
        omega
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  let m := d * c
  have hdm : d ∣ m := dvd_mul_right d c
  have hm : (∏ q ∈ s, q) + 1 = 2 ^ s.card * m := by
    rw [hs, hneq, hsplit, mul_assoc]
  have hprime : Nat.Prime ((∏ q ∈ s, q) + 2) := by rwa [hs, hn2]
  by_cases hmodd : Odd m
  · have hmod : ∀ q ∈ s, q.Prime ∧ q % 4 = 3 := by
      intro q hq
      obtain ⟨hqp, hqo⟩ := hodd q hq
      refine ⟨hqp, ?_⟩
      have := Nat.odd_iff.mp hqo
      by_contra hqmod
      have hdiv : 2 ∣ (q - 1) / 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have hqd : (q - 1) / 2 ∣ d := Finset.dvd_prod_of_mem _ hq
      exact hmodd.not_two_dvd_nat (hdiv.trans (hqd.trans hdm))
    have hcodd : Odd c := by
      rw [Nat.odd_iff]
      by_contra hmodc
      have hdiv : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
      exact hmodd.not_two_dvd_nat (dvd_mul_of_dvd_right hdiv d)
    have hc5 : 5 ≤ c := by have := Nat.odd_iff.mp hcodd; omega
    have hbound : m < 5 * d := h1 s m hcard hmod hm hprime hmodd hdm
    exact (not_lt_of_ge (mul_comm 5 d ▸ Nat.mul_le_mul_left d hc5)) hbound
  · have hmeven : Even m := Nat.not_odd_iff_even.mp hmodd
    have hcop : Nat.Coprime (∏ q ∈ s, q) d := by
      have hms : m ∣ n + 1 := ⟨2 ^ s.card, by rw [← hs, hm, mul_comm]⟩
      rw [hs]
      have hconsecutive : n.Coprime (n + 1) := by
        rw [Nat.coprime_self_add_right]
        exact Nat.coprime_one_right n
      exact hconsecutive.coprime_dvd_right (hdm.trans hms)
    have hbound : m < 4 * d := h2 s m hcard hodd hm hprime hmeven hcop hdm
    exact (not_lt_of_ge (mul_comm 4 d ▸ Nat.mul_le_mul_left d hc)) hbound

end OMA.R_oeis_a254576_R1_H2_R2
