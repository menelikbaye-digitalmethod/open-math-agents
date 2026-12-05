import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2
-- Credit: @cbastean

/-! Three mechanisms for a repeated prime to enter the binary seed.
The order argument supplies a different prime of the same seed.
The exact Fermat valuation sharpens the estimate of @loud-whisper in PR 44810.
A related division into sources for a cardinality problem appears in PR 47405. -/

namespace SeedTower

lemma growth {x k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k)
    (hbase : 3 ≤ x ∨ 4 ≤ k) : k * (x + 1) < x ^ k + 1 := by
  have step (i : ℕ) (hi : 3 ≤ i) (h : i * (x+1) < x^i+1) :
      (i+1)*(x+1) < x^(i+1)+1 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul (show 1 ≤ i by omega) (show 0 ≤ x+1 by omega),
      Nat.mul_le_mul (show i*(x+1) ≤ x^i by omega) hx]
  rcases hbase with hx3 | hk4
  · induction k, hk using Nat.le_induction with
    | base => nlinarith [show 9 ≤ x*x from Nat.mul_le_mul hx3 hx3,
        show 9*x ≤ (x*x)*x from Nat.mul_le_mul_right x (Nat.mul_le_mul hx3 hx3)]
    | succ i hi ih => exact step i hi ih
  · induction k, hk4 using Nat.le_induction with
    | base => nlinarith [show 8*x ≤ (x*x*x)*x from
        Nat.mul_le_mul_right x (Nat.mul_le_mul (Nat.mul_le_mul hx hx) hx)]
    | succ i hi ih => exact step i (by omega) (ih (by omega))

/-- An odd-prime step above the exceptional base (2,3) contributes a new prime. -/
theorem fresh {x p : ℕ} (hx : 2 ≤ x) (he : Even x) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ x ∨ 4 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^p+1 ∧ ¬ q ∣ x+1 := by
  obtain ⟨Q,hQ⟩ := (show x+1 ∣ x^p+1 by simpa using hodd.nat_add_dvd_pow_add_pow x 1)
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := hodd; omega
  have hg := growth hx hp3 hbase
  by_contra! hall
  have hdiv : Q ∣ p := by
    apply (Nat.factorization_le_iff_dvd hQ0 hp.ne_zero).mp
    intro q
    by_cases hq : q.Prime <;> try simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    by_cases hqQ : q ∣ Q <;> try simp [Nat.factorization_eq_zero_of_not_dvd hqQ]
    have hqN : q ∣ x^p+1 := hQ ▸ hqQ.mul_left _
    have hqA := hall q hq hqN
    have hqx : ¬ q ∣ x := by
      intro h
      have hdiv : q ∣ 1 := (Nat.dvd_add_iff_right h).mpr hqA
      exact hq.not_dvd_one hdiv
    have : Fact q.Prime := ⟨hq⟩
    have hqOdd := hq.odd_of_ne_two (by rintro rfl; exact hqx he.two_dvd)
    have hv := padicValNat.pow_add_pow hqOdd hqA hqx hodd
    simp only [one_pow] at hv
    rw [← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
      ← Nat.factorization_def _ hq, hQ, Nat.factorization_mul (by omega) hQ0,
      Finsupp.add_apply] at hv
    omega
  have := Nat.le_of_dvd hp.pos hdiv
  nlinarith [Nat.mul_le_mul_left (x+1) this]

theorem primitive_layer {b p j : ℕ} (hb : 2 ≤ b) (he : Even b) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ b^(p^j) ∨ 4 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b^(p^(j+1))+1 ∧
      orderOf (-(b : ZMod q)) = p^(j+1) ∧ p^(j+1) ∣ q-1 := by
  have hj : p^j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hx : 2 ≤ b^(p^j) := by
    exact (show 2 ≤ b by omega).trans (Nat.le_self_pow hj b)
  obtain ⟨q,hq,hnew,hold⟩ := fresh hx (he.pow_of_ne_zero hj) hp hodd hbase
  rw [← pow_mul, ← pow_succ] at hnew
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hh {k : ℕ} (hk : Odd k) : q ∣ b^k + 1 ↔ (-(b : ZMod q))^k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, hk.neg_pow]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have h1 := (hh hodd.pow).mp hnew
  have h0 := (hh hodd.pow).not.mp hold
  have H := orderOf_eq_prime_pow h0 h1
  have hnz : -(b : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
    exact zero_ne_one h1
  exact ⟨q,hq,hnew,H,H ▸ ZMod.orderOf_dvd_card_sub_one hnz⟩

/-- Outside a=3, every odd prime power in a occurs in q-1 for some
    prime q dividing the binary seed. -/
theorem prime_power_witness {a p t : ℕ} (ha : 3 < a) (hp : p.Prime)
    (ho : Odd p) (hd : p^(t+1) ∣ a) :
    ∃ q ∈ (2^a+1).primeFactors, p^(t+1) ∣ q-1 := by
  obtain ⟨m,hm⟩ := hd
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm; omega
  let b := 2^m
  have hb : 2 ≤ b := Nat.le_self_pow hm0 2
  have he : Even b := (by decide : Even 2).pow_of_ne_zero hm0
  have hbase : 3 ≤ b^(p^t) ∨ 4 ≤ p := by
    by_contra! bad
    have hp3 : p = 3 := by have := hp.two_le; obtain ⟨r,hr⟩ := ho; omega
    have em : m*p^t ≤ 1 := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ m*p^t)
      have hsmall := bad.1
      dsimp [b] at hsmall
      rw [← pow_mul] at hsmall
      norm_num at hle
      omega
    have hcalc : a = (m*p^t)*p := by rw [hm, pow_succ]; ac_rfl
    rw [hp3] at hcalc em
    omega
  obtain ⟨q,hq,hqD,_,hqC⟩ := primitive_layer (j := t) hb he hp ho hbase
  have hpow : b^(p^(t+1)) = 2^a := by
    dsimp [b]
    rw [← pow_mul, hm, Nat.mul_comm m]
  rw [hpow] at hqD
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq,hqD,by positivity⟩, hqC⟩

end SeedTower

namespace SeedFermatExact

theorem valuation {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : p ∣ 2^a+1) :
    (2^a+1).factorization p = (2^(p-1)-1).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hs))
  have hpodd := hp.odd_of_ne_two hp2
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr hpodd.not_two_dvd_nat
  have hflt : p ∣ 2^(p-1)-1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h.symm.dvd'
  have hbig : 1 < (2:ℕ)^(p-1) := Nat.one_lt_pow (by have := hp.two_le; omega) (by decide)
  have h1 := padicValNat.pow_sub_pow (x:=2^(p-1)) (y:=1) hpodd hbig hflt
    (hp.coprime_iff_not_dvd.mp (hcop.symm.pow_right _)) ha
  simp only [one_pow] at h1
  let x := 2^a
  have hx : 1 < x := Nat.one_lt_pow ha (by decide)
  obtain ⟨k,hk⟩ := hp.even_sub_one hp2
  have hpk : ¬ p ∣ k := by
    intro hd
    have hkpos : 0 < k := by have := hp.two_le; omega
    have := Nat.le_of_dvd hkpos hd
    omega
  have hdif : x^2-1 = (x+1)*(x-1) := by
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two x 1
  have hpq : p ∣ x^2-1 := by rw [hdif]; exact dvd_mul_of_dvd_left hs _
  have hx2 : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hpcop : Nat.Coprime p (x^2) := (hcop.symm.pow_right a).pow_right 2
  have h2 := padicValNat.pow_sub_pow (x:=x^2) (y:=1) hpodd hx2 hpq
    (hp.coprime_iff_not_dvd.mp hpcop) (show k ≠ 0 by have := hp.two_le; omega)
  have hshift : ¬ p ∣ x-1 := by
    intro hd
    have hd2 : p ∣ 2 := by
      have heq : (x+1) - (x-1) = 2 := by omega
      rw [←heq]
      exact Nat.dvd_sub hs hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  rw [one_pow,hdif,padicValNat.mul (Nat.succ_ne_zero _) (by omega),
    padicValNat.eq_zero_of_not_dvd hshift,padicValNat.eq_zero_of_not_dvd hpk,add_zero,add_zero] at h2
  have hsame : ((x^2)^k) = (2^(p-1))^a := by
    dsimp [x]
    simp only [←pow_mul,hk]
    congr 1
    ring
  rw [hsame] at h2
  simpa only [Nat.factorization_def _ hp] using h2.symm.trans h1

end SeedFermatExact

namespace SeedMechanisms

open OMA.R_Erdos1052_erdos_1052_R2

theorem collision {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hseed : p ∣ 2^n.factorization 2+1)
    (hrep : 2 ≤ n.factorization p) (hone : (2^n.factorization 2+1).factorization p = 1) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ p ∣ q^n.factorization q+1 := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h
    rw [h] at hseed
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hseed))
  let F (q : ℕ) := q^n.factorization q + 1
  let T := n.primeFactors.erase 2
  have hbalance := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hprod : F 2 * ∏ q ∈ T, F q = 2*n := by
    rw [Finset.mul_prod_erase n.primeFactors F h2]
    simpa only [F, Nat.add_comm 1] using hbalance
  have hse0 : F 2 ≠ 0 := Nat.succ_ne_zero _
  have hpr0 : (∏ q ∈ T, F q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero _)
  have hval := congrArg (fun m : ℕ => m.factorization p) hprod
  rw [Nat.factorization_mul hse0 hpr0, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Finsupp.add_apply] at hval
  have hp2val : Nat.factorization 2 p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  change (F 2).factorization p = 1 at hone
  rw [hone,hp2val,zero_add] at hval
  have hd : p ∣ ∏ q ∈ T, F q := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨q,hq,hqd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hne,hqn⟩ := Finset.mem_erase.mp hq
  exact ⟨q,hqn,hne,hqd⟩

end SeedMechanisms

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2

/-- A prime supplied by both the binary component and an odd component is bounded. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ∣ 2^n.factorization 2+1 → ¬ p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ∣ q^n.factorization q + 1 → p ≤ A

/-- Bound the base-two Wieferich primes whose square actually divides the seed. -/
def H2 : Prop := ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p^2 ∣ 2^n.factorization 2+1 → ¬ p ∣ n.factorization 2 →
    p^2 ∣ 2^(p-1)-1 → p ≤ W

/-- Bound shared prime powers between a seed and q-1 for primes q in that
    same seed. Only primes occurring at least twice in the seed enter. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p^2 ∣ 2^n.factorization 2+1 → p ∣ n.factorization 2 →
    ∀ q ∈ (2^n.factorization 2+1).primeFactors, p ∣ q-1 →
    p ^ min ((2^n.factorization 2+1).factorization p) ((q-1).factorization p) ≤ C

-- BEGIN REVERSE
/-- The complete binary seed divides n after canceling the factor of 2 in
the unitary divisor identity. -/
theorem reverse_seed_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors ∧ (2^n.factorization 2+1).Coprime 2 ∧
      2^n.factorization 2+1 ∣ n := by
  have ha : n.factorization 2 ≠ 0 := by
    intro hz
    have hd : 2 ∣ n := by
      rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega)
        with rfl | rfl | rfl <;> decide
    exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' hd).ne' hz
  have h2 : 2 ∈ n.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hbal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hs : 2^n.factorization 2+1 ∣ 2*n := by
    rw [←hbal]
    simpa only [Nat.add_comm 1] using
      Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) h2
  have ho : Odd (2^n.factorization 2+1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ha
    refine ⟨2^k, ?_⟩
    rw [hk,pow_succ]; omega
  exact ⟨h2,ho.coprime_two_right,ho.coprime_two_right.dvd_of_dvd_mul_left hs⟩

/-- Each mechanism inherits the same uniform constant M from the original bound. -/
theorem reverse (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨M,hM⟩ := h
  have bounded (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
      (hS : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
      (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^n.factorization 2+1) (hsq : p^2 ∣ n) :
      p ^ (2^n.factorization 2+1).factorization p ≤ M := by
    obtain ⟨_,hc,hsn⟩ := reverse_seed_data hn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm) hd
    have hpn := Nat.mem_primeFactors.mpr ⟨hp,hd.trans hsn,hn.2.ne'⟩
    have h2 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hsq
    have hb := hM n hn hS p (Finset.mem_filter.mpr ⟨hpn,hp2,by omega⟩) hd
    have hle := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hn.2.ne').mpr hsn p
    simpa only [min_eq_right hle] using hb
  have baseBound (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
      (hS : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
      (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^n.factorization 2+1) (hsq : p^2 ∣ n) : p ≤ M := by
    have hpos := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
    exact (Nat.le_self_pow hpos.ne' p).trans (bounded n hn hS p hp hd hsq)
  refine ⟨⟨M, ?_⟩, ⟨M, ?_⟩, ⟨M, ?_⟩⟩
  · intro n hn hS p hp hs _ q hq hq2 hshift
    obtain ⟨h2,hodd,_⟩ := reverse_seed_data hn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hodd.symm) hs
    have hbal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have hsub : ({2,q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r^n.factorization r) hsub
    rw [Finset.prod_pair hq2.symm,hbal] at hd
    have hs2 : p^2 ∣ 2*n := by
      apply dvd_trans _ hd
      rw [sq]
      exact mul_dvd_mul (by simpa only [Nat.add_comm 1] using hs)
        (by simpa only [Nat.add_comm 1] using hshift)
    have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
    exact baseBound n hn hS p hp hs (hc.dvd_of_dvd_mul_left hs2)
  · intro n hn hS p hp hs _ _
    have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
    exact baseBound n hn hS p hp hd (hs.trans (reverse_seed_data hn).2.2)
  · intro n hn hS p hp hs _ q _ _
    have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
    exact (Nat.pow_le_pow_right hp.pos (min_le_left _ _)).trans
      (bounded n hn hS p hp hd (hs.trans (reverse_seed_data hn).2.2))


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨W,hW⟩ ⟨C,hC⟩
  let M := max (max A 9) (2^(max W C) * max 1 C)
  refine ⟨M, ?_⟩
  intro n hn
  dsimp only
  intro hS p hpR hs
  obtain ⟨hpn,hp2,hr⟩ := Finset.mem_filter.mp hpR
  have hp := Nat.prime_of_mem_primeFactors hpn
  have he := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
  let a := n.factorization 2
  let s := 2^a+1
  change p ∣ s at hs
  change p^min (n.factorization p) (s.factorization p) ≤ M
  apply (Nat.pow_le_pow_right hp.pos (min_le_right _ _)).trans
  have hs0 : s ≠ 0 := Nat.succ_ne_zero _
  have hv := hp.factorization_pos_of_dvd hs0 hs
  by_cases ha : a ≤ 3
  · have hsmall : s ≤ 9 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ha) 1
    exact (Nat.ordProj_le p hs0).trans (hsmall.trans ((le_max_right A 9).trans (le_max_left ..)))
  by_cases hone : s.factorization p = 1
  · obtain ⟨q,hq,hq2,hqD⟩ := SeedMechanisms.collision hn hp hp2 hs (by omega) hone
    rw [hone, pow_one]
    have hthin : ¬ p^2 ∣ s := fun h => by
      have htwo := (hp.pow_dvd_iff_le_factorization hs0).mp h
      omega
    exact (hA n hn hS p hp hs hthin q hq hq2 hqD).trans ((le_max_left A 9).trans (le_max_left ..))
  have hs2 := (hp.pow_dvd_iff_le_factorization hs0).mpr (show 2 ≤ s.factorization p by omega)
  let F := 2^(p-1)-1
  have hF0 : F ≠ 0 := by
    have hbig := Nat.one_lt_pow (a := 2) (n := p-1) (by have := hp.two_le; omega) (by decide)
    dsimp [F]
    omega
  have hf : s.factorization p = F.factorization p + a.factorization p :=
    SeedFermatExact.valuation hp hp2 hs
  have hdeep (t : ℕ) (ht : a.factorization p = t+1) : p^(t+1) ≤ C := by
    have hd : p^(t+1) ∣ a := ht ▸ Nat.ordProj_dvd a p
    obtain ⟨q,hq,hqd⟩ := SeedTower.prime_power_witness (by omega : 3 < a) hp
      (hp.odd_of_ne_two hp2) hd
    have hq0 : q-1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
    have hmq := (hp.pow_dvd_iff_le_factorization hq0).mp hqd
    have hne : p ∣ q-1 := (dvd_pow_self p (by omega : t+1 ≠ 0)).trans hqd
    have hpa := Nat.dvd_of_factorization_pos (show a.factorization p ≠ 0 by omega)
    exact (Nat.pow_le_pow_right hp.pos (show t+1 ≤ min (s.factorization p) ((q-1).factorization p)
      from le_min (by omega) hmq)).trans (hC n hn hS p hp hs2 hpa q hq hne)
  have hb : p ≤ max W C := by
    by_cases hd : p ∣ a
    swap
    · have hz := Nat.factorization_eq_zero_of_not_dvd hd
      have hWf := (hp.pow_dvd_iff_le_factorization hF0).mpr (show 2 ≤ F.factorization p by omega)
      exact (hW n hn hS p hp hs2 hd hWf).trans (le_max_left ..)
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero
      (hp.factorization_pos_of_dvd (by omega : a ≠ 0) hd).ne'
    exact (Nat.le_self_pow (by omega : t+1 ≠ 0) p).trans ((hdeep t ht).trans (le_max_right ..))
  have hvA : p^a.factorization p ≤ max 1 C := by
    rcases Nat.eq_zero_or_pos (a.factorization p) with hz | hpos
    · simp [hz]
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [ht]
    exact (hdeep t ht).trans (le_max_right ..)
  have hvF : p^F.factorization p ≤ 2^(max W C) :=
    (Nat.ordProj_le p hF0).trans ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hf, pow_add]
  exact (Nat.mul_le_mul hvF hvA).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2
