import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1
-- Credit: @cbastean

/-! This compares the order of 2 at simple and repeated seed primes. The
primitive prime power argument extends @cbastean's PR 48454. The parent
split is due to @ChristFollower873461 (PR 45238). @CodeWhale44's PR 50607
gives a different reduction by Fermat depth and fixed-prime multiplicity.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2

private lemma growth {x k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k)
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
theorem prime_power_order_witness {a p t : ℕ} (ha : 3 < a) (hp : p.Prime)
    (ho : Odd p) (hd : p^(t+1) ∣ a) :
    ∃ q ∈ (2^a+1).primeFactors, p^(t+1) ∣ orderOf (2 : ZMod q) := by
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
  obtain ⟨q,hq,hqD,ord,_⟩ := primitive_layer (j := t) hb he hp ho hbase
  have hpow : b^(p^(t+1)) = 2^a := by
    dsimp [b]
    rw [← pow_mul, hm, Nat.mul_comm m]
  rw [hpow] at hqD

  refine ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqD,by positivity⟩,?_⟩
  let d := orderOf (2 : ZMod q)
  have hbpow : (b : ZMod q)^d = 1 := by
    dsimp [b,d]
    push_cast
    rw [pow_right_comm,pow_orderOf_eq_one,one_pow]
  have hpow' : (-(b : ZMod q))^(2*d) = 1 := by
    rw [pow_mul,neg_sq,pow_right_comm,hbpow,one_pow]
  have heven := orderOf_dvd_of_pow_eq_one hpow'
  rw [ord] at heven
  exact ((Nat.coprime_two_right.mpr ho).pow_left _).dvd_of_dvd_mul_left heven

private theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) : 2 ^ n.factorization 2 + 1 ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ha.ne',hn.2.ne'⟩
  have hdiv := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  have htotal := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at htotal
  rw [htotal, add_comm] at hdiv
  have hv := dvd_pow_self 2 ha.ne'
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by rw [Nat.odd_iff]; omega
  exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdiv

theorem seed_valuation {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ (2^(2^a.factorization 2)+1)) :
    (2^a+1).factorization p = ((2^(2^a.factorization 2)+1)).factorization p + (ordCompl[2] a).factorization p := by
  let x := 2^(2^a.factorization 2)
  have hx : Even x := even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))
  have hp2 := hx.add_one.ne_two_of_dvd_nat hd
  change p ∣ x+1 at hd
  have hnd : ¬p ∣ x := fun h => hp.not_dvd_one (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd h)
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd (ordCompl[2] a) := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have h := padicValNat.pow_add_pow (x:=x) (y:=1) (hp.odd_of_ne_two hp2) hd hnd ho
  have hpow : x^(ordCompl[2] a) = 2^a := by
    dsimp [x]
    rw [← pow_mul,Nat.ordProj_mul_ordCompl_eq_self]
  rw [one_pow,hpow] at h
  simpa only [Nat.factorization_def _ hp,x] using h

/- The following two hypotheses distinguish the exponent at the seed prime q.
    Both concern the actual multiplicative order of 2 modulo q. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let a := n.factorization 2
  ∀ q ∈ (2^a+1).primeFactors, n.factorization q = 1 →
    ∀ p ∈ (2^(2^a.factorization 2)+1).primeFactors, p^(orderOf (2 : ZMod q)).factorization p ≤ C

def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let a := n.factorization 2
  ∀ q ∈ (2^a+1).primeFactors, 2 ≤ n.factorization q →
    ∀ p ∈ (2^(2^a.factorization 2)+1).primeFactors, p^(orderOf (2 : ZMod q)).factorization p ≤ C

theorem seed_order_dvd {a q : ℕ} (hq : q ∣ 2^a+1) : orderOf (2 : ZMod q) ∣ a*2 := by
  have h := (ZMod.natCast_eq_zero_iff ..).mpr hq
  have hb : (2 : ZMod q)^a = -1 := by push_cast at h; linear_combination h
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul,hb]
  norm_num

theorem prime_contribution {n p a A B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = n.factorization 2) (hlarge : 3 < a) (hp : p.Prime) (hf : p ∣ 2^(2^a.factorization 2)+1)
    (hs : ∀ q ∈ (2^a+1).primeFactors, n.factorization q = 1 →
      ∀ r ∈ (2^(2^a.factorization 2)+1).primeFactors, r^(orderOf (2 : ZMod q)).factorization r ≤ A)
    (hr : ∀ q ∈ (2^a+1).primeFactors, 2 ≤ n.factorization q →
      ∀ r ∈ (2^(2^a.factorization 2)+1).primeFactors, r^(orderOf (2 : ZMod q)).factorization r ≤ B) :
    p^a.factorization p ≤ max 1 (max A B) := by
  have hp2 := (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat hf
  have hpf := Nat.mem_primeFactors.mpr ⟨hp,hf,Nat.succ_ne_zero _⟩
  rcases Nat.eq_zero_or_pos (a.factorization p) with hz | hv
  · simp [hz]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hd := Nat.ordProj_dvd a p
  change p^a.factorization p ∣ a at hd
  rw [hj] at hd
  obtain ⟨q,hq,hord⟩ := prime_power_order_witness (t := j) hlarge hp (hp.odd_of_ne_two hp2) hd
  have ho := seed_order_dvd (Nat.dvd_of_mem_primeFactors hq)
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := fun hz => by rw [hz,zero_dvd_iff] at ho; omega
  have hle := (hp.pow_dvd_iff_le_factorization ho0).mp hord
  have hseed := seed_dvd hn (by rw [← ha]; omega)
  rw [← ha] at hseed
  have hqv := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne'
    ((Nat.dvd_of_mem_primeFactors hq).trans hseed)
  have hb : p^(orderOf (2 : ZMod q)).factorization p ≤ max A B := by
    by_cases hv : n.factorization q = 1
    · exact (hs q hq hv p hpf).trans (le_max_left ..)
    · exact (hr q hq (by omega) p hpf).trans (le_max_right ..)
  rw [hj]
  exact ((Nat.pow_le_pow_right hp.pos hle).trans hb).trans (le_max_right ..)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let M := max 1 (max A B)
  refine ⟨M.factorial,?_⟩
  intro n hn S R c a F _ _ ha _
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have pq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact Nat.coprime_iff_isRelPrime.mp ((((Nat.coprime_primes pp pq).mpr hne).pow_left _).pow_right _)
  · intro p hp
    obtain ⟨hpc,hF⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hpc
    have hp2 := (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat hF
    apply Nat.dvd_factorial (pow_pos pp.pos _)
    have v : (ordCompl[2] a).factorization p = a.factorization p := by
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne hp2]
    apply (Nat.pow_le_pow_right pp.pos (min_le_right _ _)).trans
    rw [v]
    exact prime_contribution hn rfl (by omega) pp hF (hA n hn) (hB n hn)


/-- A single Fermat-supported prime power is necessary in the original bound. -/
theorem prime_power_necessary (bound : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1) :
    ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    ∀ p ∈ (2^(2^a.factorization 2)+1).primeFactors, p^a.factorization p ≤ D := by
  obtain ⟨B,hB⟩ := bound
  refine ⟨max 4 B,fun n hn p hpm => ?_⟩
  let a := n.factorization 2
  let F := 2^(2^a.factorization 2)+1
  let u := ordCompl[2] a
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let c := ∏ r ∈ R,r^n.factorization r
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hF : p ∣ F := Nat.dvd_of_mem_primeFactors hpm
  have hp2 := (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat hF
  change p^a.factorization p ≤ _
  by_cases ha : 5 ≤ a
  swap
  · by_cases hzero : a = 0
    · simp [hzero]
    · exact ((Nat.ordProj_le p hzero).trans (show a ≤ 4 by omega)).trans (le_max_left ..)
  by_cases hd : p ∣ a
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  have hpos := hp.factorization_pos_of_dvd (by omega : a ≠ 0) hd
  have uh : u.factorization p = a.factorization p := by
    dsimp only [u]
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne hp2]
  have hseed := (Nat.factorization_le_iff_dvd (by positivity) hn.2.ne').mpr
    (seed_dvd hn (by change 0 < a; omega)) p
  have fv := hp.factorization_pos_of_dvd (show F ≠ 0 from Nat.succ_ne_zero _) hF
  change (2^a+1).factorization p ≤ n.factorization p at hseed
  rw [seed_valuation (by omega) hp hF] at hseed
  change F.factorization p + u.factorization p ≤ n.factorization p at hseed
  have hg : a.factorization p < n.factorization p := by omega
  have pn := Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos (show n.factorization p ≠ 0 by omega),
    hn.2.ne'⟩
  have prep : p ∈ R := Finset.mem_filter.mpr ⟨pn,hp2,by omega⟩
  have hR : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have cm : c.primeFactors = R := primeFactors_ppart hR
  have cv : c.factorization p = n.factorization p := by
    dsimp only [c]
    rw [factorization_ppart hR,if_pos prep]
  have pu : p ∣ u := Nat.dvd_of_factorization_pos (show u.factorization p ≠ 0 by omega)
  have up := Nat.ordCompl_pos 2 (by omega : a ≠ 0)
  have ub := Nat.le_of_dvd up pu
  have hb := hB n hn (many_simple_primes hn ha) ⟨p,prep⟩ (by change 4 ≤ a; omega)
    (show 1 < u from hp.one_lt.trans_le ub)
  let E := c.primeFactors.filter (fun r => r ∣ F)
  let e := fun r => min (c.factorization r) (u.factorization r)
  have hm : p ∈ E := Finset.mem_filter.mpr ⟨cm.symm ▸ prep,hF⟩
  have hterm : p^(e p) ≤ ∏ r ∈ E,r^(e r) := Nat.le_of_dvd
    (Finset.prod_pos fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _)
    (Finset.dvd_prod_of_mem (fun r => r^(e r)) hm)
  have he : e p = a.factorization p := by dsimp only [e]; rw [cv,uh,min_eq_right hg.le]
  rw [he] at hterm
  exact (hterm.trans hb).trans (le_max_right ..)

theorem converse (bound : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1) : H1 ∧ H2 := by
  obtain ⟨D,hD⟩ := prime_power_necessary bound
  have allorders {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (hq : q ∈ (2^n.factorization 2+1).primeFactors)
      (hp : p ∈ (2^(2^(n.factorization 2).factorization 2)+1).primeFactors) :
      p^(orderOf (2 : ZMod q)).factorization p ≤ D := by
    let a := n.factorization 2
    have ha : a ≠ 0 := by
      intro he
      rcases small_two_exponent hn (by change a < 5; omega) with rfl | rfl | rfl
      all_goals unfold a at he; revert he; decide +kernel
    have hF := Nat.dvd_of_mem_primeFactors hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hp2 := (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat hF
    have ho := seed_order_dvd (Nat.dvd_of_mem_primeFactors hq)
    change orderOf (2 : ZMod q) ∣ a*2 at ho
    have ho0 : orderOf (2 : ZMod q) ≠ 0 := fun h => by rw [h,zero_dvd_iff] at ho; omega
    have hv := (Nat.factorization_le_iff_dvd ho0 (mul_ne_zero ha (by decide))).mpr ho p
    rw [Nat.factorization_mul ha (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun d => hp2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)),
      Nat.add_zero] at hv
    exact (Nat.pow_le_pow_right pp.pos hv).trans (hD n hn p hp)
  exact ⟨⟨D,fun _ hn _ hq _ _ hp => allorders hn hq hp⟩,
    ⟨D,fun _ hn _ hq _ _ hp => allorders hn hq hp⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
