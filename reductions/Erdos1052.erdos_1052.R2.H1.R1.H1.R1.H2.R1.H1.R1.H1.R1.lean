import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-! Write a for the 2-adic exponent of n and x for 2 raised to its p-free part.
The quotient (x^p+1)/(x+1) supplies a second seed prime q with order p at -x.
If q occurs once, each odd prime power in q+1 divides n. The 2-part of q+1
is at most four, so bounds on those individual odd prime powers bound q. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Nat Finset

private theorem component {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) : z^n.factorization z + 1 ∣ 2*n := by
  obtain ⟨pos, bal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at bal
  rw [←bal, add_comm]
  exact dvd_prod_of_mem _ hz

-- The lifting argument specializes the prime-power-order reduction in
-- Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1 to p dividing x+1.
private theorem lift_at_root {x p : ℕ} (hx : 4 ≤ x) (xe : Even x) (hp : p.Prime) (odd : Odd p)
    (root : p ∣ x+1) :
    p^2 ∣ x^p+1 ∧ ∃ q : ℕ, q.Prime ∧ p<q ∧ q ∣ x^p+1 ∧ orderOf (-(x : ZMod q)) = p := by
  obtain ⟨Q, fac⟩ : x+1 ∣ x^p+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  have Qpos : Q ≠ 0 := by intro h; simp [h] at fac
  have ep : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp odd; omega
  have growth (k : ℕ) (hk : 3 ≤ k) : k*(x+1) < x^k+1 := by
    induction k, hk using Nat.le_induction with
    | base =>
      have sq : 16≤x^2 := by nlinarith
      nlinarith only [Nat.mul_le_mul_right x sq,hx,show x^3=x^2*x by ring]
    | succ k hk ih =>
      rw [pow_succ]
      have h1 : k*(x+1)≤x^k := by omega
      have h2 : (k+1)*(x+1) ≤ k*(x+1)*x := by
        calc
          _ ≤ (k*x)*(x+1) := Nat.mul_le_mul_right (x+1)
            (by nlinarith only [hk, Nat.mul_le_mul_left k hx])
          _ = _ := by ring
      exact lt_add_one_of_le (h2.trans (Nat.mul_le_mul_right x h1))
  have big : p<Q := by
    by_contra! le
    have h := growth p ep
    rw [fac] at h
    exact h.not_ge (by simpa [mul_comm] using Nat.mul_le_mul_left (x+1) le)
  have val {t : ℕ} (ht : t.Prime) (ot : Odd t) (hd : t ∣ x+1) :
      padicValNat t Q = padicValNat t p := by
    let : Fact t.Prime := ⟨ht⟩
    have nx : ¬ t ∣ x := by
      intro d
      have h1 : t ∣ 1 := by simpa using Nat.dvd_sub hd d
      exact ht.not_dvd_one h1
    have h := padicValNat.pow_add_pow (p:=t) ot (x:=x) (y:=1) hd nx (n:=p) odd
    rw [one_pow, fac, padicValNat.mul (by omega) Qpos] at h
    omega
  let : Fact p.Prime := ⟨hp⟩
  have one := val hp odd root
  rw [padicValNat.self hp.one_lt] at one
  have pd : p ∣ Q := by simpa using (padicValNat_dvd_iff_le (p:=p) Qpos).mpr one.ge
  refine ⟨by rw [fac,pow_two]; exact Nat.mul_dvd_mul root pd, ?_⟩
  obtain ⟨g,hg⟩ := pd
  have g1 : 1<g := by
    by_contra! sm
    have h := Nat.mul_le_mul_left p sm
    rw [←hg,mul_one] at h
    omega
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (n:=g) (by omega)
  have qQ := qd.trans (hg ▸ dvd_mul_left g p)
  have ne : q ≠ p := by
    rintro rfl
    have sq : q^2 ∣ Q := by rw [hg,pow_two]; exact Nat.mul_dvd_mul_left _ qd
    have := (padicValNat_dvd_iff_le (p:=q) Qpos).mp sq
    omega
  have whole : q ∣ x^p+1 := fac ▸ dvd_mul_of_dvd_right qQ _
  have qo : Odd q := qp.odd_of_ne_two (by
    rintro rfl
    have fo : Odd (x^p+1) := (xe.pow_of_ne_zero hp.ne_zero).add_odd odd_one
    exact (Nat.not_even_iff_odd.mpr fo) (even_iff_two_dvd.mpr whole))
  let : Fact q.Prime := ⟨qp⟩
  have fresh : ¬q ∣ x+1 := by
    intro hd
    have v := val qp qo hd
    have nd : ¬q ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq qp hp).mp h)
    rw [padicValNat.eq_zero_of_not_dvd nd] at v
    have pos := (padicValNat_dvd_iff_le (p:=q) Qpos).mp (show q^1 ∣ Q by simpa using qQ)
    omega
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr whole
  push_cast at z
  have gp : (-(x:ZMod q))^p=1 := by rw [odd.neg_pow]; linear_combination -z
  have non : -(x:ZMod q)≠1 := by
    intro e
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -e
  have order := orderOf_eq_prime gp non
  have nz : -(x:ZMod q)≠0 := by intro h; rw [h,zero_pow hp.ne_zero] at gp; exact zero_ne_one gp
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [order] at div
  have := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le; omega) div
  exact ⟨q,qp,by omega,whole,order⟩

private theorem two_part {q a : ℕ} (hq : q.Prime) (seed : q ∣ 2^a+1) :
    ordProj[2] (q+1) ≤ 4 := by
  have ex : q%8 ≠ 7 := by
    intro h7
    let : Fact q.Prime := ⟨hq⟩
    have hs := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mpr (Or.inr h7)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at hz
    have hn : (2 : ZMod q)^a = -1 := by linear_combination hz
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp (hn ▸ hs.pow a)
    omega
  have small : (q+1).factorization 2 ≤ 2 := by
    by_contra! h
    have d := (Nat.prime_two.pow_dvd_iff_le_factorization (show q+1 ≠ 0 by omega)).mpr h
    change 8 ∣ q+1 at d
    omega
  exact Nat.pow_le_pow_right (by decide) small

private theorem size_from_components {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    (cap : ∀ t ∈ m.primeFactors, ordProj[t] m ≤ B) : m ≤ B^(B+1) := by
  have sub : m.primeFactors ⊆ range (B+1) := by
    intro t ht
    have ht' : t ≤ ordProj[t] m := Nat.le_pow (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht))
    exact mem_range.mpr (Nat.lt_succ_of_le (ht'.trans (cap t ht)))
  have count : m.primeFactors.card ≤ B+1 := by simpa using card_le_card sub
  have prod := Finset.prod_le_prod' cap
  rw [←Nat.prod_primeFactors_pow_factorization hm.ne', Finset.prod_const] at prod
  exact prod.trans (Nat.pow_le_pow_right (by omega) count)

/-- A pair consisting of a squared seed prime and a repeated order-p companion. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → q.Prime → p < q →
      let a := n.factorization 2
      let x := 2^(ordCompl[p] a)
      p ∣ x+1 → q ∣ 2^a+1 → orderOf (-(x : ZMod q)) = p →
      q^2 ∣ n → p ≤ B

/-- A simple order-p companion transfers each odd prime power in its shift to n. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → q.Prime → p < q →
      let a := n.factorization 2
      let x := 2^(ordCompl[p] a)
      p ∣ x+1 → q ∣ 2^a+1 → orderOf (-(x : ZMod q)) = p →
      n.factorization q = 1 → ∀ t ∈ (q+1).primeFactors, t ≠ 2 →
        ordProj[t] (q+1) ∣ n → min p (ordProj[t] (q+1)) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, rep⟩ ⟨B, simple⟩
  let R := max 4 B
  refine ⟨max A (max R (R^(R+1))), ?_⟩
  intro n hn four p hp hp2 pa seed
  let a := n.factorization 2
  let b := ordCompl[p] a
  let x := 2^b
  change p ∣ a at pa
  change p ∣ x+1 at seed
  by_cases small : p≤3
  · dsimp [R]; omega
  have a0 : a≠0 := by intro h; simp [x,b,h] at seed; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp seed)
  have ap := (hp.dvd_iff_one_le_factorization a0).mp pa
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.factorization p ≠ 0)
  have split := Nat.ordProj_mul_ordCompl_eq_self a p
  change p^a.factorization p*b=a at split
  rw [hk,pow_succ] at split
  have bpos : 2≤b := by
    by_contra! h
    have smallx : x+1 ≤ 3 := by
      change 2^b + 1 ≤ 3
      interval_cases b <;> decide
    have bound := Nat.le_of_dvd (Nat.succ_pos x) seed
    omega
  have x4 : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) bpos
  have odd := hp.odd_of_ne_two hp2
  obtain ⟨psq, q, qp, pq, qd, ord⟩ := lift_at_root x4 (even_two.pow_of_ne_zero (by omega : b≠0)) hp odd seed
  have tower : x^p+1 ∣ 2^a+1 := by
    have eq : a=(b*p)*(p^k) := by rw [←split]; ring
    rw [eq,pow_mul,pow_mul]
    simpa only [x,one_pow] using (odd.pow (n:=k)).nat_add_dvd_pow_add_pow (x^p) 1
  have qseed := qd.trans tower
  have two : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr a0
  have avail := component hn two
  have pc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have pn : p^2 ∣ n := (pc.pow_left 2).dvd_of_dvd_mul_left ((psq.trans tower).trans avail)
  have qn : q ∣ n := (qp.dvd_mul.mp (qseed.trans avail)).resolve_left (fun h =>
    (Nat.le_of_dvd (by decide : 0<2) h).not_gt (by omega))
  by_cases qs : q^2 ∣ n
  · exact (rep n hn four p q hp hp2 pn qp pq seed qseed ord qs).trans (le_max_left ..)
  have n0 := hn.2.ne'
  have qone : n.factorization q = 1 := by
    have lo := (qp.dvd_iff_one_le_factorization n0).mp qn
    have hi := mt (qp.pow_dvd_iff_le_factorization n0).mpr qs
    omega
  have shift := component hn (Nat.mem_primeFactors.mpr ⟨qp,qn,n0⟩)
  rw [qone,pow_one] at shift
  by_cases pb : p ≤ B
  · dsimp [R]; omega
  have cap : ∀ t ∈ (q+1).primeFactors, ordProj[t] (q+1) ≤ R := by
    intro t ht
    by_cases t2 : t=2
    · subst t; exact (two_part qp qseed).trans (le_max_left ..)
    have tp := Nat.prime_of_mem_primeFactors ht
    have cop : t.Coprime 2 := tp.coprime_iff_not_dvd.mpr (fun h => t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h))
    have tn := (cop.pow_left _).dvd_of_dvd_mul_left ((Nat.ordProj_dvd (q+1) t).trans shift)
    have h := simple n hn four p q hp hp2 pn qp pq seed qseed ord qone t ht t2 tn
    dsimp [R]; omega
  have bound := size_from_components (by omega : 0<q+1) (B:=R) (by dsimp [R]; omega) cap
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
