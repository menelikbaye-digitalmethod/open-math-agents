import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-! Prime-power sources of 126943 and a finite chain forcing a large simple divisor or a repeated odd-exponent supplier. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1
-- Credit: @cbastean

/- Unique prime-power sources of simple prime divisors of unitary perfect numbers. -/

namespace Supplier126943
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

theorem single {n p : ℕ} (nz : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have lo := hp.factorization_pos_of_dvd nz hd
  have hi := mt (hp.pow_dvd_iff_le_factorization nz).mpr hs
  omega

theorem component {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (rc : r.Coprime 2) (dd : r ∣ q ^ n.factorization q + 1) : r ∣ n := by
  apply rc.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact (show r ∣ 1 + q ^ n.factorization q by simpa only [add_comm] using dd).trans
    (Finset.dvd_prod_of_mem _ qm)

theorem unique {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pc : p.Coprime 2) (simple : ¬p ^ 2 ∣ n)
    (qm : q ∈ n.primeFactors) (rm : r ∈ n.primeFactors)
    (hq : p ∣ q ^ n.factorization q + 1) (hr : p ∣ r ^ n.factorization r + 1) : q = r := by
  by_contra ne
  have sub : ({q,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · exact h ▸ qm
    · exact Finset.mem_singleton.mp h ▸ rm
  have ds := Finset.prod_dvd_prod_of_subset ({q,r} : Finset ℕ) n.primeFactors
    (fun i => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at ds
  rw [add_comm] at hq hr
  apply simple
  apply (pc.pow_left 2).dvd_of_dvd_mul_left
  simpa [sq] using (mul_dvd_mul hq hr).trans ds

theorem odd_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (pn : p ∣ n) (p4 : p % 4 = 3) (ev : Even (padicValNat 2 n)) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ Odd (n.factorization q) ∧ p ∣ q ^ n.factorization q + 1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have dp : p ∣ ∏ q ∈ n.primeFactors,(1+q^n.factorization q) := by
    rw [prod_eq_two_mul hn]; exact pn.trans (dvd_mul_left n 2)
  obtain ⟨q,qm,hit⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
  rw [add_comm] at hit
  have odd : Odd (n.factorization q) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have h := (ZMod.natCast_eq_zero_iff (q^n.factorization q+1) p).mpr hit
    rw [show n.factorization q=k*2 by omega,pow_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h) p4
  refine ⟨q,qm,?_,odd,hit⟩
  rintro rfl
  rw [Nat.factorization_def n Nat.prime_two] at odd
  exact Nat.not_even_iff_odd.mpr odd ev

theorem successor {n p q : ℕ} (h : Odd (n.factorization q)) (d : p ∣ q+1) :
    p ∣ q ^ n.factorization q + 1 := by
  apply d.trans
  simpa only [one_pow] using h.nat_add_dvd_pow_add_pow (x:=q) (y:=1)

end Supplier126943

/- The possible orders of a prime-power source of 126943, and the simple-factor lifting obstruction. -/
namespace Supplier126943

theorem source_order {q e : ℕ} (oe : Odd e) (hit : 126943 ∣ q ^ e + 1) :
    ∃ d : ℕ, (d = 1 ∨ d = 3 ∨ d = 21157 ∨ d = 63471) ∧
      orderOf (-(q : ZMod 126943)) = d ∧ d ∣ e ∧ 126943 ∣ q ^ d + 1 := by
  let _ : Fact (Nat.Prime 126943) := ⟨by norm_num1⟩
  let x := -(q : ZMod 126943)
  let d := orderOf x
  have he := (ZMod.natCast_eq_zero_iff (q^e+1) 126943).mpr hit
  push_cast at he
  have xe : x^e=1 := by dsimp [x]; rw [oe.neg_pow]; linear_combination -he
  have de : d ∣ e := orderOf_dvd_of_pow_eq_one xe
  have od : Odd d := by
    obtain ⟨k,hk⟩ := de
    rw [hk] at oe
    exact (Nat.odd_mul.mp oe).1
  have xn : x ≠ 0 := by
    intro hx
    rw [hx,zero_pow oe.pos.ne'] at xe
    exact zero_ne_one xe
  have df : d ∣ 2*63471 := ZMod.orderOf_dvd_card_sub_one xn
  have dc : d.Coprime 2 := Nat.coprime_two_right.mpr od
  have dg : d ∣ 63471 := dc.dvd_of_dvd_mul_left df
  have choices : d = 1 ∨ d = 3 ∨ d = 21157 ∨ d = 63471 := by
    change d ∣ 3*21157 at dg
    by_cases hd : 3 ∣ d
    · obtain ⟨u,hu⟩ := hd
      rw [hu] at dg
      have du := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) dg
      rcases (Nat.dvd_prime (by norm_num1 : Nat.Prime 21157)).mp du with h|h <;> omega
    · have cp := (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm
      rcases (Nat.dvd_prime (by norm_num1 : Nat.Prime 21157)).mp (cp.dvd_of_dvd_mul_left dg) with h|h <;> omega
  refine ⟨d,choices,rfl,de,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  have xd : x^d=1 := pow_orderOf_eq_one x
  dsimp only [x] at xd
  rw [od.neg_pow] at xd
  linear_combination -xd

theorem exponent_avoids_receiver {p q e : ℕ} (pp : p.Prime) (po : Odd p)
    (hit : p ∣ q^e+1) (once : ¬p^2 ∣ q^e+1) : ¬p ∣ e := by
  let _ : Fact p.Prime := ⟨pp⟩
  rintro ⟨k,hk⟩
  let b := q^k
  have eqe : q^e=b^p := by rw [hk,mul_comm,pow_mul]
  have hbp : p ∣ b^p+1 := eqe ▸ hit
  have hb : p ∣ b+1 := by
    have v := (ZMod.natCast_eq_zero_iff _ _).mpr hbp
    push_cast at v
    rw [ZMod.pow_card] at v
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact v
  have bn : ¬p ∣ b := fun h => pp.not_dvd_one ((Nat.dvd_add_right h).mp hb)
  have lift := padicValNat.pow_add_pow po hb bn po
  simp only [one_pow,padicValNat.self pp.one_lt] at lift
  have pos := pp.factorization_pos_of_dvd (Nat.succ_ne_zero b) hb
  rw [Nat.factorization_def _ pp] at pos
  change 0 < padicValNat p (b+1) at pos
  change padicValNat p (b^p+1) = padicValNat p (b+1)+1 at lift
  apply once
  rw [eqe,pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _),Nat.factorization_def _ pp]
  change 2 ≤ padicValNat p (b^p+1)
  rw [lift]
  exact Nat.succ_le_succ pos

end Supplier126943

/- Exhaustion of the possible simple-source chains below 50000 times 126943 minus one. -/
namespace Supplier126943


theorem receiver_values {p : ℕ} (h : p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ)) : p=126943 ∨ p=16248703 ∨ p=259979263 ∨ p=2079833983 ∨ p=2465740831 ∨ p=4159668223 := by
  simpa only [Finset.mem_insert,Finset.mem_singleton] using h

theorem receiver_facts {p : ℕ} (h : p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ)) : 126943 ≤ p ∧ p%4 = 3 := by
  rcases receiver_values h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem chain_table {p : ℕ} (h : p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ)) :
    ∀ (a : Fin 16) (b : Fin 3) (c d : Fin 2),
      let k := 2^a.val*223^b.val*607^c.val*16381^d.val
      2 ∣ k → p*k-1 < 6347149999 → p*k-1 ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∨
        ∃ w ∈ ([3, 5, 7, 37, 59, 197, 211, 2239, 3041, 4021] : List ℕ), 1<w ∧ w<p*k-1 ∧ w∣p*k-1 := by
  rcases receiver_values h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Supplier126943

/- A restricted cofactor and an explicit finite list for any source with 126943 dividing its successor. -/
namespace Supplier126943

theorem from_support {k p : ℕ} (pm : p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ))
    (pos : 0 < k) (ev : 2 ∣ k) (lo : k < 50000) (bounds : p*k-1 < 6347149999)
    (prime : (p*k-1).Prime) (sub : k.primeFactors ⊆ ({2,223,607,16381} : Finset ℕ)) :
    p*k-1 ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) := by
  have exponent {p i : ℕ} (pp : 0 < p) (h : 49999 < p^i) : k.factorization p < i := by
    by_contra! ge
    have h1 := Nat.pow_le_pow_right pp ge
    have h2 := Nat.ordProj_le p pos.ne'
    omega
  have fac : (∏ p ∈ k.primeFactors,p^k.factorization p) = k := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self pos.ne'
  have prod := Finset.prod_subset (f := fun p => p^k.factorization p) sub (by
    intro p _ hn
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at hn
    simp [hn])
  rw [fac] at prod
  have shape : 2^k.factorization 2*223^k.factorization 223*
      607^k.factorization 607*16381^k.factorization 16381=k := by
    simpa [mul_assoc] using prod.symm
  have cert := chain_table pm ⟨k.factorization 2,exponent (by decide) (by decide)⟩
    ⟨k.factorization 223,exponent (by decide) (by decide)⟩
    ⟨k.factorization 607,exponent (by decide) (by decide)⟩
    ⟨k.factorization 16381,exponent (by decide) (by decide)⟩
  dsimp only at cert
  rw [shape] at cert
  rcases cert ev bounds with good | ⟨w,_,gt,lt,wd⟩
  · exact good
  · rcases (Nat.dvd_prime prime).mp wd with h|h <;> omega




set_option maxHeartbeats 1400000 in
theorem cofactor {n q p : ℕ} (pm : p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ))
    (hn : Erdos1052.IsUnitaryPerfect n) (qm : q ∈ n.primeFactors)
    (odd : Odd (n.factorization q)) (hit : p ∣ q+1)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 25000 → r ∈ ({2,3,5,7,19,31,223,607,3967,8191,16381,126943} : Finset ℕ))
    (once : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 25000 → ¬r^2 ∣ n)
    (sources : ∀ t ∈ ({5,19,223,607,3967,16381,126943} : Finset ℕ), t ∈ n.primeFactors ∧ n.factorization t = 1) :
    p < q ∧ (q ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∨ 6347149999 ≤ q) := by
  obtain ⟨pbig,pmod⟩ := receiver_facts pm
  have pl := Nat.le_of_dvd (Nat.succ_pos q) hit
  obtain ⟨k,hk⟩ := hit
  have qp := Nat.prime_of_mem_primeFactors qm
  have qo := qp.odd_of_ne_two (by omega)
  have evenProduct : 2 ∣ p*k := by rw [←hk]; obtain ⟨i,hi⟩ := qo; omega
  have ke : 2∣k := by
    exact (Nat.prime_two.dvd_mul.mp evenProduct).resolve_left (by omega)
  have kp : 0<k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have kl : 2≤k := by omega
  have pk := Nat.mul_le_mul_left p kl
  have pq : p<q := by omega
  have big : 126943 < q := by omega
  refine ⟨pq,?_⟩
  by_cases high : 6347149999 ≤ q
  · exact Or.inr high
  left
  have klow : k < 50000 := by
    by_contra! ge
    have h := Nat.mul_le_mul pbig ge
    omega
  have kq : p*k-1=q := by omega
  rw [←kq]
  refine from_support pm kp ke klow (by omega) (kq ▸ qp) ?_
  focus
    intro r rm
    have rp := Nat.prime_of_mem_primeFactors rm
    have rk := Nat.dvd_of_mem_primeFactors rm
    by_cases r2 : r=2
    · simp [r2]
    have cp := (Nat.coprime_primes rp Nat.prime_two).mpr r2
    have both := cp.symm.mul_dvd_of_dvd_of_dvd ke rk
    have rl := Nat.le_of_dvd kp both
    have low : r<25000 := by omega
    have rs : r∣q^n.factorization q+1 := successor odd (hk ▸ rk.trans (dvd_mul_left k p))
    have rn := component hn qm cp rs
    have clash {t : ℕ} (tm : t ∈ ({5,19,223,607,3967,16381,126943} : Finset ℕ)) (tl : t ≤ 126943) (d : r∣t+1) : False := by
      obtain ⟨tn,te⟩ := sources t tm
      have eq := unique hn cp (once r rp r2 low) qm tn rs (by simpa [te] using d)
      omega
    have list := small r rp rn low
    simp only [Finset.mem_insert,Finset.mem_singleton] at list
    rcases list with h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    · contradiction
    · exact (clash (t:=5) (by decide) (by decide) (by decide)).elim
    · exact (clash (t:=19) (by decide) (by decide) (by decide)).elim
    · exact (clash (t:=223) (by decide) (by decide) (by decide)).elim
    · exact (clash (t:=607) (by decide) (by decide) (by decide)).elim
    · exact (clash (t:=3967) (by decide) (by decide) (by decide)).elim
    · decide
    · decide
    · exact (clash (t:=126943) (by decide) (by decide) (by decide)).elim
    · exact (clash (t:=16381) (by decide) (by decide) (by decide)).elim
    · decide
    · exact ((by decide : ¬126943<25000) low).elim

end Supplier126943

/- The largest simple receiver sends the chain to a large simple prime or a repeated odd-exponent prime. -/
namespace Supplier126943











theorem find_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : (p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ p ∈ n.primeFactors ∧ ¬p^2 ∣ n)) (ev : Even (padicValNat 2 n)) : ∃ q, (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ p ∣ q^n.factorization q+1 ∧
  ¬p ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, p ∣ r^n.factorization r+1 → r=q) := by
  obtain ⟨hp,mem,simple⟩ := pm
  obtain ⟨lo,mod4⟩ := receiver_facts hp
  have pp := Nat.prime_of_mem_primeFactors mem
  have pc := (Nat.coprime_primes pp Nat.prime_two).mpr (by omega)
  obtain ⟨q,qm,q2,odd,hit⟩ := odd_source hn pp (Nat.dvd_of_mem_primeFactors mem) mod4 ev
  have po := pp.odd_of_ne_two (by omega)
  have ban := exponent_avoids_receiver pp po hit (fun hd => simple (component hn qm (pc.pow_left 2) hd))
  exact ⟨q,qm,q2,odd,hit,ban,fun r rm hr => unique hn pc simple rm qm hr hit⟩

set_option maxHeartbeats 800000 in
theorem routes {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (far : ∀ p ∈ S, 25000 ≤ p) (res : ∀ p ∈ S, p%3=2 → Even (n.factorization p))
    (ev : Even (padicValNat 2 n)) (root : (126943 ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ 126943 ∈ n.primeFactors ∧ ¬126943^2 ∣ n))
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 25000 → r ∈ ({2,3,5,7,19,31,223,607,3967,8191,16381,126943} : Finset ℕ))
    (sources : ∀ t ∈ ({5,19,223,607,3967,16381,126943} : Finset ℕ), t ∈ n.primeFactors ∧ n.factorization t=1) :
    (∃ q, (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ 126943 ∣ q^n.factorization q+1 ∧
  ¬126943 ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, 126943 ∣ r^n.factorization r+1 → r=q) ∧ ∃ d : ℕ, (d=1 ∨ d=3 ∨ d=21157 ∨ d=63471) ∧
    orderOf (-(q : ZMod 126943))=d ∧ d ∣ n.factorization q ∧ 126943 ∣ q^d+1) ∧ ((∃ p q, (p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ p ∈ n.primeFactors ∧ ¬p^2 ∣ n) ∧ (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ p ∣ q^n.factorization q+1 ∧
  ¬p ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, p ∣ r^n.factorization r+1 → r=q) ∧ n.factorization q=1 ∧
    p ∣ q+1 ∧ 6347149999 ≤ q) ∨ (∃ p q, (p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ p ∈ n.primeFactors ∧ ¬p^2 ∣ n) ∧ (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ p ∣ q^n.factorization q+1 ∧
  ¬p ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, p ∣ r^n.factorization r+1 → r=q) ∧ q ∈ S ∧ q%3=1 ∧ 3≤n.factorization q)) := by
  classical
  have once (r : ℕ) (rp : r.Prime) (r2 : r≠2) (rl : r<25000) : ¬ r^2 ∣ n :=
    fun ds => (Nat.not_le_of_gt rl) (far r ((hS r).mpr ⟨rp,r2,ds⟩))
  constructor
  · obtain ⟨q,src⟩ := find_source hn root ev
    exact ⟨q,src,source_order src.2.2.1 src.2.2.2.1⟩
  let T := ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ).filter (fun p => p ∈ n.primeFactors ∧ ¬p^2 ∣ n)
  have top : T.Nonempty := ⟨126943,Finset.mem_filter.mpr root⟩
  let p := T.max' top
  have pm : (p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ p ∈ n.primeFactors ∧ ¬p^2 ∣ n) := Finset.mem_filter.mp (T.max'_mem top)
  obtain ⟨q,src⟩ := find_source hn pm ev
  have qp := Nat.prime_of_mem_primeFactors src.1
  have qn := Nat.dvd_of_mem_primeFactors src.1
  by_cases sq : q^2 ∣ n
  · right
    have mem := (hS q).mpr ⟨qp,src.2.1,sq⟩
    have lb := far q mem
    have no0 : ¬3 ∣ q := fun h => (ne_of_lt (by omega : 3<q))
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h)
    have no2 : q%3≠2 := fun h => Nat.not_even_iff_odd.mpr src.2.2.1 (res q mem h)
    have e2 := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have oe := Nat.odd_iff.mp src.2.2.1
    exact ⟨p,q,pm,src,mem,by omega,by omega⟩
  · left
    have e := single hn.2.ne' qp qn sq
    have hit := src.2.2.2.1
    rw [e,pow_one] at hit
    obtain ⟨pq,edge⟩ := cofactor pm.1 hn src.1 src.2.2.1 hit small once sources
    rcases edge with ins|large
    · have qm : q∈T := Finset.mem_filter.mpr ⟨ins,src.1,sq⟩
      exact (Nat.not_le_of_gt pq (Finset.le_max' T q qm)).elim
    · exact ⟨p,q,pm,src,e,hit,large⟩

end Supplier126943

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R2
open Supplier126943

/-- A simple source of a member of the finite chain is at least 6347149999. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ¬ 126943 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943) →
    (∃ q, (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ 126943 ∣ q^n.factorization q+1 ∧
  ¬126943 ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, 126943 ∣ r^n.factorization r+1 → r=q) ∧ ∃ d : ℕ, (d=1 ∨ d=3 ∨ d=21157 ∨ d=63471) ∧
    orderOf (-(q : ZMod 126943))=d ∧ d ∣ n.factorization q ∧ 126943 ∣ q^d+1) → (∃ p q, (p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ p ∈ n.primeFactors ∧ ¬p^2 ∣ n) ∧ (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ p ∣ q^n.factorization q+1 ∧
  ¬p ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, p ∣ r^n.factorization r+1 → r=q) ∧ n.factorization q=1 ∧
    p ∣ q+1 ∧ 6347149999 ≤ q) → padicValNat 2 n ≤ A

/-- A repeated prime congruent to one modulo three supplies a member of the finite chain. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ¬ 126943 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943) →
    (∃ q, (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ 126943 ∣ q^n.factorization q+1 ∧
  ¬126943 ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, 126943 ∣ r^n.factorization r+1 → r=q) ∧ ∃ d : ℕ, (d=1 ∨ d=3 ∨ d=21157 ∨ d=63471) ∧
    orderOf (-(q : ZMod 126943))=d ∧ d ∣ n.factorization q ∧ 126943 ∣ q^d+1) → (∃ p q, (p ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ p ∈ n.primeFactors ∧ ¬p^2 ∣ n) ∧ (q ∈ n.primeFactors ∧ q≠2 ∧ Odd (n.factorization q) ∧ p ∣ q^n.factorization q+1 ∧
  ¬p ∣ n.factorization q ∧
  ∀ r ∈ n.primeFactors, p ∣ r^n.factorization r+1 → r=q) ∧ q ∈ S ∧ q%3=1 ∧ 3≤n.factorization q) → padicValNat 2 n ≤ A

theorem recover (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,h⟩ := original
  constructor <;> refine ⟨A,?_⟩ <;> intro n hn nsq S hS adm env four n3 n5 n7 n19 ext sixteen residue n31 n223 n607 n3967 sixty prodLo prodHi far n8191 no7933 n16381 no19423 n126 smallA simple126 smallB _ _ <;> exact h n hn nsq S hS adm env four n3 n5 n7 n19 ext sixteen residue n31 n223 n607 n3967 sixty prodLo prodHi far n8191 no7933 n16381 no19423 n126 smallA simple126 smallB

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn nsq S hS adm env four n3 n5 n7 n19 ext sixteen residue n31 n223 n607 n3967 sixty prodLo prodHi far n8191 no7933 n16381 no19423 n126 smallA simple126 smallB
  have once {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (lt : p < 25000) : ¬p^2∣n :=
    fun d => (Nat.not_le_of_gt lt) (far p ((hS p).mpr ⟨hp,ne,d⟩))
  have small (r : ℕ) (pr : r.Prime) (rn : r∣n) (low : r<25000) : r∈({2,3,5,7,19,31,223,607,3967,8191,16381,126943} : Finset ℕ) := by
    by_cases eq : r=2
    · subst r; exact Finset.mem_insert_self _ _
    · have h := smallB r pr rn (once pr eq low) (low.trans (by decide : 25000<148213))
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  have mem {p : ℕ} (pp : p.Prime) (pn : p∣n) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩
  have root : (126943 ∈ ({126943,16248703,259979263,2079833983,2465740831,4159668223} : Finset ℕ) ∧ 126943 ∈ n.primeFactors ∧ ¬126943^2 ∣ n) := ⟨Finset.mem_insert_self _ _,mem (by norm_num1) n126,simple126⟩
  have sources : ∀ t ∈ ({5,19,223,607,3967,16381,126943} : Finset ℕ), t∈n.primeFactors ∧ n.factorization t=1 := by
    intro t ht
    have ltSource {p : ℕ} (pr : p.Prime) (pn : p∣n) (ne : p≠2) (lt : p<25000) :=
      And.intro (mem pr pn) (single hn.2.ne' pr pn (once pr ne lt))
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ltSource (by norm_num1) n5 (by decide) (by decide)
    · exact ltSource (by norm_num1) n19 (by decide) (by decide)
    · exact ltSource (by norm_num1) n223 (by decide) (by decide)
    · exact ltSource (by norm_num1) n607 (by decide) (by decide)
    · exact ltSource (by norm_num1) n3967 (by decide) (by decide)
    · exact ltSource (by norm_num1) n16381 (by decide) (by decide)
    · exact ⟨root.2.1,single hn.2.ne' (by norm_num1) n126 simple126⟩
  have evenA : Even (padicValNat 2 n) := even_iff_two_dvd.mpr ((by decide : 2∣4).trans four)
  have cls := (ext S (fun _ h => h) (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) env).2
  obtain ⟨first,large|rep⟩ := routes hn hS far cls evenA root small sources
  · exact (hA n hn nsq S hS adm env four n3 n5 n7 n19 ext sixteen residue n31 n223 n607 n3967 sixty prodLo prodHi far n8191 no7933 n16381 no19423 n126 smallA simple126 smallB first large).trans (le_max_left _ _)
  · exact (hB n hn nsq S hS adm env four n3 n5 n7 n19 ext sixteen residue n31 n223 n607 n3967 sixty prodLo prodHi far n8191 no7933 n16381 no19423 n126 smallA simple126 smallB first rep).trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R2
