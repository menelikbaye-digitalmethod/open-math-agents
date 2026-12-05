import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1

/-!
Every prime other than 5 in the squarefree seed 2^(2u)+1 is at least 4549
and is 1 modulo 12. Thus the full power of the repeated prime is supplied
by shifts of simple primes. For each of four possible small seed indices,
removing 5 and a second prime leaves a third prime obstruction modulo 3.

Every supplier p of 13 below 4549 itself needs a larger simple supplier.
The core could only supply 337, 2833 or 3457. Their shifted prime factors
and two odd-order congruences exclude all three. The residual steps treat
a short two-edge chain ending at 13 and the case of all large suppliers.

The order-of-two and core-order arguments adapt @CBaquero's Order257
lemmas. The reduction uses @adammcarter's unique-source balance and the
seed index restrictions from @sarrazola's reduction #50507.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2 (exists_prime_dvd_mod3_two)

theorem order_shape {a q : ℕ} (ha : a % 4 = 2) (hq : q.Prime)
    (hd : q ∣ 2^a+1) (hne : q ≠ 5) :
    ∃ k, k ∣ a/2 ∧ 1 < k ∧ orderOf (2 : ZMod q) = 4*k ∧ 4*k ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have apos : 0 < a := by omega
  have q2 : q ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp hd) (by decide)
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro hz
    apply q2
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz))
  have hneg : (2 : ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hm2 : a/2 * 2 = a := by omega
  let u : ZMod q := (2 : ZMod q)^(a/2)
  have hu : u^2 = -1 := by simpa [u, ← pow_mul, hm2] using hneg
  have hnot : u^(2^1) ≠ 1 := by
    change u^2 ≠ 1
    rw [hu]; intro he
    apply hne0
    linear_combination -he
  have hfin : u^(2^(1+1)) = 1 := by
    change u^(2*2) = 1
    rw [pow_mul,hu]; norm_num
  have h4 : orderOf u = 4 := orderOf_eq_prime_pow hnot hfin
  obtain ⟨k,hk⟩ : 4 ∣ orderOf (2 : ZMod q) := h4 ▸ orderOf_pow_dvd (x := (2 : ZMod q)) (a/2)
  have ha2 : (2 : ZMod q)^(4*(a/2)) = 1 := by
    rw [show 4*(a/2) = a*2 by omega,pow_mul,hneg]; norm_num
  have hkd := orderOf_dvd_of_pow_eq_one ha2
  rw [hk] at hkd
  have hkdiv : k ∣ a/2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hkd
  have hq1 : 4*k ∣ q-1 := hk ▸ ZMod.orderOf_dvd_card_sub_one hne0
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz] at hq1
    have := hq.two_le
    omega
  have hk1 : k ≠ 1 := by
    intro h1
    have hor : orderOf (2 : ZMod q) = 4 := by simpa [h1] using hk
    have hz := pow_mod_orderOf (2 : ZMod q) a
    rw [hor,ha,hneg] at hz
    apply hne
    apply (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp
    apply (ZMod.natCast_eq_zero_iff 5 q).mp
    change (((2^2+1 : ℕ) : ZMod q)) = 0
    push_cast
    linear_combination hz
  exact ⟨k,hkdiv,by omega,hk,hq1⟩

private theorem subSeed {u d : ℕ} (hu : u % 2 = 1) (hd : d ∣ u) :
    4^d+1 ∣ 2^(2*u)+1 := by
  obtain ⟨j,rfl⟩ := hd
  have hj : Odd j := by
    rw [Nat.odd_iff]
    by_contra hn
    have : j%2 = 0 := by omega
    rw [Nat.mul_mod,this] at hu
    simp at hu
  rw [pow_mul, show (2:ℕ)^2 = 4 by decide, pow_mul]
  exact hj.nat_add_dvd_pow_add_pow (4^d) 1 |>.trans (by simp)

private theorem obstruction (d q : ℕ)
    (cert : q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q % 3 = 2 ∧
      q ∣ 4^d+1 ∧ (4^d+1)/(5*q) ∣ 4^d+1 ∧
      ((4^d+1)/(5*q)) % 3 = 2 ∧ ¬ 2 ∣ (4^d+1)/(5*q) ∧
      ¬ 5 ∣ (4^d+1)/(5*q) ∧ ¬ q ∣ (4^d+1)/(5*q)) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p ≠ 2 ∧ r ≠ 2 ∧
      p ≠ 5 ∧ r ≠ 5 ∧ p % 3 = 2 ∧ r % 3 = 2 ∧ p ∣ 4^d+1 ∧ r ∣ 4^d+1 := by
  obtain ⟨qp,q2,q5,q3,qs,cs,c3,c2,c5,cq⟩ := cert
  obtain ⟨r,rp,rd,r3⟩ := exists_prime_dvd_mod3_two _ c3
  exact ⟨q,r,qp,rp,fun h => cq (h ▸ rd),q2,fun h => c2 (h ▸ rd),
    q5,fun h => c5 (h ▸ rd),q3,r3,qs,rd.trans cs⟩

set_option maxRecDepth 8000 in
private theorem fourIndices (d : ℕ) (hd : d = 307 ∨ d = 409 ∨ d = 433 ∨ d = 499) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p ≠ 2 ∧ r ≠ 2 ∧
      p ≠ 5 ∧ r ≠ 5 ∧ p % 3 = 2 ∧ r % 3 = 2 ∧ p ∣ 4^d+1 ∧ r ∣ 4^d+1 := by
  rcases hd with rfl|rfl|rfl|rfl
  · exact obstruction 307 1229 (by decide +kernel)
  · exact obstruction 409 1637 (by decide +kernel)
  · exact obstruction 433 1733 (by decide +kernel)
  · exact obstruction 499 1997 (by decide +kernel)

private theorem noBadIndex {n z u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (lo : 11 ≤ z) (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm : padicValNat 2 n % 4 = 2) (ha : padicValNat 2 n = 2*u) :
    ∀ d : ℕ, d = 307 ∨ d = 409 ∨ d = 433 ∨ d = 499 → ¬ d ∣ u := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨-,S2,S3,-⟩ := facts hP (prime_dvd_prime_pow hz) E
  have seed (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hnz : q ≠ z) (hd : q ∣ 2^(padicValNat 2 n)+1) : q ∈ P :=
    S2 q hq h2 (by simpa using hnz) hd
  have five := seed 5 (by decide) (by decide) (by omega) (five_dvd_two_pow_add_one hm)
  have only (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) (p3 : p % 3 = 2)
      (hd : p ∣ 2^(padicValNat 2 n)+1) : p = z := by
    by_contra hnz
    exact p5 (S3 3 (by decide) (by decide) (by simpa using (show 3 ≠ z by omega))
      p (seed p hp p2 hnz hd) 5 five (by omega) (by decide))
  intro d hd hdu
  have liftD := subSeed (u := u) (by omega) hdu
  rw [← ha] at liftD
  obtain ⟨p,r,hp,hr,hne,p2,r2,p5,r5,p3,r3,pd,rd⟩ := fourIndices d hd
  exact hne ((only p hp p2 p5 p3 (pd.trans liftD)).trans (only r hr r2 r5 r3 (rd.trans liftD)).symm)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem smallTable (k : Fin 525) (h : 283 ≤ k.val) (hp : k.val.Prime)
    (ht : k.val % 8 = 1 ∨ k.val % 8 = 3) (hq : (4*k.val+1).Prime) :
    k.val = 307 ∨ k.val = 409 ∨ k.val = 433 ∨ k.val = 499 := by
  have table : ∀ j : Fin 525, 283 ≤ j.val → j.val.Prime →
      (j.val % 8 = 1 ∨ j.val % 8 = 3) → (4*j.val+1).Prime →
      j.val = 307 ∨ j.val = 409 ∨ j.val = 433 ∨ j.val = 499 := by decide +kernel
  exact table k h hp ht hq

theorem largeSeed {u a q : ℕ} (hm : a % 4 = 2) (ha : a = 2*u)
    (idx : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p%8=1 ∨ p%8=3))
    (bad : ∀ d : ℕ, d = 307 ∨ d = 409 ∨ d = 433 ∨ d = 499 → ¬ d ∣ u)
    (hp : q.Prime) (hne : q ≠ 5) (hd : q ∣ 2^a+1) : 2100 ≤ q := by
  by_contra! hlt
  obtain ⟨k,hk,hk1,-,hq⟩ := order_shape hm hp hd hne
  rw [show a/2 = u by omega] at hk
  let r := k.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrk : r ∣ k := Nat.minFac_dvd k
  have hru := hrk.trans hk
  obtain ⟨hlo,hres⟩ := idx r hr hru
  have h4 : 4*r ∣ q-1 := (Nat.mul_dvd_mul_left 4 hrk).trans hq
  obtain ⟨j,hj⟩ := h4
  have qlo := hp.two_le
  have j1 : j = 1 := by
    by_contra hj1
    have jp : j ≠ 0 := by rintro rfl; simp at hj; omega
    have : 2 ≤ j := by omega
    have H := Nat.mul_le_mul hlo this
    rw [Nat.mul_assoc] at hj
    omega
  rw [j1,mul_one] at hj
  have hqeq : q = 4*r+1 := by omega
  have hlist := smallTable ⟨r,by omega⟩ hlo hr hres (hqeq ▸ hp)
  exact bad r hlist hru

set_option maxRecDepth 5000 in
private theorem sharpSeed {u a q : ℕ} (hm : a % 4 = 2) (ha : a = 2*u)
    (idx : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p%8=1 ∨ p%8=3))
    (hp : q.Prime) (hne : q ≠ 5) (hd : q ∣ 2^a+1) (res : q%3=1) : 4549 ≤ q := by
  by_contra! hlt
  obtain ⟨k,hk,hk1,-,hq⟩ := order_shape hm hp hd hne
  rw [show a/2 = u by omega] at hk
  let r := k.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrk : r ∣ k := Nat.minFac_dvd k
  obtain ⟨hlo,hres⟩ := idx r hr (hrk.trans hk)
  obtain ⟨j,hj⟩ := (Nat.mul_dvd_mul_left 4 hrk).trans hq
  have qlo := hp.two_le
  have hj5 : j < 5 := by
    by_contra! hj5
    have H := Nat.mul_le_mul hlo hj5
    rw [Nat.mul_assoc] at hj
    omega
  have hr3 : r%3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hj3 : j=3 := by
    have d3 : 3 ∣ (4*r)*j := by omega
    rcases (by decide : Nat.Prime 3).dvd_mul.mp d3 with left | right
    · rcases (by decide : Nat.Prime 3).dvd_mul.mp left with h | h
      · exact False.elim ((by decide : ¬3 ∣ 4) h)
      · exact False.elim (hr3 (Nat.mod_eq_zero_of_dvd h))
    · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
      omega
  rw [hj3] at hj
  have hqeq : q=12*r+1 := by omega
  have T : ∀ v : Fin 379, 283 ≤ v.val → v.val.Prime → (v.val%8=1 ∨ v.val%8=3) →
    ¬ (12*v.val+1).Prime := by decide +kernel
  exact T ⟨r,by omega⟩ hlo hr hres (hqeq ▸ hp)

private theorem core_order {q e z : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (he : e % 8 = 0) (hd : q ∣ 1+z^e) :
    orderOf ((z : ZMod q)^(e/8)) = 16 ∧ 16 ∣ q-1 := by
  have : Fact q.Prime := ⟨qp⟩
  let u := (z : ZMod q) ^ (e/8)
  have hneg : u^8 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (1+z^e) q).mpr hd
    push_cast at hz
    rw [add_comm] at hz
    change ((z : ZMod q) ^ (e/8))^8 = -1
    rw [←pow_mul,show e/8*8=e by omega]
    exact eq_neg_of_add_eq_zero_left hz
  have u0 : u ≠ 0 := by intro e0; rw [e0,zero_pow (by decide : 8 ≠ 0)] at hneg; simp at hneg
  have not1 : u^(2^3) ≠ 1 := by
    change u^8 ≠ 1
    rw [hneg]
    intro h
    have hz : (2 : ZMod q) = 0 := by linear_combination -h
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz)))
  have fin : u^(2^(3+1)) = 1 := by
    change u^(8*2)=1
    rw [pow_mul,hneg]; norm_num
  have hord : orderOf u = 16 := orderOf_eq_prime_pow not1 fin
  exact ⟨hord,hord ▸ ZMod.orderOf_dvd_card_sub_one u0⟩


private theorem oddOrder {q z e L : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (he : e%8=0) (hL : Odd L) (hpow : (z^(8*L))%q=1) : ¬ q ∣ 1+z^e := by
  have : Fact q.Prime := ⟨qp⟩
  intro hdiv
  have hZ := (ZMod.natCast_eq_zero_iff (1+z^e) q).mpr hdiv
  push_cast at hZ
  have hneg : (z : ZMod q)^e = -1 := by linear_combination hZ
  have hbase : (z : ZMod q)^(8*L) = 1 := by
    have h := (ZMod.natCast_mod (z^(8*L)) q)
    rw [hpow] at h
    push_cast at h
    exact h.symm
  have h1 : ((z : ZMod q)^e)^L = 1 := by
    rw [← pow_mul, show e*L=(8*L)*(e/8) by
      have h : e=8*(e/8) := by omega
      conv_lhs => rw [h]
      ring, pow_mul,hbase,one_pow]
  rw [hneg,hL.neg_one_pow] at h1
  have h2 : (2 : ZMod q)=0 := by linear_combination -h1
  exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem shortCore {p : ℕ} (pr : p.Prime) (lo : 103 ≤ p) (hi : p < 4549)
    (res : p%3=1) (thirteen : 13 ∣ p+1) (sixteen : 16 ∣ p-1) :
    p=337 ∨ p=2833 ∨ p=3457 := by
  obtain ⟨k,hk⟩ := thirteen
  have h : p=13*k-1 := by omega
  have table : ∀ k : Fin 351, let t := 13*k.val-1
      103 ≤ t → t < 4549 → t%3=1 → 16 ∣ t-1 → t.Prime → t=337 ∨ t=2833 ∨ t=3457 := by decide +kernel
  exact h ▸ table ⟨k,by omega⟩ (h ▸ lo) (h ▸ hi) (h ▸ res) (h ▸ sixteen) (h ▸ pr)

private theorem noSmallCore {P : Finset ℕ} {z p e : ℕ} (loz : 11 ≤ z)
    (chi : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ∀ b ∈ P, q ∣ b+1 → q ∈ P)
    (stop5 : ∀ b ∈ P, ¬5 ∣ b+1)
    (stop7 : z ≠ 13 → ∀ b ∈ P, b ≠ 13 → ¬7 ∣ b+1)
    (sq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ∀ b ∈ P, ¬q*q ∣ b+1)
    (pr : p.Prime) (pm : p ∈ P) (lo : 103 ≤ p) (hi : p < 4549)
    (res : p%3=1) (thirteen : 13 ∣ p+1) (he : e%8=0) : ¬p ∣ 1+z^e := by
  intro hd
  obtain ⟨-,order⟩ := core_order pr (by omega) he hd
  rcases shortCore pr lo hi res thirteen order with rfl|rfl|rfl
  · have hz : z=13 := by
      by_contra h
      exact sq 13 (by decide) (by decide) (Ne.symm h) _ pm (by decide)
    subst z
    exact oddOrder (L:=21) pr (by decide) he (by decide) (by decide +kernel) hd
  · have hz : z=109 := by
      by_contra h
      have h109 := chi 109 (by decide) (by decide) (Ne.symm h) _ pm (by decide)
      exact stop5 _ h109 (by decide)
    subst z
    exact oddOrder (L:=177) pr (by decide) he (by decide) (by decide +kernel) hd
  · by_cases h : z=19
    · exact stop7 (by omega) _ pm (by decide) (by decide)
    · have h19 := chi 19 (by decide) (by decide) (Ne.symm h) _ pm (by decide)
      exact stop5 _ h19 (by decide)

theorem geometry {n z u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (lo : 11 ≤ z) (hi : z < 2100) (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 8 = 0) (hm : padicValNat 2 n % 4 = 2)
    (ha : padicValNat 2 n = 2*u)
    (idx : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p%8=1 ∨ p%8=3)) (h13 : 13 ∣ n) :
    (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≠ z → 103 ≤ p → p < 4549 →
      13 ∣ p+1 → (∃ t : ℕ,
  t.Prime ∧ t ∣ n ∧ t ≠ z ∧ p ∣ t+1 ∧ 2*p ≤ t+1) := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  let a := padicValNat 2 n
  let e := n.factorization z
  have mem (p : ℕ) (pr : p.Prime) (p2 : p ≠ 2) (pz : p ≠ z) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,
      by simpa using pz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p at E
  obtain ⟨S1,S2,S3,S4,S5,S6,-⟩ := facts hP (prime_dvd_prime_pow hz) E
  have bad := noBadIndex hn hz lo uniq hm ha
  have weak (q : ℕ) (hq : q.Prime) (h5 : q ≠ 5) (hd : q ∣ 2^a+1) := largeSeed hm ha idx bad hq h5 hd
  have zn : ¬ z ∣ 2^a+1 := fun h => (Nat.not_le_of_gt hi) (weak z hz (by omega) h)
  have h5a := five_dvd_two_pow_add_one hm
  have five : 5 ∈ P := S2 5 (by decide) (by decide) (by simpa using (show 5 ≠ z by omega)) h5a
  have mod3 (q : ℕ) (hq : q.Prime) (qm : q ∈ P) (q5 : q ≠ 5) (q3 : q ≠ 3) : q%3=1 := by
    by_contra h
    have hn0 : q%3≠0 := fun hh => q3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp (Nat.dvd_of_mod_eq_zero hh)).symm
    exact q5 (S3 3 (by decide) (by decide) (by simpa using (show 3 ≠ z by omega)) q qm 5 five (by omega) (by decide))
  have strong (q : ℕ) (hq : q.Prime) (h5 : q ≠ 5) (hd : q ∣ 2^a+1) : 4549 ≤ q ∧ q%12=1 := by
    have lower := weak q hq h5 hd
    have qm := S2 q hq (by omega) (by simpa using (show q ≠ z by omega)) hd
    have res := mod3 q hq qm h5 (by omega)
    obtain ⟨k,-,-,-,hk⟩ := order_shape hm hq hd h5
    have h4 : 4 ∣ q-1 := (dvd_mul_right 4 k).trans hk
    exact ⟨sharpSeed hm ha idx hq h5 hd res, by omega⟩
  constructor
  · refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,strong,bad,?_⟩
    · intro q hq d
      have hd : q ∣ 2^a+1 := (dvd_mul_right q q).trans d
      by_cases h5 : q=5
      · subst q
        exact S5 _ hq (by decide) (by simpa using (show 5 ≠ z by omega)) d
      have lower := weak q hq h5 hd
      exact S5 q hq (by omega) (by simpa using (show q ≠ z by omega)) d
    · have hd : z^e ∣ (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) := by rw [E]; exact ((dvd_mul_left _ _)).mul_right _
      have hcop : Nat.Coprime (z^e) ((2^a+1)*(1+z^e)) :=
        ((hz.coprime_iff_not_dvd.mpr zn).pow_left e).mul_right (by simp)
      have h := hcop.dvd_of_dvd_mul_left hd
      have eqP : P = (n.primeFactors.erase 2).erase z := by ext p; simp [P, and_comm]
      rw [eqP] at h
      exact h
  · intro p pr pd pz pl ph div13
    have pm := mem p pr (by omega) pz pd
    have ch (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ z) :=
      S1 q qp q2 (by simpa using qz)
    have stop5 (b : ℕ) (bm : b ∈ P) := S4 5 (by decide) (by decide) (by simpa using (show 5 ≠ z by omega)) h5a b bm
    have stop7 (nz : z ≠ 13) (b : ℕ) (bm : b ∈ P) (b13 : b ≠ 13) (dd : 7 ∣ b+1) : False :=
      b13 (S3 7 (by decide) (by decide) (by simpa using (show 7 ≠ z by omega)) b bm 13
        (mem 13 (by decide) (by decide) nz.symm h13) dd (by decide))
    have sq (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ z) := S6 q qp q2 (by simpa using qz)
    have noncore := noSmallCore lo ch stop5 stop7 sq pr pm pl ph (mod3 p pr pm (by omega) (by omega)) div13 he
    have hdiv : p ∣ 2^(a+1)*z^e*∏ t ∈ P, t := (Finset.dvd_prod_of_mem (fun t : ℕ => t) pm).mul_left _
    rw [← E] at hdiv
    rcases pr.dvd_mul.mp hdiv with left | right
    · rcases pr.dvd_mul.mp left with seed | core
      · exact False.elim ((Nat.not_le_of_gt ph) (strong p pr (by omega) seed).1)
      · exact False.elim (noncore core)
    obtain ⟨t,tm,dt⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp right
    have tprime := (hP t tm).1
    have tn2 := (hP t tm).2
    have td := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp tm).1)
    have tz : t ≠ z := by simpa using (Finset.mem_filter.mp tm).2
    refine ⟨t,tprime,td,tz,dt,?_⟩
    obtain ⟨k,hk⟩ := dt
    have tk : k ≠ 1 := by
      intro h
      rw [h,mul_one] at hk
      have ot := (tprime.odd_of_ne_two tn2)
      have op := pr.odd_of_ne_two (by omega)
      rw [Nat.odd_iff] at ot op
      omega
    have k0 : k ≠ 0 := by rintro rfl; simp at hk
    have hle := Nat.mul_le_mul_left p (show 2≤k by omega)
    omega


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 103 ≤ p ∧ p < 4549 ∧ 13 ∣ p+1 ∧ (∃ t : ℕ,
  t.Prime ∧ t ∣ n ∧ t ≠ z ∧ p ∣ t+1 ∧ 2*p ≤ t+1)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 4549 ≤ p ∧ 13 ∣ p+1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ z → 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1.H1 := by
  rintro ⟨A,small⟩ ⟨B,large⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13 u hu ha idx supplied
  obtain ⟨info,parents⟩ := geometry hn hz lo hi uniq he hm ha idx h13
  by_cases short : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 103 ≤ p ∧ p < 4549 ∧ 13 ∣ p+1
  · obtain ⟨p,pr,pd,pz,pl,ph,div13⟩ := short
    exact (small n hn z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13 u hu ha idx info
      ⟨p,pr,pd,pz,pl,ph,div13,parents p pr pd pz pl ph div13⟩).trans (le_max_left A B)
  · have allLarge (p : ℕ) (pr : p.Prime) (pd : p ∣ n) (pz : p ≠ z) (pl : 103 ≤ p) (dd : 13 ∣ p+1) :
        4549 ≤ p := by
      by_contra! h
      exact short ⟨p,pr,pd,pz,pl,h,dd⟩
    obtain ⟨p,pr,pd,pz,pl,dd⟩ := supplied
    exact (large n hn z hz lo hi uniq he hm h20 h28 h3 h5 h7 h13 u hu ha idx info
      ⟨p,pr,pd,pz,allLarge p pr pd pz pl dd,dd⟩ allLarge).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1
