import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1
import Mathlib

/-! The 17-adic accounting and 577 shift on a thirteen-prime profile appear in sobrien032 PR 68774. The simple-prime ledger and exclusions at dyadic levels 6, 7 and 8 are due to rudyschnare-tech PR 88579. This reduction counts distinct unit-valued sources across the full assignment and separates the presence of a new large multiple of 17 squared from growth in both the donor count and binary exponent. -/
namespace BootstrapSeventeen


theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

theorem ud_one_add_dvd {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors) :
    1 + z ^ n.factorization z ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hz

theorem ud_pow_add_one_dvd {n z K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hK : n.factorization z % (2 * K) = K) : z ^ K + 1 ∣ 2 * n := by
  have hdm := Nat.div_add_mod (n.factorization z) (2 * K)
  rw [hK] at hdm
  have he : n.factorization z = K * (2 * (n.factorization z / (2 * K)) + 1) := by
    nth_rewrite 1 [← hdm]
    ring
  have hodd : Odd (2 * (n.factorization z / (2 * K)) + 1) := odd_two_mul_add_one _
  have h := hodd.nat_add_dvd_pow_add_pow (z ^ K) 1
  rw [one_pow, ← pow_mul, ← he, add_comm (z ^ n.factorization z) 1] at h
  exact h.trans (ud_one_add_dvd hn hz)

theorem ledger3s_kill {n z s d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz3 : z ≠ 3) (hs : s.Prime) (hs2 : s ≠ 2)
    (hs3 : s % 3 = 2) (hsn : s ∣ n) (hsz : s ≠ z) (hd : d ∣ 2 * n) (hd3 : d % 3 = 2)
    (hd2 : d % 2 = 1) (hds : ¬ s ∣ d) (hdz : ¬ z ∣ d) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨r, hr, hrd, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d hd3
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hrd.trans hd)
  have hrs : r ≠ s := by
    rintro rfl
    exact hds hrd
  have hrz : r ≠ z := by
    rintro rfl
    exact hdz hrd
  obtain ⟨-, hsimple⟩ := simple_of_unique_repeated hn0 hS
  have hsmem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs, hsn, hn0⟩
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hvs : n.factorization s = 1 := hsimple s hsmem hs2 hsz
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({s, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hsmem
    · exact hrmem
  have hpd : (1 + s ^ n.factorization s) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hrs), hprod] at h
    exact h
  rw [hvs, hvr, pow_one, pow_one] at hpd
  have h3s : 3 ∣ 1 + s := by omega
  have h3r : 3 ∣ 1 + r := by omega
  have h9 : 3 * 3 ∣ (1 + s) * (1 + r) := Nat.mul_dvd_mul h3s h3r
  have h9n : 3 ^ 2 ∣ n := by
    have h := h9.trans hpd
    rw [show 3 * 3 = 3 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz3 ((hS 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩).symm



theorem successor {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (hq : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (hqdiv : q ∣ 2*n)
    (hr : r ∣ q+1) : r ∣ 2*n := by
  have qn := ((Nat.coprime_primes hq Nat.prime_two).mpr q2).dvd_of_dvd_mul_left hqdiv
  have qm := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
  have eq := (simple_of_unique_repeated hn.2.ne' hS).2 q qm q2 q17
  have hd := ud_one_add_dvd hn qm
  rw [eq, pow_one, Nat.add_comm] at hd
  exact hr.trans hd

theorem forbidden {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) (h11 : 11 ∣ n)
    (hd : q ∣ 2*n) (h3 : q % 3 = 2) (ho : q % 2 = 1)
    (n11 : ¬11 ∣ q) (n17 : ¬17 ∣ q) : False :=
  ledger3s_kill hn hS (by decide) (by decide) (by decide) (by decide) h11 (by decide) hd h3 ho n11 n17

end BootstrapSeventeen

namespace BootstrapRootSuppliers

theorem seed_order {q b k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (root : q ∣ b^(2^k)+1) : 2^(k+1) ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have different : (-1 : ZMod q) ≠ 1 := by
    intro e
    have two : (2 : ZMod q) = 0 := by linear_combination -e
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast two)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) h2)
  have negative : (b : ZMod q)^(2^k) = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ q).mpr root
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have ord : orderOf (b : ZMod q) = 2^(k+1) :=
    orderOf_eq_prime_pow (p := 2) (n := k) (by rw [negative]; exact different)
      (by rw [pow_succ (2 : ℕ), pow_mul, negative]; norm_num)
  have ne : (b : ZMod q) ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by positivity)] at negative
    exact one_ne_zero (neg_eq_zero.mp negative.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one ne


theorem seed_power {q b e k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hd : 2^k ∣ e) (hr : q ∣ b^e+1) : 2^(k+1) ∣ q-1 := by
  obtain ⟨m,rfl⟩ := hd
  apply seed_order (b := b^m) hp hq
  simpa [← pow_mul, Nat.mul_comm m] using hr

end BootstrapRootSuppliers

namespace BootstrapValuation

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

theorem binary_block {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : n.factorization 2 % (2*k) = k) : 2^k+1 ∣ 2*n :=
  BootstrapSeventeen.ud_pow_add_one_dvd hn
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩) h

theorem excludes_factor {n k d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (h11 : 11 ∣ n)
    (ha : n.factorization 2 % (2*k) = k) (hd : d ∣ 2^k+1)
    (bad : d % 3 = 2 ∧ d % 2 = 1 ∧ ¬11 ∣ d ∧ ¬17 ∣ d) : False :=
  BootstrapSeventeen.forbidden hn hs h11 (hd.trans (binary_block hn ha))
    bad.1 bad.2.1 bad.2.2.1 bad.2.2.2

theorem no_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (h11 : 11 ∣ n)
    (ha : n.factorization 2 % 8 = 4) : ¬17 ∣ n.factorization 2 := by
  intro h17
  exact excludes_factor (k:=68) (d:=354689) hn hs h11 (by omega) (by decide) (by decide)

theorem binary_value {a : ℕ} (ha : a % 8 = 4) (h17 : ¬17 ∣ a) :
    (2^a+1).factorization 17 = 1 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let k := 2*(a/8)+1
  have shape : a=4*k := by dsimp [k]; omega
  have odd : Odd k := ⟨a/8,rfl⟩
  have nk : ¬17 ∣ k := fun h => h17 (shape ▸ dvd_mul_of_dvd_right h 4)
  have lift := padicValNat.pow_add_pow (p:=17) (x:=16) (y:=1)
    (by decide : Odd 17) (by decide) (by decide) odd
  rw [one_pow, padicValNat.eq_zero_of_not_dvd nk, add_zero] at lift
  rw [Nat.factorization_def _ (by decide : Nat.Prime 17),shape,pow_mul]
  exact lift.trans (padicValNat.self (by decide : 1 < 17))

theorem ordinary_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (h11 : 11 ∣ n)
    (ha : n.factorization 2 % 8 = 4) :
    1 + ∑ q ∈ (n.primeFactors.erase 2).erase 17, (q+1).factorization 17 = n.factorization 17 := by
  obtain ⟨h17,simple⟩ := BootstrapSeventeen.simple_of_unique_repeated hn.2.ne' hs
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have m17 : 17 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h17,hn.2.ne'⟩⟩
  let B := fun q : ℕ => (1+q^n.factorization q).factorization 17
  have H := congrArg (fun x : ℕ => x.factorization 17) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 17 = (2*n).factorization 17 at H
  rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17 ∣ 2),zero_add] at H
  change ∑ q ∈ n.primeFactors, B q = n.factorization 17 at H
  rw [←Finset.sum_erase_add _ _ m2,←Finset.sum_erase_add _ _ m17] at H
  have b2 : B 2 = 1 := by
    dsimp [B]; rw [Nat.add_comm]; exact binary_value ha (no_seventeen hn hs h11 ha)
  have epos := (by decide : Nat.Prime 17).factorization_pos_of_dvd hn.2.ne' h17
  have powdiv := dvd_pow_self 17 epos.ne'
  have b17 : B 17 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    omega)
  have rest : ∑ q ∈ (n.primeFactors.erase 2).erase 17, B q =
      ∑ q ∈ (n.primeFactors.erase 2).erase 17, (q+1).factorization 17 := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨q17,hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨q2,qn⟩ := Finset.mem_erase.mp hm
    simp only [B, simple q qn q2 q17, pow_one, Nat.add_comm 1 q]
  rw [b2,b17,rest] at H
  omega

/-- A simple ordinary prime has at most one ordinary supplier. -/
theorem unique_source {n q s c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (pc : c.Prime) (c2 : c≠2) (c17 : c≠17)
    (ps : s.Prime) (s2 : s≠2) (s17 : s≠17) (sn : s ∣ n)
    (hq : q ∈ n.primeFactors) (q2 : q ≠ 2) (q17 : q ≠ 17) (hd : c ∣ q+1) (ds : c ∣ s+1) : q=s := by
  obtain ⟨h17,simple⟩ := BootstrapSeventeen.simple_of_unique_repeated hn.2.ne' hs
  have m17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h17,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn m17 (by decide) simple
  have F := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  apply F.2.2.1 c pc c2 (by simpa using c17) q _ s _ hd ds
  · simpa only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton] using And.intro (And.intro q2 hq) q17
  · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨s2,Nat.mem_primeFactors.mpr
      ⟨ps,sn,hn.2.ne'⟩⟩,by simpa using s17⟩

/-- Every ordinary prime of the support that is one modulo four supplies an even
number of copies of 17, regardless of its other successor factors. -/
theorem even_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (h11 : 11 ∣ n) (h43 : 43 ∣ n)
    (hq : q ∈ n.primeFactors) (q17 : q ≠ 17) (hq4 : q%4=1) :
    (q+1).factorization 17 % 2 = 0 := by
  have prime := Nat.prime_of_mem_primeFactors hq
  have qn := Nat.dvd_of_mem_primeFactors hq
  have q2n : q ∣ 2*n := dvd_mul_of_dvd_right qn 2
  have not11 : ¬11 ∣ q+1 := fun h => (show q≠43 by omega) (unique_source hn hs (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide) (by decide) h43 hq (by omega) q17 h (by decide))
  have nq3 : ¬3 ∣ q := fun h => (show 3≠q by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h)
  have nq11 : ¬11 ∣ q := fun h => (show 11≠q by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp h)
  have nq17 : ¬17 ∣ q := fun h => q17 ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp h).symm
  have qr : q%3=1 := by
    by_contra hv
    exact BootstrapSeventeen.forbidden hn hs h11 q2n (by omega) (by omega) nq11 nq17
  let u := (q+1)/2
  have qu : q+1=2*u := by dsimp [u]; omega
  have uodd : u%2=1 := by dsimp [u]; omega
  have ur : u%3=1 := by omega
  have jval : (q+1).factorization 17 = u.factorization 17 := by
    rw [qu,Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17∣2),zero_add]
  rw [jval]
  let D := ordCompl[17] u
  have splitD : 17^(u.factorization 17)*D = u := Nat.ordProj_mul_ordCompl_eq_self u 17
  have Ddu : D ∣ u := ⟨_,splitD.symm.trans (Nat.mul_comm _ _)⟩
  have Ddq : D ∣ q+1 := qu ▸ dvd_mul_of_dvd_right Ddu 2
  have Do : D%2=1 := by
    by_contra h
    have even : 2 ∣ D := by omega
    have := even.trans Ddu
    omega
  have D17 : ¬17 ∣ D := Nat.not_dvd_ordCompl (by decide) (by omega)
  have D11 : ¬11 ∣ D := fun h => not11 (h.trans Ddq)
  have D2n := Ddq.trans (BootstrapSeventeen.successor hn hs prime (by omega) q17 q2n (dvd_refl (q+1)))
  by_contra j
  have par : u.factorization 17 = 2*(u.factorization 17/2)+1 := by omega
  have base : 17^(u.factorization 17)%3=2 := by
    nth_rewrite 1 [par]
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have Dr : D%3=2 := by
    have z := congrArg (fun m : ℕ => m%3) splitD
    change (17^(u.factorization 17)*D)%3 = u%3 at z
    rw [Nat.mul_mod,base,ur] at z
    omega
  exact BootstrapSeventeen.forbidden hn hs h11 D2n Dr Do D11 D17

/-- A prime missed by both initial blocks must be supplied by a larger ordinary prime. -/
theorem predecessor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) (hq : q ∈ n.primeFactors)
    (q2 : q≠2) (b : ¬q ∣ 2^n.factorization 2+1) (z : ¬q ∣ 17^n.factorization 17+1) :
    ∃ p ∈ n.primeFactors, p≠2 ∧ p≠17 ∧ q ∣ p+1 ∧ 2*q ≤ p+1 := by
  have pq := Nat.prime_of_mem_primeFactors hq
  have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
  rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  obtain ⟨p,hp,source⟩ := (pq.prime.dvd_finsetProd_iff _).mp hd
  have p2 : p≠2 := by rintro rfl; exact b (Nat.add_comm _ _ ▸ source)
  have p17 : p≠17 := by rintro rfl; exact z (Nat.add_comm _ _ ▸ source)
  have simpP := (BootstrapSeventeen.simple_of_unique_repeated hn.2.ne' hs).2 p hp p2 p17
  rw [simpP,pow_one,Nat.add_comm] at source
  have odd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two p2
  have even : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := odd; omega
  have both := ((Nat.coprime_primes Nat.prime_two pq).mpr q2.symm).mul_dvd_of_dvd_of_dvd even source
  exact ⟨p,hp,p2,p17,source,Nat.le_of_dvd (by omega) both⟩

theorem small_prime {q : ℕ} (prime : q.Prime) (q4 : q%4=3) (d17 : 17∣q+1) (size : q<1087) :
    q=67 ∨ q=271 ∨ q=883 ∨ q=1019 := by
  have d4 : 4∣q+1 := by omega
  obtain ⟨k,hk⟩ := (by decide : Nat.Coprime 4 17).mul_dvd_of_dvd_of_dvd d4 d17
  have cases : q=67 ∨ q=135 ∨ q=203 ∨ q=271 ∨ q=339 ∨ q=407 ∨ q=475 ∨ q=543 ∨ q=611 ∨ q=679 ∨ q=747 ∨ q=815 ∨ q=883 ∨ q=951 ∨ q=1019 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim ((by norm_num : ¬Nat.Prime 135) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 203) prime)
  · exact Or.inr (Or.inl rfl)
  · exact False.elim ((by norm_num : ¬Nat.Prime 339) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 407) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 475) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 543) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 611) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 679) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 747) prime)
  · exact False.elim ((by norm_num : ¬Nat.Prime 815) prime)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact False.elim ((by norm_num : ¬Nat.Prime 951) prime)
  · exact Or.inr (Or.inr (Or.inr rfl))

end BootstrapValuation

namespace BootstrapConcentration


theorem mem_T {q n : ℕ} (h : q∈(((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577)) :
    q∈n.primeFactors ∧ q≠2 ∧ q≠17 ∧ q≠67 ∧ q≠271 ∧ q≠577 := by
  simp only [Finset.mem_erase] at h
  exact ⟨h.2.2.2.2.2,h.2.2.2.2.1,h.2.2.2.1,h.2.2.1,h.2.1,h.1⟩

theorem erase_cap (F : Finset ℕ) (r : ℕ) :
    ∑ q ∈ F, ((q+1 : ℕ).factorization 17) ≤ (∑ q ∈ F.erase r, ((q+1 : ℕ).factorization 17))+((r+1 : ℕ).factorization 17) := by
  by_cases h : r∈F
  · rw [Finset.sum_erase_add _ _ h]
  · simp [Finset.erase_eq_of_notMem h]

theorem reserved (n : ℕ) : ∑ q ∈ ((n.primeFactors.erase 2).erase 17), ((q+1 : ℕ).factorization 17) ≤ (∑ q ∈ (((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), ((q+1 : ℕ).factorization 17))+4 := by
  have h1 := erase_cap (((n.primeFactors.erase 2).erase 17)) 67
  have h2 := erase_cap ((((n.primeFactors.erase 2).erase 17)).erase 67) 271
  have h3 := erase_cap (((((n.primeFactors.erase 2).erase 17)).erase 67).erase 271) 577
  have j67 : ((67+1 : ℕ).factorization 17)=1 := by decide +kernel
  have j271 : ((271+1 : ℕ).factorization 17)=1 := by decide +kernel
  have j577 : ((577+1 : ℕ).factorization 17)=2 := by decide +kernel
  omega

set_option maxHeartbeats 1800000 in
theorem high_source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) (h11 : 11∣n)
    (qt : q∈(((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577)) (high : 2≤((q+1 : ℕ).factorization 17)) : 2311≤q ∧ 289∣q+1 := by
  obtain ⟨qm,q2,_,_,_,q577⟩ := mem_T qt
  have pq := Nat.prime_of_mem_primeFactors qm
  have sq : 17^2 ∣q+1 := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization
    (k:=2) (n:=q+1) (Nat.succ_ne_zero q)).mpr high
  have even : 2∣q+1 := by obtain ⟨k,h⟩ := pq.odd_of_ne_two q2; clear * - h; omega
  have twice : 578∣q+1 := (by decide : Nat.Coprime 2 289).mul_dvd_of_dvd_of_dvd even sq
  refine ⟨?_,sq⟩
  by_contra! small
  have choices : q=577 ∨ q=1155 ∨ q=1733 := by clear * - twice small; omega
  rcases choices with h|h|h
  · exact q577 h
  · subst q; exact (by norm_num : ¬Nat.Prime 1155) pq
  · subst q
    exact BootstrapSeventeen.forbidden hn hs h11 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors qm) 2)
      (by decide) (by decide) (by decide) (by decide)

theorem low_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) (h11 : 11∣n)
    (ha : n.factorization 2%8=4) (low : ∀ q∈(((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), ((q+1 : ℕ).factorization 17)≤1) :
    n.factorization 17 ≤ (((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card+5 := by
  have count : ∑ q ∈ (((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), ((q+1 : ℕ).factorization 17) = (((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card := by
    calc
      _ = ∑ q ∈ (((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), (if ((q+1 : ℕ).factorization 17)=1 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        have := low q hq
        split <;> omega
      _ = _ := by simp
  have cap := reserved n
  have eq := BootstrapValuation.ordinary_budget hn hs h11 ha
  change 1+∑ q ∈ ((n.primeFactors.erase 2).erase 17), ((q+1 : ℕ).factorization 17) = n.factorization 17 at eq
  omega

theorem donor_shape {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) (h11 : 11∣n) (h43 : 43∣n)
    (ha : 2∣n.factorization 2) (he : 2∣n.factorization 17) (qd : q∈((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))) :
    883≤q ∧ q%4=3 ∧ (¬q∣2^n.factorization 2+1) ∧ (¬q∣17^n.factorization 17+1) ∧
     ∃ p ∈ n.primeFactors, p≠2 ∧ p≠17 ∧ q∣p+1 ∧ 2*q≤p+1 := by
  obtain ⟨qt,val⟩ := Finset.mem_filter.mp qd
  obtain ⟨qm,q2,q17,q67,q271,_⟩ := mem_T qt
  have pq := Nat.prime_of_mem_primeFactors qm
  change (q+1).factorization 17=1 at val
  have no1 : q%4≠1 := fun h => by have := BootstrapValuation.even_supplier hn hs h11 h43 qm q17 h; omega
  have q4 : q%4=3 := by obtain ⟨k,h⟩ := pq.odd_of_ne_two q2; omega
  have d17 : 17∣q+1 := Nat.dvd_of_factorization_pos (by omega)
  have size : 883≤q := by
    by_contra small
    rcases BootstrapValuation.small_prime pq q4 d17 (by omega) with h|h|h|h <;> omega
  have no_root {b t : ℕ} (h : 2∣t) : ¬q∣b^t+1 := by
    intro root
    have : 4∣q-1 := BootstrapRootSuppliers.seed_power (k:=1) pq (by omega) h root
    omega
  have nb := no_root (b:=2) ha
  have nz := no_root (b:=17) he
  exact ⟨size,q4,nb,nz,BootstrapValuation.predecessor hn hs qm q2 nb nz⟩



/-- Exact binary cost of all ordinary blocks. -/
theorem two_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) :
    ∑ q ∈ ((n.primeFactors.erase 2).erase 17), ((q+1 : ℕ).factorization 2) = n.factorization 2 := by
  obtain ⟨h17,simple⟩ := BootstrapSeventeen.simple_of_unique_repeated hn.2.ne' hs
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have m17 : 17 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h17,hn.2.ne'⟩⟩
  let B := fun q : ℕ => (1+q^n.factorization q).factorization 2
  have H := congrArg (fun x : ℕ => x.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 2 = (2*n).factorization 2 at H
  rw [Nat.factorization_prod (fun q _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self] at H
  change ∑ q ∈ n.primeFactors, B q = 1+n.factorization 2 at H
  rw [←Finset.sum_erase_add _ _ m2,←Finset.sum_erase_add _ _ m17] at H
  have a0 := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m2)
  have even := dvd_pow_self 2 a0.ne'
  have b2 : B 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have mod4 : (17^n.factorization 17)%4=1 := by
    have m : 17 ≡ 1 [MOD 4] := by decide
    simpa [Nat.ModEq] using m.pow (n.factorization 17)
  have b17 : B 17=1 := by
    have nz : 1+17^n.factorization 17≠0 := by omega
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization nz).mp (by omega : 2∣1+17^n.factorization 17)
    have hi : ¬2≤(1+17^n.factorization 17).factorization 2 := by
      intro h
      have : 4∣1+17^n.factorization 17 := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr h
      omega
    change (1+17^n.factorization 17).factorization 2=1
    omega
  have rest : ∑ q ∈ ((n.primeFactors.erase 2).erase 17), B q = ∑ q ∈ ((n.primeFactors.erase 2).erase 17), ((q+1 : ℕ).factorization 2) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨q17,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨q2,qm⟩ := Finset.mem_erase.mp hq
    simp only [B,simple q qm q2 q17,pow_one,Nat.add_comm 1 q]
  change (∑ q ∈ ((n.primeFactors.erase 2).erase 17), B q)+B 17+B 2=1+n.factorization 2 at H
  rw [rest,b2,b17] at H
  omega


set_option maxHeartbeats 1600000 in
theorem binary_cost {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17)
    (hc : ∀ r∈({3,7,11,13,31,43,67}:Finset ℕ), r∣n) (ha : 2∣n.factorization 2) (he : 2∣n.factorization 17) :
    2*(((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card+17 ≤ n.factorization 2 := by
  have h11 := hc 11 (by decide)
  have h43 := hc 43 (by decide)
  have small : ∀ r∈({3,7,11,13,31,43,67}:Finset ℕ), r<883 ∧ r.Prime ∧ r≠2 ∧ r≠17 := by decide +kernel
  have sub : ((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1)) ∪ ({3,7,11,13,31,43,67}:Finset ℕ) ⊆ ((n.primeFactors.erase 2).erase 17) := by
    intro r hr
    rcases Finset.mem_union.mp hr with dr|cr
    · obtain ⟨qm,q2,q17,_,_,_⟩ := mem_T (Finset.mem_filter.mp dr).1
      exact Finset.mem_erase.mpr ⟨q17,Finset.mem_erase.mpr ⟨q2,qm⟩⟩
    · obtain ⟨_,pr,r2,r17⟩ := small r cr
      exact Finset.mem_erase.mpr ⟨r17,Finset.mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨pr,hc r cr,hn.2.ne'⟩⟩⟩
  have disj : Disjoint (((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))) ({3,7,11,13,31,43,67}:Finset ℕ) := Finset.disjoint_left.mpr (by
    intro r dr cr
    exact (not_lt_of_ge (donor_shape hn hs h11 h43 ha he dr).1) (small r cr).1)
  have cost : ∑ r ∈ ({3,7,11,13,31,43,67}:Finset ℕ),((r+1 : ℕ).factorization 2)=17 := by decide +kernel
  have lo : (∑ _r ∈ ((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1)), (2:ℕ)) ≤ ∑ r ∈ ((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1)),((r+1 : ℕ).factorization 2) := Finset.sum_le_sum (fun r dr => by
    have four := (donor_shape hn hs h11 h43 ha he dr).2.1
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r+1≠0)).mp (by omega : 4∣r+1))
  have upper : ∑ r ∈ ((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1)) ∪ ({3,7,11,13,31,43,67}:Finset ℕ),((r+1 : ℕ).factorization 2) ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 17),((r+1 : ℕ).factorization 2) := Finset.sum_le_sum_of_subset sub
  rw [Finset.sum_union disj,cost,two_budget hn hs] at upper
  simp only [Finset.sum_const,smul_eq_mul] at lo
  omega

/-- The three exclusions in rudyschnare-tech's PR 88579, expressed as a lower bound. -/
theorem exponent_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) (h11 : 11∣n)
    (he : n.factorization 17%64=0) : 512≤n.factorization 17 := by
  obtain ⟨h17,_⟩ := BootstrapSeventeen.simple_of_unique_repeated hn.2.ne' hs
  have m17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h17,hn.2.ne'⟩
  have pos := (by decide : Nat.Prime 17).factorization_pos_of_dvd hn.2.ne' h17
  have forbid {k d : ℕ} (factor : d∣17^k+1) (bad : d%3=2 ∧ d%2=1 ∧ ¬11∣d ∧ ¬17∣d)
      (level : n.factorization 17 % (2*k)=k) : False :=
    BootstrapSeventeen.forbidden hn hs h11 (factor.trans (BootstrapSeventeen.ud_pow_add_one_dvd hn m17 level))
      bad.1 bad.2.1 bad.2.2.1 bad.2.2.2
  have h128 : n.factorization 17%128=0 := by
    by_contra h
    exact forbid (k:=64) (d:=138497) (by decide +kernel) (by decide) (by clear * - he h; omega)
  have h256 : n.factorization 17%256=0 := by
    by_contra h
    exact forbid (k:=128) (d:=3329) (by decide +kernel) (by decide) (by clear * - h128 h; omega)
  have h512 : n.factorization 17%512=0 := by
    by_contra h
    exact forbid (k:=256) (d:=416420137483480695801857) (by decide +kernel) (by decide) (by clear * - h256 h; omega)
  clear * - h512 pos
  omega

theorem spread {F : Finset ℕ} {K : ℕ} (size : K<F.card)
    (prog : ∀ q∈F, 883≤q ∧ q%204=67) : ∃ q∈F, 883+204*K≤q := by
  by_contra! small
  let rank := fun q : ℕ => (q-883)/204
  have recov (q : ℕ) (hq : q∈F) : q=883+204*rank q := by
    obtain ⟨lo,res⟩ := prog q hq
    dsimp [rank]; clear * - lo res; omega
  have maps : Set.MapsTo rank (F:Set ℕ) (Finset.range K:Set ℕ) := by
    intro q hq
    apply Finset.mem_range.mpr
    have val := recov q hq
    have lt := small q hq
    omega
  have inj : Set.InjOn rank (F:Set ℕ) := by
    intro q hq r hr eq
    have a := recov q hq
    have b := recov r hr
    omega
  have bound := Finset.card_le_card_of_injOn rank maps inj
  simp only [Finset.card_range] at bound
  omega

theorem donor_residue {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) (h11 : 11∣n)
    (qd : q∈((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))) (size : 883≤q) (q4 : q%4=3) : q%204=67 := by
  obtain ⟨qt,val⟩ := Finset.mem_filter.mp qd
  have qm := (mem_T qt).1
  have pq := Nat.prime_of_mem_primeFactors qm
  have ne11 : ¬11∣q := fun h => (show (11:ℕ)≠q by clear * - size; omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pq).mp h)
  have ne17 : ¬17∣q := fun h => (show (17:ℕ)≠q by clear * - size; omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) pq).mp h)
  have nr2 : q%3≠2 := fun h => BootstrapSeventeen.forbidden hn hs h11
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors qm) 2) h (by clear * - q4; omega) ne11 ne17
  have nr0 : q%3≠0 := fun h => (show (3:ℕ)≠q by clear * - size; omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp (Nat.dvd_of_mod_eq_zero h))
  change (q+1).factorization 17=1 at val
  have d17 : 17∣q+1 := Nat.dvd_of_factorization_pos (by omega)
  have d4 : 4∣q+1 := by clear * - q4; omega
  obtain ⟨k,hk⟩ := (by decide : Nat.Coprime 4 17).mul_dvd_of_dvd_of_dvd d4 d17
  clear * - hk nr2 nr0
  omega

set_option maxHeartbeats 1600000 in
/-- If every source outside the three named blocks provides at most one 17, the
binary exponent and the number and maximum size of distinct ordinary donors grow. -/
theorem diffuse {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=17) (hc : ∀ r∈({3,7,11,13,31,43,67}:Finset ℕ), r∣n)
    (ha : n.factorization 2%8=4) (he : n.factorization 17%64=0)
    (low : ∀ q∈(((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), ((q+1 : ℕ).factorization 17)≤1) :
    n.factorization 17≤(((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card+5 ∧ 507≤(((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card ∧
    2*n.factorization 17+12 ≤ n.factorization 2 ∧
    ∃ q ∈ ((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1)), 104107≤q ∧ q%204=67 ∧
      (¬q∣2^n.factorization 2+1) ∧ (¬q∣17^n.factorization 17+1) ∧
      ∃ p ∈ n.primeFactors, p≠2 ∧ p≠17 ∧ q∣p+1 ∧ 208213≤p := by
  have h11 := hc 11 (by decide)
  have h43 := hc 43 (by decide)
  have ae : 2∣n.factorization 2 := by clear * - ha; omega
  have ee : 2∣n.factorization 17 := by clear * - he; omega
  have bound := low_count hn hs h11 ha low
  have floor := exponent_floor hn hs h11 he
  have population : 507≤(((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card := by omega
  have binary := binary_cost hn hs hc ae ee
  have cost : 2*n.factorization 17+12≤n.factorization 2 := by clear * - binary bound ha he; omega
  have prog (q : ℕ) (h : q∈((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))) : 883≤q ∧ q%204=67 := by
    have shape := donor_shape hn hs h11 h43 ae ee h
    exact ⟨shape.1,donor_residue hn hs h11 h shape.1 shape.2.1⟩
  obtain ⟨q,qd,big⟩ := spread (K:=506) (F:=((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))) (by omega) prog
  obtain ⟨_,_,nb,nz,p,pm,p2,p17,edge,up⟩ := donor_shape hn hs h11 h43 ae ee qd
  exact ⟨bound,population,cost,q,qd,big,(prog q qd).2,nb,nz,p,pm,p2,p17,edge,by omega⟩

end BootstrapConcentration

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n ∧ 67 ∣ n →
    (∃ q ∈ n.primeFactors, 2311 ≤ q ∧ 289 ∣ q+1) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n ∧ 67 ∣ n →
    (∀ q ∈ (((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), ((q+1 : ℕ).factorization 17) ≤ 1) →
    (n.factorization 17 ≤ (((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card + 5) →
    (507 ≤ (((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1))).card) →
    (2 * n.factorization 17 + 12 ≤ n.factorization 2) →
    (∃ q ∈ ((((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577).filter (fun q => (q+1).factorization 17=1)), 104107 ≤ q ∧ q % 204 = 67 ∧
      (¬q ∣ 2^n.factorization 2+1) ∧ (¬q ∣ 17^n.factorization 17+1) ∧
      ∃ p ∈ n.primeFactors, p≠2 ∧ p≠17 ∧ q∣p+1 ∧ 208213 ≤ p) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hs he ha h5 fixed pair clean
  have a8 : n.factorization 2%8=4 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h11 := fixed 11 (by decide)
  by_cases high : ∃ q ∈ (((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577), 2 ≤ ((q+1 : ℕ).factorization 17)
  · obtain ⟨q,qt,val⟩ := high
    obtain ⟨lb,sq⟩ := BootstrapConcentration.high_source hn hs h11 qt val
    exact le_trans (hA n hn hs he ha h5 fixed pair ⟨q,(BootstrapConcentration.mem_T qt).1,lb,sq⟩ clean) (le_max_left _ _)
  · have low (q : ℕ) (h : q∈(((((n.primeFactors.erase 2).erase 17).erase 67).erase 271).erase 577)) : ((q+1 : ℕ).factorization 17) ≤ 1 := by
      by_contra! big
      exact high ⟨q,h,big⟩
    have hc : ∀ r ∈ ({3,7,11,13,31,43,67}:Finset ℕ), r∣n := by
      intro r h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fixed 3 (by decide)
      · exact fixed 7 (by decide)
      · exact h11
      · exact fixed 13 (by decide)
      · exact fixed 31 (by decide)
      · exact pair.1
      · exact pair.2
    obtain ⟨cnt,pop,cost,far⟩ := BootstrapConcentration.diffuse hn hs hc a8 he low
    exact le_trans (hB n hn hs he ha h5 fixed pair low cnt pop cost far clean) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R3
