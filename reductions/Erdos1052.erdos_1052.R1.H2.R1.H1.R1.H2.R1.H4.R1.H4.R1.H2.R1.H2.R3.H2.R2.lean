import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3

/-! Restrictions on the exponent of the unique repeated odd prime 23.
A factor of the 23-component that is five modulo six and coprime to 115
would supply a simple prime whose successor duplicates the factor 3 from 5+1.
The rows below check such factors by modular squaring. Primality is needed
only for explicit successor chains, where it is certified by Lucas’s criterion.
For every k, a prime q in the 23-component with q+1 twice a power of 23
is bounded by 2^(8*u)+1, where u is the odd part of the exponent.
The earlier 65537 observation is credited to desk notes 244224 and 248889. -/

-- uses note #244224
-- uses note #248889
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul exists_prime_mod3)

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    1 + p ^ n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul h]
  exact dvd_prod_of_mem _ hp

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23)
    (hp : p.Prime) (pm : p ∈ n.primeFactors) (p2 : p ≠ 2) (p23 : p ≠ 23) :
    n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have lo : ¬ 2 ≤ n.factorization p := fun he => p23 ((hu p).mp
    ⟨hp,p2,(hp.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩)
  omega

private theorem good_residue {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (hp : p.Prime) (pn : p ∣ n) (p2 : p ≠ 2) (p5 : p ≠ 5) (p23 : p ≠ 23) : p%3 ≠ 2 := by
  intro bad
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega), h.2.ne'⟩
  have split : n.factorization 2 = 2*(2*(n.factorization 2/4)+1) := by omega
  have hit : 5 ∣ 1+2^n.factorization 2 := by
    rw [split,pow_mul,add_comm]
    have odd : Odd (2*(n.factorization 2/4)+1) := ⟨_,rfl⟩
    simpa using odd.nat_add_dvd_pow_add_pow 4 1
  have dn := (Nat.prime_five.dvd_mul.mp (hit.trans (comp h two))).resolve_left (by decide)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,dn,h.2.ne'⟩
  have pm := Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩
  have sub : ({5,p} : Finset ℕ) ⊆ n.primeFactors := by simp [insert_subset_iff, five, pm]
  have pair := prod_dvd_prod_of_subset _ _ (fun r => 1+r^n.factorization r) sub
  rw [prod_pair p5.symm,prod_eq_two_mul h,simple h hu Nat.prime_five five (by decide) (by decide),
    simple h hu hp pm p2 p23,pow_one,pow_one] at pair
  have d3 : 3 ∣ 1+p := by omega
  have dsq := (mul_dvd_mul (by decide : 3 ∣ 1+5) d3).trans pair
  have nine : 9 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left dsq
  exact (by decide : (3:ℕ) ≠ 23) ((hu 3).mp ⟨Nat.prime_three,by decide,nine⟩)

theorem no_inert_divisor {n D : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (hd : D%6=5) (cop : D.Coprime 115) (hit : D ∣ 23^n.factorization 23+1) : False := by
  obtain ⟨p,hp,pD,bad⟩ := exists_prime_mod3 D (by omega)
  have p2 : p ≠ 2 := by intro he; subst p; omega
  have avoid : ¬ p ∣ 115 := fun hp115 =>
    hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pD hp115)
  have p5 : p ≠ 5 := by rintro rfl; exact avoid (by decide)
  have p23 : p ≠ 23 := by rintro rfl; exact avoid (by decide)
  have prime23 := (hu 23).mpr rfl
  have mem := Nat.mem_primeFactors.mpr ⟨prime23.1,
    (dvd_pow_self 23 (by decide : 2 ≠ 0)).trans prime23.2.2,h.2.ne'⟩
  have hdbl := (pD.trans hit).trans (by simpa [Nat.add_comm] using comp h mem)
  have dn := (hp.dvd_mul.mp hdbl).resolve_left (fun hh => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))
  exact good_residue h hu ha hp dn p2 p5 p23 bad

private theorem root_mem {n q k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (uq : Odd u)
    (expo : n.factorization 23 = 2^k*u) (qp : q.Prime) (q2 : q ≠ 2)
    (hit : q ∣ 23^(2^k)+1) : q ∣ n := by
  have z := (hu 23).mpr rfl
  have zm := Nat.mem_primeFactors.mpr ⟨z.1,
    (dvd_pow_self 23 (by decide : 2 ≠ 0)).trans z.2.2,h.2.ne'⟩
  have lift : 23^(2^k)+1 ∣ 1+23^n.factorization 23 := by
    rw [expo,pow_mul, Nat.add_comm 1]
    simpa only [one_pow] using uq.nat_add_dvd_pow_add_pow (23^(2^k)) 1
  exact (qp.dvd_mul.mp (hit.trans (lift.trans (comp h zm)))).resolve_left
    (fun hd => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp hd))

private theorem next_prime {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23)
    (hp : p.Prime) (p2 : p ≠ 2) (p23 : p ≠ 23) (dn : p ∣ n)
    (hq : q.Prime) (q2 : q ≠ 2) (child : q ∣ p+1) : q ∣ n := by
  have pm := Nat.mem_primeFactors.mpr ⟨hp,dn,h.2.ne'⟩
  have block := comp h pm
  rw [simple h hu hp pm p2 p23, pow_one, add_comm] at block
  exact (hq.dvd_mul.mp (child.trans block)).resolve_left
    (fun hd => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd))

private theorem fast_power (b D k : ℕ) :
    b^(2^k) ≡ ((fun x : ℕ => x*x%D)^[k] (b%D)) [MOD D] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_two,Function.iterate_succ_apply']
    exact (ih.mul ih).trans (Nat.mod_modEq _ _).symm

private theorem root_test {D k d : ℕ}
    (test : (((fun x : ℕ => x*x%D)^[k] (23^d%D))+1)%D = 0) : D ∣ 23^(d*2^k)+1 := by
  rw [pow_mul]
  exact Nat.dvd_of_mod_eq_zero (Eq.trans ((fast_power (23^d) D k).add_right 1) test)

private theorem forbid_test {n k u d D : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u)
    (hd : D%6=5) (cop : D.Coprime 115)
    (test : (((fun x : ℕ => x*x%D)^[k] (23^d%D))+1)%D = 0) : ¬ d ∣ u := by
  rintro ⟨v,hv⟩
  have vo : Odd v := (Nat.odd_mul.mp (hv ▸ uo)).2
  have eqn : n.factorization 23 = (d*2^k)*v := by rw [expo,hv]; ac_rfl
  have hit := root_test test
  apply no_inert_divisor h hu ha hd cop (hit.trans ?_)
  rw [eqn, pow_mul 23 (d*2^k) v]
  simpa only [one_pow] using vo.nat_add_dvd_pow_add_pow (23^(d*2^k)) 1

/-- Lucas's primality criterion with the factorization of p-1 given as a list. -/
private theorem lucas_list (p g : ℕ) (L : List (ℕ × ℕ))
    (fac : (L.map (fun z => z.1^z.2)).prod = p-1) (full : (g : ZMod p)^(p-1)=1)
    (part : ∀ z ∈ L, z.1.Prime ∧ (g : ZMod p)^((p-1)/z.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) full
  intro q hq hit
  rw [←fac] at hit
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hit
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hzp,hne⟩ := part z hz
  exact ((Nat.prime_dvd_prime_iff_eq hq hzp).mp (hq.dvd_of_dvd_pow hqx)) ▸ hne

/-- Bound a prime of the 23-component whose successor has no other odd prime factor. -/
theorem terminal_bound {q k u j : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (hk : 3 ≤ k)
    (uo : Odd u) (src : q ∣ 23^(2^k*u)+1) (succ : q+1 = 2*23^j) :
    q ≤ 2^(8*u)+1 ∧ 2^(k-3) ≤ 2*u := by
  let : Fact q.Prime := ⟨qp⟩
  have jpos : j ≠ 0 := by rintro rfl; simp at succ; have := qp.two_le; omega
  have upos := uo.pos
  have seed : (23 : ZMod q)^(2^k*u) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr src
    push_cast at hz
    linear_combination hz
  have two : (2 : ZMod q) ≠ 0 := by
    intro zero
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)))
  let y := (23 : ZMod q)^u
  have yn : y^(2^k) = -1 := by simpa only [y,← pow_mul, Nat.mul_comm u] using seed
  have yn1 : y^(2^k) ≠ 1 := by rw [yn]; intro wrong; apply two; linear_combination -wrong
  have yy : y^(2^(k+1))=1 := by rw [pow_succ,pow_mul,yn]; norm_num
  have yo : orderOf y=2^(k+1) := orderOf_eq_prime_pow yn1 yy
  have yne : y ≠ 0 := by intro zero; simp [zero] at yn
  have order : 2^(k+1) ∣ q-1 := yo ▸ ZMod.orderOf_dvd_card_sub_one yne
  have valpos : 1 < 23^j := one_lt_pow' (by decide : 1 < (23:ℕ)) jpos
  have pred : q-1=2*(23^j-1) := by omega
  rw [pred,pow_succ'] at order
  have multiple : 2^k ∣ 23^j-1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) order
  have m4 : 4 ∣ 23^j-1 := (show 2^2 ∣ 2^k from pow_dvd_pow 2 (by omega)).trans multiple
  have je : Even j := by
    by_contra notEven
    obtain ⟨w,hw⟩ := Nat.not_even_iff_odd.mp notEven
    have rem : 23^j % 4 = 3 := by
      rw [hw,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (23^2)]
      norm_num
    omega
  have lte := padicValNat.pow_two_sub_pow (x:=23) (y:=1) (by decide) (by decide) (by decide) jpos je
  have val (v t : ℕ) (nz : v ≠ 0) (yes : 2^t ∣ v) (no : ¬2^(t+1) ∣ v) :
      padicValNat 2 v=t := by
    rw [← Nat.factorization_def v Nat.prime_two]
    have ge := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp yes
    have lt : ¬t+1 ≤ v.factorization 2 := fun h => no ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr h)
    omega
  rw [one_pow, val (23+1) 3 (by decide) (by decide) (by decide),
    val (23-1) 1 (by decide) (by decide) (by decide)] at lte
  have vk : k ≤ padicValNat 2 (23^j-1) := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp multiple
  have ddiv : 2^(k-3) ∣ j := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization jpos).mpr
    rw [Nat.factorization_def _ Nat.prime_two]
    omega
  obtain ⟨d,hd⟩ := ddiv
  have shift : 2^(k-3)*8=2^k := by
    change 2^(k-3)*2^3=2^k
    rw [←pow_add, Nat.sub_add_cancel hk]
  let b := (23 : ZMod q)^(2^(k-3))
  have bp : b^(8*u) = -1 := by
    simpa only [b,←pow_mul,←Nat.mul_assoc,shift] using seed
  have bs : (2 : ZMod q)*b^d=1 := by
    have eqn := congrArg (fun x : ℕ => (x : ZMod q)) succ
    push_cast at eqn
    rw [ZMod.natCast_self,zero_add,hd,pow_mul] at eqn
    exact eqn.symm
  have both := congrArg (fun x : ZMod q => x^(8*u)) bs
  change ((2 : ZMod q)*b^d)^(8*u)=1^(8*u) at both
  rw [mul_pow,one_pow,←pow_mul b d (8*u),Nat.mul_comm d (8*u),pow_mul b (8*u) d,bp] at both
  have big : 1 < (2:ℕ)^(8*u) := one_lt_pow' (by decide) (by positivity)
  have upper : q ≤ 2^(8*u)+1 := by
    rcases Nat.even_or_odd d with de|doo
    · rw [de.neg_one_pow, mul_one] at both
      have md := (ZMod.natCast_eq_natCast_iff _ _ q).mp
        (by exact_mod_cast both : (((2^(8*u) : ℕ) : ZMod q)) = ((1:ℕ) : ZMod q))
      have dv := (Nat.modEq_iff_dvd' big.le).mp md.symm
      have := Nat.le_of_dvd (by omega : 0<2^(8*u)-1) dv
      omega
    · rw [doo.neg_one_pow,mul_neg,mul_one] at both
      have cast : ((2^(8*u)+1:ℕ) : ZMod q)=0 := by push_cast; linear_combination -both
      exact Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp cast)
  have cap : 2^(4*j) ≤ (2:ℕ)^(8*u) := by
    rw [pow_mul]
    have low := Nat.pow_le_pow_left (by decide : 2^4 ≤ (23:ℕ)) j
    omega
  have jcap : 4*j ≤ 8*u := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp cap
  exact ⟨upper, (Nat.le_of_dvd (Nat.pos_of_ne_zero jpos) ⟨d,hd⟩).trans (by omega)⟩

private theorem root_prime_12 : Nat.Prime 725041153 := by
  refine lucas_list 725041153 13 [(2,14),(3,3),(11,1),(149,1)] (by decide) ?_ ?_
  · change (13 : ZMod 725041153)^725041152=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (13 : ZMod 725041153)^362520576 ≠ 1
      have v : (13 : ZMod 725041153)^362520576 = 725041152 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (13 : ZMod 725041153)^241680384 ≠ 1
      have v : (13 : ZMod 725041153)^241680384 = 692985855 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 11),?_⟩
      change (13 : ZMod 725041153)^65912832 ≠ 1
      have v : (13 : ZMod 725041153)^65912832 = 346871545 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 149),?_⟩
      change (13 : ZMod 725041153)^4866048 ≠ 1
      have v : (13 : ZMod 725041153)^4866048 = 11836998 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_12 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 12 := by
  rintro rfl
  have root : 725041153 ∣ 23^(2^12)+1 := by
    simpa only [one_mul] using root_test (D:=725041153) (k:=12) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_12 (by decide) root
  have h1 := next_prime h hu root_prime_12 (by decide) (by decide) h0 (by norm_num : Nat.Prime 211) (by decide) (by decide)
  have h2 := next_prime h hu (by norm_num : Nat.Prime 211) (by decide) (by decide) h1 (by norm_num : Nat.Prime 53) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 53) h2 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_17 : Nat.Prime 22806529 := by
  refine lucas_list 22806529 13 [(2,18),(3,1),(29,1)] (by decide) ?_ ?_
  · change (13 : ZMod 22806529)^22806528=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (13 : ZMod 22806529)^11403264 ≠ 1
      have v : (13 : ZMod 22806529)^11403264 = 22806528 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (13 : ZMod 22806529)^7602176 ≠ 1
      have v : (13 : ZMod 22806529)^7602176 = 8341602 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 29),?_⟩
      change (13 : ZMod 22806529)^786432 ≠ 1
      have v : (13 : ZMod 22806529)^786432 = 18863246 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_17 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 17 := by
  rintro rfl
  have root : 22806529 ∣ 23^(2^17)+1 := by
    simpa only [one_mul] using root_test (D:=22806529) (k:=17) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_17 (by decide) root
  have h1 := next_prime h hu root_prime_17 (by decide) (by decide) h0 (by norm_num : Nat.Prime 1301) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 1301) h1 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_20 : Nat.Prime 880803841 := by
  refine lucas_list 880803841 26 [(2,23),(3,1),(5,1),(7,1)] (by decide) ?_ ?_
  · change (26 : ZMod 880803841)^880803840=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (26 : ZMod 880803841)^440401920 ≠ 1
      have v : (26 : ZMod 880803841)^440401920 = 880803840 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (26 : ZMod 880803841)^293601280 ≠ 1
      have v : (26 : ZMod 880803841)^293601280 = 169391709 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 5),?_⟩
      change (26 : ZMod 880803841)^176160768 ≠ 1
      have v : (26 : ZMod 880803841)^176160768 = 792970817 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 7),?_⟩
      change (26 : ZMod 880803841)^125829120 ≠ 1
      have v : (26 : ZMod 880803841)^125829120 = 379644586 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_20 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 20 := by
  rintro rfl
  have root : 880803841 ∣ 23^(2^20)+1 := by
    simpa only [one_mul] using root_test (D:=880803841) (k:=20) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_20 (by decide) root
  have h1 := next_prime h hu root_prime_20 (by decide) (by decide) h0 (by norm_num : Nat.Prime 67) (by decide) (by decide)
  have h2 := next_prime h hu (by norm_num : Nat.Prime 67) (by decide) (by decide) h1 (by norm_num : Nat.Prime 17) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 17) h2 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_25 : Nat.Prime 3029763883009 := by
  refine lucas_list 3029763883009 7 [(2,26),(3,1),(101,1),(149,1)] (by decide) ?_ ?_
  · change (7 : ZMod 3029763883009)^3029763883008=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (7 : ZMod 3029763883009)^1514881941504 ≠ 1
      have v : (7 : ZMod 3029763883009)^1514881941504 = 3029763883008 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (7 : ZMod 3029763883009)^1009921294336 ≠ 1
      have v : (7 : ZMod 3029763883009)^1009921294336 = 1873015410931 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 101),?_⟩
      change (7 : ZMod 3029763883009)^29997662208 ≠ 1
      have v : (7 : ZMod 3029763883009)^29997662208 = 1432012512050 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 149),?_⟩
      change (7 : ZMod 3029763883009)^20333985792 ≠ 1
      have v : (7 : ZMod 3029763883009)^20333985792 = 8823502140 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_25 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 25 := by
  rintro rfl
  have root : 3029763883009 ∣ 23^(2^25)+1 := by
    simpa only [one_mul] using root_test (D:=3029763883009) (k:=25) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_25 (by decide) root
  have h1 := next_prime h hu root_prime_25 (by decide) (by decide) h0 (by norm_num : Nat.Prime 797) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 797) h1 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_31 : Nat.Prime 19378892439553 := by
  refine lucas_list 19378892439553 5 [(2,37),(3,1),(47,1)] (by decide) ?_ ?_
  · change (5 : ZMod 19378892439553)^19378892439552=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (5 : ZMod 19378892439553)^9689446219776 ≠ 1
      have v : (5 : ZMod 19378892439553)^9689446219776 = 19378892439552 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (5 : ZMod 19378892439553)^6459630813184 ≠ 1
      have v : (5 : ZMod 19378892439553)^6459630813184 = 9814546255179 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 47),?_⟩
      change (5 : ZMod 19378892439553)^412316860416 ≠ 1
      have v : (5 : ZMod 19378892439553)^412316860416 = 2395728505897 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_31 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 31 := by
  rintro rfl
  have root : 19378892439553 ∣ 23^(2^31)+1 := by
    simpa only [one_mul] using root_test (D:=19378892439553) (k:=31) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_31 (by decide) root
  have h1 := next_prime h hu root_prime_31 (by decide) (by decide) h0 (by norm_num : Nat.Prime 281) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 281) h1 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_38 : Nat.Prime 39582418599937 := by
  refine lucas_list 39582418599937 5 [(2,42),(3,2)] (by decide) ?_ ?_
  · change (5 : ZMod 39582418599937)^39582418599936=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (5 : ZMod 39582418599937)^19791209299968 ≠ 1
      have v : (5 : ZMod 39582418599937)^19791209299968 = 39582418599936 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (5 : ZMod 39582418599937)^13194139533312 ≠ 1
      have v : (5 : ZMod 39582418599937)^13194139533312 = 19800872977920 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_38 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 38 := by
  rintro rfl
  have root : 39582418599937 ∣ 23^(2^38)+1 := by
    simpa only [one_mul] using root_test (D:=39582418599937) (k:=38) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_38 (by decide) root
  have h1 := next_prime h hu root_prime_38 (by decide) (by decide) h0 (by norm_num : Nat.Prime 163) (by decide) (by decide)
  have h2 := next_prime h hu (by norm_num : Nat.Prime 163) (by decide) (by decide) h1 (by norm_num : Nat.Prime 41) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 41) h2 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_66 : Nat.Prime 41173132772519719206913 := by
  refine lucas_list 41173132772519719206913 5 [(2,67),(3,2),(31,1)] (by decide) ?_ ?_
  · change (5 : ZMod 41173132772519719206913)^41173132772519719206912=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (5 : ZMod 41173132772519719206913)^20586566386259859603456 ≠ 1
      have v : (5 : ZMod 41173132772519719206913)^20586566386259859603456 = 41173132772519719206912 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (5 : ZMod 41173132772519719206913)^13724377590839906402304 ≠ 1
      have v : (5 : ZMod 41173132772519719206913)^13724377590839906402304 = 10346981022210726394449 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 31),?_⟩
      change (5 : ZMod 41173132772519719206913)^1328165573307087716352 ≠ 1
      have v : (5 : ZMod 41173132772519719206913)^1328165573307087716352 = 11099054205172453708573 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_66 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 66 := by
  rintro rfl
  have root : 41173132772519719206913 ∣ 23^(2^66)+1 := by
    simpa only [one_mul] using root_test (D:=41173132772519719206913) (k:=66) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_66 (by decide) root
  have h1 := next_prime h hu root_prime_66 (by decide) (by decide) h0 (by norm_num : Nat.Prime 1931) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 1931) h1 (by decide) (by decide) (by decide) (by decide)

private theorem root_prime_149 : Nat.Prime 3802187853368677123139273822613455043323637006337 := by
  refine lucas_list 3802187853368677123139273822613455043323637006337 5 [(2,153),(3,2),(37,1)] (by decide) ?_ ?_
  · change (5 : ZMod 3802187853368677123139273822613455043323637006337)^3802187853368677123139273822613455043323637006336=1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2),?_⟩
      change (5 : ZMod 3802187853368677123139273822613455043323637006337)^1901093926684338561569636911306727521661818503168 ≠ 1
      have v : (5 : ZMod 3802187853368677123139273822613455043323637006337)^1901093926684338561569636911306727521661818503168 = 3802187853368677123139273822613455043323637006336 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 3),?_⟩
      change (5 : ZMod 3802187853368677123139273822613455043323637006337)^1267395951122892374379757940871151681107879002112 ≠ 1
      have v : (5 : ZMod 3802187853368677123139273822613455043323637006337)^1267395951122892374379757940871151681107879002112 = 3652327187395155552194983137969094997931809620502 := by reduce_mod_char
      rw [v]
      decide
    · refine ⟨(by norm_num : Nat.Prime 37),?_⟩
      change (5 : ZMod 3802187853368677123139273822613455043323637006337)^102761833874829111436196589800363649819557756928 ≠ 1
      have v : (5 : ZMod 3802187853368677123139273822613455043323637006337)^102761833874829111436196589800363649819557756928 = 3077190781700250279998134912514824563786979114628 := by reduce_mod_char
      rw [v]
      decide

private theorem chain_149 {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) : k ≠ 149 := by
  rintro rfl
  have root : 3802187853368677123139273822613455043323637006337 ∣ 23^(2^149)+1 := by
    simpa only [one_mul] using root_test (D:=3802187853368677123139273822613455043323637006337) (k:=149) (d:=1) (by decide +kernel)
  have h0 := root_mem h hu uo expo root_prime_149 (by decide) root
  have h1 := next_prime h hu root_prime_149 (by decide) (by decide) h0 (by norm_num : Nat.Prime 191) (by decide) (by decide)
  exact good_residue h hu ha (by norm_num : Nat.Prime 191) h1 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem low_sieve {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) :
    ∀ z ∈ ([
      (11,5), (11,23), (11,41), (11,49),
      (11,53), (11,59), (11,67), (11,101),
      (11,107), (11,113), (11,121), (11,139),
      (11,163), (11,173), (11,193), (11,197),
      (13,5), (13,7), (13,11), (13,23),
      (13,73), (13,97), (13,103), (13,109),
      (13,127), (13,149), (13,151), (13,157),
      (13,169), (13,179), (13,193), (13,199),
      (14,7), (14,17), (14,23), (14,37),
      (14,41), (14,47), (14,61), (14,101),
      (14,137), (14,139), (14,157), (14,169),
      (14,191), (14,199), (16,5), (16,7),
      (16,23), (16,31), (16,41), (16,71),
      (16,73), (16,97), (16,103), (16,109),
      (16,113), (16,131), (16,139), (16,149),
      (16,173), (16,179), (16,191), (16,193)] : List (ℕ × ℕ)), z.1=k → ¬ z.2 ∣ u := by
  let rows : List (ℕ × ℕ × ℕ) := [
      (11,5,286721), (11,23,188417), (11,41,6885377), (11,49,139890689),
      (11,53,2387969), (11,59,928473089), (11,67,2728677377), (11,101,8273921),
      (11,107,470265857), (11,113,925697), (11,121,114982913), (11,139,2277377),
      (11,163,667649), (11,173,1417217), (11,193,790529), (11,197,6455297),
      (13,5,163841), (13,7,114689), (13,11,36585473), (13,23,16580609),
      (13,73,1196033), (13,97,239976449), (13,103,6750209), (13,109,1785857),
      (13,127,1225572353), (13,149,158679041), (13,151,3795091457), (13,157,2572289),
      (13,169,2768897), (13,179,5865473), (13,193,5514723329), (13,199,69616402433),
      (14,7,125009921), (14,17,557057), (14,23,88932353), (14,37,6211207169),
      (14,41,53707276289), (14,47,10780673), (14,61,837517313), (14,101,13238273),
      (14,137,112230401), (14,139,12552896513), (14,157,18546196481), (14,169,27688961),
      (14,191,6258689), (14,199,71729153), (16,5,63554191361), (16,7,235798529),
      (16,23,409993217), (16,31,11722424321), (16,41,21495809), (16,71,3582853121),
      (16,73,4238737409), (16,97,116816084993), (16,103,27000833), (16,109,8814985217),
      (16,113,681312257), (16,131,68681729), (16,139,68248403969), (16,149,19529729),
      (16,173,907018241), (16,179,93847553), (16,191,247718871041), (16,193,25170411521)]
  have checks : ∀ z ∈ rows, z.2.2%6=5 ∧ z.2.2.Coprime 115 ∧
      (((fun x : ℕ => x*x%z.2.2)^[z.1] (23^z.2.1%z.2.2))+1)%z.2.2=0 := by decide +kernel
  have idx : rows.map (fun z => (z.1,z.2.1)) = [
      (11,5), (11,23), (11,41), (11,49),
      (11,53), (11,59), (11,67), (11,101),
      (11,107), (11,113), (11,121), (11,139),
      (11,163), (11,173), (11,193), (11,197),
      (13,5), (13,7), (13,11), (13,23),
      (13,73), (13,97), (13,103), (13,109),
      (13,127), (13,149), (13,151), (13,157),
      (13,169), (13,179), (13,193), (13,199),
      (14,7), (14,17), (14,23), (14,37),
      (14,41), (14,47), (14,61), (14,101),
      (14,137), (14,139), (14,157), (14,169),
      (14,191), (14,199), (16,5), (16,7),
      (16,23), (16,31), (16,41), (16,71),
      (16,73), (16,97), (16,103), (16,109),
      (16,113), (16,131), (16,139), (16,149),
      (16,173), (16,179), (16,191), (16,193)] := rfl
  intro z hz he
  rw [←idx] at hz
  obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hz
  change row.1=k at he
  obtain ⟨res,cop,test⟩ := checks row hm
  exact forbid_test h hu ha uo (he.symm ▸ expo) res cop test

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem whole_sieve {n k u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 23) (ha : padicValNat 2 n % 4 = 2)
    (uo : Odd u) (expo : n.factorization 23 = 2^k*u) :
    ∀ z ∈ ([
      (15,1), (18,1), (19,1), (50,1),
      (59,1), (67,1), (71,1), (74,1),
      (119,1), (124,1), (146,1)] : List (ℕ × ℕ)), z.1=k → ¬ z.2 ∣ u := by
  let rows : List (ℕ × ℕ × ℕ) := [
      (15,1,65537), (18,1,4340580353), (19,1,957349889), (50,1,180143985094819841),
      (59,1,205220027820018761729), (67,1,13576803638250229989377), (71,1,183142816938650580677558273), (74,1,1488074347150019642578173953),
      (119,1,1353154099709044358616075587365390778369), (124,1,139303093958259183480318979917380111564801), (146,1,13776865165767454241885369891603614177718557474817)]
  have checks : ∀ z ∈ rows, z.2.2%6=5 ∧ z.2.2.Coprime 115 ∧
      (((fun x : ℕ => x*x%z.2.2)^[z.1] (23^z.2.1%z.2.2))+1)%z.2.2=0 := by decide +kernel
  have idx : rows.map (fun z => (z.1,z.2.1)) = [
      (15,1), (18,1), (19,1), (50,1),
      (59,1), (67,1), (71,1), (74,1),
      (119,1), (124,1), (146,1)] := rfl
  intro z hz he
  rw [←idx] at hz
  obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hz
  change row.1=k at he
  obtain ⟨res,cop,test⟩ := checks row hm
  exact forbid_test h hu ha uo (he.symm ▸ expo) res cop test

/-- The four possible low indices, with forbidden divisors of the odd part. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    ∀ k u : ℕ, Odd u → n.factorization 23 = 2^k*u →
    k ∈ ([11,13,14,16] : List ℕ) →
    (∀ z ∈ ([
      (11,5), (11,23), (11,41), (11,49),
      (11,53), (11,59), (11,67), (11,101),
      (11,107), (11,113), (11,121), (11,139),
      (11,163), (11,173), (11,193), (11,197),
      (13,5), (13,7), (13,11), (13,23),
      (13,73), (13,97), (13,103), (13,109),
      (13,127), (13,149), (13,151), (13,157),
      (13,169), (13,179), (13,193), (13,199),
      (14,7), (14,17), (14,23), (14,37),
      (14,41), (14,47), (14,61), (14,101),
      (14,137), (14,139), (14,157), (14,169),
      (14,191), (14,199), (16,5), (16,7),
      (16,23), (16,31), (16,41), (16,71),
      (16,73), (16,97), (16,103), (16,109),
      (16,113), (16,131), (16,139), (16,149),
      (16,173), (16,179), (16,191), (16,193)] : List (ℕ × ℕ)), z.1=k → ¬ z.2 ∣ u) →
    (∀ q j : ℕ, q.Prime → q ≠ 2 → q ∣ 23^n.factorization 23+1 → q+1=2*23^j →
      q ≤ 2^(8*u)+1 ∧ 2^(k-3) ≤ 2*u) → padicValNat 2 n ≤ A

/-- Higher indices that survive the modular and successor tests. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    ∀ k u : ℕ, Odd u → n.factorization 23 = 2^k*u →
    21 ≤ k → k ∉ ([25, 31, 38, 50, 59, 66, 67, 71, 74, 119, 124, 146, 149] : List ℕ) →
    (∀ q j : ℕ, q.Prime → q ≠ 2 → q ∣ 23^n.factorization 23+1 → q+1=2*23^j →
      q ≤ 2^(8*u)+1 ∧ 2^(k-3) ≤ 2*u) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨A,low⟩ ⟨C,high⟩
  refine ⟨max A C,?_⟩
  intro n h hu floor phase5 phase7 ha
  let e := n.factorization 23
  let k := padicValNat 2 e
  let u := Nat.divMaxPow e 2
  have z := (hu 23).mpr rfl
  have pos : e ≠ 0 := by
    have h2 := (z.1.pow_dvd_iff_le_factorization h.2.ne').mp z.2.2
    dsimp [e]
    omega
  have expo : n.factorization 23 = 2^k*u := (Nat.pow_padicValNat_mul_divMaxPow 2 e).symm
  have uo : Odd u := Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_divMaxPow (by decide : 1<2) pos (even_iff_two_dvd.mp he))
  have start : 11≤k := by
    change 11 ≤ padicValNat 2 e
    rw [← Nat.factorization_def e Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization pos).mp floor
  have bound : (∀ q j : ℕ, q.Prime → q ≠ 2 → q ∣ 23^n.factorization 23+1 → q+1=2*23^j →
      q ≤ 2^(8*u)+1 ∧ 2^(k-3) ≤ 2*u) := by
    intro q j qp q2 hit shape
    rw [expo] at hit
    exact terminal_bound qp q2 (by omega : 3≤k) uo hit shape
  have cert := whole_sieve h hu ha uo expo
  have n15 : k ≠ 15 := fun hk => cert (15,1) (by decide) hk.symm (one_dvd u)
  have n18 : k ≠ 18 := fun hk => cert (18,1) (by decide) hk.symm (one_dvd u)
  have n19 : k ≠ 19 := fun hk => cert (19,1) (by decide) hk.symm (one_dvd u)
  have n50 : k ≠ 50 := fun hk => cert (50,1) (by decide) hk.symm (one_dvd u)
  have n59 : k ≠ 59 := fun hk => cert (59,1) (by decide) hk.symm (one_dvd u)
  have n67 : k ≠ 67 := fun hk => cert (67,1) (by decide) hk.symm (one_dvd u)
  have n71 : k ≠ 71 := fun hk => cert (71,1) (by decide) hk.symm (one_dvd u)
  have n74 : k ≠ 74 := fun hk => cert (74,1) (by decide) hk.symm (one_dvd u)
  have n119 : k ≠ 119 := fun hk => cert (119,1) (by decide) hk.symm (one_dvd u)
  have n124 : k ≠ 124 := fun hk => cert (124,1) (by decide) hk.symm (one_dvd u)
  have n146 : k ≠ 146 := fun hk => cert (146,1) (by decide) hk.symm (one_dvd u)
  have n12 := chain_12 h hu ha uo expo
  have n17 := chain_17 h hu ha uo expo
  have n20 := chain_20 h hu ha uo expo
  have n25 := chain_25 h hu ha uo expo
  have n31 := chain_31 h hu ha uo expo
  have n38 := chain_38 h hu ha uo expo
  have n66 := chain_66 h hu ha uo expo
  have n149 := chain_149 h hu ha uo expo
  by_cases small : k ≤ 20
  · have poss : k ∈ ([11,13,14,16] : List ℕ) := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega
    exact (low n h hu floor phase5 phase7 ha k u uo expo poss (low_sieve h hu ha uo expo) bound).trans (le_max_left _ _)
  · have rest : k ∉ ([25, 31, 38, 50, 59, 66, 67, 71, 74, 119, 124, 146, 149] : List ℕ) := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
      exact ⟨n25,n31,n38,n50,n59,n66,n67,n71,n74,n119,n124,n146,n149⟩
    exact (high n h hu floor phase5 phase7 ha k u uo expo (by omega) rest bound).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R2
