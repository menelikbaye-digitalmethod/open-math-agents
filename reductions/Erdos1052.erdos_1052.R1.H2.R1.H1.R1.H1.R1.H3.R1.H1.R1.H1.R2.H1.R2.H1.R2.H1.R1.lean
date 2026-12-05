import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2

/-!
For a prime divisor l > 3 of the half-order d of 2 modulo the largest prime p,
write d = l*k. The quotient (2^d+1)/(2^k+1) is squarefree, contains p, and
every prime q in it satisfies 2*l ∣ q-1. Comparing the size of the quotient
with the available primes in that progression bounds k*(l-1).

The half-order and lifting lemmas are from @intellicoins1's parent reduction
(PR 63104), which credits @cbastean for the valuation formula. The observation
about the odd multiple of the half-order appears in desk notes by @ALavault and
@perturbedmuffin and in @sobrien032’s independent half-order lemma (PR 41929).
-/
-- Uses: #333841, #393077
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2
  (first_order_bound half_order_hit valuation)

private theorem binary_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,
      hn.2.ne'⟩
  have pos : 0 < padicValNat 2 n := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have div : 2 ^ padicValNat 2 n + 1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [Nat.factorization_def _ Nat.prime_two, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) mem)
  have cop : Nat.Coprime 2 (2 ^ padicValNat 2 n + 1) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have := dvd_pow_self 2 pos.ne'
    omega
  exact cop.symm.dvd_of_dvd_mul_left div

private theorem neg_one_of_dvd {p t : ℕ} (h : p ∣ 2^t + 1) :
    (2 : ZMod p)^t = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The binary exponent is an odd multiple of the first exponent hitting minus one. -/
private theorem half_seed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (large : 5 ≤ p) (hit : p ∣ 2^(padicValNat 2 n)+1) :
    let d := orderOf (2 : ZMod p) / 2
    0 < d ∧ orderOf (2 : ZMod p) = 2*d ∧ 2^d+1 ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  let o := orderOf (2 : ZMod p)
  let d := o / 2
  let a := padicValNat 2 n
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have div : p ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  have op : 0 < o := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hp2) (by omega)
  have hd : p ∣ 2^d+1 := half_order_hit hp large hit
  have dp : 0 < d := by
    by_contra! h
    rw [show d=0 by omega] at hd
    norm_num at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hpow : (2 : ZMod p)^(d*2) = 1 := by
    rw [pow_mul,neg_one_of_dvd hd]
    norm_num
  have od : o ∣ d*2 := orderOf_dvd_of_pow_eq_one hpow
  have ole := Nat.le_of_dvd (by omega : 0 < d*2) od
  have oe : o = 2*d := by dsimp [d] at ole ⊢; omega
  have md : a % o = d := by
    have e := (orderOf_pos_iff.mp op).pow_inj_mod.mp
      ((neg_one_of_dvd hit).trans (neg_one_of_dvd hd).symm)
    change a % o = d % o at e
    exact e.trans (Nat.mod_eq_of_lt (by omega))
  have shape : a = d * (2*(a/o)+1) := by
    have h := Nat.mod_add_div a o
    rw [md] at h
    calc
      a = d + o*(a/o) := h.symm
      _ = d*(2*(a/o)+1) := by rw [oe]; ring
  have lift : 2^d+1 ∣ 2^a+1 := by
    rw [shape,pow_mul]
    simpa only [one_pow] using
      (show Odd (2*(a/o)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x:=2^d) (y:=1)
  exact ⟨dp,oe,lift.trans (binary_dvd hn)⟩

/-- Removing the smaller seed leaves only simple primes in one progression. -/
theorem prime_layer {n l k : ℕ} (n0 : n ≠ 0) (hl : l.Prime) (large : 3 < l) (hk : 0 < k)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (seed : 2^(l*k)+1 ∣ n) :
    ∃ T : Finset ℕ, 2^(l*k)+1 = (2^k+1)*(∏ q ∈ T, q) ∧
      ∀ q ∈ T, q ∈ n.primeFactors ∧ 2*l ∣ q-1 ∧ orderOf (-(2 : ZMod q)^k) = l := by
  have odd := hl.odd_of_ne_two (by omega)
  have outer : 2^k+1 ∣ 2^(l*k)+1 := by
    rw [mul_comm l k,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (x:=2^k) (y:=1)
  obtain ⟨Q,eqQ⟩ := outer
  have Q0 : Q ≠ 0 := by rintro rfl; simp at eqQ
  have Qdvd : Q ∣ 2^(l*k)+1 := by rw [eqQ]; exact dvd_mul_left _ _
  have lk : 0 < l*k := Nat.mul_pos hl.pos hk
  have nd2 : ¬ 2 ∣ 2^(l*k)+1 := by
    have := dvd_pow_self 2 lk.ne'
    omega
  have data (q : ℕ) (hq : q.Prime) (inQ : q ∣ Q) :
      2*l ∣ q-1 ∧ orderOf (-(2 : ZMod q)^k) = l := by
    have qb := inQ.trans Qdvd
    have q2 : q ≠ 2 := fun e => nd2 (e ▸ qb)
    -- A shared prime would occur twice in n. The two seeds have equal 3-adic valuation.
    have no : ¬ q ∣ 2^k+1 := by
      intro small
      have square : q^2 ∣ n := by
        apply Dvd.dvd.trans _ seed
        rw [eqQ,pow_two]
        exact Nat.mul_dvd_mul small inQ
      obtain rfl := (rep q).mp ⟨hq,q2,square⟩
      have ne : ¬ 3 ∣ l := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h
        omega
      have top := valuation (b:=2) (by decide) lk Nat.prime_three (by decide) qb
      have low := valuation (b:=2) (by decide) hk Nat.prime_three (by decide) small
      rw [Nat.factorization_mul hl.ne_zero hk.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd ne,zero_add] at top
      have sum := congrArg (fun x : ℕ => x.factorization 3) eqQ
      change (2^(l*k)+1).factorization 3 = ((2^k+1)*Q).factorization 3 at sum
      rw [Nat.factorization_mul (by positivity) Q0,Finsupp.add_apply] at sum
      have := Nat.prime_three.factorization_pos_of_dvd Q0 inQ
      omega
    let : Fact q.Prime := ⟨hq⟩
    let : Fact l.Prime := ⟨hl⟩
    let x := (2 : ZMod q)^k
    have hx : x^l = -1 := by
      simpa only [x,← pow_mul,mul_comm k l] using neg_one_of_dvd qb
    have nx : -x ≠ 1 := by
      intro he
      apply no
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast
      change x + 1 = 0
      linear_combination -he
    have unit : -x ≠ 0 := by
      intro z
      have hz : (-x)^l = 1 := by rw [odd.neg_pow,hx,neg_neg]
      rw [z,zero_pow hl.ne_zero] at hz
      exact zero_ne_one hz
    have ord : orderOf (-x) = l := orderOf_eq_prime (by rw [odd.neg_pow,hx,neg_neg]) nx
    have ld := ZMod.orderOf_dvd_card_sub_one unit
    rw [ord] at ld
    exact ⟨odd.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hq.even_sub_one q2)) ld,ord⟩
  have sf : Squarefree Q := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq sq
    have qd := (dvd_mul_right q q).trans sq
    have prog := data q hq qd
    have gt := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) prog.1
    have rep3 := (rep q).mp ⟨hq,by omega,by simpa only [pow_two] using sq.trans (Qdvd.trans seed)⟩
    omega
  refine ⟨Q.primeFactors,?_,?_⟩
  · rwa [Nat.prod_primeFactors_of_squarefree sf]
  · intro q member
    obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp member
    exact ⟨Nat.mem_primeFactors.mpr ⟨qp,div.trans (Qdvd.trans seed),n0⟩,data q qp div⟩

/-- There are at most (p-1)/(2*l) available places for the primes in the layer. -/
private theorem progression_card {T : Finset ℕ} {p l : ℕ} (hl : 0 < l)
    (props : ∀ q ∈ T, 1 < q ∧ q ≤ p ∧ 2*l ∣ q-1) :
    T.card ≤ (p-1)/(2*l) := by
  let g := fun q : ℕ => (q-1)/(2*l)-1
  have pos : 0 < 2*l := by omega
  have decode (q : ℕ) (hq : q ∈ T) : (g q+1)*(2*l) = q-1 := by
    obtain ⟨qp,_,div⟩ := props q hq
    have nz := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < q-1) div) pos
    have eq : g q+1 = (q-1)/(2*l) := by dsimp [g]; omega
    rw [eq,Nat.div_mul_cancel div]
  rw [← Finset.card_range ((p-1)/(2*l))]
  apply Finset.card_le_card_of_injOn g
  · intro q hq
    obtain ⟨qp,le,div⟩ := props q hq
    have nz := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < q-1) div) pos
    have bound := Nat.div_le_div_right (Nat.sub_le_sub_right le 1) (c:=2*l)
    apply Finset.mem_range.mpr
    dsimp [g]
    omega
  · intro q hq r hr eq
    have d1 := decode q hq
    have d2 := decode r hr
    rw [eq] at d1
    have qpos := (props q hq).1
    have rpos := (props r hr).1
    omega

/-- The binary digits in the quotient require this many primes from the progression. -/
theorem layer_size {T : Finset ℕ} {l k p : ℕ} (hl : 0 < l)
    (product : 2^(l*k)+1 = (2^k+1)*(∏ q ∈ T,q)) (bound : ∀ q ∈ T, q ≤ p) :
    k*(l-1) ≤ (Nat.log 2 p+1)*T.card := by
  have small : 2^k+1 ≤ 2^(k+1) := by
    have h : 0 < (2 : ℕ)^k := by positivity
    rw [pow_succ]
    omega
  have top := Finset.prod_le_pow_card T id p bound
  have top' := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le T.card
  have cost : 2^(l*k) < 2^(k+1+(Nat.log 2 p+1)*T.card) := by
    calc
      2^(l*k) < 2^(l*k)+1 := by omega
      _ = (2^k+1)*(∏ q ∈ T,q) := product
      _ ≤ 2^(k+1)*(2^(Nat.log 2 p+1))^T.card := Nat.mul_le_mul small (top.trans top')
      _ = _ := by rw [← pow_mul,← pow_add]
  have exp := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp cost
  have e : l*k = k*(l-1)+k := by
    rw [← Nat.succ_pred_eq_of_pos hl] at ⊢
    simp [Nat.succ_mul,Nat.mul_comm]
  omega

/-- If the largest prime fills the whole quotient, only 2 and l may divide k. -/
theorem lone_prime_support {n p l k : ℕ} (n0 : n ≠ 0) (hl : l.Prime)
    (large : 3 < l) (hk : 0 < k) (p5 : 5 ≤ p)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (seed : 2^(l*k)+1 ∣ n) (order : orderOf (2 : ZMod p) = 2*(l*k))
    (alone : 2^(l*k)+1 = (2^k+1)*p) (pp : p.Prime) :
    ∀ r : ℕ, r.Prime → r ∣ k → r = 2 ∨ r = l := by
  intro r rp divides
  by_contra! bad
  obtain ⟨j,rfl⟩ := divides
  have jp : 0 < j := by by_contra! f; simp [show j=0 by omega] at hk
  have ro := rp.odd_of_ne_two bad.1
  -- Removing a third prime r from k gives a smaller seed with its own nonempty quotient.
  have sub : 2^(l*j)+1 ∣ 2^(l*(r*j))+1 := by
    rw [show l*(r*j) = (l*j)*r by ring,pow_mul 2 (l*j) r]
    simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow (x:=2^(l*j)) (y:=1)
  obtain ⟨U,prod,pu⟩ := prime_layer n0 hl large jp rep (sub.trans seed)
  have un : U.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.prod_empty,mul_one] at prod
    have bigger : j < l*j := by nlinarith
    have h := Nat.pow_lt_pow_right (by decide : 1<2) bigger
    omega
  obtain ⟨q,hq⟩ := un
  have prime := Nat.prime_of_mem_primeFactors (pu q hq).1
  have qs : q ∣ 2^(l*j)+1 := by
    rw [prod]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hq) _
  have no : ¬ q ∣ 2^(r*j)+1 := by
    intro h
    have eq := neg_one_of_dvd h
    have fixed : (-(2 : ZMod q)^j)^r = 1 := by
      rw [ro.neg_pow,← pow_mul,mul_comm j r,eq,neg_neg]
    have rd := orderOf_dvd_of_pow_eq_one fixed
    rw [(pu q hq).2.2] at rd
    exact bad.2 ((Nat.prime_dvd_prime_iff_eq hl rp).mp rd).symm
  have div := qs.trans sub
  rw [alone] at div
  have qp := (Nat.prime_dvd_prime_iff_eq prime pp).mp ((prime.dvd_mul.mp div).resolve_left no)
  subst q
  have le := first_order_bound p5 qs
  rw [order] at le
  have lt : j < r*j := by have := rp.two_le; nlinarith
  have := Nat.mul_lt_mul_of_pos_left lt hl.pos
  omega

/-- The prime factor of the half-order is also bounded by the index times
the binary digit count of p, even if the index varies with p. -/
theorem index_size {p l k t : ℕ} (pp : p.Prime) (p5 : 5 ≤ p) (hl : 0 < l) (hk : 0 < k)
    (order : orderOf (2 : ZMod p) = 2*(l*k))
    (cost : k*(l-1) ≤ (Nat.log 2 p+1)*t) (card : t ≤ (p-1)/(2*l)) :
    l-1 ≤ ((p-1)/orderOf (2 : ZMod p))*(Nat.log 2 p+1) := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro zero
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp zero
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let D := (p-1)/orderOf (2 : ZMod p)
  have eq : D*orderOf (2 : ZMod p) = p-1 :=
    Nat.div_mul_cancel (ZMod.orderOf_dvd_card_sub_one nz)
  have split : p-1 = (D*k)*(2*l) := by rw [← eq,order]; ring
  rw [split,Nat.mul_div_cancel _ (by omega : 0 < 2*l)] at card
  apply Nat.le_of_mul_le_mul_left _ hk
  change k*(l-1) ≤ k*(D*(Nat.log 2 p+1))
  calc
    k*(l-1) ≤ (Nat.log 2 p+1)*t := cost
    _ ≤ (Nat.log 2 p+1)*(D*k) := Nat.mul_le_mul_left _ card
    _ = _ := by ring

/-- Bound l when the quotient is the largest prime and k has prime support in {2,l}. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 →
    let D := (p-1)/orderOf (2 : ZMod p)
    3*p ≤ 16*D+8*D*((Nat.log 2 (8*D)+1)*Nat.primeCounting p)+5 →
    (¬ p ∣ padicValNat 2 n) → (¬ p^2 ∣ 2^(p-1)-1) →
    ∀ l k : ℕ, l.Prime → 3 < l → 0 < k →
    orderOf (2 : ZMod p) = 2*(l*k) → 2^(l*k)+1 = (2^k+1)*p →
    (∀ r : ℕ, r.Prime → r ∣ k → r = 2 ∨ r = l) →
    k*(l-1) ≤ Nat.log 2 p+1 → l ≤ B

/-- Bound l when at least two distinct prime factors occupy the progression. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 →
    let D := (p-1)/orderOf (2 : ZMod p)
    3*p ≤ 16*D+8*D*((Nat.log 2 (8*D)+1)*Nat.primeCounting p)+5 →
    (¬ p ∣ padicValNat 2 n) → (¬ p^2 ∣ 2^(p-1)-1) →
    ∀ l k : ℕ, l.Prime → 3 < l → 0 < k →
    orderOf (2 : ZMod p) = 2*(l*k) → ∀ T : Finset ℕ, p ∈ T → 2 ≤ T.card →
    2^(l*k)+1 = (2^k+1)*(∏ q ∈ T,q) →
    (∀ q ∈ T, q ∈ n.primeFactors ∧ 2*l ∣ q-1 ∧ orderOf (-(2 : ZMod q)^k) = l) →
    k*(l-1) ≤ (Nat.log 2 p+1)*T.card → T.card ≤ (p-1)/(2*l) →
    l-1 ≤ ((p-1)/orderOf (2 : ZMod p))*(Nat.log 2 p+1) → l ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨Finset.range (max 3 (max B C)+1),?_⟩
  intro n hn rep five e re ra p hp big hit other D screen exponent lift l hl divides
  apply Finset.mem_range.mpr
  by_cases large : 3 < l
  · have pp := Nat.prime_of_mem_primeFactors hp
    have p5 := big 5 (Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩)
    obtain ⟨dp,order,seed⟩ := half_seed hn pp p5 hit
    obtain ⟨k,fac⟩ := divides
    rw [fac] at dp order seed
    have kp : 0 < k := by by_contra! h; simp [show k=0 by omega] at dp
    obtain ⟨T,prod,props⟩ := prime_layer hn.2.ne' hl large kp rep seed
    have cap := layer_size hl.pos prod (fun q hq => big q (props q hq).1)
    have pT : p ∈ T := by
      have hit' := half_order_hit pp p5 hit
      rw [fac,prod] at hit'
      have no : ¬ p ∣ 2^k+1 := by
        intro h
        have bound := first_order_bound p5 h
        rw [order] at bound
        nlinarith
      have div := (pp.dvd_mul.mp hit').resolve_left no
      obtain ⟨q,hq,pq⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp div
      have pq' := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors (props q hq).1)).mp pq
      exact pq' ▸ hq
    by_cases one : T = {p}
    · rw [one] at prod cap
      simp only [Finset.prod_singleton,Finset.card_singleton,mul_one] at prod cap
      have support := lone_prime_support hn.2.ne' hl large kp p5 rep seed order prod pp
      have bound := hB n hn rep five e re ra p hp big hit other screen exponent lift l k hl large kp order prod support cap
      omega
    · have two : 2 ≤ T.card := by
        by_contra! small
        apply one
        ext q
        rw [Finset.mem_singleton]
        exact ⟨fun hq => Finset.card_le_one.mp (by omega : T.card ≤ 1) q hq p pT,
          fun eq => eq ▸ pT⟩
      have card := progression_card hl.pos (fun q hq =>
        ⟨(Nat.prime_of_mem_primeFactors (props q hq).1).one_lt,big q (props q hq).1,(props q hq).2.1⟩)
      have index := index_size pp p5 hl.pos kp order cap card
      have bound := hC n hn rep five e re ra p hp big hit other screen exponent lift l k hl large kp order T pT two
        prod props cap card index
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2_H1_R1
