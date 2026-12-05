import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2

/-!
Fix a repeated odd prime r outside the seed. Two bounds suffice. The first
bounds simple primes coming from the seed or from a repeated prime other
than r. The second bounds the sum of base Fermat valuations at r from
repeated suppliers only. Neither hypothesis bounds the simple primes coming
from the r-component or their contributions back to r.

Write V for r together with all simple odd primes above B+1, where B is the
first bound. All suppliers of a prime of V other than r belong to V.
An incoming supplier of r with positive exponent-lifting term is repeated;
each layer forces a distinct divisor of its shifted component. Those divisors
belong to the repeated set or the bounded range of simple primes. This caps
the total lifting term, hence also the external valuation w entering V at r.

The product of components in V divides r^w times the product of their
half-successors. For any such component x, (x+1)/2 is at most 2x/3.
Consequently (3/2)^|V| is at most r^w. This bounds the rank without
requiring a bound on the valuation supplied by the large simple primes.

The order witnesses and LTE identity are from @Pixelstorm44, PR #43138.
The bounded-rank argument follows @Rexarrior, PR #42900 and its merged
UnitaryCoreAudit antecedent. The parent reduction is by @Mapika.
-/
-- Credit: @Rexarrior

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_mul_le)



-- The cofactor of x+1 in x^r+1 contains a prime different from r
-- at which -x has exact order r.
private theorem new_prime {r x : ℕ} (rp : r.Prime) (hr : 3 ≤ r) (hx : 3 ≤ x)
    (hd : r ∣ x+1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^r+1 ∧ 2*r ∣ q-1 ∧ orderOf (-(x : ZMod q)) = r := by
  let : Fact r.Prime := ⟨rp⟩
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x+1 ∣ x^r+1 by simpa using ro.nat_add_dvd_pow_add_pow x 1)
  have rx := Nat.le_of_dvd (by omega) hd
  have htbig : r < t := by
    have hl := Nat.pow_le_pow_right (by omega : 0 < x) hr
    by_contra! hc
    have hlt := Nat.mul_le_mul_left (x+1) (le_trans hc rx)
    nlinarith [Nat.mul_le_mul_right (x^2) hx]
  have hv := padicValNat.pow_add_pow ro hd (show ¬ r ∣ x by
    intro h
    have : r ∣ 1 := (Nat.dvd_add_right h).mp hd
    exact rp.not_dvd_one this) ro
  simp only [one_pow, ht, padicValNat.mul (by omega : x+1 ≠ 0) (by omega : t ≠ 0),
    padicValNat.self rp.one_lt, Nat.add_left_cancel_iff] at hv
  have rt : r ∣ t := (dvd_iff_padicValNat_ne_zero (p := r) (by omega : t ≠ 0)).mpr (by omega)
  obtain ⟨s,hs⟩ := rt
  have sgt : 1 < s := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h] at hs <;> omega
  obtain ⟨q, qp, qs⟩ := Nat.exists_prime_and_dvd sgt.ne'
  let : Fact q.Prime := ⟨qp⟩
  have qr : q ≠ r := by
    rintro rfl
    have h2 : q^2 ∣ t := by rw [hs,pow_two]; exact Nat.mul_dvd_mul_left q qs
    have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp h2
    omega
  have qt : q ∣ t := qs.trans (hs ▸ dvd_mul_left s r)
  have qt0 := (ZMod.natCast_eq_zero_iff t q).mpr qt
  have qbig : q ∣ x^r+1 := qt.trans (ht ▸ dvd_mul_left t (x+1))
  have hgeom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ))^i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [ro.neg_pow] at g
    have eqn : (x : ℤ)^r+1 = (x+1)*t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ)+1 ≠ 0 by positivity)
    linarith only [g,eqn,mul_comm (t : ℤ) (x+1), mul_neg (∑ i ∈ Finset.range r, (-(x : ℤ))^i) ((x:ℤ)+1),
      show -(x:ℤ)-1 = -((x:ℤ)+1) by ring]
  have hne : -(x : ZMod q) ≠ 1 := by
    intro h
    have g := congrArg (Int.castRingHom (ZMod q)) hgeom
    simp [h] at g
    exact qr ((Nat.prime_dvd_prime_iff_eq qp rp).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans qt0)))
  have hpow := (ZMod.natCast_eq_zero_iff _ q).mpr qbig
  push_cast at hpow
  have hp1 : (-(x : ZMod q)) ^ r = 1 := by rw [ro.neg_pow]; linear_combination -hpow
  have ord : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hx0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow rp.ne_zero] at hp1
  have rd : r ∣ q-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have q2 : q ≠ 2 := by
    rintro rfl
    exact rp.not_dvd_one rd
  exact ⟨q,qp,qbig, (Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩) rd, ord⟩

-- LTE at the Fermat exponent replaces the variable exponent by its valuation.
private theorem weight {r p e : ℕ} (rp : r.Prime) (hr : 2 < r) (hp : 1 < p)
    (he : 0 < e) (hd : r ∣ p^e+1) :
    padicValNat r (p^e+1) = padicValNat r (p^(r-1)-1) + padicValNat r e := by
  let : Fact r.Prime := ⟨rp⟩
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := ro
  have hrk : r-1 = 2*k := by omega
  have hk0 : k ≠ 0 := by omega
  have ybig : 1 < p^e := Nat.one_lt_pow he.ne' hp
  have hpb : 1 < p^(r-1) := Nat.one_lt_pow (by omega) hp
  have zp := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at zp
  have zne : (p : ZMod r) ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at zp
  have flt : r ∣ p^(r-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [Nat.cast_sub hpb.le, Nat.cast_pow, Nat.cast_one, ZMod.pow_card_sub_one_eq_one zne, sub_self]
  have cop : ¬ r ∣ p := fun h => zne ((ZMod.natCast_eq_zero_iff _ r).mpr h)
  have ysq : (p^e)^2 - 1 = (p^e+1)*(p^e-1) := by simpa using Nat.pow_two_sub_pow_two (p^e) 1
  have yn : ¬ r ∣ p^e-1 := by
    intro hh
    have zz := (ZMod.natCast_eq_zero_iff _ r).mpr hh
    rw [Nat.cast_sub ybig.le, Nat.cast_pow, Nat.cast_one] at zz
    have ztwo : (2 : ZMod r) = 0 := by linear_combination zp - zz
    have dr : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using ztwo)
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) dr)
  have v₁ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega)) hpb flt
    (fun h => cop (rp.dvd_of_dvd_pow h)) he.ne'
  have v₂ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega))
    (show 1 < (p^e)^2 from Nat.one_lt_pow (by decide) ybig)
    (show r ∣ (p^e)^2-1 by rw [ysq]; exact dvd_mul_of_dvd_left hd _)
    (fun h => cop (rp.dvd_of_dvd_pow (rp.dvd_of_dvd_pow h))) hk0
  have hvk : ¬ r ∣ k := fun h => by have := Nat.le_of_dvd (by omega : 0 < k) h; omega
  rw [one_pow] at v₁ v₂
  rw [ysq, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd yn,
      padicValNat.eq_zero_of_not_dvd hvk, add_zero, add_zero] at v₂
  rw [← pow_mul] at v₁
  rw [← pow_mul, ← pow_mul] at v₂
  have exp : (r-1)*e = e*(2*k) := by rw [hrk, Nat.mul_comm]
  rw [exp] at v₁
  simpa only [Nat.mul_assoc] using v₂.symm.trans v₁


private theorem layers {n r p m a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (hr : 2 < r) (pm : p ∈ n.primeFactors) (hp : 3 ≤ p)
    (hm : 0 < m) (he : n.factorization p = m*r^a) (hd : r ∣ p^n.factorization p+1) :
    ∀ j < a, ∃ q ∈ n.primeFactors, 2*r^(j+1) ∣ q-1 ∧
      orderOf (-((p : ZMod q)^m)) = r^(j+1) ∧ q ∣ p^n.factorization p+1 := by
  let : Fact r.Prime := ⟨rp⟩
  intro j hj
  let x := (p^m)^(r^j)
  let b := a-(j+1)
  have ex : p^n.factorization p = (x^r)^(r^b) := by
    have ba : j+1+b = a := by dsimp [b]; omega
    rw [he, ← ba, pow_add r (j+1) b, pow_succ r j]
    simp only [x, ← pow_mul, Nat.mul_assoc]
  have ro := rp.odd_of_ne_two (by omega)
  have dx : r ∣ x+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [ex] at z
    push_cast at z ⊢
    simpa only [ZMod.pow_card_pow, ZMod.pow_card] using z
  have hx : 3 ≤ x := by
    exact hp.trans ((Nat.le_self_pow hm.ne' p).trans (Nat.le_self_pow (pow_ne_zero _ rp.ne_zero) _))
  obtain ⟨q,qp,qd,hsmall,ord⟩ := new_prime rp hr hx dx
  let : Fact q.Prime := ⟨qp⟩
  have q2 : q ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 2-1) hsmall
    omega
  have qd' : q ∣ p^n.factorization p+1 := by
    rw [ex]
    apply qd.trans
    simpa using (ro.pow (n := b)).nat_add_dvd_pow_add_pow (x^r) 1
  have dn : q ∣ n := by
    apply ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    apply qd'.trans
    rw [← prod_eq_two_mul hn, Nat.add_comm (p^n.factorization p) 1]
    exact Finset.dvd_prod_of_mem _ pm
  have base : (-(p : ZMod q)^m)^(r^j) = -(x : ZMod q) := by
    rw [(ro.pow (n := j)).neg_pow]
    simp [x]
  have ord' : orderOf (-(p : ZMod q)^m) = r^(j+1) := by
    apply orderOf_eq_prime_pow
    · rw [base]
      intro hh
      rw [hh, orderOf_one] at ord
      omega
    · rw [pow_succ, pow_mul, base, ← ord, pow_orderOf_eq_one]
  have zne : -(p : ZMod q)^m ≠ 0 := by
    intro h
    have z := pow_orderOf_eq_one (-(p : ZMod q)^m)
    rw [ord', h, zero_pow (pow_ne_zero _ rp.ne_zero)] at z
    exact zero_ne_one z
  have dr : r^(j+1) ∣ q-1 := ord' ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one zne)
  have dt : 2 ∣ q-1 := by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,dn,hn.2.ne'⟩,
    ((Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).pow_right _).mul_dvd_of_dvd_of_dvd dt dr,ord',qd'⟩


private theorem count_layers {n r p m a : ℕ} (rp : r.Prime)
    (h : ∀ j < a, ∃ q ∈ n.primeFactors, 2*r^(j+1) ∣ q-1 ∧
      orderOf (-((p : ZMod q)^m)) = r^(j+1) ∧ q ∣ p^n.factorization p+1) :
    a ≤ (n.primeFactors.filter fun q => 2*r ∣ q-1 ∧ q ∣ p^n.factorization p+1).card := by
  classical
  let f (j : ℕ) := if hj : j < a then (h j hj).choose else 0
  have spec (j : ℕ) (hj : j < a) : f j ∈ n.primeFactors ∧ 2*r^(j+1) ∣ f j-1 ∧
      orderOf (-((p : ZMod (f j))^m)) = r^(j+1) ∧ f j ∣ p^n.factorization p+1 := by
    rw [show f j = (h j hj).choose from dif_pos hj]
    exact (h j hj).choose_spec
  rw [← Finset.card_range a]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hq,hd,_,hc⟩ := spec j (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨hq,(Nat.mul_dvd_mul_left 2 (dvd_pow_self r (Nat.succ_ne_zero j))).trans hd,hc⟩
  · intro i hi j hj hij
    have h₁ := (spec i (Finset.mem_range.mp hi)).2.2.1
    rw [hij] at h₁
    have eqn := h₁.symm.trans (spec j (Finset.mem_range.mp hj)).2.2.1
    exact Nat.succ.inj ((Nat.pow_right_injective rp.two_le) eqn)

private theorem residue_test {p r e : ℕ} (rp : r.Prime) (pp : p.Prime) (ne : p ≠ r) :
    r ∣ p^(e % (r-1))+1 ↔ r ∣ p^e+1 := by
  let : Fact r.Prime := ⟨rp⟩
  have nz : (p : ZMod r) ≠ 0 := by
    intro hz
    exact ne ((Nat.prime_dvd_prime_iff_eq rp pp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← pow_eq_pow_mod e (ZMod.pow_card_sub_one_eq_one nz)]

private theorem balance {r n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime)
    (hr : 2 < r) (hno : ¬ r ∣ 2^padicValNat 2 n+1) :
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∀ p, p ∈ D ↔ p ∈ n.primeFactors ∧ r ∣ p^n.factorization p+1) ∧
    n.factorization r = ∑ p ∈ D, (padicValNat r (p^(r-1)-1) + padicValNat r (n.factorization p)) := by
  classical
  dsimp only
  let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
  have mem (p : ℕ) : p ∈ D ↔ p ∈ n.primeFactors ∧ r ∣ p^n.factorization p+1 := by
    constructor
    · intro h
      obtain ⟨hp,_,hne,hd⟩ := Finset.mem_filter.mp h
      exact ⟨hp,(residue_test rp (Nat.prime_of_mem_primeFactors hp) hne).mp hd⟩
    · rintro ⟨hp,hd⟩
      obtain ⟨h2,hr'⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.supplier_ne rp hp hno (by simpa [Nat.add_comm] using hd)
      exact Finset.mem_filter.mpr ⟨hp,h2,hr',(residue_test rp (Nat.prime_of_mem_primeFactors hp) hr').mpr hd⟩
  refine ⟨mem,?_⟩
  have ht := congrArg (fun u : ℕ => u.factorization r) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (show ∀ p ∈ n.primeFactors, 1+p^n.factorization p ≠ 0 by intros; positivity), Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (show ¬ r ∣ 2 by
      intro h; exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) h)), zero_add] at ht
  rw [← ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  split_ifs with h
  · have hd := ((mem p).mp (Finset.mem_filter.mpr ⟨hp,h⟩)).2
    rw [Nat.factorization_def _ rp, Nat.add_comm]
    exact weight rp hr pp.one_lt ep hd
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact h (Finset.mem_filter.mp ((mem p).mpr ⟨hp,by simpa [Nat.add_comm] using hd⟩)).2

private theorem lifting_sum_bound (n r B : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hrS : r ∈ S)
    (hr : 2 < r) (hc : S.card ≤ 20) (hno : ¬ r ∣ 2^padicValNat 2 n+1)
    (hb : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S →
      (q ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ b ∈ S, b ≠ r ∧ q ∣ b ^ n.factorization b + 1) → q ≤ B)
    : (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ r ∧
      r ∣ p^(n.factorization p % (r-1))+1), padicValNat r (n.factorization p)) ≤ 20*(B+23) := by
  classical
  let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
  have rp := ((hm r).mp hrS).1
  obtain ⟨mem,hsum⟩ := balance hn rp hr hno
  change ∀ p, p ∈ D ↔ _ at mem
  have hsmall (p : ℕ) (hp : p ∈ D) (hpS : p ∈ S) :
      padicValNat r (n.factorization p) ≤ B+23 := by
    obtain ⟨pf,ds⟩ := (mem p).mp hp
    obtain ⟨_,p2,pr,_⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors pf
    let e := n.factorization p
    have ep : 0 < e := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    let a := e.factorization r
    let m := e / r^a
    have em : e = m*r^a := by rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self e r).symm
    have ly := layers hn rp hr pf (lt_of_le_of_ne pp.two_le p2.symm)
      (Nat.ordCompl_pos r ep.ne') em ds
    have hh := count_layers rp ly
    let F := n.primeFactors.filter fun q => 2*r ∣ q-1 ∧ q ∣ p^n.factorization p+1
    have hsub : F ⊆ insert 2 (S ∪ Finset.range (B+1)) := by
      intro q hq
      obtain ⟨hqn,_,hdiv⟩ := Finset.mem_filter.mp hq
      by_cases h2 : q = 2
      · simp [h2]
      apply Finset.mem_insert_of_mem
      by_cases hS : q ∈ S
      · exact Finset.mem_union_left _ hS
      · apply Finset.mem_union_right
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb q hqn h2 hS (Or.inr ⟨p,hpS,pr,hdiv⟩)))
    have hle := Finset.card_le_card hsub
    have hi := Finset.card_insert_le 2 (S ∪ Finset.range (B+1))
    have hu := Finset.card_union_le S (Finset.range (B+1))
    rw [Finset.card_range] at hu
    change a ≤ F.card at hh
    change padicValNat r e ≤ B+23
    rw [← Nat.factorization_def e rp]
    change a ≤ B+23
    omega
  let K := D.filter (· ∈ S)
  have heq : ∑ p ∈ K, padicValNat r (n.factorization p) =
      ∑ p ∈ D, padicValNat r (n.factorization p) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    obtain ⟨pf,p2,_,_⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors pf
    have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    have hone : n.factorization p = 1 := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hp,(hm p).mpr ⟨pp,p2,
        (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩⟩)
    simp [hone]
  rw [← heq]
  have hval := Finset.sum_le_card_nsmul K (fun p => padicValNat r (n.factorization p))
    (B+23) (fun p hp => hsmall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have hk : K.card ≤ 20 := (Finset.card_le_card (show K ⊆ S from fun _ hp => (Finset.mem_filter.mp hp).2)).trans hc
  simp only [nsmul_eq_mul] at hval
  exact hval.trans (Nat.mul_le_mul_right _ hk)

private theorem product_ratios {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, (1 + (1 : ℚ) / f i)) =
    (∏ i ∈ s, (f i + 1 : ℕ) : ℕ) / ((∏ i ∈ s, f i : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi0 : (f i : ℚ) ≠ 0 := by exact_mod_cast (hf i hi).ne'
  field_simp

private theorem one_add_pow_upper {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private theorem exists_small_component {s : Finset ℕ} {f : ℕ → ℕ} {D m k : ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hk : s.card ≤ k)
    (hm : 0 < m) (hmD : m ≤ D)
    (hdiv : (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1)) :
    ∃ i ∈ s, f i ≤ D * 2 ^ k := by
  classical
  by_contra! hlarge
  let T := D * 2 ^ k
  let x : ℚ := 1 / ((T : ℚ) + 1)
  have hT : (T : ℚ) + 1 > 0 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ hT]
    have : (0 : ℚ) ≤ T := by positivity
    linarith
  have hup : ∀ i ∈ s, (1 + (1 : ℚ) / f i) ≤ 1 + x := by
    intro i hi
    have h : T + 1 ≤ f i := by have := hlarge i hi; omega
    have hq : (T : ℚ) + 1 ≤ f i := by exact_mod_cast h
    exact add_le_add_right (one_div_le_one_div_of_le hT hq) 1
  have hprod := Finset.prod_le_prod
    (fun i _ => show 0 ≤ (1 + (1 : ℚ) / f i) by positivity) hup
  rw [Finset.prod_const] at hprod
  have hcard : (1 + x) ^ s.card ≤ (1 + x) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hlo : (1 : ℚ) < ∏ i ∈ s, (1 + (1 : ℚ) / f i) := by
    obtain ⟨i, hi⟩ := hs
    have hfi : (0 : ℚ) < f i := by exact_mod_cast hf i hi
    have hfactor : (1 : ℚ) < 1 + (1 : ℚ) / f i := by
      have : 0 < (1 : ℚ) / f i := by positivity
      linarith
    rw [← Finset.mul_prod_erase s (fun j => 1 + (1 : ℚ) / f j) hi]
    have hrest : (1 : ℚ) ≤ ∏ j ∈ s.erase i, (1 + (1 : ℚ) / f j) :=
      Finset.one_le_prod fun j _ => by
        have : 0 ≤ (1 : ℚ) / f j := by positivity
        linarith
    exact hfactor.trans_le (le_mul_of_one_le_right (by positivity) hrest)
  obtain ⟨w, hw⟩ := hdiv
  have hP : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  have hwQ : (m : ℚ) * (∏ i ∈ s, (1 + (1 : ℚ) / f i)) = w := by
    rw [product_ratios hf, ← mul_div_assoc]
    have hPq : (0 : ℚ) < ((∏ i ∈ s, f i : ℕ) : ℚ) := by exact_mod_cast hP
    apply (div_eq_iff hPq.ne').mpr
    exact_mod_cast hw.trans (mul_comm _ _)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hlower : m < w := by
    exact_mod_cast (show (m : ℚ) < w by
      rw [← hwQ]
      exact lt_mul_of_one_lt_right hmQ hlo)
  have hupper : (w : ℚ) < (m : ℚ) + 1 := by
    rw [← hwQ]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hprod.trans (hcard.trans (one_add_pow_upper hx0 hx1 k))) hmQ.le)
    have hdQ : (m : ℚ) ≤ D := by exact_mod_cast hmD
    have hTd : (T : ℚ) = (D : ℚ) * (2 : ℚ) ^ k := by dsimp [T]; push_cast; rfl
    have hpow : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
    have hh : (m : ℚ) * ((2 : ℚ) ^ k - 1) < (T : ℚ) + 1 := by
      rw [hTd]
      nlinarith [mul_nonneg (sub_nonneg.mpr hdQ) hpow]
    dsimp [x]
    rw [mul_one_div, mul_add, mul_one, ← mul_div_assoc, add_lt_add_iff_left, div_lt_iff₀ hT]
    simpa using hh
  have : w < m + 1 := by exact_mod_cast hupper
  omega

/-- Bounded external factors and a bounded number of components bound their product. -/
private theorem bounded_of_card (k : ℕ) :
    ∀ D : ℕ, ∃ B : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ),
      s.card ≤ k → (∀ i ∈ s, 0 < f i) → 0 < m → m ≤ D →
      (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1) → ∏ i ∈ s, f i ≤ B := by
  induction k with
  | zero =>
    intro D
    refine ⟨1, fun s f m hk _ _ _ _ => ?_⟩
    simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)]
  | succ k ih =>
    intro D
    let T := D * 2 ^ (k + 1)
    obtain ⟨B, hB⟩ := ih (D * (T + 1))
    refine ⟨max 1 (T * B), fun s f m hk hf hm hmD hdiv => ?_⟩
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hsmall⟩ := exists_small_component hs hf hk hm hmD hdiv
      have hc : (s.erase i).card ≤ k := by
        have := Finset.card_erase_add_one hi
        omega
      have hdiv' : (∏ j ∈ s.erase i, f j) ∣
          (m * (f i + 1)) * ∏ j ∈ s.erase i, (f j + 1) := by
        rw [mul_assoc m, Finset.mul_prod_erase s (fun j => f j + 1) hi]
        exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset i s)).trans hdiv
      have ht : f i ≤ T := hsmall
      have hrest := hB (s.erase i) f (m * (f i + 1)) hc
        (fun j hj => hf j (Finset.mem_of_mem_erase hj)) (by positivity)
        (Nat.mul_le_mul hmD (Nat.add_le_add_right ht 1)) hdiv'
      rw [← Finset.mul_prod_erase s f hi]
      exact (Nat.mul_le_mul ht hrest).trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty]
      exact le_max_left _ _

private theorem bound_of_rank (k : ℕ) : ∃ A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → padicValNat 2 n ≤ A := by
  obtain ⟨A,hA⟩ := bounded_of_card k 1
  refine ⟨A, fun n hn hk => ?_⟩
  have hn' := prod_primeFactors_pow_self hn.2.ne'
  have hprod : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2*n := by
    simpa only [add_comm] using prod_eq_two_mul hn
  have hdiv : (∏ p ∈ n.primeFactors, p ^ n.factorization p) ∣
      1 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    rw [hn',hprod,one_mul]
    exact dvd_mul_left _ _
  have hbound := hA n.primeFactors (fun p => p ^ n.factorization p) 1 hk
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (by decide) le_rfl hdiv
  rw [hn'] at hbound
  exact (padicValNat_le_nat_log n).trans ((Nat.log_le_self _ _).trans hbound)



open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul factorization_ppart ppart_ne_zero two_mul_le)

theorem flow_div {n r B w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hr : r ∈ S)
    (hb : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S →
      (q ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ b ∈ S, b ≠ r ∧ q ∣ b ^ n.factorization b + 1) → q ≤ B) :
    let V := insert r (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S ∧ B+1 < p))
    (∑ b ∈ n.primeFactors \ V, (1+b^n.factorization b).factorization r) ≤ w →
    (∏ b ∈ V, b^n.factorization b) ∣ r^w * ∏ b ∈ V, ((b^n.factorization b+1)/2) := by
  classical
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S ∧ B+1 < p)
  let V := insert r P
  let N := n.primeFactors
  let f (b : ℕ) := b^n.factorization b+1
  change (∑ b ∈ N \ V, (1+b^n.factorization b).factorization r) ≤ w → _
  intro hw
  have hw' : (∑ b ∈ N \ V, (f b).factorization r) ≤ w := by simpa only [f, Nat.add_comm] using hw
  obtain ⟨rp,hr2,hrsq⟩ := (hS r).mp hr
  have hrn : r ∈ N := Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hrsq, hn.2.ne'⟩
  have hsub : V ⊆ N := Finset.insert_subset_iff.mpr ⟨hrn,Finset.filter_subset _ _⟩
  have hodd (p : ℕ) (hp : p ∈ V) : p ≠ 2 := by
    rcases Finset.mem_insert.mp hp with h|h
    · simpa [h] using hr2
    · exact (Finset.mem_filter.mp h).2.1
  have htwo (p : ℕ) (hp : p ∈ V) : 2 ∣ f p := by
    have hpo := (Nat.prime_of_mem_primeFactors (hsub hp)).odd_of_ne_two (hodd p hp)
    exact (hpo.pow.add_odd (by decide : Odd 1)).two_dvd
  have hhalf (p : ℕ) (hp : p ∈ V) : f p / 2 ≠ 0 := by
    have hpos : 0 < f p := by dsimp [f]; positivity
    have := Nat.le_of_dvd hpos (htwo p hp)
    omega
  have hhalves := Finset.prod_ne_zero_iff.mpr hhalf
  apply (Nat.factorization_le_iff_dvd (ppart_ne_zero hsub)
    (Nat.mul_ne_zero (pow_ne_zero w rp.ne_zero) hhalves)).mp
  intro q
  rw [factorization_ppart hsub]
  split_ifs with hq
  · have qp := Nat.prime_of_mem_primeFactors (hsub hq)
    have hq2 : ¬q ∣ 2 := fun h => hodd q hq ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
    have hbalance := congrArg (fun x : ℕ => x.factorization q) (prod_eq_two_mul hn)
    simp only [Nat.factorization_prod_apply (show ∀ p ∈ n.primeFactors,
      1+p^n.factorization p ≠ 0 by intros; positivity), Nat.factorization_mul (by decide : 2 ≠ 0)
      hn.2.ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2, zero_add] at hbalance
    have heq : ∑ b ∈ N, (f b).factorization q = n.factorization q := by
      simpa only [N, f, Nat.add_comm] using hbalance
    rw [← Finset.sum_sdiff hsub] at heq
    rw [Nat.factorization_mul (pow_ne_zero _ rp.ne_zero) hhalves, Finsupp.add_apply,
      Nat.factorization_prod_apply hhalf]
    have hhalfsum : (∑ b ∈ V, (f b / 2).factorization q) = ∑ b ∈ V, (f b).factorization q := by
      apply Finset.sum_congr rfl
      intro b hbV
      rw [Nat.factorization_div (htwo b hbV), Finsupp.tsub_apply, Nat.factorization_eq_zero_of_not_dvd hq2, Nat.sub_zero]
    change n.factorization q ≤ (r^w).factorization q + ∑ b ∈ V, (f b / 2).factorization q
    rw [hhalfsum, ← heq]
    apply Nat.add_le_add_right
    by_cases hqr : q = r
    · subst q
      simpa [rp.factorization_pow] using hw'
    · have hqP := (Finset.mem_insert.mp hq).resolve_left hqr
      obtain ⟨hqN,hqne,hqS,hqbig⟩ := Finset.mem_filter.mp hqP
      have hzero : (∑ p ∈ N \ V, (f p).factorization q) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hpN,hpn⟩ := Finset.mem_sdiff.mp hp
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hpr : p ≠ r := fun h => hpn (h ▸ Finset.mem_insert_self _ _)
        by_cases hp2 : p = 2
        · subst p
          have hs : q ∣ 2^padicValNat 2 n+1 := by simpa [f,Nat.factorization_def n Nat.prime_two] using hd
          have := hb q hqN hqne hqS (Or.inl hs)
          omega
        by_cases hpS : p ∈ S
        · have := hb q hqN hqne hqS (Or.inr ⟨p,hpS,hpr,hd⟩)
          omega
        have hpsmall : p ≤ B+1 := by
          by_contra! h
          exact hpn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpN,hp2,hpS,h⟩))
        have pp := Nat.prime_of_mem_primeFactors hpN
        have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpN)
        have hone : n.factorization p = 1 := by
          by_contra h
          exact hpS ((hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
        have hd' : q ∣ p+1 := by simpa [f,hone] using hd
        have := two_mul_le qp hqne pp hp2 hd'
        omega
      rw [hzero]
      exact Nat.zero_le _
  · exact Nat.zero_le _



/-- Each component of size at least three loses a factor of at least (3/2)
when adding one and taking half. A common divisibility witness bounds their number. -/
theorem flow_card_le {V : Finset ℕ} {f : ℕ → ℕ} {r w : ℕ}
    (hr : 0 < r) (hf : ∀ x ∈ V, 3 ≤ f x)
    (hd : (∏ x ∈ V, f x) ∣ r ^ w * ∏ x ∈ V, ((f x + 1) / 2)) :
    ((3 : ℚ) / 2) ^ V.card ≤ (r : ℚ) ^ w := by
  let P := ∏ x ∈ V, f x
  let Q := ∏ x ∈ V, ((f x + 1) / 2)
  have hP : 0 < P := Finset.prod_pos fun x hx => lt_of_lt_of_le (by decide : 0 < 3) (hf x hx)
  have hQ : 0 < Q := Finset.prod_pos fun x hx => by have := hf x hx; omega
  have hPQ : P ≤ r ^ w * Q := Nat.le_of_dvd (Nat.mul_pos (pow_pos hr _) hQ) hd
  have hterm : 3 ^ V.card * Q ≤ 2 ^ V.card * P := by
    dsimp [P, Q]
    rw [← Finset.prod_const 3, ← Finset.prod_const 2, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun x hx => ?_
    have hdiv := Nat.div_mul_le_self (f x + 1) 2
    have hx := hf x hx
    omega
  have hcancel : 3 ^ V.card ≤ r ^ w * 2 ^ V.card := by
    apply Nat.le_of_mul_le_mul_right _ hP
    calc
      3 ^ V.card * P ≤ 3 ^ V.card * (r ^ w * Q) := Nat.mul_le_mul_left _ hPQ
      _ = r ^ w * (3 ^ V.card * Q) := by ac_rfl
      _ ≤ r ^ w * (2 ^ V.card * P) := Nat.mul_le_mul_left _ hterm
      _ = (r ^ w * 2 ^ V.card) * P := by rw [mul_assoc]
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hcancel

theorem flow_card_nat_le {V : Finset ℕ} {f : ℕ → ℕ} {r w : ℕ}
    (hr : 0 < r) (hf : ∀ x ∈ V, 3 ≤ f x)
    (hd : (∏ x ∈ V, f x) ∣ r ^ w * ∏ x ∈ V, ((f x + 1) / 2)) :
    V.card ≤ 2 * r ^ w := by
  have h := flow_card_le hr hf hd
  have hlin : 1 + (V.card : ℚ) * (1 / 2) ≤ ((3 : ℚ) / 2) ^ V.card := by
    have hBernoulli := one_add_mul_le_pow (a := (1 / 2 : ℚ)) (by norm_num) V.card
    rw [show (1 : ℚ) + 1 / 2 = 3 / 2 by norm_num] at hBernoulli
    exact hBernoulli
  exact_mod_cast (show (V.card : ℚ) ≤ 2 * (r : ℚ) ^ w by linarith)

theorem rank_le_of_flow {n r B w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hrS : r ∈ S)
    (hd : (∏ p ∈ (insert r (n.primeFactors.filter fun p => p ≠ 2 ∧ p ∉ S ∧ B + 1 < p)), p ^ n.factorization p) ∣
      r ^ w * ∏ p ∈ (insert r (n.primeFactors.filter fun p => p ≠ 2 ∧ p ∉ S ∧ B + 1 < p)), ((p ^ n.factorization p + 1) / 2)) :
    n.primeFactors.card ≤ S.card + (B + 2) + 1 + 2 * r ^ w := by
  let V := (insert r (n.primeFactors.filter fun p => p ≠ 2 ∧ p ∉ S ∧ B + 1 < p))
  have hR := (hS r).mp hrS
  have hVc : V.card ≤ 2 * r ^ w := by
    apply flow_card_nat_le hR.1.pos _ hd
    intro p hp
    have hpn : p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
      rcases Finset.mem_insert.mp hp with hpEq | hp
      · rw [hpEq]
        exact ⟨hR.1, hR.2.1, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hR.2.2⟩
      · obtain ⟨hpf, hp2, _, _⟩ := Finset.mem_filter.mp hp
        exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2, Nat.dvd_of_mem_primeFactors hpf⟩
    have hp3 : 3 ≤ p := lt_of_le_of_ne hpn.1.two_le hpn.2.1.symm
    have he := hpn.1.factorization_pos_of_dvd hn.2.ne' hpn.2.2
    exact hp3.trans (Nat.le_self_pow he.ne' p)
  let L := Finset.range (B + 2)
  have hcover : n.primeFactors ⊆ ((S ∪ L) ∪ {2}) ∪ V := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpS))
    by_cases hpL : p < B + 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_range.mpr hpL)))
    by_cases hp2 : p = 2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hp2))
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hp, hp2, hpS, by omega⟩))
  have hcard := Finset.card_le_card hcover
  have hSL := Finset.card_union_le S L
  have hSL2 := Finset.card_union_le (S ∪ L) ({2} : Finset ℕ)
  have hSL2V := Finset.card_union_le ((S ∪ L) ∪ {2}) V
  have hLc : L.card = B + 2 := Finset.card_range _
  rw [Finset.card_singleton] at hSL2
  omega



/-- The valuation supplied outside the distinguished prime and the large simple primes. -/
theorem outside_valuation_bound {n r B C : ℕ} {S D : Finset ℕ}
    (hn : n ≠ 0) (hr : r.Prime)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hno : ¬ r ∣ 2 ^ padicValNat 2 n + 1)
    (hD : ∀ p, p ∈ D ↔ p ∈ n.primeFactors ∧ r ∣ p ^ n.factorization p + 1)
    (hweight : ∀ p ∈ D, (1 + p ^ n.factorization p).factorization r =
      padicValNat r (p ^ (r - 1) - 1) + padicValNat r (n.factorization p))
    (hfermat : (∑ p ∈ D.filter (· ∈ S), padicValNat r (p ^ (r - 1) - 1)) ≤ C)
    (hlifting : (∑ p ∈ D, padicValNat r (n.factorization p)) ≤ 20 * (B + 23)) :
    let P := n.primeFactors.filter fun p => p ≠ 2 ∧ p ∉ S ∧ B + 1 < p
    let V := insert r P
    let E := n.primeFactors \ V
    (∑ p ∈ E, (1 + p ^ n.factorization p).factorization r) ≤
      C + 20 * (B + 23) + (B + 3) ^ 2 := by
  classical
  let P := n.primeFactors.filter fun p => p ≠ 2 ∧ p ∉ S ∧ B + 1 < p
  let E := n.primeFactors \ insert r P
  let w (p : ℕ) := (1 + p ^ n.factorization p).factorization r
  change (∑ p ∈ E, w p) ≤ _
  let R := E.filter (· ∈ S)
  let A := R.filter (· ∈ D)
  have hR : (∑ p ∈ R, w p) ≤ C + 20 * (B + 23) := by
    have hzero : (∑ p ∈ A, w p) = ∑ p ∈ R, w p := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpa
      have hpE := (Finset.mem_filter.mp hp).1
      have hpN := (Finset.mem_sdiff.mp hpE).1
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hpa (Finset.mem_filter.mpr ⟨hp, (hD p).mpr ⟨hpN, by
        simpa only [Nat.add_comm] using hd⟩⟩)
    have hAD : A ⊆ D := fun p hp => (Finset.mem_filter.mp hp).2
    have hADS : A ⊆ D.filter (· ∈ S) := fun p hp =>
      Finset.mem_filter.mpr ⟨hAD hp, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
    have heq : (∑ p ∈ A, w p) =
        ∑ p ∈ A, (padicValNat r (p ^ (r - 1) - 1) + padicValNat r (n.factorization p)) :=
      Finset.sum_congr rfl fun p hp => hweight p (hAD hp)
    rw [← hzero, heq, Finset.sum_add_distrib]
    exact Nat.add_le_add
      ((Finset.sum_le_sum_of_subset hADS).trans hfermat)
      ((Finset.sum_le_sum_of_subset hAD).trans hlifting)
  let L := E.filter (· ∉ S)
  have hsmall (p : ℕ) (hp : p ∈ L) (hp2 : p ≠ 2) : p ≤ B + 1 := by
    obtain ⟨he, hpS⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpN, hpV⟩ := Finset.mem_sdiff.mp he
    exact le_of_not_gt fun hgt =>
      hpV (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpN, hp2, hpS, hgt⟩))
  have hLcard : L.card ≤ B + 3 := by
    have hsub : L ⊆ Finset.range (B + 3) := by
      intro p hp
      apply Finset.mem_range.mpr
      by_cases hp2 : p = 2
      · omega
      · have := hsmall p hp hp2
        omega
    simpa using Finset.card_le_card hsub
  have hL : (∑ p ∈ L, w p) ≤ (B + 3) ^ 2 := by
    have hpoint (p : ℕ) (hp : p ∈ L) : w p ≤ B + 3 := by
      by_cases hp2 : p = 2
      · subst p
        have hzero : w 2 = 0 := by
          dsimp [w]
          rw [Nat.factorization_def _ Nat.prime_two, Nat.add_comm]
          exact Nat.factorization_eq_zero_of_not_dvd hno
        simp [hzero]
      obtain ⟨he, hpS⟩ := Finset.mem_filter.mp hp
      have hpN := (Finset.mem_sdiff.mp he).1
      have hprime := Nat.prime_of_mem_primeFactors hpN
      have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpN)
      have hexp : n.factorization p = 1 := by
        by_contra h
        exact hpS ((hS p).mpr ⟨hprime, hp2,
          (hprime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
      dsimp [w]
      rw [hexp, pow_one]
      apply Nat.factorization_le_of_le_pow
      have hpB := hsmall p hp hp2
      exact (show 1 + p ≤ B + 3 by omega).trans
        ((show B + 3 < 2 ^ (B + 3) from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hr.two_le _))
    calc
      (∑ p ∈ L, w p) ≤ L.card * (B + 3) := Finset.sum_le_card_nsmul L _ _ hpoint
      _ ≤ (B + 3) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hLcard
  rw [← Finset.sum_filter_add_sum_filter_not E (· ∈ S) w]
  exact Nat.add_le_add hR hL

/-- Bound simple primes supplied outside the r-component. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S →
    (q ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ b ∈ S, b ≠ r ∧ q ∣ b ^ n.factorization b + 1) → q ≤ B

/-- Bound base Fermat valuations over the detectable odd suppliers of r. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    (∑ p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S), padicValNat r (p^(r-1)-1)) ≤ B

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro hsimple hfermat
  unfold H1 at hsimple
  unfold H2 at hfermat
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2
  intro r hr
  obtain ⟨B, hB⟩ := hsimple r hr
  obtain ⟨C, hC⟩ := hfermat r hr
  let W := C + 20 * (B + 23) + (B+3)^2
  obtain ⟨A, hA⟩ := bound_of_rank (20 + (B+2) + 1 + 2*r^W)
  refine ⟨A, ?_⟩
  intro n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hrS hno hs
  have hr2 : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (hadm r hrS).1
  have hsimple' : (∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S →
    (q ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ b ∈ S, b ≠ r ∧ q ∣ b ^ n.factorization b + 1) → q ≤ B) :=
    hB n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hrS hno hs
  have hfermat' : (∑ p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p ^ (n.factorization p % (r - 1)) + 1).filter (· ∈ S), padicValNat r (p ^ (r - 1) - 1)) ≤ C :=
    hC n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hrS hno hs
  let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
  have rp := ((hS r).mp hrS).1
  have hD := (balance hn rp hr2 hno).1
  change ∀ p, p ∈ D ↔ _ at hD
  have hwgt (p : ℕ) (hp : p ∈ D) : (1+p^n.factorization p).factorization r =
      padicValNat r (p^(r-1)-1) + padicValNat r (n.factorization p) := by
    obtain ⟨hpf,hd⟩ := (hD p).mp hp
    have pp := Nat.prime_of_mem_primeFactors hpf
    rw [Nat.factorization_def _ rp, Nat.add_comm]
    exact weight rp hr2 pp.one_lt (pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)) hd
  have hlift := lifting_sum_bound n r B S hn hS hrS hr2 hc hno hsimple'
  have hw := outside_valuation_bound hn.2.ne' rp hS hno hD hwgt hfermat' hlift
  have hd := flow_div hn hS hrS hsimple' hw
  have hRank := rank_le_of_flow hn hS hrS hd
  exact hA n hn (hRank.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hc (B+2)) 1) (2*r^W)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2
