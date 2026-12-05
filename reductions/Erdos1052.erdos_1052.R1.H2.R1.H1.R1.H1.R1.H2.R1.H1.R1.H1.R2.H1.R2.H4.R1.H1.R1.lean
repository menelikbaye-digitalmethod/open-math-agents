import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H4.R1.H1
-- Credit: @csjune

/-!
# Prime periods in a six-unit residual balance

Each prime factor of the exponent d is the signed order of an exceptional
prime divisor of the binary source. The distinguished prime p and the
non-1-modulo-24 prime factors of s give at most seven distinct witnesses.

This bound also holds with multiplicity. Restore p and r to the support,
strip the mandatory factor three, and allocate the successive quotients
of 2^d+1 to their supports. A quotient with base b and odd multiplier q
would have to pay the unique power 2^u with u=b(q-1) if it paid no odd prime.
Its deficit from 2^u forces a Mersenne exponent strictly between b and b+2
for odd b at least three. At b=1 it forces the excluded prime seven.
Thus every multiplier consumes an odd prime occurrence from the seven
remaining powers of three. Bounding the two possible kinds of prime
periods by B then gives d ≤ B^7.

The two-source allocation and Mersenne window come from the parent #57479.
The subset gain bound also appears in #78121. The general divisor-count
theorem in merged #69270 gives another approach via the restored support.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1_H1_R1

open Finset ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.BinarySource

private lemma signed_order_dvd {l m : ℕ} (om : Odd m) :
    l ∣ 2 ^ m + 1 ↔ orderOf (-(2 : ZMod l)) ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one, om.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

private lemma prod_mod_one (l : List ℕ) (h : ∀ z ∈ l, z % 24 = 1) : l.prod % 24 = 1 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.prod_cons, Nat.mul_mod, h a (by simp), ih (fun z hz => h z (by simp [hz]))]

/-- Each prime factor of the exponent has a different exceptional binary-source
prime. Its signed order recovers that factor exactly. -/
theorem exceptional_period {q d p s : ℕ} (hq : q.Prime) (hqd : q ∣ d)
    (ho : Odd d) (hres : q % 3 = 1) (source : 2 ^ d + 1 = 3 * p * s) (hp : p.Prime) :
    ∃ l ∈ insert p (s.primeFactors.filter (fun z => z % 24 ≠ 1)),
      l.Prime ∧ l % 24 ≠ 1 ∧ orderOf (-(2 : ZMod l)) = q := by
  obtain ⟨t, ht⟩ := hqd
  have hoqt : Odd (q * t) := ht ▸ ho
  have hqo := (Nat.odd_mul.mp hoqt).1
  have hto := (Nat.odd_mul.mp hoqt).2
  let x := (2 ^ q + 1) / 3
  have hx : 3 * x = 2 ^ q + 1 ∧ x % 24 = 19 := by
    by_cases big : 13 ≤ q
    · exact residue_source big hqo (fun a pa da => (Nat.prime_dvd_prime_iff_eq pa hq).mp da ▸ hres)
    · have lq := hq.two_le
      have oq := Nat.odd_iff.mp hqo
      have : q = 7 := by omega
      subst q
      decide
  have x0 : x ≠ 0 := by have := hx.2; omega
  obtain ⟨l, hl, bad⟩ : ∃ l ∈ x.primeFactorsList, l % 24 ≠ 1 := by
    by_contra! none
    have he := prod_mod_one _ none
    rw [Nat.prod_primeFactorsList x0] at he
    have := hx.2
    omega
  have pl := Nat.prime_of_mem_primeFactorsList hl
  have dl := Nat.dvd_of_mem_primeFactorsList hl
  have nd3 : ¬ l ∣ 3 := by
    intro hd
    have e := (Nat.prime_dvd_prime_iff_eq pl Nat.prime_three).mp hd
    subst l
    have := hx.2
    omega
  have powq : l ∣ 2 ^ q + 1 := hx.1 ▸ dvd_mul_of_dvd_right dl 3
  have whole : 2 ^ q + 1 ∣ 2 ^ d + 1 := by
    simpa only [one_pow, ht, pow_mul] using hto.nat_add_dvd_pow_add_pow (2 ^ q) 1
  have root : l ∣ 3 * p * s := source ▸ powq.trans whole
  have s0 : s ≠ 0 := by rintro rfl; simp at source
  have member : l ∈ insert p (s.primeFactors.filter (fun z => z % 24 ≠ 1)) := by
    rcases pl.dvd_mul.mp root with d3p | ds
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pl hp).mp
        ((pl.dvd_mul.mp d3p).resolve_left nd3)))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pl, ds, s0⟩, bad⟩)
  refine ⟨l, member, pl, bad, ?_⟩
  rcases (Nat.dvd_prime hq).mp ((signed_order_dvd hqo).mp powq) with unit | eq
  · have h := (signed_order_dvd (by decide : Odd (1 : ℕ))).mpr (show orderOf (-(2 : ZMod l)) ∣ 1 by rw [unit])
    exact (nd3 (by simpa using h)).elim
  · exact eq

theorem exponent_prime_count {d p s : ℕ} (ho : Odd d)
    (hmod : ∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1)
    (source : 2 ^ d + 1 = 3 * p * s) (hp : p.Prime) :
    d.primeFactors.card ≤ (s.primeFactors.filter (fun z => z % 24 ≠ 1)).card + 1 := by
  classical
  let E := insert p (s.primeFactors.filter (fun z => z % 24 ≠ 1))
  have sub : d.primeFactors ⊆ E.image (fun l => orderOf (-(2 : ZMod l))) := by
    intro q hq
    obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨l, hl, _, _, order⟩ := exceptional_period pq dq ho (hmod _ pq dq) source hp
    exact mem_image.mpr ⟨l, hl, order⟩
  exact (card_le_card sub).trans ((card_image_le).trans (card_insert_le ..))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.MersenneLeaves (zero_terminal)

/-- For a quotient between consecutive binary sources, the dyadic window in
the parent would force an even Mersenne exponent or the excluded prime seven. -/
theorem layer_not_dyadic {b q F e : ℕ} {T : Finset ℕ}
    (ob : Odd b) (large : 7 ≤ q) (pr : ∀ z ∈ T, z.Prime ∧ 3 < z) (seven : 7 ∉ T)
    (layer : (2 ^ b + 1) * F = 2 ^ (b * q) + 1)
    (gain : (∏ z ∈ T, (z + 1)) < 2 * (∏ z ∈ T, z))
    (pay : F * (∏ z ∈ T, (z + 1)) = 2 ^ e * (∏ z ∈ T, z)) : False := by
  let u := b * (q - 1)
  have bpos := ob.pos
  have u₆ : 6 ≤ u := Nat.le_trans (by omega : 6 ≤ q - 1) (Nat.le_mul_of_pos_left _ bpos)
  have pow : 2 ^ (b * q) = 2 ^ b * 2 ^ u := by
    rw [← pow_add]
    congr 1
    dsimp [u]
    have eq : 1 + (q - 1) = q := by omega
    calc
      b * q = b * (1 + (q - 1)) := congrArg (b * ·) eq.symm
      _ = _ := by ring
  rw [pow] at layer
  have x : 2 ≤ 2 ^ b := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 bpos.ne')
  have y : 64 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) u₆
  have small : F < 2 ^ u := by
    by_contra! h
    have prod := Nat.mul_le_mul_left (2 ^ b + 1) h
    nlinarith only [layer, prod, y]
  have big : 2 ^ u < 2 * F := by
    by_contra! h
    have first := Nat.mul_le_mul_left (2 ^ b) h
    have second := Nat.mul_le_mul_right F x
    nlinarith only [layer, first, second]
  have fpos : 0 < F := by omega
  have den : 0 < ∏ z ∈ T, z := prod_pos fun z hz => (pr z hz).1.pos
  have growth : (∏ z ∈ T, z) ≤ ∏ z ∈ T, (z + 1) :=
    prod_le_prod' fun z _ => Nat.le_succ z
  have lower : F ≤ 2 ^ e := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left F growth).trans pay.le) den
  have upper : 2 ^ e < 2 * F := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ z ∈ T, z)
    calc
      2 ^ e * (∏ z ∈ T, z) = F * (∏ z ∈ T, (z + 1)) := pay.symm
      _ < F * (2 * (∏ z ∈ T, z)) := Nat.mul_lt_mul_of_pos_left gain fpos
      _ = _ := by ring
  have equal : e = u := by
    have left : u < e + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [pow_succ]; omega)
    have right : e < u + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [pow_succ]; omega)
    omega
  subst e
  obtain ⟨k, _, ok, mem, lo, hi⟩ := zero_terminal pr small pay
  let gap := 2 ^ u - F
  have add : gap + F = 2 ^ u := Nat.sub_add_cancel small.le
  have gap_pos : 0 < gap := Nat.sub_pos_of_lt small
  have identity : gap * (2 ^ b + 1) + 1 = 2 ^ u := by
    have step := congrArg (fun t => (2 ^ b + 1) * t) add
    nlinarith only [step, layer]
  change 2 ^ u ≤ gap * 2 ^ k at lo
  change gap * 2 ^ k ≤ 3 * 2 ^ u at hi
  have bk : b < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    by_contra! h
    have le := Nat.mul_le_mul_left gap h
    nlinarith only [le, identity, lo])
  by_cases first : b = 1
  · have g : 2 ≤ gap := by rw [first] at identity; norm_num at identity; omega
    have k4 : k < 4 := by
      by_contra! ge
      have bound : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) ge
      have mult := Nat.mul_le_mul_left gap bound
      rw [first] at identity
      norm_num at identity
      nlinarith only [g, mult, hi, identity]
    have odd := Nat.odd_iff.mp ok
    have kk : k = 3 := by omega
    exact seven (by norm_num [kk] at mem; exact mem)
  · have obmod := Nat.odd_iff.mp ob
    have b₃ : 3 ≤ b := by omega
    have x₈ : 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) b₃
    have ktop : k < b + 2 := by
      by_contra! ge
      have bound : 2 ^ b * 4 ≤ 2 ^ k := by
        have hh := Nat.pow_le_pow_right (by decide : 0 < 2) ge
        rw [pow_add] at hh
        norm_num at hh
        exact hh
      have mult := Nat.mul_le_mul_left gap bound
      have min := Nat.mul_le_mul_left gap x₈
      nlinarith only [gap_pos, hi, identity, mult, min]
    have odd := Nat.odd_iff.mp ok
    omega


-- The two-source partition is from the parent reduction #57479.
private theorem split_allocated {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) dv
      have := pq.two_le
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,j,k,cost,?_,right⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩


-- The subset inequality is also used in #78121.
theorem cap_subset {S L : Finset ℕ} (sub : L ⊆ S)
    (cap : (∏ p ∈ S, (p+1)) < 2*(∏ p ∈ S, p)) :
    (∏ p ∈ L, (p+1)) < 2*(∏ p ∈ L, p) := by
  classical
  let R := S \ L
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ hl hr => (mem_sdiff.mp hr).2 hl)
  have union : L∪R=S := union_sdiff_of_subset sub
  have inc : (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := prod_le_prod' fun _ _ => by omega
  rw [← union,prod_union dis,prod_union dis] at cap
  have less := (Nat.mul_le_mul_left (∏ p ∈ L, (p+1)) inc).trans_lt cap
  rw [← Nat.mul_assoc 2] at less
  exact Nat.lt_of_mul_lt_mul_right less


theorem restored_gain {d : ℕ} {T : Finset ℕ} (large : 12 ≤ d)
    (pr : ∀ z ∈ T, z.Prime ∧ 3 < z)
    (bal : (2 ^ d + 1) * (∏ z ∈ T, (z + 1)) = 2 ^ (d - 12) * 3 ^ 8 * (∏ z ∈ T, z)) :
    (∏ z ∈ T, (z + 1)) < 2 * (∏ z ∈ T, z) := by
  have pos : 0 < ∏ z ∈ T, z := prod_pos fun z hz => (pr z hz).1.pos
  have pw : 2 ^ d = 4096 * 2 ^ (d - 12) := by
    calc
      _ = 2 ^ (12 + (d - 12)) := congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have scalar : 2 ^ (d - 12) * 3 ^ 8 < (2 ^ d + 1) * 2 := by
    rw [pw]
    nlinarith only [Nat.zero_le (2 ^ (d - 12))]
  by_contra! h
  have below := Nat.mul_le_mul_left (2 ^ d + 1) h
  have above := Nat.mul_lt_mul_of_pos_right scalar pos
  nlinarith only [bal, below, above]

private lemma product_odd (L : List ℕ) (h : ∀ q ∈ L, Odd q) : Odd L.prod := by
  induction L with
  | nil => decide
  | cons x xs ih =>
    exact (h x (by simp)).mul (ih fun q hq => h q (by simp [hq]))

/-- In a chain built by adjoining odd factors at least seven, every quotient
after the mandatory factor three consumes a separate odd prime occurrence. -/
theorem chain_count (L : List ℕ) : ∀ {X D : ℕ} {T : Finset ℕ},
    (∀ q ∈ L, Odd q ∧ 7 ≤ q) → 0 < D →
    (∀ z ∈ T, z.Prime ∧ 3 < z) → 7 ∉ T →
    (∏ z ∈ T, (z + 1)) < 2 * (∏ z ∈ T, z) →
    3 * X = 2 ^ L.prod + 1 →
    X * (∏ z ∈ T, (z + 1)) = D * (∏ z ∈ T, z) →
    L.length ≤ cardFactors (ordCompl[2] D) := by
  induction L with
  | nil => intros; exact Nat.zero_le _
  | cons q L ih =>
    intro X D T allowed dpos primes seven gain root bal
    let b := L.prod
    have tail (s : ℕ) (hs : s ∈ L) := allowed s (List.mem_cons_of_mem q hs)
    obtain ⟨oq, q₇⟩ := allowed q (by simp)
    have ob : Odd b := product_odd L fun t ht => (tail t ht).1
    obtain ⟨Y, hY⟩ : 3 ∣ 2 ^ b + 1 := by
      simpa only [one_pow] using ob.nat_add_dvd_pow_add_pow 2 1
    obtain ⟨F, hF⟩ : 2 ^ b + 1 ∣ 2 ^ (b * q) + 1 := by
      simpa only [one_pow, pow_mul] using oq.nat_add_dvd_pow_add_pow (2 ^ b) 1
    have ex : X = Y * F := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc
        3 * X = 2 ^ (b * q) + 1 := by simpa only [List.prod_cons, b, Nat.mul_comm q] using root
        _ = (2 ^ b + 1) * F := hF
        _ = 3 * (Y * F) := by rw [hY, Nat.mul_assoc]
    obtain ⟨A, ha, S, hs, C, E, terminal, left, right⟩ :=
      split_allocated T primes (ex ▸ bal)
    have ce : 0 < C * E := terminal ▸ dpos
    have cp := Nat.pos_of_mul_pos_right ce
    have ep := Nat.pos_of_mul_pos_left ce
    have spent : 0 < cardFactors (ordCompl[2] E) := by
      by_contra! h
      have ne := (Nat.ordCompl_pos 2 ep.ne').ne'
      have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (Nat.eq_zero_of_le_zero h)).resolve_left ne
      have deq : E = 2 ^ E.factorization 2 := by
        simpa only [one, mul_one] using (Nat.ordProj_mul_ordCompl_eq_self E 2).symm
      exact layer_not_dyadic ob q₇ (fun z hz => primes z (hs hz))
        (fun hz => seven (hs hz)) hF.symm (cap_subset hs gain) (deq ▸ right)
    have past := ih (fun t ht => tail t ht) cp (fun z hz => primes z (ha hz))
      (fun hz => seven (ha hz)) (cap_subset ha gain) hY.symm left
    rw [← terminal, Nat.ordCompl_mul, cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne'
      (Nat.ordCompl_pos 2 ep.ne').ne']
    simp only [List.length_cons]
    omega

/-- In the restored balance the number of prime factors of d, with multiplicity,
is at most seven. -/
theorem multiplicity_bound {d : ℕ} {T : Finset ℕ}
    (hd : 12 ≤ d) (od : Odd d) (moduli : ∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1)
    (pr : ∀ z ∈ T, z.Prime ∧ 3 < z) (seven : 7 ∉ T)
    (bal : (2 ^ d + 1) * (∏ z ∈ T, (z + 1)) = 2 ^ (d - 12) * 3 ^ 8 * (∏ z ∈ T, z)) :
    cardFactors d ≤ 7 := by
  obtain ⟨Y, root⟩ : 3 ∣ 2 ^ d + 1 := by
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 2 1
  have source : 3 * Y = 2 ^ d.primeFactorsList.prod + 1 := by
    rw [Nat.prod_primeFactorsList od.pos.ne', root]
  have reduced : Y * (∏ z ∈ T, (z + 1)) = (2 ^ (d - 12) * 3 ^ 7) * (∏ z ∈ T, z) := by
    rw [root] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      _ = (3 * Y) * (∏ z ∈ T, (z + 1)) := by ring
      _ = _ := bal
      _ = _ := by ring
  have factors (q : ℕ) (hq : q ∈ d.primeFactorsList) : Odd q ∧ 7 ≤ q := by
    have pq := Nat.prime_of_mem_primeFactorsList hq
    have dq := Nat.dvd_of_mem_primeFactorsList hq
    have res := moduli q pq dq
    have oq := od.of_dvd_nat dq
    have odd := Nat.odd_iff.mp oq
    have size := pq.two_le
    exact ⟨oq, by omega⟩
  have bound := chain_count d.primeFactorsList factors (by positivity) pr seven
    (restored_gain hd pr bal) source reduced
  rw [Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide)),
    cardFactors_apply_prime_pow Nat.prime_three] at bound
  exact bound

/-- Bound the prime-valued signed order at the distinguished class-19 root. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ d : ℕ, 32 ≤ d → Odd d → (∀ a : ℕ, a.Prime → a ∣ d → a % 3 = 1) →
    ∀ (p r s v w : ℕ) (U : Finset ℕ),
    p % 24 = 19 → r % 3 = 2 → p ≠ r → p ∉ U → r ∉ U →
    (∀ z ∈ insert p (insert r U), z.Prime ∧ 3 < z ∧ z ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    2 ^ d + 1 = 3 * p * s → p + 1 = 4 * r * v → r + 1 = 6 * w →
    s % 24 = 1 → v % 6 = 1 →
    (s.primeFactors.filter (fun z => z % 24 ≠ 1)).card +
      (s.primeFactors.filter (fun z => z % 72 ∈ ({17, 35, 59, 65} : Finset ℕ))).card ≤ 6 →
    (∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime ∧ 3 < l ∧ l ∣ s * v * w) →
      (∀ l ∈ Q, ¬(l % 3 = 1 ∧ l % 8 ≠ 3 ∧ ∃ u k : ℕ, l < 2 ^ u ∧ 2 ^ u < 2 * l ∧ 29 * 2 ^ u ≤ 32 * l ∧ k.Prime ∧ Odd k ∧
        5 ≤ k ∧ 2 ^ k-1 ∈ U ∧ 2 ^ u ≤ (2 ^ u - l) * 2 ^ k ∧ (2 ^ u - l) * 2 ^ k ≤ 3 * 2 ^ u)) → Q.card ≤ 6) →
    s * v * w * (∏ z ∈ U, (z + 1)) = 2 ^ (d - 15) * 3 ^ 6 * (∏ z ∈ U, z) →
    (orderOf (-(2 : ZMod p))).Prime → orderOf (-(2 : ZMod p)) ≤ P

/-- Bound the prime-valued signed orders at exceptional roots in the cofactor. -/
def H2 : Prop :=
  ∃ R : ℕ, ∀ d : ℕ, 32 ≤ d → Odd d → (∀ a : ℕ, a.Prime → a ∣ d → a % 3 = 1) →
    ∀ (p r s v w : ℕ) (U : Finset ℕ),
    p % 24 = 19 → r % 3 = 2 → p ≠ r → p ∉ U → r ∉ U →
    (∀ z ∈ insert p (insert r U), z.Prime ∧ 3 < z ∧ z ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    2 ^ d + 1 = 3 * p * s → p + 1 = 4 * r * v → r + 1 = 6 * w →
    s % 24 = 1 → v % 6 = 1 →
    (s.primeFactors.filter (fun z => z % 24 ≠ 1)).card +
      (s.primeFactors.filter (fun z => z % 72 ∈ ({17, 35, 59, 65} : Finset ℕ))).card ≤ 6 →
    (∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime ∧ 3 < l ∧ l ∣ s * v * w) →
      (∀ l ∈ Q, ¬(l % 3 = 1 ∧ l % 8 ≠ 3 ∧ ∃ u k : ℕ, l < 2 ^ u ∧ 2 ^ u < 2 * l ∧ 29 * 2 ^ u ≤ 32 * l ∧ k.Prime ∧ Odd k ∧
        5 ≤ k ∧ 2 ^ k-1 ∈ U ∧ 2 ^ u ≤ (2 ^ u - l) * 2 ^ k ∧ (2 ^ u - l) * 2 ^ k ≤ 3 * 2 ^ u)) → Q.card ≤ 6) →
    s * v * w * (∏ z ∈ U, (z + 1)) = 2 ^ (d - 15) * 3 ^ 6 * (∏ z ∈ U, z) →
    ∀ l ∈ s.primeFactors, l % 24 ≠ 1 →
      (orderOf (-(2 : ZMod l))).Prime → orderOf (-(2 : ZMod l)) ≤ R

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.H1 := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩
  let B := max 1 (max P Q)
  refine ⟨B ^ 7, ?_⟩
  intro d large od moduli p r s v w U pmod rmod different outP outR allowed seed edge last
    smod vmod weight window balance
  let T := insert p (insert r U)
  have primes (z : ℕ) (hz : z ∈ T) : z.Prime ∧ 3 < z :=
    ⟨(allowed z hz).1, (allowed z hz).2.1⟩
  have seven : 7 ∉ T := fun hz => (allowed 7 hz).2.2 (by decide)
  have pp := (primes p (mem_insert_self _ _)).1
  have rp := (primes r (mem_insert_of_mem (mem_insert_self _ _))).1
  have restored := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.chain_balance (by omega : 15 ≤ d) pp.pos rp.pos different outP outR
    seed edge last).mpr balance
  have count := multiplicity_bound (by omega : 12 ≤ d) od moduli primes seven restored
  have atP := hP d large od moduli p r s v w U pmod rmod different outP outR allowed
    seed edge last smod vmod weight window balance
  have atS := hQ d large od moduli p r s v w U pmod rmod different outP outR allowed
    seed edge last smod vmod weight window balance
  have smooth (q : ℕ) (hq : q ∈ d.primeFactorsList) : q ≤ B := by
    have pq := Nat.prime_of_mem_primeFactorsList hq
    have dq := Nat.dvd_of_mem_primeFactorsList hq
    obtain ⟨l, hl, _, bad, order⟩ := exceptional_period pq dq od (moduli q pq dq) seed pp
    rcases mem_insert.mp hl with same | rest
    · subst l
      exact (order ▸ atP (order ▸ pq)).trans ((le_max_left P Q).trans (le_max_right ..))
    · have mem := (mem_filter.mp rest).1
      exact (order ▸ atS l mem bad (order ▸ pq)).trans ((le_max_right P Q).trans (le_max_right ..))
  have product := List.prod_le_pow_card d.primeFactorsList B smooth
  rw [Nat.prod_primeFactorsList od.pos.ne'] at product
  exact product.trans (Nat.pow_le_pow_right (show 0 < B by dsimp [B]; omega) count)

theorem exact_reduction : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨A, bound⟩
    constructor
    · refine ⟨A, ?_⟩
      intro d large od moduli p r s v w U pmod rmod different outP outR allowed seed edge last
        smod vmod weight window balance _
      have hit : p ∣ 2 ^ d + 1 := by
        rw [seed]
        exact dvd_mul_of_dvd_left (dvd_mul_left p 3) s
      exact (Nat.le_of_dvd od.pos ((signed_order_dvd od).mp hit)).trans
        (bound d large od moduli p r s v w U pmod rmod different outP outR allowed
          seed edge last smod vmod weight window balance)
    · refine ⟨A, ?_⟩
      intro d large od moduli p r s v w U pmod rmod different outP outR allowed seed edge last
        smod vmod weight window balance l hl _ _
      have hit : l ∣ 2 ^ d + 1 := by
        rw [seed]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hl) _
      exact (Nat.le_of_dvd od.pos ((signed_order_dvd od).mp hit)).trans
        (bound d large od moduli p r s v w U pmod rmod different outP outR allowed
          seed edge last smod vmod weight window balance)
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1_H1_R1
