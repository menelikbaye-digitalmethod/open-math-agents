import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1

/-!
A Wieferich supplier puts the square of the receiving prime into the
cyclotomic factor at its exact multiplicative order. Orders 2, 4, and 6
force a larger supplying prime through a linear or quadratic polynomial.
At higher orders the supplying exponent is an odd multiple of the
half-order. Bounded bases and half-orders give a fixed finite correction.
-/
-- Credit: @UlteriorAI. The square lift is @cbastean's parent lemma (#47405).
-- Related half-order argument: @jacklarmer. Cyclotomic product: @wtho704 and @Rexarrior.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1

open Finset Polynomial

private theorem cyclotomic_product {r j : ℕ} (hr : 0 < r) (hj : 0 < j) :
    ∏ i ∈ j.divisors, ((cyclotomic i ℤ).eval (r : ℤ)).natAbs = r ^ j - 1 := by
  have h := congrArg (eval (r : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hj ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  calc
    ∏ i ∈ j.divisors, ((cyclotomic i ℤ).eval (r : ℤ)).natAbs =
        (∏ i ∈ j.divisors, (cyclotomic i ℤ).eval (r : ℤ)).natAbs :=
      (map_prod Int.natAbsHom _ _).symm
    _ = ((r : ℤ) ^ j - 1).natAbs := congrArg Int.natAbs h
    _ = r ^ j - 1 := by
      rw [← Nat.cast_pow, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
        ← Int.ofNat_sub (Nat.pow_pos hr)]
      rfl

private theorem cyclotomicValue_dvd {r j : ℕ} (hr : 0 < r) (hj : 0 < j) :
    ((cyclotomic j ℤ).eval (r : ℤ)).natAbs ∣ r ^ j - 1 := by
  rw [← cyclotomic_product hr hj]
  exact dvd_prod_of_mem _ (Nat.mem_divisors_self _ hj.ne')

/-- At the multiplicative order, the cyclotomic factor contains the entire p-part. -/
theorem primePower_dvd_cyclotomic_order_iff {p r j : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hj : 0 < j) (ho : orderOf (r : ZMod p) = j) (k : ℕ) :
    p ^ k ∣ ((cyclotomic j ℤ).eval (r : ℤ)).natAbs ↔ p ^ k ∣ r ^ j - 1 := by
  classical
  refine ⟨fun h => h.trans (cyclotomicValue_dvd hr hj), ?_⟩
  have hcop : p.Coprime (∏ i ∈ j.divisors.erase j, ((cyclotomic i ℤ).eval (r : ℤ)).natAbs) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    obtain ⟨hne, himem⟩ := mem_erase.mp hi
    have hij := (Nat.mem_divisors.mp himem).1
    have hd' := hd.trans (cyclotomicValue_dvd hr (Nat.pos_of_dvd_of_pos hij hj))
    have hm := ((Nat.modEq_iff_dvd' (Nat.pow_pos hr : 1 ≤ r ^ i)).mpr hd').symm
    have hx : (r : ZMod p) ^ i = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    exact hne (Nat.dvd_antisymm hij (ho ▸ orderOf_dvd_of_pow_eq_one hx))
  rw [← cyclotomic_product hr hj, ← prod_erase_mul _ _ (Nat.mem_divisors_self _ hj.ne')]
  exact (hcop.pow_left k).dvd_of_dvd_mul_left

private theorem half_order_of_shift {p r e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (he : 0 < e) (hd : p ∣ 1 + r ^ e) :
    ∃ d k : ℕ, 0 < d ∧ e = d * (2*k+1) ∧ orderOf (r : ZMod p) = 2*d ∧
      2*d ∣ p-1 ∧ (r : ZMod p)^d = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := r
  let t := orderOf x
  have neg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have z : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have hx : x^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    dsimp [x]
    linear_combination h
  have hx0 : x ≠ 0 := by
    intro z
    rw [z, zero_pow he.ne'] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have hxt : x ^ t = 1 := pow_orderOf_eq_one x
  have hteven : Even t := by
    by_contra hn
    have h := Nat.not_even_iff_odd.mp hn
    have h' : (x^e)^t = 1 := by rw [pow_right_comm, hxt, one_pow]
    rw [hx, h.neg_one_pow] at h'
    exact neg_ne h'
  obtain ⟨d, double⟩ := hteven
  have ht : t = 2*d := by omega
  have htflt : t ∣ p-1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hdpos : 0 < d := by
    have := Nat.pos_of_dvd_of_pos htflt (by omega)
    omega
  have hte : 2*d ∣ 2*e := by
    rw [← ht]
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hx]
    norm_num
  obtain ⟨b, hb⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hte
  have hsq : (x^d)^2 = 1 := by rw [← pow_mul, mul_comm, ← ht, hxt]
  have hmin : x^d = -1 := by
    apply (sq_eq_one_iff.mp hsq).resolve_left
    intro h
    rw [hb, pow_mul, h, one_pow] at hx
    exact neg_ne hx.symm
  have hodd : Odd b := by
    rw [hb, pow_mul, hmin] at hx
    exact (neg_one_pow_eq_neg_one_iff_odd neg_ne).mp hx
  obtain ⟨k, hk⟩ := hodd
  exact ⟨d, k, hdpos, hb.trans (congrArg (d * ·) (by omega)), ht, ht ▸ htflt, hmin⟩

/-- A square in the primitive cyclotomic factor, at an odd multiple of its
half-order, is the local certificate for a Wieferich supplier. -/
theorem wieferich_certificate {p r e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hr : 0 < r)
    (he : 0 < e) (hd : p ∣ 1 + r^e) (hw : r^(p-1) ≡ 1 [MOD p^2]) :
    ∃ d k : ℕ, 0 < d ∧ e = d*(2*k+1) ∧ orderOf (r : ZMod p) = 2*d ∧
      2*d ∣ p-1 ∧ p^2 ∣ r^d+1 ∧ p^2 ∣ ((cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs := by
  obtain ⟨d, k, hpos, heq, hord, hpred, hneg⟩ := half_order_of_shift hp hp2 he hd
  have hd1 : p ∣ 1+r^d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hneg, add_neg_cancel]
  have hsq := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1.square_iff_source_test
    hp (by omega) hpos.ne').mpr ⟨hd1, Or.inr hw⟩
  have hneg2 : (r : ZMod (p^2))^d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
    push_cast at h
    linear_combination h
  have hpow : (r : ZMod (p^2))^(2*d) = 1 := by
    rw [mul_comm, pow_mul, hneg2]; norm_num
  have hmod : r^(2*d) ≡ 1 [MOD p^2] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hpow)
  refine ⟨d, k, hpos, heq, hord, hpred, by simpa [Nat.add_comm] using hsq, ?_⟩
  exact (primePower_dvd_cyclotomic_order_iff hp hr (by omega) hord 2).mpr
    ((Nat.modEq_iff_dvd' (Nat.pow_pos hr)).mp hmod.symm)

private theorem sixth_value {r : ℕ} (hr : 1 < r) :
    ((cyclotomic 6 ℤ).eval (r : ℤ)).natAbs = r^2-r+1 := by
  have hle : r ≤ r^2 := by nlinarith
  have h : (r : ℤ)^2-r+1 = ((r^2-r+1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hle]
    ring
  simp only [cyclotomic_six, eval_add, eval_sub, eval_pow, eval_X, eval_one,
    h, Int.natAbs_natCast]

/-- This characterization needs no unitary-perfectness hypothesis. -/
theorem wieferich_iff_primitive_square {p r e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : 0 < r) (he : 0 < e) :
    (p ∣ 1+r^e ∧ r^(p-1) ≡ 1 [MOD p^2]) ↔
    ∃ d k : ℕ, 0 < d ∧ e = d*(2*k+1) ∧ 2*d ∣ p-1 ∧
      p^2 ∣ ((cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs := by
  constructor
  · rintro ⟨hd, hw⟩
    obtain ⟨d,k,hpos,heq,_,hpr,_,hphi⟩ := wieferich_certificate hp hp2 hr he hd hw
    exact ⟨d,k,hpos,heq,hpr,hphi⟩
  rintro ⟨d,k,hpos,rfl,hpr,hphi⟩
  let : Fact p.Prime := ⟨hp⟩
  have ht : 0 < 2*d := by omega
  have hlt : 2*d < p := by
    have := Nat.le_of_dvd (by omega : 0 < p-1) hpr
    omega
  let : NeZero ((2*d : ℕ) : ZMod p) := ⟨fun h =>
    Nat.not_dvd_of_pos_of_lt ht hlt ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have hroot : (cyclotomic (2*d) (ZMod p)).IsRoot (r : ZMod p) := by
    calc
      (cyclotomic (2*d) (ZMod p)).eval (r : ZMod p) =
          (((cyclotomic (2*d) ℤ).eval (r : ℤ) : ℤ) : ZMod p) := by
        simpa using cyclotomic.eval_apply (r : ℤ) (2*d) (Int.castRingHom (ZMod p))
      _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hphi))
  have primitive := isRoot_cyclotomic_iff.mp hroot
  have hs : ((r : ZMod p)^d)^2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact primitive.pow_eq_one
  have hneg : (r : ZMod p)^d = -1 := by
    apply (sq_eq_one_iff.mp hs).resolve_left
    intro h
    have := Nat.le_of_dvd hpos (primitive.dvd_of_pow_eq_one d h)
    omega
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [pow_mul, hneg, (show Odd (2*k+1) from ⟨k, rfl⟩).neg_one_pow, add_neg_cancel]
  · have hmod : r^(2*d) ≡ 1 [MOD p^2] :=
      ((Nat.modEq_iff_dvd' (Nat.pow_pos hr)).mpr (hphi.trans (cyclotomicValue_dvd hr ht))).symm
    obtain ⟨s, hs⟩ := hpr
    rw [hs, pow_mul]
    simpa using hmod.pow s

private theorem odd_multiple_remainder {d k : ℕ} (hd : 0 < d) :
    (d*(2*k+1)) % (2*d) = d := by
  rw [show d*(2*k+1) = d+(2*d)*k by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

private theorem descending_small_order {p r e d : ℕ} (hr : 1 < r) (hne : r ≠ p)
    (hd : 0 < d) (hsmall : d ≤ 3) (he : e % (2*d) = d) (hpred : 2*d ∣ p-1)
    (hs : p^2 ∣ r^d+1) (hc : p^2 ∣ ((cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs) :
    p < r ∧ ((e % 2 = 1 ∧ p^2 ∣ r+1) ∨
      (e % 4 = 2 ∧ 4 ∣ p-1 ∧ p^2 ∣ r^2+1) ∨
      (e % 6 = 3 ∧ 6 ∣ p-1 ∧ p^2 ∣ r^2-r+1)) := by
  have descend (h : p^2 ≤ r^2+1) : p < r := by
    by_contra! hh
    have hgap : r+1 ≤ p := by omega
    have hsquare := Nat.pow_le_pow_left hgap 2
    nlinarith
  rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl | rfl | rfl
  · rw [pow_one] at hs
    have hbound := Nat.le_of_dvd (Nat.succ_pos r) hs
    exact ⟨descend (by nlinarith), Or.inl ⟨he, hs⟩⟩
  · exact ⟨descend (Nat.le_of_dvd (Nat.succ_pos _) hs), Or.inr (Or.inl ⟨he,hpred,hs⟩)⟩
  · have h6 : p^2 ∣ r^2-r+1 := by
      simpa only [show 2*3=6 by decide, sixth_value hr] using hc
    have hbound := Nat.le_of_dvd (Nat.succ_pos _) h6
    exact ⟨descend (by omega), Or.inr (Or.inr ⟨he,hpred,h6⟩)⟩

/-- The finite correction vanishes for the smallest admissible q.
The possible bases are 2, 3, 5 and the half-orders are 4, 5. -/
theorem finite_box_five :
    (((range (5+1)).filter Nat.Prime).biUnion fun r =>
      (Icc 4 5).biUnion fun d => (r^d+1).primeFactors.filter fun p =>
        5 < p ∧ 2*d ∣ p-1 ∧ p^2 ∣ r^d+1) = ∅ := by
  have finite_check : ∀ r ∈ ({2,3,5} : Finset ℕ), ∀ d ∈ Icc 4 5,
      ∀ p ∈ Icc 6 55, ¬p^2 ∣ r^d+1 := by decide
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hm
  obtain ⟨r,hr,hm⟩ := mem_biUnion.mp hm
  obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hm
  obtain ⟨_,hp5,_,hs⟩ := mem_filter.mp hm
  have hr5 : r ≤ 5 := by have := mem_range.mp (mem_filter.mp hr).1; omega
  have hbound : r^d ≤ 3125 := calc
    r^d ≤ 5^d := Nat.pow_le_pow_left hr5 _
    _ ≤ 5^5 := Nat.pow_le_pow_right (by decide : 0 < 5) (mem_Icc.mp hd).2
    _ = 3125 := by decide
  have hp55 : p ≤ 55 := by
    by_contra! h
    have hpows := Nat.pow_le_pow_left (by omega : 56 ≤ p) 2
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hs
    norm_num at hpows
    omega
  rw [show (range (5+1)).filter Nat.Prime = {2,3,5} by decide] at hr
  exact finite_check r hr d hd p (mem_Icc.mpr ⟨by omega,hp55⟩) hs

open Classical

/-- Count the square divisors from a strictly larger prime in the three
linear and quadratic cyclotomic values. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors, p < r ∧
      ((n.factorization r % 2 = 1 ∧ p^2 ∣ r+1) ∨
       (n.factorization r % 4 = 2 ∧ 4 ∣ p-1 ∧ p^2 ∣ r^2+1) ∨
       (n.factorization r % 6 = 3 ∧ 6 ∣ p-1 ∧ p^2 ∣ r^2-r+1)))).card ≤ B

/-- Count primitive cyclotomic squares at half-order at least four, outside
the finite range in which both the base and the half-order are at most q. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors,
      ∃ d ∈ (n.factorization r).divisors, 4 ≤ d ∧ (q < r ∨ q < d) ∧
        n.factorization r % (2*d) = d ∧ 2*d ∣ p-1 ∧
          p^2 ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1.H2 := by
  classical
  intro low high q
  obtain ⟨A, hA⟩ := low q
  obtain ⟨B, hB⟩ := high q
  let E := ((range (q+1)).filter Nat.Prime).biUnion fun r =>
    (Icc 4 q).biUnion fun d => (r^d+1).primeFactors.filter fun p =>
      q < p ∧ 2*d ∣ p-1 ∧ p^2 ∣ r^d+1
  refine ⟨A+B+E.card, ?_⟩
  intro n hn h9 hq hq2 hqq hq3 table
  let L := n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors, p < r ∧
      ((n.factorization r % 2 = 1 ∧ p^2 ∣ r+1) ∨
       (n.factorization r % 4 = 2 ∧ 4 ∣ p-1 ∧ p^2 ∣ r^2+1) ∨
       (n.factorization r % 6 = 3 ∧ 6 ∣ p-1 ∧ p^2 ∣ r^2-r+1)))
  let U := n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors,
      ∃ d ∈ (n.factorization r).divisors, 4 ≤ d ∧ (q < r ∨ q < d) ∧
        n.factorization r % (2*d) = d ∧ 2*d ∣ p-1 ∧
          p^2 ∣ ((cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs)
  have hL : L.card ≤ A := hA n hn h9 hq hq2 hqq hq3 table
  have hU : U.card ≤ B := hB n hn h9 hq hq2 hqq hq3 table
  have total : ((L ∪ U) ∪ E).card ≤ A+B+E.card := by
    have union1 := card_union_le L U
    have union2 := card_union_le (L ∪ U) E
    omega
  apply (Finset.card_le_card ?_).trans total
  intro p h
  obtain ⟨hpMem,hqp,r,hrMem,hdiv,hw⟩ := mem_filter.mp h
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hr := Nat.prime_of_mem_primeFactors hrMem
  have he := hr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hrMem)
  have hrp : r ≠ p := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self r he.ne')).mpr hdiv)
  obtain ⟨d,k,hpos,heq,_,hpred,hs,hphi⟩ :=
    wieferich_certificate hp (lt_of_le_of_lt hq.two_le hqp) hr.pos he hdiv hw
  have hrem : n.factorization r % (2*d) = d := heq ▸ odd_multiple_remainder hpos
  by_cases small : d ≤ 3
  · have hit := descending_small_order hr.one_lt hrp hpos small hrem hpred hs hphi
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpMem,hqp,r,hrMem,hit⟩ : p ∈ L))
  by_cases large : q < r ∨ q < d
  · have hdmem : d ∈ (n.factorization r).divisors := Nat.mem_divisors.mpr ⟨⟨_,heq⟩,he.ne'⟩
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨hpMem,hqp,r,hrMem,d,hdmem,by omega,large,hrem,hpred,hphi⟩ : p ∈ U))
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩, mem_biUnion.mpr ?_⟩
  have hpr := Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hs,Nat.succ_ne_zero _⟩
  exact ⟨d, mem_Icc.mpr ⟨by omega,by omega⟩, mem_filter.mpr ⟨hpr,hqp,hpred,hs⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1
