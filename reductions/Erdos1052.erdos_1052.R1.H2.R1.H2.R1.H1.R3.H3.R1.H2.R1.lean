import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1

/-!
# Removing the first nonminimal jumps from the supplier count

Two allowed links are `r=2p-1` and `r=2^j*p-1` with `2^j ≡ 8 (mod 35)`.
An arbitrary run on primes above 13 has at most six links of the second kind.
Modulo 5 the second multiplier sends 1 to 2, 2 to 0, and 3 to 3. From
residue 3, doubling would give a multiple of 5, while each second-kind link
subtracts one modulo 7. A rank on the units modulo 35 records both restrictions.
The odd part of `r+1` recovers `p`, so the same rank can pay for all such
links simultaneously in a finite set.

The simple-prime supplier partition is the one in `R1.H2.R1.H2.R1.H1.R3`.
The parent reduction of radmickey counts the ends of the doubling runs.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H2_R1

open Finset
open scoped Classical

/-- A rank of maximum six on the residue graph for multipliers 2 and 8.
Entries at nonunits play no role. -/
theorem residue_rank : ∃ f : ZMod 35 → Fin 7, ∀ x : ZMod 35, IsUnit x →
    (IsUnit (2*x-1) → f (2*x-1) ≤ f x) ∧ (IsUnit (8*x-1) → f (8*x-1) < f x) := by
  let f : ZMod 35 → Fin 7 := ![0,0,2,2,4,0,5,0,0,4,0,5,1,5,0,0,3,4,3,6,0,0,0,1,4,0,3,3,0,0,0,3,0,4,4]
  have table : ∀ x : ZMod 35, x.val.Coprime 35 →
      ((2*x-1).val.Coprime 35 → f (2*x-1) ≤ f x) ∧ ((8*x-1).val.Coprime 35 → f (8*x-1) < f x) := by
    dsimp only [f]
    decide
  have unit (x : ZMod 35) (hx : IsUnit x) : x.val.Coprime 35 :=
    (ZMod.isUnit_iff_coprime x.val 35).mp (by rwa [ZMod.natCast_zmod_val])
  exact ⟨f, fun x hx => ⟨fun h => (table x (unit _ hx)).1 (unit _ h),
    fun h => (table x (unit _ hx)).2 (unit _ h)⟩⟩

private theorem prime_unit {p : ℕ} (hp : p.Prime) (big : 13 < p) : IsUnit (p : ZMod 35) := by
  apply (ZMod.isUnit_iff_coprime p 35).mpr
  rw [show 35 = 5*7 by decide, Nat.coprime_mul_iff_right]
  exact ⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩

/-- A finite-injection version of summing rank drops along disjoint chains.
Every source outside `E` has an image in `C`; it costs one rank unit if in `B`. -/
private theorem count_rank_drops (C B E : Finset ℕ) (hB : B ⊆ C) (v : ℕ → Fin 7) (f : ℕ → ℕ)
    (into : ∀ p ∈ C \ E, f p ∈ C) (inj : Set.InjOn f (C \ E : Finset ℕ))
    (cost : ∀ p ∈ C \ E, (v (f p)).val + (if p ∈ B then 1 else 0) ≤ (v p).val) :
    B.card ≤ 7*E.card := by
  let D := C \ E
  let J := D.image f
  have subD : D ⊆ C := sdiff_subset
  have subJ : J ⊆ C := by simpa [J, D, Finset.image_subset_iff] using into
  have same : J.card = D.card := card_image_of_injOn inj
  have splits (U : Finset ℕ) (hU : U ⊆ C) :
      (∑ p ∈ C \ U, (v p).val) + (∑ p ∈ U, (v p).val) = ∑ p ∈ C, (v p).val := sum_sdiff hU
  have missing : C \ D ⊆ E := by
    intro p hp
    obtain ⟨c,d⟩ := mem_sdiff.mp hp
    by_contra notE
    exact d (mem_sdiff.mpr ⟨c,notE⟩)
  have counts : (C \ J).card ≤ E.card := by
    rw [card_sdiff_of_subset subJ, same, ← card_sdiff_of_subset subD]
    exact card_le_card missing
  have tickets : (∑ p ∈ C \ J, (v p).val) ≤ 6*E.card := calc
    _ ≤ ∑ _p ∈ C \ J, 6 := sum_le_sum fun p _ => by have := (v p).isLt; omega
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 6 counts
  have sumCost := sum_le_sum (s := D) cost
  have im : (∑ p ∈ J, (v p).val) = ∑ p ∈ D, (v (f p)).val := sum_image inj
  rw [sum_add_distrib, ← im, Finset.sum_boole] at sumCost
  change (∑ p ∈ J, (v p).val) + (D.filter (fun p => p ∈ B)).card ≤ ∑ p ∈ D, (v p).val at sumCost
  have cover : B ⊆ (D.filter (fun p => p ∈ B)) ∪ E := by
    intro p hp
    by_cases h : p ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hB hp,h⟩,hp⟩)
  have card := (card_le_card cover).trans (card_union_le ..)
  have cij := splits J subJ
  have cid := splits D subD
  omega

/-- Every missing doubling successor costs at most seven times as many
vertices without a regular successor. This holds for arbitrary finite sets
of primes above 13, without assuming the unitary divisor-sum identity. -/
theorem chain_exit_count (C E : Finset ℕ) (data : ∀ p ∈ C, p.Prime ∧ 13 < p)
    (links : ∀ p ∈ C \ E, ∃ r ∈ C, ∃ j : ℕ, (j=1 ∨ 2^j%35=8) ∧ r+1=2^j*p) :
    (C.filter (fun p => 2*(p-1)+1 ∉ C)).card ≤ 7*E.card := by
  classical
  obtain ⟨v,hv⟩ := residue_rank
  let D := C \ E
  let f (p : ℕ) := if h : p ∈ D then (links p h).choose else p
  have spec (p : ℕ) (hp : p ∈ D) : f p ∈ C ∧ ∃ j : ℕ, (j=1 ∨ 2^j%35=8) ∧ f p+1=2^j*p := by
    simpa only [f, dif_pos hp] using (links p hp).choose_spec
  have recover (p : ℕ) (hp : p ∈ D) : ordCompl[2] (f p+1) = p := by
    obtain ⟨_,j,_,eq⟩ := spec p hp
    have d := data p (mem_sdiff.mp hp).1
    rw [eq, Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two (d.1.odd_of_ne_two (by omega)).not_two_dvd_nat]
  have inj : Set.InjOn f (D : Set ℕ) := by
    intro p hp q hq same
    rw [← recover p hp, ← recover q hq, same]
  refine count_rank_drops _ _ _ (filter_subset ..) (fun p => v (p : ZMod 35)) f
    (fun p hp => (spec p hp).1) inj ?_
  intro p hp
  obtain ⟨hc,j,kind,eq⟩ := spec p hp
  have pd := data p (mem_sdiff.mp hp).1
  have rd := data _ hc
  have x := hv (p : ZMod 35) (prime_unit pd.1 pd.2)
  have y := prime_unit rd.1 rd.2
  have castEq : (f p : ZMod 35)+1=(2:ZMod 35)^j*p := by exact_mod_cast congrArg (Nat.cast (R := ZMod 35)) eq
  rcases kind with rfl | h8
  · have he : (f p : ZMod 35) = 2*p-1 := by linear_combination castEq
    have same : 2*(p-1)+1 = f p := by rw [pow_one] at eq; omega
    rw [if_neg (by simp [same, hc])]
    rw [he, add_zero]
    exact x.1 (he ▸ y)
  · have eight : (2 : ZMod 35)^j = 8 := by
      have d : (2^j : ℕ) ≡ 8 [MOD 35] := h8
      exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr d
    have he : (f p : ZMod 35) = 8*p-1 := by rw [eight] at castEq; linear_combination castEq
    have lt := (x.2 (he ▸ y))
    change (v (8*(p : ZMod 35)-1)).val < (v (p : ZMod 35)).val at lt
    rw [he]
    split <;> omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3
  (prod_eq_two_mul_up factorization_eq_one_of_notMem simple_prime_source_split)

/-- A fixed simple odd prime cannot divide two distinct ordinary successors. -/
private theorem common_prime {n : ℕ} {S : Finset ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    {q r t : ℕ} (prime : q.Prime) (odd : q ≠ 2) (simple : q ∉ S)
    (hr : r ∈ (n.primeFactors.erase 2) \ S) (ht : t ∈ (n.primeFactors.erase 2) \ S)
    (dr : q ∣ r+1) (dt : q ∣ t+1) : r=t := by
  by_contra ne
  have spec (p : ℕ) (hp : p ∈ (n.primeFactors.erase 2) \ S) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    obtain ⟨h,nS⟩ := mem_sdiff.mp hp
    obtain ⟨not2,mem⟩ := mem_erase.mp h
    exact ⟨mem, factorization_eq_one_of_notMem perfect.2 kernel (Nat.prime_of_mem_primeFactors mem)
      not2 (Nat.dvd_of_mem_primeFactors mem) nS⟩
  obtain ⟨rm,rf⟩ := spec r hr
  obtain ⟨tm,tf⟩ := spec t ht
  have sub : ({r,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · simpa only [h] using rm
    · simpa only [mem_singleton.mp h] using tm
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair ne, rf, tf, pow_one, pow_one, prod_eq_two_mul_up perfect] at pair
  have dvd : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (mul_dvd_mul (by simpa [Nat.add_comm] using dr) (by simpa [Nat.add_comm] using dt)).trans pair
  have co : Nat.Coprime q 2 := prime.coprime_iff_not_dvd.mpr fun d =>
    odd ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left prime.ne_one)
  exact simple ((kernel q).mpr ⟨prime,odd,(co.pow_left 2).dvd_of_dvd_mul_left dvd⟩)

/-- For a fixed nontrivial odd cofactor `u` having a prime outside the kernel,
there is at most one child `p` in any equality `r+1=2^j*u*p` with simple
supplier `r`. The binary exponent `j` is unrestricted. -/
theorem fixed_odd_cofactor {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    {u p b r t j k : ℕ} (hu : Odd u) (hp : Odd p) (hb : Odd b)
    (outside : ∃ q ∈ u.primeFactors, q ∉ S)
    (hr : r ∈ (n.primeFactors.erase 2) \ S) (ht : t ∈ (n.primeFactors.erase 2) \ S)
    (er : r+1=2^j*(u*p)) (et : t+1=2^k*(u*b)) : p=b := by
  obtain ⟨q,mem,notS⟩ := outside
  have d := Nat.dvd_of_mem_primeFactors mem
  have not2 : q ≠ 2 := fun h => hu.not_two_dvd_nat (h ▸ d)
  have same := common_prime hn kernel (Nat.prime_of_mem_primeFactors mem) not2 notS hr ht
    (er ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d p) (2^j))
    (et ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d b) (2^k))
  have vals := congrArg (fun x : ℕ => ordCompl[2] (x+1)) same
  change ordCompl[2] (r+1) = ordCompl[2] (t+1) at vals
  rw [er, et, Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two (hu.mul hp).not_two_dvd_nat,
    Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two (hu.mul hb).not_two_dvd_nat] at vals
  exact Nat.eq_of_mul_eq_mul_left hu.pos vals

/-- All odd parts up to a fixed threshold which have a prime outside the
repeated kernel cost at most one head each. -/
theorem bounded_cofactor_count {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (T : Finset ℕ) (U : ℕ) (odd : ∀ p ∈ T, Odd p)
    (data : ∀ p ∈ T, ∃ u ≤ U, Odd u ∧ (∃ q ∈ u.primeFactors, q ∉ S) ∧
      ∃ r ∈ (n.primeFactors.erase 2) \ S, ∃ j : ℕ, r+1=2^j*(u*p)) :
    T.card ≤ U := by
  classical
  let u (p : T) := (data p p.property).choose
  have info (p : T) := (data p p.property).choose_spec
  let f (p : T) : Fin U := ⟨u p-1, by
    obtain ⟨le, od, _⟩ := info p
    change u p ≤ U at le
    have pos : 0 < u p := od.pos
    omega⟩
  have inj : Function.Injective f := by
    intro p b eq
    have val := congrArg Fin.val eq
    change u p-1 = u b-1 at val
    obtain ⟨_,po,out,r,hr,j,er⟩ := info p
    obtain ⟨_,bo,_,t,ht,k,et⟩ := info b
    change Odd (u p) at po
    change Odd (u b) at bo
    have same : u p = u b := by have := po.pos; have := bo.pos; omega
    apply Subtype.ext
    apply fixed_odd_cofactor hn kernel po (odd p p.property) (odd b b.property) out hr ht er
    simpa only [same] using (show t+1=2^k*(u b*b) from et)
  simpa using Fintype.card_le_of_injective f inj

private theorem dyadic_residue (j : ℕ) : 2^j%35 = 8 ↔ j%12=3 := by
  let u : Fin 12 := ⟨j%12, Nat.mod_lt _ (by decide)⟩
  have table : ∀ x : Fin 12, (2 : ZMod 35)^x.val=8 ↔ x.val=3 := by decide
  have period : (2 : ZMod 35)^j = (2 : ZMod 35)^u.val := by
    conv_lhs => rw [← Nat.div_add_mod j 12, pow_add, pow_mul, show (2 : ZMod 35)^12=1 by decide,
      one_pow, one_mul]
  have cast : (2 : ZMod 35)^j=8 ↔ 2^j%35=8 := by
    simpa only [Nat.ModEq, Nat.cast_pow, Nat.cast_ofNat, show 8%35=8 by decide] using
      (ZMod.natCast_eq_natCast_iff (2^j) 8 35)
  exact cast.symm.trans (period ▸ table u)

private theorem odd_exponent_at_three {p r j : ℕ} (pm : p%3=1) (rm : r%3=1)
    (eq : r+1=2^j*p) : Odd j := by
  by_contra odd
  have even := Nat.not_odd_iff_even.mp odd
  have ep : (p : ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).mpr pm
  have er : (r : ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff r 1 3).mpr rm
  have ceq := congrArg (Nat.cast (R := ZMod 3)) eq
  push_cast at ceq
  rw [ep,er,show (2 : ZMod 3) = -1 by decide, even.neg_one_pow] at ceq
  exact (by decide : (1 : ZMod 3)+1 ≠ 1*1) ceq

private theorem source_odd {r z e : ℕ} (hr : r.Prime) (res : r%4=3)
    (hit : r ∣ 1+z^e) : Odd e := by
  by_contra notOdd
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp notOdd
  let : Fact r.Prime := ⟨hr⟩
  have ze := (ZMod.natCast_eq_zero_iff _ r).mpr hit
  push_cast at ze
  rw [pow_add, ← pow_two] at ze
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_right ze) res

-- The binary-source progression from the sibling reduction R3.H2.R1.
private lemma seed_congruence {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 16 ∣ a) (hit : p ∣ 2 ^ a + 1) : p % 64 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have first : p ∣ (2^k)^(2^4) + 1 := by
    simpa only [← pow_mul, show k * 2^4 = 16*k by omega] using hit
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 first
  have mod8 : p % 8 = 1 := by norm_num at hj; omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl mod8)
  have castHit := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at castHit
  have squareHit : p ∣ (x.val ^ k) ^ (2^5) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    have hpow : (x ^ k) ^ (2^5) = (2 : ZMod p) ^ (16*k) := by
      rw [hx, ← pow_two, ← pow_mul, ← pow_mul]
      congr 1
      omega
    simp only [ZMod.natCast_val, ZMod.cast_id]
    exact (congrArg (fun t : ZMod p => t+1) hpow).trans castHit
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 squareHit
  norm_num at hj
  omega

/-- Regular links leaving the counted set and reaching a prime supplied by a source. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')
    (C.filter (fun p => 13 < p ∧ ∃ r ∈ P, ∃ j : ℕ, (j=1 ∨ j%12=3) ∧ r+1=2^j*p ∧
      ((j=1 ∧ p%96=1 ∧ r ∣ 2^padicValNat 2 n+1) ∨
        ∃ z ∈ S, (j=1 ∨ Odd (n.factorization z)) ∧ r ∣ 1+z^n.factorization z))).card ≤ K

/-- Pure dyadic jumps left after removing doubling and every exponent 3 modulo 12. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')
    (C.filter (fun p => 13 < p ∧ ∃ r ∈ P, ∃ j : ℕ,
      5 ≤ j ∧ Odd j ∧ j%12 ≠ 3 ∧ r+1=2^j*p)).card ≤ K

/-- Mixed jumps: a freely chosen finite range of odd cofactors can be omitted, except
for cofactors supported entirely on repeated primes. -/
def H3 : Prop :=
  ∃ U K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')
    (C.filter (fun p => 13 < p ∧ ∃ r ∈ P, ∃ j u : ℕ, Odd u ∧ 1 < u ∧
      (U < u ∨ ∀ q ∈ u.primeFactors, q ∈ S) ∧ r+1=2^j*(u*p))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1.H2 := by
  classical
  rintro ⟨A, rootBound⟩ ⟨B, pureBound⟩ ⟨U,M,mixedBound⟩
  refine ⟨7*(A+B+M+U), ?_⟩
  intro n hn hns S kernel sizes adm ha h16 h3 h5 h7 h19 h13 mod3
  let P := (n.primeFactors.erase 2) \ S
  let C := P.filter (fun p => ¬p ∣ 2^padicValNat 2 n+1 ∧ (∀ z ∈ S, ¬p ∣ 1+z^n.factorization z) ∧
    ∃ r ∈ P, p<r ∧ p ∣ 1+r ∧ ∀ t ∈ P.erase r, ¬p ∣ 1+t)
  let V := C.filter (fun p => 13<p)
  let R := C.filter (fun p => 13 < p ∧ ∃ r ∈ P, ∃ j : ℕ, (j=1 ∨ j%12=3) ∧ r+1=2^j*p ∧
    ((j=1 ∧ p%96=1 ∧ r ∣ 2^padicValNat 2 n+1) ∨
     ∃ z ∈ S, (j=1 ∨ Odd (n.factorization z)) ∧ r ∣ 1+z^n.factorization z))
  let Y := C.filter (fun p => 13 < p ∧ ∃ r ∈ P, ∃ j : ℕ,
    5 ≤ j ∧ Odd j ∧ j%12 ≠ 3 ∧ r+1=2^j*p)
  let Z := C.filter (fun p => 13 < p ∧ ∃ r ∈ P, ∃ j u : ℕ, Odd u ∧ 1<u ∧
    (U<u ∨ ∀ q ∈ u.primeFactors, q ∈ S) ∧ r+1=2^j*(u*p))
  let T := V.filter (fun p => ∃ u ≤ U, Odd u ∧ (∃ q ∈ u.primeFactors, q ∉ S) ∧
    ∃ r ∈ P, ∃ j : ℕ, r+1=2^j*(u*p))
  let E := ((R ∪ Y) ∪ Z) ∪ T
  have pd (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ∈ n.primeFactors ∧ p ∉ S := by
    obtain ⟨mem,nS⟩ := mem_sdiff.mp hp
    obtain ⟨ne,hm⟩ := mem_erase.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors hm,ne,hm,nS⟩
  have vd (p : ℕ) (hp : p ∈ V) : p.Prime ∧ 13<p :=
    ⟨(pd p (mem_filter.mp (mem_filter.mp hp).1).1).1,(mem_filter.mp hp).2⟩
  have residue (p : ℕ) (hp : p ∈ P) (big : 13<p) : p%3=1 := by
    obtain ⟨_,ne,mem,nS⟩ := pd p hp
    exact mod3 p mem ne (by omega) (by omega) nS
  have links (p : ℕ) (hp : p ∈ V \ E) : ∃ r ∈ V, ∃ j : ℕ, (j=1 ∨ 2^j%35=8) ∧ r+1=2^j*p := by
    obtain ⟨pv,notE⟩ := mem_sdiff.mp hp
    obtain ⟨pc,pBig⟩ := mem_filter.mp pv
    obtain ⟨pp,_,_,r,rp,lt,div,_⟩ := mem_filter.mp pc
    have pm := residue p pp pBig
    have rBig := pBig.trans lt
    have rm := residue r rp rBig
    have disjoint : p ∉ R ∧ p ∉ Y ∧ p ∉ Z ∧ p ∉ T := by
      simpa only [E, mem_union, not_or, and_assoc] using notE
    obtain ⟨t,dt⟩ := div
    have tpos : 0<t := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp at dt
    let j := t.factorization 2
    let u := ordCompl[2] t
    have od : Odd u := Nat.odd_iff.mpr (by
      have h : ¬2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two tpos.ne'
      omega)
    have decomp : r+1=2^j*(u*p) := calc
      _ = t*p := by simpa only [Nat.add_comm 1, Nat.mul_comm p] using dt
      _ = _ := by rw [← Nat.mul_assoc, show 2^j*u=t from Nat.ordProj_mul_ordCompl_eq_self t 2]
    by_cases unit : u=1
    · have eq : r+1=2^j*p := by simpa [unit] using decomp
      have jo := odd_exponent_at_three pm rm eq
      by_cases regular : j=1 ∨ j%12=3
      · by_cases rc : r ∈ C
        · exact ⟨r,mem_filter.mpr ⟨rc,rBig⟩,j,regular.imp_right (dyadic_residue j).mpr,eq⟩
        exfalso
        apply disjoint.1
        refine mem_filter.mpr ⟨pc,pBig,r,rp,j,regular,eq,?_⟩
        have outside := simple_prime_source_split hn kernel rp
        rcases outside with binaryOrRepeated | internal
        · rcases binaryOrRepeated with binary | ⟨z,zS,hit⟩
          · have congr := seed_congruence (pd r rp).1 (pd r rp).2.1 h16 binary
            have one : j=1 := by
              by_contra ne
              have hj : 2 ≤ j := by rcases regular with h | h <;> omega
              have four : 4 ∣ r+1 := eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) p
              omega
            rw [one,pow_one] at eq
            exact Or.inl ⟨one, by omega, binary⟩
          · refine Or.inr ⟨z,zS,?_,hit⟩
            by_cases one : j=1
            · exact Or.inl one
            · have hj : 2 ≤ j := by rcases regular with h | h <;> omega
              have four : 4 ∣ r+1 := eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) p
              exact Or.inr (source_odd (pd r rp).1 (by omega) hit)
        · exact (rc (mem_filter.mpr ⟨rp,internal⟩)).elim
      · exfalso
        apply disjoint.2.1
        have parity := Nat.odd_iff.mp jo
        refine mem_filter.mpr ⟨pc,pBig,r,rp,j,?_,jo,fun h => regular (Or.inr h),eq⟩
        by_contra! h
        exact regular (by omega)
    · have gt : 1<u := by have := od.pos; omega
      by_cases expensive : U<u ∨ ∀ q ∈ u.primeFactors, q ∈ S
      · exact (disjoint.2.2.1 (mem_filter.mpr ⟨pc,pBig,r,rp,j,u,od,gt,expensive,decomp⟩)).elim
      · push Not at expensive
        exact (disjoint.2.2.2 (mem_filter.mpr ⟨pv,u,expensive.1,od,expensive.2,r,rp,j,decomp⟩)).elim
  have cR : R.card ≤ A := rootBound n hn hns S kernel sizes adm ha h16 h3 h5 h7 h19 h13 mod3
  have cY : Y.card ≤ B := pureBound n hn hns S kernel sizes adm ha h16 h3 h5 h7 h19 h13 mod3
  have cZ : Z.card ≤ M := mixedBound n hn hns S kernel sizes adm ha h16 h3 h5 h7 h19 h13 mod3
  have cT : T.card ≤ U := bounded_cofactor_count hn kernel T U (fun p hp => by
    have pr := vd p (mem_filter.mp hp).1
    exact pr.1.odd_of_ne_two (by omega)) (fun _ hp => (mem_filter.mp hp).2)
  have cE : E.card ≤ A+B+M+U := by
    have a := card_union_le R Y
    have b := card_union_le (R ∪ Y) Z
    have c := card_union_le ((R ∪ Y) ∪ Z) T
    dsimp only [E]
    omega
  have sub : C.filter (fun p => 13<p ∧ 2*(p-1)+1 ∉ C) ⊆ V.filter (fun p => 2*(p-1)+1 ∉ V) := by
    intro p hp
    obtain ⟨pc,big,absent⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pc,big⟩, fun h => absent (mem_filter.mp h).1⟩
  exact (card_le_card sub).trans ((chain_exit_count V E vd links).trans (Nat.mul_le_mul_left 7 cE))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H2_R1
