import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3

/-!
# Odd components supplying nine in a unitary perfect number

Credit: @Acelogic.

An odd-exponent component supplies nine through its linear factor or through
a multiple of three in its exponent. Each power of three in the exponent
forces a distinct prime at which the negative base has that exact order.
When the base is one modulo four, the witnesses can be chosen seven modulo
twelve and cannot divide the binary component's shifted power.

The three remaining bounds concern support in the linear case, the least
donor height in the cubic case, and the number of primes outside the selected
layers at bounded height. Fixed-support finiteness (Subbarao and Warren,
formalized in the root reduction) converts the bounds to the requested bound
on the exponent of two.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

/-- A product congruent to three modulo four has a prime factor in that class. -/
lemma prime_three_mod_four {m : ℕ} (hm : m % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r % 4 = 3 := by
  by_contra! h
  have hm0 : m ≠ 0 := by omega
  have one (r : ℕ) (hr : r ∈ m.primeFactorsList) : r % 4 = 1 := by
    obtain ⟨hp, hd⟩ := (Nat.mem_primeFactorsList hm0).mp hr
    have hr2 : r ≠ 2 := by rintro rfl; omega
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hr2
    have := h r hp hd
    omega
  have all_one (l : List ℕ) (hl : ∀ r ∈ l, r % 4 = 1) : l.prod % 4 = 1 := by
    induction l with
    | nil => decide
    | cons x xs ih =>
      rw [List.prod_cons, Nat.mul_mod, hl x (by simp), ih (fun y hy => hl y (by simp [hy]))]
  have := all_one _ one
  rw [Nat.prod_primeFactorsList hm0, hm] at this
  omega

/-- At each power-of-three layer, choose a prime with the exact order of -q.
For a donor congruent to one modulo four, it can be chosen three modulo four. -/
theorem layer {q : ℕ} (hq : 5 ≤ q) (hq3 : q % 3 = 2) (hoq : Odd q) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ 1 + q ^ (3 ^ (j+1)) ∧
      orderOf (-(q : ZMod r)) = 3 ^ (j+1) ∧ 3 ^ (j+1) ∣ r - 1 ∧
      (q % 4 = 1 → r % 12 = 7) := by
  let x := q ^ (3 ^ j)
  have hod : Odd (3 ^ j : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have hxodd : Odd x := hoq.pow
  have hx3 : 3 ∣ x + 1 := (by omega : 3 ∣ q+1).trans
    (by simpa [x] using hod.nat_add_dvd_pow_add_pow q 1)
  have hqx : q ≤ x := Nat.le_self_pow (by positivity : 3 ^ j ≠ 0) q
  let t := x / 3
  have hxt : x = 3*t+2 := by dsimp [t]; omega
  let u := 3*(t*(t+1))+1
  have hupos : 1 < u := by
    have ht : 1 ≤ t := by omega
    dsimp [u]
    nlinarith
  have hu3 : u % 3 = 1 := by dsimp [u]; omega
  have hu2 : u % 2 = 1 := by
    obtain ⟨v,hv⟩ := hxodd
    have ht : t % 2 = 1 := by omega
    have ht' : (t + 1) % 2 = 0 := by omega
    dsimp [u]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod t (t+1), ht']
    simp
  have four (hq4 : q % 4 = 1) : u % 4 = 3 := by
    have hq' : Nat.ModEq 4 q 1 := hq4
    have hx' : Nat.ModEq 4 x 1 := by simpa [x] using hq'.pow (3^j)
    change x % 4 = 1 at hx'
    have ht : Nat.ModEq 4 t 1 := by change t % 4 = 1; omega
    exact (((Nat.ModEq.refl 3).mul (ht.mul (ht.add_right 1))).add_right 1 :
      Nat.ModEq 4 (3*(t*(t+1))+1) (3*(1*(1+1))+1))
  obtain ⟨r, hr, hru, hr4⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ u ∧ (q%4=1 → r%4=3) := by
    by_cases h : q%4=1
    · obtain ⟨r,hr,hd,h4⟩ := prime_three_mod_four (four h)
      exact ⟨r,hr,hd,fun _ => h4⟩
    · obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
      exact ⟨r,hr,hd,fun h' => (h h').elim⟩
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hr3 : r ≠ 3 := by rintro rfl; omega
  have hfac : 1 + x^3 = (x+1) * (3*u) := by rw [hxt]; dsimp [u]; ring
  have hcube : r ∣ 1 + x^3 := hfac ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hru _) _
  have htopDiv : r ∣ 1 + q ^ (3 ^ (j+1)) := by simpa [x,pow_succ 3 j,pow_mul] using hcube
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let y : ZMod r := -(q : ZMod r)
  have top : y^(3^(j+1)) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr htopDiv
    push_cast at hz
    change (-(q : ZMod r))^(3^(j+1)) = 1
    rw [((by decide : Odd (3 : ℕ)).pow : Odd (3^(j+1) : ℕ)).neg_pow]
    linear_combination -hz
  have low : y^(3^j) ≠ 1 := by
    intro hy
    change (-(q : ZMod r))^(3^j) = 1 at hy
    rw [hod.neg_pow] at hy
    have hxu : (x : ZMod r)^2 - x + 1 = 3*(u : ZMod r) := by
      have hnat : x^2 + 1 = 3*u + x := by rw [hxt]; dsimp [u]; ring
      have hz := congrArg (fun z : ℕ => (z : ZMod r)) hnat
      push_cast at hz
      linear_combination hz
    have hu := (ZMod.natCast_eq_zero_iff ..).mpr hru
    have hx : (x : ZMod r) = -1 := by
      dsimp [x]
      push_cast
      linear_combination -hy
    rw [hx,hu] at hxu
    have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination hxu)
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd)
  have horder : orderOf y = 3^(j+1) := orderOf_eq_prime_pow low top
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : (3 : ℕ)^(j+1) ≠ 0)] at top
    exact zero_ne_one top
  have hd : 3^(j+1) ∣ r-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hy
  refine ⟨r,hr,hr2,hr3,htopDiv,horder,hd,?_⟩
  intro h
  have hd3 : 3 ∣ r-1 := (dvd_pow_self 3 (by omega : j+1≠0)).trans hd
  have := hr4 h
  have := hr.two_le
  omega

/-- All the selected primes occur in a unitary perfect number containing the donor. -/
theorem donor_layer {n q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq3 : q % 3 = 2)
    (he : Odd (n.factorization q)) (hd : 3^(j+1) ∣ n.factorization q) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 3 ∧
      orderOf (-(q : ZMod r)) = 3^(j+1) ∧ 3^(j+1) ∣ r-1 ∧
      (q%4=1 → r%12=7) := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨r,hr,hr2,hr3,hdr,hord,hdiv,h4⟩ :=
    layer (by have := hprime.two_le; omega) hq3 (hprime.odd_of_ne_two hq2) j
  obtain ⟨k,hk⟩ := hd
  have hok : Odd k := (Nat.odd_mul.mp (hk ▸ he)).2
  have hshift : 1+q^(3^(j+1)) ∣ 1+q^n.factorization q := by
    rw [hk,pow_mul]
    simpa [add_comm] using hok.nat_add_dvd_pow_add_pow (q^(3^(j+1))) 1
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn hq (hdr.trans hshift))
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩,hr2,hr3,hord,hdiv,h4⟩

/-- Bound the support when an odd-exponent component already supplies nine through its linear factor. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 9 = 8 ∧ Odd (n.factorization q) ∧
      9 ∣ ordCompl[2] (q+1) ∧ ordCompl[2] (q+1) ∣ n) → n.primeFactors.card ≤ B

/-- With no linear nine-supplier, bound the least three-adic height among cubic donors. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∀ q ∈ n.primeFactors, q % 9 = 8 → ¬ Odd (n.factorization q)) →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ n.factorization q) →
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ Odd (n.factorization q) ∧
      3 ∣ n.factorization q ∧ (n.factorization q).factorization 3 ≤ K

/-- At bounded donor height, bound the number of primes left after removing one
exact-order witness for every cubic layer. -/
def H3 : Prop := ∀ K : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∀ q ∈ n.primeFactors, q % 9 = 8 → ¬ Odd (n.factorization q)) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q % 3 = 2 → Odd (n.factorization q) →
    3 ∣ n.factorization q → (n.factorization q).factorization 3 ≤ K →
    ∀ w : Fin ((n.factorization q).factorization 3) → ℕ, Function.Injective w →
    (∀ j, w j ∈ n.primeFactors ∧ w j ≠ 2 ∧ w j ≠ 3 ∧
      orderOf (-(q : ZMod (w j))) = 3^(j.val+1) ∧ 3^(j.val+1) ∣ w j - 1 ∧
      (q % 4 = 1 → w j % 12 = 7 ∧ ¬ w j ∣ 2^(padicValNat 2 n)+1)) →
    (n.primeFactors \ Finset.univ.image w).card ≤ B

theorem avoids_binary_seed {r a : ℕ} (hr : r.Prime) (h4 : r % 4 = 3) (ha : Even a) :
    ¬ r ∣ 2^a + 1 := by
  obtain ⟨k,hk⟩ := ha
  let : Fact r.Prime := ⟨hr⟩
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have hs : ((2 : ZMod r)^k)^2 = -1 := by
    rw [pow_two,← pow_add,← hk]
    linear_combination hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs h4

theorem linear_part {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (h9 : q % 9 = 8) (ho : Odd (n.factorization q)) :
    9 ∣ ordCompl[2] (q+1) ∧ ordCompl[2] (q+1) ∣ n := by
  have hd : 9 ∣ q+1 := by omega
  rw [← Nat.ordProj_mul_ordCompl_eq_self (q+1) 2] at hd
  have cop : Nat.Coprime 9 (2^(q+1).factorization 2) :=
    (by decide : Nat.Coprime 9 2).pow_right _
  have hshift : q+1 ∣ 1+q^n.factorization q := by
    simpa [add_comm] using ho.nat_add_dvd_pow_add_pow q 1
  exact ⟨cop.dvd_of_dvd_mul_left hd,
    (Nat.coprime_ordCompl Nat.prime_two (by omega : q+1≠0)).symm.dvd_of_dvd_mul_left
      ((Nat.ordCompl_dvd (q+1) 2).trans (dvd_two_mul_of_src hn hq hshift))⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H3 := by
  rintro ⟨L,linear⟩ ⟨K,heights⟩ ranks
  obtain ⟨B,small⟩ := ranks K
  let C := max L (B + K)
  have fin : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ C}.Finite := by
    apply ((Set.finite_Iic C).biUnion
      (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)).subset
    intro n hn
    exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hn.2) ⟨hn.1,rfl⟩
  obtain ⟨A,upper⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A,?_⟩
  intro n hn S hs hsize _ hthree _ _ _ _ _ _ _ _ ha _ _ _ _ _ _ donor
  have h9 : 9 ∣ n := ((hs 3).mp hthree).2.2
  have heven := Nat.even_iff.mpr ha
  have other : ∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n := by
    by_contra! h
    have sub : S ⊆ {3} := by
      intro z hz
      obtain ⟨hp,hz2,hzsq⟩ := (hs z).mp hz
      exact Finset.mem_singleton.mpr (by by_contra hnz; exact h z hp hz2 hnz hzsq)
    have := Finset.card_le_card sub
    simp only [Finset.card_singleton] at this
    omega
  suffices bound : n.primeFactors.card ≤ C from upper ⟨n,⟨hn,bound⟩,rfl⟩
  by_cases exists_linear : ∃ q ∈ n.primeFactors, q % 9 = 8 ∧ Odd (n.factorization q)
  · obtain ⟨q,hq,h8,ho⟩ := exists_linear
    exact (linear n hn h9 other heven ⟨q,hq,h8,ho,linear_part hn hq h8 ho⟩).trans (le_max_left ..)
  push Not at exists_linear
  obtain ⟨q,hq,hq2,hq3,ho,hd⟩ := donor
  have odd := Nat.odd_iff.mpr ho
  have hcube := hd.resolve_left (fun h => exists_linear q hq h odd)
  obtain ⟨p,hp,hp2,hp3,he,h3,hk⟩ :=
    heights n hn h9 other heven exists_linear ⟨q,hq,hq2,hq3,odd,hcube⟩
  have hpos : n.factorization p ≠ 0 := by obtain ⟨v,hv⟩ := he; omega
  have choose_layer (j : Fin ((n.factorization p).factorization 3)) :
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 3 ∧ orderOf (-(p : ZMod r)) = 3^(j.val+1) ∧
        3^(j.val+1) ∣ r-1 ∧ (p % 4 = 1 → r % 12 = 7 ∧ ¬ r ∣ 2^(padicValNat 2 n)+1) := by
    obtain ⟨r,hr,hr2,hr3,hord,hdiv,h4⟩ := donor_layer (j := j.val) hn hp hp2 hp3 he
      ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mpr j.isLt)
    refine ⟨r,hr,hr2,hr3,hord,hdiv,?_⟩
    intro h
    have h12 := h4 h
    exact ⟨h12,avoids_binary_seed (Nat.prime_of_mem_primeFactors hr) (by omega) heven⟩
  choose w hw using choose_layer
  have inj : Function.Injective w := by
    intro i j hij
    have same : (3 : ℕ)^(i.val+1) = 3^(j.val+1) := by
      rw [← (hw i).2.2.2.1, ← (hw j).2.2.2.1, hij]
    exact Fin.ext (Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 3) same))
  have rest := small n hn h9 other heven exists_linear p hp hp2 hp3 he h3 hk w inj hw
  have sub : Finset.univ.image w ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact (hw j).1
  have balance := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_image_of_injective _ inj] at balance
  simp only [Finset.card_univ, Fintype.card_fin] at balance
  exact (by omega : n.primeFactors.card ≤ B+K).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1
