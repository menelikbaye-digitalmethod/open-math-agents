import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2

/-!
# Bounding the simple odd primes by chains

Let `S` be the odd prime divisors that occur to the first power. Replacing
`p` by `(p+1)/2` while the result lies in `S` terminates at a prime `b`.
In reverse order the primes are `2^i*(b-1)+1`. This chain has fewer than
`ord_b(2)` steps: at that index its term is greater than `b` and divisible
by `b`. Also `b` divides `2^ord_b(2)-1`. Thus an order bound `L` at the
bases bounds every simple prime by `2^(2*L)` when there are at least five
simple odd primes. With exactly four and binary exponent at least five,
removing any one simple prime and applying the three-prime abundance bound
gives `p ≤ 132` without any order hypothesis.

Any odd prime larger than the simple prime bound plus one is repeated and
divides no simple shift. Bounding the number of repeated primes which divide
no simple shift therefore bounds the total number of prime divisors.
Fixed prime-factor count then gives finiteness.
Credit: @meteorite6. The fixed-count finiteness lemmas are from
@adammcarter's merged reduction `Erdos1052.erdos_1052.R1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod prod_primeFactors_pow_self few_simple_odd_product)

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
theorem finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

private lemma origin {S : Finset ℕ} (primes : ∀ p∈S, p.Prime ∧ p≠2) (x : ℕ) (hx : x∈S) :
    ∃ b∈S, (b+1)/2 ∉ S ∧ ∃ h : ℕ, x = 2^h*(b-1)+1 ∧
      ∀ i ≤ h, 2^i*(b-1)+1 ∈ S := by
  have prime := (primes x hx).1
  have odd := prime.odd_of_ne_two (primes x hx).2
  by_cases prev : (x+1)/2 ∈ S
  · have smaller : (x+1)/2 < x := by have := prime.two_le; omega
    obtain ⟨b,hb,root,h,value,chain⟩ := origin primes _ prev
    have step : x = 2^(h+1)*(b-1)+1 := by
      obtain ⟨k,hk⟩ := odd
      rw [pow_succ]
      have twice : 2^h*2*(b-1) = 2*(2^h*(b-1)) := by ring
      omega
    refine ⟨b,hb,root,h+1,step,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact chain i (by omega)
    · rwa [← step]
  · refine ⟨x,hx,prev,0,by simp; have := prime.pos; omega,?_⟩
    intro i hi
    have : i=0 := by omega
    simpa [this,Nat.sub_add_cancel prime.one_le] using hx
termination_by x

/-- A chain cannot reach its root's order: at that index it would give a
prime strictly larger than `b` divisible by `b`. -/
private lemma height {S : Finset ℕ} (primes : ∀ p∈S, p.Prime ∧ p≠2) {b h : ℕ}
    (hb : b∈S) (chain : ∀ i ≤ h, 2^i*(b-1)+1 ∈ S) : h < orderOf (2 : ZMod b) := by
  obtain ⟨prime,ne⟩ := primes b hb
  let : Fact b.Prime := ⟨prime⟩
  let t := orderOf (2 : ZMod b)
  have nz : (2 : ZMod b) ≠ 0 := by
    intro z
    exact ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 b).mp z))
  have finiteOrder := ZMod.orderOf_dvd_card_sub_one nz
  have positive : 0 < t := Nat.pos_of_dvd_of_pos finiteOrder (by have := prime.two_le; omega)
  by_contra! tooLong
  have mem := chain t tooLong
  have divides : b ∣ 2^t*(b-1)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast [Nat.cast_sub prime.one_le]
    rw [show (2 : ZMod b)^t=1 from pow_orderOf_eq_one _]
    simp)
  have equals := (Nat.prime_dvd_prime_iff_eq prime (primes _ mem).1).mp divides
  have power : 1 < 2^t := one_lt_pow₀ (by decide) positive.ne'
  have big := Nat.mul_lt_mul_of_pos_right power (by have := prime.two_le; omega : 0 < b-1)
  omega

/-- Bounding the binary orders at the bases of the chains bounds every
simple prime, including ones with a simple half-neighbour. -/
theorem primes_bounded {S : Finset ℕ} (primes : ∀ p∈S, p.Prime ∧ p≠2) {L : ℕ}
    (roots : ∀ b∈S, (b+1)/2 ∉ S → orderOf (2 : ZMod b) ≤ L) :
    ∀ p∈S, p ≤ 2^(2*L) := by
  intro p hp
  obtain ⟨b,hb,base,h,rfl,chain⟩ := origin primes p hp
  have ht := height primes hb chain
  let t := orderOf (2 : ZMod b)
  have tpos : 0 < t := Nat.zero_lt_of_lt ht
  have bdiv : b ∣ 2^t-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := t))]
    rw [show (2 : ZMod b)^t=1 from pow_orderOf_eq_one _]
    simp)
  have big : 1 < 2^t := one_lt_pow₀ (by decide) tpos.ne'
  have bsmall := Nat.le_of_dvd (by omega : 0 < 2^t-1) bdiv
  have limit := roots b hb base
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (ht.le.trans limit)
  have tpow : 2^t ≤ 2^L := Nat.pow_le_pow_right (by decide : 0 < 2) limit
  have bBound : b-1 < 2^L :=
    (Nat.sub_le b 1).trans_lt ((bsmall.trans_lt (Nat.sub_lt (by positivity) (by decide))).trans_le tpow)
  have strict := Nat.mul_lt_mul_of_pos_left bBound (by positivity : 0 < 2^h)
  have upper := Nat.mul_le_mul_right (2^L) hpow
  rw [two_mul,pow_add]
  omega

/-- If precisely four odd primes are simple and `v₂(n) ≥ 5`, each of them is at most 132. -/
theorem four_small {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (large : 5 ≤ n.factorization 2)
    (four : (n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)).card=4)
    (member : p∈n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)) : p ≤ 132 := by
  let S := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let T := n.primeFactors.erase 2
  let f (q : ℕ) := 1+((q : ℚ)^n.factorization q)⁻¹
  obtain ⟨pm,p2,pe⟩ := Finset.mem_filter.mp member
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have pT : p∈T := Finset.mem_erase.mpr ⟨p2,pm⟩
  have filt : (T.erase p).filter (fun q => n.factorization q=1) = S.erase p := by
    ext q
    simp [T,S]
    tauto
  have card : ((T.erase p).filter (fun q => n.factorization q=1)).card ≤ 3 := by
    rw [filt,Finset.card_erase_of_mem member,four]
  have rest := few_simple_odd_product (T := T.erase p) (e := n.factorization) (by
    intro q hq
    obtain ⟨q2,qm⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hq : q∈T)
    have prime := Nat.prime_of_mem_primeFactors qm
    exact ⟨prime,q2,prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)⟩) card
  change (∏ q ∈ T.erase p, f q) ≤ 256/133 at rest
  obtain ⟨nz,hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod nz.ne'] at hs
  have num : (∏ q ∈ n.primeFactors, (1+(q : ℚ)^n.factorization q)) = 2*n := by exact_mod_cast hs
  have den : (∏ q ∈ n.primeFactors, ((q : ℚ)^n.factorization q)) = n := by exact_mod_cast prod_primeFactors_pow_self nz.ne'
  have ratio : ∏ q ∈ n.primeFactors, f q = 2 := by
    calc
      _ = ∏ q ∈ n.primeFactors, (1+(q : ℚ)^n.factorization q)/((q : ℚ)^n.factorization q) := by
        apply Finset.prod_congr rfl
        intro q hq
        dsimp only [f]
        rw [add_div,one_div,div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)),add_comm]
      _ = (2*(n : ℚ))/n := by rw [Finset.prod_div_distrib,num,den]
      _ = 2 := by field_simp
  rw [← Finset.mul_prod_erase _ _ two] at ratio
  change f 2 * (∏ q ∈ T, f q) = 2 at ratio
  rw [← Finset.mul_prod_erase _ _ pT] at ratio
  have bin : f 2 ≤ 33 / 32 := by
    have inv := inv_anti₀ (by norm_num : (0 : ℚ) < 2^5)
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℚ)) large)
    norm_num at inv
    change 1+((2 : ℚ)^_)⁻¹ ≤ _
    linarith
  by_contra! big
  have pLarge : (133 : ℚ) ≤ p := by exact_mod_cast (show 133 ≤ p by omega)
  have reciprocal := inv_anti₀ (by norm_num : (0 : ℚ) < 133) pLarge
  have fp : f p ≤ 1+ (133 : ℚ)⁻¹ := by simp only [f,pe,pow_one]; linarith
  have fpos (q : ℕ) : 0 ≤ f q := by dsimp [f]; positivity
  have bound := mul_le_mul bin (mul_le_mul fp rest (Finset.prod_nonneg (fun q _ => fpos q)) (by norm_num))
    (mul_nonneg (fpos p) (Finset.prod_nonneg (fun q _ => fpos q))) (by norm_num)
  rw [ratio] at bound
  norm_num at bound

/-- Bound the number of repeated odd primes which divide none of the simple shifts. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ S.card → (R.filter (fun q => ∀ p ∈ S, ¬q ∣ p+1)).card ≤ K

/-- For a simple odd prime at the base of a chain, bound the multiplicative
order of two modulo that prime. -/
def H2 : Prop := ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    5 ≤ S.card → ∀ b ∈ S, (b+1)/2 ∉ S → orderOf (2 : ZMod b) ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2 := by
  rintro ⟨K,free⟩ ⟨L,roots⟩
  let B := max 132 (2^(2*L))
  let bound := B+K+2
  have finite := (Set.finite_Iic bound).biUnion (fun k _ =>
    finite_card_primeFactors k)
  refine ⟨max 4 (finite.toFinset.sup (fun n => n.factorization 2)),?_⟩
  intro n hn
  dsimp only
  intro four _T _subset _matching
  by_cases large : 5 ≤ n.factorization 2
  swap
  · exact (show n.factorization 2 ≤ 4 by omega).trans (le_max_left _ _)
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q≠1)
  let U := R.filter (fun q => ∀ p∈S, ¬q ∣ p+1)
  have primes (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  have small (p : ℕ) (hp : p∈S) : p ≤ B := by
    by_cases many : 5 ≤ S.card
    · exact (primes_bounded primes (roots n hn many) p hp).trans (le_max_right _ _)
    · have exactFour : S.card=4 := by change 4 ≤ S.card at four; omega
      exact (four_small hn large exactFour hp).trans (le_max_left _ _)
  have cover : n.primeFactors ⊆ Finset.range (B+2) ∪ U := by
    intro q hq
    by_cases inside : q < B+2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr inside)
    have gt : B+2 ≤ q := by omega
    have Bpos : 0 < B := lt_of_lt_of_le (by decide : 0 < 132) (le_max_left _ _)
    have q2 : q≠2 := by omega
    have outside : q ∉ S := fun h => by have h' : q≤B := small q h; omega
    have repeated : q∈R := Finset.mem_filter.mpr ⟨hq,q2,fun e => outside (Finset.mem_filter.mpr ⟨hq,q2,e⟩)⟩
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨repeated,fun p hp div => ?_⟩)
    have bp : p≤B := small p hp
    have le := Nat.le_of_dvd (by omega : 0 < p+1) div
    omega
  have ku : U.card ≤ K := free n hn four
  have card : n.primeFactors.card ≤ bound := calc
    _ ≤ (Finset.range (B+2) ∪ U).card := Finset.card_le_card cover
    _ ≤ (Finset.range (B+2)).card + U.card := Finset.card_union_le _ _
    _ ≤ bound := by rw [Finset.card_range]; dsimp [bound]; omega
  have member : n ∈ finite.toFinset := finite.mem_toFinset.mpr
    (Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr card) ⟨hn,rfl⟩)
  exact (Finset.le_sup (f := fun x : ℕ => x.factorization 2) member).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2_H2_R2
