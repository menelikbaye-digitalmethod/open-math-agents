import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2

/-!
# Counting primes away from both sources on the single-11 branch

The sources are `2^a+1` and `11^e+1`, where `a` and `e` are both 2 modulo 4.
Quadratic reciprocity and lifting the exponent show that no prime of the form
`2^i*11^j-1` with positive `i` divides either source. The proof works with
any prime `z = 11 mod 12` in place of 11. This generalizes the finite
period calculation for 241 in CBaquero's `outside_seed_241`. In the
unitary balance every ordinary source prime therefore has a distinct ordinary
child outside both sources. At least half the ordinary primes lie outside.

There remain two questions about primes outside the sources: how many have
`p+1` supported on `{2,11}`, and how long can a single chain ending at such a
prime be? The uniqueness of the supplier of a simple prime gives the product
bound in `count_from_terminals`. Credit: @meteorite6.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2

private theorem valuation_of_period {p n : ℕ} [hp : Fact p.Prime] {x : ZMod p}
    (odd : Odd p) (nonzero : x ≠ 0) (half : x^(p/2) ≠ 1) (hn : n ≠ 0)
    (period : x^n = 1) : padicValNat 2 (p-1) ≤ padicValNat 2 n := by
  let o := orderOf x
  obtain ⟨k, hk⟩ : o ∣ p-1 := ZMod.orderOf_dvd_card_sub_one nonzero
  have kodd : ¬2 ∣ k := by
    rintro ⟨v, rfl⟩
    have pair : p-1 = 2*(o*v) := by rw [hk]; ring
    have hmod := Nat.odd_iff.mp odd
    exact half (orderOf_dvd_iff_pow_eq_one.mp ⟨v, by change p/2=o*v; omega⟩)
  have positive := hp.out.one_lt
  have o0 : o ≠ 0 := by intro hz; rw [hz, zero_mul] at hk; omega
  have k0 : k ≠ 0 := by intro hz; rw [hz, mul_zero] at hk; omega
  have div : o ∣ n := orderOf_dvd_of_pow_eq_one period
  rw [hk, padicValNat.mul o0 k0, padicValNat.eq_zero_of_not_dvd kodd, add_zero]
  exact (padicValNat_dvd_iff_le hn).mp ((pow_padicValNat_dvd (p := 2) (n := o)).trans div)

private theorem valuation_of_two_mod_four {a : ℕ} (ha : a%4=2) : padicValNat 2 a = 1 := by
  have e : a = 2*(a/2) := by omega
  have notEven : ¬ 2 ∣ a/2 := by omega
  calc
    padicValNat 2 a = padicValNat 2 2 + padicValNat 2 (a/2) :=
      (congrArg (padicValNat 2) e).trans (padicValNat.mul (by decide) (by omega))
    _ = 1 := by rw [padicValNat.eq_zero_of_not_dvd notEven, padicValNat_self, add_zero]

private theorem square_period {p b a : ℕ} (h : p ∣ b^a+1) :
    (b : ZMod p)^(2*a) = 1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at zero
  have minus : (b : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  rw [Nat.mul_comm, pow_mul, minus]
  norm_num

private theorem no_source_of_three_mod_four {p b a : ℕ} [Fact p.Prime] (h3 : p%4=3)
    (ha : a%4=2) : ¬ p ∣ b^a+1 := by
  intro hit
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have minus : (b : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) h3
  refine ⟨(b : ZMod p)^(a/2), ?_⟩
  rw [← sq, ← pow_mul, show a/2*2=a by omega, minus]

/-- For `p+1=2*z^j` and a prime `z = 11 mod 12`, the full 2-part of `p-1`
divides every period of `z` modulo `p`. For `z=11`, `v₂(p-1)=3+v₂(j)`. -/
theorem periods_at_leaf {p z j : ℕ} (hp : p.Prime) (hz : z.Prime)
    (residue : z%12=11) (shape : p+1=2*z^j) :
    0 < j ∧ Even j ∧ padicValNat 2 (p-1) = 1 + padicValNat 2 (z+1) + padicValNat 2 j ∧
      (∀ n : ℕ, n ≠ 0 → (z : ZMod p)^n = 1 → padicValNat 2 (p-1) ≤ padicValNat 2 n) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact z.Prime := ⟨hz⟩
  have zodd := hz.odd_of_ne_two (by omega)
  have jpos : 0 < j := by
    by_contra! hz
    rw [show j=0 by omega, pow_zero, mul_one] at shape
    have := hp.two_le
    omega
  have gt : z ≤ z^j := by simpa using Nat.pow_le_pow_right hz.pos jpos
  have pmod : p%4=1 := by
    have odds := Nat.odd_iff.mp (zodd.pow (n := j))
    omega
  have zdiv : z ∣ p+1 := by rw [shape]; exact dvd_mul_of_dvd_right (dvd_pow_self _ jpos.ne') _
  have jeven : Even j := by
    rcases Nat.even_or_odd j with h | h
    · exact h
    · have eq := congrArg (Nat.cast : ℕ → ZMod 3) shape
      push_cast at eq
      have redZ : (z : ZMod 3) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        exact_mod_cast (ZMod.natCast_eq_zero_iff (z+1) 3).mpr (by omega)
      rw [redZ, h.neg_one_pow] at eq
      have zero : (p : ZMod 3) = 0 := by
        have red : (2 : ZMod 3) * -1 = 1 := by decide
        simpa only [red, add_eq_right] using eq
      have pd := (ZMod.natCast_eq_zero_iff _ _).mp zero
      have eq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp pd
      omega
  have nonSquare : ¬IsSquare (z : ZMod p) := by
    have congr : (p : ZMod z) = -1 := by
      have zero := (ZMod.natCast_eq_zero_iff _ _).mpr zdiv
      push_cast at zero
      exact eq_neg_of_add_eq_zero_left zero
    intro h
    have s := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := z) pmod (by omega)).mp h
    rw [congr] at s
    exact ZMod.exists_sq_eq_neg_one_iff.mp s (by omega)
  have nonzero : (z : ZMod p) ≠ 0 := fun eq => nonSquare (eq ▸ IsSquare.zero)
  have character := (legendreSym.eq_neg_one_iff p).mpr
    (show ¬IsSquare ((z : ℤ) : ZMod p) by simpa using nonSquare)
  have half : (z : ZMod p)^(p/2) ≠ 1 := by
    have euler := legendreSym.eq_pow p (z : ℤ)
    rw [character] at euler
    push_cast at euler
    intro eq
    have two0 : (2 : ZMod p) = 0 := by linear_combination -euler - eq
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two0)
    have le := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  have lift := padicValNat.pow_two_sub_one hz.one_lt zodd.not_two_dvd_nat jpos.ne' jeven
  have eqp : p-1 = 2*(z^j-1) := by omega
  refine ⟨jpos, jeven, ?_, fun n hn h => valuation_of_period (Nat.odd_iff.mpr (by omega)) nonzero half hn h⟩
  · calc
      padicValNat 2 (p-1) = 1 + padicValNat 2 (z^j-1) := by
        rw [eqp, padicValNat.mul (by decide) (by omega), padicValNat_self]
      _ = _ := by
        rw [valuation_of_two_mod_four (a := z-1) (by omega)] at lift
        omega

/-- A prime leaf cannot be an initial prime of either square-plus-one factor. -/
theorem outside_both {p z i j a e : ℕ} (hp : p.Prime) (hz : z.Prime) (residue : z%12=11)
    (hi : 0 < i) (shape : p+1=2^i*z^j) (ha : a%4=2) (he : e%4=2) :
    ¬ p ∣ 2^a+1 ∧ ¬ p ∣ z^e+1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases one : i=1
  · rw [one, pow_one] at shape
    obtain ⟨jpos, _, vp, periods⟩ := periods_at_leaf hp hz residue shape
    have vz : 2 ≤ padicValNat 2 (z+1) := (padicValNat_dvd_iff_le (Nat.succ_ne_zero z)).mp
      (show 4 ∣ z+1 by omega)
    have double {v : ℕ} (h : v%4=2) : padicValNat 2 (2*v) = 2 := by
      rw [padicValNat.mul (by decide) (by omega), valuation_of_two_mod_four h, padicValNat_self]
    constructor
    · intro hit
      have rel := congrArg (Nat.cast : ℕ → ZMod p) shape
      push_cast at rel
      rw [ZMod.natCast_self, zero_add] at rel
      have powrel := congrArg (fun x : ZMod p => x^(2*a)) rel
      change (1 : ZMod p)^(2*a) = (2*(z:ZMod p)^j)^(2*a) at powrel
      have binary : (2 : ZMod p)^(2*a) = 1 := by simpa using square_period hit
      rw [one_pow, mul_pow, binary, one_mul, ← pow_mul] at powrel
      have h := periods (j*(2*a)) (mul_ne_zero jpos.ne' (by omega)) powrel.symm
      rw [padicValNat.mul jpos.ne' (by omega), double ha] at h
      omega
    · intro hit
      have h := periods (2*e) (by omega) (square_period hit)
      rw [double he] at h
      omega
  · have four : 4 ∣ p+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ i by omega)) _
    exact ⟨no_source_of_three_mod_four (by omega) ha, no_source_of_three_mod_four (by omega) he⟩

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow two_pow_mul_pow_of_odd_primes_eq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Match every ordinary source prime to a distinct ordinary prime outside both
sources dividing its successor. The matching uses no bound on either exponent. -/
theorem match_sources {a e : ℕ} {P : Finset ℕ} (ha : a%4=2) (he : e%4=2)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (special : 11 ∉ P)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P,p) :
    let R := P.filter fun q => q ∣ 2^a+1 ∨ q ∣ 11^e+1
    ∃ f : ℕ → ℕ, (∀ q ∈ R, f q ∈ P \ R ∧ f q ∣ q+1) ∧ Set.InjOn f (R : Set ℕ) := by
  intro R
  obtain ⟨child, _, unique, outsideTwo, _, _, _, outsideEleven⟩ :=
    facts primes (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) balance
  have find (q : ℕ) (hq : q ∈ R) : ∃ c ∈ P, c ∣ q+1 := by
    obtain ⟨qP, source⟩ := mem_filter.mp hq
    obtain ⟨qp, odd⟩ := primes q qP
    by_contra! none
    obtain ⟨i, j, shape⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 11) (Nat.succ_ne_zero q)
      (fun c cp c2 hit => by
        by_contra c11
        exact none c (child c cp c2 (by simpa using c11) q qP hit) hit)
    have positive : 0 < i := by
      by_contra! z
      rw [show i=0 by omega, pow_zero, one_mul] at shape
      have oddQ := Nat.odd_iff.mp (qp.odd_of_ne_two odd)
      have oddPow := Nat.odd_iff.mp ((by decide : Odd 11).pow (n := j))
      omega
    have excluded := outside_both qp (by decide : Nat.Prime 11) (by decide) positive shape ha he
    exact source.elim excluded.1 excluded.2
  choose! f inP divides using find
  have nonspecial {q : ℕ} (hq : q ∈ P) : q ∉ ({11} : Finset ℕ) := fun h =>
    special ((mem_singleton.mp h) ▸ hq)
  refine ⟨f, ?_, ?_⟩
  · intro q hq
    have fP := inP q hq
    obtain ⟨fp, f2⟩ := primes _ fP
    have qP := (mem_filter.mp hq).1
    refine ⟨mem_sdiff.mpr ⟨fP, ?_⟩, divides q hq⟩
    intro root
    rcases (mem_filter.mp root).2 with ht | hz
    · exact outsideTwo _ fp f2 (nonspecial fP) ht q qP (divides q hq)
    · exact outsideEleven _ fp f2 (nonspecial fP) (by simpa only [add_comm] using hz)
        q qP (divides q hq)
  · intro q hq r hr eq
    obtain ⟨fp, f2⟩ := primes _ (inP q hq)
    exact unique _ fp f2 (nonspecial (inP q hq)) q (mem_filter.mp hq).1 r
      (mem_filter.mp hr).1 (divides q hq) (eq ▸ divides r hr)

/-- Primes outside both sources account for at least half the ordinary support. -/
theorem half_outside {a e : ℕ} {P : Finset ℕ} (ha : a%4=2) (he : e%4=2)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (special : 11 ∉ P)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P,p) :
    let R := P.filter fun q => q ∣ 2^a+1 ∨ q ∣ 11^e+1
    let S := P.filter fun q => ¬q ∣ 2^a+1 ∧ ¬q ∣ 11^e+1
    2*R.card ≤ P.card ∧ P.card ≤ 2*S.card := by
  intro R S
  obtain ⟨f, image, inj⟩ := match_sources ha he primes special balance
  have bound : R.card ≤ (P \ R).card :=
    card_le_card_of_injOn f (fun q hq => (image q hq).1) inj
  have total : (P \ R).card + R.card = P.card := Finset.card_sdiff_add_card_eq_card (filter_subset ..)
  have eq : P \ R = S := by
    ext q
    by_cases h : q ∈ P <;> simp [R, S, h, not_or]
  rw [eq] at total bound
  omega

/-- Every vertex outside the sources can be located by an ordinary terminal
and its distance up that terminal's unique chain of suppliers. -/
theorem count_from_terminals {S L : Finset ℕ} {D : ℕ}
    (step : ∀ p ∈ S, p ∉ L → ∃ c ∈ S, c < p ∧ c ∣ p+1)
    (unique : ∀ c ∈ S, ∀ p ∈ S, ∀ q ∈ S, c ∣ p+1 → c ∣ q+1 → p=q)
    (depth : ∀ path : List ℕ, (∀ q ∈ path, q ∈ S) →
      path.IsChain (fun p c => c ∣ p+1) → (∃ q ∈ L, path.getLast? = some q) →
      path.length ≤ D) : S.card ≤ L.card*D := by
  classical
  let parent (c : ℕ) := if h : ∃ p ∈ S, c ∣ p+1 then h.choose else 0
  have parent_eq {c p : ℕ} (hc : c ∈ S) (hp : p ∈ S) (hit : c ∣ p+1) : parent c = p := by
    have h : ∃ x ∈ S, c ∣ x+1 := ⟨p, hp, hit⟩
    simpa only [parent, dif_pos h] using unique c hc _ h.choose_spec.1 p hp h.choose_spec.2 hit
  have reach (p : ℕ) (hp : p ∈ S) : ∃ x ∈ L, ∃ t : List ℕ,
      parent^[t.length] x = p ∧ (∀ q ∈ t, q ∈ S) ∧
        (p::t).IsChain (fun v c => c ∣ v+1) ∧ (p::t).getLast? = some x := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases terminal : p ∈ L
      · exact ⟨p, terminal, [], rfl, by simp, by simp, rfl⟩
      · obtain ⟨c, hc, lt, hit⟩ := step p hp terminal
        obtain ⟨x, hx, t, position, sub, chain, last⟩ := ih c lt hc
        refine ⟨x, hx, c::t, ?_, ?_, List.isChain_cons_cons.mpr ⟨hit, chain⟩, ?_⟩
        · rw [List.length_cons, Function.iterate_succ_apply', position, parent_eq hc hp hit]
        · exact List.forall_mem_cons.mpr ⟨hc, sub⟩
        · simpa using last
  let pairs := L ×ˢ range D
  have cover : S ⊆ pairs.image (fun z => parent^[z.2] z.1) := by
    intro p hp
    obtain ⟨x, hx, t, eq, sub, chain, last⟩ := reach p hp
    have bound := depth (p::t) (List.forall_mem_cons.mpr ⟨hp, sub⟩) chain ⟨x, hx, last⟩
    refine mem_image.mpr ⟨(x,t.length), mem_product.mpr ⟨hx, mem_range.mpr ?_⟩, eq⟩
    simpa only [List.length_cons, Nat.succ_le_iff] using bound
  exact (card_le_card cover).trans (card_image_le.trans (by simp [pairs]))

/-- In the set outside the sources, the terminals have `p+1` supported on
`{2,11}`. Ordinary factors of any other successor stay in this set. -/
theorem count_non_sources {a e D : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (special : 11 ∉ P)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P,p) :
    let S := P.filter fun p => ¬p ∣ 2^a+1 ∧ ¬p ∣ 11^e+1
    let L := S.filter fun p => ∀ r ∈ (p+1).primeFactors, r=2 ∨ r=11
    (∀ path : List ℕ, (∀ q ∈ path, q ∈ S) → path.IsChain (fun p c => c ∣ p+1) →
        (∃ q ∈ L, path.getLast? = some q) → path.length ≤ D) →
      S.card ≤ L.card*D := by
  intro S L depth
  obtain ⟨child, _, unique, outsideTwo, _, _, _, outsideEleven⟩ :=
    facts primes (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) balance
  apply count_from_terminals (D := D) (L := L) _ _ depth
  · intro p hp notLeaf
    have pP := (mem_filter.mp hp).1
    have missing : ¬ ∀ r ∈ (p+1).primeFactors, r=2 ∨ r=11 :=
      fun all => notLeaf (mem_filter.mpr ⟨hp, all⟩)
    push Not at missing
    obtain ⟨c, hc, c2, c11⟩ := missing
    obtain ⟨cp, hit, _⟩ := Nat.mem_primeFactors.mp hc
    have outside : c ∉ ({11} : Finset ℕ) := by simpa using c11
    have cP := child c cp c2 outside p pP hit
    refine ⟨c, mem_filter.mpr ⟨cP, ?_, ?_⟩, ?_, hit⟩
    · exact fun h => outsideTwo c cp c2 outside h p pP hit
    · exact fun h => outsideEleven c cp c2 outside (by simpa only [add_comm] using h) p pP hit
    · have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le cp c2
        (primes p pP).1 (primes p pP).2 hit
      have := cp.two_le
      omega
  · intro c hc p hp q hq h1 h2
    obtain ⟨cp, c2⟩ := primes c (mem_filter.mp hc).1
    have c11 : c ∉ ({11} : Finset ℕ) := fun h => special ((mem_singleton.mp h) ▸ (mem_filter.mp hc).1)
    exact unique c cp c2 c11 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 h1 h2

/-- Bound the number of ordinary primes outside both sources whose successor
has no prime factor other than 2 and 11. -/
def H1 : Prop := ∃ W : ℕ, ∀ n : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).erase 11
  let S := P.filter fun p => ¬p ∣ 2^a+1 ∧ ¬p ∣ 11^e+1
  Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
  6 ≤ e → e%4=2 → a%4=2 → a%20≠10 → a%28≠14 → 7 ∣ n → ¬13 ∣ n →
  (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬k ∣ e/2) →
  ¬(a/2).Prime → 151^2 ≤ a/2 → (∀ p, p.Prime → p ∣ a/2 → 151 ≤ p) →
  (S.filter fun p => ∀ r ∈ (p+1).primeFactors, r=2 ∨ r=11).card ≤ W

/-- Bound the length of one chain avoiding both sources, where each new prime
divides the preceding prime plus one. Only chains ending at a terminal count. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).erase 11
  let S := P.filter fun p => ¬p ∣ 2^a+1 ∧ ¬p ∣ 11^e+1
  let L := S.filter fun p => ∀ r ∈ (p+1).primeFactors, r=2 ∨ r=11
  Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
  6 ≤ e → e%4=2 → a%4=2 → a%20≠10 → a%28≠14 → 7 ∣ n → ¬13 ∣ n →
  (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬k ∣ e/2) →
  ¬(a/2).Prime → 151^2 ≤ a/2 → (∀ p, p.Prime → p ∣ a/2 → 151 ≤ p) →
  ∀ path : List ℕ, (∀ q ∈ path, q ∈ S) → path.IsChain (fun p c => c ∣ p+1) →
    (∃ q ∈ L, path.getLast? = some q) → path.length ≤ D

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨W, width⟩ ⟨D, depth⟩
  refine ⟨2*(W*D), ?_⟩
  intro n hn repeated e6 e2 a2 a20 a28 seven thirteen es composite size factors
  let P := (n.primeFactors.erase 2).erase 11
  obtain ⟨eleven, simple⟩ := simple_of_unique_repeated hn.2.ne' repeated
  have inside := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11), eleven, hn.2.ne'⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one hn inside (by decide) simple
  have hP : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({11} : Finset ℕ)) = P := by
    ext r
    simp [P, and_comm]
  rw [hP] at primes balance
  rw [Nat.factorization_def _ Nat.prime_two] at balance
  have special : 11 ∉ P := by simp [P]
  have terminalBound := width n hn repeated e6 e2 a2 a20 a28 seven thirteen es composite size factors
  have chainBound := depth n hn repeated e6 e2 a2 a20 a28 seven thirteen es composite size factors
  have small := count_non_sources primes special balance chainBound
  have half := (half_outside a2 e2 primes special balance).2
  have sub : (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1) ⊆ P := by
    intro p hp
    obtain ⟨mem, gt, _⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem⟩⟩
  exact (card_le_card sub).trans (half.trans (Nat.mul_le_mul_left 2
    (small.trans (Nat.mul_le_mul_right D terminalBound))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2
