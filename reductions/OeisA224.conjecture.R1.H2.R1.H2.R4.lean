import OMAReductions.R_OeisA224_conjecture_R1_H2_R1
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Residue restrictions for odd inputs with at least three prime factors

The count modulo a divisor of p² − 1 is linear in the half exponent.
This proves a two-prime obstruction, a divisibility condition using
each count modulo 8, and a condition on exponents above a multiple of 3.

The prime-power recurrence below is from the merged reduction
OeisA224.conjecture.R1.H2.R1.H2.R2. It is included here because the
checker permits only the target's parent module and Mathlib imports.
Credit for the recurrence goes to @HudZah and the authors of that reduction.
The multiplicativity lemma is reused from the required parent import.
-/

open OeisA224
open scoped BigOperators

namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R4

private theorem count_step (p e : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    a (p^(e+2)) = a (p^e) + (p^(e+1)*(p-1))/2 := by
  classical
  let residues (n : ℕ) : Finset ℕ :=
    (Finset.range n).image (fun k => k^2 % n)

  have mem_res {n r : ℕ} (hn : 0 < n) :
      r ∈ residues n ↔ ∃ k : ℕ, k^2 % n = r := by
    constructor
    · intro hr
      obtain ⟨k, _, h⟩ := Finset.mem_image.mp hr
      exact ⟨k, h⟩
    · rintro ⟨k, rfl⟩
      exact Finset.mem_image.mpr ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), (Nat.pow_mod ..).symm⟩

  let unitSq (n : ℕ) [NeZero n] : Finset ℕ := by
    classical
    exact Finset.univ.image (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
      (u.val.val).val)

  have mem_unitSq {n x : ℕ} [NeZero n] :
      x ∈ unitSq n ↔ ∃ u : (ZMod n)ˣ, ((u : ZMod n)^2).val = x := by
    classical
    constructor
    · intro hx
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv⟩ := u.property
      exact ⟨v, by simpa [← hv] using hu⟩
    · rintro ⟨u, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨u ^ 2, u, rfl⟩, Finset.mem_univ _, rfl⟩

  have unitSq_card (n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] (hn : 2 < n) :
      (unitSq n).card = n.totient / 2 := by
    classical
    unfold unitSq
    have hi : Function.Injective (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
        u.val.val.val) := fun _ _ h => Subtype.ext (Units.ext (ZMod.val_injective n h))
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.gcd_eq_right (even_iff_two_dvd.mp (Nat.totient_even hn))]

  let N := p^(e+2)
  have hp0 := hp.pos
  have hn0 : 0 < N := pow_pos hp0 _
  have : NeZero N := ⟨hn0.ne'⟩
  have : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hne (e+2)
  have fact (u : ℕ) : (p*u)^2 % N = p^2 * (u^2 % p^e) := by
    rw [show N = p^2*p^e by dsimp [N]; ring, mul_pow, Nat.mul_mod_mul_left]
  let M := (residues (p^e)).image (fun t => p^2*t)
  have split : residues N = M ∪ unitSq N := by
    ext r
    constructor
    · intro hr
      obtain ⟨k, rfl⟩ := (mem_res hn0).mp hr
      by_cases hpk : p ∣ k
      · obtain ⟨u, rfl⟩ := hpk
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u^2 % p^e, (mem_res (pow_pos hp0 _)).mpr ⟨u, rfl⟩, (fact u).symm⟩)
      · have hu : IsUnit (k : ZMod N) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hpk
        apply Finset.mem_union_right
        apply mem_unitSq.mpr
        exact ⟨hu.unit, by rw [IsUnit.unit_spec, ← Nat.cast_pow, ZMod.val_natCast]⟩
    · intro hr
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨u, rfl⟩ := (mem_res (pow_pos hp0 _)).mp ht
        exact (mem_res hn0).mpr ⟨p*u, fact u⟩
      · obtain ⟨u, rfl⟩ := mem_unitSq.mp hr
        exact (mem_res hn0).mpr ⟨u.val.val, by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
  have disj : Disjoint M (unitSq N) := by
    apply Finset.disjoint_left.mpr
    rintro r hr hunit
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨u, hu⟩ := mem_unitSq.mp hunit
    have hU : IsUnit (((p^2*t : ℕ) : ZMod N)) := by
      rw [← hu, ZMod.natCast_zmod_val]
      exact u.isUnit.pow 2
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (show 0 < e+2 by omega)).mp hU
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have high : 2 < N := lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hne))
    (Nat.le_pow (by omega : 0 < e+2))
  have hcnt : (unitSq N).card = _ := unitSq_card N high
  have hcard : (residues (p^e)).card = a (p^e) := by rw [a, if_neg (pow_ne_zero _ hp.ne_zero)]
  change a N = _
  rw [a, if_neg hn0.ne']
  change (residues N).card = _
  rw [split, Finset.card_union_of_disjoint disj, hcnt]
  dsimp only [M]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2) h), hcard]
  dsimp only [N]
  rw [Nat.totient_prime_pow_succ hp]

lemma countRecurrence {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    a (p ^ (e + 2)) = a (p ^ e) + p ^ (e + 1) * (p / 2) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at ho
  rw [count_step p e hp hp2]
  have half : p - 1 = 2 * (p / 2) := by
    have := Nat.odd_iff.mp ho
    omega
  congr 1
  calc
    p ^ (e + 1) * (p - 1) / 2 = (p ^ (e + 1) * (p / 2)) * 2 / 2 := by
      rw [half]
      ring
    _ = _ := by simp

lemma countPrime {p : ℕ} (hp : p.Prime) (ho : Odd p) : a p = p / 2 + 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at ho
  have h := OMA.R_OeisA224_conjecture_R1.card_squares_prime p hp hp2
  have := Nat.odd_iff.mp ho
  omega

lemma countEvenMod {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hsq : (p : ZMod m)^2 = 1)
    (j : ℕ) : (a (p ^ (2*j)) : ZMod m) = 1 + (j : ZMod m) * p * (p / 2 : ℕ) := by
  induction j with
  | zero => simp [a_1]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2*j + 2 by omega, countRecurrence hp ho, Nat.cast_add, ih,
      Nat.cast_mul, Nat.cast_pow, pow_succ, pow_mul, hsq, one_pow, one_mul]
    push_cast
    ring

lemma countOddMod {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hsq : (p : ZMod m)^2 = 1)
    (j : ℕ) : (a (p ^ (2*j+1)) : ZMod m) = 1 + ((j + 1 : ℕ) : ZMod m) * (p / 2 : ℕ) := by
  induction j with
  | zero => simp [countPrime hp ho, add_comm]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2*j + 1) + 2 by omega, countRecurrence hp ho, Nat.cast_add, ih,
      Nat.cast_mul, Nat.cast_pow, show 2*j+1+1 = 2*(j+1) by omega, pow_mul, hsq, one_pow, one_mul]
    push_cast
    ring

lemma countFactorization {n : ℕ} (hn : n ≠ 0) :
    a n = ∏ p ∈ n.primeFactors, a (p ^ n.factorization p) := by
  exact Nat.multiplicative_factorization a (fun x y hc => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp_all [a_0, a_1]
    rcases eq_or_ne y 0 with rfl | hy
    · simp_all [a_0, a_1]
    exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime
      (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc) a_1 hn

lemma countZeroOfPair {p q e : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hq : q.Prime) (hqo : Odd q) (hqneg : (q : ZMod p) = -1)
    (hbad : (Even e ∧ (e : ZMod p) = -2) ∨ (Odd e ∧ (e : ZMod p) = 1)) :
    (a (q ^ e) : ZMod p) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hz
    have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    rw [h] at hpo
    norm_num at hpo
  have half : 2 * (q / 2) + 1 = q := by
    have h := Nat.odd_iff.mp hqo
    omega
  have halfCast := congrArg (fun k : ℕ => (k : ZMod p)) half
  push_cast at halfCast
  have halfNeg : ((q / 2 : ℕ) : ZMod p) = -1 := by
    apply mul_left_cancel₀ htwo
    linear_combination halfCast + hqneg
  have square : (q : ZMod p)^2 = 1 := by
    rw [hqneg]
    ring
  rcases hbad with ⟨⟨j, hj⟩, ht⟩ | ⟨⟨j, hj⟩, ht⟩
  · have he : e = 2*j := by omega
    rw [he] at ht ⊢
    push_cast at ht
    have hjNeg : (j : ZMod p) = -1 := by
      apply mul_left_cancel₀ htwo
      linear_combination ht
    rw [countEvenMod hq hqo square, hqneg, halfNeg, hjNeg]
    ring
  · have he : e = 2*j+1 := by omega
    rw [he] at ht ⊢
    push_cast at ht
    have hjZero : (j : ZMod p) = 0 := by
      apply mul_left_cancel₀ htwo
      linear_combination ht
    rw [countOddMod hq hqo square, halfNeg]
    push_cast
    rw [hjZero]
    ring

lemma excludesDivisor {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hpa : p ∣ a n * (a n - 1)) :
    ¬ n^2 ≡ 1 [MOD a n * (a n - 1)] := by
  intro h
  have hm := h.of_dvd hpa
  change n^2 % p = 1 % p at hm
  rw [Nat.mod_eq_zero_of_dvd (hpn.trans (dvd_pow_self n (by decide : 2 ≠ 0))),
    Nat.mod_eq_of_lt hp.one_lt] at hm
  contradiction

lemma pairSieve {n p q : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hqneg : (q : ZMod p) = -1)
    (hbad : let e := n.factorization q
      (Even e ∧ (e : ZMod p) = -2) ∨ (Odd e ∧ (e : ZMod p) = 1)) :
    ¬ n^2 ≡ 1 [MOD a n * (a n - 1)] := by
  have hn : n ≠ 0 := by
    intro h
    rw [h] at ho
    norm_num at ho
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hqn := Nat.dvd_of_mem_primeFactors hq
  have hd : p ∣ a (q^n.factorization q) :=
    (ZMod.natCast_eq_zero_iff _ _).mp
      (countZeroOfPair (Nat.prime_of_mem_primeFactors hp) (ho.of_dvd_nat hpn)
        (Nat.prime_of_mem_primeFactors hq) (ho.of_dvd_nat hqn) hqneg hbad)
  have hqa : a (q^n.factorization q) ∣ a n := by
    rw [countFactorization hn]
    exact Finset.dvd_prod_of_mem _ hq
  exact excludesDivisor (Nat.prime_of_mem_primeFactors hp) hpn
    (hd.trans (hqa.trans (dvd_mul_right _ _)))

lemma residueThree {n : ℕ} (h3 : 3 ∣ n)
    (ht : n^2 ≡ 1 [MOD a n * (a n - 1)]) : a n % 3 = 2 := by
  by_contra hr
  have hz : a n % 3 = 0 ∨ a n % 3 = 1 := by
    have hsmall := Nat.mod_lt (a n) (by decide : 0 < 3)
    omega
  have hdiv : 3 ∣ a n * (a n - 1) := by
    rcases hz with hzero | hone
    · exact (Nat.dvd_of_mod_eq_zero hzero).trans (dvd_mul_right _ _)
    · exact (show 3 ∣ a n - 1 by omega).trans (dvd_mul_left _ _)
  exact excludesDivisor (by decide) h3 hdiv ht

lemma countFromSquare {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hsq : (p : ZMod m)^2 = 1)
    (e : ℕ) : (a (p^e) : ZMod m) =
      if e % 2 = 0 then 1 + (e/2 : ℕ) * (p : ZMod m) * (p/2 : ℕ)
      else 1 + ((e/2+1 : ℕ) : ZMod m) * (p/2 : ℕ) := by
  split
  · rename_i he
    have h : 2*(e/2) = e := by omega
    simpa only [h] using countEvenMod hp ho hsq (e/2)
  · rename_i he
    have h : 2*(e/2)+1 = e := by omega
    simpa only [h] using countOddMod hp ho hsq (e/2)

lemma oddSquareModEight {p : ℕ} (ho : Odd p) : (p : ZMod 8)^2 = 1 := by
  have test : ∀ r : Fin 8, r.val % 2 = 1 → (r.val : ZMod 8)^2 = 1 := by decide
  have h := Nat.odd_iff.mp ho
  rw [← ZMod.natCast_mod p 8]
  apply test ⟨p % 8, Nat.mod_lt _ (by decide)⟩
  change (p%8)%2 = 1
  omega

lemma truncatedTwoDvd {n : ℕ} (ho : Odd n) :
    (∏ p ∈ n.primeFactors, Nat.gcd 8
      (if n.factorization p % 2 = 0 then 1 + (n.factorization p / 2)*p*(p/2)
       else 1 + (n.factorization p / 2 + 1)*(p/2))) ∣ a n := by
  have hn : n ≠ 0 := by
    intro h
    rw [h] at ho
    norm_num at ho
  rw [countFactorization hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  let e := n.factorization p
  let b := if e % 2 = 0 then 1 + (e/2)*p*(p/2) else 1 + (e/2+1)*(p/2)
  change Nat.gcd 8 b ∣ a (p^e)
  have hpo : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hc := countFromSquare (Nat.prime_of_mem_primeFactors hp) hpo (oddSquareModEight hpo) e
  have hm : a (p^e) ≡ b [MOD 8] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [hc]
    dsimp [b]
    split <;> push_cast <;> rfl
  exact Nat.modEq_zero_iff_dvd.mp
    ((hm.of_dvd (Nat.gcd_dvd_left 8 b)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right 8 b)))

lemma countThree : ∀ e : ℕ, (a (3^e) : ZMod 3) = if e%2 = 1 then -1 else 1 := by
  intro e
  induction e using Nat.twoStepInduction with
  | zero => simp [a_1]
  | one =>
    rw [pow_one, countPrime (by decide : Nat.Prime 3) (by decide : Odd 3)]
    decide
  | more e ih _ =>
    have emod : (e+2)%2 = 1 ↔ e%2 = 1 := by omega
    rw [countRecurrence (by decide : Nat.Prime 3) (by decide : Odd 3),
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih, if_congr emod rfl rfl]
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_pow (Nat.succ_ne_zero e)]
    simp

lemma countSignModThree {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (valid : p%3 = 2 → e%3 ≠ 1) :
    (a (p^e) : ZMod 3) =
      if (p = 3 ∧ e%2 = 1) ∨ (p%3 = 2 ∧ (e%6 = 2 ∨ e%6 = 3)) then -1 else 1 := by
  by_cases h3 : p = 3
  · subst p
    simpa using countThree e
  have hmod0 : p%3 ≠ 0 := by
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hcases : p%3 = 1 ∨ p%3 = 2 := by omega
  have ho2 := Nat.odd_iff.mp ho
  rcases hcases with h1 | h2
  · have hz : (p : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod p 3, h1]
      rfl
    have hs : (p : ZMod 3)^2 = 1 := by simp [hz]
    have hhalf : (p/2)%3 = 0 := by omega
    have hhalfZ : ((p/2 : ℕ) : ZMod 3) = 0 := by
      rw [← ZMod.natCast_mod (p/2) 3, hhalf, Nat.cast_zero]
    rw [countFromSquare hp ho hs e, hhalfZ]
    simp [h3, h1]
  · have hz : (p : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod p 3, h2]
      decide
    have hs : (p : ZMod 3)^2 = 1 := by rw [hz]; decide
    have hhalf : (p/2)%3 = 2 := by omega
    have hhalfZ : ((p/2 : ℕ) : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod (p/2) 3, hhalf]
      decide
    have test : ∀ r : Fin 6, r.val%3 ≠ 1 →
        (if r.val%2 = 0 then 1 + ((r.val/2 : ℕ) : ZMod 3) * (-1) * (-1)
         else 1 + ((r.val/2+1 : ℕ) : ZMod 3) * (-1)) =
          if r.val = 2 ∨ r.val = 3 then -1 else 1 := by decide
    have hparity : e%2 = (e%6)%2 := by omega
    have hexp : ((e/2 : ℕ) : ZMod 3) = (((e%6)/2 : ℕ) : ZMod 3) := by
      rw [← ZMod.natCast_mod (e/2) 3]
      congr 1
      omega
    have hexp' : ((e/2+1 : ℕ) : ZMod 3) = (((e%6)/2+1 : ℕ) : ZMod 3) := by
      rw [Nat.cast_add, Nat.cast_add, hexp]
    rw [countFromSquare hp ho hs e, hz, hhalfZ, hparity, hexp', hexp]
    simp only [h3, false_and, h2, true_and, false_or]
    apply test ⟨e%6, Nat.mod_lt _ (by decide)⟩
    change (e%6)%3 ≠ 1
    have hv := valid h2
    omega

lemma exponentSign {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n)
    (ht : n^2 ≡ 1 [MOD a n * (a n - 1)]) :
    Odd ((n.primeFactors.filter fun q => (q = 3 ∧ n.factorization q % 2 = 1) ∨
      (q % 3 = 2 ∧ (n.factorization q % 6 = 2 ∨ n.factorization q % 6 = 3))).card) := by
  classical
  have hn : n ≠ 0 := by
    intro h
    rw [h] at ho
    norm_num at ho
  let P (q : ℕ) : Prop := (q = 3 ∧ n.factorization q % 2 = 1) ∨
    (q % 3 = 2 ∧ (n.factorization q % 6 = 2 ∨ n.factorization q % 6 = 3))
  let S := n.primeFactors.filter P
  change Odd S.card
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hvalid (q : ℕ) (hq : q ∈ n.primeFactors) (hqm : q%3 = 2) :
      n.factorization q % 3 ≠ 1 := by
    intro heq
    have hqNeg : (q : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod q 3, hqm]
      decide
    have heZ : (n.factorization q : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod (n.factorization q) 3, heq]
      rfl
    apply pairSieve ho hp3 hq hqNeg _ ht
    rcases Nat.even_or_odd (n.factorization q) with he | he
    · exact Or.inl ⟨he, heZ.trans (by decide)⟩
    · exact Or.inr ⟨he, heZ⟩
  have hprod : (a n : ZMod 3) = (-1 : ZMod 3)^S.card := by
    rw [countFactorization hn, Nat.cast_prod]
    calc
      _ = ∏ q ∈ n.primeFactors, if P q then (-1 : ZMod 3) else 1 :=
        Finset.prod_congr rfl fun q hq =>
          countSignModThree (Nat.prime_of_mem_primeFactors hq)
            (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) (hvalid q hq)
      _ = ∏ q ∈ S, (-1 : ZMod 3) := (Finset.prod_filter _ _).symm
      _ = _ := Finset.prod_const _
  have hres : (a n : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod (a n) 3, residueThree h3 ht]
    rfl
  by_contra hbad
  rw [(Nat.not_odd_iff_even.mp hbad).neg_one_pow] at hprod
  exact (by decide : (2 : ZMod 3) ≠ 1) (hres.symm.trans hprod)


/-- Obstruction for surviving inputs coprime to three. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card → ¬ 3 ∣ n →
  (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ZMod p) = -1 →
    let e := n.factorization q
    ¬ ((Even e ∧ (e : ZMod p) = -2) ∨ (Odd e ∧ (e : ZMod p) = 1))) →
  (∏ p ∈ n.primeFactors, Nat.gcd 8
    (if n.factorization p % 2 = 0 then 1 + (n.factorization p / 2)*p*(p/2)
     else 1 + (n.factorization p / 2 + 1)*(p/2))) ∣ n^2-1 →
  a n ∣ n^2-1 → ¬ (a n - 1) ∣ n^2-1

/-- Multiples of three require an odd count of the indicated prime exponents. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card → 3 ∣ n →
  Odd ((n.primeFactors.filter fun q => (q = 3 ∧ n.factorization q % 2 = 1) ∨
    (q % 3 = 2 ∧ (n.factorization q % 6 = 2 ∨ n.factorization q % 6 = 3))).card) →
  (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ZMod p) = -1 →
    let e := n.factorization q
    ¬ ((Even e ∧ (e : ZMod p) = -2) ∨ (Odd e ∧ (e : ZMod p) = 1))) →
  (∏ p ∈ n.primeFactors, Nat.gcd 8
    (if n.factorization p % 2 = 0 then 1 + (n.factorization p / 2)*p*(p/2)
     else 1 + (n.factorization p / 2 + 1)*(p/2))) ∣ n^2-1 →
  a n ∣ n^2-1 → ¬ (a n - 1) ∣ n^2-1

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R1_H2_R1.H2 := by
  intro withoutThree withThree n ho hsupport ht
  have hpos : 0 < n := by
    have := Nat.odd_iff.mp ho
    omega
  have hdiv : a n * (a n - 1) ∣ n^2-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 n hpos)).mp ht.symm
  have hleft := (dvd_mul_right (a n) (a n - 1)).trans hdiv
  have hright := (dvd_mul_left (a n - 1) (a n)).trans hdiv
  have htally := (truncatedTwoDvd ho).trans hleft
  have hpair : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ZMod p) = -1 →
      let e := n.factorization q
      ¬ ((Even e ∧ (e : ZMod p) = -2) ∨ (Odd e ∧ (e : ZMod p) = 1)) := by
    intro p hp q hq hneg
    dsimp only
    intro hbad
    exact pairSieve ho hp hq hneg hbad ht
  by_cases h3 : 3 ∣ n
  · exact withThree n ho hsupport h3 (exponentSign ho h3 ht) hpair htally hleft hright
  · exact withoutThree n ho hsupport h3 hpair htally hleft hright

end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R4
