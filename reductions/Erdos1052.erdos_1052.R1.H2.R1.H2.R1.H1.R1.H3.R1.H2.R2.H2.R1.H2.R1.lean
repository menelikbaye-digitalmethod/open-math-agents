import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1

-- Credit: @UlteriorAI

/-!
Write `a = v₂(n)`, `f = 274177` and `r = 67280421310721`. Both factors of the
sixth Fermat number occur to exponents divisible by eight. Choose the one, `q`,
with larger exponent in `n`, choosing `f` in a tie. At least seven copies of `q`
must be accounted for by `a` and the unitary factors outside `{2,f,r}` together.
If `a` supplies fewer than seven, either a third repeated prime supplies `q`,
or all missing copies occur in simple-prime successors in one class modulo `6*q`.

We use the unitary product identity of Subbarao and Warren, formalized by
@adammcarter, the primality certificate of @cole-dexter in the parent, and two
divisibility lemmas from @mattdorman's earlier reduction. The multiplicity
estimate uses Mathlib's lifting-the-exponent theorem and computations modulo
the squares of the two Fermat factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1 (prime_67280421310721)

private lemma dvd_pow_sub_one_iff {x d m : ℕ} (hx : 0 < x) :
    m ∣ x ^ d - 1 ↔ (x : ZMod m) ^ d = 1 := by
  have hpos : 1 ≤ x ^ d := Nat.one_le_pow d x hx
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

/-- An even exponent giving one modulo `q` but not modulo `q²` bounds
what any unitary factor of `x` can contribute at `q`. -/
private lemma valuation_bound {x q d e : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hx : 1 < x) (hd : 0 < d) (hd2 : 2 ∣ d) (he : e ≠ 0)
    (hmod : (x : ZMod q) ^ d = 1) (hsq : (x : ZMod (q ^ 2)) ^ d ≠ 1) :
    padicValNat q (x ^ e + 1) ≤ 1 + padicValNat q e := by
  let : Fact q.Prime := ⟨hq⟩
  have hxpos : 0 < x := by omega
  have hdvd := (dvd_pow_sub_one_iff hxpos).mpr hmod
  have hnot := mt (dvd_pow_sub_one_iff hxpos).mp hsq
  have hgt : 1 < x ^ d := one_lt_pow₀ hx hd.ne'
  have hexact : padicValNat q (x ^ d - 1) = 1 := by
    have hlo := one_le_padicValNat_of_dvd (by omega : x ^ d - 1 ≠ 0) hdvd
    have hhi := mt (padicValNat_dvd_iff_le (p := q) (by omega : x ^ d - 1 ≠ 0)).mpr hnot
    omega
  have hcop : ¬ q ∣ x ^ d := by
    intro hit
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    rw [Nat.cast_pow, hmod] at hz
    exact one_ne_zero hz
  have lite := padicValNat.pow_sub_pow (x := x ^ d) (y := 1) hodd hgt hdvd hcop he
  simp only [one_pow, hexact] at lite
  have first : x ^ e + 1 ∣ (x ^ e) ^ 2 - 1 := by
    exact ⟨x ^ e - 1, by simpa using Nat.pow_two_sub_pow_two (x ^ e) 1⟩
  have divides := first.trans (Nat.pow_sub_one_dvd_pow_sub_one (x ^ e) hd2)
  have sw : (x ^ e) ^ d = (x ^ d) ^ e := by rw [← pow_mul, Nat.mul_comm e d, pow_mul]
  rw [sw] at divides
  have hnz : (x ^ d) ^ e - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hgt he)
  have hle := (Nat.factorization_le_iff_dvd (by positivity : x ^ e + 1 ≠ 0) hnz).mpr divides q
  simpa only [Nat.factorization_def _ hq, lite] using hle

/-- At exponents at least eight divisible by eight, the contribution from the
other Fermat factor falls short of that exponent by at least eight. -/
private lemma cross_deficit {q x e : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (he8 : 8 ≤ e) (h8e : 8 ∣ e) (hmiss : ¬ q ∣ x ^ 8 + 1)
    (hbound : padicValNat q (x ^ e + 1) ≤ 1 + padicValNat q e) :
    padicValNat q (x ^ e + 1) + 8 ≤ e := by
  by_cases h : e = 8
  · subst e
    rw [padicValNat.eq_zero_of_not_dvd hmiss]
  · have he16 : 16 ≤ e := by omega
    have hmul := Nat.mul_le_pow hq.ne_one (padicValNat q e)
    have hp : q ^ padicValNat q e ≤ e := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h3 := Nat.mul_le_mul_right (padicValNat q e) hq3
    omega

private lemma prime_balance {n q b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hb : b.Prime) (hq2 : q ≠ 2) (hb2 : b ≠ 2) (hqb : q ≠ b)
    (h2n : 2 ∣ n) (hqn : q ∣ n) (hbn : b ∣ n) :
    n.factorization q = padicValNat q (2 ^ padicValNat 2 n + 1) +
      padicValNat q (b ^ n.factorization b + 1) +
      padicValNat q (∏ p ∈ n.primeFactors \ {2, q, b}, (1 + p ^ n.factorization p)) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  have hsub : ({2, q, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hb, hbn, hn.2.ne'⟩
  have bal := (Finset.prod_sdiff (f := fun p : ℕ => 1 + p ^ n.factorization p) hsub).trans
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  simp only [Finset.prod_insert (show 2 ∉ ({q, b} : Finset ℕ) by simp [Ne.symm hq2, Ne.symm hb2]),
    Finset.prod_pair hqb] at bal
  have eqv := congrArg (padicValNat q) bal
  have hz : padicValNat q 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have hself : padicValNat q (1 + q ^ n.factorization q) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
    have hqd := dvd_pow_self q hpos.ne'
    exact fun h => hq.not_dvd_one ((Nat.dvd_add_iff_left hqd).mpr h)
  have hprod : (∏ p ∈ n.primeFactors \ {2, q, b}, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rw [padicValNat.mul hprod (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by decide) hn.2.ne',
    hz, hself, Nat.factorization_def _ Nat.prime_two] at eqv
  rw [Nat.factorization_def _ hq]
  rw [Nat.add_comm (2 ^ _), Nat.add_comm (b ^ _)]
  omega

/-- The binary component contributes exactly one copy in addition to those in `a`. -/
private lemma binary_exact {q a : ℕ} (hq : q.Prime) (ho : Odd q) (h64 : 64 < q)
    (hd : q ∣ 2 ^ 64 + 1) (hs : ¬ q ^ 2 ∣ 2 ^ 64 + 1) (ha : a % 128 = 64) :
    padicValNat q (2 ^ a + 1) = 1 + padicValNat q a := by
  let : Fact q.Prime := ⟨hq⟩
  let k := 2 * (a / 128) + 1
  have ha' : a = 64 * k := by dsimp [k]; omega
  have hk : Odd k := ⟨a / 128, rfl⟩
  have hx : ¬ q ∣ 2 ^ 64 := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  have hv := padicValNat.pow_add_pow (x := 2 ^ 64) (y := 1) ho hd hx hk
  have hv1 : padicValNat q (2 ^ 64 + 1) = 1 := by
    have l := one_le_padicValNat_of_dvd (by decide : (2 : ℕ) ^ 64 + 1 ≠ 0) hd
    have u := mt (padicValNat_dvd_iff_le (p := q) (by decide : (2 : ℕ) ^ 64 + 1 ≠ 0)).mpr hs
    omega
  have z : padicValNat q 64 = 0 := padicValNat.eq_zero_of_not_dvd (fun d => (not_le.mpr h64) (Nat.le_of_dvd (by decide) d))
  rw [ha', padicValNat.mul (by decide) hk.pos.ne', z, zero_add, pow_mul]
  simpa only [one_pow, hv1] using hv

private lemma seven_copies {n q b d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hb : b.Prime) (ho : Odd q) (hq64 : 64 < q) (hb2 : b ≠ 2) (hqb : q ≠ b)
    (hd : 0 < d) (hd2 : 2 ∣ d) (hmod : (b : ZMod q) ^ d = 1) (hsq : (b : ZMod (q ^ 2)) ^ d ≠ 1)
    (hm8 : ¬ q ∣ b ^ 8 + 1) (hbin : q ∣ 2 ^ 64 + 1) (hbin2 : ¬ q ^ 2 ∣ 2 ^ 64 + 1)
    (ha : padicValNat 2 n % 128 = 64) (hqn : q ∣ n) (hbn : b ∣ n)
    (he8 : 8 ≤ n.factorization b) (hd8 : 8 ∣ n.factorization b)
    (hle : n.factorization b ≤ n.factorization q) :
    q ^ (7 - padicValNat q (padicValNat 2 n)) ∣
      ∏ p ∈ n.primeFactors \ {2, q, b}, (1 + p ^ n.factorization p) := by
  let : Fact q.Prime := ⟨hq⟩
  have hbgt := hb.one_lt
  have hv := valuation_bound hq ho hbgt hd hd2 (by omega : n.factorization b ≠ 0) hmod hsq
  have hc := cross_deficit hq (by omega) he8 hd8 hm8 hv
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have bal := prime_balance hn hq hb (by omega) hb2 hqb h2n hqn hbn
  rw [binary_exact hq ho hq64 hbin hbin2 ha] at bal
  apply (padicValNat_dvd_iff_le (p := q) (Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity))).mpr
  omega

private lemma residual_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128 = 64) (hf : 274177 ∣ n) (hr : 67280421310721 ∣ n)
    (hf8 : 8 ∣ n.factorization 274177) (hr8 : 8 ∣ n.factorization 67280421310721) :
    let q : ℕ := if n.factorization 67280421310721 ≤ n.factorization 274177 then 274177 else 67280421310721
    q ^ (7 - padicValNat q (padicValNat 2 n)) ∣
      ∏ p ∈ n.primeFactors \ {2, 274177, 67280421310721}, (1 + p ^ n.factorization p) := by
  have pf : Nat.Prime 274177 := by norm_num
  have pr := prime_67280421310721
  have ef := pf.factorization_pos_of_dvd hn.2.ne' hf
  have er := pr.factorization_pos_of_dvd hn.2.ne' hr
  dsimp only
  split
  next h =>
    refine seven_copies (d := 274176) hn pf pr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ ?_ (by decide) (by decide) (by decide) ha hf hr (by omega) hr8 h
    · reduce_mod_char
    · reduce_mod_char
      decide
  next h =>
    rw [show ({2, 274177, 67280421310721} : Finset ℕ) = {2, 67280421310721, 274177} from by decide]
    refine seven_copies (d := 67280421310720) hn pr pf (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_ ?_ (by decide) (by decide) (by decide) ha hr hf (by omega) hf8 (by omega)
    · reduce_mod_char
    · reduce_mod_char
      decide

private lemma deep_layer {q n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 128 = 64)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdeep : q ^ 7 ∣ padicValNat 2 n) :
    2 ^ (64 * q ^ 7) + 1 ∣ n := by
  let a := padicValNat 2 n
  let k := 2 * (a / 128) + 1
  have hk : Odd k := ⟨a / 128, rfl⟩
  have ha' : padicValNat 2 n = 64 * k := by dsimp [k, a]; omega
  have hcop : (q ^ 7).Coprime 64 := by
    have h := Nat.Coprime.pow 7 6 (hq.coprime_iff_not_dvd.mpr (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d)))
    exact h
  rw [ha'] at hdeep
  obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left hdeep
  have oddj : Odd j := (Nat.odd_mul.mp (hj ▸ hk)).2
  have e : padicValNat 2 n = (64 * q ^ 7) * j := by rw [ha', hj, Nat.mul_assoc]
  have dl : 2 ^ (64 * q ^ 7) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [e, pow_mul 2 (64 * q ^ 7) j]
    simpa only [one_pow] using oddj.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (64 * q ^ 7)) 1
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2.odd_dvd_of_dvd_two_pow_add_one
    hn (dvd_of_one_le_padicValNat (by omega)) _ dl
  have heven : Even ((2 : ℕ) ^ (64 * q ^ 7)) := even_two.pow_of_ne_zero (Nat.mul_ne_zero (by decide) (pow_ne_zero _ hq.ne_zero))
  exact Nat.coprime_two_right.mpr heven.add_one

/-- If every repeated prime in `T` misses `q`, all of its multiplicity comes
from simple primes with successor divisible by `q`. -/
private lemma simple_suppliers {n q k : ℕ} {T : Finset ℕ} (hq : q.Prime) (hT : T ⊆ n.primeFactors)
    (hmiss : ¬ ∃ p ∈ T, 2 ≤ n.factorization p ∧ q ∣ 1 + p ^ n.factorization p)
    (hres : ∀ p ∈ T, n.factorization p = 1 → q ∣ p + 1 → (p + 1) / q % 6 = (if q % 6 = 1 then 2 else 4))
    (hd : q ^ k ∣ ∏ p ∈ T, (1 + p ^ n.factorization p)) :
    q ^ k ∣ ∏ p ∈ T.filter (fun p => n.factorization p = 1 ∧ q ∣ p + 1 ∧
      (p + 1) / q % 6 = (if q % 6 = 1 then 2 else 4)), (p + 1) := by
  classical
  have ef := (hq.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.mpr (fun p (_ : p ∈ T) => by positivity))).mp hd
  apply (hq.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity))).mpr
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity)] at ef ⊢
  rw [Finset.sum_filter]
  refine ef.trans_eq (Finset.sum_congr rfl ?_)
  intro p hp
  by_cases h : n.factorization p = 1 ∧ q ∣ p + 1 ∧ (p + 1) / q % 6 = (if q % 6 = 1 then 2 else 4)
  · rw [if_pos h, h.1, pow_one, Nat.add_comm]
  · rw [if_neg h]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hit
    by_cases hs : n.factorization p = 1
    · have hdvd : q ∣ p + 1 := by simpa [hs, Nat.add_comm] using hit
      exact h ⟨hs, hdvd, hres p hp hs hdvd⟩
    · obtain ⟨prime, divides, nz⟩ := Nat.mem_primeFactors.mp (hT hp)
      have pos := prime.factorization_pos_of_dvd nz divides
      exact hmiss ⟨p, hp, by omega, hit⟩

private lemma simple_quotient {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hpn : p ∣ n) (he : n.factorization p = 1) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n) (hs3 : ¬ 3 ^ 2 ∣ n)
    (hq : 7 < q) (hq6 : q % 6 = 1 ∨ q % 6 = 5) (hd : q ∣ p + 1) :
    (p + 1) / q % 6 = (if q % 6 = 1 then 2 else 4) := by
  have hbig := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  have h5e := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.simple_fact
    hn.2.ne' (by norm_num : Nat.Prime 5) h5 hs5
  have hnot : ¬ 3 ∣ p + 1 := by
    intro d
    have h9 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.two_sources hn
      (by norm_num : Nat.Prime 5) hp (by omega) h5 hpn (c := 3) (by rw [h5e]; decide) (by simpa only [he, pow_one] using d)
    exact hs3 ((by decide : Nat.Coprime (3 * 3) 2).dvd_of_dvd_mul_left h9)
  have h3 : ¬ 3 ∣ p := fun d => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d)
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hp6 : p % 6 = 1 := by
    have evenTest := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans ho
    have r3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
    have m0 : (p % 6) % 3 ≠ 0 := by rw [r3]; exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have m1 : ((p % 6) % 3 + 1) % 3 ≠ 0 := by
      rw [r3]
      intro h
      apply hnot (Nat.dvd_of_mod_eq_zero ?_)
      rw [Nat.add_mod]
      exact h
    have bound := Nat.mod_lt p (by decide : 0 < 6)
    have residues : ∀ j : Fin 6, (j : ℕ) % 2 = 1 → (j : ℕ) % 3 ≠ 0 →
        ((j : ℕ) % 3 + 1) % 3 ≠ 0 → (j : ℕ) = 1 := by decide
    exact residues ⟨p % 6, bound⟩ evenTest m0 m1
  have hm := congrArg (fun t : ℕ => t % 6) (Nat.div_mul_cancel hd)
  change ((p + 1) / q * q) % 6 = (p + 1) % 6 at hm
  rw [Nat.mul_mod, Nat.add_mod, hp6] at hm
  rcases hq6 with h | h
  · rw [if_pos h]
    rw [h] at hm
    omega
  · rw [if_neg (by omega : q % 6 ≠ 1)]
    rw [h] at hm
    omega

private lemma donor_exponent {q p e : ℕ} (hq : q.Prime) (hq2 : 2 < q) (he : 0 < e)
    (hm : q - 1 = 256 * ((q - 1) / 256)) (ho : Odd ((q - 1) / 256))
    (hit : q ∣ 1 + p ^ e) : ¬ 256 ∣ e := by
  let : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at h
  have hneg : (p : ZMod q) ^ e = -1 := by linear_combination h
  have nz : (p : ZMod q) ≠ 0 := by
    intro z
    rw [z, zero_pow he.ne', add_zero] at h
    exact one_ne_zero h
  have hfer := ZMod.pow_card_sub_one_eq_one nz
  intro ⟨k, hk⟩
  have win : ((p : ZMod q) ^ e) ^ ((q - 1) / 256) = 1 := by
    rw [hk, ← pow_mul, mul_right_comm, ← hm, pow_mul, hfer, one_pow]
  rw [hneg, ho.neg_one_pow] at win
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2.neg_one_ne_one hq2 win

/-- The binary exponent itself supplies seven copies of the selected prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 128 = 64 →
    274177 ∣ n → 67280421310721 ∣ n →
    (∀ z ∈ S, 2626 ≤ z) →
    8 ∣ n.factorization 67280421310721 → 67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    ¬ 137089 ^ 2 ∣ n →
    8 ∣ n.factorization 274177 → 274177 ^ 8 ∣ n →
    n.factorization 274177 % 32 ≠ 16 → n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    let a := padicValNat 2 n
    let e := n.factorization
    let q : ℕ := if e 67280421310721 ≤ e 274177 then 274177 else 67280421310721
    (q ^ 7 ∣ a ∧ q ^ 8 ∣ 2 ^ a + 1 ∧ 2 ^ (64 * q ^ 7) + 1 ∣ n) → a ≤ A

/-- A third repeated odd prime contributes to the missing power. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 128 = 64 →
    274177 ∣ n → 67280421310721 ∣ n →
    (∀ z ∈ S, 2626 ≤ z) →
    8 ∣ n.factorization 67280421310721 → 67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    ¬ 137089 ^ 2 ∣ n →
    8 ∣ n.factorization 274177 → 274177 ^ 8 ∣ n →
    n.factorization 274177 % 32 ≠ 16 → n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    let a := padicValNat 2 n
    let e := n.factorization
    let q : ℕ := if e 67280421310721 ≤ e 274177 then 274177 else 67280421310721
    let T := n.primeFactors \ {2, 274177, 67280421310721}
    ¬ q ^ 7 ∣ a → q ^ (7 - padicValNat q a) ∣ ∏ p ∈ T, (1 + p ^ e p) →
    (∃ p ∈ T, 2 ≤ e p ∧ ¬ 256 ∣ e p ∧ q ∣ 1 + p ^ e p) → a ≤ A

/-- All missing copies come from simple primes in a single residue class modulo `6*q`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 128 = 64 →
    274177 ∣ n → 67280421310721 ∣ n →
    (∀ z ∈ S, 2626 ≤ z) →
    8 ∣ n.factorization 67280421310721 → 67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    ¬ 137089 ^ 2 ∣ n →
    8 ∣ n.factorization 274177 → 274177 ^ 8 ∣ n →
    n.factorization 274177 % 32 ≠ 16 → n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    let a := padicValNat 2 n
    let e := n.factorization
    let q : ℕ := if e 67280421310721 ≤ e 274177 then 274177 else 67280421310721
    let T := n.primeFactors \ {2, 274177, 67280421310721}
    ¬ q ^ 7 ∣ a → (∀ p ∈ T, 2 ≤ e p → ¬ q ∣ 1 + p ^ e p) →
    q ^ (7 - padicValNat q a) ∣ ∏ p ∈ T.filter (fun p => e p = 1 ∧ q ∣ p + 1 ∧
      (p + 1) / q % 6 = (if q % 6 = 1 then 2 else 4)), (p + 1) → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 h3967 h48 hthick
    hc2 hc44 ha hf hr hfloor hr8 hrpow hr32 hr128 h137 hf8 hfpow hf32 hf64 hf128
  let a := padicValNat 2 n
  let q : ℕ := if n.factorization 67280421310721 ≤ n.factorization 274177 then 274177 else 67280421310721
  let T := n.primeFactors \ {2, 274177, 67280421310721}
  have hq : q = 274177 ∨ q = 67280421310721 := by dsimp [q]; split <;> simp
  have prime : q.Prime := by
    rcases hq with h | h <;> rw [h]
    · norm_num
    · exact prime_67280421310721
  have arith : 64 < q ∧ Odd q ∧ q ∣ 2 ^ 64 + 1 ∧ ¬ q ^ 2 ∣ 2 ^ 64 + 1 ∧
      (q % 6 = 1 ∨ q % 6 = 5) ∧ q - 1 = 256 * ((q - 1) / 256) ∧ Odd ((q - 1) / 256) := by
    rcases hq with h | h <;> rw [h] <;> decide
  obtain ⟨hq64, ho, hb, hb2, hc, hm, hom⟩ := arith
  have ha0 : a ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 48) h48).ne'
  have hq7 : 7 < q := lt_trans (by decide : 7 < 64) hq64
  have hq2 : 2 < q := lt_trans (by decide : 2 < 7) hq7
  by_cases deep : q ^ 7 ∣ a
  · let : Fact q.Prime := ⟨prime⟩
    have v := (padicValNat_dvd_iff_le (p := q) ha0).mp deep
    have v2 : padicValNat q (2 ^ a + 1) = 1 + padicValNat q a := binary_exact prime ho hq64 hb hb2 ha
    have pow8 : q ^ 8 ∣ 2 ^ a + 1 := by
      apply (padicValNat_dvd_iff_le (by positivity)).mpr
      rw [v2]
      exact Nat.add_le_add_left v 1
    have layer := deep_layer hn ha prime hq2.ne' deep
    exact (hA n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 h3967 h48 hthick
      hc2 hc44 ha hf hr hfloor hr8 hrpow hr32 hr128 h137 hf8 hfpow hf32 hf64 hf128 ⟨deep, pow8, layer⟩).trans (le_max_left _ _)
  · have hd : q ^ (7 - padicValNat q a) ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) :=
      residual_factor hn ha hf hr hf8 hr8
    by_cases repeated : ∃ p ∈ T, 2 ≤ n.factorization p ∧ q ∣ 1 + p ^ n.factorization p
    · obtain ⟨p, hp, he, hit⟩ := repeated
      have hu := donor_exponent prime hq2 (lt_of_lt_of_le (by decide : 0 < 2) he) hm hom hit
      exact (hB n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 h3967 h48 hthick
        hc2 hc44 ha hf hr hfloor hr8 hrpow hr32 hr128 h137 hf8 hfpow hf32 hf64 hf128 deep hd
        ⟨p, hp, he, hu, hit⟩).trans ((le_max_left B C).trans (le_max_right A _))
    · have hT : T ⊆ n.primeFactors := Finset.sdiff_subset
      have small {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) (hp : p < 2626) : ¬ p ^ 2 ∣ n :=
        fun hit => (not_le.mpr hp) (hfloor p ((hS p).mpr ⟨pp, hp2, hit⟩))
      have no5 := small (by norm_num : Nat.Prime 5) (by decide) (by decide)
      have no3 := small Nat.prime_three (by decide) (by decide)
      have quotient (p : ℕ) (hp : p ∈ T) (he : n.factorization p = 1) (hit : q ∣ p + 1) :=
        simple_quotient hn (Nat.prime_of_mem_primeFactors (hT hp)) (Nat.dvd_of_mem_primeFactors (hT hp))
          he h5 no5 no3 hq7 hc hit
      have force := simple_suppliers prime hT repeated quotient hd
      exact (hC n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 h3967 h48 hthick
        hc2 hc44 ha hf hr hfloor hr8 hrpow hr32 hr128 h137 hf8 hfpow hf32 hf64 hf128 deep
        (fun p hp he hit => repeated ⟨p, hp, he, hit⟩) force).trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H2_R1
