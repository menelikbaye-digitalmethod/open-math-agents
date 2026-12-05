import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality

/-!
# A finite search for an additional repeated odd prime of a unitary perfect number

Put `a = v₂(n)`. The three odd primes of `2^80+1` are repeated. When `25 ∣ a`,
three more repeated primes come from `2^400+1`; when `125 ∣ a`, two further ones
come from `2^2000+1`. Each has a forbidden prime in its successor if it is simple.
The known upper bound of twenty on the number of repeated primes and the lower
product bound force another, distinct repeated prime in a finite range. Only a
bound for each fixed choice of that extra prime is needed in the two hypotheses.

The binary lifting lemma is from @heavydawson, the cardinality argument from
the project's UnitaryThickKernel and MattGaiser's scaled-product bound, and
the prime 44479210368001 and its forbidden successor divisor from @bioshazard.
The Lucas verifier follows the FermatSuccessors reduction (it credits Menelik
Baye and @futurum-dev); factor candidates were checked against FactorDB.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2 (dvd_odd_mul_16 prime_65537 prime_414721)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 16000 in
private theorem prime6096383 : Nat.Prime 6096383 := by
  apply prime_of_cert 6096383 5 [2, 179, 17029] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime44479210368001 : Nat.Prime 44479210368001 := by
  apply prime_of_cert 44479210368001 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 19, 6096383] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime6096383
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime25367 : Nat.Prime 25367 := by
  apply prime_of_cert 25367 5 [2, 11, 1153] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime238703 : Nat.Prime 238703 := by
  apply prime_of_cert 238703 5 [2, 41, 41, 71] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime7638497 : Nat.Prime 7638497 := by
  apply prime_of_cert 7638497 3 [2, 2, 2, 2, 2, 238703] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime238703
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime3399426377632056001 : Nat.Prime 3399426377632056001 := by
  apply prime_of_cert 3399426377632056001 11 [2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 17, 43, 25367, 7638497] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime25367
    | exact prime7638497
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime10926241 : Nat.Prime 10926241 := by
  apply prime_of_cert 10926241 11 [2, 2, 2, 2, 2, 3, 5, 13, 17, 103] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime53993112525601 : Nat.Prime 53993112525601 := by
  apply prime_of_cert 53993112525601 11 [2, 2, 2, 2, 2, 3, 5, 5, 29, 71, 10926241] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime10926241
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime4850484222084371979240001 : Nat.Prime 4850484222084371979240001 := by
  apply prime_of_cert 4850484222084371979240001 19 [2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 11, 11, 23, 269, 53993112525601] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime53993112525601
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime63179 : Nat.Prime 63179 := by
  apply prime_of_cert 63179 2 [2, 31, 1019] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime16925275027 : Nat.Prime 16925275027 := by
  apply prime_of_cert 16925275027 2 [2, 3, 3, 3, 11, 11, 41, 63179] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime63179
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime130087663857523 : Nat.Prime 130087663857523 := by
  apply prime_of_cert 130087663857523 3 [2, 3, 3, 7, 61, 16925275027] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime16925275027
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime2931209 : Nat.Prime 2931209 := by
  apply prime_of_cert 2931209 3 [2, 2, 2, 7, 17, 3079] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime5862419 : Nat.Prime 5862419 := by
  apply prime_of_cert 5862419 2 [2, 2931209] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl <;> first
    | exact prime2931209
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime1293507577837 : Nat.Prime 1293507577837 := by
  apply prime_of_cert 1293507577837 2 [2, 2, 3, 3, 3, 3, 3, 227, 5862419] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime5862419
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime147459863873419 : Nat.Prime 147459863873419 := by
  apply prime_of_cert 147459863873419 2 [2, 3, 19, 1293507577837] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime1293507577837
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime45061 : Nat.Prime 45061 := by
  apply prime_of_cert 45061 2 [2, 2, 3, 5, 751] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime5242819 : Nat.Prime 5242819 := by
  apply prime_of_cert 5242819 2 [2, 3, 7, 43, 2903] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime583283098361758723 : Nat.Prime 583283098361758723 := by
  apply prime_of_cert 583283098361758723 2 [2, 3, 23, 17891, 45061, 5242819] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime45061
    | exact prime5242819
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime129541188208935646963818844716591986208974410651257601 : Nat.Prime 129541188208935646963818844716591986208974410651257601 := by
  apply prime_of_cert 129541188208935646963818844716591986208974410651257601 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 67, 130087663857523, 147459863873419, 583283098361758723] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime130087663857523
    | exact prime147459863873419
    | exact prime583283098361758723
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime94789 : Nat.Prime 94789 := by
  apply prime_of_cert 94789 2 [2, 2, 3, 3, 2633] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime10616368001 : Nat.Prime 10616368001 := by
  apply prime_of_cert 10616368001 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 7, 94789] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime94789
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime77892149 : Nat.Prime 77892149 := by
  apply prime_of_cert 77892149 2 [2, 2, 107, 127, 1433] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 16000 in
private theorem prime52499308427 : Nat.Prime 52499308427 := by
  apply prime_of_cert 52499308427 2 [2, 337, 77892149] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact prime77892149
    | norm_num

set_option maxRecDepth 16000 in
private theorem prime30659596121368001 : Nat.Prime 30659596121368001 := by
  apply prime_of_cert 30659596121368001 3 [2, 2, 2, 2, 2, 2, 5, 5, 5, 73, 52499308427] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime52499308427
    | norm_num

private theorem product_bounds (s : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h₁ := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h₂ := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

private theorem card_le_twenty (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! hc
  have hcard : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hsmall := (product_bounds S (fun z => 24 / (z : ℚ)) (by intros; positivity)).1
  have hlarge := (product_bounds S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hcompare : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hadm z hz
    have hpos : 0 < (z : ℚ) := by linarith
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hpos.le]
  have hsum : (∑ z ∈ S, 24 / (z : ℚ)) = (24 / 5) * ∑ z ∈ S, 5 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum] at hsmall
  have hb : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 12582 := by
    linarith [hsmall.trans (hcompare.trans hupper)]
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]

private theorem binary_repeat {n : ℕ} {S : Finset ℕ} (un : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (evenN : 2 ∣ n) {p q : ℕ} (pp : p.Prime) (po : p ≠ 2) (pc : p.Coprime 2)
    (seed : p ∣ 2^padicValNat 2 n + 1) (qc : q.Coprime 2) (shift : q ∣ p+1)
    (miss : ¬q ∣ n) : p ∈ S := by
  have block {r d : ℕ} (rm : r ∈ n.primeFactors) (dc : d.Coprime 2)
      (dv : d ∣ 1+r^n.factorization r) : d ∣ n := by
    have hit := dv.trans (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) rm)
    rw [prod_eq_two_mul un] at hit
    exact dc.dvd_of_dvd_mul_left hit
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenN,un.2.ne'⟩
  have pn : p ∣ n := block two pc (by simpa only [Nat.factorization_def n Nat.prime_two,add_comm] using seed)
  apply (support p).mpr; refine ⟨pp,po,?_⟩
  by_contra noSquare
  have lo := pp.factorization_pos_of_dvd un.2.ne' pn
  have hi := mt (pp.pow_dvd_iff_le_factorization un.2.ne').mpr noSquare
  have one : n.factorization p = 1 := by omega
  exact miss (block (Nat.mem_primeFactors.mpr ⟨pp,pn,un.2.ne'⟩) qc (by simpa only [one,pow_one,add_comm] using shift))

private theorem extra_prime {S D : Finset ℕ} {K B : ℕ} (inc : D ⊆ S)
    (slots : (S \ D).card ≤ K) (pos : 0 < B)
    (thick : 2501/2500 < ∏ z ∈ S, (1 + 5/(z : ℚ)))
    (small : (1+5/(B : ℚ))^K * ∏ z ∈ D, (1+5/(z : ℚ)) ≤ 2501/2500) :
    ∃ r ∈ S \ D, r < B := by
  by_contra! no
  have posB : 0 < (B : ℚ) := by exact_mod_cast pos
  have bound : ∏ z ∈ S \ D, (1+5/(z : ℚ)) ≤ (1+5/(B : ℚ))^K := by
    calc
      _ ≤ ∏ _z ∈ S \ D, (1+5/(B : ℚ)) := by
        apply Finset.prod_le_prod (fun z _ => by positivity)
        intro z hz
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) posB (by exact_mod_cast no z hz)) _
      _ = (1+5/(B : ℚ))^(S \ D).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by
        have nonneg : 0 ≤ 5/(B : ℚ) := by positivity
        linarith) slots
  have h := (mul_le_mul_of_nonneg_right bound (Finset.prod_nonneg (s:=D) (f:=fun z : ℕ => 1+5/(z : ℚ)) (by intros; positivity))).trans small
  rw [Finset.prod_sdiff inc] at h
  exact thick.not_ge h

def H1 : Prop :=
  ∀ r : Fin 272806, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 3 ≤ S.card →
    ¬25 ∣ padicValNat 2 n →
    ({65537, 414721, 44479210368001} : Finset ℕ) ⊆ S →
    r.val ∈ S \ ({65537, 414721, 44479210368001} : Finset ℕ) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : Fin 224664, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 3 ≤ S.card →
    25 ∣ padicValNat 2 n →
    let D := if 125 ∣ padicValNat 2 n then
      ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601, 10616368001, 30659596121368001} : Finset ℕ)
      else ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601} : Finset ℕ)
    D ⊆ S → r.val ∈ S \ D → (125 ∣ padicValNat 2 n → r.val < 192569 ∧ 9 ≤ S.card) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H1 := by
  classical
  intro lowCase highCase
  unfold H1 at lowCase
  unfold H2 at highCase
  choose lo hlo using lowCase
  choose hi hhi using highCase
  refine ⟨max (Finset.univ.sup lo) (Finset.univ.sup hi), ?_⟩
  intro n un nonsq S support adm cap a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n991 n1783 a48 thick two a32 fSquare a3 a7 f16 ftype a5 mSquare three
  have top := card_le_twenty S (fun z hz => (adm z hz).2) cap thick
  have evenN : 2 ∣ n := dvd_of_one_le_padicValNat (p:=2) (n:=n) ((by decide : 1 ≤ 48).trans a48)
  have bad (q : ℕ) (pr : q.Prime) (lt : q < 1899) (out : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬q ∣ n :=
    fun dv => out (by simpa using small q pr dv lt)
  have force (d p q : ℕ) (pr : p.Prime) (miss : ¬q ∣ n) (da : d ∣ padicValNat 2 n)
      (do' : d%2=1) (bin : p ∣ 2^(16*d)+1) (p2 : p ≠ 2) (pc : p.Coprime 2)
      (qc : q.Coprime 2) (hit : q ∣ p+1) : p ∈ S :=
    binary_repeat un support evenN pr p2 pc (dvd_odd_mul_16 a32 do' da bin) qc hit miss
  have hf := (support 65537).mpr ⟨prime_65537,by decide,fSquare⟩
  have hm := (support 414721).mpr ⟨prime_414721,by decide,mSquare⟩

  have m44479210368001 : 44479210368001 ∈ S := by
    apply force 5 44479210368001 61 prime44479210368001 (bad 61 (by norm_num) (by decide) (by decide)) a5 <;> decide

  have baseSet : ({65537, 414721, 44479210368001} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hf,hm,m44479210368001⟩

  by_cases mult25 : 25 ∣ padicValNat 2 n
  ·

    have m3399426377632056001 : 3399426377632056001 ∈ S := by
      apply force 25 3399426377632056001 11 prime3399426377632056001 (bad 11 (by norm_num) (by decide) (by decide)) mult25 <;> decide

    have m4850484222084371979240001 : 4850484222084371979240001 ∈ S := by
      apply force 25 4850484222084371979240001 13 prime4850484222084371979240001 (bad 13 (by norm_num) (by decide) (by decide)) mult25 <;> decide

    have m129541188208935646963818844716591986208974410651257601 : 129541188208935646963818844716591986208974410651257601 ∈ S := by
      apply force 25 129541188208935646963818844716591986208974410651257601 11 prime129541188208935646963818844716591986208974410651257601 (bad 11 (by norm_num) (by decide) (by decide)) mult25 <;> decide

    have midSet : ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hf,hm,m44479210368001,m3399426377632056001,m4850484222084371979240001,m129541188208935646963818844716591986208974410651257601⟩

    by_cases mult125 : 125 ∣ padicValNat 2 n
    ·

      have m10616368001 : 10616368001 ∈ S := by
        apply force 125 10616368001 103 prime10616368001 (bad 103 (by norm_num) (by decide) (by decide)) mult125 <;> decide

      have m30659596121368001 : 30659596121368001 ∈ S := by
        apply force 125 30659596121368001 37 prime30659596121368001 (bad 37 (by norm_num) (by decide) (by decide)) mult125 <;> decide

      have highSet : ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601, 10616368001, 30659596121368001} : Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hf,hm,m44479210368001,m3399426377632056001,m4850484222084371979240001,m129541188208935646963818844716591986208974410651257601,m10616368001,m30659596121368001⟩

      obtain ⟨r,hr,lt⟩ := extra_prime (B:=192569) (K:=12) highSet
        (by
          have count : ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601, 10616368001, 30659596121368001} : Finset ℕ).card = 8 := by decide
          rw [Finset.card_sdiff_of_subset highSet, count]
          exact Nat.sub_le_sub_right top 8)
        (by decide) thick (by norm_num [Finset.prod_insert])

      let z : Fin 224664 := ⟨r,lt.trans (by decide)⟩
      have nine := Finset.card_le_card (Finset.insert_subset (Finset.mem_sdiff.mp hr).1 highSet)
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hr).2, show ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601, 10616368001, 30659596121368001} : Finset ℕ).card = 8 by decide] at nine
      have localBound := hhi z n un nonsq S support adm cap a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n991 n1783 a48 thick two a32 fSquare a3 a7 f16 ftype a5 mSquare three mult25
      rw [if_pos mult125] at localBound
      exact (localBound highSet hr (fun _ => ⟨lt,nine⟩)).trans ((Finset.le_sup (f:=hi) (Finset.mem_univ z)).trans (le_max_right _ _))
    ·

      obtain ⟨r,hr,lt⟩ := extra_prime (B:=224664) (K:=14) midSet
        (by
          have count : ({65537, 414721, 44479210368001, 3399426377632056001, 4850484222084371979240001, 129541188208935646963818844716591986208974410651257601} : Finset ℕ).card = 6 := by decide
          rw [Finset.card_sdiff_of_subset midSet, count]
          exact Nat.sub_le_sub_right top 6)
        (by decide) thick (by norm_num [Finset.prod_insert])

      let z : Fin 224664 := ⟨r,lt⟩
      have localBound := hhi z n un nonsq S support adm cap a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n991 n1783 a48 thick two a32 fSquare a3 a7 f16 ftype a5 mSquare three mult25
      rw [if_neg mult125] at localBound
      exact (localBound midSet hr (fun h => (mult125 h).elim)).trans ((Finset.le_sup (f:=hi) (Finset.mem_univ z)).trans (le_max_right _ _))
  ·

    obtain ⟨r,hr,lt⟩ := extra_prime (B:=272806) (K:=17) baseSet
      (by
        have count : ({65537, 414721, 44479210368001} : Finset ℕ).card = 3 := by decide
        rw [Finset.card_sdiff_of_subset baseSet, count]
        exact Nat.sub_le_sub_right top 3)
      (by decide) thick (by norm_num [Finset.prod_insert])

    let z : Fin 272806 := ⟨r,lt⟩
    exact (hlo z n un nonsq S support adm cap a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n991 n1783 a48 thick two a32 fSquare a3 a7 f16 ftype a5 mSquare three mult25 baseSet hr).trans ((Finset.le_sup (f:=lo) (Finset.mem_univ z)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2
