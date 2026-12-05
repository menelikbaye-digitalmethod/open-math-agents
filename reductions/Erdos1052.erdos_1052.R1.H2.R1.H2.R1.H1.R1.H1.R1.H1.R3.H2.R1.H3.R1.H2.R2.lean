import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R1.H3.R1.H2
-- Credit: @petecurran

/-!
For repeated primes dividing the binary successor, the transfer gcd only sees
residual primes in the indicated progression. The exponent on the right can be
normalized in two cases. In the remaining case the source exceeds 131073 and
satisfies the base-two Wieferich congruence. Each case may use its own constants.
The modular lifting argument is adapted from @cubejod's merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1_H2_R2

open Finset

/-- The binary successor contains only one factor of q. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ k L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q≠1 →
      (1+2^n.factorization 2).factorization q = 1 → 32 ∣ q-1 →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let e := n.factorization q
      let W := R.filter (fun r => 2^(e.factorization 2 + 1) ∣ r-1)
      let G := (∏r∈W,r^n.factorization r).gcd (1+q^e)
      G^(k+1) ≤ 2^L*q^k

/-- A factor of q in the binary exponent can be removed by lifting. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ k L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q≠1 →
      q ∣ n.factorization 2 → 32 ∣ q-1 →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let e := n.factorization q
      let W := R.filter (fun r => 2^(e.factorization 2 + 1) ∣ r-1)
      let G := (∏r∈W,r^n.factorization r).gcd (1+q^e)
      G^(k+1) ≤ 2^L*(q^(1+2^(n.factorization 2/q)).factorization q*q)^k

/-- A repeated factor surviving in a q-free exponent must be a large base-two Wieferich prime. -/
def H3 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ k L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q≠1 →
      ¬q ∣ n.factorization 2 → q^2 ∣ 1+2^n.factorization 2 → 32 ∣ q-1 →
      2^(q-1) ≡ 1 [MOD q^2] → 131073 < q →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let e := n.factorization q
      let W := R.filter (fun r => 2^(e.factorization 2 + 1) ∣ r-1)
      let G := (∏r∈W,r^n.factorization r).gcd (1+q^e)
      G^(k+1) ≤ 2^L*(q^M.factorization q)^k



/-- A prime in the successor of an odd multiple of a power of two
is one modulo the next power of two. -/
theorem prime_residue {b e t w r : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (he : e = 2 ^ t * w) (hw : Odd w) (hd : r ∣ 1 + b ^ e) :
    2 ^ (t+1) ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have pos : 0 < e := he ▸ Nat.mul_pos (by positivity) hw.pos
  have hrb : ¬r ∣ b := by
    intro h
    have hb := h.trans (dvd_pow_self b pos.ne')
    exact hr.not_dvd_one ((Nat.dvd_add_left hb).mp hd)
  have nz : (b : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b r).mp hrb
  have cast := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at cast
  have neg : (b : ZMod r)^e = -1 := by linear_combination cast
  let d := orderOf (b : ZMod r)
  have upper : d ∣ 2^(t+1)*w := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(t+1)*w=e*2 by rw [he,pow_succ]; ring, pow_mul, neg]
    ring
  have lower : ¬d ∣ e := by
    intro h
    have one : (b : ZMod r)^e = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    have zero : (2:ZMod r)=0 := by linear_combination neg - one
    exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast zero)))
  obtain ⟨u,v,du,dv,eq⟩ := dvd_mul.mp upper
  obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  have jj : j=t+1 := by
    by_contra ne
    exact lower (by rw [eq,ej,he]; exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) dv)
  have divides : 2^(t+1) ∣ d := ⟨v, by rw [eq, ej, jj]⟩
  exact divides.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))


theorem automatic_residue {b e r : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (he : e ≠ 0) (hd : r ∣ 1 + b^e) : 2^(e.factorization 2 + 1) ∣ r-1 := by
  let w := e / 2^(e.factorization 2)
  have hw : Odd w := Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two he (even_iff_two_dvd.mp h)
  exact prime_residue hr h2 (Nat.ordProj_mul_ordCompl_eq_self e 2).symm hw hd

/-- Only residual primes satisfying the order congruence can change the transfer. -/
theorem filter_transfer {q e : ℕ} (he : e ≠ 0) (R : Finset ℕ)
    (hp : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (f : ℕ → ℕ) :
    (∏ r ∈ R, r ^ f r).gcd (1 + q^e) =
      (∏ r ∈ R.filter (fun r => 2^(e.factorization 2 + 1) ∣ r-1), r ^ f r).gcd (1 + q^e) := by
  let P := fun r : ℕ => 2^(e.factorization 2 + 1) ∣ r-1
  have hc : Nat.Coprime (∏ r ∈ R.filter (fun r => ¬ P r), r ^ f r) (1 + q^e) := by
    apply Nat.Coprime.prod_left
    intro r hr
    obtain ⟨inside, bad⟩ := Finset.mem_filter.mp hr
    obtain ⟨prime, oddPrime⟩ := hp r inside
    exact (prime.coprime_iff_not_dvd.mpr (fun hit =>
      bad (automatic_residue prime oddPrime he hit))).pow_left _
  have split := Finset.prod_filter_mul_prod_filter_not R P (fun r => r ^ f r)
  rw [← split]
  exact hc.gcd_mul_right_cancel _

/-- Independent bounds for different kinds of sources may be put on one exponent. -/
theorem synchronize {g p k L K B : ℕ} (hp : 0 < p) (hk : k ≤ K)
    (hL : L*(K+1) ≤ B) (h : g^(k+1) ≤ 2^L*p^k) :
    g^(K+1) ≤ 2^B*p^K := by
  by_cases small : g ≤ p
  · have sum : k + (K-k) = K := by omega
    have sum' : k+1 + (K-k) = K+1 := by omega
    have lB : L ≤ B := (by simpa using Nat.mul_le_mul_left L (show 1 ≤ K+1 by omega) : L ≤ L*(K+1)).trans hL
    calc
      _ = g^(k+1)*g^(K-k) := by rw [←pow_add,sum']
      _ ≤ (2^B*p^k)*p^(K-k) := Nat.mul_le_mul (h.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lB))) (Nat.pow_le_pow_left small _)
      _ = _ := by rw [Nat.mul_assoc,←pow_add,sum]
  · have hg : 0 < g := by omega
    have heavy : g * g^k ≤ 2^L * g^k := by
      rw [mul_comm g, ←pow_succ]
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p ≤ g) _))
    have cap := Nat.le_of_mul_le_mul_right heavy (pow_pos hg k)
    calc
      _ ≤ (2^L)^(K+1) := Nat.pow_le_pow_left cap _
      _ = 2^(L*(K+1)) := (pow_mul ..).symm
      _ ≤ 2^B := Nat.pow_le_pow_right (by decide) hL
      _ ≤ _ := by simpa using Nat.mul_le_mul_left (2^B) (show 1 ≤ p^K from pow_pos hp K)

theorem wieferich_of_square_shift {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : ¬p ∣ e) (hd : p ^ 2 ∣ z ^ e + 1) : z ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
  have hpz : ¬p ∣ z := by
    intro h
    have hz := h.trans (dvd_pow_self z he0)
    have hshift := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hz).mp hshift)
  let x : ZMod (p ^ 2) := z
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (z ^ e + 1) (p ^ 2)).mpr hd
    push_cast at h
    exact eq_neg_iff_add_eq_zero.mpr h
  have h2e : x ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; ring
  have hcop : z.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpz).symm.pow_right 2
  have heuler : x ^ (p * (p - 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    push_cast at h
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
    exact h
  have hprimecop : p.Coprime (2 * e) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr hp2, hp.coprime_iff_not_dvd.mpr he⟩
  have horder : orderOf x ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hcop' : (orderOf x).Coprime p := (hprimecop.coprime_dvd_right horder).symm
  have hfinal := hcop'.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler)
  have hpow : x ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hfinal
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact hpow


/-- Removing a factor q from the binary exponent costs exactly one q in its successor. -/
theorem peel_seed {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : q ∣ a)
    (hd : q ∣ 1+2^a) :
    (1+2^a).factorization q = (1+2^(a/q)).factorization q + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let x := 2^(a/q)
  have decomp : x^q = 2^a := by
    dsimp [x]
    rw [← pow_mul,Nat.div_mul_cancel ha]
  have hc := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  rw [← decomp] at hc
  push_cast at hc
  rw [ZMod.pow_card] at hc
  have hx : q ∣ x+1 := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; rwa [add_comm])
  have nx : ¬ q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hx)
  have v := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) (y := 1) hx nx (hq.odd_of_ne_two hq2)
  rw [one_pow,decomp,←Nat.factorization_def _ hq,←Nat.factorization_def _ hq,
    ←Nat.factorization_def _ hq,hq.factorization_self] at v
  simpa only [add_comm (1:ℕ)] using v



set_option maxRecDepth 100000 in
theorem nonwieferich_window : ∀ j : Fin 4096,
    ¬ (2 ^ (32 * (j.val + 1)) ≡ 1 [MOD (32 * (j.val + 1) + 1)^2]) := by decide +kernel

theorem large_wieferich {q : ℕ} (hq : 1 < q) (h32 : 32 ∣ q-1)
    (hW : 2^(q-1) ≡ 1 [MOD q^2]) : 131073 < q := by
  by_contra small
  obtain ⟨k,hk⟩ := h32
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have qeq : q=32*(j+1)+1 := by omega
  subst q
  exact nonwieferich_window ⟨j,by omega⟩ (by simpa using hW)


set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro simple lifted exceptional T minimal c
  obtain ⟨i,X,hs⟩ := simple T minimal c
  obtain ⟨j,Y,hl⟩ := lifted T minimal c
  obtain ⟨k,Z,hw⟩ := exceptional T minimal c
  let K := max i (max j k)
  let B := max X (max Y Z) * (K+1)
  refine ⟨K,B,?_⟩
  intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl q mem hit rep
  let a := n.factorization 2
  let e := n.factorization q
  let M := 1+2^a
  let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
  let G := (∏ r ∈ R.filter (fun r => 2^(e.factorization 2 + 1) ∣ r-1), r^n.factorization r).gcd (1+q^e)
  obtain ⟨q2,qmem⟩ := mem_erase.mp (mem_sdiff.mp mem).1
  obtain ⟨prime,dvdn,nz⟩ := Nat.mem_primeFactors.mp qmem
  have epos : e ≠ 0 := (prime.factorization_pos_of_dvd nz dvdn).ne'
  have aeq : a=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have apos : a≠0 := by rw [aeq]; omega
  have a4 : 4 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization apos).mp (by rw [aeq]; exact d16)
  have q32 : 32 ∣ q-1 := (pow_dvd_pow 2 (show 5 ≤ a.factorization 2+1 by omega)).trans
    (automatic_residue prime q2 apos hit)
  have primeR (r : ℕ) (hr : r ∈ R) : r.Prime ∧ r ≠ 2 := by
    obtain ⟨ne,inside⟩ := mem_erase.mp (mem_sdiff.mp (mem_filter.mp hr).1).1
    exact ⟨Nat.prime_of_mem_primeFactors inside,ne⟩
  have same := filter_transfer (q:=q) epos R primeR (fun r => n.factorization r)
  change ((∏r∈R,r^n.factorization r).gcd (1+q^e))^(K+1) ≤ 2^B*(q^M.factorization q)^K
  rw [same]
  change G^(K+1) ≤ _
  have ppos := pow_pos prime.pos (M.factorization q)
  have seedpos : 0 < M.factorization q := prime.factorization_pos_of_dvd (by dsimp [M]; positivity) hit
  by_cases one : M.factorization q=1
  · have h := hs n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl q mem hit rep one q32
    change G^(i+1) ≤ 2^X*q^i at h
    have h' : G^(i+1) ≤ 2^X*(q^M.factorization q)^i := by simpa [one] using h
    exact synchronize ppos (le_max_left _ _) (Nat.mul_le_mul_right _ (le_max_left _ _)) h'
  · by_cases divides : q ∣ a
    · have v := peel_seed prime q2 divides hit
      have h := hl n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl q mem hit rep divides q32
      change G^(j+1) ≤ 2^Y*(q^(1+2^(a/q)).factorization q*q)^j at h
      have h' : G^(j+1) ≤ 2^Y*(q^M.factorization q)^j := by
        change _ ≤ 2^Y*(q^(1+2^a).factorization q)^j
        rwa [v,pow_succ]
      exact synchronize ppos ((le_max_left j k).trans (le_max_right i _))
        (Nat.mul_le_mul_right _ ((le_max_left Y Z).trans (le_max_right X _))) h'
    · have square : q^2 ∣ M := (prime.pow_dvd_iff_le_factorization (by dsimp [M]; positivity)).mpr (by omega)
      have fermat := wieferich_of_square_shift prime q2 divides (by simpa [M, Nat.add_comm] using square : q^2 ∣ 2^a+1)
      have size := large_wieferich prime.one_lt q32 fermat
      have h := hw n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl q mem hit rep divides square q32 fermat size
      change G^(k+1) ≤ 2^Z*(q^M.factorization q)^k at h
      exact synchronize ppos ((le_max_right j k).trans (le_max_right i _))
        (Nat.mul_le_mul_right _ ((le_max_right Y Z).trans (le_max_right X _))) h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1_H2_R2
