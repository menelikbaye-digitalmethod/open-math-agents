import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1
import Mathlib

/-!
# Escaping binary suppliers and exponent shapes

For the two marked suppliers write 2^a+1=prm. If m tends to infinity a third
simple prime of the binary seed escapes. Otherwise restrict to a fixed m.
Above (log₂ m)^3, the odd part of a has at most two prime factors counted with
multiplicity. Two distinct odd prime divisors of a cannot both exceed m.
For m=1 the exponent is dyadic times at most one odd prime. For fixed m>1
and escaping marks, m=2^e+1 and the exponent is e times a growing odd prime
or e times its square. This uses the multiplicative order at a divisor of m
and cancellation of a power quotient coprime to m.
In the last case m=2^b+1 and the two cyclotomic quotients equal the two marks.

The parent is @manolosake's #45835. The seed divisibility lemma below is from
the merged ancestor R2.H2.R2. See @sitrucp on escaping children and notes
#267552, #269616 and #270129 on marked trees and binary quotients.
-/
-- uses note #245858
-- uses note #248741
-- uses note #270129
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
open Finset Filter Topology Classical

/-- A third distinct simple prime of the binary seed escapes. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∀ K : ℕ, ∀ᶠ n in atTop, ∃ q ∈ S n, K < q ∧ q ≠ p n ∧ q ≠ r n ∧ q.Prime ∧ q ∣ 2^(a n)+1) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- The binary seed has just the two marked primes. A nontrivial odd exponent factor forces a Fermat prime among them. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∀ n, 2^(a n)+1=p n*r n ∧ ((∃ u : ℕ, a n=2^u) ∨ ∃ u s : ℕ, s.Prime ∧ Odd s ∧ a n=2^u*s ∧ (2^(2^u)+1=p n ∨ 2^(2^u)+1=r n))) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- One large odd prime multiplies a fixed exponent. The fixed cofactor is exactly the binary successor at that exponent. -/
def H3 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ e : ℕ, 0 < e ∧ ∀ n, 2^(a n)+1=p n*r n*(2^e+1) ∧ ∃ s : ℕ, s.Prime ∧ Odd s ∧ 2^e+1 < s ∧ a n=e*s) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- A single large odd prime occurs twice. Both marked primes and their ternary charge are constrained. -/
def H4 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ m b : ℕ, ∀ n, 2^(a n)+1=p n*r n*m ∧
      ∃ s : ℕ, s.Prime ∧ Odd s ∧ m<s ∧ 0<b ∧ m=2^b+1 ∧ a n=b*s*s ∧
        (∃ Y Z : ℕ, (2^b)^s+1=(2^b+1)*Y ∧ ((2^b)^s)^s+1=((2^b)^s+1)*Z ∧
          ((Y=p n ∧ Z=r n) ∨ (Y=r n ∧ Z=p n))) ∧
        (3∣1+p n ∨ 3∣1+r n → 27 ∣ (2^(a n)+1)*(1+p n)*(1+r n))) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

section Proof

private theorem two_untouched {q m A B C : ℕ} (pr : q.Prime) (eq : A*B*C=q*m) : B∣m ∨ C∣m := by
  by_cases d : q ∣ B
  · obtain ⟨v,hv⟩ := d
    have cancel : q*(A*v*C)=q*m := by rw [←eq,hv]; ring
    have same := Nat.eq_of_mul_eq_mul_left pr.pos cancel
    exact Or.inr (same ▸ dvd_mul_left C _)
  · have div : B∣q*m := eq ▸ (dvd_mul_of_dvd_left (dvd_mul_left B A) C)
    exact Or.inl ((pr.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left div)

private theorem three_factors {p r m X Y Z : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : X*Y*Z=p*r*m) : X∣m ∨ Y∣m ∨ Z∣m := by
  have div : p ∣ X*Y*Z := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right p r) m
  rcases (hp.dvd_mul.mp div).elim (fun h => (hp.dvd_mul.mp h).imp_left Or.inl) (fun h => Or.inl (Or.inr h)) with (d|d)|d
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*Y*Z)=p*(r*m) := by rw [←mul_assoc,←mul_assoc,←hw,eq]; ring
    exact Or.inr (two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel))
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*X*Y)=p*(r*m) := by
      calc _ = X*Y*Z := by rw [hw]; ring
           _ = _ := eq.trans (mul_assoc _ _ _)
    rcases two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*X*Z)=p*(r*m) := by
      calc _ = X*Y*Z := by rw [hw]; ring
           _ = _ := eq.trans (mul_assoc _ _ _)
    rcases two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

private theorem big_odd_quotient {x s : ℕ} (hx : 2 ≤ x) (hs : 3 ≤ s) (odd : Odd s) :
    ∃ A : ℕ, x^s+1=(x+1)*A ∧ x+1 ≤ A := by
  obtain ⟨A,hA⟩ := (show x+1 ∣ x^s+1 by simpa using odd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨A,hA,?_⟩
  have mono := Nat.pow_le_pow_right (by omega : 0<x) hs
  have sq : (x+1)*(x+1) ≤ x^3+1 := by
    nlinarith [Nat.mul_le_mul_right (x*x) hx, Nat.mul_le_mul_right x hx]
  have h : (x+1)*(x+1) ≤ (x+1)*A := by omega
  exact Nat.le_of_mul_le_mul_left h (by omega)

private theorem seed_cofactor_lower {b s t p r m : ℕ} (hb : 1 ≤ b) (os : Odd s) (ot : Odd t)
    (hs : 3 ≤ s) (ht : 3 ≤ t) (pp : p.Prime) (rp : r.Prime)
    (seed : 2^(b*s*t)+1=p*r*m) : 2^b+1 ≤ m := by
  let x := 2^b
  have bx : 2 ≤ x := Nat.le_pow (by omega : 0<b)
  obtain ⟨Y,hY,lY⟩ := big_odd_quotient bx hs os
  have step : x ≤ x^s := by simpa using (Nat.pow_le_pow_right (by omega : 0<x) (by omega : 1 ≤ s))
  obtain ⟨Z,hZ,lZ⟩ := big_odd_quotient (bx.trans step) ht ot
  have eq : (x+1)*Y*Z=p*r*m := by
    rw [←hY,←hZ]
    simpa only [x,pow_mul] using seed
  have mp : 0 < m := by
    by_contra! h
    have zero : m=0 := by omega
    simp [zero] at seed
  rcases three_factors pp rp eq with h|h|h
  · exact Nat.le_of_dvd mp h
  · exact lY.trans (Nat.le_of_dvd mp h)
  · exact (Nat.succ_le_succ step).trans (lZ.trans (Nat.le_of_dvd mp h))

private theorem quotient_sum {x s Q : ℕ} (odd : Odd s) (eq : x^s+1=(x+1)*Q) :
    (Q:ℤ) = ∑ i ∈ range s, (-(x:ℤ))^i := by
  have e : (x:ℤ)^s+1=((x:ℤ)+1)*(Q:ℤ) := by exact_mod_cast eq
  have g := geom_sum_mul_neg (-(x:ℤ)) s
  rw [odd.neg_pow] at g
  have ne : (x:ℤ)+1 ≠ 0 := by positivity
  apply mul_right_cancel₀ ne
  linear_combination -e - g

private theorem split_two_primes {p r A B : ℕ} (pp : p.Prime) (rp : r.Prime)
    (ag : 1 < A) (bg : 1 < B) (div : A*B ∣ p*r) :
    (A=p ∧ B=r) ∨ (A=r ∧ B=p) := by
  have hits {q t : ℕ} (pr : q.Prime) (tr : t.Prime) (hit : q ∣ A) (dvd : A*B ∣ q*t) : A=q ∧ B=t := by
    obtain ⟨w,hw⟩ := hit
    obtain ⟨j,hj⟩ := dvd
    have cancel : q*t = q*(w*B*j) := by rw [hj,hw]; ring
    have eq := Nat.eq_of_mul_eq_mul_left pr.pos cancel
    have bt : B ∣ t := eq ▸ dvd_mul_of_dvd_left (dvd_mul_left B w) j
    have b := (tr.eq_one_or_self_of_dvd _ bt).resolve_left (by omega)
    have cancel' : t*q = t*(A*j) := by calc
      _ = q*t := mul_comm _ _
      _ = _ := by rw [hj,b]; ring
    have qa := Nat.eq_of_mul_eq_mul_left tr.pos cancel'
    exact ⟨(pr.eq_one_or_self_of_dvd _ (qa ▸ dvd_mul_right A j)).resolve_left (by omega),b⟩
  have pr := Nat.minFac_prime (by omega : A ≠ 1)
  have dd := (Nat.minFac_dvd A).trans ((dvd_mul_right A B).trans div)
  rcases pr.dvd_mul.mp dd with a|b
  · exact Or.inl (hits pp rp ((Nat.prime_dvd_prime_iff_eq pr pp).mp a ▸ Nat.minFac_dvd A) div)
  · exact Or.inr (hits rp pp ((Nat.prime_dvd_prime_iff_eq pr rp).mp b ▸ Nat.minFac_dvd A) (by simpa [mul_comm p r] using div))

private theorem quotient_dvd_large {x s Q l : ℕ} (lp : l.Prime) (sp : s.Prime) (os : Odd s) (nd : ¬l ∣ x)
    (eq : x^s+1=(x+1)*Q) (hit : l ∣ Q) : s ≤ l := by
  by_contra! less
  letI : Fact l.Prime := ⟨lp⟩
  let z : ZMod l := -(x:ZMod l)
  have zero := (ZMod.natCast_eq_zero_iff Q l).mpr hit
  have h := congrArg (Int.cast : ℤ → ZMod l) (quotient_sum os eq)
  push_cast at h
  change (Q:ZMod l) = ∑ i ∈ range s,z^i at h
  have nz : z ≠ 0 := by simpa [z,ZMod.natCast_eq_zero_iff] using nd
  have total : ∑ i ∈ range s,z^i = 0 := h.symm.trans zero
  have sum := geom_sum_mul_neg z s
  rw [total,zero_mul] at sum
  have power : z^s=1 := (sub_eq_zero.mp sum.symm).symm
  have orderS := orderOf_dvd_of_pow_eq_one power
  rcases (Nat.dvd_prime sp).mp orderS with a|a
  · have one : z=1 := orderOf_eq_one_iff.mp a
    have sc : (s:ZMod l)=0 := by simpa [one] using total
    have d := (ZMod.natCast_eq_zero_iff s l).mp sc
    exact less.ne ((Nat.prime_dvd_prime_iff_eq lp sp).mp d)
  · have orderL := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [a] at orderL
    have sz := Nat.le_of_dvd (by have := lp.two_le; omega : 0 < l-1) orderL
    omega

private theorem two_large_layers {b s t p r m : ℕ} (hb : 0 < b) (sp : s.Prime) (os : Odd s) (hs : 3 ≤ s)
    (tp : t.Prime) (ot : Odd t) (ht : 3 ≤ t) (ltm : m < t)
    (pp : p.Prime) (rp : r.Prime) (large : m < s)
    (seed : 2^(b*s*t)+1=p*r*m) :
    m=2^b+1 ∧ ∃ Y Z : ℕ, (2^b)^s+1=(2^b+1)*Y ∧ ((2^b)^s)^t+1=((2^b)^s+1)*Z ∧
      ((Y=p ∧ Z=r) ∨ (Y=r ∧ Z=p)) := by
  let x := 2^b
  have bx : 2 ≤ x := Nat.le_pow hb
  obtain ⟨Y,y,ly⟩ := big_odd_quotient bx hs os
  have step : x ≤ x^s := by simpa using Nat.pow_le_pow_right (by omega : 0<x) (by omega : 1 ≤ s)
  obtain ⟨Z,z,lz⟩ := big_odd_quotient (bx.trans step) ht ot
  have eq : (x+1)*(Y*Z)=p*r*m := by rw [←mul_assoc,←y,←z]; simpa only [x,pow_mul] using seed
  have mp : 0 < m := by
    by_contra! h
    have z' : m=0 := by omega
    simp [z'] at seed
  have pairCo (l : ℕ) (lp : l.Prime) (lm : l ∣ m) : ¬l∣Y ∧ ¬l∣Z := by
    have lt : l<s := (Nat.le_of_dvd mp lm).trans_lt large
    have l2 : l ≠ 2 := by
      rintro rfl
      have binary : 2 ∣ 2^(b*s*t)+1 := lm.trans (seed ▸ dvd_mul_left m _)
      have ev : 2 ∣ (2:ℕ)^(b*s*t) := dvd_pow_self 2 (by positivity)
      omega
    have nd : ¬l ∣ x := fun h => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow h))
    exact ⟨fun h => lt.not_ge (quotient_dvd_large lp sp os nd y h),
      fun h => ((Nat.le_of_dvd mp lm).trans_lt ltm).not_ge (quotient_dvd_large lp tp ot (fun h => nd (lp.dvd_of_dvd_pow h)) z h)⟩
  have cop : (Y*Z).Coprime m := by
    by_contra bad
    obtain ⟨l,lp,lprod,lm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (lp.dvd_mul.mp lprod).elim (pairCo l lp lm).1 (pairCo l lp lm).2
  have two := split_two_primes pp rp (by omega : 1<Y) (by omega : 1<Z)
    (cop.dvd_of_dvd_mul_right (eq ▸ dvd_mul_left (Y*Z) (x+1)))
  refine ⟨?_,Y,Z,y,z,two⟩
  have yz : Y*Z=p*r := by rcases two with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> ring
  rw [yz,mul_comm (x+1)] at eq
  exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp.pos rp.pos) eq).symm


private theorem unique_large_factor {b s t p r m : ℕ} (hb : 0 < b) (sp : s.Prime) (os : Odd s) (hs : 3 ≤ s)
    (tp : t.Prime) (ot : Odd t) (ht : 3 ≤ t) (pp : p.Prime) (rp : r.Prime) (ls : m < s) (lt : m < t)
    (seed : 2^(b*s*t)+1=p*r*m) : s=t := by
  let x := 2^b
  have bx : 2 ≤ x := Nat.le_pow hb
  have inner {j v Y Z : ℕ} (hj : 3 ≤ j) (hv : 3 ≤ v) (ov : Odd v)
      (e : x^j+1=(x+1)*Y) (f : (x^j)^v+1=(x^j+1)*Z) (pair : (Y=p ∧ Z=r) ∨ (Y=r ∧ Z=p)) :
      Y=min p r := by
    have lo : x ≤ x^j := by simpa using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ j)
    obtain ⟨g,eg,le⟩ := big_odd_quotient (bx.trans lo) hv ov
    have same := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (x^j)) (eg.symm.trans f)
    have posY : 0 < Y := by rcases pair with ⟨yp,_⟩|⟨yr,_⟩; exact yp ▸ pp.pos; exact yr ▸ rp.pos
    have small : Y < Z := by
      have bound : Y < (x+1)*Y := by nlinarith [Nat.mul_le_mul_right Y bx]
      omega
    rcases pair with ⟨yp,zr⟩|⟨yr,zp⟩
    · rw [←yp,←zr,min_eq_left small.le]
    · rw [←zp,←yr,min_eq_right small.le]
  obtain ⟨_,Y,Z,e,f,pair⟩ := two_large_layers hb sp os hs tp ot ht lt pp rp ls seed
  have turn : 2^(b*t*s)+1=p*r*m := by simpa [mul_right_comm b t s] using seed
  obtain ⟨_,Y',Z',e',f',pair'⟩ := two_large_layers hb tp ot ht sp os hs ls pp rp lt turn
  have h := (inner hs ht ot e f pair).trans (inner ht hs os e' f' pair').symm
  have powers : x^s=x^t := by change x^s+1=(x+1)*Y at e; change x^t+1=(x+1)*Y' at e'; rw [h] at e; omega
  exact (Nat.pow_right_injective (by omega : 2 ≤ x)) powers

private theorem triple_ternary {x s Y Z : ℕ} (os : Odd s) (y : x^s+1=(x+1)*Y)
    (z : (x^s)^s+1=(x^s+1)*Z) (unit : ¬3∣x) (hit : 3∣1+Y ∨ 3∣1+Z) :
    3∣x+1 ∧ 3∣1+Y ∧ 3∣1+Z := by
  let w : ZMod 3 := x
  have nw : w ≠ 0 := by simpa [w,ZMod.natCast_eq_zero_iff] using unit
  have cases3 : ∀ v : ZMod 3, v=0 ∨ v=1 ∨ v= -1 := by decide
  have casesW := (cases3 w).resolve_left nw
  have ws : w^s=w := by
    rcases casesW with o|o <;> rw [o]
    · simp
    · exact os.neg_one_pow
  have Q1 := congrArg (Int.cast : ℤ → ZMod 3) (quotient_sum os y)
  have Q2 := congrArg (Int.cast : ℤ → ZMod 3) (quotient_sum os z)
  push_cast at Q1 Q2
  change (Y:ZMod 3) = ∑ i ∈ range s, (-w)^i at Q1
  change (Z:ZMod 3) = ∑ i ∈ range s, (-(w^s))^i at Q2
  rw [ws] at Q2
  have same := Q1.trans Q2.symm
  have convert (v : ℕ) : 3∣1+v ↔ 1+(v:ZMod 3)=0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_eq_zero_iff (1+v) 3).symm
  have both : 1+(Y:ZMod 3)=0 ∧ 1+(Z:ZMod 3)=0 := by
    rcases hit with h|h
    · exact ⟨(convert Y).mp h,same ▸ (convert Y).mp h⟩
    · exact ⟨same.symm ▸ (convert Z).mp h,(convert Z).mp h⟩
  refine ⟨?_,(convert Y).mpr both.1,(convert Z).mpr both.2⟩
  apply (ZMod.natCast_eq_zero_iff (x+1) 3).mp
  push_cast
  change w+1=0
  rcases casesW with one|neg
  · have e := congrArg (Nat.cast : ℕ → ZMod 3) y
    push_cast at e
    change w^s+1=(w+1)*(Y:ZMod 3) at e
    rw [ws,one] at e
    have negY : (Y:ZMod 3) = -1 := eq_neg_of_add_eq_zero_right both.1
    rw [negY] at e
    norm_num at e
    exact False.elim ((by decide : (2 : ZMod 3) ≠ -2) e)
  · rw [neg]; ring

private theorem ternary_cost {b s p r m : ℕ} (hb : 0 < b) (sp : s.Prime) (os : Odd s) (hs : 3 ≤ s)
    (pp : p.Prime) (rp : r.Prime) (large : m < s) (seed : 2^(b*s*s)+1=p*r*m)
    (hit : 3∣1+p ∨ 3∣1+r) : 27 ∣ (2^(b*s*s)+1)*(1+p)*(1+r) := by
  obtain ⟨factor,Y,Z,y,z,swap⟩ := two_large_layers hb sp os hs sp os hs large pp rp large seed
  have nd : ¬3 ∣ (2:ℕ)^b := fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega
  have same : 3∣2^b+1 ∧ 3∣1+p ∧ 3∣1+r := by
    rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact triple_ternary os y z nd hit
    · have h := triple_ternary os y z nd hit.symm
      exact ⟨h.1,h.2.2,h.2.1⟩
  have db : 3 ∣ 2^(b*s*s)+1 := (factor.symm ▸ same.1).trans (seed ▸ dvd_mul_left m _)
  exact mul_dvd_mul (mul_dvd_mul db same.2.1) same.2.2

private theorem exponent_forms {a p r m : ℕ} (ap : 0<a) (pp : p.Prime) (rp : r.Prime)
    (seed : 2^a+1=p*r*m) (big : m.log2^3 < a) :
    (∃ u, a=2^u) ∨ (∃ u s, s.Prime ∧ Odd s ∧ a=2^u*s) ∨
    (∃ b s t : ℕ, s.Prime ∧ Odd s ∧ s ≤ m ∧ t.Prime ∧ Odd t ∧ 0<b ∧ 2^b+1 ≤ m ∧ a=b*s*t) ∨
    (∃ b s : ℕ, s.Prime ∧ Odd s ∧ m<s ∧ 0<b ∧ m=2^b+1 ∧ a=b*s*s) := by
  let d := ordCompl[2] a
  let h := 2^(a.factorization 2)
  have hd : h*d=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hp : 0<h := Nat.two_pow_pos _
  have odd : Odd d := Nat.odd_iff.mpr (by have z := Nat.not_dvd_ordCompl Nat.prime_two ap.ne'; change ordCompl[2] a % 2 = 1; omega)
  by_cases one : d=1
  · exact Or.inl ⟨_,by simpa [one] using hd.symm⟩
  by_cases prime : d.Prime
  · exact Or.inr (Or.inl ⟨_,d,prime,odd,hd.symm⟩)
  let s := d.minFac
  have sp : s.Prime := Nat.minFac_prime one
  obtain ⟨v,dv⟩ := Nat.minFac_dvd d
  change d=s*v at dv
  have vp : 0<v := Nat.pos_of_mul_pos_left (dv ▸ odd.pos)
  have v1 : v≠1 := fun e => prime (by simpa [dv,e] using sp)
  let t := v.minFac
  have tp : t.Prime := Nat.minFac_prime v1
  obtain ⟨w,vw⟩ := Nat.minFac_dvd v
  change v=t*w at vw
  have wp : 0<w := Nat.pos_of_mul_pos_left (vw ▸ vp)
  have so : Odd s := odd.of_dvd_nat (dv ▸ dvd_mul_right s v)
  have to' : Odd t := odd.of_dvd_nat ((vw ▸ dvd_mul_right t w).trans (dv ▸ dvd_mul_left v s))
  have s3 : 3 ≤ s := by have := sp.two_le; obtain ⟨k,hk⟩ := so; omega
  have t3 : 3 ≤ t := by have := tp.two_le; obtain ⟨k,hk⟩ := to'; omega
  have st : s ≤ t := Nat.minFac_le_of_dvd tp.two_le ((vw ▸ dvd_mul_right t w).trans (dv ▸ dvd_mul_left v s))
  have repr : a=(h*w)*s*t := by rw [←hd,dv,vw]; ring
  have bp := Nat.mul_pos hp wp
  have bound := seed_cofactor_lower bp so to' s3 t3 pp rp (repr ▸ seed)
  have w1 : w=1 := by
    by_contra ne
    have tw : t ≤ w := Nat.minFac_le_of_dvd (by omega : 2 ≤ w) (vw ▸ dvd_mul_left w t)
    have wh : w ≤ h*w := Nat.le_mul_of_pos_left _ hp
    have ab : a ≤ (h*w)^3 := by
      rw [repr,pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (st.trans (tw.trans wh))) (tw.trans wh)
    have mp : m≠0 := ((Nat.succ_pos _).trans_le bound).ne'
    have low : h*w ≤ m.log2 := (Nat.le_log2 mp).mpr (by omega)
    exact big.not_ge (ab.trans (Nat.pow_le_pow_left low _))
  rw [w1,mul_one] at repr bound
  by_cases sm : s ≤ m
  · exact Or.inr (Or.inr (Or.inl ⟨h,s,t,sp,so,sm,tp,to',hp,bound,repr⟩))
  have ms : m < s := by omega
  have mt := ms.trans_le st
  have pair := two_large_layers hp sp so s3 tp to' t3 mt pp rp ms (repr ▸ seed)
  have same := unique_large_factor hp sp so s3 tp to' t3 pp rp ms mt (repr ▸ seed)
  exact Or.inr (Or.inr (Or.inr ⟨h,s,sp,so,ms,hp,pair.1,same.symm ▸ repr⟩))

private theorem dyadic_bound {u d p r m : ℕ} (md : 1 < m) (dp : 0 < d)
    (seed : 2^(2^u*d)+1=p*r*m) : 2^u ≤ m := by
  let l := m.minFac
  have pr : l.Prime := Nat.minFac_prime md.ne'
  have lm : l ∣ m := Nat.minFac_dvd _
  have hit : l ∣ 2^(2^u*d)+1 := lm.trans (seed ▸ dvd_mul_left m _)
  have two : l ≠ 2 := by
    rintro z
    have ev := dvd_pow_self 2 (by positivity : 2^u*d ≠ 0)
    rw [z] at hit
    omega
  letI : Fact l.Prime := ⟨pr⟩
  let x := (2 : ZMod l)^d
  have nz2 : (2:ZMod l) ≠ 0 := by
    intro bad
    have bad' : ((2:ℕ):ZMod l)=0 := by simpa using bad
    exact two ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 l).mp bad'))
  have nz : x ≠ 0 := pow_ne_zero _ nz2
  have e := (ZMod.natCast_eq_zero_iff (2^(2^u*d)+1) l).mpr hit
  push_cast at e
  have minus : x^(2^u) = -1 := by
    change ((2:ZMod l)^d)^(2^u) = -1
    rw [←pow_mul,mul_comm]; linear_combination e
  have top : orderOf x ∣ 2^(u+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,pow_mul,minus]; ring
  obtain ⟨k,ku,ed⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp top
  have big : k=u+1 := by
    by_contra h
    have divides : orderOf x ∣ 2^u := ed ▸ pow_dvd_pow _ (by omega)
    exact nz2 (by linear_combination minus - orderOf_dvd_iff_pow_eq_one.mp divides)
  have ord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ed,big] at ord
  have low := Nat.le_of_dvd (by have := pr.two_le; omega : 0 < l-1) ord
  have up := Nat.le_of_dvd (by omega : 0 < m) lm
  rw [pow_succ] at low
  omega

private theorem exact_base {e s p r m : ℕ} (ep : 0<e) (sp : s.Prime) (os : Odd s)
    (pp : p.Prime) (rp : r.Prime) (mp : 0 < m) (ms : m<s) (pl : 2^e+1<p) (rl : 2^e+1<r)
    (seed : 2^(e*s)+1=p*r*m) : m=2^e+1 := by
  let x := 2^e
  obtain ⟨Y,eq⟩ := (show x+1 ∣ x^s+1 by simpa using os.nat_add_dvd_pow_add_pow x 1)
  have eq' : (x+1)*Y=p*r*m := by rw [←eq]; simpa only [x,pow_mul] using seed
  have cy : m.Coprime Y := by
    by_contra bad
    obtain ⟨l,pr,lm,ly⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have odd : l ≠ 2 := by
      intro z
      have h : l ∣ 2^(e*s)+1 := lm.trans (seed ▸ dvd_mul_left m _)
      rw [z] at h
      have ev := dvd_pow_self 2 (Nat.mul_pos ep sp.pos).ne'; omega
    have nd : ¬l∣x := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
    exact (ms.trans_le (quotient_dvd_large pr sp os nd eq ly)).not_ge (Nat.le_of_dvd mp lm)
  have mf : m∣x+1 := cy.dvd_of_dvd_mul_right (eq'.symm ▸ dvd_mul_left m _)
  have cf (q : ℕ) (qp : q.Prime) (gt : x+1<q) : (x+1).Coprime q :=
    (qp.coprime_iff_not_dvd.mpr (fun h => gt.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h))).symm
  have fm := ((cf p pp pl).mul_right (cf r rp rl)).dvd_of_dvd_mul_left (eq' ▸ dvd_mul_right (x+1) Y)
  exact Nat.dvd_antisymm mf fm

private theorem rigid_forms {a p r m : ℕ} (ap : 0<a) (pp : p.Prime) (rp : r.Prime)
    (seed : 2^a+1=p*r*m) (big : m^3<a) (pl : 2^(m*m)+1 < p) (rl : 2^(m*m)+1 < r) :
    (m=1 ∧ ((∃ u : ℕ, a=2^u) ∨ ∃ u s : ℕ, s.Prime ∧ Odd s ∧ a=2^u*s ∧
          (2^(2^u)+1=p ∨ 2^(2^u)+1=r))) ∨
    (∃ e s : ℕ, 0<e ∧ m=2^e+1 ∧ s.Prime ∧ Odd s ∧ m<s ∧ a=e*s) ∨
    (∃ e s : ℕ, 0<e ∧ m=2^e+1 ∧ s.Prime ∧ Odd s ∧ m<s ∧ a=e*s*s) := by
  have mp : 0 < m := by
    by_contra! h
    have z : m=0 := by omega
    simp [z] at seed
  have cube : m*m*m=m^3 := by ring
  have finish {e s : ℕ} (ep : 0<e) (small : e ≤ m*m) (sp : s.Prime) (os : Odd s) (eq : a=e*s) :
      0<e ∧ m=2^e+1 ∧ s.Prime ∧ Odd s ∧ m<s ∧ a=e*s := by
    have gt : m<s := by
      by_contra! h
      have z := Nat.mul_le_mul small h
      omega
    have low := Nat.pow_le_pow_right (by decide : 0<2) small
    exact ⟨ep,exact_base ep sp os pp rp mp gt (by omega) (by omega) (eq ▸ seed),sp,os,gt,eq⟩
  have threshold := (Nat.pow_le_pow_left (Nat.log2_le_self m) 3).trans_lt big
  rcases exponent_forms ap pp rp seed threshold with ⟨u,eq⟩|⟨u,s,sp,os,eq⟩|⟨b,s,t,sp,os,sm,tp,ot,bp,cap,eq⟩|⟨b,s,sp,os,ms,bp,mb,eq⟩
  · by_cases one : m=1
    · exact Or.inl ⟨one,Or.inl ⟨u,eq⟩⟩
    have A : a=2^u*1 := by simpa using eq
    have d := dyadic_bound (by omega : 1 < m) (by decide : 0<1) (A ▸ seed)
    have m3 : m ≤ m^3 := by simpa using Nat.pow_le_pow_right mp (by decide : 1≤3)
    omega
  · by_cases one : m=1
    · have hs : 3 ≤ s := by have := sp.two_le; obtain ⟨z,hz⟩ := os; omega
      obtain ⟨Y,hY,le⟩ := big_odd_quotient (Nat.le_pow (by positivity : 0<2^u) : 2≤2^(2^u)) hs os
      have ed : (2^(2^u)+1)*Y=p*r := by rw [←hY,←pow_mul,←eq]; simpa [one] using seed
      have pair := split_two_primes pp rp (by have v := Nat.two_pow_pos (2^u); omega : 1 < 2^(2^u)+1) (by have h := Nat.two_pow_pos (2^u); omega) (dvd_of_eq ed)
      exact Or.inl ⟨one,Or.inr ⟨u,s,sp,os,eq,pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩⟩
    have cap := dyadic_bound (by omega : 1 < m) sp.pos (eq ▸ seed)
    exact Or.inr (Or.inl ⟨_,s,finish (Nat.two_pow_pos _) (cap.trans (Nat.le_mul_of_pos_right _ mp)) sp os eq⟩)
  · have cb : b ≤ m := (Nat.lt_two_pow_self (n := b)).le.trans (by omega)
    exact Or.inr (Or.inl ⟨_,t,finish (Nat.mul_pos bp sp.pos) (Nat.mul_le_mul cb sm) tp ot eq⟩)
  · exact Or.inr (Or.inr ⟨b,s,bp,mb,sp,os,ms,eq⟩)

private theorem remainder_dvd {S : Finset ℕ} {p r c B m : ℕ}
    (pm : p ∈ S) (rmem : r ∈ S) (ne : r ≠ p) (pp : p.Prime) (rp : r.Prime)
    (pr : ∀ q ∈ S, q.Prime) (supply : B ∣ c*(fun T : Finset ℕ => T.prod id) S) (eq : B=p*r*m) :
    m ∣ c*(fun T : Finset ℕ => T.prod id) ((fun (S : Finset ℕ) (p r B : ℕ) => ((S.erase p).erase r).filter (fun q => q ∣ B)) S p r B) := by
  let T := (S.erase p).erase r
  let A := (fun (S : Finset ℕ) (p r B : ℕ) => ((S.erase p).erase r).filter (fun q => q ∣ B)) S p r B
  have sub : A ⊆ T := filter_subset _ _
  have rinside : r ∈ S.erase p := mem_erase.mpr ⟨ne,rmem⟩
  have splitP := mul_prod_erase S id pm
  have splitR := mul_prod_erase (S.erase p) id rinside
  change p*(fun T : Finset ℕ => T.prod id) (S.erase p)=(fun T : Finset ℕ => T.prod id) S at splitP
  change r*(fun T : Finset ℕ => T.prod id) T=(fun T : Finset ℕ => T.prod id) (S.erase p) at splitR
  rw [eq,←splitP,←splitR,show c*(p*(r*(fun T : Finset ℕ => T.prod id) T)) = (p*r)*(c*(fun T : Finset ℕ => T.prod id) T) by ring] at supply
  have dv := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos pp.pos rp.pos) supply
  have co : m.Coprime ((fun T : Finset ℕ => T.prod id) (T \ A)) := by
    apply Nat.Coprime.prod_right
    intro q h
    obtain ⟨hs,out⟩ := mem_sdiff.mp h
    apply Nat.Coprime.symm
    apply (pr q (mem_of_mem_erase (mem_of_mem_erase hs))).coprime_iff_not_dvd.mpr
    intro hit
    exact out (mem_filter.mpr ⟨hs,hit.trans (eq ▸ dvd_mul_left m _)⟩)
  have split : (fun T : Finset ℕ => T.prod id) (T \ A)*(fun T : Finset ℕ => T.prod id) A=(fun T : Finset ℕ => T.prod id) T := prod_sdiff sub
  rw [←split,show c*((fun T : Finset ℕ => T.prod id) (T \ A)*(fun T : Finset ℕ => T.prod id) A)=(c*(fun T : Finset ℕ => T.prod id) A)*(fun T : Finset ℕ => T.prod id) (T \ A) by ring] at dv
  exact co.dvd_of_dvd_mul_right dv

private theorem extra_of_large {S : Finset ℕ} {a p r c m K : ℕ} (hc : 0 < c)
    (pm : p ∈ S) (rmem : r ∈ S) (ne : r ≠ p)
    (pr : ∀ q ∈ S, q.Prime) (supply : 2^a+1 ∣ c*(fun T : Finset ℕ => T.prod id) S)
    (eq : 2^a+1=p*r*m) (large : c*(fun T : Finset ℕ => T.prod id) ((fun K : ℕ => (range (K+1)).filter Nat.Prime) K) < m) :
    ∃ q ∈ S, K < q ∧ q ≠ p ∧ q ≠ r ∧ q.Prime ∧ q ∣ 2^a+1 := by
  let A := (fun (S : Finset ℕ) (p r B : ℕ) => ((S.erase p).erase r).filter (fun q => q ∣ B)) S p r (2^a+1)
  have dv := remainder_dvd pm rmem ne (pr _ pm) (pr _ rmem) pr supply eq
  by_contra! no
  have inc : A ⊆ (fun K : ℕ => (range (K+1)).filter Nat.Prime) K := by
    intro q m
    obtain ⟨t,hit⟩ := mem_filter.mp m
    obtain ⟨nr,s⟩ := mem_erase.mp t
    obtain ⟨np,qs⟩ := mem_erase.mp s
    have le : q ≤ K := by
      by_contra! high
      exact no q qs high np nr (pr q qs) hit
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr q qs⟩
  have last : m ∣ c*(fun T : Finset ℕ => T.prod id) ((fun K : ℕ => (range (K+1)).filter Nat.Prime) K) :=
    dv.trans (mul_dvd_mul_left c (prod_dvd_prod_of_subset _ _ id inc))
  have positive : 0 < c*(fun T : Finset ℕ => T.prod id) ((fun K : ℕ => (range (K+1)).filter Nat.Prime) K) := Nat.mul_pos hc (prod_pos (fun q h => (mem_filter.mp h).2.pos))
  exact large.not_ge (Nat.le_of_dvd positive last)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H3 := by
  intro third single mixed square
  intro c a S p r L co kernel sample stable gain deficit rays escape
  classical
  have pp (n : ℕ) := ((sample n).2.2.2.1 _ (sample n).2.2.2.2.2.1).1
  have rp (n : ℕ) := ((sample n).2.2.2.1 _ (sample n).2.2.2.2.2.2.1).1
  choose M seed using fun n => (sample n).2.2.2.2.2.2.2.2.1
  have liftStable (f : ℕ → ℕ) (up : Tendsto f atTop atTop) (q : ℕ) :=
    up.eventually (stable q)
  by_cases constant : ∃ m : ℕ, ∃ᶠ n in atTop, M n=m
  · obtain ⟨m,freq⟩ := constant
    have expGrow : Tendsto a atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [escape.eventually_ge_atTop (2^k+2)] with n high
      have div := (dvd_mul_right (p n) (r n)).trans (sample n).2.2.2.2.2.2.2.2.1
      have le := Nat.le_of_dvd (Nat.succ_pos _) div
      by_contra! low
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) low.le
      have mp := min_le_left (p n) (r n)
      omega
    let A (n : ℕ) := 2^(a n)+1=p n*r n ∧
      ((∃ u : ℕ, a n=2^u) ∨ ∃ u s : ℕ, s.Prime ∧ Odd s ∧ a n=2^u*s ∧ (2^(2^u)+1=p n ∨ 2^(2^u)+1=r n))
    let B (e : Fin (m+1)) (n : ℕ) := 0 < e.val ∧ 2^(a n)+1=p n*r n*(2^e.val+1) ∧
      ∃ s : ℕ, s.Prime ∧ Odd s ∧ 2^e.val+1 < s ∧ a n=e.val*s
    let C (b : Fin (m+1)) (n : ℕ) := 2^(a n)+1=p n*r n*m ∧
      ∃ s : ℕ, s.Prime ∧ Odd s ∧ m<s ∧ 0<b.val ∧ m=2^b.val+1 ∧ a n=b.val*s*s
    have cases : ∃ᶠ n in atTop, A n ∨ (∃ x, B x n) ∨ ∃ b, C b n := by
      apply (freq.and_eventually ((expGrow.eventually_ge_atTop (m^3+1)).and (escape.eventually_ge_atTop (2^(m*m)+2)))).mono
      rintro n ⟨fixed,large,marks⟩
      have e := seed n
      rw [fixed] at e
      have ap : 0<a n := (by have h := (sample n).1; omega)
      have lp := min_le_left (p n) (r n)
      have lr := min_le_right (p n) (r n)
      rcases rigid_forms ap (pp n) (rp n) e (by omega) (by omega) (by omega) with ⟨one,shape⟩|⟨b,s,bp,mb,sp,os,ms,eq⟩|⟨b,s,bp,mb,sp,os,ms,eq⟩
      · exact Or.inl ⟨by simpa only [one,mul_one] using e,shape⟩
      · have lb := Nat.lt_two_pow_self (n := b)
        exact Or.inr (Or.inl ⟨⟨b,by omega⟩,bp,mb ▸ e,s,sp,os,mb ▸ ms,eq⟩)
      · have lb := Nat.lt_two_pow_self (n := b)
        exact Or.inr (Or.inr ⟨⟨b,by omega⟩,e,s,sp,os,ms,bp,mb,eq⟩)
    rcases frequently_or_distrib.mp cases with haveA | more
    · obtain ⟨f,mono,ok⟩ := extraction_of_frequently_atTop haveA
      exact single c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) (liftStable f mono.tendsto_atTop)
        gain deficit rays ok (escape.comp mono.tendsto_atTop)
    rcases frequently_or_distrib.mp more with haveB|haveC
    · obtain ⟨x,hx⟩ := frequently_exists.mp haveB
      obtain ⟨f,mono,ok⟩ := extraction_of_frequently_atTop hx
      exact mixed c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) (liftStable f mono.tendsto_atTop)
        gain deficit rays ⟨x.val,(ok 0).1,fun n => (ok n).2⟩ (escape.comp mono.tendsto_atTop)
    · obtain ⟨b,hb⟩ := frequently_exists.mp haveC
      obtain ⟨f,mono,ok⟩ := extraction_of_frequently_atTop hb
      apply square c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) (liftStable f mono.tendsto_atTop)
        gain deficit rays _ (escape.comp mono.tendsto_atTop)
      refine ⟨m,b.val,?_⟩
      intro n
      obtain ⟨e,s,sp,os,ls,bp,mb,eq⟩ := ok n
      have hs : 3 ≤ s := by have h := sp.two_le; obtain ⟨k,hk⟩ := os; omega
      have seed' : 2^(b.val*s*s)+1=p (f n)*r (f n)*m := eq ▸ e
      have formula := two_large_layers bp sp os hs sp os hs ls (pp _) (rp _) ls seed'
      refine ⟨e,s,sp,os,ls,bp,mb,eq,formula.2,?_⟩
      intro hit
      change 27 ∣ (2^(a (f n))+1)*(1+p (f n))*(1+r (f n))
      rw [eq]
      exact ternary_cost bp sp os hs (pp _) (rp _) ls seed' hit
  · have grows : Tendsto M atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      have all := (eventually_all_finset (range k)).mpr (fun j _ => not_frequently.mp (fun hj => constant ⟨j,hj⟩))
      filter_upwards [all] with n hn
      by_contra! low
      exact hn (M n) (mem_range.mpr low) rfl
    apply third c a S p r L co kernel sample stable gain deficit rays _ escape
    intro k
    filter_upwards [grows.eventually_ge_atTop (c*((range (k+1)).filter Nat.Prime).prod id+1)] with n hn
    have z := sample n
    have div := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (a := a n) (by omega : 0 < a n) co (S n) z.2.2.2.2.1
    exact extra_of_large co.pos z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1.symm
      (fun q m => (z.2.2.2.1 q m).1) ((dvd_mul_right _ _).trans div) (seed n) hn

end Proof
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
