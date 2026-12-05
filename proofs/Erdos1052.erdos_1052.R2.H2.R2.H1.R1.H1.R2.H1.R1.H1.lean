import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1
import Mathlib

/-!
# Infinite prime supports for two escaping core-hitting seeds

The proof has four parts. A valuation budget for each odd prime gives a
forest estimate and uniform control of the large-prime product. Pointwise
compactness then preserves the Euler product at the fixed rational target.
If there are only finitely many Mersenne primes, all but finitely many
vertices lie on disjoint binary prime chains. A single chain has irrational
product. Finally a fixed divisor of the core is used by an escaping marked
prime infinitely often, so every finite part of the limit leaves a strict
deficit in that prime's valuation.

Credit: @manolosake. The core-hitting distinction is due to @DPS0340 and
the two-seed reduction to @eltociear. The unitary power-of-two factorization
is @Progren's lemma from the accepted reduction Erdos1052.R2.H2.R3.H1.R1.
The finite forcing work builds on @edzhuang and the forest discussion with
@sobrien032. The finite prime-chain method is due to S. W. Graham, Fibonacci
Quarterly 27 (1989), 317–322.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open ArithmeticFunction

/-- Factorization of `σ*(2^a * c)` for positive `a` and odd `c`. -/
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

/-- Unitary divisor sum. -/
def sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)

def shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)

def y42 (D : Finset ℕ) : ℕ := ∏ q ∈ D, q

/-- The hypotheses retained from an actual balanced completion. -/
structure Completion (a c : ℕ) (S : Finset ℕ) : Prop where
  core_pos : 0 < c
  primes : ∀ p ∈ S, p.Prime ∧ ¬p ∣ c
  balance : (2 ^ a + 1) * sigma c * shifts S = 2 * (2 ^ a * c) * y42 S

theorem completion_of_balance {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2 ^ a * c)
    (hb : sigma (2 ^ a * c) * shifts S = 2 * (2 ^ a * c) * y42 S) :
    Completion a c S := by
  refine ⟨hc.pos, fun p hp => ⟨(hS p hp).1, fun h => (hS p hp).2 (dvd_mul_of_dvd_right h _)⟩, ?_⟩
  unfold sigma at hb ⊢
  rwa [sigma_power_two_times ha hc] at hb

variable {a c : ℕ} {S D : Finset ℕ}

theorem y31 (H : Completion a c S) (hD : D ⊆ S) :
    sigma c * shifts D ∣ 2 * (2 ^ a * c) * y42 S := by
  rw [← H.balance, mul_assoc]
  apply dvd_mul_of_dvd_right
  exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset D S (fun q => 1 + q) hD)

private theorem two_power_factorization (a p : ℕ) (hp : p ≠ 2) :
    (2 ^ a).factorization p = 0 := by
  simp [Nat.prime_two.factorization_pow, Ne.symm hp]

/-- At any odd prime the right-hand side contains the core valuation and at
most one extra factor, present precisely when the prime belongs to the support. -/
theorem odd_valuation (H : Completion a c S) {p : ℕ} (h2 : p ≠ 2) :
    (2 * (2 ^ a * c) * y42 S).factorization p =
      c.factorization p + if p ∈ S then 1 else 0 := by
  have hn : y42 S ≠ 0 := (Finset.prod_pos fun q hq => (H.primes q hq).1.pos).ne'
  have hc := H.core_pos.ne'
  have hz : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hprod : (y42 S).factorization p = if p ∈ S then 1 else 0 := by
    unfold y42
    rw [Nat.factorization_prod_apply (fun q hq => (H.primes q hq).1.ne_zero)]
    calc
      ∑ q ∈ S, q.factorization p = ∑ q ∈ S, (if q = p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(H.primes q hq).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero hz hc)) hn,
    Nat.factorization_mul (by decide) (mul_ne_zero hz hc), Nat.factorization_mul hz hc]
  simp only [Finsupp.add_apply, two_power_factorization a p h2, hprod,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm h2), zero_add]

private theorem rhs_ne_zero (H : Completion a c S) :
    2 * (2 ^ a * c) * y42 S ≠ 0 := by
  have hc := H.core_pos
  have hS : 0 < y42 S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  positivity

/-- An odd prime outside the core which divides a forced product must be in S. -/
theorem forced_prime (H : Completion a c S) (hD : D ⊆ S) {p : ℕ}
    (hp : p.Prime) (h2 : p ≠ 2) (hc : ¬p ∣ c) (h : p ∣ sigma c * shifts D) : p ∈ S := by
  have hval := hp.factorization_pos_of_dvd (rhs_ne_zero H) (h.trans (y31 H hD))
  rw [odd_valuation H h2, Nat.factorization_eq_zero_of_not_dvd hc, zero_add] at hval
  split at hval <;> simp_all

/-- The residual abundancy ratio is strictly above one at every forced subset. -/
theorem strict_ratio (H : Completion a c S) (hD : D ⊆ S) :
    sigma c * shifts D < 2 * c * y42 D := by
  let T := S \ D
  have hs : shifts T * shifts D = shifts S := Finset.prod_sdiff hD
  have hp : y42 T * y42 D = y42 S := Finset.prod_sdiff hD
  have hle : y42 T ≤ shifts T := Finset.prod_le_prod' fun q _ => by omega
  have hpos : 0 < shifts T := Finset.prod_pos fun q _ => by omega
  have hF : 0 < sigma c * shifts D := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  have balance :
      (2 ^ a + 1) * (sigma c * shifts D) * shifts T =
        2 ^ a * (2 * c * y42 D) * y42 T := by
    calc
      _ = (2 ^ a + 1) * sigma c * (shifts T * shifts D) := by ring
      _ = 2 * (2 ^ a * c) * y42 S := hs ▸ H.balance
      _ = _ := by rw [← hp]; ring
  by_contra! hbad
  have contra : 2 ^ a * (2 * c * y42 D) * y42 T <
      (2 ^ a + 1) * (sigma c * shifts D) * shifts T := by
    calc
      _ ≤ 2 ^ a * (sigma c * shifts D) * shifts T :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hbad) hle
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hF) hpos
  omega

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

/-- Cancel the factors of an arbitrary known subset of a balancing support. -/
theorem strip_forced_balance {a c n d : ℕ} {D S : Finset ℕ} (H : Completion a c S)
    (hd : D ⊆ S) (eqn : n*(2*c*y42 D) = d*(sigma c*shifts D)) :
    (2^a+1)*n*shifts (S \ D) = 2^a*d*y42 (S \ D) := by
  let T := S \ D
  have hs : shifts T * shifts D = shifts S := Finset.prod_sdiff hd
  have hp : y42 T * y42 D = y42 S := Finset.prod_sdiff hd
  let F := sigma c * shifts D
  let P := 2*c*y42 D
  have hF : 0 < F := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  have base : (2^a+1)*F*shifts T = 2^a*P*y42 T := by
    calc
      _ = (2^a+1)*sigma c*(shifts T*shifts D) := by dsimp [F]; ring
      _ = 2*(2^a*c)*y42 S := hs ▸ H.balance
      _ = _ := by rw [← hp]; dsimp [P]; ring
  have eqn' : n*P = d*F := eqn
  apply Nat.eq_of_mul_eq_mul_left hF
  calc
    _ = n*((2^a+1)*F*shifts T) := by ring
    _ = 2^a*(n*P)*y42 T := by rw [base]; ring
    _ = _ := by rw [eqn']; ring

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

theorem finite_geometric (E : Finset ℕ) : (∑ k ∈ E, (1/2 : ℚ)^k) ≤ 2 := by
  let n := E.sup id + 1
  have sub : E ⊆ Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  have sum_eq (j : ℕ) : (∑ k ∈ Finset.range j, (1/2 : ℚ)^k) = 2 - 2*(1/2 : ℚ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (1/2 : ℚ)^k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [sum_eq]
      have h : 0 ≤ (1/2 : ℚ)^n := by positivity
      linarith

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

theorem y27 {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q := by
  let b := ordCompl[2] (1+q)
  have hb : b ≠ 1 := by
    intro hx
    apply hnot
    refine ⟨(1+q).factorization 2, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^((1+q).factorization 2) * b = 1+q at h
    simpa [hx] using h.symm
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
  refine ⟨p, hp, ?_, hpb.trans (Nat.ordCompl_dvd _ _)⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0) hpb

theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

def y28 (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

variable (w : ℕ → ℚ)

theorem y16 (hw : ∀ n, 1 ≤ w n) (n : ℕ) : 1 ≤ y28 w n := by
  unfold y28
  induction n.primeFactorsList with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) ih

theorem y22 {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    y28 w (x*y) = y28 w x * y28 w y := by
  have h := ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  simpa [y28] using h

theorem y15 (hw : ∀ n, 1 ≤ w n) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    y28 w x ≤ y28 w y := by
  obtain ⟨k,rfl⟩ := hd
  rw [y22 w (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (zero_le_one.trans (y16 w hw x)) (y16 w hw k)

theorem y18 {p : ℕ} (hp : Nat.Prime p) : y28 w p = w p := by
  simp [y28, Nat.primeFactorsList_prime hp]

theorem y28.two_pow (h2 : w 2 = 1) (a : ℕ) : y28 w (2^a) = 1 := by
  simp [y28, Nat.prime_two.primeFactorsList_pow, h2]

theorem y20 (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ q ∈ T, 0 < f q) :
    y28 w (∏ q ∈ T, f q) = ∏ q ∈ T, y28 w (f q) := by
  induction T using Finset.induction_on with
  | empty => simp [y28]
  | @insert q T hq ih =>
    have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      y22 w (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def y36 (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = y36 q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, y36]
  field_simp

noncomputable def y45 (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter fun q => ∃ k : ℕ, 1+q=2^k

theorem y34 {T : Finset ℕ} {q : ℕ} :
    q ∈ y45 T ↔ q ∈ T ∧ ∃ k : ℕ, 1+q=2^k := by
  classical
  simp [y45]

/-- Any prime potential compatible with the nonterminal shifts gives a residual bound.
The weights of the Mersenne terminals are counted separately. -/
theorem weighted_residual_majorant (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (hw2 : w 2 = 1)
    {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*y42 T)
    (hnon : ∀ q ∈ T, (¬∃ k : ℕ, 1+q = 2^k) →
      abundance q*w q ≤ y28 w (1+q)) :
    (∏ q ∈ T, abundance q) ≤ y28 w C *
      ∏ q ∈ y45 T, (abundance q*w q) := by
  classical
  let W := ∏ q ∈ T, w q
  have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (hw q)
  let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
  let Z := ∏ q ∈ L, (abundance q*w q)
  have pos (q : ℕ) : 0 ≤ abundance q*w q :=
    mul_nonneg (by unfold abundance; positivity) (zero_le_one.trans (hw q))
  have hz : 0 ≤ Z := Finset.prod_nonneg fun q _ => pos q
  have point (q : ℕ) (hq : q ∈ T) :
      abundance q*w q ≤ y28 w (1+q) *
        (if (∃ k : ℕ, 1+q=2^k) then abundance q*w q else 1) := by
    by_cases hf : ∃ k : ℕ, 1+q=2^k
    · rw [if_pos hf]
      exact le_mul_of_one_le_left (pos q) (y16 w hw _)
    · simpa [hf] using hnon q hq hf
  have hpoint := Finset.prod_le_prod (s := T) (fun q _ => pos q) point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter] at hpoint
  have hsh := y20 w T (fun q => 1+q) (by intros; omega)
  have hsup := y20 w T (fun q => q) (fun q hq => (hp q hq).1.pos)
  have hpr : y28 w (y42 T) = W := by
    refine hsup.trans (Finset.prod_congr rfl ?_)
    exact fun q hq => y18 w (hp q hq).1
  have hn : y42 T ≠ 0 := (Finset.prod_pos fun q hq => (hp q hq).1.pos).ne'
  have upper := y15 w hw (mul_ne_zero (mul_ne_zero (by positivity) hc) hn) hd
  rw [y22 w (mul_ne_zero (by positivity) hc) hn, y22 w (by positivity) hc,
    y28.two_pow w hw2, one_mul, hpr] at upper
  change (∏ q ∈ T, abundance q)*W ≤ (∏ q ∈ T, y28 w (1+q))*Z at hpoint
  rw [← hsh] at hpoint
  have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
  have hcancel : (∏ q ∈ T, abundance q)*W ≤ (y28 w C*Z)*W := by
    simpa only [mul_right_comm (y28 w C) W Z] using final
  exact le_of_mul_le_mul_right hcancel hW

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

private def loss (q : ℕ) : ℚ := 2/((q:ℚ)+1)

private theorem loss_sum (L : Finset ℕ) (K : ℕ)
    (form : ∀ q ∈ L, ∃ k : ℕ, 1+q=2^k) (large : ∀ q ∈ L, 2^K ≤ 1+q) :
    (∑ q ∈ L, loss q) ≤ 4/(2:ℚ)^K := by
  classical
  let exp (q : ℕ) := if h : q ∈ L then Classical.choose (form q h) else 0
  have eqn (q : ℕ) (hq : q ∈ L) : 1+q=2^(exp q) := by
    simpa [exp, hq] using Classical.choose_spec (form q hq)
  have ge (q : ℕ) (hq : q ∈ L) : K ≤ exp q := by
    by_contra! ht
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) ht
    have he := eqn q hq
    have hl := large q hq
    omega
  let f (q : ℕ) := exp q - K
  have inj : Set.InjOn f (L : Set ℕ) := by
    intro q hq r hr h
    have h₁ := ge q hq
    have h₂ := ge r hr
    have he : exp q = exp r := by dsimp [f] at h; omega
    have hq' := eqn q hq
    have hr' := eqn r hr
    rw [he] at hq'
    omega
  have val (q : ℕ) (hq : q ∈ L) : loss q = (2/(2:ℚ)^K)*(1/2 : ℚ)^(f q) := by
    have he : (q:ℚ)+1 = (2:ℚ)^(exp q) := by
      rw [add_comm]
      exact_mod_cast eqn q hq
    have hk : exp q = K + f q := by have h := ge q hq; dsimp [f]; omega
    rw [loss, he, hk, pow_add, div_pow, one_pow]
    field_simp
  calc
    _ = ∑ q ∈ L, (2/(2:ℚ)^K)*(1/2 : ℚ)^(f q) := Finset.sum_congr rfl val
    _ = (2/(2:ℚ)^K)*∑ k ∈ L.image f, (1/2 : ℚ)^k := by rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ (2/(2:ℚ)^K)*2 := mul_le_mul_of_nonneg_left (finite_geometric (L.image f)) (by positivity)
    _ = _ := by ring

private theorem complement_product (L : Finset ℕ) (hpos : ∀ q ∈ L, 2 ≤ q) :
    1 - ∑ q ∈ L, loss q ≤ ∏ q ∈ L, (1-loss q) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast hpos q (Finset.mem_insert_self ..)
    have hv : 0 ≤ loss q := by unfold loss; positivity
    have hu : loss q ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hs : 0 ≤ ∑ p ∈ T, loss p := Finset.sum_nonneg fun p _ => by unfold loss; positivity
    have ht := ih (fun p h => hpos p (Finset.mem_insert_of_mem h))
    have h := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu)
    nlinarith [mul_nonneg hv hs]

/-- For terminal primes above a binary cutoff, this bound tends to one
independently of the cardinality of the support. -/
theorem terminal_cutoff_product (L : Finset ℕ) (K : ℕ) (pr : ∀ q ∈ L, Nat.Prime q)
    (form : ∀ q ∈ L, ∃ k : ℕ, 1+q=2^k) (large : ∀ q ∈ L, 2^K ≤ 1+q) :
    (∏ q ∈ L, y36 q)*(1-4/(2:ℚ)^K) ≤ 1 := by
  have hsum := loss_sum L K form large
  have hprod := complement_product L (fun q hq => (pr q hq).two_le)
  have hlow : 1-4/(2:ℚ)^K ≤ ∏ q ∈ L, (1-loss q) := by linarith
  have hpos (q : ℕ) (hq : q ∈ L) : 0 ≤ y36 q := by
    have hn : (2:ℚ) ≤ q := by exact_mod_cast (pr q hq).two_le
    exact div_nonneg (by positivity) (by linarith)
  have heq : (∏ q ∈ L, y36 q)*(∏ q ∈ L, (1-loss q)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro q hq
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast (pr q hq).two_le
    unfold y36 loss
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith, show (q:ℚ)+1 ≠ 0 by linarith]
    ring
  have h := mul_le_mul_of_nonneg_left hlow (Finset.prod_nonneg hpos)
  rwa [heq] at h

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open scoped BigOperators

theorem abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
    (∏ q ∈ T, abundance q)*(y42 T : ℚ) = (shifts T : ℚ) := by
  unfold y42 shifts
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
  unfold abundance
  field_simp
  ring

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

private theorem weighted_slots (w : ℕ → ℚ) (g : ℚ) (hg : 0 ≤ g)
    (hw : ∀ q, 0 ≤ w q) (cap : ∀ q, w q*g ≤ 1) (l : List ℕ) :
    (l.map w).prod*g^l.length ≤ 1 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      _ = (w q*g)*((l.map w).prod*g^l.length) := by ring
      _ ≤ 1*1 := mul_le_mul (cap q) ih
        (mul_nonneg (List.prod_nonneg (by simpa using fun p (_ : p ∈ l) => hw p)) (pow_nonneg hg _))
        (by norm_num)
      _ = 1 := by ring

theorem uniform_forest_tail {a P K : ℕ} {T : Finset ℕ} (hP : 0<P)
    (pr : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2) (hdiv : shifts T ∣ 2^a*P*y42 T)
    (h4 : 4 < 2^K) (large : ∀ q ∈ T, 2^K ≤ 1+q) :
    (∏ q ∈ T, abundance q)*(1-(2*(P.primeFactorsList.length:ℚ)+4)/(2:ℚ)^K) ≤ 1 := by
  classical
  let d := (2:ℚ)^K
  let g := 1-2/d
  let u := 1/g
  let w (q : ℕ) := min (potential q) u
  have hd : (4:ℚ) < d := by dsimp only [d]; exact_mod_cast h4
  have hd0 : 0<d := by linarith
  have h2 : 2/d < 1 := by apply (div_lt_iff₀ hd0).mpr; linarith
  have hg : 0<g := by dsimp [g]; linarith
  have hg1 : g ≤ 1 := sub_le_self _ (by positivity)
  have hu : 1 ≤ u := (le_div_iff₀ hg).mpr (by simpa using hg1)
  have hw (q : ℕ) : 1 ≤ w q := le_min (potential_ge_one _) hu
  have hw2 : w 2 = 1 := le_antisymm (min_le_left _ _) (hw 2)
  have apos (q : ℕ) : 0 ≤ abundance q := by unfold abundance; positivity
  have htail : 0 ≤ 1-4/d := by
    have := (div_le_iff₀ hd0).mpr (show (4:ℚ) ≤ 1*d by linarith)
    linarith
  have hgd : g*d = d-2 := by dsimp [g]; field_simp
  have charge (q : ℕ) (hq : q ∈ T) : abundance q*w q ≤ y36 q := by
    have pq := pr q hq
    have q2 : 2<q := by have h := pq.1.two_le; have h' := pq.2; omega
    rw [← charge_eq q2]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) (apos q)
  have hchild (q : ℕ) (hq : q ∈ T) (r : ℕ) (rp : r.Prime) (ro : r ≠ 2) (hr : r ∣ 1+q) :
      abundance q*w q ≤ w r := by
    have pq := pr q hq
    have q2 : 2<q := by have h := pq.1.two_le; have h' := pq.2; omega
    have r2 : 2<r := by have h := rp.two_le; omega
    refine le_min ?_ ((charge q hq).trans ?_)
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (apos q)).trans
        (charge_le_at_floor q2 r2 (child_size pq.1 pq.2 rp ro hr))
    · apply (le_div_iff₀ hg).mpr
      apply (le_of_mul_le_mul_right · hd0)
      rw [mul_assoc, hgd, one_mul, y36, div_mul_eq_mul_div]
      have qreal : (2:ℚ)<q := by exact_mod_cast q2
      have hl : d ≤ 1+(q:ℚ) := by dsimp only [d]; exact_mod_cast large q hq
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith
  have nonterm (q : ℕ) (hq : q ∈ T) (hn : ¬∃ k : ℕ, 1+q=2^k) :
      abundance q*w q ≤ y28 w (1+q) := by
    obtain ⟨r,rp,ro,rr⟩ := y27 hn
    exact ((hchild q hq r rp ro rr).trans_eq (y18 w rp).symm).trans
      (y15 w hw (by omega) rr)
  have hmain := weighted_residual_majorant w hw hw2 hP.ne' pr hdiv nonterm
  let N := P.primeFactorsList.length
  let Z := ∏ q ∈ y45 T, (abundance q*w q)
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun q _ => mul_nonneg (apos q) (zero_le_one.trans (hw q))
  have ht := terminal_cutoff_product (y45 T) K
    (fun q h => (pr q (y34.mp h).1).1) (fun _ h => (y34.mp h).2)
    (fun q h => large q (y34.mp h).1)
  have hprod : Z ≤ ∏ q ∈ y45 T, y36 q := by
    apply Finset.prod_le_prod (fun q _ => mul_nonneg (apos q) (zero_le_one.trans (hw q)))
    exact fun q h => charge q (y34.mp h).1
  have hterm : Z*(1-4/d) ≤ 1 := (mul_le_mul_of_nonneg_right hprod htail).trans ht
  have hslot : y28 w P*g^N ≤ 1 := weighted_slots w g hg.le
    (fun q => zero_le_one.trans (hw q)) (fun q => (le_div_iff₀ hg).mp (min_le_right ..)) _
  have hall : (∏ q ∈ T, abundance q)*(g^N*(1-4/d)) ≤ 1 := calc
    _ ≤ (y28 w P*Z)*(g^N*(1-4/d)) :=
      mul_le_mul_of_nonneg_right hmain (mul_nonneg (pow_nonneg hg.le _) htail)
    _ = (y28 w P*g^N)*(Z*(1-4/d)) := by ring
    _ ≤ 1*1 := mul_le_mul hslot hterm (mul_nonneg hZ htail) (by norm_num)
    _ = 1 := by ring
  have hbern : 1-(N:ℚ)*(2/d) ≤ g^N := by
    have h := one_add_mul_le_pow (a := -(2/d)) (by linarith : -(2:ℚ) ≤ -(2/d)) N
    simpa only [g, sub_eq_add_neg, mul_neg] using h
  have hlow : 1-(2*(N:ℚ)+4)/d ≤ g^N*(1-4/d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hbern htail)
    have hcross : 0 ≤ (N:ℚ)*(2/d)*(4/d) := by positivity
    ring_nf at hcross ⊢
    linarith
  exact (mul_le_mul_of_nonneg_left hlow (Finset.prod_nonneg fun q _ => apos q)).trans hall

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

theorem support_factor_count {D : Finset ℕ} (pr : ∀ q ∈ D, q.Prime) :
    (y42 D).primeFactorsList.length = D.card := by
  induction D using Finset.induction_on with
  | empty => simp [y42]
  | @insert q T hq ih =>
    have ht (p : ℕ) (hp : p ∈ T) := pr p (Finset.mem_insert_of_mem hp)
    have pq := pr q (Finset.mem_insert_self ..)
    have hp : 0 < y42 T := Finset.prod_pos fun p h => (ht p h).pos
    have he : y42 (insert q T) = q*y42 T := by simp [y42, hq]
    rw [he, (Nat.perm_primeFactorsList_mul pq.ne_zero hp.ne').length_eq, List.length_append,
      Nat.primeFactorsList_prime pq, ih ht, Finset.card_insert_of_notMem hq]
    simp [Nat.add_comm]

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

def y41 (S : Finset ℕ) (K : ℕ) : Finset ℕ := S.filter fun p => 2^K ≤ p

noncomputable def dyadicLoss (c K : ℕ) : ℝ :=
  (2*((2*c).primeFactorsList.length + (Nat.primeCounting (2^K):ℝ))+4)/(2:ℝ)^K

theorem y7 {a c K : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ho : ∀ q ∈ S, q ≠ 2) (hk : 4 < 2^K) :
    (∏ q ∈ y41 S K, abundance q)*(1-
      (2*((2*c).primeFactorsList.length+(Nat.primeCounting (2^K):ℚ))+4)/(2:ℚ)^K) ≤ 1 := by
  let D := S.filter fun q => q < 2^K
  let P := 2*c*y42 D
  have hD : D ⊆ S := Finset.filter_subset _ _
  have he : S\D = y41 S K := by
    ext q
    by_cases hs : q ∈ S <;> simp [D, y41, hs]
  have hP : 0<P := Nat.mul_pos (Nat.mul_pos (by decide) H.core_pos)
    (Finset.prod_pos fun q h => (H.primes q (hD h)).1.pos)
  have hs : (2^a+1)*(sigma c*shifts D)*shifts (S\D) = 2^a*P*y42 (S\D) :=
    strip_forced_balance H hD (by dsimp [P]; ring)
  have hd : shifts (S\D) ∣ 2^a*P*y42 (S\D) := hs ▸ dvd_mul_left _ _
  have tail := uniform_forest_tail hP
    (fun q h => ⟨(H.primes q (Finset.sdiff_subset h)).1,ho q (Finset.sdiff_subset h)⟩)
    hd hk (fun q h => by rw [he] at h; have hl := (Finset.mem_filter.mp h).2; omega)
  rw [he] at tail
  have hcount : D.card ≤ Nat.primeCounting (2^K) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hq).2.le,(H.primes q (hD hq)).1⟩
  have hp : 0 < y42 D := Finset.prod_pos fun q h => (H.primes q (hD h)).1.pos
  have n2 : 2*c ≠ 0 := by have h := H.core_pos; positivity
  have hslots : P.primeFactorsList.length ≤ (2*c).primeFactorsList.length+Nat.primeCounting (2^K) := by
    dsimp [P]
    rw [(Nat.perm_primeFactorsList_mul n2 hp.ne').length_eq, List.length_append,
      support_factor_count (fun q h => (H.primes q (hD h)).1)]
    omega
  have hc' : (P.primeFactorsList.length:ℚ) ≤ (2*c).primeFactorsList.length+(Nat.primeCounting (2^K):ℚ) := by
    exact_mod_cast hslots
  apply le_trans _ tail
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun q _ => by unfold abundance; positivity)
  gcongr

theorem dyadic_prime_density :
    Tendsto (fun K : ℕ => (Nat.primeCounting (2^K):ℝ)/(2:ℝ)^K) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hlog := Real.tendsto_log_atTop.comp ht
  have hupper : Tendsto (fun K : ℕ => (Real.log 4+1)/Real.log ((2:ℝ)^K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))] with K h
    have hf : ⌊(2:ℝ)^K⌋₊ = 2^K := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
      exact Nat.floor_natCast _
    rw [hf] at h
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^K)).mpr
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

theorem dyadicLoss_tendsto (c : ℕ) : Tendsto (dyadicLoss c) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hf : Tendsto (fun K : ℕ => (2*((2*c).primeFactorsList.length:ℝ)+4)/(2:ℝ)^K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hg := hf.add (dyadic_prime_density.const_mul 2)
  simp only [mul_zero, add_zero] at hg
  apply hg.congr
  intro K
  unfold dyadicLoss
  ring

/-- For every fixed core and error tolerance, a single dyadic cutoff works
simultaneously for all exponents and all balanced simple supports. -/
theorem uniform_abundancy_tail (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ {a : ℕ} {S : Finset ℕ}, Completion a c S →
      (∀ q ∈ S, q ≠ 2) → ((∏ q ∈ y41 S K, abundance q : ℚ):ℝ) ≤ 1+ε := by
  have he : 0 < 1+ε := by linarith
  have bound := (tendsto_order.mp (dyadicLoss_tendsto c)).2 (ε/(1+ε)) (div_pos hε he)
  filter_upwards [bound, eventually_ge_atTop 3] with K hδ hK
  intro a S H ho
  have hk : 4 < 2^K := (by decide : 4 < 2^3).trans_le (Nat.pow_le_pow_right (by decide) hK)
  have hq := y7 H ho hk
  have hr : ((∏ q ∈ y41 S K, abundance q : ℚ):ℝ)*(1-dyadicLoss c K) ≤ 1 := by
    unfold dyadicLoss
    have lifted := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at lifted ⊢
    exact lifted
  have hδ' := (lt_div_iff₀ he).mp hδ
  have hp : 0 < 1-dyadicLoss c K := by
    have hsmall : ε/(1+ε)<1 := (div_lt_iff₀ he).mpr (by linarith)
    linarith
  apply (le_of_mul_le_mul_right · hp)
  exact hr.trans (by nlinarith)

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

def y30 (S : ℕ → Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ p, ∀ᶠ n in atTop, p ∈ S n ↔ p ∈ L

theorem exists_stable_subsequence (S : ℕ → Finset ℕ) :
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ y30 (S ∘ φ) L := by
  let x (n p : ℕ) : Bool := decide (p ∈ S n)
  obtain ⟨l,φ,hφ,h⟩ := CompactSpace.tendsto_subseq x
  refine ⟨{p | l p = true},φ,hφ,?_⟩
  intro p
  have hp := tendsto_pi_nhds.mp h p
  rw [nhds_discrete Bool, tendsto_pure] at hp
  filter_upwards [hp] with n hn
  change decide (p ∈ S (φ n)) = l p at hn
  change p ∈ S (φ n) ↔ l p = true
  rw [← hn]
  simp

theorem y19 {S : ℕ → Finset ℕ} {L : Set ℕ}
    (h : y30 S L) (D : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ p ∈ D, p ∈ S n ↔ p ∈ L :=
  (eventually_all_finset D).mpr fun p _ => h p

theorem y24 {S : ℕ → Finset ℕ} {L : Set ℕ}
    (h : y30 S L) {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) :
    ∀ᶠ n in atTop, D ⊆ S n := by
  filter_upwards [y19 h D] with n hn
  exact fun p hp => (hn p hp).mpr (hD hp)

noncomputable def y38 (L : Set ℕ) (K : ℕ) : Finset ℕ := by
  classical exact (Finset.range (2^K)).filter (· ∈ L)

theorem stable_prefix {S : ℕ → Finset ℕ} {L : Set ℕ} (h : y30 S L) (K : ℕ) :
    ∀ᶠ n in atTop, (S n).filter (· < 2^K) = y38 L K := by
  classical
  filter_upwards [y19 h (Finset.range (2^K))] with n hn
  ext p
  by_cases hp : p < 2^K
  · simp [y38,hp,hn p (Finset.mem_range.mpr hp)]
  · simp [y38,hp]

theorem stable_strict_ratio {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (h : y30 S L)
    {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) :
    sigma c * shifts D < 2*c*y42 D := by
  obtain ⟨n, hn⟩ := (y24 h hD).exists
  exact strict_ratio (H n) hn

theorem stable_forced_prime {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (h : y30 S L) {D : Finset ℕ}
    (hD : (D : Set ℕ) ⊆ L) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hc : ¬p ∣ c)
    (hd : p ∣ sigma c * shifts D) : p ∈ L := by
  obtain ⟨n,hn,hm⟩ := ((y24 h hD).and (h p)).exists
  exact hm.mp (forced_prime (H n) hn hp ho hc hd)

theorem stable_odd_capacity {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    [DecidablePred (· ∈ L)] (H : ∀ n, Completion (a n) c (S n)) (h : y30 S L)
    {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) {p : ℕ} (ho : p ≠ 2) :
    (sigma c * shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0 := by
  obtain ⟨n,hn,hm⟩ := ((y24 h hD).and (h p)).exists
  have hc := (H n).core_pos
  have hs : 0 < y42 (S n) := Finset.prod_pos fun q hq => ((H n).primes q hq).1.pos
  have hp : sigma c * shifts D ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have hv := (Nat.factorization_le_iff_dvd hp (by positivity)).mpr (y31 (H n) hn)
  simpa only [odd_valuation (H n) ho, hm] using hv p

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

noncomputable def y37 (D : Finset ℕ) : ℝ := ((∏ q ∈ D, abundance q : ℚ) : ℝ)

noncomputable def y48 (c : ℕ) : ℝ := 2*(c:ℝ)/(sigma c:ℝ)

private theorem sigma_pos (c : ℕ) : 0 < sigma c :=
  Finset.prod_pos fun q hq => by omega

theorem realAbundancy_nonneg (D : Finset ℕ) : 0 ≤ y37 D := by
  unfold y37
  exact_mod_cast Finset.prod_nonneg (s := D) (f := abundance) (fun q _ => by unfold abundance; positivity)

theorem y23 {D : Finset ℕ} (pos : ∀ q ∈ D, 0 < q) :
    y37 D = (shifts D : ℝ) / (y42 D : ℝ) := by
  have hp : 0 < y42 D := Finset.prod_pos pos
  apply (eq_div_iff (by exact_mod_cast hp.ne' : (y42 D : ℝ) ≠ 0)).mpr
  have hr := congrArg (fun x : ℚ => (x:ℝ)) (abundance_times_support pos)
  simpa only [y37,Rat.cast_mul,Rat.cast_natCast] using hr

theorem completion_abundancy {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) :
    y37 S = y48 c * (1 - 1/((2:ℝ)^a+1)) := by
  have pos (q : ℕ) (hq : q ∈ S) := (H.primes q hq).1.pos
  have hsp : 0 < y42 S := Finset.prod_pos pos
  have hn : (y42 S : ℝ) ≠ 0 := by exact_mod_cast hsp.ne'
  have hs : (sigma c : ℝ) ≠ 0 := by exact_mod_cast (sigma_pos c).ne'
  have hx : (2:ℝ)^a+1 ≠ 0 := by positivity
  have hb : ((2:ℝ)^a+1)*(sigma c:ℝ)*(shifts S:ℝ) =
      2*((2:ℝ)^a*(c:ℝ))*(y42 S:ℝ) := by exact_mod_cast H.balance
  rw [y23 pos, y48]
  field_simp [hn,hs,hx]
  nlinarith only [hb]

theorem y12 {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => y37 (S n)) atTop (𝓝 (y48 c)) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp ha
  have hd : Tendsto (fun n => (2:ℝ)^(a n)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change (2:ℝ)^(a n) ≤ _; linarith) ht
  have hr : Tendsto (fun n => (1:ℝ)/((2:ℝ)^(a n)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hone.sub hr).const_mul (y48 c)
  simp only [sub_zero,mul_one] at h
  exact h.congr fun n => (completion_abundancy (H n)).symm

theorem split_realAbundancy (S : Finset ℕ) (K : ℕ) :
    y37 (S.filter (· < 2^K)) * y37 (y41 S K) = y37 S := by
  unfold y37 y41
  rw [← Rat.cast_mul]
  exact congrArg (fun x : ℚ => (x:ℝ)) (by
    simpa only [not_lt] using Finset.prod_filter_mul_prod_filter_not S (· < 2^K) abundance)

theorem y17 {c : ℕ} {D : Finset ℕ}
    (pos : ∀ p ∈ D, 0 < p) (hn' : sigma c*shifts D < 2*c*y42 D) :
    y37 D < y48 c := by
  have hp : 0 < y42 D := Finset.prod_pos pos
  rw [y23 pos, y48]
  apply (div_lt_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast sigma_pos c)).mpr
  rw [Nat.mul_comm (sigma c)] at hn'
  exact_mod_cast hn'
theorem y21 {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (h : y30 S L)
    {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) : y37 D < y48 c := by
  obtain ⟨n, hn⟩ := (y24 h hD).exists
  have pos (q : ℕ) (hq : q ∈ D) := ((H n).primes q (hn hq)).1.pos
  exact y17 pos (strict_ratio (H n) hn)

theorem y10 {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (ha : Tendsto a atTop atTop) (h : y30 S L) :
    Tendsto (fun K => y37 (y38 L K)) atTop (𝓝 (y48 c)) := by
  classical
  have hc : 0 < y48 c := by
    unfold y48
    have hp := (H 0).core_pos
    have hs := sigma_pos c
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (y48 c+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hεδ : δ*(y48 c+1)=ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [uniform_abundancy_tail c hδ] with K hur
  have hsub : (y38 L K : Set ℕ) ⊆ L := fun q hq => (Finset.mem_filter.mp hq).2
  have hlo := y21 H h hsub
  have hhi : y48 c ≤ y37 (y38 L K)*(1+δ) := by
    apply le_of_tendsto (y12 H ha)
    filter_upwards [stable_prefix h K] with n hn
    rw [← split_realAbundancy (S n) K, hn]
    exact mul_le_mul_of_nonneg_left (hur (H n) (ho n)) (realAbundancy_nonneg _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo.le)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo.le) hδ.le]

theorem finite_prefix_eventually_eq {L : Set ℕ} (hf : L.Finite) :
    ∀ᶠ K : ℕ in atTop, y38 L K = hf.toFinset := by
  classical
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  filter_upwards [ht.eventually (eventually_gt_atTop (hf.toFinset.sup id))] with K hK
  ext q
  constructor
  · intro hq
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hq).2
  · intro hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.le_sup (f := id) hq).trans_lt hK),
      hf.mem_toFinset.mp hq⟩

theorem stable_limit_infinite {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (ha : Tendsto a atTop atTop) (h : y30 S L) : L.Infinite := by
  intro hf
  have hconv := y10 H ho ha h
  have he : (fun K => y37 (y38 L K)) =ᶠ[atTop]
      (fun _ => y37 hf.toFinset) := (finite_prefix_eventually_eq hf).mono fun _ e =>
    congrArg y37 e
  have eq := tendsto_nhds_unique (hconv.congr' he) tendsto_const_nhds
  have lt := y21 H h (D := hf.toFinset) (fun _ hp => hf.mem_toFinset.mp hp)
  exact lt.ne eq.symm

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

open Classical in
structure LimitingSupport (c : ℕ) (L : Set ℕ) : Prop where
  infinite : L.Infinite
  primes : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c
  deficient : ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → sigma c*shifts D < 2*c*y42 D
  forced : ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c →
    p ∣ sigma c*shifts D → p ∈ L
  capacity : ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p ≠ 2 →
    (sigma c*shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0
  product : Tendsto (fun K => y37 (y38 L K)) atTop (𝓝 (y48 c))

theorem y13 {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (ha : Tendsto a atTop atTop) :
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ y30 (S ∘ φ) L ∧
      LimitingSupport c L := by
  classical
  obtain ⟨L,φ,hφ,h⟩ := exists_stable_subsequence S
  have H' (n : ℕ) : Completion ((a ∘ φ) n) c ((S ∘ φ) n) := H (φ n)
  have ho' (n q : ℕ) (h : q ∈ (S ∘ φ) n) : q ≠ 2 := ho (φ n) q h
  have ha' := ha.comp hφ.tendsto_atTop
  refine ⟨L,φ,hφ,h,stable_limit_infinite H' ho' ha' h,?_,?_,?_,?_,
    y10 H' ho' ha' h⟩
  · intro p hp
    obtain ⟨n,hn⟩ := (h p).exists
    have hm := hn.mpr hp
    exact ⟨((H' n).primes p hm).1,ho' n p hm,((H' n).primes p hm).2⟩
  · exact fun _ hD => stable_strict_ratio H' h hD
  · exact fun _ hD _ hp ho hc hd => stable_forced_prime H' h hD hp ho hc hd
  · exact fun _ hD _ ho => stable_odd_capacity H' h hD ho

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

private theorem y25 {i j d v : ℕ} (hlo : v < 2^i*d)
    (hhi : 2^j*d ≤ 2*v) : j ≤ i := by
  by_contra! h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
  have hm := Nat.mul_le_mul_right d hp
  rw [pow_succ] at hm
  nlinarith

theorem y5 {q e d : ℕ → ℕ} {v : ℕ}
    (pr : ∀ n, (q n).Prime) (ho : ∀ n, q n ≠ 2) (inc : StrictMono q)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n)
    (pos : ∀ n, 0 < d n) (lim : ∀ n, d n ≤ v)
    (remStep : ∀ n, d (n+1)+v = 2^(e n)*d n) : False := by
  classical
  have lower (n : ℕ) : v < 2^(e n)*d n := by rw [← remStep]; have := pos (n+1); omega
  have upper (n : ℕ) : 2^(e n)*d n ≤ 2*v := by rw [← remStep]; have := lim (n+1); omega
  have sameExp {n m : ℕ} (h : d n = d m) : e n = e m := by
    apply le_antisymm
    · exact y25 (lower m) (h ▸ upper n)
    · exact y25 (lower n) (h.symm ▸ upper m)
  have sameNext {n m : ℕ} (h : d n = d m) : d (n+1) = d (m+1) := by
    have hn := remStep n
    rw [sameExp h, h, ← remStep m] at hn
    omega
  have propagate {n m : ℕ} (h : d n = d m) (t : ℕ) : d (n+t) = d (m+t) := by
    induction t with
    | zero => exact h
    | succ t ih => exact sameNext ih
  obtain ⟨i,j,hij,hij'⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := d) (fun n => Finset.mem_range.mpr (show d n < v+1 by have := lim n; omega))
    (Finset.range (v+1)).finite_toSet
  let T := j-i
  have hT : 0 < T := Nat.sub_pos_of_lt hij
  have hfirst : d i = d (i+T) := by simpa [T,Nat.add_sub_of_le hij.le] using hij'
  have cycles (k : ℕ) : d i = d (i+k*T) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := propagate hfirst (k*T)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm T (k*T)] using ih.trans h
  let p := q i
  let : Fact (Nat.Prime p) := ⟨pr i⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    exact ho i ((Nat.prime_dvd_prime_iff_eq (pr i) Nat.prime_two).mp hd)
  have castStep (n : ℕ) : (q (n+1) : ZMod p) + 1 = (2 : ZMod p)^(e n)*(q n : ZMod p) := by
    exact_mod_cast congrArg (fun z : ℕ => (z : ZMod p)) (step n)
  have cancel {n m : ℕ} (h : d n = d m) (t : ℕ) :
      (q (n+t) : ZMod p) = (q (m+t) : ZMod p) → (q n : ZMod p) = (q m : ZMod p) := by
    induction t with
    | zero => exact id
    | succ t ih =>
      intro he
      apply ih
      apply mul_left_cancel₀ (pow_ne_zero (e (m+t)) htwo)
      rw [← sameExp (propagate h t), ← castStep (n+t), sameExp (propagate h t), ← castStep (m+t)]
      exact congrArg (· + 1) he
  let z (k : ℕ) : ZMod p := q (i+k*T)
  obtain ⟨k,l,hkl,hz⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := z)
    (fun _ => Set.mem_univ _) (Set.finite_univ : (Set.univ : Set (ZMod p)).Finite)
  let u := l-k
  have hu : 0<u := Nat.sub_pos_of_lt hkl
  have hl : u+k = l := Nat.sub_add_cancel hkl.le
  have idx : i+u*T+k*T = i+l*T := by rw [Nat.add_assoc, ← Nat.add_mul,hl]
  have hcast := cancel (cycles u) (k*T) (by simpa only [idx,z] using hz)
  have zero : (q (i+u*T) : ZMod p) = 0 := hcast.symm.trans (ZMod.natCast_self p)
  have dvd := (ZMod.natCast_eq_zero_iff _ p).mp zero
  have eq := (Nat.prime_dvd_prime_iff_eq (pr i) (pr (i+u*T))).mp dvd
  have hlt : i < i+u*T := Nat.lt_add_of_pos_right (Nat.mul_pos hu hT)
  exact (inc hlt).ne eq

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

def y46 (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2^(e n)*y46 e n

theorem chainScale_pos (e : ℕ → ℕ) (n : ℕ) : 0 < y46 e n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by positivity) ih

noncomputable def y47 (q e : ℕ → ℕ) (n : ℕ) : ℝ := (q n:ℝ)/(y46 e n:ℝ)

noncomputable def chainLower (q e : ℕ → ℕ) (n : ℕ) : ℝ := ((q n:ℝ)-1)/(y46 e n:ℝ)

private theorem chain_factor_two {e : ℕ → ℕ} (he : ∀ n, 0 < e n) (n : ℕ) : 2 ≤ 2^(e n) := by
  simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ e n from he n)

theorem chain_strictMono {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime) (he : ∀ n, 0 < e n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hf := Nat.mul_le_mul_right (q n) (chain_factor_two he n)
  have hp := (pr n).two_le
  have h := step n
  omega

theorem chain_intervals {q e : ℕ → ℕ} (he : ∀ n, 0 < e n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) :
    StrictAnti (y47 q e) ∧ Monotone (chainLower q e) := by
  have sc (n : ℕ) : (y46 e (n+1):ℝ) = (2:ℝ)^(e n)*(y46 e n:ℝ) := by
    simp [y46]
  have st (n : ℕ) : (q (n+1):ℝ)+1 = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
  have pos (n : ℕ) : (0:ℝ) < y46 e n := by exact_mod_cast chainScale_pos e n
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    apply (div_lt_div_iff₀ (pos (n+1)) (pos n)).mpr
    rw [sc]
    calc
      (q (n+1):ℝ)*(y46 e n:ℝ) < ((2:ℝ)^(e n)*(q n:ℝ))*(y46 e n:ℝ) :=
        mul_lt_mul_of_pos_right (by linarith [st n]) (pos n)
      _ = _ := by ring
  · apply monotone_nat_of_le_succ
    intro n
    apply (div_le_div_iff₀ (pos n) (pos (n+1))).mpr
    rw [sc]
    have hf : (2:ℝ) ≤ 2^(e n) := by exact_mod_cast chain_factor_two he n
    calc
      _ = (((q n:ℝ)-1)*(2:ℝ)^(e n))*(y46 e n:ℝ) := by ring
      _ ≤ ((q (n+1):ℝ)-1)*(y46 e n:ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hf,st n]) (pos n).le

theorem chain_lower_le_upper (q e : ℕ → ℕ) (n : ℕ) :
    chainLower q e n ≤ y47 q e n :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem y3 {q e : ℕ → ℕ}
    (pr : ∀ n, (q n).Prime) (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (u v : ℕ) (hv : 0<v) :
    ¬Tendsto (y47 q e) atTop (𝓝 ((u:ℝ)/v)) := by
  intro hlim
  obtain ⟨ha,hm⟩ := chain_intervals he step
  have upper (n : ℕ) : (u:ℝ)/v < y47 q e n :=
    (ha.antitone.le_of_tendsto hlim (n+1)).trans_lt (ha (Nat.lt_succ_self n))
  have lower (n : ℕ) : chainLower q e n ≤ (u:ℝ)/v :=
    ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun m h =>
      (hm h).trans (chain_lower_le_upper q e m))
  have vpos : (0:ℝ) < v := by exact_mod_cast hv
  have spos (n : ℕ) : (0:ℝ) < y46 e n := by exact_mod_cast chainScale_pos e n
  have hgap (n : ℕ) : u*y46 e n < v*q n := by
    have h := (div_lt_div_iff₀ vpos (spos n)).mp (upper n)
    rw [mul_comm (q n:ℝ)] at h
    exact_mod_cast h
  have hcap (n : ℕ) : v*q n ≤ u*y46 e n+v := by
    have h := (div_le_div_iff₀ (spos n) vpos).mp (lower n)
    have h' : (v:ℝ)*(q n:ℝ) ≤ (u:ℝ)*(y46 e n:ℝ)+v := by nlinarith only [h]
    exact_mod_cast h'
  let d (n : ℕ) := v*q n-u*y46 e n
  have balance (n : ℕ) : d n + u*y46 e n = v*q n := Nat.sub_add_cancel (hgap n).le
  have inc := chain_strictMono pr he step
  apply y5 pr ho inc step (d := d) (v := v)
  · exact fun n => Nat.sub_pos_of_lt (hgap n)
  · intro n
    have := balance n
    have := hcap n
    omega
  · intro n
    have h0 := congrArg (fun z => 2^(e n)*z) (balance n)
    have h1 := balance (n+1)
    have h2 := congrArg (fun z => v*z) (step n)
    simp only [y46] at h1
    nlinarith only [h0,h1,h2]

noncomputable def y40 (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n+1), ((q k:ℝ)+1)/(q k:ℝ)

theorem chain_product_normalized {q e : ℕ → ℕ} (hp : ∀ n, 0 < q n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (n : ℕ) :
    y40 q n * y47 q e n = (q 0:ℝ)+1 := by
  have hq (k : ℕ) : (q k:ℝ) ≠ 0 := by exact_mod_cast (hp k).ne'
  have hs (k : ℕ) : (y46 e k:ℝ) ≠ 0 := by exact_mod_cast (chainScale_pos e k).ne'
  induction n with
  | zero => simp [y40,y47,y46,hq]
  | succ n ih =>
    have hstep : ((q (n+1):ℝ)+1) = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
    have localStep : (((q (n+1):ℝ)+1)/(q (n+1):ℝ))*y47 q e (n+1) = y47 q e n := by
      unfold y47
      rw [y46]
      push_cast
      field_simp [hq,hs]
      nlinarith only [hstep]
    change ((∏ k ∈ Finset.range (n+1+1), ((q k:ℝ)+1)/(q k:ℝ)) * _) = _
    rw [Finset.prod_range_succ, mul_assoc, localStep]
    exact ih

theorem chain_no_rational_product {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime)
    (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n)
    (u v : ℕ) (hu : 0<u) (hv : 0<v) : ¬Tendsto (y40 q) atTop (𝓝 ((u:ℝ)/v)) := by
  intro h
  have pos (n : ℕ) : (0:ℝ)<q n := by exact_mod_cast (pr n).pos
  have prodpos (n : ℕ) : 0 < y40 q n := Finset.prod_pos fun k _ =>
    div_pos (by linarith [pos k]) (pos k)
  have val (n : ℕ) : ((q 0:ℝ)+1)/y40 q n = y47 q e n := by
    apply (div_eq_iff (prodpos n).ne').mpr
    rw [mul_comm]
    exact (chain_product_normalized (fun i => (pr i).pos) step n).symm
  have hconst : Tendsto (fun _ : ℕ => (q 0:ℝ)+1) atTop (𝓝 ((q 0:ℝ)+1)) := tendsto_const_nhds
  have huv : (u:ℝ) / v ≠ 0 := div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
  have hh := (hconst.div h huv).congr val
  have eq : ((q 0:ℝ)+1)/((u:ℝ)/v) = (((q 0+1)*v:ℕ):ℝ)/(u:ℝ) := by
    push_cast
    rw [div_div_eq_mul_div]
  rw [eq] at hh
  exact y3 pr ho he step ((q 0+1)*v) u hu hh

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

theorem realAbundancy_mono {D E : Finset ℕ} (h : D ⊆ E) (pos : ∀ q ∈ E, 0 < q) :
    y37 D ≤ y37 E := by
  unfold y37
  apply (Rat.cast_le (K := ℝ)).mpr
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro q _
    unfold abundance
    positivity
  · intro q hq _
    have hp : (0:ℚ) < q := by exact_mod_cast pos q hq
    apply (le_div_iff₀ hp).mpr
    linarith

theorem y8 {c : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (E : ℕ → Finset ℕ) (sub : ∀ n, (E n : Set ℕ) ⊆ L)
    (cover : ∀ p ∈ L, ∀ᶠ n in atTop, p ∈ E n) :
    Tendsto (fun n => y37 (E n)) atTop (𝓝 (y48 c)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨K,hK⟩ := ((tendsto_order.mp H.product).1 x hx).exists
    have he : ∀ᶠ n in atTop, ∀ p ∈ y38 L K, p ∈ E n :=
      (eventually_all_finset _).mpr fun p hp => cover p (Finset.mem_filter.mp hp).2
    filter_upwards [he] with n hn
    exact hK.trans_le (realAbundancy_mono (fun p hp => hn p hp)
      (fun q hq => (H.primes q (sub n hq)).1.pos))
  · intro x hx
    apply Eventually.of_forall
    intro n
    exact (y17 (fun p hp => (H.primes p (sub n hp)).1.pos)
      (H.deficient (E n) (sub n))).trans hx

def chainPrefix (q : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Finset.range (n+1)).image q

theorem realAbundancy_chainPrefix (q : ℕ → ℕ) (hq : Function.Injective q) (n : ℕ) :
    y37 (chainPrefix q n) = y40 q n := by
  unfold y37 chainPrefix y40
  rw [Finset.prod_image (fun _ _ _ _ h => hq h)]
  push_cast
  simp [abundance]

def HasBinaryChainTail (L : Set ℕ) : Prop :=
  ∃ (D : Finset ℕ) (q e : ℕ → ℕ), L = (D : Set ℕ) ∪ Set.range q ∧
    (∀ n, q n ∉ D) ∧ (∀ n, 0 < e n) ∧ (∀ n, q (n+1)+1 = 2^(e n)*q n)

theorem y6 {c : ℕ} {L : Set ℕ} (hc : 0<c)
    (H : LimitingSupport c L) : ¬HasBinaryChainTail L := by
  classical
  rintro ⟨D,q,e,hL,hdis,he,hs⟩
  have hD : (D : Set ℕ) ⊆ L := fun p hp => hL ▸ Or.inl hp
  have hq (n : ℕ) : q n ∈ L := hL ▸ Or.inr ⟨n,rfl⟩
  have pr (n : ℕ) := (H.primes (q n) (hq n)).1
  have ho (n : ℕ) := (H.primes (q n) (hq n)).2.1
  have inc := chain_strictMono pr he hs
  let E (n : ℕ) := D ∪ chainPrefix q n
  have sub (n : ℕ) : (E n : Set ℕ) ⊆ L := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hD h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact hq j
  have cover (p : ℕ) (hp : p ∈ L) : ∀ᶠ n in atTop, p ∈ E n := by
    rw [hL] at hp
    rcases hp with h | ⟨j,rfl⟩
    · exact Eventually.of_forall fun _ => Finset.mem_union_left _ h
    · filter_upwards [eventually_ge_atTop j] with n hn
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  have split (n : ℕ) : y37 (E n) = y37 D*y40 q n := by
    have disj : Disjoint D (chainPrefix q n) := by
      apply Finset.disjoint_left.mpr
      intro p hp hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact hdis j hp
    rw [← realAbundancy_chainPrefix q inc.injective n]
    unfold E y37
    rw [Finset.prod_union disj,Rat.cast_mul]
  have posD (p : ℕ) (hp : p ∈ D) := (H.primes p (hD hp)).1.pos
  have dp : 0 < y42 D := Finset.prod_pos posD
  have ds : 0 < shifts D := Finset.prod_pos fun p hp => by omega
  have cs : 0 < sigma c := Finset.prod_pos fun p hp => by omega
  have Apos : 0 < y37 D := by
    rw [y23 posD]
    exact div_pos (by exact_mod_cast ds) (by exact_mod_cast dp)
  have hlim := (y8 H E sub cover).div_const (y37 D)
  have hval (n : ℕ) : y37 (E n) / y37 D = y40 q n := by
    rw [split,mul_div_cancel_left₀ _ Apos.ne']
  have hfin := hlim.congr hval
  have hrat : y48 c / y37 D =
      ((2*c*y42 D:ℕ):ℝ)/((sigma c*shifts D:ℕ):ℝ) := by
    rw [y48,y23 posD]
    push_cast
    have hcs : (sigma c:ℝ) ≠ 0 := by exact_mod_cast cs.ne'
    have hds : (shifts D:ℝ) ≠ 0 := by exact_mod_cast ds.ne'
    have hdp : (y42 D:ℝ) ≠ 0 := by exact_mod_cast dp.ne'
    field_simp
  rw [hrat] at hfin
  exact chain_no_rational_product pr ho he hs _ _ (by positivity) (Nat.mul_pos cs ds) hfin

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

def y39 (L : Set ℕ) (p : ℕ) : Set ℕ := {q | q ∈ L ∧ p ∣ 1+q}

open Classical in
theorem limit_parent_card {c p : ℕ} {L : Set ℕ} (H : LimitingSupport c L) (pr : p.Prime)
    (ho : p ≠ 2) {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ y39 L p) :
    D.card ≤ c.factorization p + if p ∈ L then 1 else 0 := by
  classical
  have sub : (D : Set ℕ) ⊆ L := fun q hq => (hD hq).1
  have hd : p^D.card ∣ shifts D := by
    simpa [shifts] using Finset.prod_dvd_prod_of_dvd (s := D) (fun _ => p)
      (fun q => 1+q) (fun q hq => (hD hq).2)
  have nz : sigma c*shifts D ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have hg := (pr.pow_dvd_iff_le_factorization nz).mp (dvd_mul_of_dvd_right hd (sigma c))
  exact hg.trans (H.capacity D sub p ho)

theorem y26 {c p : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (pr : p.Prime) (ho : p ≠ 2) : (y39 L p).Finite := by
  classical
  by_contra hinf
  let b := c.factorization p + if p ∈ L then 1 else 0
  obtain ⟨D,sub,sz⟩ := Set.Infinite.exists_subset_card_eq hinf (b+1)
  have le : D.card ≤ b := limit_parent_card H pr ho sub
  omega

theorem limit_parent_unique {c p x y : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hp : p ∈ L) (hx : x ∈ y39 L p) (hy : y ∈ y39 L p) : x=y := by
  classical
  by_contra hne
  have sub : (({x,y} : Finset ℕ) : Set ℕ) ⊆ y39 L p := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · exact h ▸ hx
    · exact Finset.mem_singleton.mp h ▸ hy
  have h := limit_parent_card H (H.primes p hp).1 (H.primes p hp).2.1 sub
  simp [hne,hp,Nat.factorization_eq_zero_of_not_dvd (H.primes p hp).2.2] at h

def y33 (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}

def limitRoots (c : ℕ) (L : Set ℕ) : Set ℕ := y33 L ∪
  ⋃ p ∈ (c.primeFactors.filter (· ≠ 2) : Set ℕ), y39 L p

theorem limit_roots_finite {c : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hm : (y33 L).Finite) : (limitRoots c L).Finite := by
  apply hm.union
  apply (c.primeFactors.filter (· ≠ 2)).finite_toSet.biUnion
  intro p hp
  exact y26 H (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (Finset.mem_filter.mp hp).2

theorem limit_descending_child {c q : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (hq : q ∈ L) (hn : q ∉ limitRoots c L) : ∃ p ∈ L, p < q ∧ p ∣ 1+q := by
  classical
  have hm : ¬∃ k : ℕ, 1+q = 2^k := fun h => hn (Or.inl ⟨hq,h⟩)
  obtain ⟨p,pr,ho,hd⟩ := y27 hm
  have hnc : ¬p ∣ c := by
    intro hpc
    apply hn
    right
    apply Set.mem_iUnion.mpr
    refine ⟨p,Set.mem_iUnion.mpr ⟨?_,hq,hd⟩⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hpc,hc.ne'⟩,ho⟩
  have hsub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using hq
  have hp := H.forced {q} hsub p pr ho hnc
    (dvd_mul_of_dvd_right (by simpa [shifts] using hd) (sigma c))
  have hs := child_size (H.primes q hq).1 (H.primes q hq).2.1 pr ho hd
  have h2 := pr.two_le
  exact ⟨p,hp,by omega,hd⟩

noncomputable def y32 (L : Set ℕ) (p : ℕ) : ℕ := by
  classical exact if h : ∃ q, q ∈ y39 L p then h.choose else p

theorem ascendingParent_eq {c p q : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hp : p ∈ L) (hq : q ∈ y39 L p) : y32 L p = q := by
  classical
  have ex : ∃ t, t ∈ y39 L p := ⟨q,hq⟩
  rw [y32,dif_pos ex]
  exact limit_parent_unique H hp ex.choose_spec hq

theorem limit_reached_from_root {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (q : ℕ) (hq : q ∈ L) : ∃ r ∈ limitRoots c L, ∃ n : ℕ, (y32 L)^[n] r = q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases root : q ∈ limitRoots c L
    · exact ⟨q,root,0,rfl⟩
    · obtain ⟨p,hp,lt,hd⟩ := limit_descending_child hc H hq root
      obtain ⟨r,hr,n,hn⟩ := ih p lt hp
      refine ⟨r,hr,n+1,?_⟩
      rw [Function.iterate_succ_apply',hn]
      exact ascendingParent_eq H hp ⟨hq,hd⟩

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

def y43 (f : ℕ → ℕ) (r : ℕ) : Set ℕ := Set.range fun n : ℕ => f^[n] r

def y44 (f : ℕ → ℕ) (B : Finset ℕ) : Set ℕ := {x | ∃ r ∈ B, x ∈ y43 f r}

theorem y29 (f : ℕ → ℕ) (r : ℕ) (B : Finset ℕ) :
    y44 f (insert r B) = y43 f r ∪ y44 f B := by
  ext x
  simp [y44,or_and_right,exists_or]

theorem orbit_difference_finite {f : ℕ → ℕ} {r s : ℕ}
    (meet : ¬Disjoint (y43 f r) (y43 f s)) :
    (y43 f r \ y43 f s).Finite := by
  classical
  obtain ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩ := Set.not_disjoint_iff.mp meet
  change f^[i] r = x at hi
  change f^[j] s = x at hj
  have same (t : ℕ) : f^[t+i] r = f^[t+j] s := by rw [Function.iterate_add_apply,
    Function.iterate_add_apply,hi,hj]
  let P := (Finset.range i).image fun n => f^[n] r
  apply P.finite_toSet.subset
  rintro y ⟨⟨k,rfl⟩,hn⟩
  by_cases hk : k < i
  · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  · apply False.elim
    apply hn
    refine ⟨(k-i)+j,?_⟩
    simpa only [Nat.sub_add_cancel (by omega : i ≤ k)] using (same (k-i)).symm

theorem y2 (f : ℕ → ℕ) (B : Finset ℕ) :
    ∃ R : Finset ℕ, R ⊆ B ∧ (∀ r ∈ R, (y43 f r).Infinite) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (y43 f r) (y43 f s)) ∧
      (y44 f B \ y44 f R).Finite := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | @insert r B hr ih =>
    obtain ⟨R,sub,inf,dis,remaining⟩ := ih
    have sub' : R ⊆ insert r B := sub.trans (Finset.subset_insert _ _)
    have keep (h : (y43 f r \ y44 f R).Finite) :
        (y44 f (insert r B) \ y44 f R).Finite := by
      rw [y29,Set.union_sdiff_distrib]
      exact h.union remaining
    by_cases hfin : (y43 f r).Finite
    · exact ⟨R,sub',inf,dis,keep (hfin.subset Set.sdiff_subset)⟩
    by_cases hits : ∃ s ∈ R, ¬Disjoint (y43 f r) (y43 f s)
    · obtain ⟨s,hs,hm⟩ := hits
      apply Exists.intro R
      refine ⟨sub',inf,dis,keep ((orbit_difference_finite hm).subset ?_)⟩
      exact fun x hx => ⟨hx.1,fun hh => hx.2 ⟨s,hs,hh⟩⟩
    · have apart (s : ℕ) (hs : s ∈ R) : Disjoint (y43 f r) (y43 f s) := by
        by_contra hn
        exact hits ⟨s,hs,hn⟩
      refine ⟨insert r R,Finset.insert_subset (Finset.mem_insert_self ..) sub',?_,?_,?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with h | h
        · exact h ▸ hfin
        · exact inf s h
      · intro s hs t ht hne
        by_cases hsr : s=r
        · subst s
          exact apart t ((Finset.mem_insert.mp ht).resolve_left (Ne.symm hne))
        · have hsR := (Finset.mem_insert.mp hs).resolve_left hsr
          by_cases htr : t=r
          · subst t
            exact (apart s hsR).symm
          · exact dis s hsR t ((Finset.mem_insert.mp ht).resolve_left htr) hne
      · rw [y29,y29]
        apply remaining.subset
        intro x hx
        refine ⟨hx.1.resolve_left (fun h => hx.2 (Or.inl h)),fun h => hx.2 (Or.inr h)⟩

theorem y11 {f : ℕ → ℕ} {r n : ℕ}
    (hfix : f (f^[n] r) = f^[n] r) : (y43 f r).Finite := by
  classical
  let P := (Finset.range (n+1)).image fun k => f^[k] r
  apply P.finite_toSet.subset
  rintro x ⟨k,rfl⟩
  by_cases hk : k ≤ n
  · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  · have eq : f^[k] r = f^[n] r := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : n≤k), Function.iterate_add_apply]
      exact Function.iterate_fixed hfix _
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),eq.symm⟩

theorem limit_root_mem {c r : ℕ} {L : Set ℕ} (h : r ∈ limitRoots c L) : r ∈ L := by
  rcases h with h | h
  · exact h.1
  · obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hm⟩ := Set.mem_iUnion.mp hp
    exact hm.1

theorem y14 (L : Set ℕ) (p : ℕ) :
    y32 L p = p ∨ y32 L p ∈ y39 L p := by
  classical
  by_cases h : ∃ t, t ∈ y39 L p
  · right
    simpa only [y32,dif_pos h] using h.choose_spec
  · left
    simp [y32,h]

theorem y35 {L : Set ℕ} {r : ℕ} (hr : r ∈ L) (n : ℕ) :
    (y32 L)^[n] r ∈ L := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases y14 L ((y32 L)^[n] r) with h | h
    · rwa [h]
    · exact h.1

theorem infinite_limit_orbit_strict {c r : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hr : r ∈ L) (inf : (y43 (y32 L) r).Infinite) :
    StrictMono fun n : ℕ => (y32 L)^[n] r := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  rcases y14 L ((y32 L)^[n] r) with h | h
  · exact False.elim (inf (y11 h))
  · obtain ⟨pm,hd⟩ := h
    obtain ⟨pp,po,_⟩ := H.primes _ pm
    obtain ⟨qp,qo,_⟩ := H.primes _ (y35 hr n)
    have hc := child_size pp po qp qo hd
    have h2 := qp.two_le
    omega

theorem limit_disjoint_orbits {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (hm : (y33 L).Finite) :
    ∃ R : Finset ℕ, (∀ r ∈ R, r ∈ L) ∧ (∀ r ∈ R, (y43 (y32 L) r).Infinite) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (y43 (y32 L) r)
        (y43 (y32 L) s)) ∧ (L \ y44 (y32 L) R).Finite := by
  classical
  let hB := limit_roots_finite H hm
  obtain ⟨R,sub,inf,dis,rem⟩ := y2 (y32 L) hB.toFinset
  refine ⟨R,fun r hr => limit_root_mem (hB.mem_toFinset.mp (sub hr)),inf,dis,rem.subset ?_⟩
  intro q hq
  obtain ⟨r,hr,n,hn⟩ := limit_reached_from_root hc H q hq.1
  exact ⟨⟨r,hB.mem_toFinset.mpr hr,n,hn⟩,hq.2⟩

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

theorem simple_shift_not_square {c p q : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hp : p ∈ L) (hq : q ∈ L) : ¬p^2 ∣ 1+q := by
  classical
  intro hs
  have sub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using hq
  obtain ⟨pr,ho,hc⟩ := H.primes p hp
  have up := H.capacity {q} sub p ho
  rw [Nat.factorization_eq_zero_of_not_dvd hc,if_pos hp] at up
  have nz : sigma c * shifts {q} ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have lo := (pr.pow_dvd_iff_le_factorization nz).mp
    (dvd_mul_of_dvd_right (by simpa [shifts] using hs) (sigma c))
  omega

theorem y9 {p q : ℕ} (hsmall : p < q) (hd : p ∣ 1+q)
    (hn : ¬p^2 ∣ 1+q) (unique : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ 1+q → s=p) :
    ∃ e : ℕ, 0<e ∧ q+1 = 2^e*p := by
  obtain ⟨t,ht⟩ := hd
  have tpos : 0<t := by
    by_contra! h
    have : t=0 := by omega
    simp [this] at ht
  have ht' : 1+(t-1) = t := by omega
  have pow : ∃ e : ℕ, t=2^e := by
    by_contra h
    have h' : ¬∃ e : ℕ, 1+(t-1) = 2^e := by rwa [ht']
    obtain ⟨s,pr,ho,hdiv⟩ := y27 h'
    rw [ht'] at hdiv
    have eq := unique s pr ho (ht ▸ dvd_mul_of_dvd_right hdiv p)
    subst s
    apply hn
    rw [ht,pow_two]
    exact Nat.mul_dvd_mul_left p hdiv
  obtain ⟨e,he⟩ := pow
  have elo : 0<e := by
    by_contra! h
    have : e=0 := by omega
    simp [this] at he
    rw [he,mul_one] at ht
    omega
  exact ⟨e,elo,by rw [Nat.add_comm q,ht,he,Nat.mul_comm]⟩

theorem pure_orbit_steps {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (hm : (y33 L).Finite) (R : Finset ℕ) (mem : ∀ r ∈ R, r ∈ L)
    (inf : ∀ r ∈ R, (y43 (y32 L) r).Infinite)
    (dis : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (y43 (y32 L) r)
      (y43 (y32 L) s))
    (rem : (L \ y44 (y32 L) R).Finite) :
    ∃ K : ℕ, ∀ r ∈ R, ∀ n : ℕ, K ≤ n → ∃ e : ℕ, 0 < e ∧
      (y32 L)^[n+1] r + 1 = 2^e*(y32 L)^[n] r := by
  classical
  let f := y32 L
  let X := L \ y44 f R
  let Z := limitRoots c L ∪ ⋃ s ∈ X, y39 L s
  have finiteZ : Z.Finite := (limit_roots_finite H hm).union
    (rem.biUnion fun s hs => y26 H (H.primes s hs.1).1 (H.primes s hs.1).2.1)
  obtain ⟨B,hB⟩ := finiteZ.bddAbove
  refine ⟨B,?_⟩
  intro r hr n hn
  let p := f^[n] r
  let q := f^[n+1] r
  have inc := infinite_limit_orbit_strict H (mem r hr) (inf r hr)
  have lo : p < q := inc (Nat.lt_succ_self n)
  have big : B < q := (show B ≤ n by omega).trans_lt ((Nat.lt_succ_self n).trans_le (inc.id_le (n+1)))
  have outside : q ∉ Z := fun hz => big.not_ge (hB hz)
  have pm : p ∈ L := y35 (mem r hr) n
  have qm : q ∈ L := y35 (mem r hr) (n+1)
  have pq : f p=q := (Function.iterate_succ_apply' f n r).symm
  have pd : p ∣ 1+q := by
    rcases y14 L p with h | h
    · exact False.elim (lo.ne (h.symm.trans pq))
    · exact pq ▸ h.2
  apply y9 lo pd (simple_shift_not_square H pm qm)
  intro s sp so sd
  have sc : ¬s ∣ c := by
    intro hsc
    apply outside
    left
    right
    apply Set.mem_iUnion.mpr
    refine ⟨s,Set.mem_iUnion.mpr ⟨?_,qm,sd⟩⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,hsc,hc.ne'⟩,so⟩
  have sub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using qm
  have sm := H.forced {q} sub s sp so sc (dvd_mul_of_dvd_right (by simpa [shifts] using sd) (sigma c))
  have sf : s ∈ y44 f R := by
    by_contra hx
    apply outside
    right
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨⟨sm,hx⟩,qm,sd⟩⟩
  obtain ⟨t,ht,m,hmt⟩ := sf
  change f^[m] t = s at hmt
  have sq : f^[m+1] t=q := by
    rw [Function.iterate_succ_apply',hmt]
    exact ascendingParent_eq H sm ⟨qm,sd⟩
  have tr : t=r := by
    by_contra ne
    exact Set.disjoint_left.mp (dis t ht r hr ne) (show q ∈ y43 f t from ⟨m+1,sq⟩)
      (show q ∈ y43 f r from ⟨n+1,rfl⟩)
  subst t
  have ix : m+1=n+1 := inc.injective sq
  have : m=n := by omega
  rw [this] at hmt
  exact hmt.symm

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

def chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
  {p | ∃ r ∈ R, p ∈ Set.range (Q r)}

def HasMultipleBinaryTails (L : Set ℕ) : Prop :=
  ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
    L = (D : Set ℕ) ∪ chainFamily R Q ∧
    (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
    (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)

theorem y1 {c : ℕ} {L : Set ℕ} (hc : 0<c)
    (H : LimitingSupport c L) (hm : (y33 L).Finite) : HasMultipleBinaryTails L := by
  classical
  obtain ⟨R,mem,inf,dis,rem⟩ := limit_disjoint_orbits hc H hm
  obtain ⟨K,steps⟩ := pure_orbit_steps hc H hm R mem inf dis rem
  let f := y32 L
  let Q (r n : ℕ) := f^[K+n] r
  let U := chainFamily R Q
  let e (r n : ℕ) := if hr : r ∈ R then (steps r hr (K+n) (by omega)).choose else 1
  have eq (r n : ℕ) (hr : r ∈ R) : 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n := by
    simpa only [e,dif_pos hr,Q,f,Nat.add_assoc] using (steps r hr (K+n) (by omega)).choose_spec
  have into (r : ℕ) : Set.range (Q r) ⊆ y43 f r := fun x ⟨n,hn⟩ => ⟨K+n,hn⟩
  have umem : U ⊆ L := by
    rintro x ⟨r,hr,n,rfl⟩
    exact y35 (mem r hr) (K+n)
  let A := R.biUnion (fun r => (Finset.range K).image (fun n => f^[n] r))
  have hf : (L \ U).Finite := by
    apply (rem.union A.finite_toSet).subset
    intro x hx
    by_cases hd : x ∈ y44 f R
    · right
      obtain ⟨r,hr,n,hn⟩ := hd
      change f^[n] r=x at hn
      have small : n<K := by
        by_contra! hlarge
        apply hx.2
        refine ⟨r,hr,n-K,?_⟩
        change f^[K+(n-K)] r=x
        rwa [Nat.add_sub_of_le hlarge]
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr small,hn⟩⟩
    · exact Or.inl ⟨hx.1,hd⟩
  let D := hf.toFinset
  have cover : L = (D : Set ℕ) ∪ U := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ U
      · exact Or.inr h
      · exact Or.inl (hf.mem_toFinset.mpr ⟨hx,h⟩)
    · rintro (hd | hu)
      · exact (hf.mem_toFinset.mp hd).1
      · exact umem hu
  have noD (r : ℕ) (hr : r ∈ R) (n : ℕ) : Q r n ∉ D := fun hd =>
    (hf.mem_toFinset.mp hd).2 ⟨r,hr,n,rfl⟩
  have apart (r : ℕ) (hr : r ∈ R) (s : ℕ) (hs : s ∈ R) (ne : r ≠ s) :
      Disjoint (Set.range (Q r)) (Set.range (Q s)) := (dis r hr s hs ne).mono (into r) (into s)
  have card : 2 ≤ R.card := by
    by_contra! hsmall
    rcases Nat.eq_zero_or_pos R.card with hz | hz
    · have hr := Finset.card_eq_zero.mp hz
      have hU : U=∅ := by ext x; simp [U,chainFamily,hr]
      exact H.infinite (by simpa [hU] using hf)
    · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show R.card=1 by omega)
      have rm : r ∈ R := by simp [hr]
      have hU : U=Set.range (Q r) := by ext x; simp [U,chainFamily,hr]
      exact y6 hc H ⟨D,Q r,e r,cover.trans (by rw [hU]),
        noD r rm,fun n => (eq r n rm).1,fun n => (eq r n rm).2⟩
  exact ⟨R,D,Q,e,card,cover,noD,apart,fun r hr n => eq r n hr⟩

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

theorem core_hit_prime {p r c : ℕ} (hc : Odd c)
    (hit : ¬Nat.Coprime (1+p) c ∨ ¬Nat.Coprime (1+r) c) :
    ∃ t ∈ c.primeFactors, t ∣ 1+p ∨ t ∣ 1+r := by
  have aux (n : ℕ) (h : ¬Nat.Coprime n c) : ∃ t ∈ c.primeFactors, t ∣ n := by
    obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd n c ≠ 1 from h)
    have tc := hd.trans (Nat.gcd_dvd_right n c)
    exact ⟨t,Nat.mem_primeFactors.mpr ⟨ht,tc,hc.pos.ne'⟩,hd.trans (Nat.gcd_dvd_left n c)⟩
  rcases hit with h | h
  · obtain ⟨t,hm,hd⟩ := aux _ h
    exact ⟨t,hm,Or.inl hd⟩
  · obtain ⟨t,hm,hd⟩ := aux _ h
    exact ⟨t,hm,Or.inr hd⟩

theorem y4 {a c t k : ℕ} {S D : Finset ℕ} (H : Completion a c S)
    (hD : D ⊆ S) (hk : k ∈ S) (outside : k ∉ D) (pr : t.Prime) (odd : t ≠ 2)
    (tc : t ∣ c) (ts : t ∣ 1+k) : (sigma c*shifts D).factorization t < c.factorization t := by
  have sub := Finset.insert_subset hk hD
  have nz : sigma c*shifts (insert k D) ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have nz' : sigma c*shifts D ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have hsp : 0 < y42 S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  have hc := H.core_pos
  have up := (Nat.factorization_le_iff_dvd nz (by positivity)).mpr (y31 H sub) t
  rw [odd_valuation H odd,if_neg (fun h => (H.primes t h).2 tc),Nat.add_zero] at up
  have hs : sigma c * shifts (insert k D) = (sigma c*shifts D)*(1+k) := by
    simp only [shifts,Finset.prod_insert outside]
    ring
  rw [hs,Nat.factorization_mul nz' (by omega),Finsupp.add_apply] at up
  have hp := pr.factorization_pos_of_dvd (by omega : 1+k ≠ 0) ts
  omega

theorem core_hit_deficit {c : ℕ} {a p r : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (hc : Odd c) (members : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (hit : ∀ n, ¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)
    (hg : Tendsto (fun n => min (p n) (r n)) atTop atTop) (hs : y30 S L) :
    ∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
      (sigma c*shifts D).factorization t < c.factorization t := by
  classical
  have ex : ∃ᶠ n in atTop, ∃ t ∈ c.primeFactors, t ∣ 1+p n ∨ t ∣ 1+r n :=
    (Eventually.of_forall fun n => core_hit_prime hc (hit n)).frequently
  obtain ⟨t,ht,often⟩ := (frequently_exists_finset c.primeFactors).mp ex
  obtain ⟨pt,tc,_⟩ := Nat.mem_primeFactors.mp ht
  have odd : t ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr tc)
  refine ⟨t,ht,?_⟩
  intro D hD
  have large := hg.eventually (eventually_gt_atTop (D.sup id))
  obtain ⟨n,hitAt,sub,lo⟩ := (often.and_eventually ((y24 hs hD).and large)).exists
  have away (k : ℕ) (hk : min (p n) (r n) ≤ k) : k ∉ D := by
    intro hm
    exact (lo.trans_le hk).not_ge (Finset.le_sup (f := id) hm)
  rcases hitAt with hp | hr
  · exact y4 (H n) sub (members n).1 (away _ (min_le_left ..)) pt odd tc hp
  · exact y4 (H n) sub (members n).2 (away _ (min_le_right ..)) pt odd tc hr

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Filter Topology

theorem verified_core_hitting_extraction : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H1 := by
  classical
  intro c a S p r hc data ha hg
  have comp (n : ℕ) := completion_of_balance (data n).1 hc (data n).2.1 (data n).2.2.1
  have ho (n q : ℕ) (hq : q ∈ S n) : q ≠ 2 := by
    rintro rfl
    exact ((data n).2.1 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (data n).1.ne') c)
  obtain ⟨L,φ,hφ,stable,H⟩ := y13 comp ho ha
  have hg' : Tendsto (fun n => min (p (φ n)) (r (φ n))) atTop atTop := hg.comp hφ.tendsto_atTop
  have deficit := core_hit_deficit (a := a ∘ φ) (S := S ∘ φ) (p := p ∘ φ) (r := r ∘ φ)
    (fun n => comp (φ n)) hc
    (fun n => ⟨(data (φ n)).2.2.2.1,(data (φ n)).2.2.2.2.1⟩)
    (fun n => (data (φ n)).2.2.2.2.2) hg' stable
  refine ⟨L,φ,hφ,stable,H.infinite,?_,deficit,?_⟩
  · apply H.product.congr
    intro K
    unfold y37 y38
    push_cast
    simp [abundance]
  · by_cases hm : (y33 L).Finite
    · exact Or.inr (y1 hc.pos H hm)
    · exact Or.inl hm

end Erdos1052.ForcedCore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H1 := by
  exact Erdos1052.ForcedCore.verified_core_hitting_extraction
