import OMAStatements.S_oeis_a376459
import Mathlib
/-!
# Both supercongruences for A376459
OEIS sequence and single-sum identity: Peter Bala. Statement: Sudharsan Rajendiran.
Mathematical antecedent: M. J. Coster, Supercongruences, Theorem 4 (A=3, B=1, sign=-1), https://ir.cwi.nl/pub/2360/2360D.pdf.
Hermes formalization, adapting the Apache-2.0 upstream A098274 proof and its attributed sources below.
-/

/-!
# The two congruences for OEIS A098274

Credit: @dwilfand-sys (formalization by Codex). Peter Bala proposed the two
congruences for this sequence. @sntntHb formalized the target in PR #8455.
Zudilin's signed-binomial identity relates this sequence to the family in
Coster's 1989 Theorem 4. The mathematical result already follows from that
work. We give a direct proof using the positive sum defining the sequence.

The binomial q25 lemmas are from @TheWaler's PR #5983. The unit reciprocal
blocks and summation by parts adapt the argument developed for A181069,
following Jacobsthal and the binomial congruence methods of Osburn, Sahu
and Straub. Half-block reflection handles the extra factor at 2j+1.
Source: https://oeis.org/A098274
-/

/-!
# Robert–Zuber's binomial q25 with exact prime-power precision

The following valuation library and q25 proof were formalized by @TheWaler
for A208425 in upstream PR #5983. The source credits Hao Pan and Zhi-Wei Sun,
Frontiers in Combinatorics and Number Theory 2 (2026), 55–62, Section 3.
This excerpt contains the dependencies of the q25 and integer divisibility
lemmas used in A181069. The namespace is local to this proof. The source is
pinned at https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/5f89a85efbb27661dada0165b238cd5b0a647ec7/proofs/OeisA208425.conjecture_1.lean .
-/

namespace A181069.RobertZuber

open Finset BigOperators

def q1 (p m : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ q = (p : ℚ) ^ m * (a : ℚ) / (b : ℚ)

lemma q10 (p : ℕ) (hp : p.Prime) (m : ℕ) : q1 p m 0 :=
  ⟨0, 1, fun h => hp.not_dvd_one h, by simp⟩

lemma q7 {p m₁ m₂ : ℕ} {q : ℚ} (h : m₁ ≤ m₂) (hq : q1 p m₂ q) : q1 p m₁ q := by
  rcases hq with ⟨a, b, hb, rfl⟩
  refine ⟨(p : ℤ) ^ (m₂ - m₁) * a, b, hb, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

lemma q63 {p m : ℕ} {q : ℚ} (hq : q1 p m q) : q1 p m (-q) := by
  rcases hq with ⟨a, b, hb, rfl⟩
  refine ⟨-a, b, hb, ?_⟩
  push_cast; ring

lemma q6 {p : ℕ} (hp : p.Prime) {m : ℕ} {q₁ q₂ : ℚ}
    (h₁ : q1 p m q₁) (h₂ : q1 p m q₂) : q1 p m (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hb₁ (h0 ▸ dvd_zero p)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hb₂ (h0 ▸ dvd_zero p)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.1 h).elim hb₁ hb₂, ?_⟩
  push_cast
  field_simp [hb₁0, hb₂0]

lemma q21 {p : ℕ} (hp : p.Prime) {m : ℕ} {q₁ q₂ : ℚ}
    (h₁ : q1 p m q₁) (h₂ : q1 p m q₂) : q1 p m (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact q6 hp h₁ (q63 h₂)

lemma q3 {p : ℕ} (hp : p.Prime) {m₁ m₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : q1 p m₁ q₁) (h₂ : q1 p m₂ q₂) : q1 p (m₁ + m₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.1 h).elim hb₁ hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

lemma q42 {p : ℕ} (hp : p.Prime) {m : ℕ} {q : ℚ} (hq : q1 p m q) :
    ∀ k : ℕ, q1 p (k * m) (q ^ k)
  | 0 => ⟨1, 1, fun h => hp.not_dvd_one h, by simp⟩
  | k + 1 => by
    rw [pow_succ, show (k + 1) * m = k * m + m by ring]
    exact q3 hp (q42 hp hq k) hq

lemma q14 {ι : Type*} {p : ℕ} (hp : p.Prime) (S : Finset ι) (m : ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ S, q1 p m (f i)) : q1 p m (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using q10 p hp m
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact q6 hp (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma q5 (p : ℕ) (hp : p.Prime) (z : ℤ) : q1 p 0 (z : ℚ) :=
  ⟨z, 1, fun h => hp.not_dvd_one h, by simp⟩

lemma q11 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    q1 p (padicValNat p n) (n : ℚ) := by
  set v := padicValNat p n
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ℤ), 1, fun h => hp.not_dvd_one h, ?_⟩
  conv_lhs => rw [hq]
  push_cast; ring

lemma q13 {p m b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) {q : ℚ}
    (hq : q1 p m q) : q1 p m (q / (b : ℚ)) := by
  rcases hq with ⟨a, b₁, hb₁, rfl⟩
  refine ⟨a, b₁ * b, fun h => (hp.dvd_mul.1 h).elim hb₁ hb, ?_⟩
  push_cast; ring

lemma q15 {p m : ℕ} (hp : p.Prime) {u q : ℚ}
    (hu : q1 p 1 u) (hq : q1 p m q) : q1 p m (q / (1 + u)) := by
  rcases hu with ⟨a₁, b₁, hb₁, rfl⟩
  rcases hq with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hb₁ (h0 ▸ dvd_zero p)
  set num : ℤ := (b₁ : ℤ) + (p : ℤ) * a₁
  have hnot_num : ¬ (p : ℤ) ∣ num := by
    intro h
    have h1 : (p : ℤ) ∣ (b₁ : ℤ) := by
      have hsub : (p : ℤ) ∣ num - (p : ℤ) * a₁ := dvd_sub h (dvd_mul_right _ _)
      simpa [num] using hsub
    exact hb₁ (Int.natCast_dvd_natCast.1 h1)
  have hnot_abs : ¬ p ∣ num.natAbs := fun h => hnot_num (Int.natCast_dvd.2 h)
  have h1u : 1 + (p : ℚ) ^ 1 * (a₁ : ℚ) / (b₁ : ℚ) = (num : ℚ) / (b₁ : ℚ) := by
    simp only [num, pow_one]; push_cast; field_simp [hb₁0]
  have habs0 : (num.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hnot_abs (h0 ▸ dvd_zero p)
  rcases Int.natAbs_eq num with hpos | hneg
  · have hnumQ : (num : ℚ) = (num.natAbs : ℚ) := by simpa using congrArg ((↑) : ℤ → ℚ) hpos
    refine ⟨a₂ * (b₁ : ℤ), b₂ * num.natAbs, fun h => (hp.dvd_mul.1 h).elim hb₂ hnot_abs, ?_⟩
    rw [h1u, hnumQ]; push_cast
    field_simp [hb₁0, habs0]
  · have hnumQ : (num : ℚ) = -(num.natAbs : ℚ) := by simpa using congrArg ((↑) : ℤ → ℚ) hneg
    refine ⟨-(a₂ * (b₁ : ℤ)), b₂ * num.natAbs, fun h => (hp.dvd_mul.1 h).elim hb₂ hnot_abs, ?_⟩
    rw [h1u, hnumQ]; push_cast
    field_simp [hb₁0, habs0]

lemma q22 {p m j : ℕ} (hp : p.Prime) (hj : j ≠ 0) (hle : padicValNat p j ≤ m) :
    q1 p (m - padicValNat p j) ((p : ℚ) ^ m / (j : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p j
  rcases (pow_padicValNat_dvd : p ^ v ∣ j) with ⟨u, hu⟩
  have hu' : j = p ^ v * u := hu
  have hnotu : ¬ p ∣ u := by
    intro hpu
    rcases hpu with ⟨r, rfl⟩
    have hd : p ^ (v + 1) ∣ j := ⟨r, by rw [hu', pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hj).1 hd
    omega
  have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  refine ⟨1, u, hnotu, ?_⟩
  rw [hu']; push_cast
  have hexp : (p : ℚ) ^ m = (p : ℚ) ^ (m - v) * (p : ℚ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hexp]
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hnotu (h0 ▸ dvd_zero p)
  field_simp [hpv0, hu0]

lemma q27 {p m j : ℕ} (hp : p.Prime) (hj : j ≠ 0)
    (hle : padicValNat p j ≤ m) {q : ℚ} (hq : q1 p m q) :
    q1 p (m - padicValNat p j) (q / (j : ℚ)) := by
  rcases hq with ⟨a, b, hb, rfl⟩
  have hdiv := q22 hp hj hle
  have h1 := q3 hp hdiv (q13 hp hb (q5 p hp a))
  rw [add_zero] at h1
  convert h1 using 1
  ring

lemma q26 {p m : ℕ} (hp : p.Prime) {z : ℤ} (h : q1 p m (z : ℚ)) :
    ((p ^ m : ℕ) : ℤ) ∣ z := by
  rcases h with ⟨a, b, hb, hq⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hb (h0 ▸ dvd_zero p)
  have heqQ : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ m * (a : ℚ) := by
    rw [hq]; field_simp [hb0]
  have heqZ : z * (b : ℤ) = ((p ^ m : ℕ) : ℤ) * a := by exact_mod_cast heqQ
  have hcop : IsCoprime ((p ^ m : ℕ) : ℤ) (b : ℤ) := by
    have hnat : Nat.Coprime (p ^ m) b := (hp.coprime_iff_not_dvd.2 hb).pow_left m
    exact Nat.isCoprime_iff_coprime.2 hnat
  exact hcop.dvd_of_dvd_mul_right ⟨a, heqZ⟩

lemma q37 {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) : padicValNat p j < j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpv : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
  have hle : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) hpv
  have h2 : padicValNat p j < 2 ^ padicValNat p j := Nat.lt_two_pow_self
  have hp2 : 2 ^ padicValNat p j ≤ p ^ padicValNat p j := Nat.pow_le_pow_left hp.two_le _
  omega

lemma q36 (v : ℕ) (hv : 1 ≤ v) : 4 * v ≤ 5 ^ v - 1 := by
  induction v with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have h1 := ih (by omega)
      have hpos : 1 ≤ 5 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h5 : 5 ^ (m + 2) = 5 * 5 ^ (m + 1) := by ring
      omega

lemma q23 {p m : ℕ} (hp : p.Prime) (hpgt3 : 3 < p) (hm : 1 ≤ m) :
    4 * padicValNat p m ≤ m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hv : padicValNat p m = 0
  · rw [hv]; omega
  · have hv1 : 1 ≤ padicValNat p m := by omega
    have hp5 : 5 ≤ p := by
      rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    have hpow : 5 ^ padicValNat p m ≤ m :=
      (Nat.pow_le_pow_left hp5 _).trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
    have h4 := q36 (padicValNat p m) hv1
    omega

/- ### Part 3: Truncated Logarithm Additivity and Injectivity -/

def q4 (E : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * x ^ j

lemma q39 {p E : ℕ} (hp : p.Prime) {u : ℚ}
    (hu2 : q1 p 2 u) (hlog : q1 p E (q4 E u)) : q1 p E u := by
  have hstep : ∀ k : ℕ, k ≤ E → q1 p k u := by
    intro k
    induction k with
    | zero => intro _; exact q7 (by omega) hu2
    | succ k ih =>
      intro hkE
      by_cases hk2 : k + 1 ≤ 2
      · exact q7 hk2 hu2
      · have hk_ge2 : 2 ≤ k := by omega
        have huk : q1 p k u := ih (by omega)
        have hE1 : 1 ≤ E := by omega
        have hsplit : q4 E u = u +
            ∑ j ∈ Finset.Icc 2 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * u ^ j := by
          unfold q4
          have hIcc : Finset.Icc 1 E = insert 1 (Finset.Icc 2 E) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          simp
        have hu_eq : u = q4 E u -
            ∑ j ∈ Finset.Icc 2 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * u ^ j := by linarith
        rw [hu_eq]
        refine q21 hp (q7 hkE hlog) (q14 hp _ _ _ fun j hj => ?_)
        have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1
        have hvalj : padicValNat p j < j := q37 hp (by omega)
        have hjk : k + 1 ≤ j * k - padicValNat p j := by
          have hmul : j + k ≤ j * k := by nlinarith
          omega
        have huj : q1 p (j * k) (u ^ j) := q42 hp huk j
        have hterm : q1 p (j * k - padicValNat p j) (u ^ j / (j : ℚ)) :=
          q27 hp (by omega) (by omega) huj
        have hsign : q1 p 0 ((-1 : ℚ) ^ (j - 1)) := by
          have : (-1 : ℚ) ^ (j - 1) = (((-1 : ℤ) ^ (j - 1) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact q5 p hp _
        have hmul_val := q3 hp hsign hterm
        rw [zero_add] at hmul_val
        have hrew : ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * u ^ j =
            (-1 : ℚ) ^ (j - 1) * (u ^ j / (j : ℚ)) := by ring
        rw [hrew]
        exact q7 hjk hmul_val
  exact hstep E le_rfl

lemma q30 {p : ℕ} (hp : p.Prime) {f g : Polynomial ℚ}
    (hf : ∀ k, q1 p 0 (f.coeff k)) (hg : ∀ k, q1 p 0 (g.coeff k)) (k : ℕ) :
    q1 p 0 ((f * g).coeff k) := by
  rw [Polynomial.coeff_mul]
  refine q14 hp _ 0 _ fun x _ => ?_
  simpa using q3 hp (hf x.1) (hg x.2)

lemma q29 {p : ℕ} (hp : p.Prime) {f : Polynomial ℚ}
    (hf : ∀ k, q1 p 0 (f.coeff k)) : ∀ j k, q1 p 0 ((f ^ j).coeff k)
  | 0, k => by
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact q5 p hp 1
    · exact q10 p hp 0
  | j + 1, k => by
    rw [pow_succ]
    exact q30 hp (q29 hp hf j) hf k

lemma q17 (E : ℕ) (u : Polynomial ℚ) :
    (1 + u) * Polynomial.derivative
      (∑ j ∈ Finset.Icc 1 E, Polynomial.C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * u ^ j) =
      (1 - (-u) ^ E) * Polynomial.derivative u := by
  rw [map_sum]
  have hderiv : ∑ j ∈ Finset.Icc 1 E,
      Polynomial.derivative (Polynomial.C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * u ^ j) =
      (∑ r ∈ Finset.range E, (-u) ^ r) * Polynomial.derivative u := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.2 (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      exact ⟨r + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hC : Polynomial.C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * Polynomial.C (j : ℚ) * u ^ (j - 1) =
          (-u) ^ (j - 1) := by
        rw [← Polynomial.C_mul, div_mul_cancel₀ _ hj0, neg_eq_neg_one_mul u, mul_pow]
        simp
      rw [← mul_assoc, ← mul_assoc, hC]
  rw [hderiv, ← mul_assoc]
  congr 1
  have hgeom := geom_sum_mul (-u) E
  have hsub : (1 : Polynomial ℚ) + u = -((-u) - 1) := by ring
  have hgoal : (1 + u) * ∑ r ∈ Finset.range E, (-u) ^ r = 1 - (-u) ^ E := by
    calc (1 + u) * ∑ r ∈ Finset.range E, (-u) ^ r
        = -((∑ r ∈ Finset.range E, (-u) ^ r) * ((-u) - 1)) := by ring
      _ = -((-u) ^ E - 1) := by rw [hgeom]
      _ = 1 - (-u) ^ E := by ring
  exact hgoal

lemma q20 {E : ℕ} {h f : Polynomial ℚ}
    (hh0 : h.coeff 0 = 1) (hdvd : Polynomial.X ^ E ∣ h * f) :
    ∀ k < E, f.coeff k = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkE
    have hcoeff0 : (h * f).coeff k = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => h.coeff i * f.coeff j)] at hcoeff0
    rw [Finset.sum_range_succ'] at hcoeff0
    have hrest : ∑ i ∈ Finset.range k, h.coeff (i + 1) * f.coeff (k - (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i < k := Finset.mem_range.1 hi
      rw [ih (k - (i + 1)) (by omega) (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, hh0, one_mul] at hcoeff0
    exact hcoeff0

lemma q19 {p E : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : q1 p 2 x) (hy : q1 p 2 y) :
    q1 p E (q4 E (x + y + x * y) - (q4 E x + q4 E y)) := by
  by_cases hE0 : E = 0
  · subst hE0; simp [q4]; exact q10 p hp 0
  rcases hx with ⟨ax, bx, hbx, hx_eq⟩
  rcases hy with ⟨ay, by_, hby, hy_eq⟩
  set a : ℚ := (ax : ℚ) / (bx : ℚ)
  set b : ℚ := (ay : ℚ) / (by_ : ℚ)
  have ha0 : q1 p 0 a := ⟨ax, bx, hbx, by simp [a]⟩
  have hb0 : q1 p 0 b := ⟨ay, by_, hby, by simp [b]⟩
  have hx' : x = (p : ℚ) ^ 2 * a := by rw [hx_eq]; simp [a]; ring
  have hy' : y = (p : ℚ) ^ 2 * b := by rw [hy_eq]; simp [b]; ring
  let u₁ : Polynomial ℚ := Polynomial.C a * Polynomial.X
  let u₂ : Polynomial ℚ := Polynomial.C b * Polynomial.X
  let u₃ : Polynomial ℚ := u₁ + u₂ + u₁ * u₂
  let L : Polynomial ℚ → Polynomial ℚ := fun u =>
    ∑ j ∈ Finset.Icc 1 E, Polynomial.C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * u ^ j
  let g : Polynomial ℚ := L u₃ - (L u₁ + L u₂)
  have heval : g.eval ((p : ℚ) ^ 2) =
      q4 E (x + y + x * y) - (q4 E x + q4 E y) := by
    have hLeval : ∀ u : Polynomial ℚ, (L u).eval ((p : ℚ) ^ 2) = q4 E (u.eval ((p : ℚ) ^ 2)) := by
      intro u
      simp only [L, q4, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow]
    have hu1e : u₁.eval ((p : ℚ) ^ 2) = x := by
      simp only [u₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hx', mul_comm]
    have hu2e : u₂.eval ((p : ℚ) ^ 2) = y := by
      simp only [u₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hy', mul_comm]
    have hu3e : u₃.eval ((p : ℚ) ^ 2) = x + y + x * y := by
      simp only [u₃, Polynomial.eval_add, Polynomial.eval_mul, hu1e, hu2e]
    simp only [g, Polynomial.eval_sub, Polynomial.eval_add, hLeval, hu1e, hu2e, hu3e]
  -- Show `g.coeff k = 0` for all `k ≤ E`
  have hg_zero : ∀ k ≤ E, g.coeff k = 0 := by
    have hdvd_deriv : Polynomial.X ^ E ∣ ((1 + u₁) * (1 + u₂)) * Polynomial.derivative g := by
      have h1 : (1 + u₁) * Polynomial.derivative (L u₁) = (1 - (-u₁) ^ E) * Polynomial.derivative u₁ :=
        q17 E u₁
      have h2 : (1 + u₂) * Polynomial.derivative (L u₂) = (1 - (-u₂) ^ E) * Polynomial.derivative u₂ :=
        q17 E u₂
      have h3 : (1 + u₃) * Polynomial.derivative (L u₃) = (1 - (-u₃) ^ E) * Polynomial.derivative u₃ :=
        q17 E u₃
      have h13 : 1 + u₃ = (1 + u₁) * (1 + u₂) := by dsimp [u₃]; ring
      have hdu3 : Polynomial.derivative u₃ =
          (1 + u₂) * Polynomial.derivative u₁ + (1 + u₁) * Polynomial.derivative u₂ := by
        have hdm : Polynomial.derivative (u₁ * u₂) =
            Polynomial.derivative u₁ * u₂ + u₁ * Polynomial.derivative u₂ :=
          Polynomial.derivative_mul
        have hstep : Polynomial.derivative (u₁ + u₂ + u₁ * u₂) =
            Polynomial.derivative u₁ + Polynomial.derivative u₂ + Polynomial.derivative (u₁ * u₂) := by
          rw [map_add, map_add]
        change Polynomial.derivative (u₁ + u₂ + u₁ * u₂) = _
        rw [hstep, hdm]; ring
      have hid : ((1 + u₁) * (1 + u₂)) * Polynomial.derivative g =
          -((-u₃) ^ E * Polynomial.derivative u₃) +
          (1 + u₂) * ((-u₁) ^ E * Polynomial.derivative u₁) +
          (1 + u₁) * ((-u₂) ^ E * Polynomial.derivative u₂) := by
        have hg_d : Polynomial.derivative g =
            Polynomial.derivative (L u₃) - (Polynomial.derivative (L u₁) + Polynomial.derivative (L u₂)) := by
          dsimp [g]; rw [map_sub, map_add]
        rw [hg_d]
        have hstep1 : ((1 + u₁) * (1 + u₂)) * Polynomial.derivative (L u₃) =
            (1 - (-u₃) ^ E) * Polynomial.derivative u₃ := by rw [← h13, h3]
        have hstep2 : ((1 + u₁) * (1 + u₂)) * Polynomial.derivative (L u₁) =
            (1 + u₂) * ((1 - (-u₁) ^ E) * Polynomial.derivative u₁) := by
          rw [← h1]; ring
        have hstep3 : ((1 + u₁) * (1 + u₂)) * Polynomial.derivative (L u₂) =
            (1 + u₁) * ((1 - (-u₂) ^ E) * Polynomial.derivative u₂) := by
          rw [← h2]; ring
        calc ((1 + u₁) * (1 + u₂)) *
              (Polynomial.derivative (L u₃) - (Polynomial.derivative (L u₁) + Polynomial.derivative (L u₂)))
            = ((1 + u₁) * (1 + u₂)) * Polynomial.derivative (L u₃) -
              ((1 + u₁) * (1 + u₂)) * Polynomial.derivative (L u₁) -
              ((1 + u₁) * (1 + u₂)) * Polynomial.derivative (L u₂) := by ring
          _ = (1 - (-u₃) ^ E) * Polynomial.derivative u₃ -
              (1 + u₂) * ((1 - (-u₁) ^ E) * Polynomial.derivative u₁) -
              (1 + u₁) * ((1 - (-u₂) ^ E) * Polynomial.derivative u₂) := by
                rw [hstep1, hstep2, hstep3]
          _ = _ := by rw [hdu3]; ring
      rw [hid]
      have hXu1 : Polynomial.X ∣ -u₁ := ⟨-Polynomial.C a, by dsimp [u₁]; ring⟩
      have hXu2 : Polynomial.X ∣ -u₂ := ⟨-Polynomial.C b, by dsimp [u₂]; ring⟩
      have hXu3 : Polynomial.X ∣ -u₃ :=
        ⟨-(Polynomial.C a + Polynomial.C b + Polynomial.C a * Polynomial.C b * Polynomial.X), by
          dsimp [u₃, u₁, u₂]; ring⟩
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXu3 E) _).neg_right
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXu1 E) _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXu2 E) _) _
    have hconst : ((1 + u₁) * (1 + u₂)).coeff 0 = 1 := by
      simp [u₁, u₂, Polynomial.coeff_mul]
    have hderiv0 := q20 hconst hdvd_deriv
    intro k hkE
    cases k with
    | zero =>
      have : g.eval 0 = 0 := by
        have hL0 : ∀ u : Polynomial ℚ, u.eval 0 = 0 → (L u).eval 0 = 0 := by
          intro u hu0
          simp only [L, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, hu0]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
          rw [zero_pow (by omega), mul_zero]
        have hu10 : u₁.eval 0 = 0 := by simp [u₁]
        have hu20 : u₂.eval 0 = 0 := by simp [u₂]
        have hu30 : u₃.eval 0 = 0 := by simp [u₃, hu10, hu20]
        simp [g, hL0 _ hu10, hL0 _ hu20, hL0 _ hu30]
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact this
    | succ m =>
      have hd := hderiv0 m (by omega)
      rw [Polynomial.coeff_derivative] at hd
      have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hd).resolve_right hm0
  -- Show `q1 p 0 ((p : ℚ)^E * g.coeff k)` for every `k`
  have hu1_val : ∀ k, q1 p 0 (u₁.coeff k) := by
    intro k
    simp only [u₁, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs
    · simpa using ha0
    · simpa using q10 p hp 0
  have hu2_val : ∀ k, q1 p 0 (u₂.coeff k) := by
    intro k
    simp only [u₂, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs
    · simpa using hb0
    · simpa using q10 p hp 0
  have hu3_val : ∀ k, q1 p 0 (u₃.coeff k) := by
    intro k
    simp only [u₃, Polynomial.coeff_add]
    exact q6 hp (q6 hp (hu1_val k) (hu2_val k))
      (q30 hp hu1_val hu2_val k)
  have hg_val : ∀ k, q1 p 0 ((p : ℚ) ^ E * g.coeff k) := by
    have hL_val : ∀ u : Polynomial ℚ, (∀ k, q1 p 0 (u.coeff k)) →
        ∀ k, q1 p 0 ((p : ℚ) ^ E * (L u).coeff k) := by
      intro u hu k
      simp only [L, Polynomial.finsetSum_coeff, Finset.mul_sum, Polynomial.coeff_C_mul]
      refine q14 hp _ 0 _ fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hjE : j ≤ E := (Finset.mem_Icc.1 hj).2
      have hvpj : padicValNat p j ≤ E := (q37 hp hj1).le.trans hjE
      have hdiv := q7 (Nat.zero_le _) (q22 hp (by omega : j ≠ 0) hvpj)
      have hsign : q1 p 0 ((-1 : ℚ) ^ (j - 1)) := by
        have : (-1 : ℚ) ^ (j - 1) = (((-1 : ℤ) ^ (j - 1) : ℤ) : ℚ) := by push_cast; rfl
        rw [this]; exact q5 p hp _
      have h1 := q3 hp (q3 hp hsign hdiv) (q29 hp hu j k)
      rw [zero_add, zero_add] at h1
      convert h1 using 1
      ring
    intro k
    simp only [g, Polynomial.coeff_sub, Polynomial.coeff_add, mul_sub, mul_add]
    exact q21 hp (hL_val u₃ hu3_val k) (q6 hp (hL_val u₁ hu1_val k) (hL_val u₂ hu2_val k))
  rw [← heval, Polynomial.eval_eq_sum_range]
  refine q14 hp _ E _ fun k _ => ?_
  by_cases hk : k ≤ E
  · rw [hg_zero k hk, zero_mul]; exact q10 p hp E
  · have hge : E ≤ 2 * k - E := by omega
    have hpow : ((p : ℚ) ^ 2) ^ k = (p : ℚ) ^ (2 * k - E) * (p : ℚ) ^ E := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hrew : g.coeff k * ((p : ℚ) ^ (2 * k - E) * (p : ℚ) ^ E) =
        (p : ℚ) ^ (2 * k - E) * ((p : ℚ) ^ E * g.coeff k) := by ring
    rw [hrew]
    have hp_term : q1 p (2 * k - E) ((p : ℚ) ^ (2 * k - E)) :=
      ⟨1, 1, fun h => hp.not_dvd_one h, by simp⟩
    have hprod := q3 hp hp_term (hg_val k)
    rw [add_zero] at hprod
    exact q7 hge hprod

lemma q33 {ι : Type*} {p E : ℕ} (hp : p.Prime)
    (S : Finset ι) (x : ι → ℚ) (hx : ∀ i ∈ S, q1 p 2 (x i)) :
    q1 p 2 ((∏ i ∈ S, (1 + x i)) - 1) ∧
    q1 p E (q4 E ((∏ i ∈ S, (1 + x i)) - 1) - ∑ i ∈ S, q4 E (x i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using q10 p hp 2, ?_⟩
    have h0 : q4 E 0 = 0 := by
      unfold q4
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), mul_zero]
    simp [h0, q10 p hp E]
  | insert a S ha ih =>
    have hxa : q1 p 2 (x a) := hx a (Finset.mem_insert_self a S)
    obtain ⟨hS2, hSlog⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    set y : ℚ := (∏ i ∈ S, (1 + x i)) - 1
    have hprod_eq : (∏ i ∈ insert a S, (1 + x i)) - 1 = x a + y + x a * y := by
      rw [Finset.prod_insert ha]
      simp only [y]; ring
    rw [hprod_eq, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · exact q6 hp (q6 hp hxa hS2) (q7 (by omega) (q3 hp hxa hS2))
    · have hmul := q19 (E := E) hp hxa hS2
      have hcomb := q6 hp hmul hSlog
      convert hcomb using 1
      ring

lemma q47 {p E : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : q1 p 2 x) (hy : q1 p 2 y) :
    q1 p 2 ((1 + x) / (1 + y) - 1) ∧
    q1 p E (q4 E ((1 + x) / (1 + y) - 1) - (q4 E x - q4 E y)) := by
  have hy1 : q1 p 1 y := q7 (by omega) hy
  have hy_ne : 1 + y ≠ 0 := by
    rcases hy1 with ⟨a, b, hb, rfl⟩
    intro h0
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hb (h ▸ dvd_zero p)
    have hnum : (b : ℤ) + (p : ℤ) * a = 0 := by
      have : ((b : ℚ) + (p : ℚ) * (a : ℚ)) / (b : ℚ) = 0 := by
        rw [← h0]; simp only [pow_one]; field_simp [hb0]
      have := (div_eq_zero_iff.1 this).resolve_right hb0
      exact_mod_cast this
    have hdvd : (p : ℤ) ∣ (b : ℤ) := ⟨-a, by linarith⟩
    exact hb (Int.natCast_dvd_natCast.1 hdvd)
  set z : ℚ := (x - y) / (1 + y)
  have hz_eq : (1 + x) / (1 + y) - 1 = z := by
    simp only [z]; field_simp [hy_ne]; ring
  have hz2 : q1 p 2 z := q15 hp hy1 (q21 hp hx hy)
  have hxy : y + z + y * z = x := by
    simp only [z]; field_simp [hy_ne]; ring
  rw [hz_eq]
  refine ⟨hz2, ?_⟩
  have hmul := q19 (E := E) hp hy hz2
  rw [hxy] at hmul
  have hneg := q63 hmul
  convert hneg using 1
  ring

/- ### Part 4: Wolstenholme's `S_2 ≡ 0 (mod p)` and Odd Polynomials `Q_j(N)` -/

lemma q60 {p : ℕ} (hp : p.Prime) (hpgt3 : 3 < p) :
    q1 p 1 (∑ r ∈ Finset.Icc 1 (p - 1), (((r * (p - r) : ℕ) : ℚ)⁻¹)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- In `ZMod p`, `∑_{r=1}^{p-1} (r * (p - r))⁻¹ = - ∑_{r=1}^{p-1} r⁻¹ ^ 2 = 0`
  have hsum_zmod : (∑ x : ZMod p, (x⁻¹) ^ 2) = 0 := by
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (2 : ZMod p) (by
      intro h2
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
      have := Nat.le_of_dvd (by norm_num) hd; omega)
    have hshift : (∑ x : ZMod p, (x⁻¹) ^ 2) = ∑ x : ZMod p, ((e x)⁻¹) ^ 2 :=
      (Equiv.sum_comp e (fun x => (x⁻¹) ^ 2)).symm
    have h4 : (∑ x : ZMod p, ((e x)⁻¹) ^ 2) = (4 : ZMod p)⁻¹ * (∑ x : ZMod p, (x⁻¹) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((2 * x)⁻¹) ^ 2 = (4 : ZMod p)⁻¹ * (x⁻¹) ^ 2
      rw [mul_inv, mul_pow, show ((2 : ZMod p)⁻¹) ^ 2 = (4 : ZMod p)⁻¹ by
        rw [inv_pow]; congr 1; norm_num]
    have hmul4 : (4 : ZMod p) * (∑ x : ZMod p, (x⁻¹) ^ 2) = (∑ x : ZMod p, (x⁻¹) ^ 2) := by
      have h4ne : (4 : ZMod p) ≠ 0 := by
        intro h40
        have hd : p ∣ 2 * 2 := (ZMod.natCast_eq_zero_iff 4 p).1 (by simpa using h40)
        rcases hp.dvd_mul.1 hd with h2 | h2 <;>
          (have := Nat.le_of_dvd (by norm_num) h2; omega)
      calc (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2
          = (4 : ZMod p) * ((4 : ZMod p)⁻¹ * ∑ x : ZMod p, (x⁻¹) ^ 2) := by rw [← h4, ← hshift]
        _ = ∑ x : ZMod p, (x⁻¹) ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ h4ne, one_mul]
    have h3 : (3 : ZMod p) * (∑ x : ZMod p, (x⁻¹) ^ 2) = 0 := by
      calc (3 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2
          = (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 - ∑ x : ZMod p, (x⁻¹) ^ 2 := by ring
        _ = 0 := sub_eq_zero.2 hmul4
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h30
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using h30)
      have := Nat.le_of_dvd (by norm_num) hd; omega
    exact (mul_eq_zero.1 h3).resolve_left h3ne
  -- Common denominator `D = ∏_{r=1}^{p-1} (r * (p - r))`, coprime to `p`
  let D : ℕ := ∏ r ∈ Finset.Icc 1 (p - 1), (r * (p - r))
  have hnotD : ¬ p ∣ D := by
    intro hd
    rw [Prime.dvd_finsetProd_iff hp.prime] at hd
    obtain ⟨r, hr, hpr⟩ := hd
    simp only [Finset.mem_Icc] at hr
    rcases hp.dvd_mul.1 hpr with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  let N : ℕ := ∑ r ∈ Finset.Icc 1 (p - 1), (D / (r * (p - r)))
  have hsum_eq : ∑ r ∈ Finset.Icc 1 (p - 1), (((r * (p - r) : ℕ) : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hnotD (h0 ▸ dvd_zero p)
    rw [eq_div_iff hD0, Finset.sum_mul]
    simp only [N, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_dvd : r * (p - r) ∣ D := Finset.dvd_prod_of_mem _ hr
    have hr0 : ((r * (p - r) : ℕ) : ℚ) ≠ 0 := by
      simp only [Finset.mem_Icc] at hr
      exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hmul : ((D / (r * (p - r)) : ℕ) : ℚ) * ((r * (p - r) : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hr_dvd
    field_simp [hr0]
    linarith
  have hp_dvd_N : p ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hDne : (D : ZMod p) ≠ 0 := fun h => hnotD ((ZMod.natCast_eq_zero_iff D p).1 h)
    have hterm : ∀ r ∈ Finset.Icc 1 (p - 1),
        ((D / (r * (p - r)) : ℕ) : ZMod p) = -(D : ZMod p) * ((r : ZMod p)⁻¹) ^ 2 := by
      intro r hr
      have hr_dvd : r * (p - r) ∣ D := Finset.dvd_prod_of_mem _ hr
      have hr_le : r ≤ p := by simp only [Finset.mem_Icc] at hr; omega
      have hrne : (r : ZMod p) ≠ 0 := by
        intro h0
        have hd := (ZMod.natCast_eq_zero_iff r p).1 h0
        simp only [Finset.mem_Icc] at hr
        have := Nat.le_of_dvd (by omega) hd; omega
      have hprod_z : ((r * (p - r) : ℕ) : ZMod p) = -((r : ZMod p) ^ 2) := by
        rw [Nat.cast_mul, Nat.cast_sub hr_le, ZMod.natCast_self, zero_sub]; ring
      have hmul_z : ((D / (r * (p - r)) : ℕ) : ZMod p) * ((r * (p - r) : ℕ) : ZMod p) = (D : ZMod p) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hr_dvd]
      rw [hprod_z] at hmul_z
      have hinv : ((r : ZMod p) ^ 2) * ((r : ZMod p)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hrne, one_pow]
      calc ((D / (r * (p - r)) : ℕ) : ZMod p)
          = ((D / (r * (p - r)) : ℕ) : ZMod p) * (((r : ZMod p) ^ 2) * ((r : ZMod p)⁻¹) ^ 2) := by
              rw [hinv, mul_one]
        _ = -(((D / (r * (p - r)) : ℕ) : ZMod p) * -((r : ZMod p) ^ 2)) * ((r : ZMod p)⁻¹) ^ 2 := by ring
        _ = -(D : ZMod p) * ((r : ZMod p)⁻¹) ^ 2 := by rw [hmul_z]
    simp only [N, Nat.cast_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbij : ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
      have hp1 : 0 < p := hp.pos
      have h0 : ((0 : ZMod p)⁻¹) ^ 2 = 0 := by simp
      have huniv : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ k ∈ Finset.range p, (((k : ZMod p)⁻¹) ^ 2) := by
        refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ hEq
          simp only [Finset.mem_range] at hk₁ hk₂
          have h1 := congrArg ZMod.val hEq
          rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at h1
        · intro x _
          exact ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      rw [huniv]
      have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, h0, zero_add]
    rw [hbij, hsum_zmod, mul_zero]
  rcases hp_dvd_N with ⟨q, hq⟩
  refine ⟨(q : ℤ), D, hnotD, ?_⟩
  rw [hsum_eq, hq]; push_cast; ring

lemma q43 (a b : ℤ) :
    ∀ r : ℕ, 1 ≤ r → a * b * (a + b) ∣ ((a + b) ^ (2 * r + 1) - a ^ (2 * r + 1) - b ^ (2 * r + 1))
  | 0, hr => by omega
  | 1, _ => ⟨3, by ring⟩
  | r + 2, _ => by
    obtain ⟨q, hq⟩ := q43 a b (r + 1) (by omega)
    let S : ℤ := ∑ i ∈ Finset.range (2 * (r + 1) + 1), (-1 : ℤ) ^ i * a ^ i * b ^ (2 * (r + 1) - i)
    have hS : (a + b) * S = a ^ (2 * (r + 1) + 1) + b ^ (2 * (r + 1) + 1) := by
      have hsum : (a + b) * S =
          (∑ i ∈ Finset.range (2 * (r + 1) + 1), (-1 : ℤ) ^ i * a ^ (i + 1) * b ^ (2 * (r + 1) - i)) +
          (∑ i ∈ Finset.range (2 * (r + 1) + 1), (-1 : ℤ) ^ i * a ^ i * b ^ (2 * (r + 1) + 1 - i)) := by
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
        · ring
        · have hi' : i ≤ 2 * (r + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [show 2 * (r + 1) + 1 - i = (2 * (r + 1) - i) + 1 by omega, pow_succ]; ring
      rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ']
      have hcancel : (∑ i ∈ Finset.range (2 * (r + 1)),
            (-1 : ℤ) ^ i * a ^ (i + 1) * b ^ (2 * (r + 1) - i)) +
          (∑ i ∈ Finset.range (2 * (r + 1)),
            (-1 : ℤ) ^ (i + 1) * a ^ (i + 1) * b ^ (2 * (r + 1) + 1 - (i + 1))) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show 2 * (r + 1) + 1 - (i + 1) = 2 * (r + 1) - i by omega, pow_succ]; ring
      have heven : (-1 : ℤ) ^ (2 * (r + 1)) = 1 := by
        rw [pow_mul]; norm_num
      have hlast : (-1 : ℤ) ^ (2 * (r + 1)) * a ^ (2 * (r + 1) + 1) * b ^ (2 * (r + 1) - 2 * (r + 1)) =
          a ^ (2 * (r + 1) + 1) := by rw [heven, Nat.sub_self]; ring
      have hfirst : (-1 : ℤ) ^ 0 * a ^ 0 * b ^ (2 * (r + 1) + 1 - 0) = b ^ (2 * (r + 1) + 1) := by
        simp
      rw [hlast, hfirst]
      linarith
    refine ⟨(a + b) ^ 2 * q + (a ^ (2 * (r + 1)) + b ^ (2 * (r + 1)) + S), ?_⟩
    have hrec : (a + b) ^ (2 * (r + 2) + 1) - a ^ (2 * (r + 2) + 1) - b ^ (2 * (r + 2) + 1) =
        (a + b) ^ 2 * ((a + b) ^ (2 * (r + 1) + 1) - a ^ (2 * (r + 1) + 1) - b ^ (2 * (r + 1) + 1)) +
        a * b * ((a + b) * (a ^ (2 * (r + 1)) + b ^ (2 * (r + 1))) + (a ^ (2 * (r + 1) + 1) + b ^ (2 * (r + 1) + 1))) := by
      have e1 : 2 * (r + 2) + 1 = (2 * (r + 1) + 1) + 2 := by omega
      have e2 : 2 * (r + 1) + 1 = 2 * (r + 1) + 1 := rfl
      rw [e1, pow_add, pow_add, pow_add, pow_succ a (2 * (r + 1)), pow_succ b (2 * (r + 1))]
      ring
    rw [hrec, hq, ← hS]; ring

noncomputable def q2 : ℕ → Polynomial ℤ
  | 0 => 1
  | r + 1 => q2 r * (Polynomial.X - Polynomial.C (r : ℤ))

lemma q16 (r : ℕ) : (q2 r).natDegree = r ∧ (q2 r).Monic := by
  induction r with
  | zero => exact ⟨by simp [q2], Polynomial.monic_one⟩
  | succ r ih =>
    have hlin : (Polynomial.X - Polynomial.C (r : ℤ)).Monic := Polynomial.monic_X_sub_C _
    have hmul := ih.2.mul hlin
    refine ⟨?_, hmul⟩
    rw [q2, ih.2.natDegree_mul hlin, ih.1, Polynomial.natDegree_X_sub_C]

lemma q71 (r : ℕ) :
    (q2 (r + 1)).comp (Polynomial.X + 1) - q2 (r + 1) =
      Polynomial.C ((r + 1 : ℕ) : ℤ) * q2 r := by
  have hprod : ∀ k : ℕ, (q2 (k + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * q2 k := by
    intro k
    induction k with
    | zero => simp [q2]
    | succ k ih =>
      rw [q2, Polynomial.mul_comp, ih, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, q2]
      have hsub : (Polynomial.X + 1 : Polynomial ℤ) - Polynomial.C ((k + 1 : ℕ) : ℤ) =
          Polynomial.X - Polynomial.C (k : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
      rw [hsub]; ring
  rw [hprod r, q2]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

lemma q51 (r : ℕ) : (q2 (r + 1)).eval 0 = 0 := by
  induction r with
  | zero => simp [q2]
  | succ r ih => rw [q2, Polynomial.eval_mul, ih, zero_mul]

lemma q35 : ∀ (d : ℕ) (P : Polynomial ℤ), P.natDegree ≤ d →
    ∃ c : ℕ → ℤ, P = ∑ r ∈ Finset.range (d + 1), Polynomial.C (c r) * q2 r
  | 0, P, hP => by
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Finset.sum_range_one, q2, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hP
  | d + 1, P, hP => by
    let lead : ℤ := P.coeff (d + 1)
    let Q : Polynomial ℤ := P - Polynomial.C lead * q2 (d + 1)
    have hQdeg : Q.natDegree ≤ d := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
      intro k hk
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkeq : k = d + 1
      · subst hkeq
        have hmon := (q16 (d + 1)).2
        have hdeg := (q16 (d + 1)).1
        have hc : (q2 (d + 1)).coeff (d + 1) = 1 := by
          have hlc := hmon.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg] at hlc
        rw [hc, mul_one, sub_self]
      · have hgt : d + 1 < k := by omega
        have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hF0 : (q2 (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(q16 (d + 1)).1]; omega)
        rw [hP0, hF0, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := q35 d Q hQdeg
    refine ⟨fun r => if r = d + 1 then lead else c r, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hrest : ∑ r ∈ Finset.range (d + 1),
        Polynomial.C (if r = d + 1 then lead else c r) * q2 r = Q := by
      rw [hc]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r ≠ d + 1 := by have := Finset.mem_range.1 hr; omega
      rw [if_neg hne]
    rw [hrest]
    simp only [Q]; ring

lemma q46 (Q : Polynomial ℚ) (k : ℕ) :
    (Q.comp (-Polynomial.X)).coeff k = (-1 : ℚ) ^ k * Q.coeff k := by
  induction Q using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihf, ihg]; ring
  | monomial n a =>
    have hnegX : (-Polynomial.X : Polynomial ℚ) ^ n =
        Polynomial.C ((-1 : ℚ) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow]; simp
    rw [Polynomial.monomial_comp, hnegX, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · have h' : n ≠ k := Ne.symm h; simp [h, h']

lemma q41 (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k =
      (∑ r ∈ Finset.range m, f (2 * r)) + (∑ r ∈ Finset.range m, f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

def q24 (j N : ℕ) : ℚ :=
  ∑ m ∈ Finset.range N, ((m * (m + 1) : ℕ) : ℚ) ^ j

lemma q62 (N : ℕ) : q24 1 N = ((N : ℚ) ^ 3 - (N : ℚ)) / 3 := by
  induction N with
  | zero => simp [q24]
  | succ N ih =>
    unfold q24 at ih ⊢
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

lemma q56 (j : ℕ) :
    ∃ (c : ℕ → ℚ),
      (∀ r, ∃ f : ℕ → ℤ, c r = ∑ d ∈ Finset.range (2 * j + 1), (f d : ℚ) / ((d + 1 : ℕ) : ℚ)) ∧
      (∀ N : ℕ, q24 j N = ∑ r ∈ Finset.range (j + 1), c r * (N : ℚ) ^ (2 * r + 1)) := by
  let P : Polynomial ℤ := (Polynomial.X * (Polynomial.X + 1)) ^ j
  have hPdeg : P.natDegree ≤ 2 * j := by
    have h1 : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree ≤ 2 := by
      have hX1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 := by
        calc (Polynomial.X + 1 : Polynomial ℤ).natDegree
            ≤ max (Polynomial.X : Polynomial ℤ).natDegree (1 : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp
      calc (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree
          ≤ (Polynomial.X : Polynomial ℤ).natDegree + (Polynomial.X + 1 : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by rw [Polynomial.natDegree_X]; omega
        _ = 2 := rfl
    calc P.natDegree ≤ j * (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ j * 2 := Nat.mul_le_mul_left j h1
      _ = 2 * j := by ring
  obtain ⟨α, hα⟩ := q35 (2 * j) P hPdeg
  let Q : Polynomial ℚ :=
    ∑ d ∈ Finset.range (2 * j + 1),
      Polynomial.C ((α d : ℚ) / ((d + 1 : ℕ) : ℚ)) * (q2 (d + 1)).map (Int.castRingHom ℚ)
  have hQ0 : Q.eval 0 = 0 := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h0 : (0 : ℚ) = Int.castRingHom ℚ 0 := by simp
    rw [h0, Polynomial.eval_map_apply, q51]; simp
  have hQdiff : Q.comp (Polynomial.X + 1) - Q = P.map (Int.castRingHom ℚ) := by
    have hcomp_sum : Q.comp (Polynomial.X + 1) =
        ∑ d ∈ Finset.range (2 * j + 1),
          (Polynomial.C ((α d : ℚ) / ((d + 1 : ℕ) : ℚ)) *
            (q2 (d + 1)).map (Int.castRingHom ℚ)).comp (Polynomial.X + 1) := by
      dsimp only [Q]
      exact map_sum (Polynomial.compRingHom (Polynomial.X + 1)) _ _
    rw [hcomp_sum]
    dsimp only [Q]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ d ∈ Finset.range (2 * j + 1),
        (Polynomial.C ((α d : ℚ) / ((d + 1 : ℕ) : ℚ)) *
          (q2 (d + 1)).map (Int.castRingHom ℚ)).comp (Polynomial.X + 1) -
        Polynomial.C ((α d : ℚ) / ((d + 1 : ℕ) : ℚ)) *
          (q2 (d + 1)).map (Int.castRingHom ℚ) =
        Polynomial.C (α d : ℚ) * (q2 d).map (Int.castRingHom ℚ) := by
      intro d _
      rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub]
      have hmap_diff : ((q2 (d + 1)).map (Int.castRingHom ℚ)).comp (Polynomial.X + 1) -
          (q2 (d + 1)).map (Int.castRingHom ℚ) =
          Polynomial.C ((d + 1 : ℕ) : ℚ) * (q2 d).map (Int.castRingHom ℚ) := by
        have hcomp : ((q2 (d + 1)).map (Int.castRingHom ℚ)).comp (Polynomial.X + 1) =
            ((q2 (d + 1)).comp (Polynomial.X + 1)).map (Int.castRingHom ℚ) := by
          rw [Polynomial.map_comp]; simp
        rw [hcomp, ← Polynomial.map_sub, q71 d, Polynomial.map_mul, Polynomial.map_C]
        simp
      rw [hmap_diff, ← mul_assoc, ← Polynomial.C_mul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [Finset.sum_congr rfl hterm, hα, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun d _ => by simp
  have hQeval : ∀ N : ℕ, Q.eval (N : ℚ) = q24 j N := by
    intro N
    induction N with
    | zero => simpa [q24] using hQ0
    | succ N ih =>
      unfold q24 at ih ⊢
      rw [Finset.sum_range_succ, ← ih]
      have hd := congrArg (Polynomial.eval (N : ℚ)) hQdiff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] at hd
      have hPeval : (P.map (Int.castRingHom ℚ)).eval (N : ℚ) = ((N * (N + 1) : ℕ) : ℚ) ^ j := by
        simp [P]
      rw [hPeval] at hd
      push_cast at hd ⊢; linarith
  -- Prove `Q` is an odd polynomial: `Q(-X) = -Q(X)`
  have hQodd : Q.comp (-Polynomial.X) = -Q := by
    let D : Polynomial ℚ := Q + Q.comp (-Polynomial.X)
    have hDnat : ∀ N : ℕ, D.eval (N : ℚ) = 0 := by
      intro N
      induction N with
      | zero => simp [D, hQ0]
      | succ N ih =>
        have h1 : Q.eval ((N : ℚ) + 1) - Q.eval (N : ℚ) = ((N : ℚ) * ((N : ℚ) + 1)) ^ j := by
          have hd := congrArg (Polynomial.eval (N : ℚ)) hQdiff
          simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one, P, Polynomial.map_pow, Polynomial.map_mul,
            Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_pow,
            Polynomial.eval_mul] at hd
          exact hd
        have h2 : Q.eval (-(N : ℚ)) - Q.eval (-((N : ℚ) + 1)) = ((N : ℚ) * ((N : ℚ) + 1)) ^ j := by
          have hd := congrArg (Polynomial.eval (-((N : ℚ) + 1))) hQdiff
          simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one, P, Polynomial.map_pow, Polynomial.map_mul,
            Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_pow,
            Polynomial.eval_mul] at hd
          have heq1 : -((N : ℚ) + 1) + 1 = -(N : ℚ) := by ring
          have heq2 : -((N : ℚ) + 1) * (-(N : ℚ)) = (N : ℚ) * ((N : ℚ) + 1) := by ring
          rw [heq1, heq2] at hd
          exact hd
        have hD0 : Q.eval (N : ℚ) + Q.eval (-(N : ℚ)) = 0 := by
          simpa [D, Polynomial.eval_comp] using ih
        have hgoal : Q.eval ((N : ℚ) + 1) + Q.eval (-((N : ℚ) + 1)) = 0 := by linarith
        simpa [D, Polynomial.eval_comp, Nat.cast_succ] using hgoal
    have hDzero : D = 0 := by
      by_contra hne
      have hfin : (D.roots.toFinset).card < (Finset.range (D.roots.toFinset.card + 1)).card := by
        simp
      have hsub : (Finset.range (D.roots.toFinset.card + 1)).image (fun N : ℕ => (N : ℚ)) ⊆
          D.roots.toFinset := by
        intro x hx
        obtain ⟨N, -, rfl⟩ := Finset.mem_image.1 hx
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 (hDnat N))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
      omega
    exact eq_neg_of_add_eq_zero_right hDzero
  have hQeven : ∀ r : ℕ, Q.coeff (2 * r) = 0 := by
    intro r
    have h := congrArg (fun f : Polynomial ℚ => f.coeff (2 * r)) hQodd
    rw [q46, Polynomial.coeff_neg] at h
    have hev : (-1 : ℚ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul] at h
    linarith
  have hQdeg : Q.natDegree ≤ 2 * j + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    have hdle : d ≤ 2 * j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
    calc (Polynomial.C ((α d : ℚ) / ((d + 1 : ℕ) : ℚ)) *
            (q2 (d + 1)).map (Int.castRingHom ℚ)).natDegree
        ≤ (Polynomial.C ((α d : ℚ) / ((d + 1 : ℕ) : ℚ))).natDegree +
          ((q2 (d + 1)).map (Int.castRingHom ℚ)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + (q2 (d + 1)).natDegree := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left Polynomial.natDegree_map_le 0
      _ = d + 1 := by rw [zero_add, (q16 (d + 1)).1]
      _ ≤ 2 * j + 1 := by omega
  refine ⟨fun r => Q.coeff (2 * r + 1), ?_, ?_⟩
  · intro r
    refine ⟨fun d => α d * (q2 (d + 1)).coeff (2 * r + 1), ?_⟩
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Int.coe_castRingHom]
    refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  · intro N
    rw [← hQeval N, Polynomial.eval_eq_sum_range' (show Q.natDegree < 2 * (j + 1) by omega),
      q41 (fun k => Q.coeff k * (N : ℚ) ^ k) (j + 1)]
    have hzero : ∑ r ∈ Finset.range (j + 1), Q.coeff (2 * r) * (N : ℚ) ^ (2 * r) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hQeven r, zero_mul]
    rw [hzero, zero_add]

/- ### Part 5: Factorial Ratio `G(m)`, `H(N)`, and Robert–Zuber Supercongruence -/

def G (p m : ℕ) : ℚ :=
  ∏ r ∈ Finset.Icc 1 (p - 1), (1 + (p * m : ℚ) / (r : ℚ))

def H (p N : ℕ) : ℚ :=
  ∏ m ∈ Finset.range N, G p m

lemma q31 (p N : ℕ) (hp : 1 ≤ p) :
    ((p * N).factorial : ℚ) =
      (((p - 1).factorial : ℚ) * (p : ℚ)) ^ N * (N.factorial : ℚ) * H p N := by
  induction N with
  | zero => simp [H]
  | succ N ih =>
    have hblock : ((p * (N + 1)).factorial : ℚ) =
        ((p * N).factorial : ℚ) * (∏ r ∈ Finset.Icc 1 (p - 1), ((p * N + r : ℕ) : ℚ)) *
          ((p * (N + 1) : ℕ) : ℚ) := by
      have hstep : ∀ t : ℕ, ((p * N + t).factorial : ℚ) =
          ((p * N).factorial : ℚ) * ∏ r ∈ Finset.Icc 1 t, ((p * N + r : ℕ) : ℚ) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
          calc ((p * N + (t + 1)).factorial : ℚ)
              = (((p * N + t) + 1).factorial : ℚ) := rfl
            _ = ((p * N + (t + 1) : ℕ) : ℚ) * ((p * N + t).factorial : ℚ) := by
                rw [Nat.factorial_succ]; push_cast; ring
            _ = ((p * N + (t + 1) : ℕ) : ℚ) *
                (((p * N).factorial : ℚ) * ∏ r ∈ Finset.Icc 1 t, ((p * N + r : ℕ) : ℚ)) := by
                rw [iht]
            _ = _ := by ring
      have h1 := hstep (p - 1)
      have h2 : p * (N + 1) = (p * N + (p - 1)) + 1 := by rw [mul_add, mul_one]; omega
      calc ((p * (N + 1)).factorial : ℚ)
          = (((p * N + (p - 1)) + 1).factorial : ℚ) := by rw [h2]
        _ = ((p * (N + 1) : ℕ) : ℚ) * ((p * N + (p - 1)).factorial : ℚ) := by
            rw [Nat.factorial_succ, ← h2]; push_cast; rfl
        _ = ((p * (N + 1) : ℕ) : ℚ) *
            (((p * N).factorial : ℚ) * ∏ r ∈ Finset.Icc 1 (p - 1), ((p * N + r : ℕ) : ℚ)) := by
            rw [h1]
        _ = _ := by ring
    have hG : ∏ r ∈ Finset.Icc 1 (p - 1), ((p * N + r : ℕ) : ℚ) =
        ((p - 1).factorial : ℚ) * G p N := by
      have hfac : ((p - 1).factorial : ℚ) = ∏ r ∈ Finset.Icc 1 (p - 1), (r : ℚ) := by
        have h : ∀ t : ℕ, (t.factorial : ℚ) = ∏ r ∈ Finset.Icc 1 t, (r : ℚ) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.prod_insert (by simp), ← iht, Nat.factorial_succ]; push_cast; ring
        exact h (p - 1)
      rw [hfac, G, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hr).1; omega)
      push_cast; field_simp [hr0]; ring
    rw [hblock, ih, hG]
    unfold H
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast; ring

lemma q61 (p n k : ℕ) (hp : 1 ≤ p) (hk : k ≤ n) :
    ((p * n).choose (p * k) : ℚ) * (H p k * H p (n - k)) =
      (n.choose k : ℚ) * H p n := by
  have h1 : ((p * n).choose (p * k) : ℚ) * ((p * k).factorial : ℚ) * ((p * (n - k)).factorial : ℚ) =
      ((p * n).factorial : ℚ) := by
    have hle : p * k ≤ p * n := Nat.mul_le_mul_left p hk
    have := Nat.choose_mul_factorial_mul_factorial hle
    rw [show p * n - p * k = p * (n - k) by rw [Nat.mul_sub_left_distrib]] at this
    exact_mod_cast this
  have h2 : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [q31 p n hp, q31 p k hp, q31 p (n - k) hp] at h1
  set C : ℚ := ((p - 1).factorial : ℚ) * (p : ℚ)
  have hC0 : C ^ n ≠ 0 := by
    have : C ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (by omega))
    exact pow_ne_zero n this
  have hf0 : (k.factorial : ℚ) * ((n - k).factorial : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hCn : C ^ k * C ^ (n - k) = C ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
  have heq : C ^ n * ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) *
      (((p * n).choose (p * k) : ℚ) * (H p k * H p (n - k))) =
      C ^ n * ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) * ((n.choose k : ℚ) * H p n) := by
    calc C ^ n * ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) *
          (((p * n).choose (p * k) : ℚ) * (H p k * H p (n - k)))
        = ((p * n).choose (p * k) : ℚ) * (C ^ k * (k.factorial : ℚ) * H p k) *
          (C ^ (n - k) * ((n - k).factorial : ℚ) * H p (n - k)) := by rw [← hCn]; ring
      _ = C ^ n * (n.factorial : ℚ) * H p n := h1
      _ = C ^ n * ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) * H p n := by rw [h2]
      _ = _ := by ring
  exact mul_left_cancel₀ (mul_ne_zero hC0 hf0) heq

lemma q100 (p m : ℕ) (hp : 2 ≤ p) :
    (G p m) ^ 2 =
      ∏ r ∈ Finset.Icc 1 (p - 1),
        (1 + ((p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ)) / ((r * (p - r) : ℕ) : ℚ)) := by
  have hrev : G p m = ∏ r ∈ Finset.Icc 1 (p - 1), (1 + (p * m : ℚ) / ((p - r : ℕ) : ℚ)) := by
    unfold G
    refine Finset.prod_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ hEq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨p - r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [Finset.mem_Icc] at hr
      rw [show p - (p - r) = r by omega]
  rw [sq]
  conv_lhs => arg 2; rw [hrev]
  unfold G
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr => ?_
  simp only [Finset.mem_Icc] at hr
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpr0 : ((p - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : (r : ℚ) + ((p - r : ℕ) : ℚ) = (p : ℚ) := by
    exact_mod_cast (show r + (p - r) = p by omega)
  push_cast
  field_simp [hr0, hpr0]
  linear_combination ((p : ℚ) * (m : ℚ)) * hsum

lemma q55 {p : ℕ} (hp : p.Prime) (m : ℕ) : q1 p 1 (G p m - 1) := by
  have hprod : ∀ S : Finset ℕ, (∀ r ∈ S, q1 p 1 ((p * m : ℚ) / (r : ℚ))) →
      q1 p 1 ((∏ r ∈ S, (1 + (p * m : ℚ) / (r : ℚ))) - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using q10 p hp 1
    | insert a S ha ih =>
      intro hS
      have h1 := hS a (Finset.mem_insert_self a S)
      have h2 := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
      rw [Finset.prod_insert ha]
      have hid : (1 + (p * m : ℚ) / (a : ℚ)) * (∏ r ∈ S, (1 + (p * m : ℚ) / (r : ℚ))) - 1 =
          (p * m : ℚ) / (a : ℚ) + ((∏ r ∈ S, (1 + (p * m : ℚ) / (r : ℚ))) - 1) +
          ((p * m : ℚ) / (a : ℚ)) * ((∏ r ∈ S, (1 + (p * m : ℚ) / (r : ℚ))) - 1) := by ring
      rw [hid]
      exact q6 hp (q6 hp h1 h2) (q7 (by omega) (q3 hp h1 h2))
  refine hprod (Finset.Icc 1 (p - 1)) fun r hr => ?_
  simp only [Finset.mem_Icc] at hr
  have hnotr : ¬ p ∣ r := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  exact ⟨(m : ℤ), r, hnotr, by simp [pow_one]⟩

lemma q18 {p : ℕ} (hp : p.Prime) (N : ℕ) : q1 p 1 (H p N - 1) := by
  induction N with
  | zero => simpa [H] using q10 p hp 1
  | succ N ih =>
    have hG := q55 hp N
    rw [H, Finset.prod_range_succ]
    have hid : H p N * G p N - 1 = (H p N - 1) + (G p N - 1) + (H p N - 1) * (G p N - 1) := by
      ring
    change q1 p 1 (H p N * G p N - 1)
    rw [hid]
    exact q6 hp (q6 hp ih hG) (q7 (by omega) (q3 hp ih hG))

lemma q38 {p : ℕ} (hp : p.Prime) (N : ℕ) : H p N ≠ 0 := by
  have h1 := q18 hp N
  rcases h1 with ⟨a, b, hb, hq⟩
  intro h0
  rw [h0, zero_sub] at hq
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hb (h ▸ dvd_zero p)
  have heq : -(b : ℚ) = (p : ℚ) * (a : ℚ) := by
    have := congrArg (fun x : ℚ => x * (b : ℚ)) hq
    simp only [pow_one] at this
    field_simp [hb0] at this
    linarith
  have heqZ : -(b : ℤ) = (p : ℤ) * a := by exact_mod_cast heq
  exact hb (Int.natCast_dvd_natCast.1 ⟨-a, by linarith⟩)

lemma q50 {p : ℕ} (hp : p.Prime) (hpgt3 : 3 < p) (a b : ℕ)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    q1 p (3 + padicValNat p a + padicValNat p b + padicValNat p (a + b))
      (H p (a + b) / (H p a * H p b) - 1) := by
  set E : ℕ := 3 + padicValNat p a + padicValNat p b + padicValNat p (a + b)
  let T : ℕ → ℚ := fun j => ∑ r ∈ Finset.Icc 1 (p - 1), (((r * (p - r) : ℕ) : ℚ)⁻¹) ^ j
  have hT_val : ∀ j : ℕ, q1 p 0 (T j) := fun j =>
    q14 hp _ 0 _ fun r hr => by
      simp only [Finset.mem_Icc] at hr
      have hnot : ¬ p ∣ (r * (p - r)) := fun hd =>
        (hp.dvd_mul.1 hd).elim
          (fun h1 => by have := Nat.le_of_dvd (by omega) h1; omega)
          (fun h2 => by have := Nat.le_of_dvd (by omega) h2; omega)
      have hinv : q1 p 0 (((r * (p - r) : ℕ) : ℚ)⁻¹) :=
        ⟨1, r * (p - r), hnot, by simp⟩
      simpa using q42 hp hinv j
  -- Compute `q4 E (H p N ^ 2 - 1)` for any `N`
  have hHsq : ∀ N : ℕ,
      q1 p 2 (H p N ^ 2 - 1) ∧
      q1 p E (q4 E (H p N ^ 2 - 1) -
        ∑ j ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j * q24 j N) := by
    intro N
    have hGsq : ∀ m : ℕ,
        q1 p 2 (G p m ^ 2 - 1) ∧
        q1 p E (q4 E (G p m ^ 2 - 1) -
          ∑ j ∈ Finset.Icc 1 E,
            ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j *
              ((m * (m + 1) : ℕ) : ℚ) ^ j) := by
      intro m
      have hx : ∀ r ∈ Finset.Icc 1 (p - 1),
          q1 p 2 (((p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ)) / ((r * (p - r) : ℕ) : ℚ)) := by
        intro r hr
        simp only [Finset.mem_Icc] at hr
        have hnot : ¬ p ∣ (r * (p - r)) := fun hd =>
          (hp.dvd_mul.1 hd).elim
            (fun h1 => by have := Nat.le_of_dvd (by omega) h1; omega)
            (fun h2 => by have := Nat.le_of_dvd (by omega) h2; omega)
        exact ⟨((m * (m + 1) : ℕ) : ℤ), r * (p - r), hnot, by push_cast; rfl⟩
      have hp_prod := q33 (E := E) hp (Finset.Icc 1 (p - 1)) _ hx
      rw [← q100 p m hp.two_le] at hp_prod
      refine ⟨hp_prod.1, ?_⟩
      have hswap : ∑ r ∈ Finset.Icc 1 (p - 1),
          q4 E (((p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ)) / ((r * (p - r) : ℕ) : ℚ)) =
          ∑ j ∈ Finset.Icc 1 E,
            ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j *
              ((m * (m + 1) : ℕ) : ℚ) ^ j := by
        unfold q4
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [T, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [div_pow, mul_pow, ← pow_mul, div_eq_mul_inv, inv_pow]
        ring
      exact hswap ▸ hp_prod.2
    have hHprod : H p N ^ 2 = ∏ m ∈ Finset.range N, (1 + (G p m ^ 2 - 1)) := by
      rw [H, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m _ => by ring
    have htr := q33 (E := E) hp (Finset.range N) (fun m => G p m ^ 2 - 1)
      (fun m _ => (hGsq m).1)
    rw [← hHprod] at htr
    refine ⟨htr.1, ?_⟩
    have hsum_diff : q1 p E ((∑ m ∈ Finset.range N, q4 E (G p m ^ 2 - 1)) -
        ∑ j ∈ Finset.Icc 1 E,
          ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j * q24 j N) := by
      have hswap : ∑ j ∈ Finset.Icc 1 E,
          ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j * q24 j N =
          ∑ m ∈ Finset.range N, ∑ j ∈ Finset.Icc 1 E,
            ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j *
              ((m * (m + 1) : ℕ) : ℚ) ^ j := by
        unfold q24
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_sub_distrib]
      exact q14 hp _ E _ fun m _ => (hGsq m).2
    have hcomb := q6 hp htr.2 hsum_diff
    convert hcomb using 1
    ring
  -- Combine `H(a+b)^2 / (H(a)^2 * H(b)^2)`
  obtain ⟨hHab2, hHab_log⟩ := hHsq (a + b)
  obtain ⟨hHa2, hHa_log⟩ := hHsq a
  obtain ⟨hHb2, hHb_log⟩ := hHsq b
  set xab : ℚ := H p (a + b) ^ 2 - 1
  set xa : ℚ := H p a ^ 2 - 1
  set xb : ℚ := H p b ^ 2 - 1
  have hprod_ab : q1 p 2 (xa + xb + xa * xb) :=
    q6 hp (q6 hp hHa2 hHb2) (q7 (by omega) (q3 hp hHa2 hHb2))
  have hmul_ab := q19 (E := E) hp hHa2 hHb2
  obtain ⟨hU2, hU_log⟩ := q47 (E := E) hp hHab2 hprod_ab
  set R : ℚ := H p (a + b) / (H p a * H p b)
  have hU_eq : (1 + xab) / (1 + (xa + xb + xa * xb)) - 1 = R ^ 2 - 1 := by
    simp only [xab, xa, xb, R]
    have h1 : 1 + (H p (a + b) ^ 2 - 1) = H p (a + b) ^ 2 := by ring
    have h2 : 1 + (H p a ^ 2 - 1 + (H p b ^ 2 - 1) + (H p a ^ 2 - 1) * (H p b ^ 2 - 1)) =
        (H p a * H p b) ^ 2 := by ring
    rw [h1, h2, div_pow]
  rw [hU_eq] at hU2 hU_log
  -- Prove `q1 p E (q4 E (R^2 - 1))`
  have hΔ_val : q1 p E (∑ j ∈ Finset.Icc 1 E,
      ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j *
        (q24 j (a + b) - q24 j a - q24 j b)) := by
    refine q14 hp _ E _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hprod_val : q1 p (padicValNat p a + padicValNat p b + padicValNat p (a + b))
        (((a * b * (a + b) : ℕ) : ℚ)) := by
      have h1 := q3 hp (q3 hp (q11 hp a)
        (q11 hp b)) (q11 hp (a + b))
      convert h1 using 1; push_cast; ring
    by_cases hj_one : j = 1
    · subst hj_one
      have hQ1 : q24 1 (a + b) - q24 1 a - q24 1 b = ((a * b * (a + b) : ℕ) : ℚ) := by
        rw [q62, q62, q62]; push_cast; ring
      rw [hQ1]
      have hT1 : q1 p 1 (T 1) := by
        simpa [T] using q60 hp hpgt3
      have hp2 : q1 p 2 ((p : ℚ) ^ 2) := ⟨1, 1, fun h => hp.not_dvd_one h, by simp⟩
      have hcomb := q3 hp (q3 hp hp2 hT1) hprod_val
      convert hcomb using 1
      · simp only [E]; omega
      · norm_num
    · have hj2 : 2 ≤ j := by omega
      obtain ⟨c, hc_form, hQ_poly⟩ := q56 j
      have hΔ_poly : q24 j (a + b) - q24 j a - q24 j b =
          ∑ r ∈ Finset.Icc 1 j,
            c r * (((a + b : ℤ) ^ (2 * r + 1) - (a : ℤ) ^ (2 * r + 1) - (b : ℤ) ^ (2 * r + 1) : ℤ) : ℚ) := by
        rw [hQ_poly (a + b), hQ_poly a, hQ_poly b, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        have hrange : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        have h0 : c 0 * ((a + b : ℕ) : ℚ) ^ 1 - c 0 * (a : ℚ) ^ 1 - c 0 * (b : ℚ) ^ 1 = 0 := by
          push_cast; ring
        simp only [Nat.mul_zero, zero_add, h0]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring
      rw [hΔ_poly, Finset.mul_sum]
      refine q14 hp _ E _ fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
      obtain ⟨q_r, hqr⟩ := q43 (a : ℤ) (b : ℤ) r hr1
      obtain ⟨f_r, hfr⟩ := hc_form r
      rw [hqr, hfr, Finset.sum_mul, Finset.mul_sum]
      refine q14 hp _ E _ fun d hd => ?_
      have hdle : d ≤ 2 * j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      have hvj : 4 * padicValNat p j ≤ j - 1 := q23 hp hpgt3 (by omega)
      have hvd : 4 * padicValNat p (d + 1) ≤ 2 * j := by
        have := q23 hp hpgt3 (show 1 ≤ d + 1 by omega)
        omega
      have hexp3 : 3 ≤ 2 * j - padicValNat p j - padicValNat p (d + 1) := by
        by_cases hj2' : j = 2
        · subst hj2'
          have hv2 : padicValNat p 2 = 0 := by
            have : Fact p.Prime := ⟨hp⟩
            exact padicValNat.eq_zero_of_not_dvd fun h => by
              have := Nat.le_of_dvd (by norm_num) h; omega
          omega
        · omega
      have h1 : q1 p (2 * j - padicValNat p j) ((p : ℚ) ^ (2 * j) / (j : ℚ)) :=
        q22 hp (by omega) (by omega)
      have h2 : q1 p (2 * j - padicValNat p j - padicValNat p (d + 1))
          (((p : ℚ) ^ (2 * j) / (j : ℚ)) / ((d + 1 : ℕ) : ℚ)) :=
        q27 hp (by omega) (by omega) h1
      have h2' : q1 p 3 (((p : ℚ) ^ (2 * j) / (j : ℚ)) / ((d + 1 : ℕ) : ℚ)) :=
        q7 hexp3 h2
      have hcoef : q1 p 0 (((-1 : ℚ) ^ (j - 1)) * T j * (f_r d : ℚ) * (q_r : ℚ)) := by
        have hsign : q1 p 0 ((-1 : ℚ) ^ (j - 1)) := by
          have : (-1 : ℚ) ^ (j - 1) = (((-1 : ℤ) ^ (j - 1) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact q5 p hp _
        simpa using q3 hp (q3 hp (q3 hp hsign (hT_val j))
          (q5 p hp (f_r d))) (q5 p hp q_r)
      have htot := q3 hp (q3 hp h2' hprod_val) hcoef
      convert htot using 1
      · simp [E]; omega
      · push_cast; ring
  have hlog_R2 : q1 p E (q4 E (R ^ 2 - 1)) := by
    have hdiff_logs : q1 p E ((q4 E xab - (q4 E xa + q4 E xb)) -
        ∑ j ∈ Finset.Icc 1 E,
          ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j *
            (q24 j (a + b) - q24 j a - q24 j b)) := by
      have h1 := q21 hp (q21 hp hHab_log hHa_log) hHb_log
      have hlin : ∑ j ∈ Finset.Icc 1 E,
          ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j *
            (q24 j (a + b) - q24 j a - q24 j b) =
          (∑ j ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j * q24 j (a + b)) -
          (∑ j ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j * q24 j a) -
          (∑ j ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * (p : ℚ) ^ (2 * j) * T j * q24 j b) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      convert h1 using 1
      rw [hlin]; ring
    have hcomb := q6 hp (q6 hp (q21 hp hU_log hmul_ab) hdiff_logs) hΔ_val
    convert hcomb using 1
    ring
  have hR2_val : q1 p E (R ^ 2 - 1) := q39 hp hU2 hlog_R2
  -- Unsquare: `R - 1 = (R^2 - 1) / (2 * (1 + (R - 1) / 2))`
  have hR1 : q1 p 1 (R - 1) := by
    have h1 := q18 hp (a + b)
    have h2 := q18 hp a
    have h3 := q18 hp b
    have hHaHb : q1 p 1 (H p a * H p b - 1) := by
      have hid : H p a * H p b - 1 = (H p a - 1) + (H p b - 1) + (H p a - 1) * (H p b - 1) := by ring
      rw [hid]
      exact q6 hp (q6 hp h2 h3) (q7 (by omega) (q3 hp h2 h3))
    have hnum : q1 p 1 (H p (a + b) - H p a * H p b) := by
      have : H p (a + b) - H p a * H p b = (H p (a + b) - 1) - (H p a * H p b - 1) := by ring
      rw [this]; exact q21 hp h1 hHaHb
    have hdiv := q15 hp hHaHb hnum
    have hrew : (H p (a + b) - H p a * H p b) / (1 + (H p a * H p b - 1)) = R - 1 := by
      have hha : H p a ≠ 0 := q38 hp a
      have hhb : H p b ≠ 0 := q38 hp b
      simp only [R]; field_simp [hha, hhb]; ring
    rwa [hrew] at hdiv
  have hnot2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
  have hhalf : q1 p 1 ((R - 1) / (2 : ℕ)) := q13 hp hnot2 hR1
  have hstep1 : q1 p E ((R ^ 2 - 1) / (2 : ℕ)) := q13 hp hnot2 hR2_val
  have hstep2 : q1 p E (((R ^ 2 - 1) / (2 : ℕ)) / (1 + (R - 1) / (2 : ℕ))) :=
    q15 hp hhalf hstep1
  have hRadd_ne : R + 1 ≠ 0 := by
    have h2 := q15 hp hhalf (q5 p hp 1)
    intro h0
    have hReq : R - 1 = -2 := by linarith
    rw [hReq] at hR1
    have hd := q26 hp (show q1 p 1 ((-2 : ℤ) : ℚ) by simpa using hR1)
    rw [pow_one, Int.natCast_dvd] at hd
    exact hnot2 hd
  have hEq : ((R ^ 2 - 1) / (2 : ℕ)) / (1 + (R - 1) / (2 : ℕ)) = R - 1 := by
    push_cast
    have h1 : 1 + (R - 1) / 2 = (R + 1) / 2 := by ring
    rw [h1]
    field_simp [hRadd_ne]
    ring
  rwa [hEq] at hstep2

end A181069.RobertZuber

/-!
# The inverse-square residue sum used for A181069

Robert Osburn, Brundaban Sahu and Armin Straub, *Supercongruences for
sporadic sequences*, Lemma 2.2, equation (20), applied at exponent -2.
Multiplication by 2 permutes the residues, and 3 is a unit modulo the
prime power. Translation allows an arbitrary starting point for the block.
-/

namespace A181069.ReciprocalBlock

open Finset

private noncomputable def q8 (N : ℕ) (x : ZMod N) : ZMod N := by
  classical
  exact if IsUnit x then x⁻¹ ^ 2 else 0

private theorem q57 {N : ℕ} (u : (ZMod N)ˣ) :
    q8 N (u : ZMod N) = (↑(u⁻¹) : ZMod N) ^ 2 := by
  classical
  rw [q8, if_pos u.isUnit, ZMod.inv_coe_unit]

private theorem q74 {N : ℕ} (u : (ZMod N)ˣ) (x : ZMod N) :
    (u : ZMod N)^2 * q8 N ((u : ZMod N) * x) = q8 N x := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨v, rfl⟩ := hx
    change (u : ZMod N)^2 * q8 N (↑(u*v) : ZMod N) = q8 N (v : ZMod N)
    rw [q57, q57, ← mul_pow]
    have hc : u * (u * v)⁻¹ = v⁻¹ := by
      calc
        _ = (v⁻¹ * u⁻¹) * u := by rw [mul_inv_rev, mul_comm u]
        _ = v⁻¹ := by rw [mul_assoc, inv_mul_cancel, mul_one]
    exact congrArg (fun z : (ZMod N)ˣ => (z : ZMod N)^2) hc
  · have hux : ¬ IsUnit ((u : ZMod N) * x) := fun h => hx (isUnit_of_mul_isUnit_right h)
    simp [q8, hx, hux]

private theorem q76 (p s : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    [NeZero (p^s)] : (∑ x : ZMod (p^s), q8 (p^s) x) = 0 := by
  have hsmall {a : ℕ} (ha : 0 < a) (hlt : a < p) : a.Coprime (p^s) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_lt hlt)
      (Nat.le_of_dvd ha hd))).symm).pow_right s
  let u := ZMod.unitOfCoprime 2 (hsmall (by decide) (by omega))
  let v := ZMod.unitOfCoprime 3 (hsmall (by decide) (by omega))
  have hu : (u : ZMod (p^s)) = 2 := by simp [u]
  have hv : (v : ZMod (p^s)) = 3 := by simp [v]
  let S := ∑ x : ZMod (p^s), q8 (p^s) x
  have hperm : (∑ x : ZMod (p^s), q8 (p^s) ((u : ZMod (p^s)) * x)) = S :=
    Equiv.sum_comp u.mulLeft (q8 (p^s))
  have hmul : (2 : ZMod (p^s))^2 * S = S := calc
    _ = (u : ZMod (p^s))^2 *
        ∑ x : ZMod (p^s), q8 (p^s) ((u : ZMod (p^s)) * x) := by rw [hperm, hu]
    _ = S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => q74 u x)
  have hz : (3 : ZMod (p^s)) * S = 0 := by linear_combination hmul
  have hvz : (v : ZMod (p^s)) * S = 0 := by simpa only [hv] using hz
  change S = 0
  calc
    S = (↑(v⁻¹) : ZMod (p^s)) * ((v : ZMod (p^s)) * S) :=
      (v.inv_mul_cancel_left S).symm
    _ = 0 := by rw [hvz, mul_zero]

private def q75 (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun j := (j.val : ZMod N)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv x := ZMod.natCast_zmod_val x

/-- Sum the inverse squares at offsets 0 through p^s-1, omitting indices
divisible by p. The starting index is arbitrary. -/
theorem q44 (p s start : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 0 < s) :
    (∑ i ∈ (range (p^s)).filter (fun i => ¬p ∣ start+i),
      (((start+i : ℕ) : ZMod (p^s))⁻¹)^2) = 0 := by
  classical
  letI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Finset.sum_filter]
  calc
    _ = ∑ j ∈ range (p^s), q8 (p^s) ((start+j : ℕ) : ZMod (p^s)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [q8, ZMod.isUnit_natCast_iff_not_dvd_pow hp hs]
    _ = ∑ j : Fin (p^s), q8 (p^s) ((start+j.val : ℕ) : ZMod (p^s)) :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ x : ZMod (p^s), q8 (p^s) x := by
      let e := (q75 (p^s)).trans (Equiv.addLeft (start : ZMod (p^s)))
      calc
        _ = ∑ j : Fin (p^s), q8 (p^s) (e j) := by
          apply Finset.sum_congr rfl
          intro j _
          change q8 (p^s) ((start+j.val : ℕ) : ZMod (p^s)) =
            q8 (p^s) ((start : ZMod (p^s)) + (j.val : ZMod (p^s)))
          rw [Nat.cast_add]
        _ = _ := Equiv.sum_comp e (q8 (p^s))
    _ = 0 := q76 p s hp hp5

/-- The same congruence with the original integer as the summation index. -/
theorem q48 (p s start : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 0 < s) :
    (∑ j ∈ (Ico start (start+p^s)).filter (fun j => ¬p ∣ j),
      ((j : ZMod (p^s))⁻¹)^2) = 0 := by
  classical
  rw [Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_cancel_left, Finset.sum_filter] using
    q44 p s start hp hp5 hs

end A181069.ReciprocalBlock

/-!
# Prefixes of the unit inverse-square sum

Combine after A181069ReciprocalBlock. The modulus p^r is fixed throughout
the subsequent summation by parts. When p^s divides the endpoint, the
inverse-square partial sum vanishes after reduction to the smaller modulus p^s.
-/

namespace A181069.Prefix

open Finset

noncomputable def q9 (p r j : ℕ) : ZMod (p ^ r) :=
  if p ∣ j then 0 else ((j : ZMod (p ^ r))⁻¹) ^ 2

noncomputable def q12 (p r t : ℕ) : ZMod (p ^ r) :=
  ∑ i ∈ range t, q9 p r (i + 1)

theorem q70 (p r s j : ℕ) (hp : p.Prime) (hsr : s ≤ r) :
    ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) (q9 p r j) =
      q9 p s j := by
  let φ := ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s))
  change φ (q9 p r j) = q9 p s j
  by_cases hj : p ∣ j
  · simp [q9, hj]
  · have hur : IsUnit (j : ZMod (p ^ r)) :=
      (ZMod.isUnit_iff_coprime j (p ^ r)).mpr (hp.coprime_pow_of_not_dvd hj)
    have hus : IsUnit (j : ZMod (p ^ s)) :=
      (ZMod.isUnit_iff_coprime j (p ^ s)).mpr (hp.coprime_pow_of_not_dvd hj)
    have hmul : (j : ZMod (p ^ s)) * φ ((j : ZMod (p ^ r))⁻¹) = 1 := by
      simpa only [map_mul, map_natCast, map_one] using
        congrArg φ (ZMod.mul_inv_of_unit _ hur)
    have hinv : φ ((j : ZMod (p ^ r))⁻¹) = (j : ZMod (p ^ s))⁻¹ :=
      hus.mul_left_cancel (hmul.trans (ZMod.mul_inv_of_unit _ hus).symm)
    simp only [q9, if_neg hj, map_pow, hinv]

theorem q84 (p r s t : ℕ) (hp : p.Prime) (hsr : s ≤ r) :
    ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) (q12 p r t) =
      q12 p s t := by
  simp only [q12, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact q70 p r s (i + 1) hp hsr

private theorem q45 (p s a : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 0 < s) : (∑ i ∈ range (p ^ s), q9 p s (a + i)) = 0 := by
  classical
  have h := A181069.ReciprocalBlock.q48 p s a hp hp5 hs
  rw [Finset.sum_filter, Finset.sum_Ico_eq_sum_range] at h
  calc
    _ = ∑ i ∈ range (p ^ s), if ¬p ∣ a + i then
        (((a + i : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hd : p ∣ a + i <;> simp [q9, hd]
    _ = 0 := by simpa only [Nat.add_sub_cancel_left] using h

private theorem q69 (p s c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 0 < s) : q12 p s (c * p ^ s) = 0 := by
  induction c with
  | zero => simp [q12]
  | succ c ih =>
    rw [Nat.succ_mul, q12, Finset.sum_range_add]
    change q12 p s (c * p ^ s) +
      (∑ i ∈ range (p ^ s), q9 p s (c * p ^ s + i + 1)) = 0
    rw [ih, zero_add]
    calc
      _ = ∑ i ∈ range (p ^ s), q9 p s (c * p ^ s + 1 + i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show c * p ^ s + i + 1 = c * p ^ s + 1 + i by omega]
      _ = 0 := q45 p s (c * p ^ s + 1) hp hp5 hs

theorem q65 (p r t s : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hsr : s ≤ r)
    (hst : p ^ s ∣ t) : (p : ZMod (p ^ r)) ^ s ∣ q12 p r t := by
  by_cases hs : s = 0
  · simp [hs]
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  letI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let φ := ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s))
  let x := q12 p r t
  have hz : q12 p s t = 0 := by
    obtain ⟨m, hm⟩ := hst
    rw [hm, Nat.mul_comm (p ^ s) m]
    exact q69 p s m hp hp5 hspos
  have hproj : φ x = 0 := (q84 p r s t hp hsr).trans hz
  have hv : p ^ s ∣ x.val := by
    apply (ZMod.natCast_eq_zero_iff x.val (p ^ s)).mp
    have hmap : φ (x.val : ZMod (p ^ r)) = (x.val : ZMod (p ^ s)) := map_natCast _ _
    rw [← hmap, ZMod.natCast_zmod_val, hproj]
  obtain ⟨w, hw⟩ := hv
  refine ⟨(w : ZMod (p ^ r)), ?_⟩
  change x = (p : ZMod (p ^ r)) ^ s * (w : ZMod (p ^ r))
  calc
    x = (x.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val x).symm
    _ = (((p ^ s) * w : ℕ) : ZMod (p ^ r)) := by rw [hw]
    _ = _ := by simp only [Nat.cast_mul, Nat.cast_pow]

end A181069.Prefix

/-!
Finite summation by parts for the unit-index contribution to A181069.
The auxiliary modules Adjacent and Prefix precede this one when assembling
the single project proof file.
-/

namespace A181069.Abel

open scoped BigOperators

def q52 {R : Type*} [AddCommMonoid R] (f : ℕ → R) (t : ℕ) :=
  ∑ i ∈ Finset.range t, f (i + 1)

private theorem q49 {R : Type*} [AddCommMonoid R] (f : ℕ → R) (t : ℕ) :
    q52 f (t+1) = q52 f t + f (t+1) := Finset.sum_range_succ _ _

theorem q72 {R : Type*} [CommRing R] (w f : ℕ → R) (n : ℕ) :
    q52 (fun j => w j * f j) n +
      q52 (fun j => (w (j+1)-w j) * q52 f j) n =
        w (n+1) * q52 f n := by
  induction n with
  | zero => simp [q52]
  | succ n ih =>
    rw [q49 (fun j => w j * f j) n,
      q49 (fun j => (w (j+1)-w j) * q52 f j) n,
      q49 f n]
    linear_combination ih

end A181069.Abel
namespace A098274

open A181069.RobertZuber

def q86 (b : Bool) (A j : ℕ) : ℕ :=
  if b then (A-1).choose j else A.choose j

def q25 (p a c : ℕ) : ℚ := H p (a+c) / (H p a * H p c)

theorem q58 {p a c x y z : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : p^x ∣ a) (hc : p^y ∣ c) (hs : p^z ∣ a+c) :
    q1 p (3+x+y+z) (q25 p a c - 1) := by
  have h0 : H p 0 = 1 := by simp [H]
  by_cases h : a = 0
  · subst a
    rw [q25, zero_add, h0, one_mul, div_self (q38 hp _), sub_self]
    exact q10 p hp _
  by_cases h' : c = 0
  · subst c
    rw [q25, add_zero, h0, mul_one, div_self (q38 hp _), sub_self]
    exact q10 p hp _
  letI : Fact p.Prime := ⟨hp⟩
  have hx := (padicValNat_dvd_iff_le h).mp ha
  have hy := (padicValNat_dvd_iff_le h').mp hc
  have hz := (padicValNat_dvd_iff_le (show a+c ≠ 0 by omega)).mp hs
  exact q7 (by omega) (q50 hp (by omega) a c (by omega) (by omega))

private theorem q54 (A j : ℕ) (hA : 0 < A) :
    (A : ℚ) * ((A-1).choose j : ℚ) = ((A-j : ℕ) : ℚ) * (A.choose j : ℚ) := by
  have hn := Nat.choose_mul_succ_eq (A-1) j
  rw [Nat.sub_add_cancel hA] at hn
  have h : A * (A-1).choose j = (A-j) * A.choose j := by
    simpa only [Nat.mul_comm] using hn
  exact_mod_cast h

theorem q32 (b : Bool) (p A j : ℕ) (hp : p.Prime)
    (hA : 0 < A) (hj : j ≤ A) :
    (q86 b (p*A) (p*j) : ℚ) = (q86 b A j : ℚ) * q25 p j (A-j) := by
  have hc : ((p*A).choose (p*j) : ℚ) = (A.choose j : ℚ) * q25 p j (A-j) := by
    have hn := mul_ne_zero (q38 hp j) (q38 hp (A-j))
    rw [q25, show j+(A-j) = A by omega, ← mul_div_assoc, eq_div_iff hn]
    exact q61 p A j hp.one_le hj
  cases b with
  | false => exact hc
  | true =>
    change ((p*A-1).choose (p*j) : ℚ) = ((A-1).choose j : ℚ) * _
    have hu := q54 (p*A) (p*j) (Nat.mul_pos hp.pos hA)
    rw [hc, ← Nat.mul_sub_left_distrib] at hu
    simp only [Nat.cast_mul] at hu
    have hl := q54 A j hA
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hAQ : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA)
    apply mul_left_cancel₀ (mul_ne_zero hpQ hAQ)
    linear_combination hu - (p:ℚ) * q25 p j (A-j) * hl

theorem q40 {p e : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : q1 p e (x-1)) (hy : q1 p e (y-1)) :
    q1 p e (x*y-1) := by
  have h1 : q1 p 0 (1:ℚ) := by simpa using q5 p hp 1
  have hy0 : q1 p 0 y := by
    simpa using (q6 hp (q7 (Nat.zero_le e) hy) h1)
  have hxy : q1 p e ((x-1)*y) := by
    simpa only [Nat.add_zero] using q3 hp hx hy0
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact q6 hp hxy hy
end A098274

open A098274 A181069.RobertZuber
namespace Arithmetic376459
lemma q59 {p M i v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hi : i ≤ M) (hdiv : p^v ∣ M) :
  q1 p (3+v+2*min v (padicValNat p i)) (q25 p i (M-i)^3 * q25 p i M - 1) := by
  let t := min v (padicValNat p i)
  have ht : t ≤ v := min_le_left _ _
  have hmt := (pow_dvd_pow p ht).trans hdiv
  have hit : p^t ∣ i := (pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd
  have h1 := q58 hp hp5 hit (Nat.dvd_sub hmt hit) (show p^v ∣ i+(M-i) by rwa [show i+(M-i)=M by omega])
  have h2 := q58 hp hp5 hit hdiv (dvd_add hit hmt)
  have e1 : 3+t+t+v = 3+v+2*t := by omega
  have e2 : 3+t+v+t = 3+v+2*t := by omega
  rw [e1] at h1; rw [e2] at h2
  simpa only [pow_three,mul_assoc] using q40 hp (q40 hp (q40 hp h1 h1) h1) h2
lemma q93 {p M i v : ℕ} (hp : p.Prime) (hi : 0 < i) (hM : 0 < M) (hdiv : p^v ∣ M) :
  q1 p (v-min v (padicValNat p i)) (M.choose i : ℚ) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hz : M.choose i = 0
  · rw [hz,Nat.cast_zero]; exact q10 _ hp _
  have hd : p^v ∣ i * M.choose i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq]; exact dvd_mul_of_dvd_left hdiv _
  have h := (padicValNat_dvd_iff_le (Nat.mul_ne_zero hi.ne' hz)).mp hd
  rw [padicValNat.mul hi.ne' hz] at h
  exact q7 (by omega) (q11 hp _)

def q96 (M i : ℕ) : ℕ := (M.choose i)^3 * (M+i).choose i
lemma q85 {p M i v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hi : i ≤ M) (hM : 0 < M) (hdiv : p^v ∣ M) :
    (p:ℤ)^(3*(v+1)) ∣ (q96 (p*M) (p*i) : ℤ) - (q96 M i : ℤ) := by
  by_cases hz : i=0
  · subst i; simp [q96]
  have hf := q32 false p M i hp hM hi
  have hg := q32 false p (M+i) i hp (by omega) (by omega)
  simp only [q86, Bool.false_eq_true, ite_false, Nat.add_sub_cancel_right] at hf hg
  have hs : (q96 (p*M) (p*i) : ℚ) = (q96 M i : ℚ) * (q25 p i (M-i)^3 * q25 p i M) := by
    simp only [q96,Nat.cast_mul,Nat.cast_pow,←Nat.mul_add,hf,hg]; ring
  have hg0 := q5 p hp ((M+i).choose i : ℤ)
  simp only [Int.cast_natCast] at hg0
  have hv := q3 hp (q42 hp (q93 hp (Nat.pos_of_ne_zero hz) hM hdiv) 3) hg0
  have hb : q1 p (3*(v-min v (padicValNat p i))) (q96 M i : ℚ) := by simpa [q96] using hv
  apply q26 hp
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hs,←mul_sub_one]
  exact q7 (by omega) (q3 hp hb (q59 hp hp5 hi hdiv))



end Arithmetic376459

open Finset
namespace Bridge376459
lemma q83 (n j : ℕ) :
    ∑ i ∈ range (j+1), (n.choose i)^2 * (n-i).choose (j-i) = n.choose j * (n+j).choose j := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ j := Finset.mem_range_succ_iff.mp hi
  rw [Nat.choose_symm h]
  have t := Nat.choose_mul (n := n) h
  nlinarith only [congrArg (fun x : ℕ => n.choose i * x) t]

variable {R : Type*} [CommRing R]
def W (n : ℕ) (x y : R) : R := ∑ i ∈ range (n+1), (n.choose i : R)^2 * x^i * y^(n-i)
def P (n : ℕ) (x y : R) : R := ∑ j ∈ range (n+1), (n.choose j : R) * ((n+j).choose j : R) * x^j * y^(n-j)
lemma q97 (n : ℕ) (x y : R) : W n x (x+y) = P n x y := by
  let f (i k : ℕ) : R := (n.choose i : R)^2 * x^i * (x^k * y^(n-i-k) * ((n-i).choose k : R))
  calc W n x (x+y) = ∑ i ∈ range (n+1), ∑ k ∈ range (n+1-i), f i k := by
         unfold W
         apply sum_congr rfl; intro i hi
         have h : i ≤ n := mem_range_succ_iff.mp hi
         rw [add_pow, mul_sum, show n+1-i = n-i+1 by omega]
       _ = ∑ j ∈ range (n+1), ∑ i ∈ range (j+1), f i (j-i) := (sum_range_diag_flip _ f).symm
       _ = P n x y := by
         unfold P
         apply sum_congr rfl; intro j hj
         have c := congrArg (fun z : ℕ => (z : R)) (q83 n j)
         push_cast at c
         rw [← c, sum_mul, sum_mul]
         apply sum_congr rfl; intro i hi
         have h : i ≤ j := mem_range_succ_iff.mp hi
         have e : n-i-(j-i) = n-j := by omega
         have d : i+(j-i)=j := by omega
         dsimp [f]; rw [e]; rw [show x^j = x^i*x^(j-i) by rw [← pow_add,d]]; ring
lemma q102 (n : ℕ) (x y : R) : P n (-x) (x+y) = W n (-x) y := by
  rw [← q97]; simp

open Polynomial
lemma q89 (n : ℕ) (y : ℤ[X]) :
    (P n (-X) y * W n X y).coeff n = ∑ k ∈ range (n+1), ∑ i ∈ range (n+1),
      ((-1 : ℤ)^k * n.choose k * (n+k).choose k * (n.choose i : ℤ)^2) *
       (if k+i ≤ n then (y^(n-k+(n-i))).coeff (n-(k+i)) else 0) := by
  unfold W P
  rw [sum_mul]
  simp only [mul_sum, finsetSum_coeff]
  apply sum_congr rfl; intro k hk; apply sum_congr rfl; intro i hi
  let c : ℤ := (-1)^k * n.choose k * (n+k).choose k * (n.choose i : ℤ)^2
  change _ = c * _
  have h : (n.choose k : ℤ[X]) * ((n+k).choose k : ℤ[X]) * (-X)^k * y^(n-k) *
       ((n.choose i : ℤ[X])^2 * X^i * y^(n-i)) = C c * (X^(k+i) * y^(n-k+(n-i))) := by
    simp only [c, map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, neg_eq_neg_one_mul (X : ℤ[X]), mul_pow]; ring
  rw [h, coeff_C_mul, coeff_X_pow_mul']
lemma q92 (n : ℕ) (x y : R) : P n (-x) (x+y) * W n x (x+y) = P n x y * W n (-x) y := by
  rw [q102, q97, mul_comm]

end Bridge376459
namespace Bridge376459
open Polynomial

open OMA.S_oeis_a376459
lemma q77 (n : ℕ) : a n = (-1)^n * (P n (-X) (X+1 : ℤ[X]) * W n X (X+1)).coeff n := by
  rw [q89, mul_sum]; unfold a
  apply sum_congr rfl; intro k hk
  have hk' := mem_range_succ_iff.mp hk
  unfold T; rw [mul_sum, mul_sum]
  symm
  calc _ = ∑ i ∈ range (n-k+1), _ := by
         symm; apply sum_subset (range_mono (by omega))
         intro i hi hnot; simp only [mem_range] at hnot
         simp [show ¬ k+i ≤ n by omega]
       _ = _ := by
         apply sum_congr rfl; intro i hi
         have hi' := mem_range_succ_iff.mp hi
         rw [if_pos (show k+i ≤ n by omega), coeff_X_add_one_pow, pow_add]
         rw [show n-k+(n-i) = n+(n-k)-i by omega, show n-(k+i) = n-k-i by omega]; ring

lemma q73 (n : ℕ) : a n = ∑ k ∈ range (n+1), (-1 : ℤ)^k * (n.choose k : ℤ)^3 * (n+k).choose k := by
  rw [q77, q92]; unfold P W
  rw [sum_mul]; simp only [one_pow,mul_one,mul_sum,finsetSum_coeff]
  apply sum_congr rfl; intro k hk
  have hk' := mem_range_succ_iff.mp hk
  have h (i : ℕ) : ((n.choose k : ℤ[X]) * ((n+k).choose k : ℤ[X]) * X^k * ((n.choose i : ℤ[X])^2 * (-X)^i) : ℤ[X]) =
     C ((n.choose k : ℤ) * (n+k).choose k * (n.choose i : ℤ)^2 * (-1)^i) * X^(k+i) := by
    simp only [map_mul,map_pow,map_natCast,map_neg,map_one,pow_add,neg_eq_neg_one_mul (X : ℤ[X]),mul_pow]; ring
  simp_rw [h, coeff_C_mul_X_pow]
  rw [sum_eq_single (n-k)]
  · simp only [show k+(n-k)=n by omega, ite_self, if_true, Nat.choose_symm hk']
    have s : (-1 : ℤ)^n * (-1)^(n-k) = (-1)^k := by
      calc _ = (-1 : ℤ)^(k+2*(n-k)) := by rw [←pow_add]; congr 1; omega
           _ = _ := by rw [pow_add,pow_mul]; norm_num
    linear_combination (n.choose k : ℤ)^3 * (n+k).choose k * s
  · intro i hi hn; simp [show k+i ≠ n by omega, show n ≠ k+i by omega]
  · intro hnot; exact False.elim (hnot (mem_range_succ_iff.mpr (by omega)))

end Bridge376459
open Finset
namespace Arithmetic376459
lemma q94 (p N k r : ℕ) (hp : p.Prime) (hNr : p^r ∣ N) (hk : ¬p∣k) : p^r ∣ N.choose k := by
  by_cases hN : N = 0
  · subst N; cases k with | zero => simp at hk | succ k => simp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; simp at hk)
  have e := Nat.add_one_mul_choose_eq m i
  have h := dvd_mul_of_dvd_left hNr (m.choose i)
  rw [e] at h
  exact ((hp.coprime_iff_not_dvd.mpr hk).pow_left r).dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using h)
lemma q67 (p N r : ℕ) (hp : p.Prime) (hNr : p^r ∣ N) :
    (p : ℤ)^(3*r) ∣ ∑ k ∈ (range (N+1)).filter (fun k => ¬p∣k),
    (-1 : ℤ)^k * (N.choose k : ℤ)^3 * (N+k).choose k := by
  apply dvd_sum; intro k hk
  have h : (p : ℤ)^r ∣ (N.choose k : ℤ) := by exact_mod_cast q94 p N k r hp hNr (mem_filter.mp hk).2
  rw [Nat.mul_comm, pow_mul]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 3) _) _

theorem q34 (p L : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ (range (L*p+1)).filter (fun j => p ∣ j), f j =
      ∑ j ∈ range (L+1), f (j*p) := by
  have hset : (range (L*p+1)).filter (fun j => p ∣ j) =
      (range (L+1)).image (fun j => j*p) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, by ring⟩
      have hh : k*p ≤ L*p := by simpa [mul_comm] using (show p*k ≤ L*p by omega)
      nlinarith
    · rintro ⟨k,hk,rfl⟩
      constructor
      · have := Nat.mul_le_mul_right p (show k ≤ L by omega)
        omega
      · exact dvd_mul_left p k
  rw [hset, sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_right hp hab


open OMA.S_oeis_a376459
lemma q90 (p M v : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hM : 0 < M) (hd : p^v ∣ M) :
    a (M*p) ≡ a M [ZMOD (p:ℤ)^(3*(v+1))] := by
  let f (n j : ℕ) : ℤ := (-1)^j * (q96 n j : ℤ)
  have row (n : ℕ) : a n = ∑ j ∈ range (n+1), f n j := by
    rw [Bridge376459.q73]; simp [f,q96,mul_assoc]
  have off := q67 p (M*p) (v+1) hp (by simpa [pow_succ] using mul_dvd_mul_right hd p)
  have split := sum_filter_add_sum_filter_not (range (M*p+1)) (fun j => p ∣ j) (f (M*p))
  have h : (p:ℤ)^(3*(v+1)) ∣ ∑ j ∈ range (M+1), (f (M*p) (j*p)-f M j) := by
    apply dvd_sum; intro j hj
    have hs := q85 hp hp5 (mem_range_succ_iff.mp hj) hM hd
    have hsign : (-1:ℤ)^(j*p) = (-1)^j := by rw [Nat.mul_comm, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    unfold f; rw [hsign,← mul_sub]; apply dvd_mul_of_dvd_right; simpa only [Nat.mul_comm p] using hs
  rw [sum_sub_distrib] at h
  rw [row,row,←split,q34 p M hp.pos,Int.modEq_iff_dvd,←dvd_neg, neg_sub]
  have hz : (p:ℤ)^(3*(v+1)) ∣ ∑ j ∈ (range (M*p+1)).filter (fun j => ¬p∣j), f (M*p) j := by simpa [f,q96,mul_assoc] using off
  convert dvd_add h hz using 1 <;> ring
lemma q91 (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
   a (n*p^r) ≡ a (n*p^(r-1)) [ZMOD (p:ℤ)^(3*r)] := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  simpa only [Nat.add_one_sub_one,pow_succ p v,←Nat.mul_assoc] using q90 p (n*p^v) v hp hp5 (by positivity) (dvd_mul_left _ _)

end Arithmetic376459
open Finset
namespace Arithmetic376459
-- Signed falling and rising prefixes for the row indexed by N-1.
def F (N k : ℕ) : ℤ := (-1)^k * ((N-1).choose k : ℤ)
def G (N k : ℕ) : ℤ := (N+k).choose k
def U (N k : ℕ) : ℤ := F N k - F N (k+1)
def D (N k : ℕ) : ℤ := G N (k+1) - G N k
lemma q87 (N k : ℕ) (hN : 0<N) : U N k = (-1)^k * (N.choose (k+1) : ℤ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp [U,F,Nat.choose_succ_succ,pow_succ]; ring
lemma q88 (N k : ℕ) : D N k = ((N+k).choose (k+1) : ℤ) := by
  simp [D,G,←Nat.add_assoc,Nat.choose_succ_succ]
lemma q103 (N k : ℕ) (hN : 0<N) (hk : k<N) : U N k * G N k = F N k * D N k := by
  rw [q87 _ _ hN,q88]; unfold G F
  have h1 : N.choose (k+1) * (k+1) = (N-1).choose k * N := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp only [Nat.add_one_sub_one]; simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k).symm
  have h2 := Nat.choose_succ_right_eq (N+k) k
  simp only [Nat.add_sub_cancel_right] at h2
  have e1 := congrArg (fun z : ℕ => (z : ℤ)) h1
  have e2 := congrArg (fun z : ℕ => (z : ℤ)) h2
  push_cast at e1 e2
  apply mul_right_cancel₀ (show (k:ℤ)+1 ≠ 0 by positivity)
  linear_combination (-1 : ℤ)^k * ((N+k).choose k : ℤ) * e1 - (-1 : ℤ)^k * ((N-1).choose k : ℤ) * e2
lemma q68 (N k : ℕ) (hN : 0<N) (hk : k<N) :
   2 * F N (k+1)^3 * D N k + (F N (k+1)^3 * G N (k+1) - F N k^3 * G N k) =
   U N k * D N k * (-6 * F N k^2 + 8 * F N k * U N k - 3 * U N k^2) := by
  have e := q103 N k hN hk
  have f : F N (k+1) = F N k - U N k := by unfold U; ring
  have g : G N (k+1) = G N k + D N k := by unfold D; ring
  rw [f,g]; linear_combination (-3*F N k^2 + 3*F N k*U N k - U N k^2)*e
end Arithmetic376459

open Finset A098274 A181069.RobertZuber
namespace Arithmetic376459
def q28 (M j : ℕ) : ℤ := if j=0 then 0 else
    U M (j-1)*D M (j-1)*(-6*F M (j-1)^2+8*F M (j-1)*U M (j-1)-3*U M (j-1)^2)
lemma q101 (M j : ℕ) (hj : 0 < j) : F M (j-1) = U M (j-1) + F M j := by
  unfold U; rw [Nat.sub_add_cancel hj]; ring
lemma q95 {p M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hM : 0 < M) (hj : 0 < j) (h : j ≤ M) :
   (q28 (p*M) (p*j) : ℚ) = (q28 M j : ℚ) * (q25 p j (M-j)^3 * q25 p j M) := by
  let x := q25 p j (M-j); let y := q25 p j M
  have hMj := Nat.mul_pos hp.pos hM; have hJ := Nat.mul_pos hp.pos hj
  have hs : (-1:ℚ)^(p*j) = (-1)^j := by rw [pow_mul,(hp.odd_of_ne_two (by omega)).neg_one_pow]
  have hs' : (-1:ℚ)^(p*j-1) = (-1)^(j-1) := by
    apply mul_right_cancel₀ (show (-1:ℚ)≠0 by norm_num)
    simpa only [←pow_succ,Nat.sub_add_cancel hJ,Nat.sub_add_cancel hj] using hs
  have hu := q32 false p M j hp hM h
  have hf := q32 true p M j hp hM h
  have hd := q32 true p (M+j) j hp (by omega) (by omega)
  simp only [q86, Bool.false_eq_true, ite_false,ite_true,Nat.add_sub_cancel_right,Nat.mul_add] at hu hf hd
  have u : (U (p*M) (p*j-1) : ℚ) = (U M (j-1) : ℚ)*x := by
    simp only [q87 _ _ hMj,q87 _ _ hM,Nat.sub_add_cancel hJ,Nat.sub_add_cancel hj,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,hs',hu,x]; ring
  have f : (F (p*M) (p*j) : ℚ) = (F M j : ℚ)*x := by
    simp only [F,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,hs,hf,x]; ring
  have d : (D (p*M) (p*j-1) : ℚ) = (D M (j-1) : ℚ)*y := by
    simp only [q88, Nat.sub_add_cancel hJ,Nat.sub_add_cancel hj, Int.cast_natCast]; rw [show p*M+(p*j-1)=p*M+p*j-1 by omega,show M+(j-1)=M+j-1 by omega]; exact hd
  have g : (F (p*M) (p*j-1) : ℚ) = (F M (j-1) : ℚ)*x := by rw [q101 _ _ hJ,q101 _ _ hj,Int.cast_add,Int.cast_add,u,f]; ring
  simp only [q28,if_neg hj.ne',if_neg hJ.ne',Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,u,d,g,x,y]; ring

lemma q80 (M k : ℕ) : (k+1 : ℤ)*D M k = M*G M k := by
  rw [q88]; unfold G
  have h := Nat.choose_succ_right_eq (M+k) k
  rw [Nat.add_sub_cancel_right] at h
  exact_mod_cast (by simpa [Nat.mul_comm] using h : (k+1)*(M+k).choose (k+1)=M*(M+k).choose k)
lemma q79 (M k : ℕ) (hM : 0 < M) : (k+1 : ℤ)*U M k = M*F M k := by
  rw [q87 _ _ hM]; unfold F
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  simp only [Nat.add_one_sub_one,Nat.cast_succ]
  have e := congrArg (fun z : ℕ => (z : ℤ)) (Nat.add_one_mul_choose_eq m k); push_cast at e
  linear_combination -(-1 : ℤ)^k * e
lemma q53 {p j M v : ℕ} {a b : ℤ} (hp : p.Prime) (hj : 0 < j) (hdiv : p^v ∣ M) (h : (j:ℤ)*a = M*b) :
   (p:ℤ)^(v-min v (padicValNat p j)) ∣ a := by
  have hh : (p:ℤ)^v ∣ (j:ℤ)*a := by rw [h]; exact dvd_mul_of_dvd_left (by exact_mod_cast hdiv) _
  have hd : p^v ∣ j*a.natAbs := by simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hh
  by_cases ha : a=0
  · simp [ha]
  letI : Fact p.Prime := ⟨hp⟩
  have H := (padicValNat_dvd_iff_le (mul_ne_zero hj.ne' (Int.natAbs_ne_zero.mpr ha))).mp hd
  rw [padicValNat.mul hj.ne' (Int.natAbs_ne_zero.mpr ha)] at H
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_pow,Int.natAbs_natCast]
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr ha)).mpr (by omega)
lemma q66 {p M j v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hM : 0 < M) (hjM : j ≤ M) (hdiv : p^v ∣ M) :
    (p:ℤ)^(3*(v+1)) ∣ q28 (p*M) (p*j) - q28 M j := by
  cases j with
  | zero => simp [q28]
  | succ k =>
    let t := min v (padicValNat p (k+1)); let d := v-t
    have hU : (p:ℤ)^d ∣ U M k := q53 hp (Nat.succ_pos k) hdiv (by simpa using q79 M k hM)
    have hD : (p:ℤ)^d ∣ D M k := q53 hp (Nat.succ_pos k) hdiv (by simpa using q80 M k)
    have hT : (p:ℤ)^(d+d) ∣ q28 M (k+1) := by
      rw [pow_add]; unfold q28; simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]; exact dvd_mul_of_dvd_left (mul_dvd_mul hU hD) _
    obtain ⟨c,hc⟩ := hT
    have hb : q1 p (d+d) (q28 M (k+1) : ℚ) := ⟨c,1,hp.not_dvd_one,by rw [hc]; push_cast; ring⟩
    apply q26 hp
    rw [Int.cast_sub,q95 hp hp5 hM (Nat.succ_pos k) hjM,←mul_sub_one]
    apply q7 _ (q3 hp hb (q59 hp hp5 hjM hdiv))
    dsimp [d,t]; omega

end Arithmetic376459

namespace Arithmetic376459
open Finset A181069.Prefix A181069.Abel
def q8 (M j : ℕ) : ℤ := F M (j-1)^3 * G M (j-1)
lemma q104 (M k p r : ℕ) (hp : p.Prime) (hM : 0 < M) (hdiv : p^r ∣ M) :
  (p : ℤ)^(r-min r (padicValNat p (k+1))) ∣ q8 M (k+2) - q8 M (k+1) := by
  let q := (p : ℤ)^(r-min r (padicValNat p (k+1)))
  have hu : q ∣ U M k := q53 hp (Nat.succ_pos k) hdiv (by simpa using q79 M k hM)
  have hd : q ∣ D M k := q53 hp (Nat.succ_pos k) hdiv (by simpa using q80 M k)
  obtain ⟨u,hu⟩ := hu; obtain ⟨d,hd⟩ := hd
  have f : F M (k+1) = F M k-q*u := by unfold U at hu; linarith
  have g : G M (k+1) = G M k+q*d := by unfold D at hd; linarith
  unfold q8; simp only [Nat.add_one_sub_one]; rw [f,g]
  refine ⟨(F M k-q*u)^3*d + (-3*(F M k)^2*u+3*F M k*q*u^2-q^2*u^3)*G M k, ?_⟩; change _ = q*_; ring
lemma q98 (M p r R : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hrR : r ≤ R) (hM : 0 < M) (hd : p^r ∣ M) :
  (p : ZMod (p^R))^r ∣ ∑ k ∈ range M, (q8 M (k+1) : ZMod (p^R)) * q9 p R (k+1) := by
  let Z := ZMod (p^R); let w : ℕ → Z := fun j => q8 M j; let f := q9 p R
  have h := q72 w f M
  change (p:Z)^r ∣ q52 (fun j => w j*f j) M
  rw [eq_sub_of_add_eq h]; apply dvd_sub
  · exact dvd_mul_of_dvd_right (q65 p R M r hp hp5 hrR hd) _
  · apply dvd_sum; intro k _
    let s := min r (padicValNat p (k+1)); have hsr : s ≤ r := min_le_left _ _
    have hpre := q65 p R (k+1) s hp hp5 (hsr.trans hrR) ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd)
    obtain ⟨b,hb⟩ := q104 M k p r hp hM hd
    have hj : w (k+2)-w (k+1) = (p:Z)^(r-s)*(b:Z) := by
      change ((q8 M (k+2) : ℤ):Z) - (q8 M (k+1):Z) = _
      rw [← Int.cast_sub,hb,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    change (p:Z)^r ∣ (w (k+2)-w (k+1)) * q12 p R (k+1)
    obtain ⟨c,hc⟩ := hpre; rw [hj,hc]; use (b:Z)*c
    calc _ = (p:Z)^(r-s+s)*((b:Z)*c) := by rw [pow_add]; ring
         _ = _ := by rw [Nat.sub_add_cancel hsr]

lemma q99 (M p r k : ℕ) (hp : p.Prime) (hM : 0 < M) (hd : p^r ∣ M) (hk : ¬p ∣ k+1) :
    (q28 M (k+1) : ZMod (p^(3*r))) = -6*(M : ZMod (p^(3*r)))^2 * (q8 M (k+1) : ZMod (p^(3*r))) * q9 p (3*r) (k+1) := by
  let Z := ZMod (p^(3*r)); let j : Z := (k:Z)+1; let n : Z := M
  have hj : IsUnit j := by simpa only [j,Nat.cast_add,Nat.cast_one] using (ZMod.isUnit_iff_coprime (k+1) (p^(3*r))).mpr (hp.coprime_pow_of_not_dvd hk)
  have hi := ZMod.mul_inv_of_unit j hj
  have u : (U M k : Z) = n*(F M k:Z)*j⁻¹ := by
    have hc := congrArg (Int.castRingHom Z) (q79 M k hM)
    simp only [map_mul,map_add,map_one,map_natCast] at hc
    change j*(U M k : Z) = n*(F M k:Z) at hc
    rw [←hc]; linear_combination -(U M k:Z)*hi
  have d : (D M k : Z) = n*(G M k:Z)*j⁻¹ := by
    have hc := congrArg (Int.castRingHom Z) (q80 M k)
    simp only [map_mul,map_add,map_one,map_natCast] at hc; change j*(D M k:Z) = n*(G M k:Z) at hc
    rw [←hc]; linear_combination -(D M k:Z)*hi
  have hcube : n^3 = 0 := by
    obtain ⟨a,ha⟩ := hd
    have he : n = (p:Z)^r*(a:Z) := by dsimp only [n]; rw [ha,Nat.cast_mul,Nat.cast_pow]
    rw [he,mul_pow,←pow_mul,show r*3=3*r by omega]; have hz : (p:Z)^(3*r)=0 := by simpa only [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (p^(3*r)) (p^(3*r))).mpr dvd_rfl
    rw [hz,zero_mul]
  simp only [q28, Nat.succ_ne_zero,ite_false,q8,Nat.add_one_sub_one,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_natCast,q9,if_neg hk]
  push_cast
  change (U M k:Z)*(D M k:Z)*_ = -6*n^2*((F M k:Z)^3*(G M k:Z))*(j⁻¹)^2
  rw [u,d]; linear_combination (8*(F M k:Z)^3*(G M k:Z)*(j⁻¹)^3-3*n*(F M k:Z)^3*(G M k:Z)*(j⁻¹)^4)*hcube

end Arithmetic376459

namespace Arithmetic376459
open Finset OMA.S_oeis_a376459 A181069.Prefix
lemma q81 (N : ℕ) (hN : 0 < N) :
  2*a (N-1)-3 = ∑ k ∈ range N, U N k * D N k * (-6*F N k^2 + 8*F N k*U N k - 3*U N k^2) := by
  have hf (j : ℕ) : F N j^3 = (-1)^j * ((N-1).choose j : ℤ)^3 := by
    unfold F; rw [mul_pow, ←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hu : a (N-1) = 1 + ∑ k ∈ range N, F N (k+1)^3 * D N k := by
    let f (j : ℕ) : ℤ := F N j^3 * ((N-1+j).choose j : ℤ)
    have hz : f 0 = 1 := by simp [f,F]
    have hs : f N = 0 := by simp [f,F,Nat.choose_eq_zero_of_lt (show N-1 < N by omega)]
    have hj (k : ℕ) : f (k+1) = F N (k+1)^3 * D N k := by simp [f,q88,show N-1+(k+1)=N+k by omega]
    have h := sum_range_succ' f N
    rw [sum_range_succ, hs, add_zero,hz,add_comm,show (∑ k ∈ range N, f (k+1)) = _ from sum_congr rfl (fun k _ => hj k)] at h
    rw [←h,Bridge376459.q73,show N-1+1=N by omega]; simp [f,hf]
  have hh := sum_congr (s₁ := range N) rfl (fun k hk => q68 N k hN (mem_range.mp hk))
  simp_rw [mul_assoc (2 : ℤ)] at hh
  rw [sum_add_distrib, ←mul_sum, sum_range_sub (fun j => F N j^3 * G N j)] at hh
  have he : F N N = 0 := by simp [F,Nat.choose_eq_zero_of_lt (show N-1<N by omega)]
  rw [he] at hh
  simp only [F,G,pow_zero,one_mul,Nat.choose_zero_right,Nat.cast_one,mul_one,one_pow,zero_pow (by decide : 3 ≠ 0),zero_mul] at hh hu ⊢
  linarith

lemma q82 (M p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hM : 0<M) (hd : p^r ∣ M) :
    (p:ℤ)^(3*r) ∣ ∑ j ∈ (range (M+1)).filter (fun j => ¬p∣j), q28 M j := by
  let Z := ZMod (p^(3*r))
  rw [←Nat.cast_pow, ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sum_filter, sum_range_succ']
  simp only [dvd_zero,not_true_eq_false,ite_false,add_zero]
  have eqn (k : ℕ) : (if ¬p∣k+1 then (q28 M (k+1):Z) else 0) = -6*(M:Z)^2*((q8 M (k+1):Z)*q9 p (3*r) (k+1)) := by
    by_cases h : p∣k+1
    · simp [h,q9]
    · simpa only [if_pos h,mul_assoc] using q99 M p r k hp hM hd h
  simp_rw [eqn]; rw [←mul_sum]
  obtain ⟨c,hc⟩ := q98 M p r (3*r) hp hp5 (by omega) hM hd
  rw [hc]; obtain ⟨b,hb⟩ := hd
  have e : (M:Z) = (p:Z)^r*(b:Z) := by rw [hb,Nat.cast_mul,Nat.cast_pow]
  rw [e]; have hz : (p:Z)^(3*r)=0 := by simpa only [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (p^(3*r)) (p^(3*r))).mpr dvd_rfl
  calc _ = (p:Z)^(3*r)*(-6*(b:Z)^2*c) := by have hpow : (p:Z)^(3*r) = ((p:Z)^r)^3 := (congrArg (fun e : ℕ => (p:Z)^e) (Nat.mul_comm 3 r)).trans (pow_mul _ _ _); rw [hpow]; ring
       _ = 0 := by rw [hz,zero_mul]
end Arithmetic376459

open Finset
namespace Arithmetic376459
open OMA.S_oeis_a376459
lemma q64 (N : ℕ) (hN : 0<N) : 2*a (N-1)-3 = ∑ j ∈ range (N+1), q28 N j := by
  rw [q81 N hN,sum_range_succ']; simp [q28]
lemma q78 (p M v : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hM : 0 < M) (hd : p^v ∣ M) :
    a (M*p-1) ≡ a (M-1) [ZMOD (p:ℤ)^(3*(v+1))] := by
  let Q := (p:ℤ)^(3*(v+1))
  have off := q82 (M*p) p (v+1) hp hp5 (Nat.mul_pos hM hp.pos) (by simpa [pow_succ] using mul_dvd_mul_right hd p)
  have h : Q ∣ ∑ j ∈ range (M+1), (q28 (M*p) (j*p)-q28 M j) := by
    apply dvd_sum; intro j hj; simpa only [Nat.mul_comm p] using q66 hp hp5 hM (mem_range_succ_iff.mp hj) hd
  rw [sum_sub_distrib] at h
  have split := sum_filter_add_sum_filter_not (range (M*p+1)) (fun j => p ∣ j) (q28 (M*p))
  rw [q34 p M hp.pos,←q64 _ (Nat.mul_pos hM hp.pos)] at split
  rw [←q64 M hM] at h
  have H : Q ∣ 2*(a (M*p-1)-a (M-1)) := by
    have e : 2*(a (M*p-1)-a (M-1)) = (2*a (M*p-1)-3) - (2*a (M-1)-3) := by ring
    rw [e,←split,add_sub_right_comm]; exact dvd_add h off
  have hc : Nat.Coprime (p^(3*(v+1))) 2 := (hp.coprime_iff_not_dvd.mpr (by intro hh; have := Nat.le_of_dvd (by decide : 0<2) hh; omega)).pow_left _
  have hi : IsCoprime Q (2:ℤ) := by
    change IsCoprime ((p:ℤ)^(3*(v+1))) (2:ℤ)
    rw [←Nat.cast_pow]; exact Nat.isCoprime_iff_coprime.mpr hc
  rw [Int.modEq_iff_dvd, ←dvd_neg, neg_sub]; exact hi.dvd_of_dvd_mul_left H
lemma q105 (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] ∧
    a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [ZMOD (p : ℤ) ^ (3 * r)] := by
  refine ⟨q91 p n r hp hp5 hn hr,?_⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  simpa only [Nat.add_one_sub_one,pow_succ p v,←Nat.mul_assoc] using q78 p (n*p^v) v hp hp5 (by positivity) (dvd_mul_left _ _)
end Arithmetic376459

theorem OMA.solution : type_of% @OMA.S_oeis_a376459.main := Arithmetic376459.q105
