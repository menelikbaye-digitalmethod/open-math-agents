import OMAStatements.S_oeis_a267219

/-!
# Proof of Peter Bala's supercongruence conjecture for A267219

Credit: Daniel Whorlow (@draonbioetl)

We prove that for `A(x) = exp(sum_{n >= 1} domb(n) x^n / n)` (where `domb(n)` is OEIS A002895)
and `B = A^(1/4)` with `B(0) = 1`, the coefficients `u_m(N) = [x^N] B(x)^(m*N)` satisfy
`u_m(n*p^r) ≡ u_m(n*p^(r-1)) (mod p^(2*r))` for all integers `m`, primes `p >= 5`, and `n, r >= 1`.

Proof overview:
1. Show `4 ∣ dombNat n` for all `n >= 1` using `2 ∣ (2k).choose k` for `k >= 1`, and set `d4 n = dombNat n / 4`.
2. Deduce `X * deriv B = B * L_d4` from `B^4 = A` and `X * deriv A = A * L_domb`.
3. Prove the supercongruences `p^(2*s) ∣ d4(m*p^s) - d4(m*p^(s-1))` for all odd primes `p` and
   `2^s ∣ d4(m*2^s) - d4(m*2^(s-1))` for `p = 2` via a `p`-adic product expansion of binomial ratios.
4. Apply Möbius inversion to write `B(x) = ∏_{k >= 1} (1 - x^k)^(-b(k))` with integer exponents `b(k)`
   satisfying `p^(2*v_p(k) - v_p(k)) = p^(v_p(k)) ∣ b(k)` for odd primes `p`.
5. Expand `[x^N] B(x)^(m*N)` as an explicit partition sum `partSum m N` and prove
   `p^(2*r) ∣ partSum m (n*p^r) - partSum m (n*p^(r-1))` for all odd primes `p`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open PowerSeries ArithmeticFunction

namespace OMA_A267219

-- Step 1: p-divisibility in ℚ and elementary product-pairing congruence
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
      have hrew : (∏ i ∈ s, (1 + f i)) - 1 =
          ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + ∑ i ∈ s, f i := by ring
      rw [hrew]
      exact (hih.mono (by omega)).add hp (PDiv.sum hp s f hfs)
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma factorial_mul_ring_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ← ih]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma ring_choose_succ_mul (r : ℤ) (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * Ring.choose (r + 1) (n + 1) = (r + 1) * Ring.choose r n := by
  have hf0 : (n.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hf0
  have h1 := factorial_mul_ring_choose (r + 1) (n + 1)
  have h2 := factorial_mul_ring_choose r n
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℤ) (n.factorial : ℤ), mul_assoc] at h1
  have hprod : (∏ i ∈ Finset.range (n + 1), (r + 1 - (i : ℤ))) =
      (r + 1) * ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, mul_comm (r + 1)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  calc (n.factorial : ℤ) * (((n + 1 : ℕ) : ℤ) * Ring.choose (r + 1) (n + 1))
      = ∏ i ∈ Finset.range (n + 1), (r + 1 - (i : ℤ)) := h1
    _ = (r + 1) * ∏ i ∈ Finset.range n, (r - (i : ℤ)) := hprod
    _ = (r + 1) * ((n.factorial : ℤ) * Ring.choose r n) := by rw [← h2]
    _ = (n.factorial : ℤ) * ((r + 1) * Ring.choose r n) := by ring

private lemma ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine Finset.prod_bij (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro t ht; rw [Finset.mem_range] at ht; exact ⟨l - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; ring

private lemma prod_range_mul_split {R : Type*} [CommSemiring R] (p l : ℕ) (hp : 1 ≤ p) (f : ℕ → R) :
    (∏ t ∈ Finset.range (p * l), f t) =
      (∏ u ∈ Finset.range l, f (u * p)) *
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), f (u * p + j)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show p * (l + 1) = p * l + p by ring, Finset.prod_range_add, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have hblock : (∏ t ∈ Finset.range p, f (p * l + t)) =
        f (l * p) * ∏ j ∈ Finset.Icc 1 (p - 1), f (l * p + j) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hp1]
      rw [Finset.prod_range_succ']
      simp only [add_zero]
      rw [mul_comm, mul_comm p l]
      congr 1
      refine Finset.prod_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t _; rfl
    rw [hblock]; ring

private lemma ring_choose_mul_p_eq_prod {p : ℕ} (hp : p.Prime) (X : ℤ) (l : ℕ) :
    ((Ring.choose ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) *
      ∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  have h1 := congrArg (Int.cast (R := ℚ)) (ring_choose_add_sub_one_eq_prod ((p : ℤ) * X) (p * l))
  have h2 := congrArg (Int.cast (R := ℚ)) (ring_choose_add_sub_one_eq_prod X l)
  have hpl_fac : ((p * l).factorial : ℚ) =
      (p : ℚ) ^ l * (l.factorial : ℚ) *
      ∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ) := by
    have hrec : ∀ k : ℕ, k.factorial = ∏ t ∈ Finset.range k, (t + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
    have hnat2 : ∀ m : ℕ, (p * m).factorial =
        (∏ u ∈ Finset.range m, ((u + 1) * p)) *
        (∏ u ∈ Finset.range m, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) := by
      have hshift : ∀ u : ℕ, (∏ t ∈ Finset.range p, (u * p + t + 1)) =
          ((u + 1) * p) * ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j) := by
        intro u
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
        conv_lhs => arg 1; rw [hp1]
        rw [Finset.prod_range_succ]
        rw [show u * p + (p - 1) + 1 = (u + 1) * p by
          rw [add_assoc, ← hp1]; ring]
        rw [mul_comm]
        congr 1
        refine Finset.prod_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t _; omega
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [hrec (p * (m + 1)), show p * (m + 1) = p * m + p by ring, Finset.prod_range_add,
          ← hrec (p * m), ihm]
        have hstep : (∏ t ∈ Finset.range p, (p * m + t + 1)) =
            ((m + 1) * p) * ∏ j ∈ Finset.Icc 1 (p - 1), (m * p + j) := by
          simpa [mul_comm p m] using hshift m
        rw [hstep, Finset.prod_range_succ, Finset.prod_range_succ]
        ring
    rw [hnat2 l]
    push_cast
    have hfac_l : (∏ u ∈ Finset.range l, (((u : ℚ) + 1) * (p : ℚ))) = (p : ℚ) ^ l * (l.factorial : ℚ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm]
      congr 1
      clear h1 h2 hrec hnat2
      induction l with
      | zero => simp
      | succ l ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
    rw [hfac_l]
  have hnum : (∏ t ∈ Finset.range (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ))) =
      (p : ℚ) ^ l * (∏ u ∈ Finset.range l, ((X : ℚ) + (u : ℚ))) *
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) := by
    rw [prod_range_mul_split p l hp.one_le (fun t => (p : ℚ) * (X : ℚ) + (t : ℚ))]
    have h0 : (∏ u ∈ Finset.range l, ((p : ℚ) * (X : ℚ) + ((u * p : ℕ) : ℚ))) =
        (p : ℚ) ^ l * (∏ u ∈ Finset.range l, ((X : ℚ) + (u : ℚ))) := by
      rw [show (p : ℚ) ^ l = ∏ _u ∈ Finset.range l, (p : ℚ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => by push_cast; ring
    rw [h0]
  have h1' : ((p * l).factorial : ℚ) * ((Ring.choose ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ∏ t ∈ Finset.range (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_add] using h1
  have h2' : (l.factorial : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ∏ t ∈ Finset.range l, ((X : ℚ) + (t : ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_add] using h2
  have hpl0 : ((p * l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp0 : (p : ℚ) ^ l ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hden0 : (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact Nat.cast_ne_zero.mpr (by omega)
  have hrat : (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) =
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have h0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h0]; ring
  apply mul_left_cancel₀ hpl0
  rw [h1', hnum, hrat, hpl_fac]
  calc (p : ℚ) ^ l * (∏ u ∈ Finset.range l, ((X : ℚ) + (u : ℚ))) *
        ((∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))))
      = (p : ℚ) ^ l * ((l.factorial : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ)) *
        ((∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)))) := by
          rw [← h2']
    _ = _ := by ring

private lemma sum_inv_block_pdiv {p : ℕ} (hp : p.Prime) (l : ℕ) :
    PDiv p (if p = 2 then 0 else 1)
      ((1 / (l : ℚ)) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  by_cases hl : l = 0
  · subst hl; simp; exact PDiv.zero p _
  have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have hcop : ∀ u : ℕ, ∀ j ∈ Finset.Icc 1 (p - 1), Nat.Coprime (u * p + j) p := by
    intro u j hj
    rw [Finset.mem_Icc] at hj
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hdj : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p u)).mp hd
    have := Nat.le_of_dvd (by omega) hdj
    omega
  set S : ℚ := ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)
  have hsym : S = ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
      (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) := by
    simp only [S]
    refine Finset.sum_bij (fun u _ => l - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_range] at hu ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro u hu; rw [Finset.mem_range] at hu; exact ⟨l - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro u hu
      rw [Finset.mem_range] at hu
      refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        rw [show l - 1 - (l - 1 - u) = u by omega, show p - (p - j) = j by omega]
  have h2S : 2 * S = (l : ℚ) * (p : ℚ) *
      ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ) := by
    calc 2 * S = S + S := by ring
      _ = (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) +
          (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ)) := by conv_rhs => rw [← hsym]
      _ = ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            ((1 : ℚ) / ((u * p + j : ℕ) : ℚ) +
             (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ)) := by
            simp only [← Finset.sum_add_distrib]
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hu; rw [Finset.mem_Icc] at hj
            have hadd : (u * p + j) + ((l - 1 - u) * p + (p - j)) = l * p := by
              have h1 : (l - 1 - u) * p + u * p + p = l * p := by
                rw [← add_mul, show l - 1 - u + u = l - 1 by omega, ← add_one_mul,
                  Nat.sub_add_cancel (by omega)]
              omega
            have hadd_q : ((u * p + j : ℕ) : ℚ) + (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) = (l : ℚ) * (p : ℚ) := by
              exact_mod_cast hadd
            have ha0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hb0 : (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_mul]
            field_simp [ha0, hb0]
            linarith
  have hsum_pdiv : PDiv p 0 (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
      (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ)) := by
    refine PDiv.sum hp _ _ fun u hu => PDiv.sum hp _ _ fun j hj => ?_
    rw [Finset.mem_range] at hu; rw [Finset.mem_Icc] at hj
    have hc1 := hcop u j (Finset.mem_Icc.mpr hj)
    have hc2 := hcop (l - 1 - u) (p - j) (Finset.mem_Icc.mpr (by omega))
    simpa using (PDiv.natCast p 1).div_nat_coprime (hc1.mul_left hc2)
  have hrew : (1 / (l : ℚ)) * S =
      ((p : ℚ) / 2) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ) := by
    field_simp [hl0]
    linarith
  rw [hrew]
  split_ifs with hp2
  · subst hp2
    rw [show ((2 : ℕ) : ℚ) / 2 = 1 by norm_num, one_mul]
    exact hsum_pdiv
  · have h2cop : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))).symm
    have hp1' : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hp1 : PDiv p 1 ((p : ℚ) / 2) := by
      simpa using hp1'.div_nat_coprime h2cop
    simpa using hp1.mul hsum_pdiv

private lemma ring_choose_mul_p_sub_dvd {p v : ℕ} (hp : p.Prime)
    {X : ℤ} (hX : ((p : ℤ) ^ v) ∣ X) (l : ℕ) :
    ((p : ℤ) ^ ((if p = 2 then 1 else 2) + 2 * v)) ∣
      (Ring.choose ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) -
       Ring.choose (X + (l : ℤ) - 1) l) := by
  by_cases hl : l = 0
  · subst hl; simp
  have hl1 : 1 ≤ l := by omega
  apply PDiv.int_dvd_of_pdiv hp
  rw [Int.cast_sub]
  rw [ring_choose_mul_p_eq_prod hp X l]
  set I : Finset (ℕ × ℕ) := Finset.range l ×ˢ Finset.Icc 1 (p - 1)
  set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (X : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
  have hprod_eq : (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
    rw [Finset.prod_product]
  have hsum_eq : (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
        (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
    rw [Finset.sum_product]
  have hf_pdiv : ∀ q ∈ I, PDiv p (v + 1) (f q) := by
    intro q hq
    simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq
    have hcop : Nat.Coprime (q.1 * p + q.2) p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hdj : p ∣ q.2 := (Nat.dvd_add_right (dvd_mul_left p q.1)).mp hd
      have := Nat.le_of_dvd (by omega) hdj
      omega
    have hpX : PDiv p (v + 1) ((p : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [add_comm] using hp1.mul hXv
    exact hpX.div_nat_coprime hcop
  have hquad : PDiv p (2 * (v + 1)) ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) :=
    prod_one_add_sub_linear hp I f hf_pdiv
  have hB : ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      (X : ℚ) / (l : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by
    have hmul_z : (l : ℤ) * Ring.choose (X + (l : ℤ) - 1) l =
        X * Ring.choose (X + (l : ℤ) - 1) (l - 1) := by
      have hf0 : ((l - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod X l
      have hb := ring_choose_add_sub_one_eq_prod (X + 1) (l - 1)
      rw [show (X + 1) + ((l - 1 : ℕ) : ℤ) - 1 = X + (l : ℤ) - 1 by
        rw [Nat.cast_sub hl1, Nat.cast_one]; ring] at hb
      have hfac : (l.factorial : ℤ) = ((l - 1).factorial : ℤ) * (l : ℤ) := by
        have : l.factorial = l * (l - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hl1, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hl1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ Finset.range l, (X + (t : ℤ))) =
          X * ∏ t ∈ Finset.range (l - 1), ((X + 1) + (t : ℤ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl1, Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm X]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by push_cast; ring
      calc ((l - 1).factorial : ℤ) * ((l : ℤ) * Ring.choose (X + (l : ℤ) - 1) l)
          = (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := ha
        _ = X * ∏ t ∈ Finset.range (l - 1), ((X + 1) + (t : ℤ)) := hprod
        _ = X * (((l - 1).factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) (l - 1)) := by rw [← hb]
        _ = ((l - 1).factorial : ℤ) * (X * Ring.choose (X + (l : ℤ) - 1) (l - 1)) := by ring
    have hmul_q : (l : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
        (X : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    field_simp [hl0]
    linarith
  have hsplit : ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∏ q ∈ I, (1 + f q)) -
        ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
      ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∑ q ∈ I, f q) := by ring
  rw [hprod_eq, hsplit]
  refine PDiv.add hp ?_ ?_
  · have hq := (PDiv.intCast p (Ring.choose (X + (l : ℤ) - 1) l)).mul hquad
    rw [zero_add] at hq
    exact hq.mono (by split_ifs <;> omega)
  · rw [← hsum_eq, hB]
    have hrew : (X : ℚ) / (l : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) *
          (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
        ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) * ((p : ℚ) * (X : ℚ) * (X : ℚ)) *
          ((1 / (l : ℚ)) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
      have hfactor : (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
          ((p : ℚ) * (X : ℚ)) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]; ring
    rw [hrew]
    have hpXX : PDiv p (1 + 2 * v) ((p : ℚ) * (X : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [two_mul, add_assoc] using (hp1.mul hXv).mul hXv
    have hlin := ((PDiv.intCast p (Ring.choose (X + (l : ℤ) - 1) (l - 1))).mul hpXX).mul
      (sum_inv_block_pdiv hp l)
    exact hlin.mono (by split_ifs <;> omega)

-- ============================================================
-- Step 2: Franel number supercongruences `p ^ (2 * s) ∣ franel (m * p ^ s) - franel (m * p ^ (s - 1))`
-- ============================================================



private lemma choose_dvd_of_not_dvd {p s m j : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ j) : p ^ s ∣ (m * p ^ s).choose j := by
  by_cases hj : j = 0
  · subst hj; exact absurd (dvd_zero p) hnd
  by_cases hle : j ≤ m * p ^ s
  · have hmul : m * p ^ s * (m * p ^ s - 1).choose (j - 1) = (m * p ^ s).choose j * j := by
      have h := Nat.add_one_mul_choose_eq (m * p ^ s - 1) (j - 1)
      have hmpos : 1 ≤ m * p ^ s := by omega
      rw [Nat.sub_add_cancel hmpos, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
      exact h
    have hdvd : p ^ s ∣ j * (m * p ^ s).choose j := by
      rw [mul_comm, ← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hcop : Nat.Coprime (p ^ s) j := (hp.coprime_iff_not_dvd.mpr hnd).pow_left s
    exact hcop.dvd_of_dvd_mul_left hdvd
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _


private lemma choose_mul_two_sub_dvd_of_dvd {v A B : ℕ} (hAB : B ≤ A) (hv : 2 ^ v ∣ (A - B)) :
    ((2 : ℤ) ^ (v + 1)) ∣ (((2 * A).choose (2 * B) : ℤ) - (A.choose B : ℤ)) := by
  by_cases hB0 : B = 0
  · subst hB0; simp
  by_cases hABeq : A = B
  · subst hABeq; simp
  set X : ℕ := A - B
  have hXpos : 1 ≤ X := by omega
  have hAeq : A = X + B := by omega
  rw [hAeq]
  have h2X : 2 * (X + B) = 2 * X + 2 * B := by ring
  rw [h2X]
  apply PDiv.int_dvd_of_pdiv Nat.prime_two
  have hprod : ((2 * X + 2 * B).choose (2 * B) : ℚ) =
      ((X + B).choose B : ℚ) * ∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by
    have hXp : ((Ring.choose ((2 : ℤ) * (X : ℤ) + ((2 * B : ℕ) : ℤ) - 1) (2 * B) : ℤ) : ℚ) =
        ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
      have : (2 : ℤ) * (X : ℤ) + ((2 * B : ℕ) : ℤ) - 1 = ((2 * X + 2 * B - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * X + 2 * B), Nat.cast_add, Nat.cast_mul 2 X, Nat.cast_one]
        simp
      rw [this, Ring.choose_natCast]; simp
    have hX0 : ((Ring.choose ((X : ℤ) + (B : ℤ) - 1) B : ℤ) : ℚ) = ((X + B - 1).choose B : ℚ) := by
      have : (X : ℤ) + (B : ℤ) - 1 = ((X + B - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ X + B), Nat.cast_add, Nat.cast_one]
      rw [this, Ring.choose_natCast]; simp
    have hbase := ring_choose_mul_p_eq_prod Nat.prime_two (X : ℤ) B
    simp only [Nat.cast_ofNat] at hbase
    rw [hXp, hX0] at hbase
    simp only [Int.cast_natCast] at hbase
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
    simp only [hIcc, Finset.prod_singleton] at hbase
    have hrel1 : (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ) =
        ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
      have h1 : (2 * X) * (2 * X + 2 * B).choose (2 * B) =
          (2 * X + 2 * B) * (2 * X + 2 * B - 1).choose (2 * B) := by
        have ha := Nat.choose_mul_factorial_mul_factorial (show 2 * B ≤ 2 * X + 2 * B by omega)
        have hb := Nat.choose_mul_factorial_mul_factorial (show 2 * B ≤ 2 * X + 2 * B - 1 by omega)
        have hsub : 2 * X + 2 * B - 1 - 2 * B + 1 = 2 * X := by omega
        have hf1 : (2 * X).factorial = (2 * X) * (2 * X + 2 * B - 1 - 2 * B).factorial := by
          conv_lhs => rw [← hsub, Nat.factorial_succ]
          rw [hsub]
        have hf2 : (2 * X + 2 * B).factorial = (2 * X + 2 * B) * (2 * X + 2 * B - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * X + 2 * B), Nat.factorial_succ]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * X + 2 * B)]
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (2 * B))
          (Nat.factorial_pos (2 * X + 2 * B - 1 - 2 * B)))
        calc 2 * X * (2 * X + 2 * B).choose (2 * B) * ((2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial)
            = (2 * X + 2 * B).choose (2 * B) * (2 * B).factorial * ((2 * X) * (2 * X + 2 * B - 1 - 2 * B).factorial) := by ring
          _ = (2 * X + 2 * B).choose (2 * B) * (2 * B).factorial * (2 * X).factorial := by rw [← hf1]
          _ = (2 * X + 2 * B).factorial := by simpa [Nat.add_sub_cancel] using ha
          _ = (2 * X + 2 * B) * (2 * X + 2 * B - 1).factorial := hf2
          _ = (2 * X + 2 * B) * ((2 * X + 2 * B - 1).choose (2 * B) * (2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial) := by rw [hb]
          _ = (2 * X + 2 * B) * (2 * X + 2 * B - 1).choose (2 * B) * ((2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial) := by ring
      have hq : (2 : ℚ) * (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ) =
          (2 : ℚ) * ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
        have h1' : (2 * X) * (2 * X + 2 * B).choose (2 * B) =
            (2 * (X + B)) * (2 * X + 2 * B - 1).choose (2 * B) := by
          simpa [Nat.mul_add] using h1
        have hcast := congrArg (fun n : ℕ => (n : ℚ)) h1'
        simpa [Nat.cast_mul, mul_assoc] using hcast
      linarith
    have hrel2 : (X : ℚ) * ((X + B).choose B : ℚ) = ((X + B : ℕ) : ℚ) * ((X + B - 1).choose B : ℚ) := by
      have h1 : X * (X + B).choose B = (X + B) * (X + B - 1).choose B := by
        have ha := Nat.choose_mul_factorial_mul_factorial (show B ≤ X + B by omega)
        have hb := Nat.choose_mul_factorial_mul_factorial (show B ≤ X + B - 1 by omega)
        have hsub : X + B - 1 - B + 1 = X := by omega
        have hf1 : X.factorial = X * (X + B - 1 - B).factorial := by
          conv_lhs => rw [← hsub, Nat.factorial_succ]
          rw [hsub]
        have hf2 : (X + B).factorial = (X + B) * (X + B - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ X + B), Nat.factorial_succ]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ X + B)]
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos B)
          (Nat.factorial_pos (X + B - 1 - B)))
        calc X * (X + B).choose B * (B.factorial * (X + B - 1 - B).factorial)
            = (X + B).choose B * B.factorial * (X * (X + B - 1 - B).factorial) := by ring
          _ = (X + B).choose B * B.factorial * X.factorial := by rw [← hf1]
          _ = (X + B).factorial := by simpa [Nat.add_sub_cancel] using ha
          _ = (X + B) * (X + B - 1).factorial := hf2
          _ = (X + B) * ((X + B - 1).choose B * B.factorial * (X + B - 1 - B).factorial) := by rw [hb]
          _ = (X + B) * (X + B - 1).choose B * (B.factorial * (X + B - 1 - B).factorial) := by ring
      exact_mod_cast h1
    have hX0' : (X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hX0'
    calc (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ)
        = ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := hrel1
      _ = ((X + B : ℕ) : ℚ) * (((X + B - 1).choose B : ℚ) *
            ∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) := by rw [hbase]
      _ = (((X + B : ℕ) : ℚ) * ((X + B - 1).choose B : ℚ)) *
            ∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by ring
      _ = ((X : ℚ) * ((X + B).choose B : ℚ)) *
            ∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by rw [← hrel2]
      _ = (X : ℚ) * (((X + B).choose B : ℚ) *
            ∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) := by ring
  have hcast : (((((2 * X + 2 * B).choose (2 * B) : ℤ) - ((X + B).choose B : ℤ) : ℤ)) : ℚ) =
      ((X + B).choose B : ℚ) *
        ((∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hprod]; ring
  rw [hcast]
  have hf : ∀ u ∈ Finset.range B, PDiv 2 (v + 1) ((2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by
    intro u _
    have h2X_dvd : ((2 : ℤ) ^ (v + 1)) ∣ (2 * (X : ℤ)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 (by exact_mod_cast hv)
    have hnum : PDiv 2 (v + 1) ((2 : ℚ) * (X : ℚ)) := by
      have := PDiv.intCast_pow_dvd h2X_dvd
      simpa using this
    have hcop : Nat.Coprime (u * 2 + 1) 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega
    exact hnum.div_nat_coprime hcop
  have hlin := prod_one_add_sub_linear Nat.prime_two (Finset.range B)
    (fun u => (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) hf
  have hsub1 : PDiv 2 (v + 1) ((∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1) := by
    have hrew : (∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1 =
        ((∏ u ∈ Finset.range B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1 -
          ∑ u ∈ Finset.range B, (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) +
        ∑ u ∈ Finset.range B, (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ) := by ring
    rw [hrew]
    exact (hlin.mono (by omega)).add Nat.prime_two (PDiv.sum Nat.prime_two _ _ hf)
  simpa using (PDiv.natCast 2 ((X + B).choose B)).mul hsub1


-- ============================================================
-- Step 2: Domb numbers A002895, divisibility by 4, and supercongruences for d4
-- ============================================================

private def dombNat (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k)

private lemma dombNat_cast_eq (n : ℕ) : (dombNat n : ℚ) = OMA.S_oeis_a267219.domb n := by
  simp only [dombNat, OMA.S_oeis_a267219.domb, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

private lemma two_mul_choose_pred_eq {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose k := by
  have h1 : (2 * k).choose k = (2 * k - 1).choose (k - 1) + (2 * k - 1).choose k := by
    conv_lhs =>
      rw [show 2 * k = (2 * k - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hsymm : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
    have h := Nat.choose_symm (show k - 1 ≤ 2 * k - 1 by omega)
    rw [show 2 * k - 1 - (k - 1) = k by omega] at h
    exact h.symm
  omega

private lemma two_dvd_central_binom {k : ℕ} (hk : 1 ≤ k) : 2 ∣ (2 * k).choose k :=
  ⟨(2 * k - 1).choose k, two_mul_choose_pred_eq hk⟩

private lemma four_dvd_dombNat (n : ℕ) (hn : 1 ≤ n) : 4 ∣ dombNat n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold dombNat
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, one_pow, one_mul, mul_zero,
    Nat.sub_self, Nat.sub_zero, mul_one]
  have hrew :
      (∑ k ∈ Finset.range m,
          ((m + 1).choose (k + 1)) ^ 2 * (2 * (k + 1)).choose (k + 1) *
            (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1))) +
        (2 * (m + 1)).choose (m + 1) + (2 * (m + 1)).choose (m + 1) =
      (∑ k ∈ Finset.range m,
          ((m + 1).choose (k + 1)) ^ 2 * (2 * (k + 1)).choose (k + 1) *
            (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1))) +
        2 * (2 * (m + 1)).choose (m + 1) := by ring
  rw [hrew]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hd1 : 2 ∣ (2 * (k + 1)).choose (k + 1) := two_dvd_central_binom (by omega)
    have hd2 : 2 ∣ (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1)) :=
      two_dvd_central_binom (by omega)
    have h4 : 4 ∣ (2 * (k + 1)).choose (k + 1) * (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1)) :=
      mul_dvd_mul hd1 hd2
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h4 _
  · obtain ⟨c, hc⟩ := two_dvd_central_binom (show 1 ≤ m + 1 by omega)
    exact ⟨c, by rw [hc]; ring⟩

private def d4 (n : ℕ) : ℕ := dombNat n / 4

private lemma four_mul_d4 (n : ℕ) (hn : 1 ≤ n) : 4 * d4 n = dombNat n :=
  Nat.mul_div_cancel' (four_dvd_dombNat n hn)

private lemma central_choose_mul_p_sub_dvd {p v k : ℕ} (hp : p.Prime)
    (hk : p ^ v ∣ k) :
    ((p : ℤ) ^ ((if p = 2 then 2 else 2) + 2 * v)) ∣
      (((2 * (p * k)).choose (p * k) : ℤ) - ((2 * k).choose k : ℤ)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk1 : 1 ≤ k := by omega
  have hpk1 : 1 ≤ p * k := Nat.mul_pos hp.pos hk1
  have h1 : ((2 * (p * k)).choose (p * k) : ℤ) = 2 * ((2 * (p * k) - 1).choose (p * k) : ℤ) := by
    exact_mod_cast two_mul_choose_pred_eq hpk1
  have h2 : ((2 * k).choose k : ℤ) = 2 * ((2 * k - 1).choose k : ℤ) := by
    exact_mod_cast two_mul_choose_pred_eq hk1
  rw [h1, h2, ← mul_sub]
  have hbase := ring_choose_mul_p_sub_dvd hp (v := v) (X := (k : ℤ)) (by exact_mod_cast hk) k
  have hXp : Ring.choose ((p : ℤ) * (k : ℤ) + ((p * k : ℕ) : ℤ) - 1) (p * k) =
      ((2 * (p * k) - 1).choose (p * k) : ℤ) := by
    have : (p : ℤ) * (k : ℤ) + ((p * k : ℕ) : ℤ) - 1 = ((2 * (p * k) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * (p * k))]
      push_cast; ring
    rw [this, Ring.choose_natCast]
  have hX0 : Ring.choose ((k : ℤ) + (k : ℤ) - 1) k = ((2 * k - 1).choose k : ℤ) := by
    have : (k : ℤ) + (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast; ring
    rw [this, Ring.choose_natCast]
  rw [hXp, hX0] at hbase
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte, Nat.cast_ofNat] at hbase ⊢
    have hmul := mul_dvd_mul (dvd_refl (2 : ℤ)) hbase
    rwa [show (2 : ℤ) * (2 : ℤ) ^ (1 + 2 * v) = (2 : ℤ) ^ (2 + 2 * v) by
      rw [show 2 + 2 * v = (1 + 2 * v) + 1 by omega, pow_succ']] at hmul
  · simp only [if_neg hp2] at hbase ⊢
    exact dvd_mul_of_dvd_right hbase 2

private lemma domb_term_mul_p_sub_dvd {p s m i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣
      ((((m * p ^ s).choose (p * i) : ℤ) ^ 2 * ((2 * (p * i)).choose (p * i) : ℤ) *
          ((2 * (m * p ^ s - p * i)).choose (m * p ^ s - p * i) : ℤ)) -
       (((m * p ^ (s - 1)).choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) *
          ((2 * (m * p ^ (s - 1) - i)).choose (m * p ^ (s - 1) - i) : ℤ))) := by
  set M := m * p ^ (s - 1)
  have hMp : m * p ^ s = p * M := by
    simp only [M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
  rw [hMp]
  have hMdvd : p ^ (s - 1) ∣ M := dvd_mul_left _ _
  by_cases hi0 : i = 0
  · subst hi0
    simp only [mul_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_pow, one_mul, mul_one]
    have hc := central_choose_mul_p_sub_dvd hp hMdvd
    simp only [if_neg hp2] at hc
    rwa [show 2 + 2 * (s - 1) = 2 * s by omega] at hc
  by_cases hiM : M < i
  · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left hiM hp.pos),
      Nat.choose_eq_zero_of_lt hiM]
    simp
  have hi_le : i ≤ M := by omega
  by_cases hiEq : i = M
  · subst hiEq
    simp only [Nat.choose_self, Nat.sub_self, mul_zero,
      Nat.cast_one, one_pow, one_mul, mul_one]
    have hc := central_choose_mul_p_sub_dvd hp hMdvd
    simp only [if_neg hp2] at hc
    rwa [show 2 + 2 * (s - 1) = 2 * s by omega] at hc
  have hM_pos : 1 ≤ M := by omega
  have hXpos : 1 ≤ M - i := by omega
  set X : ℕ := M - i
  have hM_eq : M = X + i := by omega
  have hpX_eq : p * M - p * i = p * X := by rw [hM_eq, mul_add]; omega
  rw [hpX_eq]
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p i
  set vX := min (s - 1) e
  have hi_dvd_vX : p ^ vX ∣ i := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have hX_dvd : p ^ vX ∣ X := by
    have hM_d : p ^ vX ∣ M := dvd_trans (pow_dvd_pow p (min_le_left _ _)) hMdvd
    exact (Nat.dvd_sub_iff_left hi_le hi_dvd_vX).mpr hM_d
  have hB1_dvd : p ^ ((s - 1) - e) ∣ M.choose i := by
    have hmul : M * (M - 1).choose (i - 1) = M.choose i * i := by
      have h := Nat.add_one_mul_choose_eq (M - 1) (i - 1)
      rw [Nat.sub_add_cancel hM_pos, Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
      exact h
    have hi_eq : i = p ^ e * (i / p ^ e) := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    have hcop : Nat.Coprime (p ^ ((s - 1) - e)) (i / p ^ e) := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
      intro hd
      have hd1 : p ^ (e + 1) ∣ i := by
        rw [pow_succ, hi_eq]; exact Nat.mul_dvd_mul_left (p ^ e) hd
      have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1
      omega
    by_cases hse : e ≤ s - 1
    · have hd1 : p ^ (s - 1) ∣ M.choose i * (p ^ e * (i / p ^ e)) := by
        rw [← hi_eq, ← hmul]; exact dvd_mul_of_dvd_left hMdvd _
      have hd2 : p ^ ((s - 1) - e) ∣ M.choose i * (i / p ^ e) := by
        have hsplit : p ^ (s - 1) = p ^ e * p ^ ((s - 1) - e) := by
          rw [← pow_add, Nat.add_sub_of_le hse]
        rw [hsplit, mul_left_comm] at hd1
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp hd1
      exact hcop.dvd_of_dvd_mul_right hd2
    · rw [show (s - 1) - e = 0 by omega, pow_zero]; exact one_dvd _
  have hA1_prod : ((p * M).choose (p * i) : ℚ) =
      (M.choose i : ℚ) * ∏ u ∈ Finset.range i, ∏ j ∈ Finset.Icc 1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
    have hXp : ((Ring.choose ((p : ℤ) * (X : ℤ) + ((p * i : ℕ) : ℤ) - 1) (p * i) : ℤ) : ℚ) =
        ((p * M - 1).choose (p * i) : ℚ) := by
      have : (p : ℤ) * (X : ℤ) + ((p * i : ℕ) : ℤ) - 1 = ((p * M - 1 : ℕ) : ℤ) := by
        have hle : 1 ≤ p * M := Nat.mul_pos hp.pos hM_pos
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_one, hM_eq]; push_cast; ring
      rw [this, Ring.choose_natCast]; simp
    have hX0 : ((Ring.choose ((X : ℤ) + (i : ℤ) - 1) i : ℤ) : ℚ) = ((M - 1).choose i : ℚ) := by
      have : (X : ℤ) + (i : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hM_pos, Nat.cast_one, hM_eq]; push_cast; ring
      rw [this, Ring.choose_natCast]; simp
    have hbase := ring_choose_mul_p_eq_prod hp (X : ℤ) i
    rw [hXp, hX0] at hbase
    simp only [Int.cast_natCast] at hbase
    have hrel1 : ((p * M).choose (p * i) : ℚ) * (X : ℚ) = (M : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := by
      have h1 : (p * M - p * i) * (p * M).choose (p * i) = p * M * (p * M - 1).choose (p * i) := by
        have hpi_le : p * i + p ≤ p * M := by
          have : i + 1 ≤ M := by omega
          calc p * i + p = p * (i + 1) := by ring
            _ ≤ p * M := Nat.mul_le_mul_left p this
        have hp1 : 1 ≤ p := hp.one_le
        have ha := Nat.choose_mul_factorial_mul_factorial (show p * i ≤ p * M by omega)
        have hb := Nat.choose_mul_factorial_mul_factorial (show p * i ≤ p * M - 1 by omega)
        have hsub1 : p * M - 1 - p * i + 1 = p * M - p * i := by omega
        have hf1 : (p * M - p * i).factorial = (p * M - p * i) * (p * M - 1 - p * i).factorial := by
          conv_lhs => rw [← hsub1, Nat.factorial_succ]
          rw [hsub1]
        have hf2 : (p * M).factorial = (p * M) * (p * M - 1).factorial := by
          have hle : 1 ≤ p * M := Nat.mul_pos hp.pos hM_pos
          conv_lhs => rw [← Nat.sub_add_cancel hle, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hle]
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (p * i))
          (Nat.factorial_pos (p * M - 1 - p * i)))
        calc (p * M - p * i) * (p * M).choose (p * i) * ((p * i).factorial * (p * M - 1 - p * i).factorial)
            = (p * M).choose (p * i) * (p * i).factorial * ((p * M - p * i) * (p * M - 1 - p * i).factorial) := by ring
          _ = (p * M).choose (p * i) * (p * i).factorial * (p * M - p * i).factorial := by rw [hf1]
          _ = (p * M).factorial := ha
          _ = p * M * (p * M - 1).factorial := hf2
          _ = p * M * ((p * M - 1).choose (p * i) * (p * i).factorial * (p * M - 1 - p * i).factorial) := by rw [hb]
          _ = _ := by ring
      have h1q : ((p * M - p * i : ℕ) : ℚ) * ((p * M).choose (p * i) : ℚ) =
          ((p * M : ℕ) : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := by exact_mod_cast h1
      rw [hpX_eq] at h1q
      push_cast at h1q
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply mul_left_cancel₀ hp0
      linarith
    have hrel2 : (M.choose i : ℚ) * (X : ℚ) = (M : ℚ) * ((M - 1).choose i : ℚ) := by
      have h1 : X * M.choose i = M * (M - 1).choose i := by
        have ha := Nat.choose_mul_factorial_mul_factorial hi_le
        have hb := Nat.choose_mul_factorial_mul_factorial (show i ≤ M - 1 by omega)
        have hf1 : X.factorial = X * (M - 1 - i).factorial := by
          have : M - 1 - i + 1 = X := by omega
          conv_lhs => rw [← this, Nat.factorial_succ]
          rw [this]
        have hf2 : M.factorial = M * (M - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hM_pos, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hM_pos]
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (M - 1 - i)))
        calc X * M.choose i * (i.factorial * (M - 1 - i).factorial)
            = M.choose i * i.factorial * (X * (M - 1 - i).factorial) := by ring
          _ = M.choose i * i.factorial * (M - i).factorial := by rw [hf1]
          _ = M.factorial := ha
          _ = M * (M - 1).factorial := hf2
          _ = M * ((M - 1).choose i * i.factorial * (M - 1 - i).factorial) := by rw [hb]
          _ = _ := by ring
      exact_mod_cast (show M.choose i * X = M * (M - 1).choose i by linarith)
    have hX0' : (X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_right_cancel₀ hX0'
    calc ((p * M).choose (p * i) : ℚ) * (X : ℚ)
        = (M : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := hrel1
      _ = (M : ℚ) * (((M - 1).choose i : ℚ) * ∏ u ∈ Finset.range i, ∏ j ∈ Finset.Icc 1 (p - 1),
            (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) := by rw [hbase]
      _ = ((M : ℚ) * ((M - 1).choose i : ℚ)) * ∏ u ∈ Finset.range i, ∏ j ∈ Finset.Icc 1 (p - 1),
            (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by ring
      _ = (M.choose i : ℚ) * (X : ℚ) * ∏ u ∈ Finset.range i, ∏ j ∈ Finset.Icc 1 (p - 1),
            (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by rw [← hrel2]
      _ = _ := by ring
  have hD1_dvd : ((p : ℤ) ^ (if e ≥ s - 1 then 2 * s else s + e + 1)) ∣
      (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) := by
    apply PDiv.int_dvd_of_pdiv hp
    push_cast
    rw [hA1_prod]
    set I : Finset (ℕ × ℕ) := Finset.range i ×ˢ Finset.Icc 1 (p - 1)
    set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (X : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
    have hprod_eq : (∏ u ∈ Finset.range i, ∏ j ∈ Finset.Icc 1 (p - 1),
          (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
      rw [Finset.prod_product]
    have hsum_eq : (∑ u ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 (p - 1),
          (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
      rw [Finset.sum_product]
    have hf_pdiv : ∀ q ∈ I, PDiv p (vX + 1) (f q) := by
      intro q hq
      simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq
      have hcop : Nat.Coprime (q.1 * p + q.2) p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p q.1)).mp hd)
        omega
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
      have hXv : PDiv p vX (X : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hX_dvd)
      exact (by simpa [add_comm] using hp1.mul hXv : PDiv p (vX + 1) ((p : ℚ) * (X : ℚ))).div_nat_coprime hcop
    have hquad := prod_one_add_sub_linear hp I f hf_pdiv
    have hsplit : (M.choose i : ℚ) * (∏ q ∈ I, (1 + f q)) - (M.choose i : ℚ) =
        (M.choose i : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
        (M.choose i : ℚ) * (∑ q ∈ I, f q) := by ring
    rw [hprod_eq, hsplit]
    have hB_pdiv : PDiv p ((s - 1) - e) (M.choose i : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hB1_dvd)
    refine PDiv.add hp ?_ ?_
    · have hq := hB_pdiv.mul hquad
      exact hq.mono (by split_ifs <;> (simp only [vX]; omega))
    · have hmul : (i : ℚ) * (M.choose i : ℚ) = (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) := by
        have h := Nat.add_one_mul_choose_eq (M - 1) (i - 1)
        rw [Nat.sub_add_cancel hM_pos, Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
        have hq : (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) = (M.choose i : ℚ) * (i : ℚ) := by exact_mod_cast h
        linarith
      have hi0' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
      have hfactor : ∑ q ∈ I, f q = ((p : ℚ) * (X : ℚ)) *
          ∑ u ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [← hsum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlin_rew : (M.choose i : ℚ) * (∑ q ∈ I, f q) =
          ((M - 1).choose (i - 1) : ℚ) * ((p : ℚ) * (M : ℚ) * (X : ℚ)) *
            ((1 / (i : ℚ)) * ∑ u ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
        rw [hfactor]
        have hM_div : (M.choose i : ℚ) = (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) / (i : ℚ) := by
          rw [eq_div_iff hi0', mul_comm, hmul]
        rw [hM_div]; ring
      rw [hlin_rew]
      have hpMX : PDiv p (1 + (s - 1) + vX) ((p : ℚ) * (M : ℚ) * (X : ℚ)) := by
        have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
        have hM1 : PDiv p (s - 1) (M : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hMdvd)
        have hX1 : PDiv p vX (X : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hX_dvd)
        simpa [add_assoc] using (hp1.mul hM1).mul hX1
      have hS := sum_inv_block_pdiv hp i
      rw [if_neg hp2] at hS
      have hlin := ((PDiv.natCast p ((M - 1).choose (i - 1))).mul hpMX).mul hS
      exact hlin.mono (by split_ifs <;> (simp only [vX]; omega))
  have hD2_dvd : ((p : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (p * i)).choose (p * i) : ℤ) - ((2 * i).choose i : ℤ)) := by
    simpa [if_neg hp2] using central_choose_mul_p_sub_dvd hp hi_dvd_vX
  have hD3_dvd : ((p : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (p * X)).choose (p * X) : ℤ) - ((2 * X).choose X : ℤ)) := by
    simpa [if_neg hp2] using central_choose_mul_p_sub_dvd hp hX_dvd
  have htele :
      (((p * M).choose (p * i) : ℤ) ^ 2 * ((2 * (p * i)).choose (p * i) : ℤ) *
          ((2 * (p * X)).choose (p * X) : ℤ)) -
      ((M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) * ((2 * X).choose X : ℤ)) =
      (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) *
        (((p * M).choose (p * i) : ℤ) + (M.choose i : ℤ)) *
        ((2 * (p * i)).choose (p * i) : ℤ) * ((2 * (p * X)).choose (p * X) : ℤ) +
      (M.choose i : ℤ) ^ 2 *
        (((2 * (p * i)).choose (p * i) : ℤ) - ((2 * i).choose i : ℤ)) *
        ((2 * (p * X)).choose (p * X) : ℤ) +
      (M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) *
        (((2 * (p * X)).choose (p * X) : ℤ) - ((2 * X).choose X : ℤ)) := by ring
  rw [htele]
  by_cases he : e ≥ s - 1
  · rw [if_pos he] at hD1_dvd
    have hvX_eq : 2 + 2 * vX = 2 * s := by simp only [vX]; omega
    rw [hvX_eq] at hD2_dvd hD3_dvd
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD1_dvd _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD2_dvd _) _
    · exact dvd_mul_of_dvd_right hD3_dvd _
  · rw [if_neg he] at hD1_dvd
    have hvX_eq : vX = e := by simp only [vX]; omega
    rw [hvX_eq] at hD2_dvd hD3_dvd
    have hB1_z : ((p : ℤ) ^ ((s - 1) - e)) ∣ (M.choose i : ℤ) := by exact_mod_cast hB1_dvd
    have hA1_z : ((p : ℤ) ^ ((s - 1) - e)) ∣ ((p * M).choose (p * i) : ℤ) := by
      have hsub : ((p : ℤ) ^ ((s - 1) - e)) ∣ (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hD1_dvd
      simpa using dvd_add hsub hB1_z
    have hB1_sq : ((p : ℤ) ^ (2 * ((s - 1) - e))) ∣ (M.choose i : ℤ) ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul hB1_z hB1_z
    refine dvd_add (dvd_add ?_ ?_) ?_
    · have h1 := mul_dvd_mul hD1_dvd (dvd_add hA1_z hB1_z)
      rw [← pow_add] at h1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h1) _) _
    · have h2 := mul_dvd_mul hB1_sq hD2_dvd
      rw [← pow_add] at h2
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h2) _
    · have h3 := mul_dvd_mul (dvd_mul_of_dvd_left hB1_sq ((2 * i).choose i : ℤ)) hD3_dvd
      rw [← pow_add] at h3
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h3

private lemma dombNat_supercong_odd {p s m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣ ((dombNat (m * p ^ s) : ℤ) - (dombNat (m * p ^ (s - 1)) : ℤ)) := by
  simp only [dombNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hsplit : Finset.range (m * p ^ s + 1) =
      (Finset.range (m * p ^ s + 1)).filter (fun j => p ∣ j) ∪
      (Finset.range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.range (m * p ^ s + 1)).filter (fun j => p ∣ j))
      ((Finset.range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have hdiv_sum : (∑ j ∈ (Finset.range (m * p ^ s + 1)).filter (fun j => p ∣ j),
        (((m * p ^ s).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) *
          ((2 * (m * p ^ s - j)).choose (m * p ^ s - j) : ℤ))) =
      ∑ i ∈ Finset.range (m * p ^ (s - 1) + 1),
        (((m * p ^ s).choose (p * i) : ℤ) ^ 2 * ((2 * (p * i)).choose (p * i) : ℤ) *
          ((2 * (m * p ^ s - p * i)).choose (m * p ^ s - p * i) : ℤ)) := by
    have hMp : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
    refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      rcases hj.2 with ⟨i, rfl⟩
      rw [Nat.mul_div_cancel_left i hp.pos]
      nlinarith [hp.pos]
    · intro a ha b hb hab; rw [Finset.mem_filter] at ha hb
      rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hab
      rw [hab]
    · intro i hi; rw [Finset.mem_range] at hi
      refine ⟨p * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right p i⟩,
        Nat.mul_div_cancel_left i hp.pos⟩
      nlinarith [hp.pos]
    · intro j hj; rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨i, rfl⟩
      rw [Nat.mul_div_cancel_left i hp.pos]
  rw [hdiv_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun i _ => domb_term_mul_p_sub_dvd hp hp2 hs
  · refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hd : ((p : ℤ) ^ s) ∣ ((m * p ^ s).choose j : ℤ) := by
      exact_mod_cast choose_dvd_of_not_dvd (s := s) (m := m) hp hj.2
    have hd2 : ((p : ℤ) ^ (2 * s)) ∣ ((m * p ^ s).choose j : ℤ) ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul hd hd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 _) _

private lemma d4_supercong_odd {p s m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣ ((d4 (m * p ^ s) : ℤ) - (d4 (m * p ^ (s - 1)) : ℤ)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have h1 : 1 ≤ m * p ^ s := Nat.mul_pos (by omega) (pow_pos hp.pos s)
  have h2 : 1 ≤ m * p ^ (s - 1) := Nat.mul_pos (by omega) (pow_pos hp.pos (s - 1))
  have hd4 : ((p : ℤ) ^ (2 * s)) ∣ 4 * ((d4 (m * p ^ s) : ℤ) - (d4 (m * p ^ (s - 1)) : ℤ)) := by
    have heq : 4 * ((d4 (m * p ^ s) : ℤ) - (d4 (m * p ^ (s - 1)) : ℤ)) =
        (dombNat (m * p ^ s) : ℤ) - (dombNat (m * p ^ (s - 1)) : ℤ) := by
      have ha : 4 * (d4 (m * p ^ s) : ℤ) = (dombNat (m * p ^ s) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h1
      have hb : 4 * (d4 (m * p ^ (s - 1)) : ℤ) = (dombNat (m * p ^ (s - 1)) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h2
      linarith
    rw [heq]
    exact dombNat_supercong_odd hp hp2 hs
  have hcop_nat : Nat.Coprime (p ^ (2 * s)) 4 := by
    have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h => hp2 (by
      have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega)
    exact (show Nat.Coprime p (2 ^ 2) from hcop2.pow_right 2).pow_left (2 * s)
  have hcop_z : IsCoprime ((p : ℤ) ^ (2 * s)) 4 := by exact_mod_cast hcop_nat.isCoprime
  exact hcop_z.dvd_of_dvd_mul_left hd4

private lemma dombNat_supercong_two {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ((2 : ℤ) ^ (s + 2)) ∣ ((dombNat (m * 2 ^ s) : ℤ) - (dombNat (m * 2 ^ (s - 1)) : ℤ)) := by
  simp only [dombNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hp := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  set M := m * 2 ^ (s - 1)
  have hM_pos : 1 ≤ M := Nat.mul_pos hm (pow_pos (by decide) (s - 1))
  have hMp : m * 2 ^ s = 2 * M := by
    simp only [M, mul_comm 2, mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
  have hMdvd : 2 ^ (s - 1) ∣ M := dvd_mul_left _ _
  have hsplit : Finset.range (m * 2 ^ s + 1) =
      (Finset.range (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j) ∪
      (Finset.range (m * 2 ^ s + 1)).filter (fun j => ¬ 2 ∣ j) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.range (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j))
      ((Finset.range (m * 2 ^ s + 1)).filter (fun j => ¬ 2 ∣ j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have hdiv_sum : (∑ j ∈ (Finset.range (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j),
        (((m * 2 ^ s).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) *
          ((2 * (m * 2 ^ s - j)).choose (m * 2 ^ s - j) : ℤ))) =
      ∑ i ∈ Finset.range (M + 1),
        (((2 * M).choose (2 * i) : ℤ) ^ 2 * ((2 * (2 * i)).choose (2 * i) : ℤ) *
          ((2 * (2 * M - 2 * i)).choose (2 * M - 2 * i) : ℤ)) := by
    rw [hMp]
    refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]; rcases hj.2 with ⟨i, rfl⟩; omega
    · intro a ha b hb hab; rw [Finset.mem_filter] at ha hb
      rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨2 * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right 2 i⟩, by omega⟩
    · intro j hj; rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨i, rfl⟩; simp
  rw [hdiv_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine dvd_add ?_ ?_
  · -- Split off i = M and i = 0 endpoints (they pair to 2 * (C(4M, 2M) - C(2M, M)))
    obtain ⟨M', hM'⟩ := Nat.exists_eq_add_of_le' hM_pos
    rw [hM', Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, mul_zero,
      Nat.cast_one, one_pow, one_mul, mul_one]
    have hrew :
        (∑ i ∈ Finset.range M',
            (((2 * (M' + 1)).choose (2 * (i + 1)) : ℤ) ^ 2 *
                ((2 * (2 * (i + 1))).choose (2 * (i + 1)) : ℤ) *
                ((2 * (2 * (M' + 1) - 2 * (i + 1))).choose (2 * (M' + 1) - 2 * (i + 1)) : ℤ) -
             (((M' + 1).choose (i + 1) : ℤ) ^ 2 *
                ((2 * (i + 1)).choose (i + 1) : ℤ) *
                ((2 * (M' + 1 - (i + 1))).choose (M' + 1 - (i + 1)) : ℤ)))) +
          (((2 * (2 * (M' + 1))).choose (2 * (M' + 1)) : ℤ) - ((2 * (M' + 1)).choose (M' + 1) : ℤ)) +
          (((2 * (2 * (M' + 1))).choose (2 * (M' + 1)) : ℤ) - ((2 * (M' + 1)).choose (M' + 1) : ℤ)) =
        (∑ i ∈ Finset.range M',
            (((2 * (M' + 1)).choose (2 * (i + 1)) : ℤ) ^ 2 *
                ((2 * (2 * (i + 1))).choose (2 * (i + 1)) : ℤ) *
                ((2 * (2 * (M' + 1) - 2 * (i + 1))).choose (2 * (M' + 1) - 2 * (i + 1)) : ℤ) -
             (((M' + 1).choose (i + 1) : ℤ) ^ 2 *
                ((2 * (i + 1)).choose (i + 1) : ℤ) *
                ((2 * (M' + 1 - (i + 1))).choose (M' + 1 - (i + 1)) : ℤ)))) +
          2 * (((2 * (2 * (M' + 1))).choose (2 * (M' + 1)) : ℤ) - ((2 * (M' + 1)).choose (M' + 1) : ℤ)) := by
      ring
    rw [hrew]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun idx hidx => ?_
      rw [Finset.mem_range] at hidx
      set i := idx + 1
      have hi1 : 1 ≤ i := by omega
      have hi_lt : i < M := by omega
      have hi_le : i ≤ M := by omega
      set X : ℕ := M - i
      have hX1 : 1 ≤ X := by omega
      have hM_eq : M = X + i := by omega
      have h2X : 2 * M - 2 * i = 2 * X := by omega
      rw [← hM', h2X]
      set e := padicValNat 2 i
      set vX := min (s - 1) e
      have hi_dvd_vX : 2 ^ vX ∣ i := dvd_trans (pow_dvd_pow 2 (min_le_right _ _)) pow_padicValNat_dvd
      have hX_dvd : 2 ^ vX ∣ X := by
        have hM_d : 2 ^ vX ∣ M := dvd_trans (pow_dvd_pow 2 (min_le_left _ _)) hMdvd
        exact (Nat.dvd_sub_iff_left hi_le hi_dvd_vX).mpr hM_d
      have hD2 : ((2 : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (2 * i)).choose (2 * i) : ℤ) - ((2 * i).choose i : ℤ)) := by
        simpa using central_choose_mul_p_sub_dvd Nat.prime_two hi_dvd_vX
      have hD3 : ((2 : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (2 * X)).choose (2 * X) : ℤ) - ((2 * X).choose X : ℤ)) := by
        simpa using central_choose_mul_p_sub_dvd Nat.prime_two hX_dvd
      have h2_A2 : (2 : ℤ) ∣ ((2 * (2 * i)).choose (2 * i) : ℤ) := by
        exact_mod_cast two_dvd_central_binom (show 1 ≤ 2 * i by omega)
      have h2_B2 : (2 : ℤ) ∣ ((2 * i).choose i : ℤ) := by
        exact_mod_cast two_dvd_central_binom hi1
      have h2_A3 : (2 : ℤ) ∣ ((2 * (2 * X)).choose (2 * X) : ℤ) := by
        exact_mod_cast two_dvd_central_binom (show 1 ≤ 2 * X by omega)
      have htele :
          (((2 * M).choose (2 * i) : ℤ) ^ 2 * ((2 * (2 * i)).choose (2 * i) : ℤ) *
              ((2 * (2 * X)).choose (2 * X) : ℤ)) -
          ((M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) * ((2 * X).choose X : ℤ)) =
          (((2 * M).choose (2 * i) : ℤ) - (M.choose i : ℤ)) *
            (((2 * M).choose (2 * i) : ℤ) + (M.choose i : ℤ)) *
            ((2 * (2 * i)).choose (2 * i) : ℤ) * ((2 * (2 * X)).choose (2 * X) : ℤ) +
          (M.choose i : ℤ) ^ 2 *
            (((2 * (2 * i)).choose (2 * i) : ℤ) - ((2 * i).choose i : ℤ)) *
            ((2 * (2 * X)).choose (2 * X) : ℤ) +
          (M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) *
            (((2 * (2 * X)).choose (2 * X) : ℤ) - ((2 * X).choose X : ℤ)) := by ring
      rw [htele]
      have hD1_base := choose_mul_two_sub_dvd_of_dvd (v := vX) (A := M) (B := i) hi_le hX_dvd
      by_cases he : s - 1 ≤ e
      · have hvX_eq : vX = s - 1 := by simp only [vX]; omega
        rw [hvX_eq] at hD1_base hD2 hD3
        rw [Nat.sub_add_cancel hs] at hD1_base
        refine dvd_add (dvd_add ?_ ?_) ?_
        · have h1 := mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_left hD1_base (((2 * M).choose (2 * i) : ℤ) + (M.choose i : ℤ))) h2_A2) h2_A3
          have hpow : (2 : ℤ) ^ s * 2 * 2 = (2 : ℤ) ^ (s + 2) := by rw [pow_succ, pow_succ]
          rwa [hpow] at h1
        · have h2 := mul_dvd_mul (dvd_mul_of_dvd_right hD2 ((M.choose i : ℤ) ^ 2)) h2_A3
          have hpow : (2 : ℤ) ^ (2 + 2 * (s - 1)) * 2 = (2 : ℤ) ^ (2 * s + 1) := by
            rw [← pow_succ]; congr 1; omega
          rw [hpow] at h2
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h2
        · have h3 := mul_dvd_mul (dvd_mul_of_dvd_right h2_B2 ((M.choose i : ℤ) ^ 2)) hD3
          have hpow : (2 : ℤ) * (2 : ℤ) ^ (2 + 2 * (s - 1)) = (2 : ℤ) ^ (2 * s + 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpow] at h3
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h3
      · have hvX_eq : vX = e := by simp only [vX]; omega
        rw [hvX_eq] at hD1_base hD2 hD3
        have hB1_nat : 2 ^ (s - 1 - e) ∣ M.choose i := by
          have hmul : i * M.choose i = M * (M - 1).choose (i - 1) := by
            have h := Nat.add_one_mul_choose_eq (M - 1) (i - 1)
            rw [Nat.sub_add_cancel hM_pos, Nat.sub_add_cancel hi1] at h
            linarith
          have h2i : 2 ^ (s - 1) ∣ i * M.choose i := by
            rw [hmul]; exact dvd_mul_of_dvd_left hMdvd _
          rcases (pow_padicValNat_dvd (p := 2) (n := i)) with ⟨q, hq⟩
          have hcop_q : Nat.Coprime (2 ^ (s - 1 - e)) q := by
            refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left _
            intro hd; rcases hd with ⟨c, hc⟩
            have hd1 : 2 ^ (e + 1) ∣ i := ⟨c, by rw [hq, hc, pow_succ]; ring⟩
            have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1; omega
          have h2i' : 2 ^ e * 2 ^ (s - 1 - e) ∣ 2 ^ e * (q * M.choose i) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega), ← mul_assoc, ← hq]; exact h2i
          have h2i'' := (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) e)).mp h2i'
          exact hcop_q.dvd_of_dvd_mul_left h2i''
        have hB1_z : ((2 : ℤ) ^ (s - 1 - e)) ∣ (M.choose i : ℤ) := by exact_mod_cast hB1_nat
        have hA1_z : ((2 : ℤ) ^ (s - 1 - e)) ∣ ((2 * M).choose (2 * i) : ℤ) := by
          have hmul2 : (2 * i) * (2 * M).choose (2 * i) = (2 * M) * (2 * M - 1).choose (2 * i - 1) := by
            have h := Nat.add_one_mul_choose_eq (2 * M - 1) (2 * i - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * M), Nat.sub_add_cancel (by omega : 1 ≤ 2 * i)] at h
            linarith
          have h2i2 : 2 ^ s ∣ (2 * i) * (2 * M).choose (2 * i) := by
            rw [hmul2]
            have h2M : 2 ^ s ∣ 2 * M := by rw [← hMp]; exact dvd_mul_left _ _
            exact dvd_mul_of_dvd_left h2M _
          rcases (pow_padicValNat_dvd (p := 2) (n := i)) with ⟨q, hq⟩
          have hcop_q : Nat.Coprime (2 ^ (s - 1 - e)) q := by
            refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left _
            intro hd; rcases hd with ⟨c, hc⟩
            have hd1 : 2 ^ (e + 1) ∣ i := ⟨c, by rw [hq, hc, pow_succ]; ring⟩
            have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1; omega
          have h2i2' : 2 ^ (e + 1) * 2 ^ (s - 1 - e) ∣ 2 ^ (e + 1) * (q * (2 * M).choose (2 * i)) := by
            rw [← pow_add, show e + 1 + (s - 1 - e) = s by omega]
            have : 2 * i = 2 ^ (e + 1) * q := by rw [hq, pow_succ']; ring
            rwa [← mul_assoc, ← this]
          have h2i2'' := (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) (e + 1))).mp h2i2'
          exact_mod_cast hcop_q.dvd_of_dvd_mul_left h2i2''
        have hB1_sq : ((2 : ℤ) ^ (2 * (s - 1 - e))) ∣ (M.choose i : ℤ) ^ 2 := by
          rw [two_mul, pow_add, sq]; exact mul_dvd_mul hB1_z hB1_z
        refine dvd_add (dvd_add ?_ ?_) ?_
        · have h1 := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hD1_base (dvd_add hA1_z hB1_z)) h2_A2) h2_A3
          have hpow : (2 : ℤ) ^ (e + 1) * (2 : ℤ) ^ (s - 1 - e) * 2 * 2 = (2 : ℤ) ^ (s + 2) := by
            rw [← pow_add, show (2 : ℤ) ^ (e + 1 + (s - 1 - e)) * 2 * 2 =
                (2 : ℤ) ^ (e + 1 + (s - 1 - e) + 2) by rw [pow_succ, pow_succ]]
            congr 1; omega
          rwa [hpow] at h1
        · have h2 := mul_dvd_mul (mul_dvd_mul hB1_sq hD2) h2_A3
          have hpow : (2 : ℤ) ^ (2 * (s - 1 - e)) * (2 : ℤ) ^ (2 + 2 * e) * 2 =
              (2 : ℤ) ^ (2 * s + 1) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [hpow] at h2
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h2
        · have h3 := mul_dvd_mul (mul_dvd_mul hB1_sq h2_B2) hD3
          have hpow : (2 : ℤ) ^ (2 * (s - 1 - e)) * 2 * (2 : ℤ) ^ (2 + 2 * e) =
              (2 : ℤ) ^ (2 * s + 1) := by
            rw [mul_right_comm, ← pow_add, ← pow_succ]; congr 1; omega
          rw [hpow] at h3
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h3
    · rw [← hM']
      have hc := central_choose_mul_p_sub_dvd Nat.prime_two hMdvd
      simp only [↓reduceIte, Nat.cast_ofNat] at hc
      have hmul := mul_dvd_mul (dvd_refl (2 : ℤ)) hc
      have hpow : (2 : ℤ) * (2 : ℤ) ^ (2 + 2 * (s - 1)) = (2 : ℤ) ^ (2 * s + 1) := by
        rw [show 2 * s + 1 = (2 + 2 * (s - 1)) + 1 by omega, pow_succ']
      rw [hpow] at hmul
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmul
  · refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hj_pos : 1 ≤ j := by
      by_contra h
      have hj0 : j = 0 := by omega
      subst hj0
      exact hj.2 (dvd_zero 2)
    have hrem_pos : 1 ≤ m * 2 ^ s - j := by
      by_contra h
      have hjeq : j = m * 2 ^ s := by omega
      rw [hjeq, hMp] at hj
      exact hj.2 (dvd_mul_right 2 M)
    have hd : ((2 : ℤ) ^ s) ∣ ((m * 2 ^ s).choose j : ℤ) := by
      exact_mod_cast choose_dvd_of_not_dvd (s := s) (m := m) hp hj.2
    have hd2 : ((2 : ℤ) ^ s) ∣ ((m * 2 ^ s).choose j : ℤ) ^ 2 := by
      rw [sq]; exact dvd_mul_of_dvd_left hd _
    have hc1 : (2 : ℤ) ∣ ((2 * j).choose j : ℤ) := by
      exact_mod_cast two_dvd_central_binom hj_pos
    have hc2 : (2 : ℤ) ∣ ((2 * (m * 2 ^ s - j)).choose (m * 2 ^ s - j) : ℤ) := by
      exact_mod_cast two_dvd_central_binom hrem_pos
    have hall := mul_dvd_mul (mul_dvd_mul hd2 hc1) hc2
    have hpow : (2 : ℤ) ^ s * 2 * 2 = (2 : ℤ) ^ (s + 2) := by
      rw [pow_succ, pow_succ]
    rwa [hpow] at hall

private lemma d4_supercong_two {s m : ℕ} (hs : 1 ≤ s) :
    ((2 : ℤ) ^ s) ∣ ((d4 (m * 2 ^ s) : ℤ) - (d4 (m * 2 ^ (s - 1)) : ℤ)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have h1 : 1 ≤ m * 2 ^ s := Nat.mul_pos (by omega) (pow_pos (by decide) s)
  have h2 : 1 ≤ m * 2 ^ (s - 1) := Nat.mul_pos (by omega) (pow_pos (by decide) (s - 1))
  have hd4 : ((2 : ℤ) ^ (s + 2)) ∣ 4 * ((d4 (m * 2 ^ s) : ℤ) - (d4 (m * 2 ^ (s - 1)) : ℤ)) := by
    have heq : 4 * ((d4 (m * 2 ^ s) : ℤ) - (d4 (m * 2 ^ (s - 1)) : ℤ)) =
        (dombNat (m * 2 ^ s) : ℤ) - (dombNat (m * 2 ^ (s - 1)) : ℤ) := by
      have ha : 4 * (d4 (m * 2 ^ s) : ℤ) = (dombNat (m * 2 ^ s) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h1
      have hb : 4 * (d4 (m * 2 ^ (s - 1)) : ℤ) = (dombNat (m * 2 ^ (s - 1)) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h2
      linarith
    rw [heq]
    exact dombNat_supercong_two hs (by omega)
  have hpow : (2 : ℤ) ^ (s + 2) = 4 * (2 : ℤ) ^ s := by
    rw [pow_add]; ring
  rw [hpow] at hd4
  exact (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp hd4


-- Step 3: Möbius inversion & Euler exponents `b k`
-- ============================================================

private def S_mob (k : ℕ) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (d4 x.2 : ℤ)

private lemma S_mob_dvd_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℤ) ^ (if p = 2 then padicValNat p k else 2 * padicValNat p k)) ∣ S_mob k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  by_cases hs : s = 0
  · split_ifs <;> simp [hs]
  have hs1 : 1 ≤ s := by omega
  set m0 := k / p ^ s
  have hk_eq : k = m0 * p ^ s := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) (pow_pos hp.pos s)
  have hm0_ndvd : ¬ p ∣ m0 := by
    intro hd
    have hd1 : p ^ (s + 1) ∣ k := by
      rw [hk_eq, pow_succ, mul_comm (p ^ s) p]
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hd1
    omega
  -- Split divisorsAntidiagonal of k = m0 * p^s: μ(x.1) = 0 unless p^2 ∤ x.1!
  have hsum_eq : S_mob k = ∑ y ∈ m0.divisorsAntidiagonal,
      (μ y.1 : ℤ) * ((d4 (y.2 * p ^ s) : ℤ) -
        (d4 (y.2 * p ^ (s - 1)) : ℤ)) := by
    simp only [S_mob]
    have hcop_m0 : ∀ a ∈ m0.divisors, Nat.Coprime a p := fun a ha => by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd (Nat.dvd_of_mem_divisors ha))
    have hfilter : (∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (d4 x.2 : ℤ)) =
        ∑ x ∈ k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1),
          (μ x.1 : ℤ) * (d4 x.2 : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · have hnsq : ¬ Squarefree x.1 := fun hsq =>
          hp.ne_one (isUnit_iff_eq_one.mp (hsq p (by simpa [sq] using h)))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
      · rfl
    rw [hfilter]
    have hpart : k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1) =
        (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s))) ∪
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_union, Finset.mem_image,
        Prod.exists]
      constructor
      · rintro ⟨⟨hab, _⟩, hnp2⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a0, rfl⟩
          have ha0_ndvd : ¬ p ∣ a0 := fun hd => hnp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)
          have hps_b : p ^ (s - 1) ∣ b := by
            have h1 : p ^ s ∣ p * a0 * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1], mul_assoc] at h1
            have h2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
            exact ((hp.coprime_iff_not_dvd.mpr ha0_ndvd).pow_left (s - 1)).dvd_of_dvd_mul_left h2
          rcases hps_b with ⟨b0, rfl⟩
          right
          refine ⟨a0, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a0 * b0 * p ^ s = a0 * b0 * (p * p ^ (s - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
            _ = p * a0 * (p ^ (s - 1) * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
        · have hps_b : p ^ s ∣ b := by
            have h1 : p ^ s ∣ a * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left s).dvd_of_dvd_mul_left h1
          rcases hps_b with ⟨b0, rfl⟩
          left
          refine ⟨a, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a * b0 * p ^ s = a * (p ^ s * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
      · rintro (⟨a0, b0, ⟨hab0, _⟩, heq⟩ | ⟨a0, b0, ⟨hab0, _⟩, heq⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · rw [hk_eq, ← hab0]; ring
          · intro hd
            have hpa : p ∣ a0 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · calc a0 * p * (b0 * p ^ (s - 1)) = (a0 * b0) * (p * p ^ (s - 1)) := by ring
              _ = m0 * p ^ s := by rw [hab0, ← pow_succ', Nat.sub_add_cancel hs1]
              _ = k := hk_eq.symm
          · intro hd
            rw [sq] at hd
            have hpa : p ∣ a0 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
    have hdisj : Disjoint (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s)))
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Nat.mem_divisorsAntidiagonal, Prod.exists] at hx1 hx2
      rcases hx1 with ⟨a1, b1, ⟨hab1, _⟩, rfl⟩
      rcases hx2 with ⟨a2, b2, ⟨_, _⟩, heq⟩
      have ha : a2 * p = a1 := congrArg Prod.fst heq
      exact hm0_ndvd (dvd_trans ⟨a2, by linarith⟩ ⟨b1, hab1.symm⟩)
    rw [hpart, Finset.sum_union hdisj]
    have hinj1 : Set.InjOn (fun y : ℕ × ℕ => (y.1, y.2 * p ^ s)) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s) h2)
    have hinj2 : Set.InjOn (fun y : ℕ × ℕ => (y.1 * p, y.2 * p ^ (s - 1))) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos h1) (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h2)
    rw [Finset.sum_image hinj1, Finset.sum_image hinj2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hy
    have hcop_y : Nat.Coprime y.1 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd ⟨y.2, hy.1.symm⟩)
    have hmu : (μ (y.1 * p) : ℤ) = -(μ y.1 : ℤ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_y,
        ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [hmu]; ring
  rw [hsum_eq]
  split_ifs with hp2
  · subst hp2
    exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_right (d4_supercong_two hs1) _
  · exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_right (d4_supercong_odd hp hp2 hs1) _

private lemma S_mob_dvd_self (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ∣ S_mob k := by
  by_cases h0 : S_mob k = 0
  · rw [h0]; exact dvd_zero _
  have habs : k ∣ (S_mob k).natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (Int.natAbs_ne_zero.mpr h0)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hd := S_mob_dvd_prime_pow hp hk
      have hd1 : ((p : ℤ) ^ padicValNat p k) ∣ S_mob k := by
        split_ifs at hd
        · exact hd
        · exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : padicValNat p k ≤ 2 * padicValNat p k)) hd
      have hd_nat : p ^ padicValNat p k ∣ (S_mob k).natAbs := by
        rwa [← Int.natCast_dvd, Int.natCast_pow]
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.natCast_dvd.mpr habs

private def b (k : ℕ) : ℤ := S_mob k / (k : ℤ)

private lemma mul_b_eq_S_mob (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) * b k = S_mob k :=
  Int.mul_ediv_cancel' (S_mob_dvd_self k hk)

private lemma sum_divisors_mul_b (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (d : ℤ) * b d = (d4 m : ℤ) := by
  have h1 : ∀ n > 0, ∑ d ∈ n.divisors, S_mob d = (d4 n : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mpr (fun n _ => rfl)
  rw [← h1 m (by omega)]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact mul_b_eq_S_mob d (Nat.pos_of_mem_divisors hd)

private lemma prime_pow_dvd_b {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ((p : ℤ) ^ padicValNat p k) ∣ b k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  have hd := S_mob_dvd_prime_pow hp hk
  rw [if_neg hp2] at hd
  rw [← mul_b_eq_S_mob k hk] at hd
  have hk_eq : (k : ℤ) = (p : ℤ) ^ s * ((k / p ^ s : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  rw [hk_eq, two_mul, pow_add, mul_assoc] at hd
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hd
  have hcop_nat : Nat.Coprime (p ^ s) (k / p ^ s) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left s
    intro hdiv
    have h1 : p ^ (s + 1) ∣ k := by
      have hk' : k = p ^ s * (k / p ^ s) := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      rw [pow_succ, hk']; exact Nat.mul_dvd_mul_left (p ^ s) hdiv
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp h1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ s) ((k / p ^ s : ℕ) : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hd2

-- ============================================================
-- Step 4: Euler product representation of `E` and `a E N`
-- ============================================================

private noncomputable def negBinomSeries (c : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then ((Ring.choose (c + ((m / k : ℕ) : ℤ) - 1) (m / k) : ℤ) : ℚ) else 0

private lemma negBinomSeries_constantCoeff (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (negBinomSeries c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negBinomSeries, PowerSeries.coeff_mk]
  simp

private lemma hockey_stick_ring_choose (c : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, Ring.choose (c + (t : ℤ) - 1) t = Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := Ring.choose_succ_succ (c + (m : ℤ) - 1) (m - 1)
      rw [show m - 1 + 1 = m by omega] at h1
      have h2 : c + (m : ℤ) - 1 + 1 = c + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h2] at h1
      rw [show m + 1 - 1 = m by omega]
      linarith

private lemma negBinomSeries_logDeriv (c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k) =
      negBinomSeries c k * PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  have hcast_n : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    show n - 1 + 1 = n by omega, hcast_n, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hn0; exact hn0 rfl
    rw [Nat.mul_div_cancel_left m (by omega : 0 < k)]
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
          (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
              ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
          (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
        (((k : ℤ) * c : ℤ) : ℚ) * ∑ t ∈ Finset.range m, ((Ring.choose (c + (t : ℤ) - 1) t : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      have hfilter : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k * m)).filter (fun p => p.2 > 0 ∧ k ∣ p.2),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hfilter]
      refine Finset.sum_bij (fun p _ => p.1 / k) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        rcases hp.2.2 with ⟨j, hj⟩
        have hp1 : p.1 = k * (m - j) := by
          have : k * j ≤ k * m := by omega
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hp1, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; omega
        omega
      · intro a ha b hb hab
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have hka : k ∣ a.1 := (Nat.dvd_add_left ha.2.2).mp (ha.1.symm ▸ dvd_mul_right k m)
        have hkb : k ∣ b.1 := (Nat.dvd_add_left hb.2.2).mp (hb.1.symm ▸ dvd_mul_right k m)
        have h1 : a.1 = b.1 := by
          rw [← Nat.mul_div_cancel' hka, ← Nat.mul_div_cancel' hkb, hab]
        exact Prod.ext h1 (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(k * t, k * (m - t)), ?_, Nat.mul_div_cancel_left t (by omega : 0 < k)⟩
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, Nat.add_sub_of_le (by omega)],
          ⟨Nat.mul_pos (by omega) (by omega), dvd_mul_right k (m - t)⟩⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hkp1 : k ∣ p.1 := (Nat.dvd_add_left hp.2.2).mp (hp.1.symm ▸ dvd_mul_right k m)
        simp only [PowerSeries.coeff_mk, if_pos hkp1, if_pos hp.2, mul_comm]
    rw [hsum, ← Int.cast_sum, hockey_stick_ring_choose c m hm1]
    have hmul_z : (m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m =
        c * Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
      have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod c m
      have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
      rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring] at hb
      have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
        have : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hm1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ Finset.range m, (c + (t : ℤ))) =
          c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm c]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by push_cast; ring
      calc ((m - 1).factorial : ℤ) * ((m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m)
          = (m.factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ Finset.range m, (c + (t : ℤ)) := ha
        _ = c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := hprod
        _ = c * (((m - 1).factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
        _ = ((m - 1).factorial : ℤ) * (c * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by ring
    have hmul_q : (m : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) m : ℤ) : ℚ) =
        (c : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) (m - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℚ) * hmul_q
  · rw [if_neg hkn, zero_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [PowerSeries.coeff_mk]
    split_ifs with h1 h2
    · exact absurd (hp.symm ▸ dvd_add h1 h2.2) hkn
    · simp
    · simp
    · simp

private lemma logDeriv_unique_up_to {E₁ E₂ G₁ G₂ : PowerSeries ℚ} (N : ℕ)
    (hc1 : PowerSeries.constantCoeff E₁ = 1) (hc2 : PowerSeries.constantCoeff E₂ = 1)
    (hD1 : PowerSeries.X * PowerSeries.derivative ℚ E₁ = E₁ * G₁)
    (hD2 : PowerSeries.X * PowerSeries.derivative ℚ E₂ = E₂ * G₂)
    (hG0 : PowerSeries.constantCoeff G₁ = 0)
    (hGeq : ∀ m ≤ N, PowerSeries.coeff m G₁ = PowerSeries.coeff m G₂) :
    ∀ m ≤ N, PowerSeries.coeff m E₁ = PowerSeries.coeff m E₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc1, hc2]
    · have h1 := congrArg (PowerSeries.coeff m) hD1
      have h2 := congrArg (PowerSeries.coeff m) hD2
      have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega, hm_cast, PowerSeries.coeff_mul] at h1 h2
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      apply mul_right_cancel₀ hm_ne
      rw [h1, h2]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases hq2 : q.2 = 0
      · have hG1z : PowerSeries.coeff 0 G₁ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        have hG2z : PowerSeries.coeff 0 G₂ = 0 := by rw [← hGeq 0 (by omega), hG1z]
        rw [hq2, hG1z, hG2z, mul_zero, mul_zero]
      · rw [ih q.1 (by omega) (by omega), hGeq q.2 (by omega)]

private lemma negBinomSeries_pow (c : ℤ) (k N : ℕ) (hk : 1 ≤ k) :
    negBinomSeries c k ^ N = negBinomSeries ((N : ℤ) * c) k := by
  ext m
  have hD1 : PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k ^ N) =
      negBinomSeries c k ^ N *
        PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * ((N : ℤ) * c) : ℤ) : ℚ) else 0) := by
    by_cases hN : N = 0
    · subst hN
      simp only [pow_zero, mul_zero, one_mul, Nat.cast_zero, zero_mul, Int.cast_zero, ite_self]
      ext j; simp
    · rw [PowerSeries.derivative_pow]
      have h1 := negBinomSeries_logDeriv c k hk
      have hrew : PowerSeries.X * ((N : PowerSeries ℚ) * negBinomSeries c k ^ (N - 1) *
            PowerSeries.derivative ℚ (negBinomSeries c k)) =
          PowerSeries.C (N : ℚ) * (negBinomSeries c k ^ (N - 1) *
            (PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k))) := by
        rw [← map_natCast PowerSeries.C N]; ring
      rw [hrew, h1]
      have hpow : negBinomSeries c k ^ (N - 1) * negBinomSeries c k = negBinomSeries c k ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hsc : PowerSeries.C (N : ℚ) *
            PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * c : ℤ) : ℚ) else 0) =
          PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * ((N : ℤ) * c) : ℤ) : ℚ) else 0) := by
        ext j
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        split_ifs <;> push_cast <;> ring
      rw [← hsc]
      calc PowerSeries.C (N : ℚ) * (negBinomSeries c k ^ (N - 1) *
              (negBinomSeries c k * PowerSeries.mk fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * c : ℤ) : ℚ) else 0))
          = (negBinomSeries c k ^ (N - 1) * negBinomSeries c k) *
              (PowerSeries.C (N : ℚ) * PowerSeries.mk fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by ring
        _ = _ := by rw [hpow]
  have hD2 := negBinomSeries_logDeriv ((N : ℤ) * c) k hk
  refine logDeriv_unique_up_to m ?_ ?_ hD1 hD2 ?_ (fun _ _ => rfl) m le_rfl
  · rw [map_pow, negBinomSeries_constantCoeff, one_pow]
  · exact negBinomSeries_constantCoeff _ _
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hrew : PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a)) =
        (PowerSeries.X * PowerSeries.derivative ℚ (f a)) * (∏ i ∈ s, f i) +
        f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) := by ring
    rw [hrew, h1, h2]; ring


-- ============================================================
-- Step 5: zpowS, integer coefficients, partition sum & supercongruence
-- ============================================================

private noncomputable def zpowS (G : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then G ^ e.toNat else (G⁻¹) ^ (-e).toNat

private lemma zpowS_constantCoeff {G : PowerSeries ℚ} (hc : constantCoeff G = 1) (e : ℤ) :
    constantCoeff (zpowS G e) = 1 := by
  simp only [zpowS]
  split_ifs
  · rw [map_pow, hc, one_pow]
  · rw [map_pow, PowerSeries.constantCoeff_inv, hc, inv_one, one_pow]

private lemma deriv_inv_eq {G : PowerSeries ℚ} (hc : constantCoeff G = 1) :
    derivative ℚ (G⁻¹) = -(G⁻¹ ^ 2 * derivative ℚ G) := by
  have hne : constantCoeff G ≠ 0 := by rw [hc]; exact one_ne_zero
  have hmul : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hne
  have hd : derivative ℚ (G * G⁻¹) = 0 := by rw [hmul, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz] at hd
  have h1 : G * derivative ℚ G⁻¹ = -(G⁻¹ * derivative ℚ G) := by
    simp only [smul_eq_mul] at hd
    linear_combination hd
  have h2 := congrArg (fun x => G⁻¹ * x) h1
  rw [← mul_assoc, PowerSeries.inv_mul_cancel G hne, one_mul] at h2
  rw [h2]; ring

private lemma zpowS_logDeriv {A L : PowerSeries ℚ} (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * L) (e : ℤ) :
    X * derivative ℚ (zpowS A e) =
      zpowS A e * (C (e : ℚ) * L) := by
  have hne : constantCoeff A ≠ 0 := by rw [hc]; exact one_ne_zero
  have hinv_D : X * derivative ℚ (A⁻¹) = -(A⁻¹ * L) := by
    rw [deriv_inv_eq hc]
    calc X * -(A⁻¹ ^ 2 * derivative ℚ A)
        = -(A⁻¹ ^ 2 * (X * derivative ℚ A)) := by ring
      _ = -(A⁻¹ ^ 2 * (A * L)) := by rw [hD]
      _ = -(A⁻¹ * (A⁻¹ * A) * L) := by ring
      _ = -(A⁻¹ * 1 * L) := by rw [PowerSeries.inv_mul_cancel A hne]
      _ = -(A⁻¹ * L) := by ring
  have hpow_D : ∀ (G M : PowerSeries ℚ) (k : ℕ), X * derivative ℚ G = G * M →
      X * derivative ℚ (G ^ k) = G ^ k * (C (k : ℚ) * M) := by
    intro G M k hG
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz]
      simp only [smul_eq_mul]
      calc X * (G ^ k * derivative ℚ G + G * derivative ℚ (G ^ k))
          = G ^ k * (X * derivative ℚ G) + G * (X * derivative ℚ (G ^ k)) := by ring
        _ = G ^ k * (G * M) + G * (G ^ k * (C (k : ℚ) * M)) := by rw [hG, ih]
        _ = G ^ k * G * ((1 + C (k : ℚ)) * M) := by ring
        _ = G ^ k * G * (C ((k + 1 : ℕ) : ℚ) * M) := by
            rw [Nat.cast_add, Nat.cast_one, map_add, map_one, add_comm]
  simp only [zpowS]
  split_ifs with he
  · have hcast : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
      exact_mod_cast this
    rw [hpow_D A L e.toNat hD, hcast]
  · have hcast : -(((-e).toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : ((-e).toNat : ℤ) = -e := Int.toNat_of_nonneg (by omega)
      have hq : (((-e).toNat : ℕ) : ℚ) = -(e : ℚ) := by exact_mod_cast this
      linarith
    have hDinv : X * derivative ℚ (A⁻¹) = A⁻¹ * (-L) := by rw [hinv_D]; ring
    rw [hpow_D (A⁻¹) (-L) (-e).toNat hDinv]
    have hC : C (((-e).toNat : ℕ) : ℚ) * (-L) = C (e : ℚ) * L := by
      rw [← hcast, map_neg]; ring
    rw [hC]

private def partSum (c : ℤ) (N : ℕ) : ℤ :=
  ∑ l ∈ Finset.finsuppAntidiag (Finset.Icc 1 N) N,
    ∏ k ∈ Finset.Icc 1 N,
      if k ∣ l k then Ring.choose (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0

private lemma zpowS_eq_partition_sum {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ))
    (c : ℤ) (N : ℕ) :
    coeff N (zpowS A (c * (N : ℤ))) = (partSum c N : ℚ) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ)
  let Q : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, negBinomSeries (c * (N : ℤ) * b k) k
  have hQ_c : constantCoeff Q = 1 := by
    simp only [Q, map_prod]
    exact Finset.prod_eq_one fun k _ => negBinomSeries_constantCoeff _ _
  let GQ : PowerSeries ℚ :=
    ∑ k ∈ Finset.Icc 1 N,
      PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) else 0)
  have hQ_D : X * derivative ℚ Q = Q * GQ :=
    derivative_finset_prod (Finset.Icc 1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (c * (N : ℤ) * b k) k (Finset.mem_Icc.mp hk).1
  have hG_match : ∀ m ≤ N, coeff m (C ((c * (N : ℤ) : ℤ) : ℚ) * L) = coeff m GQ := by
    intro m hm
    simp only [L, GQ, coeff_C_mul, map_sum, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      have hdiv_sub : m.divisors ⊆ Finset.Icc 1 N := fun d hd => by
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors hd, le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hm⟩
      have hsum_eq : (∑ k ∈ Finset.Icc 1 N,
            if m > 0 ∧ k ∣ m then (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) else 0) =
          ∑ k ∈ m.divisors, (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) := by
        rw [← Finset.sum_subset hdiv_sub]
        · refine Finset.sum_congr rfl fun k hk => by rw [if_pos ⟨by omega, Nat.dvd_of_mem_divisors hk⟩]
        · intro k _ hk_not
          rw [if_neg]
          intro ⟨_, hdiv⟩
          exact hk_not (Nat.mem_divisors.mpr ⟨hdiv, hm0⟩)
      rw [hsum_eq]
      have hsum_z := sum_divisors_mul_b m (by omega)
      have hsum_q : (∑ d ∈ m.divisors, ((d : ℚ) * (b d : ℚ))) = (d4 m : ℚ) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hsum_z
        simpa [Int.cast_sum, Int.cast_mul] using this
      rw [← hsum_q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  have hcoeff_eq := logDeriv_unique_up_to N
    (zpowS_constantCoeff hc (c * (N : ℤ))) hQ_c
    (zpowS_logDeriv hc hD (c * (N : ℤ))) hQ_D
    (by simp) hG_match N (le_refl N)
  rw [hcoeff_eq]
  simp only [Q, partSum, PowerSeries.coeff_prod, Int.cast_sum, Int.cast_prod]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma A_eq_euler_up_to {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ))
    (N : ℕ) :
    ∀ m ≤ N, coeff m A = coeff m (∏ k ∈ Finset.Icc 1 N, negBinomSeries (b k) k) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ)
  let Q : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, negBinomSeries (b k) k
  have hQ_c : constantCoeff Q = 1 := by
    simp only [Q, map_prod]
    exact Finset.prod_eq_one fun k _ => negBinomSeries_constantCoeff _ _
  let GQ : PowerSeries ℚ :=
    ∑ k ∈ Finset.Icc 1 N,
      PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * b k : ℤ) : ℚ) else 0)
  have hQ_D : X * derivative ℚ Q = Q * GQ :=
    derivative_finset_prod (Finset.Icc 1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (b k) k (Finset.mem_Icc.mp hk).1
  have hG_match : ∀ m ≤ N, coeff m L = coeff m GQ := by
    intro m hm
    simp only [L, GQ, map_sum, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      have hdiv_sub : m.divisors ⊆ Finset.Icc 1 N := fun d hd => by
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors hd, le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hm⟩
      have hsum_eq : (∑ k ∈ Finset.Icc 1 N,
            if m > 0 ∧ k ∣ m then (((k : ℤ) * b k : ℤ) : ℚ) else 0) =
          ∑ k ∈ m.divisors, (((k : ℤ) * b k : ℤ) : ℚ) := by
        rw [← Finset.sum_subset hdiv_sub]
        · refine Finset.sum_congr rfl fun k hk => by rw [if_pos ⟨by omega, Nat.dvd_of_mem_divisors hk⟩]
        · intro k _ hk_not
          rw [if_neg]
          intro ⟨_, hdiv⟩
          exact hk_not (Nat.mem_divisors.mpr ⟨hdiv, hm0⟩)
      rw [hsum_eq, ← Int.cast_sum, sum_divisors_mul_b m (by omega)]
      simp
  exact logDeriv_unique_up_to N hc hQ_c hD hQ_D (by simp) hG_match

private lemma A_coeff_int {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ))
    (N : ℕ) : ∃ z : ℤ, coeff N A = (z : ℚ) := by
  rw [A_eq_euler_up_to hc hD N N (le_refl N), PowerSeries.coeff_prod]
  refine ⟨∑ l ∈ Finset.finsuppAntidiag (Finset.Icc 1 N) N,
      ∏ k ∈ Finset.Icc 1 N,
        if k ∣ l k then Ring.choose (b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0, ?_⟩
  simp only [Int.cast_sum, Int.cast_prod]
  refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma ring_choose_div_pdiv {p a : ℕ} {c : ℤ} (hp : p.Prime)
    (hc : ((p : ℤ) ^ a) ∣ c) (m : ℕ) (hm : 1 ≤ m) :
    ((p : ℤ) ^ (a - padicValNat p m)) ∣ Ring.choose (c + (m : ℤ) - 1) m := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p m
  by_cases hva : a ≤ v
  · rw [show a - v = 0 by omega, pow_zero]; exact one_dvd _
  have hmul_z : (m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m =
      c * Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
    have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_left_cancel₀ hf0
    have ha := ring_choose_add_sub_one_eq_prod c m
    have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
    rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
      rw [Nat.cast_sub hm, Nat.cast_one]; ring] at hb
    have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
      have : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hm]
      exact_mod_cast this.trans (mul_comm _ _)
    have hprod : (∏ t ∈ Finset.range m, (c + (t : ℤ))) =
        c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, mul_comm c]
      congr 1
      refine Finset.prod_congr rfl fun t _ => by push_cast; ring
    calc ((m - 1).factorial : ℤ) * ((m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m)
        = (m.factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
      _ = ∏ t ∈ Finset.range m, (c + (t : ℤ)) := ha
      _ = c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := hprod
      _ = c * (((m - 1).factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
      _ = ((m - 1).factorial : ℤ) * (c * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by ring
  have hd : ((p : ℤ) ^ a) ∣ (m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m := by
    rw [hmul_z]; exact dvd_mul_of_dvd_left hc _
  have hm_eq : (m : ℤ) = (p : ℤ) ^ v * ((m / p ^ v : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hd' : ((p : ℤ) ^ v * (p : ℤ) ^ (a - v)) ∣
      ((p : ℤ) ^ v * ((m / p ^ v : ℕ) : ℤ)) * Ring.choose (c + (m : ℤ) - 1) m := by
    rw [← pow_add, Nat.add_sub_of_le (by omega), ← hm_eq]; exact hd
  rw [mul_assoc] at hd'
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hd'
  have hcop_nat : Nat.Coprime (p ^ (a - v)) (m / p ^ v) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
    intro hdiv
    have h1 : p ^ (v + 1) ∣ m := by
      have hm' : m = p ^ v * (m / p ^ v) := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      rw [pow_succ, hm']; exact Nat.mul_dvd_mul_left (p ^ v) hdiv
    have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp h1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ (a - v)) ((m / p ^ v : ℕ) : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hd2

private lemma partition_sum_supercong (c : ℤ) {p n r v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hn : 0 < n) (hr : 0 < r) (hcv : ((p : ℤ) ^ v) ∣ c) :
    ((p : ℤ) ^ (2 * r + v)) ∣ (partSum c (n * p ^ r) - partSum c (n * p ^ (r - 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hN_eq : N = p * M := by
    simp only [N, M]
    rw [mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have hM_le : M ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_left M hp.pos
  let S_N := Finset.finsuppAntidiag (Finset.Icc 1 N) N
  let S_M := Finset.finsuppAntidiag (Finset.Icc 1 M) M
  let termN : (ℕ →₀ ℕ) → ℤ := fun l =>
    ∏ k ∈ Finset.Icc 1 N, if k ∣ l k then Ring.choose (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0
  let termM : (ℕ →₀ ℕ) → ℤ := fun l =>
    ∏ k ∈ Finset.Icc 1 M, if k ∣ l k then Ring.choose (c * (M : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0
  change ((p : ℤ) ^ (2 * r + v)) ∣ ((∑ l ∈ S_N, termN l) - ∑ l ∈ S_M, termM l)
  let Q : (ℕ →₀ ℕ) → Prop := fun l => ∀ k ∈ Finset.Icc 1 N, (p * k) ∣ l k
  have : DecidablePred Q := fun _ => Finset.decidableDforallFinset
  have hsplitN : S_N = S_N.filter Q ∪ S_N.filter (fun l => ¬ Q l) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisjN : Disjoint (S_N.filter Q) (S_N.filter (fun l => ¬ Q l)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplitN, Finset.sum_union hdisjN]
  let Q_M : (ℕ →₀ ℕ) → Prop := fun l' => ∀ k ∈ Finset.Icc 1 M, k ∣ l' k
  have : DecidablePred Q_M := fun _ => Finset.decidableDforallFinset
  let S_M_div := S_M.filter Q_M
  have hM_eq : (∑ l' ∈ S_M, termM l') = ∑ l' ∈ S_M_div, termM l' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l' _ => ?_
    split_ifs with h
    · rfl
    · simp only [not_forall] at h
      rcases h with ⟨k, hk, hnd⟩
      exact Finset.prod_eq_zero hk (if_neg hnd)
  rw [hM_eq, add_sub_right_comm]
  refine dvd_add ?_ ?_
  · have hbij : (∑ l ∈ S_N.filter Q, termN l) = ∑ l' ∈ S_M_div, termN (p • l') := by
      refine (Finset.sum_bij (fun l' _ => p • l') ?_ ?_ ?_ ?_).symm
      · intro l' hl'
        rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl'
        rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hM_le
          have hsupp : (p • l').support ⊆ Finset.Icc 1 M :=
            subset_trans Finsupp.support_smul hl'.1.2
          have hsum_smul : (Finset.Icc 1 N).sum (⇑(p • l')) = (Finset.Icc 1 M).sum (⇑(p • l')) := by
            refine (Finset.sum_subset hsub ?_).symm
            intro k _ hkM
            by_contra hne
            exact hkM (hsupp (Finsupp.mem_support_iff.mpr hne))
          rw [hsum_smul]
          have hpull : (Finset.Icc 1 M).sum (⇑(p • l')) = p * (Finset.Icc 1 M).sum ⇑l' := by
            rw [Finset.mul_sum]; rfl
          rw [hpull, hl'.1.1, ← hN_eq]
        · exact subset_trans Finsupp.support_smul (subset_trans hl'.1.2 (Finset.Icc_subset_Icc_right hM_le))
        · intro k hk
          by_cases hkM : k ∈ Finset.Icc 1 M
          · exact Nat.mul_dvd_mul_left p (hl'.2 k hkM)
          · have h0 : l' k = 0 := by
              by_contra hne; exact hkM (hl'.1.2 (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
      · intro a _ b _ hab
        ext k
        have hk : (p • a) k = (p • b) k := congrArg (fun f : ℕ →₀ ℕ => f k) hab
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
        exact Nat.eq_of_mul_eq_mul_left hp.pos hk
      · intro l hl
        rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
        let l' : ℕ →₀ ℕ := l.mapRange (fun x => x / p) (Nat.zero_div p)
        have hpl : p • l' = l := by
          ext k
          simp only [l', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
          by_cases hk : k ∈ Finset.Icc 1 N
          · exact Nat.mul_div_cancel' (dvd_trans (dvd_mul_right p k) (hl.2 k hk))
          · have h0 : l k = 0 := by
              by_contra hne; exact hk (hl.1.2 (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
        refine ⟨l', ?_, hpl⟩
        rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
        have hsuppM : l'.support ⊆ Finset.Icc 1 M := by
          intro k hk
          have hk_ne : l' k ≠ 0 := Finsupp.mem_support_iff.mp hk
          have hlk_ne : l k ≠ 0 := by
            intro h0; apply hk_ne; simp [l', h0]
          have hkN : k ∈ Finset.Icc 1 N := hl.1.2 (Finsupp.mem_support_iff.mpr hlk_ne)
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkN).1
          have hpk_le : p * k ≤ l k := Nat.le_of_dvd (Nat.pos_of_ne_zero hlk_ne) (hl.2 k hkN)
          have hlk_le : l k ≤ N := by
            have := Finset.single_le_sum (f := fun j => l j) (fun _ _ => Nat.zero_le _) hkN
            exact le_trans this (le_of_eq hl.1.1)
          have hkM : k ≤ M := by
            have : p * k ≤ p * M := by rw [← hN_eq]; exact le_trans hpk_le hlk_le
            exact Nat.le_of_mul_le_mul_left this hp.pos
          exact Finset.mem_Icc.mpr ⟨hk1, hkM⟩
        refine ⟨⟨?_, hsuppM⟩, ?_⟩
        · apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [← hN_eq, ← hl.1.1]
          have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hM_le
          have hsum_eq : (Finset.Icc 1 N).sum ⇑l = (Finset.Icc 1 M).sum (⇑(p • l')) := by
            rw [← hpl]
            refine (Finset.sum_subset hsub ?_).symm
            intro k _ hkM
            have h0 : l' k = 0 := by
              by_contra hne; exact hkM (hsuppM (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
          rw [hsum_eq, Finset.mul_sum]; rfl
        · intro k hk
          have hkN : k ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hM_le hk
          rcases hl.2 k hkN with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          simp only [l', Finsupp.mapRange_apply, hq]
          rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l' hl' => ?_
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl'
    have hprodN : termN (p • l') =
        ∏ k ∈ Finset.Icc 1 M,
          Ring.choose (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) := by
      simp only [termN]
      have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hM_le
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hdk : k ∣ l' k := hl'.2 k hk
        have hdk' : k ∣ (p • l') k := by
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact dvd_mul_of_dvd_right hdk p
        rw [if_pos hdk']
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.mul_div_assoc p hdk]
      · intro k _ hkM
        have h0 : l' k = 0 := by
          by_contra hne; exact hkM (hl'.1.2 (Finsupp.mem_support_iff.mpr hne))
        simp [h0]
    have hprodM : termM l' =
        ∏ k ∈ Finset.Icc 1 M,
          Ring.choose (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k) := by
      simp only [termM]
      refine Finset.prod_congr rfl fun k hk => by rw [if_pos (hl'.2 k hk)]
    rw [hprodN, hprodM]
    have hmod_all : ∀ k ∈ Finset.Icc 1 M,
        ((p : ℤ) ^ (2 * r + v)) ∣
          (Ring.choose (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) -
           Ring.choose (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show c * (N : ℤ) * b k = (p : ℤ) * (c * (M : ℤ) * b k) by rw [hN_eq]; push_cast; ring]
      have hX : ((p : ℤ) ^ (v + (r - 1))) ∣ (c * (M : ℤ) * b k) := by
        rw [pow_add]
        exact dvd_mul_of_dvd_left (mul_dvd_mul hcv (by exact_mod_cast (dvd_mul_left (p ^ (r - 1)) n))) _
      have h1 := ring_choose_mul_p_sub_dvd hp hX (l' k / k)
      rw [if_neg hp2] at h1
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * r + v ≤ 2 + 2 * (v + (r - 1)))) h1
    rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_prod, Int.cast_prod]
    have hprod_eq : (∏ k ∈ Finset.Icc 1 M,
          ((Ring.choose (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) : ℤ) : ZMod (p ^ (2 * r + v)))) =
        ∏ k ∈ Finset.Icc 1 M,
          ((Ring.choose (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k) : ℤ) : ZMod (p ^ (2 * r + v))) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have h0 : (((Ring.choose (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) -
          Ring.choose (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k)) : ℤ) : ZMod (p ^ (2 * r + v))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (2 * r + v))).mpr (by rw [Int.natCast_pow]; exact hmod_all k hk)
      rw [Int.cast_sub] at h0
      exact sub_eq_zero.mp h0
    rw [hprod_eq, sub_self]
  · refine Finset.dvd_sum fun l hl => ?_
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    by_cases hall_div : ∀ k ∈ Finset.Icc 1 N, k ∣ l k
    · simp only [Q, not_forall] at hl
      rcases hl.2 with ⟨kstar, hkstar, hnpk⟩
      have hk_div : kstar ∣ l kstar := hall_div kstar hkstar
      set mstar := l kstar / kstar
      have hmstar_eq : l kstar = kstar * mstar := (Nat.mul_div_cancel' hk_div).symm
      have hnp_mstar : ¬ p ∣ mstar := by
        intro hd; apply hnpk
        rw [hmstar_eq, mul_comm p kstar]
        exact Nat.mul_dvd_mul_left kstar hd
      have hmstar_pos : 1 ≤ mstar := by
        by_cases hm0 : mstar = 0
        · exact absurd (hm0 ▸ dvd_zero p) hnp_mstar
        · exact Nat.pos_of_ne_zero hm0
      have hvmstar : padicValNat p mstar = 0 := padicValNat.eq_zero_of_not_dvd hnp_mstar
      have hNb : ∀ k ∈ Finset.Icc 1 N, ((p : ℤ) ^ (v + r + padicValNat p k)) ∣ (c * (N : ℤ) * b k) := by
        intro k hk
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul hcv (by exact_mod_cast (dvd_mul_left (p ^ r) n)))
          (prime_pow_dvd_b hp hp2 (Finset.mem_Icc.mp hk).1)
      have hfac_star : ((p : ℤ) ^ (v + r + padicValNat p kstar)) ∣
          (if kstar ∣ l kstar then Ring.choose (c * (N : ℤ) * b kstar + ((mstar : ℕ) : ℤ) - 1) mstar else 0) := by
        rw [if_pos hk_div]
        simpa [hvmstar] using ring_choose_div_pdiv hp (hNb kstar hkstar) mstar hmstar_pos
      by_cases hvk : r ≤ padicValNat p kstar
      · have hd1 : ((p : ℤ) ^ (2 * r + v)) ∣
            (if kstar ∣ l kstar then Ring.choose (c * (N : ℤ) * b kstar + ((l kstar / kstar : ℕ) : ℤ) - 1) (l kstar / kstar) else 0) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hfac_star
        rw [show termN l = (if kstar ∣ l kstar then Ring.choose (c * (N : ℤ) * b kstar + ((l kstar / kstar : ℕ) : ℤ) - 1) (l kstar / kstar) else 0) *
            ∏ k ∈ (Finset.Icc 1 N).erase kstar,
              if k ∣ l k then Ring.choose (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0 from
          (Finset.mul_prod_erase _ _ hkstar).symm]
        exact dvd_mul_of_dvd_left hd1 _
      · set vk := padicValNat p kstar
        have hnot_star : ¬ p ^ (vk + 1) ∣ l kstar := by
          intro hd
          rw [hmstar_eq] at hd
          have hcop : Nat.Coprime (p ^ (vk + 1)) mstar := (hp.coprime_iff_not_dvd.mpr hnp_mstar).pow_left _
          have hdk := hcop.dvd_of_dvd_mul_right hd
          have hk0 : kstar ≠ 0 := by have := (Finset.mem_Icc.mp hkstar).1; omega
          have := (padicValNat_dvd_iff_le hk0).mp hdk
          omega
        have hex_other : ∃ k' ∈ (Finset.Icc 1 N).erase kstar, ¬ p ^ (vk + 1) ∣ l k' := by
          by_contra hall
          push Not at hall
          have hsum_eq : ∑ k ∈ Finset.Icc 1 N, l k = N := hl.1.1
          have hN_dvd : p ^ (vk + 1) ∣ N :=
            dvd_trans (pow_dvd_pow p (by omega : vk + 1 ≤ r)) (dvd_mul_left _ _)
          have hrest_dvd : p ^ (vk + 1) ∣ ∑ k ∈ (Finset.Icc 1 N).erase kstar, l k :=
            Finset.dvd_sum hall
          have hsum_split : l kstar + ∑ k ∈ (Finset.Icc 1 N).erase kstar, l k = N := by
            rw [Finset.add_sum_erase _ _ hkstar, hsum_eq]
          exact hnot_star ((Nat.dvd_add_left hrest_dvd).mp (hsum_split.symm ▸ hN_dvd))
        rcases hex_other with ⟨k', hk'er, hnot_k'⟩
        have hk' : k' ∈ Finset.Icc 1 N := Finset.mem_of_mem_erase hk'er
        have hk'_ne : l k' ≠ 0 := fun h0 => hnot_k' (h0 ▸ dvd_zero _)
        have hk'_div : k' ∣ l k' := hall_div k' hk'
        set m' := l k' / k'
        have hm'_eq : l k' = k' * m' := (Nat.mul_div_cancel' hk'_div).symm
        have hm'_pos : 1 ≤ m' := by
          by_cases hm0 : m' = 0
          · rw [hm0, mul_zero] at hm'_eq; exact absurd hm'_eq hk'_ne
          · exact Nat.pos_of_ne_zero hm0
        have hvk'm' : padicValNat p k' + padicValNat p m' ≤ vk := by
          have hk'0 : k' ≠ 0 := by have := (Finset.mem_Icc.mp hk').1; omega
          have hv_lt : padicValNat p (l k') < vk + 1 := by
            by_contra hge
            exact hnot_k' (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
          rw [hm'_eq, padicValNat.mul hk'0 (by omega : m' ≠ 0)] at hv_lt
          omega
        have hfac_k' : ((p : ℤ) ^ (v + r + padicValNat p k' - padicValNat p m')) ∣
            (if k' ∣ l k' then Ring.choose (c * (N : ℤ) * b k' + ((m' : ℕ) : ℤ) - 1) m' else 0) := by
          rw [if_pos hk'_div]
          exact ring_choose_div_pdiv hp (hNb k' hk') m' hm'_pos
        have hprod_split : termN l =
            (if kstar ∣ l kstar then Ring.choose (c * (N : ℤ) * b kstar + ((mstar : ℕ) : ℤ) - 1) mstar else 0) *
            ((if k' ∣ l k' then Ring.choose (c * (N : ℤ) * b k' + ((m' : ℕ) : ℤ) - 1) m' else 0) *
             ∏ k ∈ ((Finset.Icc 1 N).erase kstar).erase k',
               if k ∣ l k then Ring.choose (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0) := by
          simp only [termN, mstar, m']
          rw [← Finset.mul_prod_erase _ _ hkstar, ← Finset.mul_prod_erase _ _ hk'er]
        rw [hprod_split, ← mul_assoc]
        have htwo := mul_dvd_mul hfac_star hfac_k'
        rw [← pow_add] at htwo
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) htwo) _
    · push Not at hall_div
      rcases hall_div with ⟨k, hk, hnd⟩
      have : termN l = 0 := Finset.prod_eq_zero hk (if_neg hnd)
      rw [this]; exact dvd_zero _

-- ============================================================
-- Step 6: Integer coefficients of F and Lagrange inversion
-- ============================================================


-- ============================================================
-- Step 6: Logarithmic derivative of B = A^(1/4) and final proof
-- ============================================================

private lemma A_logDeriv {A : PowerSeries ℚ}
    (hrec : ∀ N : ℕ, (N : ℚ) * coeff N A =
      ∑ k ∈ Finset.range N, OMA.S_oeis_a267219.domb (N - k) * coeff k A) :
    X * derivative ℚ A =
      A * PowerSeries.mk fun k => if k = 0 then 0 else (dombNat k : ℚ) := by
  ext N
  cases N with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
      constantCoeff_mk, ↓reduceIte, mul_zero]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i A * coeff j (PowerSeries.mk fun k => if k = 0 then 0 else (dombNat k : ℚ)))]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, PowerSeries.coeff_mk, ↓reduceIte, mul_zero, add_zero]
    rw [mul_comm, ← Nat.cast_succ, hrec (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), dombNat_cast_eq, mul_comm]

private lemma B_logDeriv {A B : PowerSeries ℚ}
    (hrec : ∀ N : ℕ, (N : ℚ) * coeff N A =
      ∑ k ∈ Finset.range N, OMA.S_oeis_a267219.domb (N - k) * coeff k A)
    (hcB : constantCoeff B = 1) (hB4 : B ^ 4 = A) :
    X * derivative ℚ B =
      B * PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ) := by
  set L_domb : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (dombNat k : ℚ)
  set L_d4 : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ)
  have hL : L_domb = C (4 : ℚ) * L_d4 := by
    ext k
    cases k with
    | zero => simp [L_domb, L_d4]
    | succ m =>
      simp only [L_domb, L_d4, coeff_C_mul, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      have h := four_mul_d4 (m + 1) (by omega)
      have hq : (4 : ℚ) * (d4 (m + 1) : ℚ) = (dombNat (m + 1) : ℚ) := by exact_mod_cast h
      linarith
  have hDA : X * derivative ℚ A = A * L_domb := A_logDeriv hrec
  have hdB4 : derivative ℚ (B ^ 4) = C (4 : ℚ) * B ^ 3 * derivative ℚ B := by
    have hpow : B ^ 4 = B * (B * (B * B)) := by ring
    rw [hpow, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_ofNat]
    ring
  have hEq : (C (4 : ℚ) * B ^ 3) * (X * derivative ℚ B) = (C (4 : ℚ) * B ^ 3) * (B * L_d4) := by
    calc (C (4 : ℚ) * B ^ 3) * (X * derivative ℚ B)
        = X * (C (4 : ℚ) * B ^ 3 * derivative ℚ B) := by ring
      _ = X * derivative ℚ (B ^ 4) := by rw [← hdB4]
      _ = X * derivative ℚ A := by rw [hB4]
      _ = A * L_domb := hDA
      _ = B ^ 4 * (C (4 : ℚ) * L_d4) := by rw [← hB4, hL]
      _ = (C (4 : ℚ) * B ^ 3) * (B * L_d4) := by ring
  have hu : IsUnit (C (4 : ℚ) * B ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_C, map_pow, hcB, one_pow, mul_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact hu.mul_left_cancel hEq

private lemma u_eq_zpowS (B : PowerSeries ℚ) (m : ℤ) (N : ℕ) (hN : 0 < N) :
    OMA.S_oeis_a267219.u B m N = coeff N (zpowS B (m * (N : ℤ))) := by
  unfold OMA.S_oeis_a267219.u zpowS
  have hN0 : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  by_cases hm : 0 ≤ m
  · have hmN : 0 ≤ m * (N : ℤ) := mul_nonneg hm (le_of_lt hN0)
    rw [if_pos hm, if_pos hmN]
    congr 2
    have hcast : ((m.toNat * N : ℕ) : ℤ) = m * (N : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm]
    exact_mod_cast hcast.trans (Int.toNat_of_nonneg hmN).symm
  · have hmN : ¬ 0 ≤ m * (N : ℤ) := by nlinarith
    rw [if_neg hm, if_neg hmN]
    congr 2
    have hneg : -(m * (N : ℤ)) = (-m) * (N : ℤ) := by ring
    rw [hneg]
    have h1 : ((-m) * (N : ℤ)).toNat = (-m).toNat * N := by
      have hpos : 0 ≤ -m := by omega
      have hcast : (((-m).toNat * N : ℕ) : ℤ) = (-m) * (N : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hpos]
      exact_mod_cast (Int.toNat_of_nonneg (mul_nonneg hpos (le_of_lt hN0))).trans hcast.symm
    exact h1.symm

end OMA_A267219

theorem OMA.solution : type_of% @OMA.S_oeis_a267219.main := by
  intro A B _hcA hrecA hcB hB4 m p hp hp5 n r hn hr
  have hp2 : p ≠ 2 := by omega
  have hDB := OMA_A267219.B_logDeriv hrecA hcB hB4
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hNpos : 0 < N := Nat.mul_pos hn (pow_pos hp.pos r)
  have hMpos : 0 < M := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  rw [OMA_A267219.u_eq_zpowS B m N hNpos, OMA_A267219.u_eq_zpowS B m M hMpos]
  rw [OMA_A267219.zpowS_eq_partition_sum hcB hDB m N,
      OMA_A267219.zpowS_eq_partition_sum hcB hDB m M]
  obtain ⟨z, hz⟩ := OMA_A267219.partition_sum_supercong m hp hp2 hn hr (v := 0) (by simp)
  refine ⟨z, ?_⟩
  rw [← Int.cast_sub, hz]
  push_cast
  simp
