import OMAStatements.S_oeis_a352653
import Mathlib

-- Credit: Daniel Whorlow (@draonbioetl)

/-!
# Proof of OEIS A352653 (Peter Bala's general supercongruence conjecture)

We prove that for all nonnegative integers `A, B, C` with `A ≥ 2`, all primes `p ≥ 5`,
and all positive integers `n, r ≥ 1`, letting
`S(A, B, C, n) = ∑_{k=1}^n C(n,k)^A * C(n+k-1,k-1)^B * C(2k,n)^C`,
we have `S(A, B, C, n * p^r) ≡ S(A, B, C, n * p^(r-1)) (mod p^(3r))`.

Proof outline:
1. Split `S(N) - S(M)` (`N = n * p^r`, `M = n * p^(r-1)`) into `S_div` (`p ∣ k`) and `S_ndiv` (`p ∤ k`).
2. For `S_div`, prove Kazandzidis's congruence in elementary form via `PDiv` and harmonic-sum
   bounds (`E1_pdiv_bound`, `sum_USet_inv_sq_blocks`): for prime `p ≥ 5`, `1 ≤ b ≤ a`, `x ≤ y`,
   `p^x ∣ a, b` and `p^y ∣ a ∨ p^y ∣ b ∨ p^y ∣ (a - b)`, we have
   `v_p(C(p*a, p*b) / C(a, b) - 1) ≥ 2*x + y + 3`.
   Applying this to each of the three binomial ratios for every `u ∈ {1, ..., M}` with
   `x = min (padicValNat p u) (r - 1)` and `y = r - 1` yields `v_p ≥ 2*x + r + 2`, and
   multiplying by `C(M, u)^A` (which has `v_p ≥ 2*(r - 1 - x)` since `A ≥ 2`) gives `v_p ≥ 3*r`
   term-by-term.
3. For `S_ndiv`: when `A ≥ 3`, `p^r ∣ C(N, k)` gives `p^(3r) ∣ term N k` term-by-term.
   When `A = 2`, pulling out `N^2` (`p^(2r) ∣ N^2`) reduces each block `k = q*p^r + s`
   (`0 ≤ q < n`, `s ∈ USet p 1 r`) to showing `PDiv p r (∑_s F(k(s)) / k(s)^2)`.
   Using the one-step binomial congruences mod `p^e` (`C(p*M + u, u) ≡ C(M + u/p, u/p)`,
   `C(p*M - 1, u)^2 ≡ C(M - 1, u/p)^2`, `C(v, p*M) ≡ C(v/p, M)`), `F(k(s))` telescopes across
   scales `d = 1, ..., r` into pieces `G(d, t) - G(d+1, t/p)` divisible by `p^(r - d)` that are
   constant on each half-interval `{s ∈ USet p 1 r : 2*s / p^d = t}`. On every such half-interval,
   `∑ 1 / k(s)^2` has `PDiv p d` by pairing `s' ↔ p^d - s'` with `sum_USet_inv_sq`.
-/

namespace OeisA352653Proof

open scoped BigOperators

-- ============================================================
-- Step 1: p-divisibility in ℚ and finite product expansions
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.pow_p (p k : ℕ) : PDiv p k ((p : ℚ) ^ k) :=
  ⟨1, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.p (p : ℕ) : PDiv p 1 (p : ℚ) := by
  simpa using PDiv.pow_p p 1

private lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

private lemma PDiv.natCast_pow_p (p k : ℕ) : PDiv p k (((p ^ k : ℕ) : ℚ)) := by
  simpa [Nat.cast_pow] using PDiv.pow_p p k

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨(m : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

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

private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.mul_zero {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k q₁) (h₂ : PDiv p 0 q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

private lemma PDiv.zero_mul {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p 0 q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) : ∀ n : ℕ, PDiv p (n * k) (q ^ n)
  | 0 => by simpa using PDiv.intCast p 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (h.pow n).mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.prod_zero {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.intCast p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_zero
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.inv_nat_coprime {p d : ℕ} (hd : Nat.Coprime d p) : PDiv p 0 ((d : ℚ)⁻¹) := by
  have h1 : PDiv p 0 ((1 : ℚ) / (d : ℚ)) := (PDiv.intCast p 1).div_nat_coprime hd
  simpa [one_div] using h1

private lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

private lemma PDiv.cancel_p_pow {p k m : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p (k + m) ((p : ℚ) ^ m * q)) : PDiv p k q := by
  rcases h with ⟨a, b, hb, heq⟩
  have hp0 : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨a, b, hb, ?_⟩
  apply mul_left_cancel₀ hp0
  rw [heq, pow_add]
  ring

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

private lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hfg : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have h1 : PDiv p k ((f a - g a) * ∏ i ∈ s, f i) :=
      (hfg a (Finset.mem_insert_self a s)).mul_zero
        (PDiv.prod_zero s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 : PDiv p k (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) :=
      (hg a (Finset.mem_insert_self a s)).zero_mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    exact h1.add hp h2

private lemma prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (PDiv.intCast p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => PDiv.intCast p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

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
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := prod_one_add_sub_one hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma prod_one_add_sub_quad {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (3 * k) ((∏ i ∈ s, (1 + f i)) - 1 - (∑ i ∈ s, f i) -
      ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) / 2) := by
  classical
  have _ := hp3
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (3 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := prod_one_add_sub_linear hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) -
        ((f a + ∑ i ∈ s, f i) ^ 2 - (f a ^ 2 + ∑ i ∈ s, f i ^ 2)) / 2 =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i -
          ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) / 2) +
        f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by ring
    rw [hrew]
    have hmul : PDiv p (3 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i)) := by
      have hm := hfa.mul hlin
      rwa [show k + 2 * k = 3 * k by omega] at hm
    exact hih.add hp hmul

private lemma coprime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma coprime_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma coprime_three_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

private def USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma mem_USet {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma pos_of_mem_USet {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (mem_USet.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma USet_one_eq_Ico {p : ℕ} (_hp : p.Prime) :
    USet p 1 1 = Finset.Ico 1 p := by
  ext t
  simp only [USet, one_mul, pow_one, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨ht, hnd⟩
    refine ⟨?_, ht⟩
    by_contra h0
    have : t = 0 := by omega
    subst this
    exact hnd (dvd_zero p)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega

private lemma sum_USet_split_blocks {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
    (f : ℕ → R) :
    (∑ t ∈ USet p m e, f t) =
      ∑ q ∈ Finset.range m, ∑ s ∈ USet p 1 e, f (q * p ^ e + s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => (t / p ^ e, t % p ^ e)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet] at ht
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul]
    have hpe : 0 < p ^ e := by
      by_contra h0
      have : p ^ e = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), Nat.mod_lt t hpe, ?_⟩
    intro hd
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hdiv : t = p ^ e * (t / p ^ e) + t % p ^ e := (Nat.div_add_mod t (p ^ e)).symm
    exact ht.2 (by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left hpe_dvd _) hd)
  · intro a _ b _ hab
    have h1 : a / p ^ e = b / p ^ e := congrArg Prod.fst hab
    have h2 : a % p ^ e = b % p ^ e := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), h1, h2]
  · intro ⟨q, s⟩ hqs
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at hqs
    refine ⟨q * p ^ e + s, ?_, ?_⟩
    · rw [mem_USet]
      refine ⟨?_, ?_⟩
      · calc q * p ^ e + s < q * p ^ e + p ^ e := by omega
          _ = (q + 1) * p ^ e := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmul : p ∣ q * p ^ e := dvd_mul_of_dvd_right hpe_dvd q
        exact hqs.2.2 ((Nat.dvd_add_right hmul).mp hd)
    · have hpe : 0 < p ^ e := by omega
      ext
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_div hpe, Nat.div_eq_of_lt hqs.2.1, add_zero]
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hqs.2.1]
  · intro t _
    dsimp
    rw [mul_comm (t / p ^ e) (p ^ e), Nat.div_add_mod]

private lemma prod_USet_split_p {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    (∏ t ∈ USet p u 1, f t) =
      ∏ i ∈ Finset.range u, ∏ j ∈ Finset.Ico 1 p, f (p * i + j) := by
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet, pow_one] at ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have hp0 : 0 < p := hp.pos
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp0⟩
    by_contra h0
    have hmod0 : t % p = 0 := by omega
    exact ht.2 (Nat.dvd_of_mod_eq_zero hmod0)
  · intro a _ b _ hab
    have h1 : a / p = b / p := congrArg Prod.fst hab
    have h2 : a % p = b % p := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
  · intro ⟨i, j⟩ hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
    refine ⟨p * i + j, ?_, ?_⟩
    · rw [mem_USet, pow_one]
      refine ⟨?_, ?_⟩
      · calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ u * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hd' : p ∣ j := (Nat.dvd_add_right (dvd_mul_right p i)).mp hd
        have := Nat.le_of_dvd (by omega) hd'
        omega
    · ext
      · dsimp
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
      · dsimp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
  · intro t _
    dsimp
    rw [Nat.div_add_mod]

private lemma sum_USet_inv_pow_odd {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hd : Odd d) :
    PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) := by
  have hpair : (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab
      rw [mem_USet] at ha hb
      omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht
      rw [mem_USet] at ht
      have hsub : m * p ^ e - (m * p ^ e - t) = t := Nat.sub_sub_self (by omega)
      rw [hsub]
  have h2 : (2 : ℚ) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htm := mem_USet.mp ht
  have hcop_t : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
  have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
    intro hsub
    have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
    exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
  have hcop_sub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
  have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d =
      (((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d) /
        (((t ^ d * (m * p ^ e - t) ^ d : ℕ) : ℚ)) := by
    rw [inv_pow, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    field_simp [ht0, hsub0]
  rw [hrew]
  have hdvd_nat : (m * p ^ e : ℤ) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d := by
    have hsum : ((m * p ^ e - t : ℕ) : ℤ) + (t : ℤ) = (m * p ^ e : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
    rw [← hsum]
    exact hd.add_dvd_pow_add_pow _ _
  have hpe_dvd_z : ((p : ℤ) ^ e) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d :=
    dvd_trans ⟨(m : ℤ), by ring⟩ hdvd_nat
  have hnum : PDiv p e ((((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d)) := by
    have := PDiv.intCast_pow_dvd hpe_dvd_z
    simpa using this
  exact hnum.div_nat_coprime ((hcop_t.pow_left d).mul_left (hcop_sub.pow_left d))

private lemma sum_USet_inv_pow_zmod {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (hz : (∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d)) = 0) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ d) := by
  let S := USet p 1 e
  let D : ℕ := ∏ s ∈ S, s ^ d
  have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => coprime_of_not_dvd hp (mem_USet.mp hs).2
  have hcop_D : Nat.Coprime D p := by
    change Nat.Coprime (∏ s ∈ S, s ^ d) p
    exact Nat.Coprime.prod_left fun s hs => (hcop_s s hs).pow_left d
  have hD_pos : ∀ s ∈ S, s ^ d ∣ D := fun s hs => Finset.dvd_prod_of_mem _ hs
  let A : ℕ := ∑ s ∈ S, D / s ^ d
  have hsum_eq : (∑ s ∈ S, ((s : ℚ)⁻¹) ^ d) = (A : ℚ) / (D : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by exact_mod_cast h0
      rw [this] at hcop_D
      exact hp.ne_one (by simpa using hcop_D)
    rw [eq_div_iff hD0, Finset.sum_mul]
    simp only [A, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hmul : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
    have hmulq : ((D / s ^ d : ℕ) : ℚ) * (s : ℚ) ^ d = (D : ℚ) := by exact_mod_cast hmul
    rw [inv_pow, ← hmulq]
    field_simp [hs0]
  rw [hsum_eq]
  have hA_zmod : (A : ZMod (p ^ e)) = 0 := by
    have hbij : (A : ZMod (p ^ e)) =
        (D : ZMod (p ^ e)) *
          ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
      rw [Finset.mul_sum]
      simp only [A, Nat.cast_sum]
      refine Finset.sum_bij (fun s hs =>
          ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hval : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by
          have := congrArg Units.val hab
          simpa [ZMod.coe_unitOfCoprime] using this
        have ha_lt : a < p ^ e := by simpa [S, USet] using (mem_USet.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (mem_USet.mp hb).1
        have hmod : a % p ^ e = b % p ^ e := by
          have := (ZMod.natCast_eq_natCast_iff' a b (p ^ e)).mp hval
          exact this
        rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      · intro u _
        let s : ℕ := (u : ZMod (p ^ e)).val
        have hs_lt : s < p ^ e := ZMod.val_lt _
        have hs_cast : (s : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := ZMod.natCast_zmod_val _
        have hs_cop : Nat.Coprime s (p ^ e) := by
          have h1 : IsUnit (s : ZMod (p ^ e)) := by rw [hs_cast]; exact u.isUnit
          rwa [ZMod.isUnit_iff_coprime] at h1
        have hs_nd : ¬ p ∣ s := by
          intro hd
          have h1 : p ∣ Nat.gcd s (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
          rw [hs_cop.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        refine ⟨s, mem_USet.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
        ext
        simp [ZMod.coe_unitOfCoprime, hs_cast]
      · intro s hs
        set u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)
        have hu_val : (u : ZMod (p ^ e)) = (s : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        have hmul_nat : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
        have hmul_z : ((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d =
            (D : ZMod (p ^ e)) := by
          rw [hu_val]
          have hcast : (((D / s ^ d) * s ^ d : ℕ) : ZMod (p ^ e)) = (D : ZMod (p ^ e)) := by
            rw [hmul_nat]
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        calc ((D / s ^ d : ℕ) : ZMod (p ^ e))
            = ((D / s ^ d : ℕ) : ZMod (p ^ e)) * ((u : ZMod (p ^ e)) ^ d *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
                rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
          _ = (((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d) *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by ring
          _ = (D : ZMod (p ^ e)) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by
                rw [hmul_z]
    rw [hbij, hz, mul_zero]
  have hdvd : p ^ e ∣ A := (ZMod.natCast_eq_zero_iff A (p ^ e)).mp hA_zmod
  exact (PDiv.natCast_pow_dvd hdvd).div_nat_coprime hcop_D

private lemma sum_USet_inv_sq {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply sum_USet_inv_pow_zmod hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (coprime_two_of_ge_five hp hp5).pow_right e
  have hcop3 : Nat.Coprime 3 (p ^ e) := (coprime_three_of_ge_five hp hp5).pow_right e
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let u3 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 3 hcop3
  set S : ZMod (p ^ e) :=
    ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2)
  have hshift : ((u2 : ZMod (p ^ e)) ^ 2) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u2⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by exact mul_left_cancel h)
      (fun u _ => ⟨u2 * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have h4 : (u2 : ZMod (p ^ e)) ^ 2 = (4 : ZMod (p ^ e)) := by
    have : (u2 : ZMod (p ^ e)) = (2 : ZMod (p ^ e)) := by
      simp [u2]
    rw [this]; norm_num
  have h3S : (u3 : ZMod (p ^ e)) * S = 0 := by
    have hu3 : (u3 : ZMod (p ^ e)) = (3 : ZMod (p ^ e)) := by
      simp [u3]
    rw [hu3]
    rw [h4] at hshift
    have : (4 : ZMod (p ^ e)) * S - 1 * S = 0 := by rw [hshift, one_mul, sub_self]
    have h3 : ((4 : ZMod (p ^ e)) - 1) * S = 0 := by linear_combination this
    norm_num at h3
    exact h3
  have := congrArg (fun x => ((u3⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x) h3S
  simpa [← mul_assoc, ← Units.val_mul] using this


private def E1 (p u : ℕ) : ℚ := ∑ t ∈ USet p u 1, (t : ℚ)⁻¹

private def S2 (p e : ℕ) : ℚ := ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2

private lemma sum_USet_inv_sq_blocks {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (2 * e) ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by
  rw [sum_USet_split_blocks p m e he]
  have hm : (m : ℚ) * S2 p e = ∑ q ∈ Finset.range m, S2 p e := by simp
  rw [hm, ← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro q _
  simp only [S2]
  have hodd : PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) :=
    sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
  have hlin : PDiv p (2 * e) (2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    have h2q : PDiv p 0 (2 * (q : ℚ)) := PDiv.of_int_eq (2 * (q : ℤ)) (by push_cast; ring)
    have h1 : PDiv p e (2 * (q : ℚ) * (p : ℚ) ^ e) := h2q.zero_mul (PDiv.pow_p p e)
    simpa [two_mul] using h1.mul hodd
  have hrem : PDiv p (2 * e)
      (((∑ s ∈ USet p 1 e, (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) +
        2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have hnd_qs : ¬ p ∣ (q * p ^ e + s) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact hsm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqs : Nat.Coprime (q * p ^ e + s) p := coprime_of_not_dvd hp hnd_qs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hqs0 : ((q * p ^ e + s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hrew : (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 +
        2 * (q : ℚ) * (p : ℚ) ^ e * ((s : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (2 * e) * ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) /
          (((s ^ 3 * (q * p ^ e + s) ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hqs0]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) :=
      PDiv.of_int_eq ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hcs.pow_left 3).mul_left (hcqs.pow_left 2))
  simpa using hrem.sub hp hlin

private lemma E1_cong_general {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (3 * (v + 1)) (2 * E1 p (m * p ^ v) +
      ((m : ℚ) ^ 2) * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
  let e := v + 1
  have he : 1 ≤ e := by omega
  have hUSet : USet p (m * p ^ v) 1 = USet p m e := by
    simp only [USet, e, pow_succ, pow_zero, one_mul, mul_assoc]
  have hE1 : E1 p (m * p ^ v) = ∑ t ∈ USet p m e, (t : ℚ)⁻¹ := by
    simp only [E1, hUSet]
  rw [hE1]
  have hpair : (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ∑ t ∈ USet p m e, ((m * p ^ e - t : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet] at ha hb; omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : (2 : ℚ) * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ((m : ℚ) * (p : ℚ) ^ e) *
        ∑ t ∈ USet p m e, ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((m * p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (m : ℚ) * (p : ℚ) ^ e := by
      have := Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
      exact_mod_cast this
    field_simp [ht0, hsub0]
    linarith
  have hterm_id : PDiv p (3 * e)
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) := by
    rw [h2E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
      intro hsub
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
    have hcsub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((m * p ^ e - t : ℕ) : ℚ) = (m : ℚ) * (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ m * p ^ e)
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hrew : (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ +
        (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 2 +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (3 * e) * (m : ℚ) ^ 3 / (((t ^ 3 * (m * p ^ e - t) : ℕ) : ℚ)) := by
      push_cast
      field_simp [ht0, hsub0]
      rw [hsub_cast,
          show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    exact ((PDiv.pow_p p (3 * e)).mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 3) (by push_cast; ring))).div_nat_coprime
      ((hct.pow_left 3).mul_left hcsub)
  have hmid : PDiv p (3 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) *
      ∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) := by
    have h1 : PDiv p (2 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (2 * e))
    have h2 : PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) :=
      sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
    have hm := h1.mul h2
    rwa [show 2 * e + e = 3 * e by omega] at hm
  have hsq : PDiv p (3 * e) ((m : ℚ) * (p : ℚ) ^ e *
      ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e)) := by
    have h1 : PDiv p e ((m : ℚ) * (p : ℚ) ^ e) :=
      (PDiv.natCast p m).zero_mul (PDiv.pow_p p e)
    have hm := h1.mul (sum_USet_inv_sq_blocks (m := m) hp hp5 he)
    rwa [show e + 2 * e = 3 * e by omega] at hm
  have hcomb : 2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) + (m : ℚ) ^ 2 * (p : ℚ) ^ e * S2 p e =
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) -
      (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) -
      (m : ℚ) * (p : ℚ) ^ e * ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by ring
  rw [hcomb]
  exact (hterm_id.sub hp hmid).sub hp hsq

private lemma E1_pdiv_bound {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := by
  have h1 := E1_cong_general (p := p) (m := m) (v := v) hp hp5
  have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
  have h2 : PDiv p (2 * v + 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
    have ha : PDiv p (v + 1) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (v + 1))
    have hm := ha.mul hS2
    rwa [show v + 1 + (v + 1) = 2 * v + 2 by omega] at hm
  have h2E : PDiv p (2 * v + 2) (2 * E1 p (m * p ^ v)) := by
    have := (h1.mono (by omega : 2 * v + 2 ≤ 3 * (v + 1))).sub hp h2
    simpa using this
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    (by simpa using h2E)


-- ============================================================
-- Step 7: Product identities for binomial coefficients
-- ============================================================

private lemma choose_add_eq_prod (n u : ℕ) :
    (((n + u).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, ((n + i : ℚ) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [← ih]
    have hrec : (n + (u + 1)).choose (u + 1) * (u + 1) = (n + u).choose u * (n + u + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n + u) u
      have h2 : (n + u).choose u * (n + u + 1) = (n + u + 1) * (n + u).choose u := mul_comm _ _
      have h3 : (n + (u + 1)).choose (u + 1) * (u + 1) = (u + 1) * (n + u + 1).choose (u + 1) := by
        rw [mul_comm, Nat.add_assoc]
      linarith
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((n + (u + 1)).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((n + u).choose u : ℕ) : ℚ) * ((n + u + 1 : ℕ) : ℚ) := by
      exact_mod_cast hrec
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma choose_sub_one_eq_prod (N u : ℕ) (hu : u < N) :
    (((N - 1).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, (((N : ℚ) - (i : ℚ)) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ← ih (by omega)]
    have hrec : (N - 1).choose (u + 1) * (u + 1) = (N - 1).choose u * (N - (u + 1)) := by
      have h1 := Nat.choose_succ_right_eq (N - 1) u
      have hsub : N - 1 - u = N - (u + 1) := by omega
      rwa [hsub] at h1
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((N - 1).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((N - 1).choose u : ℕ) : ℚ) * ((N - (u + 1) : ℕ) : ℚ) := by
      exact_mod_cast hrec
    have hcast : ((N - (u + 1) : ℕ) : ℚ) = (N : ℚ) - ((u + 1 : ℕ) : ℚ) := by
      exact Nat.cast_sub (by omega)
    rw [hcast] at hrecQ
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma Icc_split_dvd_prod {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    ∏ i ∈ Finset.Icc 1 u, f i =
      (∏ t ∈ Finset.Icc 1 (u / p), f (p * t)) *
        (∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i), f i) := by
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 u) (fun i => p ∣ i) f).symm
  rw [hpart]
  congr 1
  refine Finset.prod_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi.2 with ⟨k, rfl⟩
    have hk : 1 ≤ k := by nlinarith [hp.pos]
    have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hdiv]
    exact ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    linarith [congrArg (p * ·) hab]
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hle : p * t ≤ u := by
      have := (Nat.le_div_iff_mul_le hp.pos).mp ht.2
      linarith
    refine ⟨p * t, ?_, Nat.mul_div_cancel_left t hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.two_le], hle⟩, ⟨t, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Nat.mul_div_cancel' hi.2]

private lemma filter_Icc_p_mul_eq_USet (p b : ℕ) (_hp : p.Prime) :
    (Finset.Icc 1 (p * b)).filter (fun i => ¬ p ∣ i) = USet p b 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet, pow_one]
  have hpb : b * p = p * b := mul_comm b p
  constructor
  · rintro ⟨⟨_, hle⟩, hnd⟩
    refine ⟨?_, hnd⟩
    have hne : t ≠ p * b := fun h => hnd (h ▸ dvd_mul_right p b)
    omega
  · rintro ⟨hlt, hnd⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      exact hnd (this ▸ dvd_zero p)
    exact ⟨⟨ht1, by linarith⟩, hnd⟩

private lemma choose_p_mul_eq_choose_mul_prod (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ℚ) =
      ((a.choose b : ℕ) : ℚ) *
        ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
  set d := a - b
  have ha : d + b = a := Nat.sub_add_cancel hba
  have hpa : p * d + p * b = p * a := by rw [← mul_add, ha]
  rw [← hpa, ← ha, choose_add_eq_prod, choose_add_eq_prod]
  rw [Icc_split_dvd_prod p (p * b) hp]
  rw [Nat.mul_div_cancel_left b hp.pos, filter_Icc_p_mul_eq_USet p b hp]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    push_cast
    field_simp [ht0]
    ring

private lemma card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (USet p b 1).card := by
  have hcard : (USet p b 1).card = b * (p - 1) := by
    have hsum : (USet p b 1).card = ∑ _t ∈ USet p b 1, (1 : ℕ) := by simp
    rw [hsum, sum_USet_split_blocks p b 1 le_rfl]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    rw [USet_one_eq_Ico hp, Nat.card_Ico]
  rw [hcard]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel]
  exact ⟨b * k, by ring⟩

private lemma prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    (∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ))) =
      ∏ s ∈ USet p b 1, (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
  have hpb_eq : b * p = p * b := mul_comm b p
  have h1 : ∀ t ∈ USet p b 1,
      (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
        (((p * a : ℚ) - ((p * b - t : ℕ) : ℚ)) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hle_tb : t ≤ p * b := by rw [pow_one] at htm; linarith
    have hcast1 : ((p * (a - b) : ℕ) : ℚ) = (p : ℚ) * ((a : ℚ) - (b : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hba]
    have hcast2 : ((p * b - t : ℕ) : ℚ) = (p : ℚ) * (b : ℚ) - (t : ℚ) := by
      rw [Nat.cast_sub hle_tb, Nat.cast_mul]
    rw [hcast1, hcast2]
    field_simp [ht0]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
  have hnum : (∏ t ∈ USet p b 1, ((p * a : ℚ) - ((p * b - t : ℕ) : ℚ))) =
      ∏ s ∈ USet p b 1, ((p * a : ℚ) - (s : ℚ)) := by
    refine Finset.prod_bij (fun t _ => p * b - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      rw [pow_one, hpb_eq] at ht ⊢
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact ht))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨by omega, fun hsub => ht.2 ?_⟩
      have hadd : p * b - t + t = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro x hx y hy hxy
      rw [mem_USet, pow_one, hpb_eq] at hx hy; omega
    · intro s hs
      rw [mem_USet, pow_one, hpb_eq] at hs
      have hs1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact hs))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨p * b - s, mem_USet.mpr ⟨by rw [pow_one, hpb_eq]; omega, fun hsub => hs.2 ?_⟩, by omega⟩
      have hadd : p * b - s + s = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro _ _; rfl
  rw [hnum, ← Finset.prod_div_distrib]
  have h2 : ∀ s ∈ USet p b 1,
      ((p * a : ℚ) - (s : ℚ)) / (s : ℚ) = (-1 : ℚ) * (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
    intro s hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    push_cast
    field_simp [hs0]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
  have hev := card_USet_one_even p b hp hp5
  rw [hev.neg_one_pow, one_mul]

-- ============================================================
-- Step 8: Kazandzidis's congruence via PDiv
-- ============================================================

private lemma prod_one_add_c_div_pdiv {p b x y : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hxy : x ≤ y)
    (hbx : p ^ x ∣ b) (hcy : (p : ℤ) ^ (y + 1) ∣ c) :
    PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p b 1, (1 + (c : ℚ) / (t : ℚ))) - 1) := by
  rcases hbx with ⟨m, rfl⟩
  have hbm : p ^ x * m = m * p ^ x := mul_comm _ _
  rw [hbm]
  have hUSet : USet p (m * p ^ x) 1 = USet p m (x + 1) := by
    simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hf : ∀ t ∈ USet p (m * p ^ x) 1, PDiv p (y + 1) ((c : ℚ) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    exact (PDiv.intCast_pow_dvd hcy).div_nat_coprime (coprime_of_not_dvd hp htm.2)
  have hquad := prod_one_add_sub_quad hp (by omega) (USet p (m * p ^ x) 1)
    (fun t => (c : ℚ) / (t : ℚ)) hf
  have hrem : PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) -
        ((∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) ^ 2 -
          ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2) / 2) :=
    hquad.mono (by omega)
  have hsum1 : ∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ) = (c : ℚ) * E1 p (m * p ^ x) := by
    simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]
  have hsum2 : ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2 =
      (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2 := by
    rw [hUSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hE1 : PDiv p (2 * x + 2) (E1 p (m * p ^ x)) := E1_pdiv_bound hp hp5
  have hc : PDiv p (y + 1) (c : ℚ) := PDiv.intCast_pow_dvd hcy
  have hlin : PDiv p (2 * x + y + 3) ((c : ℚ) * E1 p (m * p ^ x)) := by
    have hm := hc.mul hE1
    rwa [show y + 1 + (2 * x + 2) = 2 * x + y + 3 by omega] at hm
  have hE2 : PDiv p (x + 1) (∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := x + 1) hp hp5 (by omega)).mono
      (by omega : x + 1 ≤ 2 * (x + 1))
    have hS2 : PDiv p (x + 1) ((m : ℚ) * S2 p (x + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hblk.add hp hS2
  have hq1 : PDiv p (2 * x + y + 3) (((c : ℚ) * E1 p (m * p ^ x)) ^ 2) := by
    have hp2 := hlin.pow 2
    exact hp2.mono (by omega)
  have hq2 : PDiv p (2 * x + y + 3)
      ((c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hc2 := hc.pow 2
    have hm := hc2.mul hE2
    exact hm.mono (by omega)
  have hq_div : PDiv p (2 * x + y + 3)
      ((((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) := by
    simpa using (hq1.sub hp hq2).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
  rw [hsum1, hsum2] at hrem
  have hdecomp : (∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 =
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (c : ℚ) * E1 p (m * p ^ x) -
        (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
          (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) +
      (c : ℚ) * E1 p (m * p ^ x) +
      (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
  rw [hdecomp]
  exact (hrem.add hp hlin).add hp hq_div

private lemma kazandzidis_choose_pdiv {p a b x y : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) (hxy : x ≤ y)
    (hax : p ^ x ∣ a) (hbx : p ^ x ∣ b)
    (hy : p ^ y ∣ a ∨ p ^ y ∣ b ∨ p ^ y ∣ (a - b)) :
    PDiv p (2 * x + y + 3)
      ((((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) - 1) := by
  have hpos : 0 < a.choose b := Nat.choose_pos hba
  have hne : ((a.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hratio : (((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
    rw [choose_p_mul_eq_choose_mul_prod p a b hp hba]
    exact mul_div_cancel_left₀ _ hne
  rcases hy with hya | hyb | hyd
  · rw [hratio, prod_USet_pos_eq_neg p a b hp hp5 hba]
    have hcy : (p : ℤ) ^ (y + 1) ∣ -(p * a : ℤ) := by
      rcases hya with ⟨k, rfl⟩
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy
  · have hsym1 : (p * a).choose (p * b) = (p * a).choose (p * (a - b)) := by
      rw [← Nat.choose_symm (Nat.mul_le_mul_left p hba)]
      congr 1; exact (Nat.mul_sub_left_distrib p a b).symm
    have hsym2 : a.choose b = a.choose (a - b) := (Nat.choose_symm hba).symm
    rw [hsym1, hsym2]
    have hne' : ((a.choose (a - b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le a b)).ne'
    have hratio' : (((p * a).choose (p * (a - b)) : ℕ) : ℚ) / ((a.choose (a - b) : ℕ) : ℚ) =
        ∏ t ∈ USet p (a - b) 1, (1 + ((p * (a - (a - b)) : ℕ) : ℚ) / (t : ℚ)) := by
      rw [choose_p_mul_eq_choose_mul_prod p a (a - b) hp (Nat.sub_le a b)]
      exact mul_div_cancel_left₀ _ hne'
    rw [hratio', Nat.sub_sub_self hba]
    have hdx : p ^ x ∣ a - b := Nat.dvd_sub hax hbx
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * b : ℕ) : ℤ) := by
      rcases hyb with ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      push_cast; ring
    have hcast : ∀ t ∈ USet p (a - b) 1,
        (1 + ((p * b : ℕ) : ℚ) / (t : ℚ)) = (1 + (((p * b : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hdx hcy
  · rw [hratio]
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * (a - b) : ℕ) : ℤ) := by
      rcases hyd with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      rw [hk]
      push_cast; ring
    have hcast : ∀ t ∈ USet p b 1,
        (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
          (1 + (((p * (a - b) : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy

-- ============================================================
-- Step 9: S_div (terms with p ∣ k) — term-by-term PDiv p (3*r)
-- ============================================================

private lemma PDiv.pow_sub_one {p k : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p k (q - 1)) : ∀ m : ℕ, PDiv p k (q ^ m - 1)
  | 0 => by simp; exact PDiv.zero p k
  | m + 1 => by
    have ih := PDiv.pow_sub_one hp h m
    have hq0 : PDiv p 0 q := by
      have := (h.mono (Nat.zero_le k)).add hp (PDiv.intCast p 1)
      simpa using this
    have hrew : q ^ (m + 1) - 1 = q * (q ^ m - 1) + (q - 1) := by ring
    rw [hrew]
    exact (hq0.zero_mul ih).add hp h

private lemma PDiv.mul_sub_one {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k (q₁ - 1)) (h₂ : PDiv p k (q₂ - 1)) :
    PDiv p k (q₁ * q₂ - 1) := by
  have hq10 : PDiv p 0 q₁ := by
    have := (h₁.mono (Nat.zero_le k)).add hp (PDiv.intCast p 1)
    simpa using this
  have hrew : q₁ * q₂ - 1 = q₁ * (q₂ - 1) + (q₁ - 1) := by ring
  rw [hrew]
  exact (hq10.zero_mul h₂).add hp h₁

private lemma choose_add_sub_one_ratio (p M u : ℕ) (hp : p.Prime) (hu : 1 ≤ u) :
    ((((p * M + p * u - 1).choose (p * u - 1) : ℕ) : ℚ) /
      (((M + u - 1).choose (u - 1) : ℕ) : ℚ)) =
    (((p * (M + u)).choose (p * u) : ℕ) : ℚ) / (((M + u).choose u : ℕ) : ℚ) := by
  have hid1 : (M + u) * (M + u - 1).choose (u - 1) = u * (M + u).choose u := by
    have := Nat.add_one_mul_choose_eq (M + u - 1) (u - 1)
    have h1 : M + u - 1 + 1 = M + u := by omega
    have h2 : u - 1 + 1 = u := by omega
    rw [h1, h2] at this
    linarith
  have hid2 : (p * (M + u)) * (p * M + p * u - 1).choose (p * u - 1) =
      (p * u) * (p * (M + u)).choose (p * u) := by
    have hpu : 1 ≤ p * u := by nlinarith [hp.pos]
    have hpMu : 1 ≤ p * (M + u) := by nlinarith [hp.pos]
    have := Nat.add_one_mul_choose_eq (p * (M + u) - 1) (p * u - 1)
    have h1 : p * (M + u) - 1 + 1 = p * (M + u) := Nat.sub_add_cancel hpMu
    have h2 : p * u - 1 + 1 = p * u := Nat.sub_add_cancel hpu
    have h3 : p * (M + u) - 1 = p * M + p * u - 1 := by rw [mul_add]
    rw [h1, h2, h3] at this
    linarith
  have h1Q : ((M + u : ℕ) : ℚ) * (((M + u - 1).choose (u - 1) : ℕ) : ℚ) =
      (u : ℚ) * (((M + u).choose u : ℕ) : ℚ) := by exact_mod_cast hid1
  have h2Q : ((p * (M + u) : ℕ) : ℚ) * (((p * M + p * u - 1).choose (p * u - 1) : ℕ) : ℚ) =
      ((p * u : ℕ) : ℚ) * (((p * (M + u)).choose (p * u) : ℕ) : ℚ) := by exact_mod_cast hid2
  have hden1 : (((M + u - 1).choose (u - 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden2 : (((M + u).choose u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMu0 : ((M + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hden1 hden2]
  have hmul : (p : ℚ) * ((M + u : ℕ) : ℚ) * (u : ℚ) *
      ((((p * M + p * u - 1).choose (p * u - 1) : ℕ) : ℚ) * (((M + u).choose u : ℕ) : ℚ)) =
      (p : ℚ) * ((M + u : ℕ) : ℚ) * (u : ℚ) *
      ((((p * (M + u)).choose (p * u) : ℕ) : ℚ) * (((M + u - 1).choose (u - 1) : ℕ) : ℚ)) := by
    push_cast at h1Q h2Q ⊢
    linear_combination (u : ℚ) * (((M + u).choose u : ℕ) : ℚ) * h2Q -
      (p : ℚ) * (u : ℚ) * (((p * (M + u)).choose (p * u) : ℕ) : ℚ) * h1Q
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp0 hMu0) hu0) hmul

private lemma choose_dvd_of_pow_dvd {p M u r : ℕ} (hp : p.Prime)
    (hM : p ^ (r - 1) ∣ M) (hu1 : 1 ≤ u) (huM : u ≤ M) :
    p ^ (r - 1 - min (padicValNat p u) (r - 1)) ∣ M.choose u := by
  set x := min (padicValNat p u) (r - 1)
  by_cases hle : r - 1 ≤ padicValNat p u
  · have : r - 1 - x = 0 := by omega
    rw [this, pow_zero]; exact one_dvd _
  · have hx : x = padicValNat p u := by omega
    have hrec : u * M.choose u = M * (M - 1).choose (u - 1) := by
      have := Nat.add_one_mul_choose_eq (M - 1) (u - 1)
      have h1 : M - 1 + 1 = M := by omega
      have h2 : u - 1 + 1 = u := by omega
      rw [h1, h2] at this
      linarith
    have : Fact p.Prime := ⟨hp⟩
    have hc_pos : M.choose u ≠ 0 := (Nat.choose_pos huM).ne'
    have hu0 : u ≠ 0 := by omega
    have hdvd_prod : p ^ (r - 1) ∣ u * M.choose u := by
      rw [hrec]; exact dvd_mul_of_dvd_left hM _
    have hv_prod : r - 1 ≤ padicValNat p (u * M.choose u) :=
      (padicValNat_dvd_iff_le (mul_ne_zero hu0 hc_pos)).mp hdvd_prod
    rw [padicValNat.mul hu0 hc_pos] at hv_prod
    exact (padicValNat_dvd_iff_le hc_pos).mpr (by omega)

private def termVal (A B C N k : ℕ) : ℕ :=
  (N.choose k) ^ A * ((N + k - 1).choose (k - 1)) ^ B * ((2 * k).choose N) ^ C

private lemma pow_eq_mul_pow_sub_one (p r : ℕ) (hr : 1 ≤ r) :
    p ^ r = p * p ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ k => simp [pow_succ, mul_comm]

private lemma S_div_term_pdiv (A B C p n r u : ℕ) (hA : 2 ≤ A) (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hn : 1 ≤ n) (hr : 1 ≤ r) (hu1 : 1 ≤ u) (huM : u ≤ n * p ^ (r - 1)) :
    PDiv p (3 * r)
      ((termVal A B C (n * p ^ r) (p * u) : ℚ) - (termVal A B C (n * p ^ (r - 1)) u : ℚ)) := by
  set M := n * p ^ (r - 1)
  have hN : n * p ^ r = p * M := by
    simp only [M]; rw [pow_eq_mul_pow_sub_one p r hr]; ring
  rw [hN]
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  set x := min (padicValNat p u) (r - 1)
  set y := r - 1
  have hxy : x ≤ y := Nat.min_le_right _ _
  have : Fact p.Prime := ⟨hp⟩
  have hux : p ^ x ∣ u := by
    have : x ≤ padicValNat p u := Nat.min_le_left _ _
    exact (padicValNat_dvd_iff_le (by omega)).mpr this
  have hMx : p ^ x ∣ M := dvd_trans (pow_dvd_pow p hxy) hM_dvd
  have hCM_dvd : p ^ (y - x) ∣ M.choose u := choose_dvd_of_pow_dvd hp hM_dvd hu1 huM
  have hCMA_dvd : p ^ (2 * (y - x)) ∣ (M.choose u) ^ A := by
    have h2 : p ^ (2 * (y - x)) ∣ (M.choose u) ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hCM_dvd 2
    exact dvd_trans h2 (pow_dvd_pow (M.choose u) hA)
  -- Case split on whether C > 0 and 2 * u < M
  by_cases hzero : C ≠ 0 ∧ 2 * u < M
  · have hc1 : (2 * u).choose M = 0 := Nat.choose_eq_zero_of_lt hzero.2
    have hc2 : (2 * (p * u)).choose (p * M) = 0 :=
      Nat.choose_eq_zero_of_lt (by nlinarith [hp.pos])
    simp only [termVal, hc1, hc2, zero_pow hzero.1, mul_zero, Nat.cast_zero, sub_self]
    exact PDiv.zero p (3 * r)
  · -- Ratio 1: C(p*M, p*u) / C(M, u)
    set R1 : ℚ := (((p * M).choose (p * u) : ℕ) : ℚ) / ((M.choose u : ℕ) : ℚ)
    have hR1 : PDiv p (2 * x + y + 3) (R1 - 1) :=
      kazandzidis_choose_pdiv hp hp5 huM hxy hMx hux (Or.inl hM_dvd)
    -- Ratio 2: C(p*M + p*u - 1, p*u - 1) / C(M + u - 1, u - 1)
    set R2 : ℚ := (((p * M + p * u - 1).choose (p * u - 1) : ℕ) : ℚ) /
      (((M + u - 1).choose (u - 1) : ℕ) : ℚ)
    have hR2 : PDiv p (2 * x + y + 3) (R2 - 1) := by
      rw [show R2 = (((p * (M + u)).choose (p * u) : ℕ) : ℚ) / (((M + u).choose u : ℕ) : ℚ) from
        choose_add_sub_one_ratio p M u hp hu1]
      exact kazandzidis_choose_pdiv hp hp5 (Nat.le_add_left u M) hxy (dvd_add hMx hux) hux
        (Or.inr (Or.inr (by rw [Nat.add_sub_cancel]; exact hM_dvd)))
    -- Ratio 3: if C = 0 then 1 else C(2*p*u, p*M) / C(2*u, M)
    set R3 : ℚ := if C = 0 then 1 else
      (((2 * (p * u)).choose (p * M) : ℕ) : ℚ) / (((2 * u).choose M : ℕ) : ℚ)
    have hR3 : PDiv p (2 * x + y + 3) (R3 - 1) := by
      by_cases hC0 : C = 0
      · simp [R3, hC0]; exact PDiv.zero p _
      · have hle : M ≤ 2 * u := by omega
        simp only [R3, hC0, ite_false]
        have h2pu : 2 * (p * u) = p * (2 * u) := by ring
        rw [h2pu]
        exact kazandzidis_choose_pdiv hp hp5 hle hxy (dvd_mul_of_dvd_right hux 2) hMx
          (Or.inr (Or.inl hM_dvd))
    have hprod_sub : PDiv p (2 * x + y + 3) (R1 ^ A * R2 ^ B * R3 ^ C - 1) :=
      PDiv.mul_sub_one hp
        (PDiv.mul_sub_one hp (PDiv.pow_sub_one hp hR1 A) (PDiv.pow_sub_one hp hR2 B))
        (PDiv.pow_sub_one hp hR3 C)
    have hfactor : (termVal A B C (p * M) (p * u) : ℚ) - (termVal A B C M u : ℚ) =
        (termVal A B C M u : ℚ) * (R1 ^ A * R2 ^ B * R3 ^ C - 1) := by
      have h1ne : ((M.choose u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos huM).ne'
      have h2ne : (((M + u - 1).choose (u - 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have h1 : (((p * M).choose (p * u) : ℕ) : ℚ) = ((M.choose u : ℕ) : ℚ) * R1 :=
        (mul_div_cancel₀ _ h1ne).symm
      have h2 : (((p * M + p * u - 1).choose (p * u - 1) : ℕ) : ℚ) =
          (((M + u - 1).choose (u - 1) : ℕ) : ℚ) * R2 := (mul_div_cancel₀ _ h2ne).symm
      have h3 : ((((2 * (p * u)).choose (p * M) : ℕ) : ℚ) ^ C) =
          ((((2 * u).choose M : ℕ) : ℚ) ^ C) * R3 ^ C := by
        by_cases hC0 : C = 0
        · simp [hC0, R3]
        · have hle : M ≤ 2 * u := by omega
          have h3ne : (((2 * u).choose M : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
          simp only [R3, hC0, ite_false]
          rw [← mul_pow, mul_div_cancel₀ _ h3ne]
      simp only [termVal, Nat.cast_mul, Nat.cast_pow]
      rw [h1, h2, h3, mul_pow, mul_pow]
      ring
    rw [hfactor]
    have hterm_dvd : PDiv p (2 * (y - x)) (termVal A B C M u : ℚ) := by
      apply PDiv.natCast_pow_dvd
      simp only [termVal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hCMA_dvd _) _
    have hm := hterm_dvd.mul hprod_sub
    have hexp : 2 * (y - x) + (2 * x + y + 3) = 3 * r := by omega
    rwa [hexp] at hm

private lemma S_div_pdiv (A B C p n r : ℕ) (hA : 2 ≤ A) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p (3 * r)
      ((∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ r) (p * u) : ℚ)) -
        ∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ (r - 1)) u : ℚ)) := by
  rw [← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro u hu
  simp only [Finset.mem_Icc] at hu
  exact S_div_term_pdiv A B C p n r u hA hp hp5 hn hr hu.1 hu.2

-- ============================================================
-- Step 10: One-step mod p^e binomial congruences
-- ============================================================

private lemma choose_add_pdiv {p e M u : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hM : p ^ (e - 1) ∣ M) :
    PDiv p e ((((p * M + u).choose u : ℕ) : ℚ) - (((M + u / p).choose (u / p) : ℕ) : ℚ)) := by
  rw [choose_add_eq_prod (p * M) u, choose_add_eq_prod M (u / p)]
  rw [Icc_split_dvd_prod p u hp]
  have hdiv_part : (∏ t ∈ Finset.Icc 1 (u / p), (((p * M : ℕ) : ℚ) + (p * t : ℕ)) / ((p * t : ℕ) : ℚ)) =
      ∏ t ∈ Finset.Icc 1 (u / p), ((M : ℚ) + (t : ℚ)) / (t : ℚ) := by
    refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  rw [hdiv_part]
  set P1 : ℚ := ∏ t ∈ Finset.Icc 1 (u / p), ((M : ℚ) + (t : ℚ)) / (t : ℚ)
  have hP1_int : PDiv p 0 P1 := by
    rw [show P1 = (((M + u / p).choose (u / p) : ℕ) : ℚ) from (choose_add_eq_prod M (u / p)).symm]
    exact PDiv.natCast p _
  have hndiv : PDiv p e
      ((∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i),
          (((p * M : ℕ) : ℚ) + (i : ℚ)) / (i : ℚ)) - 1) := by
    have hrew : ∀ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i),
        (((p * M : ℕ) : ℚ) + (i : ℚ)) / (i : ℚ) = 1 + ((p * M : ℕ) : ℚ) / (i : ℚ) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hi0]; ring
    rw [Finset.prod_congr rfl hrew]
    apply prod_one_add_sub_one hp
    intro i hi
    simp only [Finset.mem_filter] at hi
    have hpM : p ^ e ∣ p * M := by
      rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left p hM
    exact (PDiv.natCast_pow_dvd hpM).div_nat_coprime (coprime_of_not_dvd hp hi.2)
  have hsub : P1 * (∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i),
        (((p * M : ℕ) : ℚ) + (i : ℚ)) / (i : ℚ)) - P1 =
      P1 * ((∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i),
        (((p * M : ℕ) : ℚ) + (i : ℚ)) / (i : ℚ)) - 1) := by ring
  rw [hsub]
  exact hP1_int.zero_mul hndiv

private lemma choose_sub_one_sq_pdiv {p e M u : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hM1 : 1 ≤ M) (hM : p ^ (e - 1) ∣ M) :
    PDiv p e
      ((((p * M - 1).choose u : ℕ) : ℚ) ^ 2 - (((M - 1).choose (u / p) : ℕ) : ℚ) ^ 2) := by
  by_cases hle : p * M ≤ u
  · have hle' : M ≤ u / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    have hpM1 : 1 ≤ p * M := by nlinarith [hp.pos]
    have hc1 : (p * M - 1).choose u = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : (M - 1).choose (u / p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc1, hc2]; exact PDiv.zero p e
  · have hlt : u < p * M := by omega
    have hlt' : u / p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    rw [choose_sub_one_eq_prod (p * M) u hlt, choose_sub_one_eq_prod M (u / p) hlt']
    rw [Icc_split_dvd_prod p u hp]
    have hdiv_part : (∏ t ∈ Finset.Icc 1 (u / p),
          (((p * M : ℕ) : ℚ) - ((p * t : ℕ) : ℚ)) / ((p * t : ℕ) : ℚ)) =
        ∏ t ∈ Finset.Icc 1 (u / p), ((M : ℚ) - (t : ℚ)) / (t : ℚ) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
      push_cast
      field_simp [hp0, ht0]
    rw [hdiv_part]
    set P1 : ℚ := ∏ t ∈ Finset.Icc 1 (u / p), ((M : ℚ) - (t : ℚ)) / (t : ℚ)
    set S := (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i)
    set Q : ℚ := ∏ i ∈ S, (1 + (-((p * M : ℕ) : ℚ)) / (i : ℚ))
    have hP1_sq : PDiv p 0 (P1 ^ 2) := by
      rw [show P1 = (((M - 1).choose (u / p) : ℕ) : ℚ) from
        (choose_sub_one_eq_prod M (u / p) hlt').symm]
      exact (PDiv.natCast p _).pow 2
    have hneg_prod : (∏ i ∈ S, (((p * M : ℕ) : ℚ) - (i : ℚ)) / (i : ℚ)) =
        (-1 : ℚ) ^ S.card * Q := by
      have hrew : ∀ i ∈ S,
          (((p * M : ℕ) : ℚ) - (i : ℚ)) / (i : ℚ) =
            (-1 : ℚ) * (1 + (-((p * M : ℕ) : ℚ)) / (i : ℚ)) := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
        have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hi0]; ring
      rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const]
    have hQ : PDiv p e (Q - 1) := by
      apply prod_one_add_sub_one hp
      intro i hi
      simp only [S, Finset.mem_filter] at hi
      have hpM : p ^ e ∣ p * M := by
        rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
        exact Nat.mul_dvd_mul_left p hM
      have hneg : PDiv p e (-((p * M : ℕ) : ℚ)) := (PDiv.natCast_pow_dvd hpM).neg
      exact hneg.div_nat_coprime (coprime_of_not_dvd hp hi.2)
    have hQ2 : PDiv p e (Q ^ 2 - 1) := PDiv.pow_sub_one hp hQ 2
    have hsq_eq : (P1 * ((-1 : ℚ) ^ S.card * Q)) ^ 2 - P1 ^ 2 = P1 ^ 2 * (Q ^ 2 - 1) := by
      have h1 : ((-1 : ℚ) ^ S.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (P1 * ((-1 : ℚ) ^ S.card * Q)) ^ 2 - P1 ^ 2
          = P1 ^ 2 * (((-1 : ℚ) ^ S.card) ^ 2 * Q ^ 2 - 1) := by ring
        _ = P1 ^ 2 * (Q ^ 2 - 1) := by rw [h1, one_mul]
    rw [hneg_prod, hsq_eq]
    exact hP1_sq.zero_mul hQ2

private lemma choose_right_pdiv {p e M v : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hM : p ^ (e - 1) ∣ M) :
    PDiv p e (((v.choose (p * M) : ℕ) : ℚ) - (((v / p).choose M : ℕ) : ℚ)) := by
  by_cases hlt : v < p * M
  · have hlt' : v / p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt']
    simp; exact PDiv.zero p e
  · set u := v - p * M
    have hv : v = p * M + u := (Nat.add_sub_of_le (by omega)).symm
    have hv_div : v / p = M + u / p := by
      rw [hv, Nat.mul_add_div hp.pos]
    rw [hv_div, hv, Nat.choose_symm_add, Nat.choose_symm_add]
    exact choose_add_pdiv hp he hM

-- ============================================================
-- Step 11: Half-interval inverse-square sums
-- ============================================================

private lemma half_USet_inv_sq_pdiv {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 1 ≤ d) (b : ℕ) :
    PDiv p d (∑ s ∈ (USet p 1 d).filter (fun s => if b = 0 then 2 * s < p ^ d else p ^ d < 2 * s),
      ((s : ℚ)⁻¹) ^ 2) := by
  set H0 := (USet p 1 d).filter (fun s => 2 * s < p ^ d)
  set H1 := (USet p 1 d).filter (fun s => p ^ d < 2 * s)
  have hodd : Odd (p ^ d) := (hp.odd_of_ne_two (by omega)).pow
  have hne_half : ∀ s : ℕ, 2 * s ≠ p ^ d := by
    intro s hs
    rcases hodd with ⟨k, hk⟩
    omega
  have hdisj : Disjoint H0 H1 := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2; omega
  have hunion : H0 ∪ H1 = USet p 1 d := by
    ext s
    simp only [H0, H1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hne := hne_half s
      by_cases hlt : 2 * s < p ^ d
      · exact Or.inl ⟨hs, hlt⟩
      · exact Or.inr ⟨hs, by omega⟩
  have hsum_union : (∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2) + (∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) =
      ∑ s ∈ USet p 1 d, ((s : ℚ)⁻¹) ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hH1_bij : ∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2 =
      ∑ s ∈ H0, (((p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2 := by
    refine Finset.sum_bij (fun s _ => p ^ d - s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [H1, H0, Finset.mem_filter, mem_USet, one_mul] at hs ⊢
      have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
      refine ⟨⟨by omega, fun hsub => hs.1.2 ?_⟩, by omega⟩
      have hadd : p ^ d - s + s = p ^ d := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpd_dvd)
    · intro x hx y hy hxy
      simp only [H1, Finset.mem_filter, mem_USet, one_mul] at hx hy; omega
    · intro t ht
      simp only [H0, H1, Finset.mem_filter, mem_USet, one_mul] at ht ⊢
      have ht1 := pos_of_mem_USet (mem_USet.mpr ⟨by rw [one_mul]; exact ht.1.1, ht.1.2⟩)
      have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
      refine ⟨p ^ d - t, ⟨⟨by omega, fun hsub => ht.1.2 ?_⟩, by omega⟩, by omega⟩
      have hadd : p ^ d - t + t = p ^ d := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpd_dvd)
    · intro s hs
      simp only [H1, Finset.mem_filter, mem_USet, one_mul] at hs
      rw [Nat.sub_sub_self (by omega)]
  have hdiff : PDiv p d ((∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) - (∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2)) := by
    rw [hH1_bij, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro s hs
    simp only [H0, Finset.mem_filter] at hs
    have hsm := mem_USet.mp hs.1
    rw [one_mul] at hsm
    have hs1 := pos_of_mem_USet hs.1
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
    have hnd_sub : ¬ p ∣ (p ^ d - s) := by
      intro hsub
      have hadd : p ^ d - s + s = p ^ d := Nat.sub_add_cancel (by omega)
      exact hsm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpd_dvd))
    have hcsub : Nat.Coprime (p ^ d - s) p := coprime_of_not_dvd hp hnd_sub
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub0 : ((p ^ d - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ d - s : ℕ) : ℚ) = (p : ℚ) ^ d - (s : ℚ) := by
      simpa [Nat.cast_pow] using Nat.cast_sub (R := ℚ) (by omega : s ≤ p ^ d)
    have hrew : (((p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 =
        (p : ℚ) ^ d * (2 * (s : ℚ) - (p : ℚ) ^ d) / ((((p ^ d - s) ^ 2 * s ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hsub0]
      rw [hsub_cast]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (2 * (s : ℚ) - (p : ℚ) ^ d) :=
      PDiv.of_int_eq (2 * (s : ℤ) - (p : ℤ) ^ d) (by push_cast; ring)
    exact ((PDiv.pow_p p d).mul_zero hpoly).div_nat_coprime
      ((hcsub.pow_left 2).mul_left (hcs.pow_left 2))
  have hfull : PDiv p d (∑ s ∈ USet p 1 d, ((s : ℚ)⁻¹) ^ 2) := sum_USet_inv_sq hp hp5 hd
  rw [← hsum_union] at hfull
  by_cases hb : b = 0
  · have hflt : (USet p 1 d).filter (fun s => if b = 0 then 2 * s < p ^ d else p ^ d < 2 * s) = H0 := by
      simp [hb, H0]
    rw [hflt]
    have h2 : PDiv p d (2 * ∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2) := by
      have := hfull.sub hp hdiff
      have heq : ((∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2) + ∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) -
          ((∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) - ∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2) =
          2 * ∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2 := by ring
      rwa [heq] at this
    exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
      (by simpa using h2)
  · have hflt : (USet p 1 d).filter (fun s => if b = 0 then 2 * s < p ^ d else p ^ d < 2 * s) = H1 := by
      simp [hb, H1]
    rw [hflt]
    have h2 : PDiv p d (2 * ∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) := by
      have := hfull.add hp hdiff
      have heq : ((∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2) + ∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) +
          ((∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2) - ∑ s ∈ H0, ((s : ℚ)⁻¹) ^ 2) =
          2 * ∑ s ∈ H1, ((s : ℚ)⁻¹) ^ 2 := by ring
      rwa [heq] at this
    exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
      (by simpa using h2)

private lemma half_interval_inv_sq_pdiv {p r d q t : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd1 : 1 ≤ d) (hdr : d ≤ r) (ht : t < 2 * p ^ (r - d)) :
    PDiv p d (∑ s ∈ (USet p 1 r).filter (fun s => 2 * s / p ^ d = t),
      (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) := by
  set a := t / 2
  set b := t % 2
  have htab : t = 2 * a + b := (Nat.div_add_mod t 2).symm
  have hb_lt : b < 2 := Nat.mod_lt t (by norm_num)
  have ha_lt : a < p ^ (r - d) := by omega
  have hpr : p ^ r = p ^ (r - d) * p ^ d := by rw [← pow_add, Nat.sub_add_cancel hdr]
  have hpd_pos : 0 < p ^ d := pow_pos hp.pos d
  have hodd : Odd (p ^ d) := (hp.odd_of_ne_two (by omega)).pow
  have hne_half : ∀ s' : ℕ, 2 * s' ≠ p ^ d := by
    intro s' hs'; rcases hodd with ⟨k, hk⟩; omega
  set Hb := (USet p 1 d).filter (fun s' => if b = 0 then 2 * s' < p ^ d else p ^ d < 2 * s')
  have hbij : (∑ s ∈ (USet p 1 r).filter (fun s => 2 * s / p ^ d = t),
        (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) =
      ∑ s' ∈ Hb, (((q * p ^ r + (a * p ^ d + s') : ℕ) : ℚ)⁻¹) ^ 2 := by
    symm
    refine Finset.sum_bij (fun s' _ => a * p ^ d + s') ?_ ?_ ?_ ?_
    · intro s' hs'
      simp only [Hb, Finset.mem_filter, mem_USet, one_mul] at hs' ⊢
      have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
      have hlt_r : a * p ^ d + s' < p ^ r := by
        rw [hpr]
        have : (a + 1) * p ^ d ≤ p ^ (r - d) * p ^ d := Nat.mul_le_mul_right _ (by omega)
        linarith
      have hnd : ¬ p ∣ (a * p ^ d + s') := by
        intro hdvd
        exact hs'.1.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpd_dvd a)).mp hdvd)
      refine ⟨⟨hlt_r, hnd⟩, ?_⟩
      have h2s : 2 * (a * p ^ d + s') = p ^ d * (2 * a) + 2 * s' := by ring
      rw [h2s, Nat.mul_add_div hpd_pos]
      by_cases hb0 : b = 0
      · simp only [hb0, ite_true] at hs'
        rw [Nat.div_eq_of_lt hs'.2]; omega
      · simp only [hb0, ite_false] at hs'
        have hdiv1 : 2 * s' / p ^ d = 1 := by
          have h1 : 1 * p ^ d ≤ 2 * s' := by omega
          have h2 : 2 * s' < 2 * p ^ d := by omega
          have hge : 1 ≤ 2 * s' / p ^ d := (Nat.le_div_iff_mul_le hpd_pos).mpr (by linarith)
          have hlt2 : 2 * s' / p ^ d < 2 := (Nat.div_lt_iff_lt_mul hpd_pos).mpr (by linarith)
          omega
        rw [hdiv1]; omega
    · intro x _ y _ hxy; omega
    · intro s hs
      simp only [Finset.mem_filter, mem_USet, one_mul] at hs
      set s' := s % p ^ d
      have hs_div : s / p ^ d = a := by
        have h1 : s / p ^ d = (2 * s / p ^ d) / 2 := by
          rw [Nat.div_div_eq_div_mul, mul_comm (p ^ d) 2, ← Nat.div_div_eq_div_mul,
            Nat.mul_div_cancel_left s (by norm_num)]
        rw [h1, hs.2]
      have hs_eq : a * p ^ d + s' = s := by
        rw [← hs_div, mul_comm]; exact Nat.div_add_mod s (p ^ d)
      have hs'_lt : s' < p ^ d := Nat.mod_lt s hpd_pos
      have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
      have hs'_nd : ¬ p ∣ s' := by
        intro hdvd
        exact hs.1.2 (hs_eq ▸ dvd_add (dvd_mul_of_dvd_right hpd_dvd a) hdvd)
      have h2s_div : 2 * s' / p ^ d = b := by
        have h2s : 2 * s = p ^ d * (2 * a) + 2 * s' := by rw [← hs_eq]; ring
        have := hs.2
        rw [h2s, Nat.mul_add_div hpd_pos] at this
        omega
      refine ⟨s', ?_, hs_eq⟩
      simp only [Hb, Finset.mem_filter, mem_USet, one_mul]
      refine ⟨⟨hs'_lt, hs'_nd⟩, ?_⟩
      by_cases hb0 : b = 0
      · simp only [hb0, ite_true]
        rw [hb0] at h2s_div
        by_contra hge
        have : 1 ≤ 2 * s' / p ^ d := (Nat.le_div_iff_mul_le hpd_pos).mpr (by omega)
        omega
      · simp only [hb0, ite_false]
        have hb1 : b = 1 := by omega
        rw [hb1] at h2s_div
        have hge : p ^ d ≤ 2 * s' := by
          have := (Nat.le_div_iff_mul_le hpd_pos).mp (by omega : 1 ≤ 2 * s' / p ^ d)
          linarith
        have := hne_half s'
        omega
    · intro _ _; rfl
  rw [hbij]
  have hbase : PDiv p d (∑ s' ∈ Hb, ((s' : ℚ)⁻¹) ^ 2) := half_USet_inv_sq_pdiv hp hp5 hd1 b
  have hshift : PDiv p d
      ((∑ s' ∈ Hb, (((q * p ^ r + (a * p ^ d + s') : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s' ∈ Hb, ((s' : ℚ)⁻¹) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro s' hs'
    simp only [Hb, Finset.mem_filter] at hs'
    have hsm := mem_USet.mp hs'.1
    have hs'1 := pos_of_mem_USet hs'.1
    have hcs' : Nat.Coprime s' p := coprime_of_not_dvd hp hsm.2
    set c := q * p ^ (r - d) + a
    have hbig : q * p ^ r + (a * p ^ d + s') = c * p ^ d + s' := by
      simp only [c]; rw [hpr]; ring
    rw [hbig]
    have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
    have hnd_big : ¬ p ∣ (c * p ^ d + s') := by
      intro hdvd
      exact hsm.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpd_dvd c)).mp hdvd)
    have hcbig : Nat.Coprime (c * p ^ d + s') p := coprime_of_not_dvd hp hnd_big
    have hs'0 : (s' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbig0 : ((c * p ^ d + s' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (((c * p ^ d + s' : ℕ) : ℚ)⁻¹) ^ 2 - ((s' : ℚ)⁻¹) ^ 2 =
        (p : ℚ) ^ d * (-(c : ℚ) * ((c : ℚ) * (p : ℚ) ^ d + 2 * (s' : ℚ))) /
          ((((c * p ^ d + s') ^ 2 * s' ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs'0, hbig0]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (-(c : ℚ) * ((c : ℚ) * (p : ℚ) ^ d + 2 * (s' : ℚ))) :=
      PDiv.of_int_eq (-(c : ℤ) * ((c : ℤ) * (p : ℤ) ^ d + 2 * (s' : ℤ))) (by push_cast; ring)
    exact ((PDiv.pow_p p d).mul_zero hpoly).div_nat_coprime
      ((hcbig.pow_left 2).mul_left (hcs'.pow_left 2))
  simpa using hshift.add hp hbase

-- ============================================================
-- Step 12: S_ndiv (terms with p ∤ k) — telescoping across scales
-- ============================================================

private def Gscale (B C p n r q d t : ℕ) : ℚ :=
  let Nd := n * p ^ (r - d)
  let u := q * p ^ (r - d) + t / 2
  let v := 2 * q * p ^ (r - d) + t
  (((Nd - 1).choose u : ℕ) : ℚ) ^ 2 *
    (((Nd + u).choose u : ℕ) : ℚ) ^ B *
    ((v.choose Nd : ℕ) : ℚ) ^ C

private lemma Gscale_int (B C p n r q d t : ℕ) :
    PDiv p 0 (Gscale B C p n r q d t) := by
  simp only [Gscale]
  exact (((PDiv.natCast p _).pow 2).mul ((PDiv.natCast p _).pow B)).mul ((PDiv.natCast p _).pow C)

private lemma PDiv.pow_sub_pow {p k : ℕ} {a b : ℚ} (hp : p.Prime)
    (ha : PDiv p 0 a) (hb : PDiv p 0 b) (hab : PDiv p k (a - b)) :
    ∀ m : ℕ, PDiv p k (a ^ m - b ^ m)
  | 0 => by simp; exact PDiv.zero p k
  | m + 1 => by
    have ih := PDiv.pow_sub_pow hp ha hb hab m
    have hrew : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [hrew]
    exact (ha.zero_mul ih).add hp (hab.mul_zero (hb.pow m))

private lemma PDiv.mul3_sub_mul3 {p k : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : ℚ} (hp : p.Prime)
    (ha1 : PDiv p 0 a₁) (ha2 : PDiv p 0 a₂) (hb2 : PDiv p 0 b₂) (hb3 : PDiv p 0 b₃)
    (h1 : PDiv p k (a₁ - b₁)) (h2 : PDiv p k (a₂ - b₂)) (h3 : PDiv p k (a₃ - b₃)) :
    PDiv p k (a₁ * a₂ * a₃ - b₁ * b₂ * b₃) := by
  have hrew : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
      a₁ * a₂ * (a₃ - b₃) + a₁ * (a₂ - b₂) * b₃ + (a₁ - b₁) * b₂ * b₃ := by ring
  rw [hrew]
  exact (((ha1.mul ha2).zero_mul h3).add hp ((ha1.zero_mul h2).mul_zero hb3)).add hp
    ((h1.mul_zero hb2).mul_zero hb3)

private lemma Gscale_base_pdiv (B C p n r q s : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hs : s ∈ USet p 1 r) :
    PDiv p r
      (((((n * p ^ r - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
        (((n * p ^ r + (q * p ^ r + s) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ B *
        (((2 * (q * p ^ r + s)).choose (n * p ^ r) : ℕ) : ℚ) ^ C) -
       Gscale B C p n r q 1 (2 * s / p)) := by
  have hsm := mem_USet.mp hs
  have hs1 := pos_of_mem_USet hs
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := by
    simp only [M]; have := pow_pos hp.pos (r - 1); nlinarith
  have hpr : p ^ r = p * p ^ (r - 1) := pow_eq_mul_pow_sub_one p r hr
  have hN : n * p ^ r = p * M := by simp only [M]; rw [hpr]; ring
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  have hdiv_s : (s - 1) / p = s / p := by
    have hmod_pos : 1 ≤ s % p := by
      have : s % p ≠ 0 := fun h => hsm.2 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hmod_lt : s % p < p := Nat.mod_lt s hp.pos
    have hs_eq : s = p * (s / p) + s % p := (Nat.div_add_mod s p).symm
    have hsm1 : s - 1 = p * (s / p) + (s % p - 1) := by omega
    rw [hsm1, Nat.mul_add_div hp.pos, show (s % p - 1) / p = 0 from Nat.div_eq_of_lt (by omega),
      add_zero]
  have hdiv_2s : (2 * s / p) / 2 = s / p := by
    rw [Nat.div_div_eq_div_mul, mul_comm p 2, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left s (by norm_num)]
  have hu_eq : (q * p ^ r + s - 1) / p = q * p ^ (r - 1) + (2 * s / p) / 2 := by
    have hqp : q * p ^ r = p * (q * p ^ (r - 1)) := by rw [hpr]; ring
    have h1 : q * p ^ r + s - 1 = p * (q * p ^ (r - 1)) + (s - 1) := by omega
    rw [h1, Nat.mul_add_div hp.pos, hdiv_s, hdiv_2s]
  have hv_eq : (2 * (q * p ^ r + s)) / p = 2 * q * p ^ (r - 1) + 2 * s / p := by
    have h1 : 2 * (q * p ^ r + s) = p * (2 * q * p ^ (r - 1)) + 2 * s := by rw [hpr]; ring
    rw [h1, Nat.mul_add_div hp.pos]
  have h1 : PDiv p r
      ((((n * p ^ r - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 -
        (((M - 1).choose (q * p ^ (r - 1) + (2 * s / p) / 2) : ℕ) : ℚ) ^ 2) := by
    rw [hN, ← hu_eq]
    exact choose_sub_one_sq_pdiv hp hr hM1 hM_dvd
  have h2_base : PDiv p r
      ((((n * p ^ r + (q * p ^ r + s) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) -
        (((M + (q * p ^ (r - 1) + (2 * s / p) / 2)).choose
          (q * p ^ (r - 1) + (2 * s / p) / 2) : ℕ) : ℚ)) := by
    have hsub : n * p ^ r + (q * p ^ r + s) - 1 = p * M + (q * p ^ r + s - 1) := by omega
    rw [hsub, ← hu_eq]
    exact choose_add_pdiv hp hr hM_dvd
  have h2 : PDiv p r
      ((((n * p ^ r + (q * p ^ r + s) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ B -
        (((M + (q * p ^ (r - 1) + (2 * s / p) / 2)).choose
          (q * p ^ (r - 1) + (2 * s / p) / 2) : ℕ) : ℚ) ^ B) :=
    PDiv.pow_sub_pow hp (PDiv.natCast p _) (PDiv.natCast p _) h2_base B
  have h3_base : PDiv p r
      ((((2 * (q * p ^ r + s)).choose (n * p ^ r) : ℕ) : ℚ) -
        (((2 * q * p ^ (r - 1) + 2 * s / p).choose M : ℕ) : ℚ)) := by
    rw [hN, ← hv_eq]
    exact choose_right_pdiv hp hr hM_dvd
  have h3 : PDiv p r
      ((((2 * (q * p ^ r + s)).choose (n * p ^ r) : ℕ) : ℚ) ^ C -
        (((2 * q * p ^ (r - 1) + 2 * s / p).choose M : ℕ) : ℚ) ^ C) :=
    PDiv.pow_sub_pow hp (PDiv.natCast p _) (PDiv.natCast p _) h3_base C
  simp only [Gscale]
  exact PDiv.mul3_sub_mul3 hp ((PDiv.natCast p _).pow 2) ((PDiv.natCast p _).pow B)
    ((PDiv.natCast p _).pow B) ((PDiv.natCast p _).pow C) h1 h2 h3

private lemma Gscale_step_pdiv (B C p n r q d t : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hdr : d < r) :
    PDiv p (r - d) (Gscale B C p n r q d t - Gscale B C p n r q (d + 1) (t / p)) := by
  set e := r - d
  have he : 1 ≤ e := by omega
  set M := n * p ^ (r - (d + 1))
  have hM1 : 1 ≤ M := by
    simp only [M]; have := pow_pos hp.pos (r - (d + 1)); nlinarith
  have hpow : p ^ (r - d) = p * p ^ (r - (d + 1)) := by
    have := pow_eq_mul_pow_sub_one p (r - d) (by omega)
    simpa [show r - d - 1 = r - (d + 1) by omega] using this
  have hNd : n * p ^ (r - d) = p * M := by simp only [M]; rw [hpow]; ring
  have hM_dvd : p ^ (e - 1) ∣ M := by
    simp only [M, e, show r - d - 1 = r - (d + 1) by omega]
    exact dvd_mul_left _ _
  have hu_div : (q * p ^ (r - d) + t / 2) / p = q * p ^ (r - (d + 1)) + (t / p) / 2 := by
    rw [hpow, show q * (p * p ^ (r - (d + 1))) = p * (q * p ^ (r - (d + 1))) by ring,
      Nat.mul_add_div hp.pos]
    congr 1
    rw [Nat.div_div_eq_div_mul, mul_comm 2 p, ← Nat.div_div_eq_div_mul]
  have hv_div : (2 * q * p ^ (r - d) + t) / p = 2 * q * p ^ (r - (d + 1)) + t / p := by
    rw [hpow, show 2 * q * (p * p ^ (r - (d + 1))) = p * (2 * q * p ^ (r - (d + 1))) by ring,
      Nat.mul_add_div hp.pos]
  simp only [Gscale]
  have h1 : PDiv p e
      ((((n * p ^ (r - d) - 1).choose (q * p ^ (r - d) + t / 2) : ℕ) : ℚ) ^ 2 -
        (((M - 1).choose (q * p ^ (r - (d + 1)) + (t / p) / 2) : ℕ) : ℚ) ^ 2) := by
    rw [hNd, ← hu_div]
    exact choose_sub_one_sq_pdiv hp he hM1 hM_dvd
  have h2 : PDiv p e
      ((((n * p ^ (r - d) + (q * p ^ (r - d) + t / 2)).choose
          (q * p ^ (r - d) + t / 2) : ℕ) : ℚ) ^ B -
        (((M + (q * p ^ (r - (d + 1)) + (t / p) / 2)).choose
          (q * p ^ (r - (d + 1)) + (t / p) / 2) : ℕ) : ℚ) ^ B) := by
    apply PDiv.pow_sub_pow hp (PDiv.natCast p _) (PDiv.natCast p _)
    rw [hNd, ← hu_div]
    exact choose_add_pdiv hp he hM_dvd
  have h3 : PDiv p e
      ((((2 * q * p ^ (r - d) + t).choose (n * p ^ (r - d)) : ℕ) : ℚ) ^ C -
        (((2 * q * p ^ (r - (d + 1)) + t / p).choose M : ℕ) : ℚ) ^ C) := by
    apply PDiv.pow_sub_pow hp (PDiv.natCast p _) (PDiv.natCast p _)
    rw [hNd, ← hv_div]
    exact choose_right_pdiv hp he hM_dvd
  exact PDiv.mul3_sub_mul3 hp ((PDiv.natCast p _).pow 2) ((PDiv.natCast p _).pow B)
    ((PDiv.natCast p _).pow B) ((PDiv.natCast p _).pow C) h1 h2 h3

private lemma sum_Ico_telesc (f : ℕ → ℚ) :
    ∀ r : ℕ, 1 ≤ r → (∑ d ∈ Finset.Ico 1 r, (f d - f (d + 1))) = f 1 - f r
  | 0, h => by omega
  | 1, _ => by simp
  | r + 2, _ => by
    have hIco : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), sum_Ico_telesc f (r + 1) (by omega)]
    ring

private lemma sum_Gscale_inv_sq_pdiv (B C p n r q : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p r (∑ s ∈ USet p 1 r,
      Gscale B C p n r q 1 (2 * s / p) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) := by
  have htelesc : ∀ s ∈ USet p 1 r,
      Gscale B C p n r q 1 (2 * s / p) =
        Gscale B C p n r q r (2 * s / p ^ r) +
          ∑ d ∈ Finset.Ico 1 r,
            (Gscale B C p n r q d (2 * s / p ^ d) -
              Gscale B C p n r q (d + 1) (2 * s / p ^ (d + 1))) := by
    intro s _
    have htel := sum_Ico_telesc (fun d => Gscale B C p n r q d (2 * s / p ^ d)) r hr
    simp only [pow_one] at htel
    linarith
  have hrew : (∑ s ∈ USet p 1 r,
        Gscale B C p n r q 1 (2 * s / p) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) =
      (∑ s ∈ USet p 1 r,
        Gscale B C p n r q r (2 * s / p ^ r) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) +
      ∑ d ∈ Finset.Ico 1 r,
        ∑ s ∈ USet p 1 r,
          (Gscale B C p n r q d (2 * s / p ^ d) -
            Gscale B C p n r q (d + 1) (2 * s / p ^ (d + 1))) *
            (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2 := by
    calc (∑ s ∈ USet p 1 r,
            Gscale B C p n r q 1 (2 * s / p) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2)
        = ∑ s ∈ USet p 1 r,
            (Gscale B C p n r q r (2 * s / p ^ r) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2 +
              (∑ d ∈ Finset.Ico 1 r,
                (Gscale B C p n r q d (2 * s / p ^ d) -
                  Gscale B C p n r q (d + 1) (2 * s / p ^ (d + 1))) *
                  (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [htelesc s hs, add_mul, Finset.sum_mul]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [hrew]
  -- Top term (d = r)
  have htop : PDiv p r (∑ s ∈ USet p 1 r,
      Gscale B C p n r q r (2 * s / p ^ r) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) := by
    have hfib : (∑ s ∈ USet p 1 r,
          Gscale B C p n r q r (2 * s / p ^ r) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) =
        ∑ t ∈ Finset.range 2,
          Gscale B C p n r q r t *
            ∑ s ∈ (USet p 1 r).filter (fun s => 2 * s / p ^ r = t),
              (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => 2 * s / p ^ r) (t := Finset.range 2)]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.mem_filter] at hs
        rw [hs.2]
      · intro s hs
        rw [Finset.mem_range]
        have hsm := mem_USet.mp hs
        rw [one_mul] at hsm
        exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr (by omega)
    rw [hfib]
    apply PDiv.sum hp
    intro t ht
    rw [Finset.mem_range] at ht
    have hinv := half_interval_inv_sq_pdiv (p := p) (r := r) (d := r) (q := q) (t := t)
      hp hp5 hr le_rfl (by simpa using ht)
    exact (Gscale_int B C p n r q r t).zero_mul hinv
  -- Intermediate terms (1 ≤ d < r)
  have hmid : PDiv p r (∑ d ∈ Finset.Ico 1 r,
      ∑ s ∈ USet p 1 r,
        (Gscale B C p n r q d (2 * s / p ^ d) -
          Gscale B C p n r q (d + 1) (2 * s / p ^ (d + 1))) *
          (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) := by
    apply PDiv.sum hp
    intro d hd
    simp only [Finset.mem_Ico] at hd
    have hfib : (∑ s ∈ USet p 1 r,
          (Gscale B C p n r q d (2 * s / p ^ d) -
            Gscale B C p n r q (d + 1) (2 * s / p ^ (d + 1))) *
            (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) =
        ∑ t ∈ Finset.range (2 * p ^ (r - d)),
          (Gscale B C p n r q d t - Gscale B C p n r q (d + 1) (t / p)) *
            ∑ s ∈ (USet p 1 r).filter (fun s => 2 * s / p ^ d = t),
              (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => 2 * s / p ^ d)
        (t := Finset.range (2 * p ^ (r - d)))]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.mem_filter] at hs
        have hdiv : 2 * s / p ^ (d + 1) = t / p := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul, hs.2]
        rw [hs.2, hdiv]
      · intro s hs
        rw [Finset.mem_range]
        have hsm := mem_USet.mp hs
        rw [one_mul] at hsm
        have hpr : p ^ r = p ^ (r - d) * p ^ d := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos d)).mpr (by rw [mul_assoc, ← hpr]; omega)
    rw [hfib]
    apply PDiv.sum hp
    intro t ht
    rw [Finset.mem_range] at ht
    have hstep := Gscale_step_pdiv B C p n r q d t hp hn hd.2
    have hinv := half_interval_inv_sq_pdiv (p := p) (r := r) (d := d) (q := q) (t := t)
      hp hp5 hd.1 (by omega) ht
    have hm := hstep.mul hinv
    rwa [Nat.sub_add_cancel (by omega : d ≤ r)] at hm
  exact htop.add hp hmid

private lemma S_ndiv_pdiv (A B C p n r : ℕ) (hA : 2 ≤ A) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p (3 * r)
      (∑ k ∈ (Finset.Icc 1 (n * p ^ r)).filter (fun k => ¬ p ∣ k),
        (termVal A B C (n * p ^ r) k : ℚ)) := by
  by_cases hA3 : 3 ≤ A
  · apply PDiv.sum hp
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hrec : k * (n * p ^ r).choose k = (n * p ^ r) * (n * p ^ r - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n * p ^ r - 1) (k - 1)
      have h1 : n * p ^ r - 1 + 1 = n * p ^ r :=
        Nat.sub_add_cancel (by have := pow_pos hp.pos r; nlinarith)
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this
      linarith
    have hcop : Nat.Coprime (p ^ r) k := (coprime_of_not_dvd hp hk.2).symm.pow_left r
    have hpr_dvd : p ^ r ∣ (n * p ^ r).choose k := by
      apply hcop.dvd_of_dvd_mul_left
      rw [hrec]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have h3r_dvd : p ^ (3 * r) ∣ (n * p ^ r).choose k ^ A := by
      have h1 : p ^ (3 * r) ∣ (n * p ^ r).choose k ^ 3 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hpr_dvd 3
      exact dvd_trans h1 (pow_dvd_pow _ hA3)
    apply PDiv.natCast_pow_dvd
    simp only [termVal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3r_dvd _) _
  · have hA2 : A = 2 := by omega
    subst hA2
    -- Rewrite filter Icc 1 (n * p^r) as USet p n r, then split into n blocks of size p^r
    have hset : (Finset.Icc 1 (n * p ^ r)).filter (fun k => ¬ p ∣ k) = USet p n r := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet]
      constructor
      · rintro ⟨⟨_, hle⟩, hnd⟩
        have hne : k ≠ n * p ^ r := fun h => hnd (h ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) n)
        exact ⟨by omega, hnd⟩
      · rintro ⟨hlt, hnd⟩
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          exact hnd (hk0 ▸ dvd_zero p)
        exact ⟨⟨hk1, by omega⟩, hnd⟩
    rw [hset, sum_USet_split_blocks p n r hr]
    apply PDiv.sum hp
    intro q _
    -- Pull out (n * p^r)^2 from every term in block q
    have hpull : (∑ s ∈ USet p 1 r, (termVal 2 B C (n * p ^ r) (q * p ^ r + s) : ℚ)) =
        ((n * p ^ r : ℕ) : ℚ) ^ 2 *
          ∑ s ∈ USet p 1 r,
            ((((n * p ^ r - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
              (((n * p ^ r + (q * p ^ r + s) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ B *
              (((2 * (q * p ^ r + s)).choose (n * p ^ r) : ℕ) : ℚ) ^ C) *
              (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 := pos_of_mem_USet hs
      set k := q * p ^ r + s
      have hk1 : 1 ≤ k := by omega
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrec : k * (n * p ^ r).choose k = (n * p ^ r) * (n * p ^ r - 1).choose (k - 1) := by
        have := Nat.add_one_mul_choose_eq (n * p ^ r - 1) (k - 1)
        have h1 : n * p ^ r - 1 + 1 = n * p ^ r :=
          Nat.sub_add_cancel (by have := pow_pos hp.pos r; nlinarith)
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this
        linarith
      have hrecQ : (k : ℚ) * (((n * p ^ r).choose k : ℕ) : ℚ) =
          ((n * p ^ r : ℕ) : ℚ) * (((n * p ^ r - 1).choose (k - 1) : ℕ) : ℚ) := by
        exact_mod_cast hrec
      have hch : (((n * p ^ r).choose k : ℕ) : ℚ) =
          ((n * p ^ r : ℕ) : ℚ) * (((n * p ^ r - 1).choose (k - 1) : ℕ) : ℚ) * (k : ℚ)⁻¹ := by
        field_simp [hk0]
        linarith
      simp only [termVal, Nat.cast_mul, Nat.cast_pow]
      rw [hch]
      push_cast
      ring
    rw [hpull]
    have hN2 : PDiv p (2 * r) (((n * p ^ r : ℕ) : ℚ) ^ 2) := by
      have h1 : PDiv p r ((n * p ^ r : ℕ) : ℚ) := PDiv.natCast_pow_dvd (dvd_mul_left _ _)
      exact h1.pow 2
    have hblk : PDiv p r (∑ s ∈ USet p 1 r,
        ((((n * p ^ r - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
          (((n * p ^ r + (q * p ^ r + s) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ B *
          (((2 * (q * p ^ r + s)).choose (n * p ^ r) : ℕ) : ℚ) ^ C) *
          (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) := by
      have hdiff : PDiv p r
          ((∑ s ∈ USet p 1 r,
              ((((n * p ^ r - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
                (((n * p ^ r + (q * p ^ r + s) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ B *
                (((2 * (q * p ^ r + s)).choose (n * p ^ r) : ℕ) : ℚ) ^ C) *
                (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) -
            ∑ s ∈ USet p 1 r,
              Gscale B C p n r q 1 (2 * s / p) * (((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        apply PDiv.sum hp
        intro s hs
        rw [← sub_mul]
        have hsm := mem_USet.mp hs
        have hnd : ¬ p ∣ (q * p ^ r + s) := by
          intro hd
          exact hsm.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q)).mp hd)
        have hinv : PDiv p 0 ((((q * p ^ r + s : ℕ) : ℚ)⁻¹) ^ 2) :=
          (PDiv.inv_nat_coprime (coprime_of_not_dvd hp hnd)).pow 2
        exact (Gscale_base_pdiv B C p n r q s hp hn hr hs).mul_zero hinv
      simpa using hdiff.add hp (sum_Gscale_inv_sq_pdiv B C p n r q hp hp5 hn hr)
    have hm := hN2.mul hblk
    rwa [show 2 * r + r = 3 * r by omega] at hm

-- ============================================================
-- Step 13: Combine S_div and S_ndiv
-- ============================================================

private lemma main_proof (A B C : ℕ) (hA : 2 ≤ A) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (OMA.S_oeis_a352653.S A B C (n * p ^ r) : ℤ) ≡
      (OMA.S_oeis_a352653.S A B C (n * p ^ (r - 1)) : ℤ) [ZMOD (p : ℤ) ^ (3 * r)] := by
  rw [Int.modEq_iff_dvd]
  suffices h : PDiv p (3 * r)
      ((((OMA.S_oeis_a352653.S A B C (n * p ^ r) : ℤ) -
        (OMA.S_oeis_a352653.S A B C (n * p ^ (r - 1)) : ℤ)) : ℤ) : ℚ) by
    have hdvd := PDiv.int_dvd_of_pdiv hp h
    have hneg : (p : ℤ) ^ (3 * r) ∣
        -((OMA.S_oeis_a352653.S A B C (n * p ^ r) : ℤ) -
          (OMA.S_oeis_a352653.S A B C (n * p ^ (r - 1)) : ℤ)) := dvd_neg.mpr hdvd
    simpa using hneg
  have hS_eq : ∀ N : ℕ, (OMA.S_oeis_a352653.S A B C N : ℚ) =
      ∑ k ∈ Finset.Icc 1 N, (termVal A B C N k : ℚ) := by
    intro N; simp [OMA.S_oeis_a352653.S, termVal]
  have hsplit : (∑ k ∈ Finset.Icc 1 (n * p ^ r), (termVal A B C (n * p ^ r) k : ℚ)) =
      (∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ r) (p * u) : ℚ)) +
        ∑ k ∈ (Finset.Icc 1 (n * p ^ r)).filter (fun k => ¬ p ∣ k),
          (termVal A B C (n * p ^ r) k : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n * p ^ r)) (fun k => p ∣ k)]
    congr 1
    refine Finset.sum_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rcases hk.2 with ⟨u, rfl⟩
      have hu1 : 1 ≤ u := by nlinarith [hp.pos]
      have hdiv : p * u / p = u := Nat.mul_div_cancel_left u hp.pos
      have hN : n * p ^ r = p * (n * p ^ (r - 1)) := by
        rw [pow_eq_mul_pow_sub_one p r hr]; ring
      rw [hdiv]
      exact ⟨hu1, by nlinarith [hp.pos]⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      have h1 := Nat.mul_div_cancel' ha.2
      have h2 := Nat.mul_div_cancel' hb.2
      linarith [congrArg (p * ·) hab]
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      have hN : n * p ^ r = p * (n * p ^ (r - 1)) := by
        rw [pow_eq_mul_pow_sub_one p r hr]; ring
      refine ⟨p * u, ?_, Nat.mul_div_cancel_left u hp.pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith [hp.two_le], by nlinarith [hp.pos]⟩, ⟨u, rfl⟩⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      rw [Nat.mul_div_cancel' hk.2]
  push_cast
  rw [hS_eq, hS_eq, hsplit]
  have hrew : ((∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ r) (p * u) : ℚ)) +
        ∑ k ∈ (Finset.Icc 1 (n * p ^ r)).filter (fun k => ¬ p ∣ k),
          (termVal A B C (n * p ^ r) k : ℚ)) -
      ∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ (r - 1)) u : ℚ) =
      ((∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ r) (p * u) : ℚ)) -
        ∑ u ∈ Finset.Icc 1 (n * p ^ (r - 1)), (termVal A B C (n * p ^ (r - 1)) u : ℚ)) +
      ∑ k ∈ (Finset.Icc 1 (n * p ^ r)).filter (fun k => ¬ p ∣ k),
        (termVal A B C (n * p ^ r) k : ℚ) := by ring
  rw [hrew]
  exact (S_div_pdiv A B C p n r hA hp hp5 hn hr).add hp (S_ndiv_pdiv A B C p n r hA hp hp5 hn hr)

end OeisA352653Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352653.main :=
  fun A B C hA p hp hp5 n r hn hr => OeisA352653Proof.main_proof A B C hA p hp hp5 n r hn hr
