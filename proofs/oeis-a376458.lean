import OMAStatements.S_oeis_a376458
import Mathlib

-- Credit: Daniel Whorlow (@draonbioetl)

/-!
# Proof of OEIS A376458 (Peter Bala's three supercongruence conjectures)

For `T(n, k) = ∑_{i=0}^k C(n, i)^2 * C(n + k - i, k - i)` (A108625) and
`a(n) = ∑_{k=0}^n (-1)^(n + k) * C(n, k) * C(n + k, k) * T(n - 1, n - k)`,
we prove all three conjectured supercongruences:
1. `a(n * p^r) ≡ a(n * p^(r - 1)) [ZMOD p^(3 * r)]` for all primes `p ≥ 5` and `n, r ≥ 1`.
2. `a(p) ≡ a(1) [ZMOD p^5]` for all primes `p ≥ 7`.
3. `a(p^r) ≡ a(p^(r - 1)) [ZMOD p^(3 * r + 3)]` for all primes `p ≥ 5` and `r ≥ 2`.

Proof outline:
1. Closed single-sum reduction (`a_eq_sum`): Vandermonde's identity gives
   `T(m, k) = ∑_{j=0}^m C(m, j) * C(m + j, j) * C(k, j)`, and binomial forward differences
   simplify `a(n)` (for `n ≥ 1`) to
   `a(n) = ∑_{j=0}^{n-1} (-1)^j * C(n, j)^2 * C(n - 1, j) * C(n - 1 + j, j)`.
2. Part 1 (`p^(3r)` for general `n, r ≥ 1`, `p ≥ 5`): holds term-by-term. Non-multiples of `p`
   carry `p^(3r) ∣ C(N, j)^2 * C(N - 1 + j, j)`; multiples `j = p*u` carry `p^(3*(r-1-x))` in
   the base term times `p^(2*x + r + 2)` from Kazandzidis's theorem, totaling `p^(4r - 1 - x) ≥ p^(3r)`.
3. Part 2 (`a(p) ≡ 1 [ZMOD p^5]` for `p ≥ 7`): expanding
   `f(p, j) = (p^3 / j^3) * (1 - p/j) * ∏_{t=1}^{j-1} (1 - p/t)^3 (1 + p/t)` to `O(p^5)` reduces
   the sum to `wolstenholme_H3`, `sum_inv_pow4_mod_p`, and `sum_H_div_cube`.
4. Part 3 (`a(p^r) ≡ a(p^(r - 1)) [ZMOD p^(3r + 3)]` for `p ≥ 5, r ≥ 2`): split into `S_ndiv`
   and `S_div`, each separately `PDiv p (3*r + 3)`.
   - `S_ndiv`: pulling out `p^(3r)` reduces to `PDiv p 3`. For `r ≥ 3`, telescoping across
     `p^d`-intervals with `sum_USet_inv_pow_odd` yields `PDiv p r`. For `r = 2`, the `O(p^2)`
     remainder is constant across blocks `u ∈ range p` mod `p`, and the leading sum cancels via
     `2 H_3 ≡ -3 p H_4 (mod p^2)` and `∑_{u=0}^{p-1} (2u + 1) H_u = p^2 H_1 - p(p - 1)/2`.
   - `S_div`: stratified by `v = padicValNat p u`. Terms with `v + 3 ≤ r - 1` satisfy
     `PDiv p (3r + 3)` term-by-term; `v = r - 3` (`r ≥ 3`) reduces via Kazandzidis to
     `E1_cong_general` and `∑_{m ∈ USet p 1 2} 1/m`; `v = r - 2` reduces via Kazandzidis to
     `f(p, m)` times `-2 p^r E1 - 2 p^(2r) E2`, handled by `E1_cong_v0` (`r = 2`) and
     `E1_cong_general` (`r ≥ 3`) with `wolstenholme_H1`, `sum_USet_inv_sq`, `sum_H_div_self`,
     and `A1_pdiv_one`.
-/

namespace OeisA376458Proof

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

private lemma sum_inv_pow4_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4) := by
  have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
  apply sum_USet_inv_pow_zmod hp (le_refl 1)
  suffices h : ∀ k : ℕ, p = k → ∀ [NeZero k],
      (∑ u : (ZMod k)ˣ, (((u⁻¹ : (ZMod k)ˣ) : ZMod k) ^ 4)) = 0 from h (p ^ 1) (pow_one p).symm
  rintro _ rfl _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set S : ZMod p := ∑ u : (ZMod p)ˣ, (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 4)
  have hshift : ((g : ZMod p) ^ 4) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => g⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => mul_left_cancel h)
      (fun u _ => ⟨g * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have hg4_ne : (g : ZMod p) ^ 4 ≠ 1 := by
    intro h1
    have hu1 : g ^ 4 = 1 := by ext; simpa using h1
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsub : ((g : ZMod p) ^ 4 - 1) * S = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg4_ne)

private lemma wolstenholme_H1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) := by
  have hpair : (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) =
      ∑ s ∈ Finset.Ico 1 p, ((p - s : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun s _ => p - s)
      (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs => ⟨p - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
        rw [Finset.mem_Ico] at hs; omega⟩)
      (fun s hs => by rw [Finset.mem_Ico] at hs; rw [Nat.sub_sub_self (by omega)])
  have h2 : (2 : ℚ) * (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) =
      (p : ℚ) * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ p)
    field_simp [hs0, hps0]
    linarith
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  have hsq : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_USet_inv_sq hp hp5 (le_refl 1)
  have hdiff : PDiv p 1 ((∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹) +
      ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ p)
    have hrew : ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹ + ((s : ℚ)⁻¹) ^ 2 =
        (p : ℚ) / (((s ^ 2 * (p - s) : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hps0]
      nlinarith
    rw [hrew]
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcps : Nat.Coprime (p - s) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact (PDiv.p p).div_nat_coprime ((hcs.pow_left 2).mul_left hcps)
  have hsum1 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹) := by
    have := hdiff.sub hp hsq
    simpa using this
  have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
  simpa using hp1.mul hsum1

private lemma wolstenholme_H3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 2 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) := by
  have hp5 : 5 ≤ p := by omega
  have hpair : (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) =
      ∑ s ∈ Finset.Ico 1 p, (((p - s : ℕ) : ℚ)⁻¹) ^ 3 := by
    refine Finset.sum_bij (fun s _ => p - s)
      (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs => ⟨p - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
        rw [Finset.mem_Ico] at hs; omega⟩)
      (fun s hs => by rw [Finset.mem_Ico] at hs; rw [Nat.sub_sub_self (by omega)])
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have h2 : (2 : ℚ) * (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) =
      (p : ℚ) * ∑ s ∈ Finset.Ico 1 p,
        (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
          (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ))) := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : s ≤ p)
    push_cast
    field_simp [hs0, hps0]
    rw [hsub]; ring
  rw [Nat.cast_ofNat, h2]
  have h4 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  have hdiff : PDiv p 1
      ((∑ s ∈ Finset.Ico 1 p,
          (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
            (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ)))) +
        3 * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : s ≤ p)
    have hrew : (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
          (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ))) + 3 * ((s : ℚ)⁻¹) ^ 4 =
        (p : ℚ) * (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2) /
          (((s ^ 4 * (p - s) ^ 3 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hps0]
      rw [hsub]; ring
    rw [hrew]
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcps : Nat.Coprime (p - s) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hnum : PDiv p 1 ((p : ℚ) * (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2)) := by
      have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
      have hpoly : PDiv p 0 (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2) :=
        PDiv.of_int_eq (3 * (p : ℤ) ^ 2 - 8 * (p : ℤ) * (s : ℤ) + 6 * (s : ℤ) ^ 2) (by push_cast; ring)
      exact hp1.mul_zero hpoly
    exact hnum.div_nat_coprime ((hcs.pow_left 4).mul_left (hcps.pow_left 3))
  have hsum1 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p,
      (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
        (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ)))) := by
    have h34 : PDiv p 1 (3 * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) :=
      (PDiv.intCast p 3).zero_mul h4
    simpa using hdiff.sub hp h34
  have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
  simpa using hp1.mul hsum1

private lemma two_mul_sum_Ico_triangular (f : ℕ → ℚ) (n : ℕ) :
    2 * (∑ m ∈ Finset.Ico 1 n, f m * (∑ j ∈ Finset.Ico 1 m, f j)) =
      (∑ m ∈ Finset.Ico 1 n, f m) ^ 2 - ∑ m ∈ Finset.Ico 1 n, (f m) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      linear_combination ih

private lemma sum_H_div_self {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) / (m : ℚ)) := by
  have hrew : (∑ m ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) / (m : ℚ)) =
      ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹ * (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, two_mul_sum_Ico_triangular (fun j => (j : ℚ)⁻¹) p]
  have hH1 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) :=
    (wolstenholme_H1 hp hp5).mono (by omega)
  have hH2 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_USet_inv_sq hp hp5 (le_refl 1)
  exact ((hH1.pow 2).mono (by omega)).sub hp hH2

private lemma sum_H_div_cube {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ k ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹) / ((k : ℚ) ^ 3)) := by
  have hp5 : 5 ≤ p := by omega
  let H : ℕ → ℚ := fun k => ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹
  have hH_symm : ∀ k ∈ Finset.Ico 1 p, PDiv p 1 (H (p - k) - (H k + (k : ℚ)⁻¹)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsplit : H p = H (p - k) + ∑ j ∈ Finset.Ico (p - k) p, (j : ℚ)⁻¹ := by
      simp only [H]
      exact (Finset.sum_Ico_consecutive (fun j => (j : ℚ)⁻¹) (by omega) (by omega)).symm
    have htail : (∑ j ∈ Finset.Ico (p - k) p, (j : ℚ)⁻¹) =
        ∑ i ∈ Finset.Ico 1 (k + 1), ((p - i : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun i hi => ⟨p - i, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega), by
          rw [Finset.mem_Ico] at hi; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; congr 2; omega)
    have hHk1 : H k + (k : ℚ)⁻¹ = ∑ i ∈ Finset.Ico 1 (k + 1), (i : ℚ)⁻¹ := by
      simp only [H]
      exact (Finset.sum_Ico_succ_top (by omega : 1 ≤ k) (fun i => (i : ℚ)⁻¹)).symm
    have hrew : H (p - k) - (H k + (k : ℚ)⁻¹) =
        H p - ∑ i ∈ Finset.Ico 1 (k + 1), (((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹) := by
      rw [hHk1, Finset.sum_add_distrib, ← htail]
      linarith
    rw [hrew]
    have hHp : PDiv p 1 (H p) := (wolstenholme_H1 hp hp5).mono (by omega)
    refine hHp.sub hp (PDiv.sum hp _ _ fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi0 : ((p - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - i : ℕ) : ℚ) + (i : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : i ≤ p)
    have heq : ((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹ = (p : ℚ) / (((i * (p - i) : ℕ) : ℚ)) := by
      push_cast; field_simp [hi0, hpi0]; linarith
    rw [heq]
    have hci : Nat.Coprime i p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcpi : Nat.Coprime (p - i) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact (PDiv.p p).div_nat_coprime (hci.mul_left hcpi)
  have hpair : (∑ k ∈ Finset.Ico 1 p, H k / ((k : ℚ) ^ 3)) =
      ∑ k ∈ Finset.Ico 1 p, H (p - k) / (((p - k : ℕ) : ℚ) ^ 3) := by
    refine Finset.sum_bij (fun k _ => p - k)
      (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun k hk => ⟨p - k, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega), by
        rw [Finset.mem_Ico] at hk; omega⟩)
      (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Nat.sub_sub_self (by omega)])
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have h2 : (2 : ℚ) * (∑ k ∈ Finset.Ico 1 p, H k / ((k : ℚ) ^ 3)) =
      ∑ k ∈ Finset.Ico 1 p, (H k / ((k : ℚ) ^ 3) + H (p - k) / (((p - k : ℕ) : ℚ) ^ 3)) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
  rw [Nat.cast_ofNat, h2]
  have h4 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  have htot : PDiv p 1 ((∑ k ∈ Finset.Ico 1 p,
      (H k / ((k : ℚ) ^ 3) + H (p - k) / (((p - k : ℕ) : ℚ) ^ 3))) +
      ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
    rw [← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro k hk
    have hkm := Finset.mem_Ico.mp hk
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcpk : Nat.Coprime (p - k) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : k ≤ p)
    have hcube_inv : PDiv p 1 ((((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹) := by
      have heq : (((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹ =
          (p : ℚ) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) /
            (((k ^ 3 * (p - k) ^ 3 : ℕ) : ℚ)) := by
        push_cast; field_simp [hk0, hpk0]; rw [hsub_cast]; ring
      rw [heq]
      have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
      have hpoly : PDiv p 0 ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) :=
        PDiv.of_int_eq ((p : ℤ) ^ 2 - 3 * (p : ℤ) * (k : ℤ) + 3 * (k : ℤ) ^ 2) (by push_cast; ring)
      exact (hp1.mul_zero hpoly).div_nat_coprime ((hck.pow_left 3).mul_left (hcpk.pow_left 3))
    have hH0 : PDiv p 0 (H (p - k)) := by
      apply PDiv.sum hp
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))
    have hrew : H k / (k : ℚ) ^ 3 + H (p - k) / ((p - k : ℕ) : ℚ) ^ 3 + ((k : ℚ)⁻¹) ^ 4 =
        H (p - k) * ((((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹) -
          (H (p - k) - (H k + (k : ℚ)⁻¹)) / (((k ^ 3 : ℕ) : ℚ)) := by
      push_cast; field_simp [hk0, hpk0]; ring
    rw [hrew]
    exact (hH0.zero_mul hcube_inv).sub hp ((hH_symm k hk).div_nat_coprime (hck.pow_left 3))
  simpa using htot.sub hp h4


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

private lemma sum_two_mul_add_one (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1)) = (m : ℚ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_two_mul_add_one_mul_succ (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) =
      (m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma E1_cong_v0 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let A1 : ℚ := ∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹
    let A2 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹
    PDiv p 5 (2 * E1 p m - (p : ℚ) * A1 * (m : ℚ) ^ 2 +
      (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) := by
  intro A1 A2
  have hsplit : E1 p m = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico 1 p, ((p * i + j : ℕ) : ℚ)⁻¹ := by
    simp only [E1]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet, pow_one] at ht
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp.pos⟩
      by_contra h0
      exact ht.2 (Nat.dvd_of_mod_eq_zero (by omega))
    · intro a _ b _ hab
      have h1 : a / p = b / p := congrArg Prod.fst hab
      have h2 : a % p = b % p := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
      refine ⟨p * i + j, mem_USet.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [pow_one]
        calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ m * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd)
        omega
      · ext <;> dsimp
        · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
    · intro t _; dsimp; rw [Nat.div_add_mod]
  have h2E : 2 * E1 p m = ∑ i ∈ Finset.range m,
      ((p : ℚ) * (2 * (i : ℚ) + 1)) *
        ∑ j ∈ Finset.Ico 1 p,
          (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ))⁻¹ := by
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpair : (∑ j ∈ Finset.Ico 1 p, ((p * i + j : ℕ) : ℚ)⁻¹) =
        ∑ j ∈ Finset.Ico 1 p, ((p * i + (p - j) : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have h1 : ((p * i + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((p * i + (p - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
    field_simp [h1, h2]
    push_cast
    rw [hsub]; ring
  have hA1 : (p : ℚ) * A1 * (m : ℚ) ^ 2 =
      ∑ i ∈ Finset.range m, ((p : ℚ) * (2 * (i : ℚ) + 1)) * A1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_two_mul_add_one]; ring
  have hA2 : (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2) =
      ∑ i ∈ Finset.range m,
        ((p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) * A2 := by
    rw [← Finset.sum_mul]
    have : (∑ i ∈ Finset.range m, (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) =
        (p : ℚ) ^ 3 * ∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, sum_two_mul_add_one_mul_succ]; ring
  rw [h2E, hA1, hA2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro i _
  simp only [A1, A2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro j hj
  rw [Finset.mem_Ico] at hj
  set d : ℕ := j * (p - j)
  set D : ℕ := (p * i + j) * (p * i + (p - j))
  have hD_eq : (D : ℚ) = (d : ℚ) + (p : ℚ) ^ 2 * (i : ℚ) * ((i : ℚ) + 1) := by
    simp only [D, d]
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
    push_cast; rw [hsub]; ring
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hrew : (p : ℚ) * (2 * (i : ℚ) + 1) *
        (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ))⁻¹ -
      (p : ℚ) * (2 * (i : ℚ) + 1) * (((j * (p - j) : ℕ) : ℚ))⁻¹ +
      (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) *
        ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹ =
      (p : ℚ) ^ 5 * ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) /
        (((d ^ 2 * D : ℕ) : ℚ)) := by
    have hD_cast : (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ)) = (D : ℚ) := by
      simp only [D, Nat.cast_mul]
    rw [hD_cast]
    change (p : ℚ) * (2 * (i : ℚ) + 1) * (D : ℚ)⁻¹ -
      (p : ℚ) * (2 * (i : ℚ) + 1) * (d : ℚ)⁻¹ +
      (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) * ((d : ℚ) ^ 2)⁻¹ =
      (p : ℚ) ^ 5 * ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) /
        (((d ^ 2 * D : ℕ) : ℚ))
    push_cast
    field_simp [hd0, hD0]
    rw [hD_eq]; ring
  rw [hrew]
  have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcd : Nat.Coprime d p := hcj.mul_left hcpj
  have hcD : Nat.Coprime D p := by
    have hc1 : Nat.Coprime (p * i + j) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd); omega)
    have hc2 : Nat.Coprime (p * i + (p - j)) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd); omega)
    exact hc1.mul_left hc2
  have hpoly : PDiv p 0 ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) :=
    PDiv.of_int_eq ((2 * (i : ℤ) + 1) * ((i : ℤ) * ((i : ℤ) + 1)) ^ 2) (by push_cast; ring)
  exact ((PDiv.pow_p p 5).mul_zero hpoly).div_nat_coprime ((hcd.pow_left 2).mul_left hcD)

private lemma A1_pdiv_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹) := by
  have hrel : (p : ℚ) * (∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹) =
      2 * (∑ j ∈ Finset.Ico 1 p, (j : ℚ)⁻¹) := by
    have hpair : (∑ j ∈ Finset.Ico 1 p, (j : ℚ)⁻¹) =
        ∑ j ∈ Finset.Ico 1 p, ((p - j : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
    rw [two_mul, Finset.mul_sum]
    conv_rhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - j : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ p)
    push_cast; field_simp [hj0, hpj0]; linarith
  apply PDiv.cancel_p_pow (m := 1) hp
  rw [pow_one, hrel]
  exact (PDiv.intCast p 2).zero_mul (wolstenholme_H1 hp hp5)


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


private lemma pow_eq_mul_pow_sub_one (p r : ℕ) (hr : 1 ≤ r) :
    p ^ r = p * p ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ k => simp [pow_succ, mul_comm]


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


private lemma PDiv.pow_sub_pow {p k : ℕ} {a b : ℚ} (hp : p.Prime)
    (ha : PDiv p 0 a) (hb : PDiv p 0 b) (hab : PDiv p k (a - b)) :
    ∀ m : ℕ, PDiv p k (a ^ m - b ^ m)
  | 0 => by simp; exact PDiv.zero p k
  | m + 1 => by
    have ih := PDiv.pow_sub_pow hp ha hb hab m
    have hrew : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [hrew]
    exact (ha.zero_mul ih).add hp (hab.mul_zero (hb.pow m))


private lemma sum_Ico_telesc (f : ℕ → ℚ) :
    ∀ r : ℕ, 1 ≤ r → (∑ d ∈ Finset.Ico 1 r, (f d - f (d + 1))) = f 1 - f r
  | 0, h => by omega
  | 1, _ => by simp
  | r + 2, _ => by
    have hIco : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), sum_Ico_telesc f (r + 1) (by omega)]
    ring


-- ============================================================
-- Step 10: Single-sum reduction of OMA.S_oeis_a376458.a
-- ============================================================

private lemma choose_fwd_diff (d X Y : ℕ) (hd : d ≤ Y) :
    (∑ k ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k).choose Y : ℤ)) =
      (X.choose (Y - d) : ℤ) := by
  induction d generalizing X Y with
  | zero => simp
  | succ d ih =>
    have hY1 : 1 ≤ Y := by omega
    have hstep : (∑ k ∈ Finset.range (d + 2),
          (-1 : ℤ) ^ (d + 1 - k) * ((d + 1).choose k : ℤ) * ((X + k).choose Y : ℤ)) =
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k + 1).choose Y : ℤ)) -
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k).choose Y : ℤ)) := by
      rw [Finset.sum_range_succ']
      have hsplit : ∀ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ) * ((X + (k + 1)).choose Y : ℤ) =
          (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k + 1).choose Y : ℤ) +
          (-1 : ℤ) ^ (d - k) * (d.choose (k + 1) : ℤ) * ((X + k + 1).choose Y : ℤ) := by
        intro k _
        rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
        push_cast
        have : X + (k + 1) = X + k + 1 := by omega
        rw [this]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hshift : (∑ k ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - k) * (d.choose (k + 1) : ℤ) * ((X + k + 1).choose Y : ℤ)) +
          (-1 : ℤ) ^ (d + 1 - 0) * ((d + 1).choose 0 : ℤ) * ((X + 0).choose Y : ℤ) =
          -(∑ k ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k).choose Y : ℤ)) := by
        rw [Finset.sum_range_succ (fun k => (-1 : ℤ) ^ (d - k) * (d.choose (k + 1) : ℤ) * ((X + k + 1).choose Y : ℤ))]
        rw [Nat.choose_eq_zero_of_lt (by omega : d < d + 1)]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k).choose Y : ℤ))]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        have hneg : -(∑ k ∈ Finset.range d,
              (-1 : ℤ) ^ (d - (k + 1)) * (d.choose (k + 1) : ℤ) * ((X + (k + 1)).choose Y : ℤ) +
              (-1 : ℤ) ^ d * (X.choose Y : ℤ)) =
            (∑ k ∈ Finset.range d,
              (-1 : ℤ) ^ (d - k) * (d.choose (k + 1) : ℤ) * ((X + k + 1).choose Y : ℤ)) +
            (-1 : ℤ) ^ (d + 1) * (X.choose Y : ℤ) := by
          rw [neg_add, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            have hpow : (-1 : ℤ) ^ (d - k) = -((-1 : ℤ) ^ (d - (k + 1))) := by
              rw [show d - k = (d - (k + 1)) + 1 by omega, pow_succ]; ring
            rw [hpow, show X + (k + 1) = X + k + 1 by omega]; ring
          · rw [pow_succ]; ring
        linarith
      linarith
    rw [hstep, ← Finset.sum_sub_distrib]
    have hpascal : ∀ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k + 1).choose Y : ℤ) -
          (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k).choose Y : ℤ) =
        (-1 : ℤ) ^ (d - k) * (d.choose k : ℤ) * ((X + k).choose (Y - 1) : ℤ) := by
      intro k _
      have hp := Nat.choose_succ_succ (X + k) (Y - 1)
      have hYeq : Y - 1 + 1 = Y := by omega
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hYeq] at hp
      have hpZ : ((X + k + 1).choose Y : ℤ) = ((X + k).choose (Y - 1) : ℤ) + ((X + k).choose Y : ℤ) := by
        exact_mod_cast hp
      rw [hpZ]; ring
    rw [Finset.sum_congr rfl hpascal, ih X (Y - 1) (by omega), Nat.sub_sub, Nat.add_comm 1 d]

private lemma choose_vandermonde_range (a b c : ℕ) :
    (a + b).choose c = ∑ i ∈ Finset.range (c + 1), a.choose i * b.choose (c - i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => a.choose x * b.choose y) c]

private lemma T_eq_sum (m k : ℕ) :
    OMA.S_oeis_a376458.T m k =
      ∑ j ∈ Finset.range (m + 1), m.choose j * (m + j).choose j * k.choose j := by
  set L := min m k
  have hL_m : L ≤ m := Nat.min_le_left m k
  have hL_k : L ≤ k := Nat.min_le_right m k
  have hrhs_trim : (∑ j ∈ Finset.range (m + 1), m.choose j * (m + j).choose j * k.choose j) =
      ∑ j ∈ Finset.range (L + 1), m.choose j * (m + j).choose j * k.choose j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j hj hnot
    rw [Finset.mem_range] at hj hnot
    have hkj : k < j := by omega
    rw [Nat.choose_eq_zero_of_lt hkj, mul_zero]
  have hlhs_trim : OMA.S_oeis_a376458.T m k =
      ∑ i ∈ Finset.range (L + 1), m.choose i ^ 2 * (m + k - i).choose (k - i) := by
    simp only [OMA.S_oeis_a376458.T]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i hi hnot
    rw [Finset.mem_range] at hi hnot
    have hmi : m < i := by omega
    rw [Nat.choose_eq_zero_of_lt hmi]; simp
  rw [hrhs_trim, hlhs_trim]
  have hexp : (∑ j ∈ Finset.range (L + 1), m.choose j * (m + j).choose j * k.choose j) =
      ∑ j ∈ Finset.range (L + 1), ∑ i ∈ Finset.range (L + 1),
        m.choose j * k.choose j * (m.choose i * j.choose i) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hvand : (m + j).choose j = ∑ i ∈ Finset.range (L + 1), m.choose i * j.choose i := by
      rw [choose_vandermonde_range m j j]
      have hsym : ∀ i ∈ Finset.range (j + 1), m.choose i * j.choose (j - i) = m.choose i * j.choose i := by
        intro i hi; rw [Finset.mem_range] at hi; rw [Nat.choose_symm (by omega)]
      rw [Finset.sum_congr rfl hsym]
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro i _ hnot
      rw [Finset.mem_range] at hnot
      rw [show j.choose i = 0 from Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    rw [hvand, show m.choose j * (∑ i ∈ Finset.range (L + 1), m.choose i * j.choose i) * k.choose j =
      (m.choose j * k.choose j) * ∑ i ∈ Finset.range (L + 1), m.choose i * j.choose i by ring]
    rw [Finset.mul_sum]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hreord : (∑ j ∈ Finset.range (L + 1), m.choose j * k.choose j * (m.choose i * j.choose i)) =
      m.choose i ^ 2 * ∑ t ∈ Finset.range (k - i + 1), (m - i).choose t * k.choose (k - i - t) := by
    rw [Finset.mul_sum]
    have hsplit : (∑ j ∈ Finset.range (L + 1), m.choose j * k.choose j * (m.choose i * j.choose i)) =
        ∑ t ∈ Finset.range (L - i + 1),
          m.choose (i + t) * k.choose (i + t) * (m.choose i * (i + t).choose i) := by
      have hsub : (∑ j ∈ Finset.range (L + 1), m.choose j * k.choose j * (m.choose i * j.choose i)) =
          ∑ j ∈ Finset.Ico i (L + 1), m.choose j * k.choose j * (m.choose i * j.choose i) := by
        symm
        refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega) ?_
        intro j hj hnot
        simp only [Finset.mem_range, Finset.mem_Ico] at hj hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : j < i), mul_zero, mul_zero]
      rw [hsub]
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro t ht; rw [Finset.mem_range] at ht
        refine ⟨i + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Ico] at hj; rw [Nat.add_sub_of_le hj.1]
    rw [hsplit]
    have hsub2 : (∑ t ∈ Finset.range (L - i + 1),
          m.choose (i + t) * k.choose (i + t) * (m.choose i * (i + t).choose i)) =
        ∑ t ∈ Finset.range (k - i + 1),
          m.choose i ^ 2 * ((m - i).choose t * k.choose (k - i - t)) := by
      have hterm : ∀ t ∈ Finset.range (L - i + 1),
          m.choose (i + t) * k.choose (i + t) * (m.choose i * (i + t).choose i) =
          m.choose i ^ 2 * ((m - i).choose t * k.choose (k - i - t)) := by
        intro t ht
        rw [Finset.mem_range] at ht
        have hcm : m.choose (i + t) * (i + t).choose i = m.choose i * (m - i).choose t := by
          have := Nat.choose_mul (n := m) (k := i + t) (s := i) (by omega)
          simpa [Nat.add_sub_cancel_left] using this
        have hck : k.choose (i + t) = k.choose (k - i - t) := by
          rw [← Nat.choose_symm (by omega : i + t ≤ k)]
          congr 1; omega
        rw [hck]
        calc m.choose (i + t) * k.choose (k - i - t) * (m.choose i * (i + t).choose i)
            = (m.choose (i + t) * (i + t).choose i) * (m.choose i * k.choose (k - i - t)) := by ring
          _ = (m.choose i * (m - i).choose t) * (m.choose i * k.choose (k - i - t)) := by rw [hcm]
          _ = m.choose i ^ 2 * ((m - i).choose t * k.choose (k - i - t)) := by ring
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro t ht hnot
      rw [Finset.mem_range] at ht hnot
      have hmt : m - i < t := by omega
      rw [Nat.choose_eq_zero_of_lt hmt]; simp
    exact hsub2
  rw [hreord, ← choose_vandermonde_range (m - i) k (k - i)]
  congr 1; congr 1; omega

private def f58 (N j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (N.choose j : ℤ) ^ 2 * ((N - 1).choose j : ℤ) * ((N - 1 + j).choose j : ℤ)

private lemma a_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a376458.a n = ∑ j ∈ Finset.range n, f58 n j := by
  simp only [OMA.S_oeis_a376458.a]
  have hexp : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + k) * ((n.choose k * (n + k).choose k * OMA.S_oeis_a376458.T (n - 1) (n - k) : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n,
        (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
          (((n - 1).choose j : ℤ) * ((n - 1 + j).choose j : ℤ) * ((n - k).choose j : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [T_eq_sum (n - 1) (n - k)]
    have hnm1 : n - 1 + 1 = n := by omega
    rw [hnm1]
    push_cast
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have htrim : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
          (((n - 1).choose j : ℤ) * ((n - 1 + j).choose j : ℤ) * ((n - k).choose j : ℤ))) =
      ∑ k ∈ Finset.range (n - j + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - 1).choose j : ℤ) * ((n - 1 + j).choose j : ℤ) *
          ((-1 : ℤ) ^ (n - j - k) * ((n - j).choose k : ℤ) * ((n + k).choose n : ℤ)) := by
    have hsub : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
            (((n - 1).choose j : ℤ) * ((n - 1 + j).choose j : ℤ) * ((n - k).choose j : ℤ))) =
        ∑ k ∈ Finset.range (n - j + 1),
          (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
            (((n - 1).choose j : ℤ) * ((n - 1 + j).choose j : ℤ) * ((n - k).choose j : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : n - k < j)]; simp
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hcm : n.choose k * (n - k).choose j = n.choose j * (n - j).choose k := by
      have h1 := Nat.choose_mul (n := n) (k := k + j) (s := k) (by omega)
      have h2 := Nat.choose_mul (n := n) (k := j + k) (s := j) (by omega)
      have h1' : n.choose (k + j) * (k + j).choose k = n.choose k * (n - k).choose j := by
        simpa [Nat.add_sub_cancel_left] using h1
      have h2' : n.choose (j + k) * (j + k).choose j = n.choose j * (n - j).choose k := by
        simpa [Nat.add_sub_cancel_left] using h2
      have hsym : (j + k).choose k = (j + k).choose j := by
        rw [Nat.choose_symm_add]
      rw [← h1', ← h2', Nat.add_comm k j, hsym]
    have hcmZ : (n.choose k : ℤ) * ((n - k).choose j : ℤ) = (n.choose j : ℤ) * ((n - j).choose k : ℤ) := by
      exact_mod_cast hcm
    have hsym_nk : (n + k).choose k = (n + k).choose n := by
      rw [← Nat.choose_symm (by omega : n ≤ n + k), Nat.add_sub_cancel_left]
    have hsign : (-1 : ℤ) ^ (n + k) = (-1 : ℤ) ^ j * (-1 : ℤ) ^ (n - j - k) := by
      rw [← pow_add]
      have hdiff : n + k = (j + (n - j - k)) + 2 * k := by omega
      rw [hdiff, pow_add, pow_mul]; norm_num
    rw [hsym_nk, hsign]
    calc (-1 : ℤ) ^ j * (-1 : ℤ) ^ (n - j - k) * (n.choose k : ℤ) * ((n + k).choose n : ℤ) *
            (((n - 1).choose j : ℤ) * ((n - 1 + j).choose j : ℤ) * ((n - k).choose j : ℤ))
        = (-1 : ℤ) ^ j * ((n.choose k : ℤ) * ((n - k).choose j : ℤ)) * ((n - 1).choose j : ℤ) *
            ((n - 1 + j).choose j : ℤ) * ((-1 : ℤ) ^ (n - j - k) * ((n + k).choose n : ℤ)) := by ring
      _ = (-1 : ℤ) ^ j * ((n.choose j : ℤ) * ((n - j).choose k : ℤ)) * ((n - 1).choose j : ℤ) *
            ((n - 1 + j).choose j : ℤ) * ((-1 : ℤ) ^ (n - j - k) * ((n + k).choose n : ℤ)) := by rw [hcmZ]
      _ = _ := by ring
  rw [htrim, ← Finset.mul_sum, choose_fwd_diff (n - j) n n (by omega)]
  have hsub : n - (n - j) = j := by omega
  rw [hsub]
  simp only [f58]
  ring

-- ============================================================
-- Step 11: Product and ratio formulas for f58
-- ============================================================

private lemma f58_zero (N : ℕ) : f58 N 0 = 1 := by
  simp [f58]

private lemma choose_add_sub_one_eq_mul_div (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) :
    (((N - 1 + j).choose j : ℕ) : ℚ) =
      ((N : ℚ) / (j : ℚ)) * (((N + (j - 1)).choose (j - 1) : ℕ) : ℚ) := by
  have hrec : j * (N - 1 + j).choose j = N * (N + (j - 1)).choose (j - 1) := by
    have := Nat.choose_succ_right_eq (N - 1 + j) (j - 1)
    have h1 : j - 1 + 1 = j := by omega
    have h2 : N - 1 + j - (j - 1) = N := by omega
    have h3 : N - 1 + j = N + (j - 1) := by omega
    rw [h1, h2] at this
    rw [mul_comm, this, h3, mul_comm]
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrecQ : (j : ℚ) * (((N - 1 + j).choose j : ℕ) : ℚ) =
      (N : ℚ) * (((N + (j - 1)).choose (j - 1) : ℕ) : ℚ) := by exact_mod_cast hrec
  field_simp [hj0]
  linarith

private lemma f58_eq_prod (N j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N) :
    (f58 N j : ℚ) =
      ((N : ℚ) ^ 3 / (j : ℚ) ^ 3) * (1 - (N : ℚ) / (j : ℚ)) *
        ∏ t ∈ Finset.Icc 1 (j - 1),
          ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ))) := by
  have hN1 : 1 ≤ N := by omega
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : ((N.choose j : ℕ) : ℚ) =
      ((N : ℚ) / (j : ℚ)) * (((N - 1).choose (j - 1) : ℕ) : ℚ) := by
    have hrec : j * N.choose j = N * (N - 1).choose (j - 1) := by
      have := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
      rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at this
      linarith
    have hrecQ : (j : ℚ) * ((N.choose j : ℕ) : ℚ) =
        (N : ℚ) * (((N - 1).choose (j - 1) : ℕ) : ℚ) := by exact_mod_cast hrec
    field_simp [hj0]; linarith
  have hc2 : (((N - 1).choose (j - 1) : ℕ) : ℚ) =
      (-1 : ℚ) ^ (j - 1) * ∏ t ∈ Finset.Icc 1 (j - 1), (1 - (N : ℚ) / (t : ℚ)) := by
    rw [choose_sub_one_eq_prod N (j - 1) (by omega)]
    have hrew : ∀ t ∈ Finset.Icc 1 (j - 1),
        ((N : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (N : ℚ) / (t : ℚ)) := by
      intro t ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
      field_simp [ht0]; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  have hc3 : (((N - 1).choose j : ℕ) : ℚ) =
      (-1 : ℚ) ^ j * (1 - (N : ℚ) / (j : ℚ)) *
        ∏ t ∈ Finset.Icc 1 (j - 1), (1 - (N : ℚ) / (t : ℚ)) := by
    rw [choose_sub_one_eq_prod N j hjN]
    have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hrew_j : ((N : ℚ) - (j : ℚ)) / (j : ℚ) = (-1 : ℚ) * (1 - (N : ℚ) / (j : ℚ)) := by
      field_simp [hj0]; ring
    have hrew : ∀ t ∈ Finset.Icc 1 (j - 1),
        ((N : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (N : ℚ) / (t : ℚ)) := by
      intro t ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
      field_simp [ht0]; ring
    rw [hrew_j, Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hpow_j : (-1 : ℚ) ^ j = (-1 : ℚ) * (-1 : ℚ) ^ (j - 1) := by
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    rw [hpow_j, show j - 1 + 1 - 1 = j - 1 by omega]
    ring
  have hc4 : (((N - 1 + j).choose j : ℕ) : ℚ) =
      ((N : ℚ) / (j : ℚ)) * ∏ t ∈ Finset.Icc 1 (j - 1), (1 + (N : ℚ) / (t : ℚ)) := by
    rw [choose_add_sub_one_eq_mul_div N j hN1 hj1, choose_add_eq_prod N (j - 1)]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    field_simp [ht0]; ring
  simp only [f58, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [hc1, hc2, hc3, hc4]
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  have hsign : (-1 : ℚ) ^ j * ((-1 : ℚ) ^ (j - 1)) ^ 2 * (-1 : ℚ) ^ j = 1 := by
    have h1 : ((-1 : ℚ) ^ (j - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℚ) ^ j * ((-1 : ℚ) ^ (j - 1)) ^ 2 * (-1 : ℚ) ^ j
        = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * ((-1 : ℚ) ^ (j - 1)) ^ 2 := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  calc (-1 : ℚ) ^ j * ((N : ℚ) / (j : ℚ) * ((-1 : ℚ) ^ (j - 1) *
          ∏ t ∈ Finset.Icc 1 (j - 1), (1 - (N : ℚ) / (t : ℚ)))) ^ 2 *
        ((-1 : ℚ) ^ j * (1 - (N : ℚ) / (j : ℚ)) *
          ∏ t ∈ Finset.Icc 1 (j - 1), (1 - (N : ℚ) / (t : ℚ))) *
        ((N : ℚ) / (j : ℚ) * ∏ t ∈ Finset.Icc 1 (j - 1), (1 + (N : ℚ) / (t : ℚ)))
      = ((-1 : ℚ) ^ j * ((-1 : ℚ) ^ (j - 1)) ^ 2 * (-1 : ℚ) ^ j) *
          ((N : ℚ) ^ 3 / (j : ℚ) ^ 3) * (1 - (N : ℚ) / (j : ℚ)) *
          ((∏ t ∈ Finset.Icc 1 (j - 1), (1 - (N : ℚ) / (t : ℚ))) ^ 3 *
            ∏ t ∈ Finset.Icc 1 (j - 1), (1 + (N : ℚ) / (t : ℚ))) := by ring
    _ = _ := by rw [hsign, one_mul]

private lemma choose_sub_one_ratio (p M u : ℕ) (hp : p.Prime) (huM : u < M) :
    ((((p * M - 1).choose (p * u) : ℕ) : ℚ) / (((M - 1).choose u : ℕ) : ℚ)) =
      (((p * M).choose (p * u) : ℕ) : ℚ) / ((M.choose u : ℕ) : ℚ) := by
  have hid1 : M * (M - 1).choose u = (M - u) * M.choose u := by
    have h1 : M * (M - 1).choose (M - 1 - u) = (M - u) * M.choose (M - u) := by
      have := Nat.add_one_mul_choose_eq (M - 1) (M - 1 - u)
      have ha : M - 1 + 1 = M := by omega
      have hb : M - 1 - u + 1 = M - u := by omega
      rw [ha, hb] at this; linarith
    rw [Nat.choose_symm (by omega : u ≤ M - 1), Nat.choose_symm (by omega : u ≤ M)] at h1
    exact h1
  have hid2 : (p * M) * (p * M - 1).choose (p * u) = (p * M - p * u) * (p * M).choose (p * u) := by
    have hpu : p * u < p * M := Nat.mul_lt_mul_of_pos_left huM hp.pos
    have h1 : (p * M) * (p * M - 1).choose (p * M - 1 - p * u) =
        (p * M - p * u) * (p * M).choose (p * M - p * u) := by
      have := Nat.add_one_mul_choose_eq (p * M - 1) (p * M - 1 - p * u)
      have ha : p * M - 1 + 1 = p * M := by omega
      have hb : p * M - 1 - p * u + 1 = p * M - p * u := by omega
      rw [ha, hb] at this; linarith
    rw [Nat.choose_symm (by omega : p * u ≤ p * M - 1), Nat.choose_symm (by omega : p * u ≤ p * M)] at h1
    exact h1
  have h1Q : (M : ℚ) * (((M - 1).choose u : ℕ) : ℚ) =
      ((M - u : ℕ) : ℚ) * ((M.choose u : ℕ) : ℚ) := by exact_mod_cast hid1
  have h2Q : ((p * M : ℕ) : ℚ) * (((p * M - 1).choose (p * u) : ℕ) : ℚ) =
      ((p * M - p * u : ℕ) : ℚ) * (((p * M).choose (p * u) : ℕ) : ℚ) := by exact_mod_cast hid2
  have hden1 : (((M - 1).choose u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden2 : ((M.choose u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMu0 : ((M - u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_eq : ((p * M - p * u : ℕ) : ℚ) = (p : ℚ) * ((M - u : ℕ) : ℚ) := by
    rw [← Nat.mul_sub_left_distrib, Nat.cast_mul]
  rw [hsub_eq] at h2Q
  rw [div_eq_div_iff hden1 hden2]
  have hmul : (p : ℚ) * (M : ℚ) * ((M - u : ℕ) : ℚ) *
      ((((p * M - 1).choose (p * u) : ℕ) : ℚ) * ((M.choose u : ℕ) : ℚ)) =
      (p : ℚ) * (M : ℚ) * ((M - u : ℕ) : ℚ) *
      ((((p * M).choose (p * u) : ℕ) : ℚ) * (((M - 1).choose u : ℕ) : ℚ)) := by
    push_cast at h1Q h2Q ⊢
    linear_combination ((M - u : ℕ) : ℚ) * ((M.choose u : ℕ) : ℚ) * h2Q -
      (p : ℚ) * ((M - u : ℕ) : ℚ) * (((p * M).choose (p * u) : ℕ) : ℚ) * h1Q
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp0 hM0) hMu0) hmul

private lemma choose_add_sub_one_right_ratio (p M u : ℕ) (hp : p.Prime) (hM : 1 ≤ M) :
    ((((p * M - 1 + p * u).choose (p * u) : ℕ) : ℚ) / (((M - 1 + u).choose u : ℕ) : ℚ)) =
      (((p * (M + u)).choose (p * u) : ℕ) : ℚ) / (((M + u).choose u : ℕ) : ℚ) := by
  have hid1 : (M + u) * (M - 1 + u).choose u = M * (M + u).choose u := by
    have h1 := Nat.add_one_mul_choose_eq (M - 1 + u) (M - 1)
    have ha : M - 1 + u + 1 = M + u := by omega
    have hb : M - 1 + 1 = M := by omega
    rw [ha, hb] at h1
    rw [← Nat.choose_symm (by omega : M - 1 ≤ M - 1 + u),
        ← Nat.choose_symm (by omega : M ≤ M + u)] at h1
    have hc : M - 1 + u - (M - 1) = u := by omega
    have hd : M + u - M = u := by omega
    rw [hc, hd] at h1; linarith
  have hid2 : (p * (M + u)) * (p * M - 1 + p * u).choose (p * u) =
      (p * M) * (p * (M + u)).choose (p * u) := by
    have hpM : 1 ≤ p * M := by nlinarith [hp.pos]
    have h1 := Nat.add_one_mul_choose_eq (p * M - 1 + p * u) (p * M - 1)
    have ha : p * M - 1 + p * u + 1 = p * (M + u) := by rw [mul_add]; omega
    have hb : p * M - 1 + 1 = p * M := by omega
    rw [ha, hb] at h1
    rw [← Nat.choose_symm (by omega : p * M - 1 ≤ p * M - 1 + p * u),
        ← Nat.choose_symm (by rw [mul_add]; omega : p * M ≤ p * (M + u))] at h1
    have hc : p * M - 1 + p * u - (p * M - 1) = p * u := by omega
    have hd : p * (M + u) - p * M = p * u := by rw [mul_add]; omega
    rw [hc, hd] at h1; linarith
  have h1Q : ((M + u : ℕ) : ℚ) * (((M - 1 + u).choose u : ℕ) : ℚ) =
      (M : ℚ) * (((M + u).choose u : ℕ) : ℚ) := by exact_mod_cast hid1
  have h2Q : ((p * (M + u) : ℕ) : ℚ) * (((p * M - 1 + p * u).choose (p * u) : ℕ) : ℚ) =
      ((p * M : ℕ) : ℚ) * (((p * (M + u)).choose (p * u) : ℕ) : ℚ) := by exact_mod_cast hid2
  have hden1 : (((M - 1 + u).choose u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden2 : (((M + u).choose u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMu0 : ((M + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hden1 hden2]
  have hmul : (p : ℚ) * ((M + u : ℕ) : ℚ) * (M : ℚ) *
      ((((p * M - 1 + p * u).choose (p * u) : ℕ) : ℚ) * (((M + u).choose u : ℕ) : ℚ)) =
      (p : ℚ) * ((M + u : ℕ) : ℚ) * (M : ℚ) *
      ((((p * (M + u)).choose (p * u) : ℕ) : ℚ) * (((M - 1 + u).choose u : ℕ) : ℚ)) := by
    push_cast at h1Q h2Q ⊢
    linear_combination (M : ℚ) * (((M + u).choose u : ℕ) : ℚ) * h2Q -
      (p : ℚ) * (M : ℚ) * (((p * (M + u)).choose (p * u) : ℕ) : ℚ) * h1Q
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp0 hMu0) hM0) hmul

private lemma f58_ratio_eq (p M u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (huM : u < M) :
    (f58 (p * M) (p * u) : ℚ) =
      (f58 M u : ℚ) *
        (∏ t ∈ USet p u 1, (1 + ((-(p * M : ℤ) : ℚ)) / (t : ℚ))) ^ 3 *
        (∏ t ∈ USet p u 1, (1 + ((p * M : ℕ) : ℚ) / (t : ℚ))) := by
  have hM1 : 1 ≤ M := by omega
  set R1 : ℚ := (((p * M).choose (p * u) : ℕ) : ℚ) / ((M.choose u : ℕ) : ℚ)
  set R2 : ℚ := (((p * (M + u)).choose (p * u) : ℕ) : ℚ) / (((M + u).choose u : ℕ) : ℚ)
  have hR1_eq : R1 = ∏ t ∈ USet p u 1, (1 + ((-(p * M : ℤ) : ℚ)) / (t : ℚ)) := by
    have hne : ((M.choose u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp only [R1]
    rw [choose_p_mul_eq_choose_mul_prod p M u hp (by omega), mul_div_cancel_left₀ _ hne,
      prod_USet_pos_eq_neg p M u hp hp5 (by omega)]
  have hR2_eq : R2 = ∏ t ∈ USet p u 1, (1 + ((p * M : ℕ) : ℚ) / (t : ℚ)) := by
    have hne : (((M + u).choose u : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp only [R2]
    rw [choose_p_mul_eq_choose_mul_prod p (M + u) u hp (by omega), mul_div_cancel_left₀ _ hne,
      Nat.add_sub_cancel]
  rw [← hR1_eq, ← hR2_eq]
  have h1ne : ((M.choose u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2ne : (((M - 1).choose u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h3ne : (((M - 1 + u).choose u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc1 : (((p * M).choose (p * u) : ℕ) : ℚ) = ((M.choose u : ℕ) : ℚ) * R1 :=
    (mul_div_cancel₀ _ h1ne).symm
  have hc2 : (((p * M - 1).choose (p * u) : ℕ) : ℚ) = (((M - 1).choose u : ℕ) : ℚ) * R1 := by
    simp only [R1]; rw [← choose_sub_one_ratio p M u hp huM, mul_div_cancel₀ _ h2ne]
  have hc3 : (((p * M - 1 + p * u).choose (p * u) : ℕ) : ℚ) =
      (((M - 1 + u).choose u : ℕ) : ℚ) * R2 := by
    simp only [R2]; rw [← choose_add_sub_one_right_ratio p M u hp hM1, mul_div_cancel₀ _ h3ne]
  have hsign : (-1 : ℚ) ^ (p * u) = (-1 : ℚ) ^ u := by
    rw [pow_mul]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    rw [hp_odd.neg_one_pow]
  simp only [f58, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [hsign, hc1, hc2, hc3]
  ring

private lemma choose_add_sub_one_dvd_of_pow_dvd {p M u r : ℕ} (hp : p.Prime)
    (hM : p ^ (r - 1) ∣ M) (hM1 : 1 ≤ M) (hu1 : 1 ≤ u) :
    p ^ (r - 1 - min (padicValNat p u) (r - 1)) ∣ (M - 1 + u).choose u := by
  set x := min (padicValNat p u) (r - 1)
  by_cases hle : r - 1 ≤ padicValNat p u
  · have : r - 1 - x = 0 := by omega
    rw [this, pow_zero]; exact one_dvd _
  · have hx : x = padicValNat p u := by omega
    have hrec : u * (M - 1 + u).choose u = M * (M + (u - 1)).choose (u - 1) := by
      have := Nat.choose_succ_right_eq (M - 1 + u) (u - 1)
      have h1 : u - 1 + 1 = u := by omega
      have h2 : M - 1 + u - (u - 1) = M := by omega
      have h3 : M - 1 + u = M + (u - 1) := by omega
      rw [h1, h2] at this
      rw [mul_comm, this, h3, mul_comm]
    have : Fact p.Prime := ⟨hp⟩
    have hc_pos : (M - 1 + u).choose u ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hu0 : u ≠ 0 := by omega
    have hdvd_prod : p ^ (r - 1) ∣ u * (M - 1 + u).choose u := by
      rw [hrec]; exact dvd_mul_of_dvd_left hM _
    have hv_prod : r - 1 ≤ padicValNat p (u * (M - 1 + u).choose u) :=
      (padicValNat_dvd_iff_le (mul_ne_zero hu0 hc_pos)).mp hdvd_prod
    rw [padicValNat.mul hu0 hc_pos] at hv_prod
    exact (padicValNat_dvd_iff_le hc_pos).mpr (by omega)

private lemma f58_base_pdiv {p M u r : ℕ} (hp : p.Prime)
    (hM : p ^ (r - 1) ∣ M) (hu1 : 1 ≤ u) (huM : u < M) :
    PDiv p (3 * (r - 1 - min (padicValNat p u) (r - 1))) (f58 M u : ℚ) := by
  set d := r - 1 - min (padicValNat p u) (r - 1)
  have h1 : p ^ d ∣ M.choose u := choose_dvd_of_pow_dvd hp hM hu1 (by omega)
  have h2 : p ^ d ∣ (M - 1 + u).choose u := choose_add_sub_one_dvd_of_pow_dvd hp hM (by omega) hu1
  have h3 : p ^ (3 * d) ∣ M.choose u ^ 2 * (M - 1 + u).choose u := by
    rw [show 3 * d = 2 * d + d by omega, pow_add, show 2 * d = d * 2 by omega, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd h1 2) h2
  have h3Z : (p : ℤ) ^ (3 * d) ∣ f58 M u := by
    rcases h3 with ⟨k, hk⟩
    refine ⟨(-1 : ℤ) ^ u * ((M - 1).choose u : ℤ) * (k : ℤ), ?_⟩
    have hkZ : (M.choose u : ℤ) ^ 2 * ((M - 1 + u).choose u : ℤ) = (p : ℤ) ^ (3 * d) * (k : ℤ) := by
      exact_mod_cast hk
    simp only [f58]
    linear_combination (-1 : ℤ) ^ u * ((M - 1).choose u : ℤ) * hkZ
  exact PDiv.intCast_pow_dvd h3Z

-- ============================================================
-- Step 12: Conjecture 1 — a(n * p^r) ≡ a(n * p^(r-1)) [ZMOD p^(3r)]
-- ============================================================

private lemma f58_div_step_pdiv {p M u r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M) (hu1 : 1 ≤ u) (huM : u < M) :
    PDiv p (3 * (r - 1 - min (padicValNat p u) (r - 1)) +
        (2 * min (padicValNat p u) (r - 1) + (r - 1) + 3))
      ((f58 (p * M) (p * u) : ℚ) - (f58 M u : ℚ)) := by
  set x := min (padicValNat p u) (r - 1)
  set y := r - 1
  have hxy : x ≤ y := Nat.min_le_right _ _
  have : Fact p.Prime := ⟨hp⟩
  have hux : p ^ x ∣ u := (padicValNat_dvd_iff_le (by omega)).mpr (Nat.min_le_left _ _)
  have hMx : p ^ x ∣ M := dvd_trans (pow_dvd_pow p hxy) hM
  set R1 : ℚ := ∏ t ∈ USet p u 1, (1 + ((-(p * M : ℤ) : ℚ)) / (t : ℚ))
  set R2 : ℚ := ∏ t ∈ USet p u 1, (1 + ((p * M : ℕ) : ℚ) / (t : ℚ))
  have hR1 : PDiv p (2 * x + y + 3) (R1 - 1) := by
    have hc : (p : ℤ) ^ (y + 1) ∣ -(p * M : ℤ) := by
      rcases hM with ⟨k, rfl⟩; refine ⟨-(k : ℤ), ?_⟩; push_cast; ring
    exact prod_one_add_c_div_pdiv hp hp5 hxy hux hc
  have hR2 : PDiv p (2 * x + y + 3) (R2 - 1) := by
    have hc : (p : ℤ) ^ (y + 1) ∣ ((p * M : ℕ) : ℤ) := by
      rcases hM with ⟨k, rfl⟩; refine ⟨(k : ℤ), ?_⟩; push_cast; ring
    have hcast : ∀ t ∈ USet p u 1,
        (1 + ((p * M : ℕ) : ℚ) / (t : ℚ)) = (1 + (((p * M : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    simp only [R2]
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hux hc
  have hratio : PDiv p (2 * x + y + 3) (R1 ^ 3 * R2 - 1) :=
    PDiv.mul_sub_one hp (PDiv.pow_sub_one hp hR1 3) hR2
  have hbase : PDiv p (3 * (y - x)) (f58 M u : ℚ) := f58_base_pdiv hp hM hu1 huM
  have hrew : (f58 (p * M) (p * u) : ℚ) - (f58 M u : ℚ) = (f58 M u : ℚ) * (R1 ^ 3 * R2 - 1) := by
    rw [f58_ratio_eq p M u hp hp5 huM]; ring
  rw [hrew]
  exact hbase.mul hratio

private lemma sum_range_split_p {R : Type*} [AddCommGroup R] (p M : ℕ) (hp : p.Prime)
    (hM : 1 ≤ M) (g : ℕ → R) :
    (∑ j ∈ Finset.range (p * M), g j) =
      g 0 + (∑ u ∈ Finset.Ico 1 M, g (p * u)) +
        ∑ j ∈ (Finset.Ico 1 (p * M)).filter (fun j => ¬ p ∣ j), g j := by
  have hpM : 1 ≤ p * M := by nlinarith [hp.pos]
  have h0 : Finset.range (p * M) = insert 0 (Finset.Ico 1 (p * M)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h0, Finset.sum_insert (by simp),
      ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (p * M)) (fun j => p ∣ j), add_assoc]
  congr 1; congr 1
  refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    rcases hj.2 with ⟨u, rfl⟩
    rw [Nat.mul_div_cancel_left u hp.pos]
    exact ⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    linarith [Nat.mul_div_cancel' ha.2, Nat.mul_div_cancel' hb.2, congrArg (p * ·) hab]
  · intro u hu
    simp only [Finset.mem_Ico] at hu
    refine ⟨p * u, ?_, Nat.mul_div_cancel_left u hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by nlinarith [hp.two_le], by nlinarith [hp.pos]⟩, ⟨u, rfl⟩⟩
  · intro j hj
    simp only [Finset.mem_filter] at hj
    rw [Nat.mul_div_cancel' hj.2]

private lemma filter_Ico_p_mul_eq_USet (p M : ℕ) (_hp : p.Prime) :
    (Finset.Ico 1 (p * M)).filter (fun j => ¬ p ∣ j) = USet p M 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico, mem_USet, pow_one]
  have hMp : M * p = p * M := mul_comm M p
  constructor
  · rintro ⟨⟨_, hlt⟩, hnd⟩; exact ⟨by omega, hnd⟩
  · rintro ⟨hlt, hnd⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      exact hnd (ht0 ▸ dvd_zero p)
    exact ⟨⟨ht1, by omega⟩, hnd⟩

private lemma part1 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    OMA.S_oeis_a376458.a (n * p ^ r) ≡ OMA.S_oeis_a376458.a (n * p ^ (r - 1))
      [ZMOD (p : ℤ) ^ (3 * r)] := by
  rw [Int.modEq_iff_dvd]
  suffices h : PDiv p (3 * r)
      (((OMA.S_oeis_a376458.a (n * p ^ r) - OMA.S_oeis_a376458.a (n * p ^ (r - 1)) : ℤ) : ℚ)) by
    simpa using dvd_neg.mpr (PDiv.int_dvd_of_pdiv hp h)
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := by simp only [M]; have := pow_pos hp.pos (r - 1); nlinarith
  have hN : n * p ^ r = p * M := by simp only [M]; rw [pow_eq_mul_pow_sub_one p r hr]; ring
  have hN1 : 1 ≤ n * p ^ r := by rw [hN]; nlinarith [hp.pos]
  rw [a_eq_sum _ hN1, a_eq_sum _ hM1, hN]
  push_cast
  rw [sum_range_split_p p M hp hM1 (fun j => (f58 (p * M) j : ℚ))]
  have hM0 : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hM0, Finset.sum_insert (by simp)]
  simp only [f58_zero, Int.cast_one]
  have hrew : (1 + (∑ u ∈ Finset.Ico 1 M, (f58 (p * M) (p * u) : ℚ)) +
        ∑ j ∈ (Finset.Ico 1 (p * M)).filter (fun j => ¬ p ∣ j), (f58 (p * M) j : ℚ)) -
      (1 + ∑ u ∈ Finset.Ico 1 M, (f58 M u : ℚ)) =
      (∑ u ∈ Finset.Ico 1 M, ((f58 (p * M) (p * u) : ℚ) - (f58 M u : ℚ))) +
      ∑ j ∈ (Finset.Ico 1 (p * M)).filter (fun j => ¬ p ∣ j), (f58 (p * M) j : ℚ) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have hdiv : PDiv p (3 * r)
      (∑ u ∈ Finset.Ico 1 M, ((f58 (p * M) (p * u) : ℚ) - (f58 M u : ℚ))) := by
    apply PDiv.sum hp
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hstep := f58_div_step_pdiv hp hp5 hr (dvd_mul_left _ _) hu.1 hu.2
    have hle : 3 * r ≤ 3 * (r - 1 - min (padicValNat p u) (r - 1)) +
        (2 * min (padicValNat p u) (r - 1) + (r - 1) + 3) := by
      have := Nat.min_le_right (padicValNat p u) (r - 1); omega
    exact hstep.mono hle
  have hndiv : PDiv p (3 * r)
      (∑ j ∈ (Finset.Ico 1 (p * M)).filter (fun j => ¬ p ∣ j), (f58 (p * M) j : ℚ)) := by
    apply PDiv.sum hp
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    have hpM_dvd : p ^ r ∣ p * M := by
      rw [← hN]; exact dvd_mul_left _ _
    have hcop : Nat.Coprime (p ^ r) j := (coprime_of_not_dvd hp hj.2).symm.pow_left r
    have hc1 : p ^ r ∣ (p * M).choose j := by
      have hrec : j * (p * M).choose j = (p * M) * (p * M - 1).choose (j - 1) := by
        have := Nat.add_one_mul_choose_eq (p * M - 1) (j - 1)
        have ha : p * M - 1 + 1 = p * M := by omega
        have hb : j - 1 + 1 = j := by omega
        rw [ha, hb] at this; linarith
      exact hcop.dvd_of_dvd_mul_left (by rw [hrec]; exact dvd_mul_of_dvd_left hpM_dvd _)
    have hc2 : p ^ r ∣ (p * M - 1 + j).choose j := by
      have hrec : j * (p * M - 1 + j).choose j = (p * M) * (p * M + (j - 1)).choose (j - 1) := by
        have := Nat.choose_succ_right_eq (p * M - 1 + j) (j - 1)
        have ha : j - 1 + 1 = j := by omega
        have hb : p * M - 1 + j - (j - 1) = p * M := by omega
        have hc : p * M - 1 + j = p * M + (j - 1) := by omega
        rw [ha, hb] at this; rw [mul_comm, this, hc, mul_comm]
      exact hcop.dvd_of_dvd_mul_left (by rw [hrec]; exact dvd_mul_of_dvd_left hpM_dvd _)
    have h3r : (p : ℤ) ^ (3 * r) ∣ f58 (p * M) j := by
      have hnat : p ^ (3 * r) ∣ (p * M).choose j ^ 2 * (p * M - 1 + j).choose j := by
        rw [show 3 * r = 2 * r + r by omega, pow_add, show 2 * r = r * 2 by omega, pow_mul]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hc1 2) hc2
      rcases hnat with ⟨k, hk⟩
      refine ⟨(-1 : ℤ) ^ j * (((p * M - 1).choose j : ℕ) : ℤ) * (k : ℤ), ?_⟩
      have hkZ : ((p * M).choose j : ℤ) ^ 2 * ((p * M - 1 + j).choose j : ℤ) =
          (p : ℤ) ^ (3 * r) * (k : ℤ) := by exact_mod_cast hk
      simp only [f58]
      linear_combination (-1 : ℤ) ^ j * (((p * M - 1).choose j : ℕ) : ℤ) * hkZ
    exact PDiv.intCast_pow_dvd h3r
  exact hdiv.add hp hndiv

-- ============================================================
-- Step 13: Expansion of f58(p, m) mod p^5 and Conjecture 2
-- ============================================================

private lemma f58_p_expand {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) :
    PDiv p 5 ((f58 p m : ℚ) - ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) *
      (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹)) := by
  rw [f58_eq_prod p m hm1 hmp]
  have hIcc : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have hcm : Nat.Coprime m p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hfact : ∀ t ∈ Finset.Ico 1 m,
      (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) =
        1 + (-2 * (p : ℚ) / (t : ℚ) + (p : ℚ) ^ 2 * (2 / (t : ℚ) ^ 3 * (p : ℚ) -
          (p : ℚ) ^ 2 / (t : ℚ) ^ 4)) := by
    intro t _; ring
  have hprod_lin : PDiv p 2
      ((∏ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)))) - 1 +
        2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) := by
    have hf : ∀ t ∈ Finset.Ico 1 m,
        PDiv p 1 ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have hrew : (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1 =
          (p : ℚ) * (-2 * (t : ℚ) ^ 3 + 2 * (p : ℚ) ^ 2 * (t : ℚ) - (p : ℚ) ^ 3) /
            ((t ^ 4 : ℕ) : ℚ) := by
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [ht0]; ring
      rw [hrew]
      have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 3 + 2 * (p : ℚ) ^ 2 * (t : ℚ) - (p : ℚ) ^ 3) :=
        PDiv.of_int_eq (-2 * (t : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 * (t : ℤ) - (p : ℤ) ^ 3) (by push_cast; ring)
      exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)
    have hlin := prod_one_add_sub_linear hp (Finset.Ico 1 m)
      (fun t => (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) hf
    have hsimp_prod : ∀ t ∈ Finset.Ico 1 m,
        1 + ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) =
          (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hsimp_prod] at hlin
    have hsum_diff : PDiv p 2
        ((∑ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1)) +
          2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply PDiv.sum hp
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have hrew : ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) +
          2 * (p : ℚ) * (t : ℚ)⁻¹ =
          (p : ℚ) ^ 3 * (2 * (t : ℚ) - (p : ℚ)) / ((t ^ 4 : ℕ) : ℚ) := by
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [ht0]; ring
      rw [hrew]
      have hpoly : PDiv p 0 (2 * (t : ℚ) - (p : ℚ)) :=
        PDiv.of_int_eq (2 * (t : ℤ) - (p : ℤ)) (by push_cast; ring)
      exact (((PDiv.pow_p p 3).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)).mono (by omega)
    have hcomb : (∏ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)))) - 1 +
          2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹ =
        ((∏ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)))) - 1 -
          ∑ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1)) +
        ((∑ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1)) +
          2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) := by ring
    rw [hcomb]
    exact (hlin.mono (by omega)).add hp hsum_diff
  set P : ℚ := ∏ t ∈ Finset.Ico 1 m, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)))
  set Hm : ℚ := ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹
  have hP1 : PDiv p 1 (P - 1) := by
    have hHm0 : PDiv p 0 Hm := by
      apply PDiv.sum hp; intro t ht; rw [Finset.mem_Ico] at ht
      exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))
    have hlin2 : PDiv p 1 (2 * (p : ℚ) * Hm) :=
      ((PDiv.intCast p 2).zero_mul (PDiv.p p)).mul_zero hHm0
    have := (hprod_lin.mono (by omega : 1 ≤ 2)).sub hp hlin2
    simpa [P, Hm] using this
  have hpm : PDiv p 1 ((p : ℚ) / (m : ℚ)) := (PDiv.p p).div_nat_coprime hcm
  have hmid : PDiv p 2 ((1 - (p : ℚ) / (m : ℚ)) * P - (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * Hm)) := by
    have hrew : (1 - (p : ℚ) / (m : ℚ)) * P - (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * Hm) =
        (P - 1 + 2 * (p : ℚ) * Hm) - ((p : ℚ) / (m : ℚ)) * (P - 1) := by ring
    rw [hrew]
    exact hprod_lin.sub hp (by simpa using hpm.mul hP1)
  have hfront : PDiv p 3 ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) := by
    have : (p : ℚ) ^ 3 / (m : ℚ) ^ 3 = (p : ℚ) ^ 3 / ((m ^ 3 : ℕ) : ℚ) := by push_cast; rfl
    rw [this]; exact (PDiv.pow_p p 3).div_nat_coprime (hcm.pow_left 3)
  have hrew2 : ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) * (1 - (p : ℚ) / (m : ℚ)) * P -
      ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) * (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * Hm) =
      ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) *
        ((1 - (p : ℚ) / (m : ℚ)) * P - (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * Hm)) := by ring
  rw [hrew2]
  simpa using hfront.mul hmid

private lemma part2 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    OMA.S_oeis_a376458.a p ≡ OMA.S_oeis_a376458.a 1 [ZMOD (p : ℤ) ^ 5] := by
  have ha1 : OMA.S_oeis_a376458.a 1 = 1 := by decide
  rw [ha1, Int.modEq_iff_dvd]
  suffices h : PDiv p 5 (((OMA.S_oeis_a376458.a p - 1 : ℤ) : ℚ)) by
    simpa using dvd_neg.mpr (PDiv.int_dvd_of_pdiv hp h)
  rw [a_eq_sum p (by omega)]
  have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h0, Finset.sum_insert (by simp), f58_zero]
  push_cast
  simp only [add_sub_cancel_left]
  have hdiff : PDiv p 5
      ((∑ m ∈ Finset.Ico 1 p, (f58 p m : ℚ)) -
        ∑ m ∈ Finset.Ico 1 p, ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) *
          (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹)) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro m hm; rw [Finset.mem_Ico] at hm
    exact f58_p_expand hp hm.1 hm.2
  have hmain : PDiv p 5
      (∑ m ∈ Finset.Ico 1 p, ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) *
        (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹)) := by
    have hsplit : (∑ m ∈ Finset.Ico 1 p, ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) *
          (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹)) =
        (p : ℚ) ^ 3 * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) -
        (p : ℚ) ^ 4 * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 4) -
        2 * (p : ℚ) ^ 4 * (∑ m ∈ Finset.Ico 1 p,
          (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * ((m : ℚ)⁻¹) ^ 3) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit]
    have h1 : PDiv p 5 ((p : ℚ) ^ 3 * ∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) := by
      simpa using (PDiv.pow_p p 3).mul (wolstenholme_H3 hp hp7)
    have h2 : PDiv p 5 ((p : ℚ) ^ 4 * ∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 4) := by
      have h4 := sum_inv_pow4_mod_p hp hp7
      rw [USet_one_eq_Ico hp] at h4
      simpa using (PDiv.pow_p p 4).mul h4
    have h3 : PDiv p 5 (2 * (p : ℚ) ^ 4 *
        ∑ m ∈ Finset.Ico 1 p, (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * ((m : ℚ)⁻¹) ^ 3) := by
      have hc := sum_H_div_cube hp hp7
      have hrew_hc : (∑ k ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹) / (k : ℚ) ^ 3) =
          ∑ m ∈ Finset.Ico 1 p, (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * ((m : ℚ)⁻¹) ^ 3 := by
        refine Finset.sum_congr rfl fun m _ => by rw [div_eq_mul_inv, inv_pow]
      rw [hrew_hc] at hc
      have h2p4 : PDiv p 4 (2 * (p : ℚ) ^ 4) := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 4)
      simpa using h2p4.mul hc
    exact (h1.sub hp h2).sub hp h3
  simpa using hdiff.add hp hmain

-- ============================================================
-- Step 14: Conjecture 3 — S_ndiv (p ∤ k) has PDiv p (3*r + 3)
-- ============================================================

private lemma choose_sub_one_cube_pdiv {p e M u : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hM1 : 1 ≤ M) (hM : p ^ (e - 1) ∣ M) :
    PDiv p e
      ((-1 : ℚ) ^ u * (((p * M - 1).choose u : ℕ) : ℚ) ^ 3 -
        (-1 : ℚ) ^ (u / p) * (((M - 1).choose (u / p) : ℕ) : ℚ) ^ 3) := by
  by_cases hle : p * M ≤ u
  · have hle' : M ≤ u / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    have hpM1 : 1 ≤ p * M := by nlinarith [hp.pos]
    rw [Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < u),
        Nat.choose_eq_zero_of_lt (by omega : M - 1 < u / p)]
    simp; exact PDiv.zero p e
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
      push_cast; field_simp [hp0, ht0]
    rw [hdiv_part]
    set P1 : ℚ := ∏ t ∈ Finset.Icc 1 (u / p), ((M : ℚ) - (t : ℚ)) / (t : ℚ)
    set S := (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i)
    set Q : ℚ := ∏ i ∈ S, (1 + (-((p * M : ℕ) : ℚ)) / (i : ℚ))
    have hP1_int : PDiv p 0 ((-1 : ℚ) ^ (u / p) * P1 ^ 3) := by
      rw [show P1 = (((M - 1).choose (u / p) : ℕ) : ℚ) from
        (choose_sub_one_eq_prod M (u / p) hlt').symm]
      exact (PDiv.of_int_eq ((-1 : ℤ) ^ (u / p)) (by push_cast; rfl)).mul ((PDiv.natCast p _).pow 3)
    have hcard_S : S.card = u - u / p := by
      have htot : ((Finset.Icc 1 u).filter (fun i => p ∣ i)).card + S.card = (Finset.Icc 1 u).card := by
        have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 u) (fun i => p ∣ i) (fun _ => (1 : ℕ))
        simpa [S] using h1
      have hcard_Icc : (Finset.Icc 1 u).card = u := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hcard_dvd : ((Finset.Icc 1 u).filter (fun i => p ∣ i)).card = u / p := by
        have hbij : ((Finset.Icc 1 u).filter (fun i => p ∣ i)).card = (Finset.Icc 1 (u / p)).card := by
          refine Finset.card_bij (fun i _ => i / p) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
            rcases hi.2 with ⟨k, rfl⟩
            rw [Nat.mul_div_cancel_left k hp.pos]
            exact ⟨by nlinarith [hp.pos], (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
          · intro a ha b hb hab
            simp only [Finset.mem_filter] at ha hb
            linarith [Nat.mul_div_cancel' ha.2, Nat.mul_div_cancel' hb.2, congrArg (p * ·) hab]
          · intro t ht
            simp only [Finset.mem_Icc] at ht
            have hle : p * t ≤ u := by have := (Nat.le_div_iff_mul_le hp.pos).mp ht.2; linarith
            refine ⟨p * t, ?_, Nat.mul_div_cancel_left t hp.pos⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by nlinarith [hp.two_le], hle⟩, ⟨t, rfl⟩⟩
        rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
      omega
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
        rw [pow_eq_mul_pow_sub_one p e he]
        exact Nat.mul_dvd_mul_left p hM
      exact (PDiv.natCast_pow_dvd hpM).neg.div_nat_coprime (coprime_of_not_dvd hp hi.2)
    have hQ3 : PDiv p e (Q ^ 3 - 1) := PDiv.pow_sub_one hp hQ 3
    have hsign : (-1 : ℚ) ^ u * ((-1 : ℚ) ^ S.card) ^ 3 = (-1 : ℚ) ^ (u / p) := by
      rw [hcard_S, ← pow_mul, ← pow_add]
      have hle_div : u / p ≤ u := Nat.div_le_self u p
      have hpar : u + (u - u / p) * 3 = u / p + 2 * (2 * u - 2 * (u / p)) := by omega
      rw [hpar, pow_add, pow_mul]; norm_num
    rw [hneg_prod]
    have hrew : (-1 : ℚ) ^ u * (P1 * ((-1 : ℚ) ^ S.card * Q)) ^ 3 - (-1 : ℚ) ^ (u / p) * P1 ^ 3 =
        ((-1 : ℚ) ^ (u / p) * P1 ^ 3) * (Q ^ 3 - 1) := by
      calc (-1 : ℚ) ^ u * (P1 * ((-1 : ℚ) ^ S.card * Q)) ^ 3 - (-1 : ℚ) ^ (u / p) * P1 ^ 3
          = ((-1 : ℚ) ^ u * ((-1 : ℚ) ^ S.card) ^ 3) * P1 ^ 3 * Q ^ 3 - (-1 : ℚ) ^ (u / p) * P1 ^ 3 := by ring
        _ = (-1 : ℚ) ^ (u / p) * P1 ^ 3 * Q ^ 3 - (-1 : ℚ) ^ (u / p) * P1 ^ 3 := by rw [hsign]
        _ = _ := by ring
    rw [hrew]
    exact hP1_int.zero_mul hQ3

private def G58 (p r d t : ℕ) : ℚ :=
  let Nd := p ^ (r - d)
  (-1 : ℚ) ^ t * (((Nd - 1).choose t : ℕ) : ℚ) ^ 3 * (((Nd + t).choose t : ℕ) : ℚ)

private lemma G58_int (p r d t : ℕ) : PDiv p 0 (G58 p r d t) := by
  simp only [G58]
  exact ((PDiv.of_int_eq ((-1 : ℤ) ^ t) (by push_cast; rfl)).mul ((PDiv.natCast p _).pow 3)).mul
    (PDiv.natCast p _)

private lemma G58_step_pdiv {p r d t : ℕ} (hp : p.Prime) (hdr : d < r) :
    PDiv p (r - d) (G58 p r d t - G58 p r (d + 1) (t / p)) := by
  set e := r - d
  have he : 1 ≤ e := by omega
  set M := p ^ (r - (d + 1))
  have hM1 : 1 ≤ M := pow_pos hp.pos _
  have hNd : p ^ (r - d) = p * M := by
    have := pow_eq_mul_pow_sub_one p (r - d) he
    simpa [M, show r - d - 1 = r - (d + 1) by omega] using this
  have hM_dvd : p ^ (e - 1) ∣ M := by
    simp only [M, e, show r - d - 1 = r - (d + 1) by omega]; exact dvd_refl _
  simp only [G58]
  rw [hNd]
  have h1 := choose_sub_one_cube_pdiv (u := t) hp he hM1 hM_dvd
  have h2 := choose_add_pdiv (u := t) hp he hM_dvd
  set a1 : ℚ := (-1 : ℚ) ^ t * (((p * M - 1).choose t : ℕ) : ℚ) ^ 3
  set b1 : ℚ := (-1 : ℚ) ^ (t / p) * (((M - 1).choose (t / p) : ℕ) : ℚ) ^ 3
  set a2 : ℚ := (((p * M + t).choose t : ℕ) : ℚ)
  set b2 : ℚ := (((M + t / p).choose (t / p) : ℕ) : ℚ)
  have ha1 : PDiv p 0 a1 :=
    (PDiv.of_int_eq ((-1 : ℤ) ^ t) (by push_cast; rfl)).mul ((PDiv.natCast p _).pow 3)
  have hb2 : PDiv p 0 b2 := PDiv.natCast p _
  have hrew : a1 * a2 - b1 * b2 = a1 * (a2 - b2) + (a1 - b1) * b2 := by ring
  rw [hrew]
  exact (ha1.zero_mul h2).add hp (h1.mul_zero hb2)

private lemma full_interval_inv_cube_pdiv {p r d t : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd1 : 1 ≤ d) (hdr : d ≤ r) (ht : t < p ^ (r - d)) :
    PDiv p d (∑ s ∈ (USet p 1 r).filter (fun s => s / p ^ d = t), ((s : ℚ)⁻¹) ^ 3) := by
  have hpr : p ^ r = p ^ (r - d) * p ^ d := by rw [← pow_add, Nat.sub_add_cancel hdr]
  have hpd_pos : 0 < p ^ d := pow_pos hp.pos d
  have hbij : (∑ s ∈ (USet p 1 r).filter (fun s => s / p ^ d = t), ((s : ℚ)⁻¹) ^ 3) =
      ∑ s' ∈ USet p 1 d, (((t * p ^ d + s' : ℕ) : ℚ)⁻¹) ^ 3 := by
    symm
    refine Finset.sum_bij (fun s' _ => t * p ^ d + s') ?_ ?_ ?_ ?_
    · intro s' hs'
      simp only [Finset.mem_filter, mem_USet, one_mul] at hs' ⊢
      have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
      have hlt_r : t * p ^ d + s' < p ^ r := by
        rw [hpr]
        have : (t + 1) * p ^ d ≤ p ^ (r - d) * p ^ d := Nat.mul_le_mul_right _ (by omega)
        linarith
      have hnd : ¬ p ∣ (t * p ^ d + s') := fun hdvd =>
        hs'.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpd_dvd t)).mp hdvd)
      refine ⟨⟨hlt_r, hnd⟩, ?_⟩
      rw [mul_comm t (p ^ d), Nat.mul_add_div hpd_pos, Nat.div_eq_of_lt hs'.1, add_zero]
    · intro x _ y _ hxy; omega
    · intro s hs
      simp only [Finset.mem_filter, mem_USet, one_mul] at hs
      set s' := s % p ^ d
      have hs_eq : t * p ^ d + s' = s := by
        rw [← hs.2, mul_comm]; exact Nat.div_add_mod s (p ^ d)
      have hs'_lt : s' < p ^ d := Nat.mod_lt s hpd_pos
      have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
      have hs'_nd : ¬ p ∣ s' := fun hdvd =>
        hs.1.2 (hs_eq ▸ dvd_add (dvd_mul_of_dvd_right hpd_dvd t) hdvd)
      exact ⟨s', mem_USet.mpr ⟨by rw [one_mul]; exact hs'_lt, hs'_nd⟩, hs_eq⟩
    · intro _ _; rfl
  rw [hbij]
  have hbase : PDiv p d (∑ s' ∈ USet p 1 d, ((s' : ℚ)⁻¹) ^ 3) :=
    sum_USet_inv_pow_odd hp hp5 hd1 ⟨1, by norm_num⟩
  have hshift : PDiv p d
      ((∑ s' ∈ USet p 1 d, (((t * p ^ d + s' : ℕ) : ℚ)⁻¹) ^ 3) -
        ∑ s' ∈ USet p 1 d, ((s' : ℚ)⁻¹) ^ 3) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro s' hs'
    have hsm := mem_USet.mp hs'
    have hs'1 := pos_of_mem_USet hs'
    have hcs' : Nat.Coprime s' p := coprime_of_not_dvd hp hsm.2
    have hpd_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
    have hnd_big : ¬ p ∣ (t * p ^ d + s') := fun hdvd =>
      hsm.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpd_dvd t)).mp hdvd)
    have hcbig : Nat.Coprime (t * p ^ d + s') p := coprime_of_not_dvd hp hnd_big
    have hs'0 : (s' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbig0 : ((t * p ^ d + s' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (((t * p ^ d + s' : ℕ) : ℚ)⁻¹) ^ 3 - ((s' : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ d * (-(t : ℚ) * (3 * (s' : ℚ) ^ 2 + 3 * (t : ℚ) * (p : ℚ) ^ d * (s' : ℚ) +
          (t : ℚ) ^ 2 * (p : ℚ) ^ (2 * d))) / ((((t * p ^ d + s') ^ 3 * s' ^ 3 : ℕ) : ℚ)) := by
      push_cast; field_simp [hs'0, hbig0]
      rw [show (p : ℚ) ^ (2 * d) = ((p : ℚ) ^ d) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (-(t : ℚ) * (3 * (s' : ℚ) ^ 2 + 3 * (t : ℚ) * (p : ℚ) ^ d * (s' : ℚ) +
        (t : ℚ) ^ 2 * (p : ℚ) ^ (2 * d))) :=
      PDiv.of_int_eq (-(t : ℤ) * (3 * (s' : ℤ) ^ 2 + 3 * (t : ℤ) * (p : ℤ) ^ d * (s' : ℤ) +
        (t : ℤ) ^ 2 * (p : ℤ) ^ (2 * d))) (by push_cast; ring)
    exact ((PDiv.pow_p p d).mul_zero hpoly).div_nat_coprime
      ((hcbig.pow_left 3).mul_left (hcs'.pow_left 3))
  simpa using hshift.add hp hbase

private lemma sum_G58_inv_cube_pdiv_ge3 {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 3 ≤ r) :
    PDiv p 3 (∑ s ∈ USet p 1 r, G58 p r 1 (s / p) * ((s : ℚ)⁻¹) ^ 3) := by
  suffices h : PDiv p r (∑ s ∈ USet p 1 r, G58 p r 1 (s / p) * ((s : ℚ)⁻¹) ^ 3) from
    h.mono hr
  have htelesc : ∀ s ∈ USet p 1 r,
      G58 p r 1 (s / p) =
        G58 p r r (s / p ^ r) +
          ∑ d ∈ Finset.Ico 1 r, (G58 p r d (s / p ^ d) - G58 p r (d + 1) (s / p ^ (d + 1))) := by
    intro s _
    have htel := sum_Ico_telesc (fun d => G58 p r d (s / p ^ d)) r (by omega)
    simp only [pow_one] at htel; linarith
  have hrew : (∑ s ∈ USet p 1 r, G58 p r 1 (s / p) * ((s : ℚ)⁻¹) ^ 3) =
      (∑ s ∈ USet p 1 r, G58 p r r (s / p ^ r) * ((s : ℚ)⁻¹) ^ 3) +
      ∑ d ∈ Finset.Ico 1 r,
        ∑ s ∈ USet p 1 r,
          (G58 p r d (s / p ^ d) - G58 p r (d + 1) (s / p ^ (d + 1))) * ((s : ℚ)⁻¹) ^ 3 := by
    calc (∑ s ∈ USet p 1 r, G58 p r 1 (s / p) * ((s : ℚ)⁻¹) ^ 3)
        = ∑ s ∈ USet p 1 r,
            (G58 p r r (s / p ^ r) * ((s : ℚ)⁻¹) ^ 3 +
              ∑ d ∈ Finset.Ico 1 r,
                (G58 p r d (s / p ^ d) - G58 p r (d + 1) (s / p ^ (d + 1))) * ((s : ℚ)⁻¹) ^ 3) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [htelesc s hs, add_mul, Finset.sum_mul]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [hrew]
  have htop : PDiv p r (∑ s ∈ USet p 1 r, G58 p r r (s / p ^ r) * ((s : ℚ)⁻¹) ^ 3) := by
    have hconst : ∀ s ∈ USet p 1 r, G58 p r r (s / p ^ r) * ((s : ℚ)⁻¹) ^ 3 = ((s : ℚ)⁻¹) ^ 3 := by
      intro s hs
      have hsm := mem_USet.mp hs; rw [one_mul] at hsm
      rw [Nat.div_eq_of_lt hsm.1]
      simp [G58]
    rw [Finset.sum_congr rfl hconst]
    exact sum_USet_inv_pow_odd hp hp5 (by omega) ⟨1, by norm_num⟩
  have hmid : PDiv p r (∑ d ∈ Finset.Ico 1 r,
      ∑ s ∈ USet p 1 r,
        (G58 p r d (s / p ^ d) - G58 p r (d + 1) (s / p ^ (d + 1))) * ((s : ℚ)⁻¹) ^ 3) := by
    apply PDiv.sum hp
    intro d hd
    simp only [Finset.mem_Ico] at hd
    have hfib : (∑ s ∈ USet p 1 r,
          (G58 p r d (s / p ^ d) - G58 p r (d + 1) (s / p ^ (d + 1))) * ((s : ℚ)⁻¹) ^ 3) =
        ∑ t ∈ Finset.range (p ^ (r - d)),
          (G58 p r d t - G58 p r (d + 1) (t / p)) *
            ∑ s ∈ (USet p 1 r).filter (fun s => s / p ^ d = t), ((s : ℚ)⁻¹) ^ 3 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => s / p ^ d)
        (t := Finset.range (p ^ (r - d)))]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.mem_filter] at hs
        have hdiv : s / p ^ (d + 1) = t / p := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul, hs.2]
        rw [hs.2, hdiv]
      · intro s hs
        rw [Finset.mem_range]
        have hsm := mem_USet.mp hs; rw [one_mul] at hsm
        have hpr : p ^ r = p ^ (r - d) * p ^ d := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos d)).mpr (by rw [← hpr]; exact hsm.1)
    rw [hfib]
    apply PDiv.sum hp
    intro t ht
    rw [Finset.mem_range] at ht
    have hm := (G58_step_pdiv (p := p) (r := r) (d := d) (t := t) hp hd.2).mul
      (full_interval_inv_cube_pdiv hp hp5 hd.1 (by omega) ht)
    rwa [Nat.sub_add_cancel (by omega : d ≤ r)] at hm
  exact htop.add hp hmid

private lemma sum_inv_cube_USet_p2_pdiv3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 3 (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) := by
  have hpair : (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) =
      ∑ k ∈ USet p 1 2, (((p ^ 2 - k : ℕ) : ℚ)⁻¹) ^ 3 := by
    refine Finset.sum_bij (fun k _ => p ^ 2 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_USet, one_mul] at hk ⊢
      have hk1 := pos_of_mem_USet (mem_USet.mpr ⟨by rw [one_mul]; exact hk.1, hk.2⟩)
      have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
      refine ⟨by omega, fun hsub => hk.2 ?_⟩
      exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : k ≤ p ^ 2)).symm ▸ hp2)
    · intro a ha b hb hab; rw [mem_USet, one_mul] at ha hb; omega
    · intro k hk
      rw [mem_USet, one_mul] at hk
      have hk1 := pos_of_mem_USet (mem_USet.mpr ⟨by rw [one_mul]; exact hk.1, hk.2⟩)
      have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
      refine ⟨p ^ 2 - k, mem_USet.mpr ⟨by rw [one_mul]; omega, fun hsub => hk.2 ?_⟩, by omega⟩
      exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : k ≤ p ^ 2)).symm ▸ hp2)
    · intro k hk; rw [mem_USet, one_mul] at hk; rw [Nat.sub_sub_self (by omega)]
  have h2S : PDiv p 3
      (2 * (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) +
        3 * (p : ℚ) ^ 2 * (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 4)) := by
    have h2eq : 2 * (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) =
        (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) + ∑ k ∈ USet p 1 2, (((p ^ 2 - k : ℕ) : ℚ)⁻¹) ^ 3 := by
      rw [two_mul, ← hpair]
    rw [h2eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro k hk
    have hkm := mem_USet.mp hk; rw [one_mul] at hkm
    have hk1 := pos_of_mem_USet hk
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp hkm.2
    have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
    have hnd_sub : ¬ p ∣ (p ^ 2 - k) := fun hsub =>
      hkm.2 ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : k ≤ p ^ 2)).symm ▸ hp2))
    have hcsub : Nat.Coprime (p ^ 2 - k) p := coprime_of_not_dvd hp hnd_sub
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub0 : ((p ^ 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ 2 - k : ℕ) : ℚ) = (p : ℚ) ^ 2 - (k : ℚ) := by
      simpa [Nat.cast_pow] using Nat.cast_sub (R := ℚ) (by omega : k ≤ p ^ 2)
    have hrew : ((k : ℚ)⁻¹) ^ 3 + (((p ^ 2 - k : ℕ) : ℚ)⁻¹) ^ 3 +
        3 * (p : ℚ) ^ 2 * ((k : ℚ)⁻¹) ^ 4 =
        (p : ℚ) ^ 4 * (6 * (k : ℚ) ^ 2 - 8 * (p : ℚ) ^ 2 * (k : ℚ) + 3 * (p : ℚ) ^ 4) /
          ((((k ^ 4 * (p ^ 2 - k) ^ 3 : ℕ) : ℚ))) := by
      push_cast; field_simp [hk0, hsub0]; rw [hsub_cast]; ring
    rw [hrew]
    have hpoly : PDiv p 0 (6 * (k : ℚ) ^ 2 - 8 * (p : ℚ) ^ 2 * (k : ℚ) + 3 * (p : ℚ) ^ 4) :=
      PDiv.of_int_eq (6 * (k : ℤ) ^ 2 - 8 * (p : ℤ) ^ 2 * (k : ℤ) + 3 * (p : ℤ) ^ 4) (by push_cast; ring)
    exact (((PDiv.pow_p p 4).mul_zero hpoly).div_nat_coprime
      ((hck.pow_left 4).mul_left (hcsub.pow_left 3))).mono (by omega)
  have hS4 : PDiv p 1 (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 4) := by
    have hUSet : USet p 1 2 = USet p p 1 := by simp [USet, pow_succ]
    rw [hUSet, sum_USet_split_blocks p p 1 le_rfl]
    have hmod : PDiv p 1
        ((∑ q ∈ Finset.range p, ∑ s ∈ USet p 1 1, (((q * p ^ 1 + s : ℕ) : ℚ)⁻¹) ^ 4) -
          (p : ℚ) * ∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4) := by
      have hp_sum : (p : ℚ) * ∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4 =
          ∑ _q ∈ Finset.range p, ∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4 := by simp
      rw [hp_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro q _
      rw [← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro s hs
      have hsm := mem_USet.mp hs
      have hs1 := pos_of_mem_USet hs
      have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
      have hnd : ¬ p ∣ (q * p ^ 1 + s) := fun hd =>
        hsm.2 ((Nat.dvd_add_right (by rw [pow_one]; exact dvd_mul_left p q)).mp hd)
      have hcb : Nat.Coprime (q * p ^ 1 + s) p := coprime_of_not_dvd hp hnd
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : ((q * p ^ 1 + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrew : (((q * p ^ 1 + s : ℕ) : ℚ)⁻¹) ^ 4 - ((s : ℚ)⁻¹) ^ 4 =
          (p : ℚ) * (-(q : ℚ) * (4 * (s : ℚ) ^ 3 + 6 * (q : ℚ) * (p : ℚ) * (s : ℚ) ^ 2 +
            4 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * (s : ℚ) + (q : ℚ) ^ 3 * (p : ℚ) ^ 3)) /
            ((((q * p ^ 1 + s) ^ 4 * s ^ 4 : ℕ) : ℚ)) := by
        push_cast; field_simp [hs0, hb0]; ring
      rw [hrew]
      have hpoly : PDiv p 0 (-(q : ℚ) * (4 * (s : ℚ) ^ 3 + 6 * (q : ℚ) * (p : ℚ) * (s : ℚ) ^ 2 +
          4 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * (s : ℚ) + (q : ℚ) ^ 3 * (p : ℚ) ^ 3)) :=
        PDiv.of_int_eq (-(q : ℤ) * (4 * (s : ℤ) ^ 3 + 6 * (q : ℤ) * (p : ℤ) * (s : ℤ) ^ 2 +
          4 * (q : ℤ) ^ 2 * (p : ℤ) ^ 2 * (s : ℤ) + (q : ℤ) ^ 3 * (p : ℤ) ^ 3)) (by push_cast; ring)
      exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime ((hcb.pow_left 4).mul_left (hcs.pow_left 4))
    have hconst : PDiv p 1 ((p : ℚ) * ∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4) := by
      have h0 : PDiv p 0 (∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4) := by
        apply PDiv.sum hp; intro s hs
        exact (PDiv.inv_nat_coprime (coprime_of_not_dvd hp (mem_USet.mp hs).2)).pow 4
      exact (PDiv.p p).mul_zero h0
    simpa using hmod.add hp hconst
  have hsub : PDiv p 3 (2 * ∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) := by
    have h3 : PDiv p 3 (3 * (p : ℚ) ^ 2 * ∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 4) := by
      have hm := ((PDiv.intCast p 3).zero_mul (PDiv.pow_p p 2)).mul hS4
      simpa using hm
    simpa using h2S.sub hp h3
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    (by simpa using hsub)

private lemma H3_cong_H4_mod_p2 {p : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) :
    PDiv p 2 (2 * (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) +
      3 * (p : ℚ) * (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4)) := by
  have hpair : (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) =
      ∑ j ∈ Finset.Ico 1 p, (((p - j : ℕ) : ℚ)⁻¹) ^ 3 := by
    refine Finset.sum_bij (fun j _ => p - j)
      (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
        rw [Finset.mem_Ico] at hj; omega⟩)
      (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
  have h2eq : 2 * (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) =
      (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) + ∑ j ∈ Finset.Ico 1 p, (((p - j : ℕ) : ℚ)⁻¹) ^ 3 := by
    rw [two_mul, ← hpair]
  rw [h2eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_cast : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
  have hrew : ((j : ℚ)⁻¹) ^ 3 + (((p - j : ℕ) : ℚ)⁻¹) ^ 3 +
      3 * (p : ℚ) * ((j : ℚ)⁻¹) ^ 4 =
      (p : ℚ) ^ 2 * (6 * (j : ℚ) ^ 2 - 8 * (p : ℚ) * (j : ℚ) + 3 * (p : ℚ) ^ 2) /
        (((j ^ 4 * (p - j) ^ 3 : ℕ) : ℚ)) := by
    push_cast; field_simp [hj0, hpj0]; rw [hsub_cast]; ring
  rw [hrew]
  have hpoly : PDiv p 0 (6 * (j : ℚ) ^ 2 - 8 * (p : ℚ) * (j : ℚ) + 3 * (p : ℚ) ^ 2) :=
    PDiv.of_int_eq (6 * (j : ℤ) ^ 2 - 8 * (p : ℤ) * (j : ℤ) + 3 * (p : ℤ) ^ 2) (by push_cast; ring)
  exact ((PDiv.pow_p p 2).mul_zero hpoly).div_nat_coprime ((hcj.pow_left 4).mul_left (hcpj.pow_left 3))

private lemma sum_two_mul_add_one_H_pdiv1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ u ∈ Finset.range p, (2 * (u : ℚ) + 1) * ∑ t ∈ Finset.Icc 1 u, (t : ℚ)⁻¹) := by
  have hswap : (∑ u ∈ Finset.range p, (2 * (u : ℚ) + 1) * ∑ t ∈ Finset.Icc 1 u, (t : ℚ)⁻¹) =
      ∑ t ∈ Finset.Ico 1 p, (t : ℚ)⁻¹ * ∑ u ∈ Finset.Ico t p, (2 * (u : ℚ) + 1) := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ u ∈ Finset.range p,
        (∑ t ∈ Finset.Icc 1 u, (2 * (u : ℚ) + 1) * (t : ℚ)⁻¹) =
        ∑ t ∈ Finset.Ico 1 p, if t ≤ u then (2 * (u : ℚ) + 1) * (t : ℚ)⁻¹ else 0 := by
      intro u hu
      rw [Finset.mem_range] at hu
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
    ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hswap]
  have hinner : ∀ t ∈ Finset.Ico 1 p,
      (t : ℚ)⁻¹ * (∑ u ∈ Finset.Ico t p, (2 * (u : ℚ) + 1)) =
        (p : ℚ) ^ 2 * (t : ℚ)⁻¹ - (t : ℚ) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hsum_Ico : (∑ u ∈ Finset.Ico t p, (2 * (u : ℚ) + 1)) = (p : ℚ) ^ 2 - (t : ℚ) ^ 2 := by
      have hunion : Finset.range t ∪ Finset.Ico t p = Finset.range p := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range t) (Finset.Ico t p) := by
        rw [Finset.disjoint_left]; intro x hx hy
        simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega
      have hadd := Finset.sum_union hdisj (f := fun u : ℕ => (2 * (u : ℚ) + 1))
      rw [hunion, sum_two_mul_add_one p, sum_two_mul_add_one t] at hadd
      linarith
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum_Ico]; field_simp [ht0]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : PDiv p 1 ((p : ℚ) ^ 2 * ∑ t ∈ Finset.Ico 1 p, (t : ℚ)⁻¹) :=
    ((PDiv.pow_p p 2).mul (wolstenholme_H1 hp hp5)).mono (by omega)
  have h2 : PDiv p 1 (∑ t ∈ Finset.Ico 1 p, (t : ℚ)) := by
    have hsum_nat : (∑ t ∈ Finset.Ico 1 p, t) * 2 = p * (p - 1) := by
      have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have := Finset.sum_range_id_mul_two p
      rw [h0, Finset.sum_insert (by simp)] at this
      simpa using this
    have h2Q : (2 : ℚ) * (∑ t ∈ Finset.Ico 1 p, (t : ℚ)) = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
      have hcast : ((∑ t ∈ Finset.Ico 1 p, t : ℕ) : ℚ) = ∑ t ∈ Finset.Ico 1 p, (t : ℚ) := by
        push_cast; rfl
      have : ((∑ t ∈ Finset.Ico 1 p, t : ℕ) : ℚ) * 2 = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
        exact_mod_cast hsum_nat
      rw [hcast] at this; linarith
    apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    push_cast; rw [h2Q]
    exact (PDiv.p p).mul_zero (PDiv.natCast p (p - 1))
  exact h1.sub hp h2

private lemma sum_G58_inv_cube_pdiv_r2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 3 (∑ s ∈ USet p 1 2, G58 p 2 1 (s / p) * ((s : ℚ)⁻¹) ^ 3) := by
  have hUSet : USet p 1 2 = USet p p 1 := by simp [USet, pow_succ]
  rw [hUSet, sum_USet_split_blocks p p 1 le_rfl]
  have hdiv_eq : ∀ q ∈ Finset.range p, ∀ j ∈ USet p 1 1,
      (q * p ^ 1 + j) / p = q := by
    intro q _ j hj
    have hjm := mem_USet.mp hj; rw [one_mul, pow_one] at hjm
    rw [pow_one, mul_comm q p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hjm.1, add_zero]
  have hrew : (∑ q ∈ Finset.range p, ∑ j ∈ USet p 1 1,
        G58 p 2 1 ((q * p ^ 1 + j) / p) * (((q * p ^ 1 + j : ℕ) : ℚ)⁻¹) ^ 3) =
      ∑ q ∈ Finset.range p, G58 p 2 1 q *
        ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hdiv_eq q hq j hj, pow_one]
  rw [hrew]
  -- Expand G58 p 2 1 q = 1 - 2 * p * H_q + O(p^2)
  have hGq : ∀ q ∈ Finset.range p,
      PDiv p 2 (G58 p 2 1 q - (1 - 2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹)) := by
    intro q hq
    rw [Finset.mem_range] at hq
    simp only [G58, show 2 - 1 = 1 by norm_num, pow_one]
    rw [choose_sub_one_eq_prod p q hq, choose_add_eq_prod p q]
    have hprod_eq : (-1 : ℚ) ^ q * (∏ t ∈ Finset.Icc 1 q, ((p : ℚ) - (t : ℚ)) / (t : ℚ)) ^ 3 *
          (∏ t ∈ Finset.Icc 1 q, ((p : ℚ) + (t : ℚ)) / (t : ℚ)) =
        ∏ t ∈ Finset.Icc 1 q, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ))) := by
      have h1 : ∀ t ∈ Finset.Icc 1 q,
          ((p : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (p : ℚ) / (t : ℚ)) := by
        intro t ht; have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        field_simp [ht0]; ring
      have h2 : ∀ t ∈ Finset.Icc 1 q,
          ((p : ℚ) + (t : ℚ)) / (t : ℚ) = 1 + (p : ℚ) / (t : ℚ) := by
        intro t ht; have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        field_simp [ht0]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2,
          Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          show q + 1 - 1 = q by omega, Finset.prod_mul_distrib, Finset.prod_pow]
      have hs : (-1 : ℚ) ^ q * ((-1 : ℚ) ^ q) ^ 3 = 1 := by
        rw [← pow_mul, ← pow_add, show q + q * 3 = 2 * (2 * q) by ring, pow_mul]; norm_num
      calc (-1 : ℚ) ^ q * ((-1 : ℚ) ^ q * ∏ t ∈ Finset.Icc 1 q, (1 - (p : ℚ) / (t : ℚ))) ^ 3 *
            ∏ t ∈ Finset.Icc 1 q, (1 + (p : ℚ) / (t : ℚ))
          = ((-1 : ℚ) ^ q * ((-1 : ℚ) ^ q) ^ 3) *
              ((∏ t ∈ Finset.Icc 1 q, (1 - (p : ℚ) / (t : ℚ))) ^ 3 *
                ∏ t ∈ Finset.Icc 1 q, (1 + (p : ℚ) / (t : ℚ))) := by ring
        _ = _ := by rw [hs, one_mul]
    rw [hprod_eq]
    have hf : ∀ t ∈ Finset.Icc 1 q,
        PDiv p 1 ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have hrew_t : (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1 =
          (p : ℚ) * (-2 * (t : ℚ) ^ 3 + 2 * (p : ℚ) ^ 2 * (t : ℚ) - (p : ℚ) ^ 3) /
            ((t ^ 4 : ℕ) : ℚ) := by
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [ht0]; ring
      rw [hrew_t]
      have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 3 + 2 * (p : ℚ) ^ 2 * (t : ℚ) - (p : ℚ) ^ 3) :=
        PDiv.of_int_eq (-2 * (t : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 * (t : ℤ) - (p : ℤ) ^ 3) (by push_cast; ring)
      exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)
    have hlin := prod_one_add_sub_linear hp (Finset.Icc 1 q)
      (fun t => (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) hf
    have hsp : ∀ t ∈ Finset.Icc 1 q,
        1 + ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) =
          (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hsp] at hlin
    have hsum_diff : PDiv p 2
        ((∑ t ∈ Finset.Icc 1 q, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1)) +
          2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro t ht; rw [Finset.mem_Icc] at ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have hrew_t : ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1) +
          2 * (p : ℚ) * (t : ℚ)⁻¹ =
          (p : ℚ) ^ 3 * (2 * (t : ℚ) - (p : ℚ)) / ((t ^ 4 : ℕ) : ℚ) := by
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [ht0]; ring
      rw [hrew_t]
      have hpoly : PDiv p 0 (2 * (t : ℚ) - (p : ℚ)) :=
        PDiv.of_int_eq (2 * (t : ℤ) - (p : ℤ)) (by push_cast; ring)
      exact (((PDiv.pow_p p 3).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)).mono (by omega)
    have hcomb : (∏ t ∈ Finset.Icc 1 q, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)))) -
          (1 - 2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) =
        ((∏ t ∈ Finset.Icc 1 q, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)))) - 1 -
          ∑ t ∈ Finset.Icc 1 q, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1)) +
        ((∑ t ∈ Finset.Icc 1 q, ((1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) - 1)) +
          2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) := by ring
    rw [hcomb]
    exact (hlin.mono (by omega)).add hp hsum_diff
  -- Each block sum ∑_{j ∈ USet p 1 1} 1/(q*p + j)^3 has PDiv p 1
  have hblk_pdiv1 : ∀ q ∈ Finset.range p,
      PDiv p 1 (∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) := by
    intro q hq
    rw [Finset.mem_range] at hq
    have hfi := full_interval_inv_cube_pdiv (p := p) (r := 2) (d := 1) (t := q) hp hp5 le_rfl (by norm_num) (by simpa using hq)
    have hbij : (∑ s ∈ (USet p 1 2).filter (fun s => s / p ^ 1 = q), ((s : ℚ)⁻¹) ^ 3) =
        ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3 := by
      symm
      refine Finset.sum_bij (fun j _ => q * p + j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, mem_USet, one_mul, pow_one] at hj ⊢
        have hlt2 : q * p + j < p ^ 2 := by
          rw [sq]; have : (q + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega); linarith
        refine ⟨⟨hlt2, fun hd => hj.2 ((Nat.dvd_add_right (dvd_mul_left p q)).mp hd)⟩, ?_⟩
        rw [mul_comm q p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hj.1, add_zero]
      · intro x _ y _ hxy; omega
      · intro s hs
        simp only [Finset.mem_filter, mem_USet, one_mul, pow_one] at hs
        refine ⟨s % p, mem_USet.mpr ⟨by rw [one_mul, pow_one]; exact Nat.mod_lt s hp.pos,
          fun hd => hs.1.2 (by
            have h := Nat.div_add_mod s p
            rw [hs.2] at h
            exact h ▸ dvd_add (dvd_mul_right p q) hd)⟩, by
          have := Nat.div_add_mod s p; rw [hs.2] at this; linarith⟩
      · intro _ _; rfl
    rwa [hbij] at hfi
  -- Error from replacing G58 p 2 1 q by 1 - 2 * p * H_q
  have herr : PDiv p 3
      ((∑ q ∈ Finset.range p, G58 p 2 1 q * ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) -
        ∑ q ∈ Finset.range p, (1 - 2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
          ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro q hq
    rw [← sub_mul]
    simpa using (hGq q hq).mul (hblk_pdiv1 q hq)
  -- Split main sum into const part (= ∑_{USet p 1 2} 1/k^3) and linear part (-2*p*∑ H_q * block_q)
  have hmain : PDiv p 3
      (∑ q ∈ Finset.range p, (1 - 2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
        ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) := by
    have hsp : (∑ q ∈ Finset.range p, (1 - 2 * (p : ℚ) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
          ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) =
        (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) -
        2 * (p : ℚ) * ∑ q ∈ Finset.range p, (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
          ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3 := by
      have hconst_eq : (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) =
          ∑ q ∈ Finset.range p, ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3 := by
        rw [hUSet, sum_USet_split_blocks p p 1 le_rfl]; simp [pow_one]
      rw [hconst_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsp]
    have hconst : PDiv p 3 (∑ k ∈ USet p 1 2, ((k : ℚ)⁻¹) ^ 3) := sum_inv_cube_USet_p2_pdiv3 hp hp5
    -- For each q: block_q ≡ -(3/2) * p * (2*q + 1) * H4 (mod p^2)
    set H4 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4
    have hH4_0 : PDiv p 0 H4 := by
      apply PDiv.sum hp; intro j hj; rw [Finset.mem_Ico] at hj
      exact (PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))).pow 4
    have hblk_exp : ∀ q ∈ Finset.range p,
        PDiv p 2 ((∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) +
          (3 : ℚ) / 2 * (p : ℚ) * (2 * (q : ℚ) + 1) * H4) := by
      intro q _
      rw [USet_one_eq_Ico hp]
      have hdiff_j : PDiv p 2
          ((∑ j ∈ Finset.Ico 1 p, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) -
            (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) +
            3 * (q : ℚ) * (p : ℚ) * H4) := by
        simp only [H4]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply PDiv.sum hp; intro j hj; rw [Finset.mem_Ico] at hj
        have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
        have hnd : ¬ p ∣ (q * p + j) := fun hd => by
          have := (Nat.dvd_add_right (dvd_mul_left p q)).mp hd
          have := Nat.le_of_dvd (by omega) this; omega
        have hcb : Nat.Coprime (q * p + j) p := coprime_of_not_dvd hp hnd
        have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hb0 : ((q * p + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew_j : (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3 +
            3 * (q : ℚ) * (p : ℚ) * ((j : ℚ)⁻¹) ^ 4 =
            (p : ℚ) ^ 2 * ((q : ℚ) ^ 2 * (6 * (j : ℚ) ^ 2 + 8 * (q : ℚ) * (p : ℚ) * (j : ℚ) +
              3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2)) / ((((q * p + j) ^ 3 * j ^ 4 : ℕ) : ℚ)) := by
          push_cast; field_simp [hj0, hb0]; ring
        rw [hrew_j]
        have hpoly : PDiv p 0 ((q : ℚ) ^ 2 * (6 * (j : ℚ) ^ 2 + 8 * (q : ℚ) * (p : ℚ) * (j : ℚ) +
            3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2)) :=
          PDiv.of_int_eq ((q : ℤ) ^ 2 * (6 * (j : ℤ) ^ 2 + 8 * (q : ℤ) * (p : ℤ) * (j : ℤ) +
            3 * (q : ℤ) ^ 2 * (p : ℤ) ^ 2)) (by push_cast; ring)
        exact ((PDiv.pow_p p 2).mul_zero hpoly).div_nat_coprime
          ((hcb.pow_left 3).mul_left (hcj.pow_left 4))
      have hH34 : PDiv p 2 ((∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) + (3 : ℚ) / 2 * (p : ℚ) * H4) := by
        apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
        have h2 : ((2 : ℕ) : ℚ) * ((∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) + (3 : ℚ) / 2 * (p : ℚ) * H4) =
            2 * (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) + 3 * (p : ℚ) * H4 := by push_cast; ring
        rw [h2]; exact H3_cong_H4_mod_p2 hp hp5
      have hcomb : (∑ j ∈ Finset.Ico 1 p, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) +
            (3 : ℚ) / 2 * (p : ℚ) * (2 * (q : ℚ) + 1) * H4 =
          ((∑ j ∈ Finset.Ico 1 p, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) -
            (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) + 3 * (q : ℚ) * (p : ℚ) * H4) +
          ((∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 3) + (3 : ℚ) / 2 * (p : ℚ) * H4) := by ring
      rw [hcomb]; exact hdiff_j.add hp hH34
    have hlin_sum : PDiv p 2
        (∑ q ∈ Finset.range p, (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
          ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) := by
      have hdiff_s : PDiv p 2
          ((∑ q ∈ Finset.range p, (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
              ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) +
            (3 : ℚ) / 2 * (p : ℚ) * H4 *
              ∑ q ∈ Finset.range p, (2 * (q : ℚ) + 1) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply PDiv.sum hp; intro q hq
        rw [Finset.mem_range] at hq
        have hHq0 : PDiv p 0 (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) := by
          apply PDiv.sum hp; intro t ht; rw [Finset.mem_Icc] at ht
          exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega))
        have hrew_q : (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
              (∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) +
            (3 : ℚ) / 2 * (p : ℚ) * H4 * ((2 * (q : ℚ) + 1) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) =
            (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
              ((∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) +
                (3 : ℚ) / 2 * (p : ℚ) * (2 * (q : ℚ) + 1) * H4) := by ring
        rw [hrew_q]
        exact hHq0.zero_mul (hblk_exp q (Finset.mem_range.mpr hq))
      have hlead : PDiv p 2
          ((3 : ℚ) / 2 * (p : ℚ) * H4 *
            ∑ q ∈ Finset.range p, (2 * (q : ℚ) + 1) * ∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) := by
        have h32 : PDiv p 0 ((3 : ℚ) / 2) :=
          (PDiv.intCast p 3).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
        have h1 : PDiv p 1 ((3 : ℚ) / 2 * (p : ℚ) * H4) :=
          (h32.zero_mul (PDiv.p p)).mul_zero hH4_0
        simpa using h1.mul (sum_two_mul_add_one_H_pdiv1 hp hp5)
      simpa using hdiff_s.sub hp hlead
    have hlin3 : PDiv p 3 (2 * (p : ℚ) *
        ∑ q ∈ Finset.range p, (∑ t ∈ Finset.Icc 1 q, (t : ℚ)⁻¹) *
          ∑ j ∈ USet p 1 1, (((q * p + j : ℕ) : ℚ)⁻¹) ^ 3) := by
      have hm := ((PDiv.intCast p 2).zero_mul (PDiv.p p)).mul hlin_sum
      rwa [show 1 + 2 = 3 by norm_num] at hm
    exact hconst.sub hp hlin3
  simpa using herr.add hp hmain

private lemma S_ndiv_part3_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ k ∈ USet p 1 r, (f58 (p ^ r) k : ℚ)) := by
  set N := p ^ r
  set M := p ^ (r - 1)
  have hN : N = p * M := pow_eq_mul_pow_sub_one p r (by omega)
  -- Factor out N^3 * (1/k^3) * G58 p r 1 (k/p) * P_ndiv(k)
  have hfactor : ∀ k ∈ USet p 1 r,
      (f58 N k : ℚ) =
        (N : ℚ) ^ 3 * (((k : ℚ)⁻¹) ^ 3 * G58 p r 1 (k / p) *
          ((1 - (N : ℚ) / (k : ℚ)) *
            ∏ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t),
              ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ))))) := by
    intro k hk
    have hkm := mem_USet.mp hk; rw [one_mul] at hkm
    have hk1 := pos_of_mem_USet hk
    rw [f58_eq_prod N k hk1 hkm.1]
    rw [Icc_split_dvd_prod p (k - 1) hp]
    have hdiv_km1 : (k - 1) / p = k / p := by
      have hmod_pos : 1 ≤ k % p := by
        have : k % p ≠ 0 := fun h => hkm.2 (Nat.dvd_of_mod_eq_zero h); omega
      have hmod_lt : k % p < p := Nat.mod_lt k hp.pos
      have hk_eq : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
      have hkm1 : k - 1 = p * (k / p) + (k % p - 1) := by omega
      rw [hkm1, Nat.mul_add_div hp.pos, show (k % p - 1) / p = 0 from Nat.div_eq_of_lt (by omega),
        add_zero]
    rw [hdiv_km1]
    have hdiv_prod : (∏ t ∈ Finset.Icc 1 (k / p),
          ((1 - (N : ℚ) / ((p * t : ℕ) : ℚ)) ^ 3 * (1 + (N : ℚ) / ((p * t : ℕ) : ℚ)))) =
        G58 p r 1 (k / p) := by
      simp only [G58]
      have hlt_M : k / p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm, ← hN]; exact hkm.1)
      rw [choose_sub_one_eq_prod M (k / p) hlt_M, choose_add_eq_prod M (k / p)]
      have h1 : ∀ t ∈ Finset.Icc 1 (k / p),
          ((M : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (M : ℚ) / (t : ℚ)) := by
        intro t ht; have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        field_simp [ht0]; ring
      have h2 : ∀ t ∈ Finset.Icc 1 (k / p),
          ((M : ℚ) + (t : ℚ)) / (t : ℚ) = 1 + (M : ℚ) / (t : ℚ) := by
        intro t ht; have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        field_simp [ht0]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
      conv_rhs =>
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      have hsign : (-1 : ℚ) ^ (k / p) * ((-1 : ℚ) ^ (k / p)) ^ 3 = 1 := by
        rw [← pow_mul, ← pow_add, show k / p + k / p * 3 = 2 * (2 * (k / p)) by ring, pow_mul]; norm_num
      have hsimp_N : ∀ t ∈ Finset.Icc 1 (k / p),
          (1 - (N : ℚ) / ((p * t : ℕ) : ℚ)) ^ 3 * (1 + (N : ℚ) / ((p * t : ℕ) : ℚ)) =
            (1 - (M : ℚ) / (t : ℚ)) ^ 3 * (1 + (M : ℚ) / (t : ℚ)) := by
        intro t ht
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        rw [hN]; push_cast; field_simp [hp0, ht0]
      rw [Finset.prod_congr rfl hsimp_N, Finset.prod_mul_distrib, Finset.prod_pow]
      calc (∏ t ∈ Finset.Icc 1 (k / p), (1 - (M : ℚ) / (t : ℚ))) ^ 3 *
            ∏ t ∈ Finset.Icc 1 (k / p), (1 + (M : ℚ) / (t : ℚ))
          = 1 * ((∏ t ∈ Finset.Icc 1 (k / p), (1 - (M : ℚ) / (t : ℚ))) ^ 3 *
              ∏ t ∈ Finset.Icc 1 (k / p), (1 + (M : ℚ) / (t : ℚ))) := (one_mul _).symm
        _ = ((-1 : ℚ) ^ (k / p) * ((-1 : ℚ) ^ (k / p)) ^ 3) *
              ((∏ t ∈ Finset.Icc 1 (k / p), (1 - (M : ℚ) / (t : ℚ))) ^ 3 *
                ∏ t ∈ Finset.Icc 1 (k / p), (1 + (M : ℚ) / (t : ℚ))) := by rw [hsign]
        _ = _ := by ring
    rw [hdiv_prod]; ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hN3 : PDiv p (3 * r) ((N : ℚ) ^ 3) := by
    have h1 : PDiv p r (N : ℚ) := PDiv.natCast_pow_dvd (dvd_refl (p ^ r))
    simpa [mul_comm] using h1.pow 3
  suffices hinner : PDiv p 3
      (∑ k ∈ USet p 1 r, ((k : ℚ)⁻¹) ^ 3 * G58 p r 1 (k / p) *
        ((1 - (N : ℚ) / (k : ℚ)) *
          ∏ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t),
            ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ))))) by
    exact hN3.mul hinner
  set Qnd : ℕ → ℚ := fun k => (1 - (N : ℚ) / (k : ℚ)) *
    ∏ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t),
      ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)))
  -- Split into lead (Qnd = 1) + diff (Qnd - 1)
  have hlead : PDiv p 3 (∑ k ∈ USet p 1 r, G58 p r 1 (k / p) * ((k : ℚ)⁻¹) ^ 3) := by
    by_cases hr3 : 3 ≤ r
    · exact sum_G58_inv_cube_pdiv_ge3 hp hp5 hr3
    · have hr2 : r = 2 := by omega
      subst hr2; exact sum_G58_inv_cube_pdiv_r2 hp hp5
  have hdiff : PDiv p 3
      (∑ k ∈ USet p 1 r, ((k : ℚ)⁻¹) ^ 3 * G58 p r 1 (k / p) * (Qnd k - 1)) := by
    by_cases hr3 : 3 ≤ r
    · -- For r ≥ 3: Qnd k - 1 already has PDiv p r ≥ PDiv p 3 term-by-term!
      apply PDiv.sum hp; intro k hk
      have hkm := mem_USet.mp hk
      have hck : Nat.Coprime k p := coprime_of_not_dvd hp hkm.2
      have hk0 : PDiv p 0 (((k : ℚ)⁻¹) ^ 3 * G58 p r 1 (k / p)) :=
        ((PDiv.inv_nat_coprime hck).pow 3).mul (G58_int p r 1 (k / p))
      have hQ1 : PDiv p r (1 - (N : ℚ) / (k : ℚ) - 1) := by
        have : 1 - (N : ℚ) / (k : ℚ) - 1 = -((N : ℚ) / (k : ℚ)) := by ring
        rw [this]; exact ((PDiv.natCast_pow_dvd (dvd_refl (p ^ r))).div_nat_coprime hck).neg
      have hQ2 : PDiv p r
          ((∏ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t),
            ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)))) - 1) := by
        have hrew : ∀ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t),
            (1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) =
              1 + ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1) := fun _ _ => by ring
        rw [Finset.prod_congr rfl hrew]
        apply prod_one_add_sub_one hp
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht
        have hct : Nat.Coprime t p := coprime_of_not_dvd hp ht.2
        have hrew_t : (1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1 =
            (N : ℚ) * (-2 * (t : ℚ) ^ 3 + 2 * (N : ℚ) ^ 2 * (t : ℚ) - (N : ℚ) ^ 3) /
              ((t ^ 4 : ℕ) : ℚ) := by
          have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [ht0]; ring
        rw [hrew_t]
        have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 3 + 2 * (N : ℚ) ^ 2 * (t : ℚ) - (N : ℚ) ^ 3) :=
          PDiv.of_int_eq (-2 * (t : ℤ) ^ 3 + 2 * (N : ℤ) ^ 2 * (t : ℤ) - (N : ℤ) ^ 3) (by push_cast; ring)
        exact ((PDiv.natCast_pow_dvd (dvd_refl (p ^ r))).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)
      exact (hk0.zero_mul (PDiv.mul_sub_one hp hQ1 hQ2)).mono hr3
    · -- For r = 2: Qnd (q*p + j) - 1 ≡ -p^2 * (1/j + 2 * H_{j-1}) (mod p^3), independent of q!
      have hr2 : r = 2 := by omega
      subst hr2
      have hUSet : USet p 1 2 = USet p p 1 := by simp [USet, pow_succ]
      rw [hUSet, sum_USet_split_blocks p p 1 le_rfl]
      set Cj : ℕ → ℚ := fun j => -(p : ℚ) ^ 2 * ((j : ℚ)⁻¹) ^ 3 *
        ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)
      have hdiff_q : PDiv p 3
          ((∑ q ∈ Finset.range p, ∑ j ∈ USet p 1 1,
              (((q * p ^ 1 + j : ℕ) : ℚ)⁻¹) ^ 3 * G58 p 2 1 ((q * p ^ 1 + j) / p) *
                (Qnd (q * p ^ 1 + j) - 1)) -
            ∑ _q ∈ Finset.range p, ∑ j ∈ USet p 1 1, Cj j) := by
        rw [← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro q hq
        rw [Finset.mem_range] at hq
        rw [← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro j hj
        have hjm := mem_USet.mp hj; rw [one_mul, pow_one] at hjm
        have hj1 := pos_of_mem_USet hj
        have hcj : Nat.Coprime j p := coprime_of_not_dvd hp hjm.2
        set k := q * p ^ 1 + j
        have hk_div : k / p = q := by
          simp only [k, pow_one]
          rw [mul_comm q p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hjm.1, add_zero]
        have hnd_k : ¬ p ∣ k := fun hd =>
          hjm.2 ((Nat.dvd_add_right (by rw [pow_one]; exact dvd_mul_left p q)).mp hd)
        have hck : Nat.Coprime k p := coprime_of_not_dvd hp hnd_k
        have hk1 : 1 ≤ k := by omega
        -- 1. Qnd k - 1 ≡ -p^2 * (1/k + 2 * ∑_{t < k, p∤t} 1/t) (mod p^4)
        have hQnd_lin : PDiv p 3
            ((Qnd k - 1) + (p : ℚ) ^ 2 * ((k : ℚ)⁻¹ +
              2 * ∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹)) := by
          set S := (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t)
          have hf : ∀ t ∈ S, PDiv p 2 ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1) := by
            intro t ht
            simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht
            have hct : Nat.Coprime t p := coprime_of_not_dvd hp ht.2
            have hrew_t : (1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1 =
                (N : ℚ) * (-2 * (t : ℚ) ^ 3 + 2 * (N : ℚ) ^ 2 * (t : ℚ) - (N : ℚ) ^ 3) /
                  ((t ^ 4 : ℕ) : ℚ) := by
              have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [ht0]; ring
            rw [hrew_t]
            have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 3 + 2 * (N : ℚ) ^ 2 * (t : ℚ) - (N : ℚ) ^ 3) :=
              PDiv.of_int_eq (-2 * (t : ℤ) ^ 3 + 2 * (N : ℤ) ^ 2 * (t : ℤ) - (N : ℤ) ^ 3) (by push_cast; ring)
            exact ((PDiv.natCast_pow_dvd (dvd_refl (p ^ 2))).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)
          have hlin := prod_one_add_sub_linear hp S
            (fun t => (1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1) hf
          have hsp : ∀ t ∈ S, 1 + ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1) =
              (1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) := fun _ _ => by ring
          rw [Finset.prod_congr rfl hsp] at hlin
          have hsum_d : PDiv p 3
              ((∑ t ∈ S, ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1)) +
                2 * (p : ℚ) ^ 2 * ∑ t ∈ S, (t : ℚ)⁻¹) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply PDiv.sum hp; intro t ht
            simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht
            have hct : Nat.Coprime t p := coprime_of_not_dvd hp ht.2
            have hrew_t : ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1) +
                2 * (p : ℚ) ^ 2 * (t : ℚ)⁻¹ =
                (p : ℚ) ^ 6 * (2 * (t : ℚ) - (p : ℚ) ^ 2) / ((t ^ 4 : ℕ) : ℚ) := by
              have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              simp only [N]; push_cast; field_simp [ht0]; ring
            rw [hrew_t]
            have hpoly : PDiv p 0 (2 * (t : ℚ) - (p : ℚ) ^ 2) :=
              PDiv.of_int_eq (2 * (t : ℤ) - (p : ℤ) ^ 2) (by push_cast; ring)
            exact (((PDiv.pow_p p 6).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)).mono (by omega)
          set P : ℚ := ∏ t ∈ S, ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)))
          have hP_sub : PDiv p 3 (P - 1 + 2 * (p : ℚ) ^ 2 * ∑ t ∈ S, (t : ℚ)⁻¹) := by
            have hcomb : P - 1 + 2 * (p : ℚ) ^ 2 * ∑ t ∈ S, (t : ℚ)⁻¹ =
                (P - 1 - ∑ t ∈ S, ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1)) +
                ((∑ t ∈ S, ((1 - (N : ℚ) / (t : ℚ)) ^ 3 * (1 + (N : ℚ) / (t : ℚ)) - 1)) +
                  2 * (p : ℚ) ^ 2 * ∑ t ∈ S, (t : ℚ)⁻¹) := by ring
            rw [hcomb]; exact (hlin.mono (by omega)).add hp hsum_d
          have hP2 : PDiv p 2 (P - 1) := by
            have hS0 : PDiv p 0 (∑ t ∈ S, (t : ℚ)⁻¹) := by
              apply PDiv.sum hp; intro t ht; simp only [S, Finset.mem_filter] at ht
              exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp ht.2)
            have h2p2 : PDiv p 2 (2 * (p : ℚ) ^ 2 * ∑ t ∈ S, (t : ℚ)⁻¹) :=
              ((PDiv.intCast p 2).zero_mul (PDiv.pow_p p 2)).mul_zero hS0
            simpa using (hP_sub.mono (by omega : 2 ≤ 3)).sub hp h2p2
          have hNk : PDiv p 2 ((N : ℚ) / (k : ℚ)) :=
            (PDiv.natCast_pow_dvd (dvd_refl (p ^ 2))).div_nat_coprime hck
          have hrew_Q : (Qnd k - 1) + (p : ℚ) ^ 2 * ((k : ℚ)⁻¹ + 2 * ∑ t ∈ S, (t : ℚ)⁻¹) =
              (P - 1 + 2 * (p : ℚ) ^ 2 * ∑ t ∈ S, (t : ℚ)⁻¹) - ((N : ℚ) / (k : ℚ)) * (P - 1) := by
            simp only [Qnd, S, P, N]; push_cast; ring
          rw [hrew_Q]
          exact hP_sub.sub hp ((hNk.mul hP2).mono (by omega))
        -- 2. ∑_{t < k, p∤t} 1/t ≡ ∑_{i=1}^{j-1} 1/i (mod p)
        have hS_mod : PDiv p 1
            ((∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹) -
              ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹) := by
          have hsplit_S : (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t) =
              USet p q 1 ∪ (Finset.Ico 1 j).image (fun i => q * p + i) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, mem_USet, pow_one,
              Finset.mem_image, Finset.mem_Ico]
            have hqp : q * p = p * q := mul_comm q p
            constructor
            · rintro ⟨⟨ht1, htle⟩, hnd⟩
              by_cases hltq : t < q * p
              · exact Or.inl ⟨hltq, hnd⟩
              · right
                have hgtq : q * p < t := by
                  have hne : t ≠ q * p := fun h => hnd (h ▸ dvd_mul_left p q)
                  omega
                refine ⟨t - q * p, ⟨by omega, by simp only [k, pow_one] at htle; omega⟩, by omega⟩
            · rintro (⟨hlt, hnd⟩ | ⟨i, ⟨hi1, hij⟩, rfl⟩)
              · have ht1 : 1 ≤ t := by
                  by_contra h0
                  have ht0 : t = 0 := by omega
                  exact hnd (ht0 ▸ dvd_zero p)
                exact ⟨⟨ht1, by simp only [k, pow_one]; omega⟩, hnd⟩
              · refine ⟨⟨by omega, by simp only [k, pow_one]; omega⟩, fun hd => ?_⟩
                have := (Nat.dvd_add_right (dvd_mul_left p q)).mp hd
                have := Nat.le_of_dvd (by omega) this; omega
          have hdisj : Disjoint (USet p q 1) ((Finset.Ico 1 j).image (fun i => q * p + i)) := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            simp only [mem_USet, pow_one, Finset.mem_image, Finset.mem_Ico] at ht1 ht2
            rcases ht2 with ⟨i, ⟨_, _⟩, rfl⟩; omega
          rw [hsplit_S, Finset.sum_union hdisj,
              Finset.sum_image (fun a _ b _ h => by omega)]
          have hE1_p : PDiv p 1 (∑ t ∈ USet p q 1, (t : ℚ)⁻¹) := by
            have := E1_pdiv_bound (p := p) (m := q) (v := 0) hp hp5
            simp only [E1, pow_zero, mul_one] at this
            exact this.mono (by omega)
          have htail : PDiv p 1
              ((∑ i ∈ Finset.Ico 1 j, ((q * p + i : ℕ) : ℚ)⁻¹) -
                ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹) := by
            rw [← Finset.sum_sub_distrib]
            apply PDiv.sum hp; intro i hi; rw [Finset.mem_Ico] at hi
            have hci : Nat.Coprime i p := coprime_of_not_dvd hp (fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega)
            have hnd_i : ¬ p ∣ (q * p + i) := fun hd => by
              have := (Nat.dvd_add_right (dvd_mul_left p q)).mp hd
              have := Nat.le_of_dvd (by omega) this; omega
            have hcbi : Nat.Coprime (q * p + i) p := coprime_of_not_dvd hp hnd_i
            have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hbi0 : ((q * p + i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hrew_i : ((q * p + i : ℕ) : ℚ)⁻¹ - (i : ℚ)⁻¹ =
                (p : ℚ) * (-(q : ℚ)) / (((i * (q * p + i) : ℕ) : ℚ)) := by
              push_cast; field_simp [hi0, hbi0]; ring
            rw [hrew_i]
            exact ((PDiv.p p).mul_zero (PDiv.of_int_eq (-(q : ℤ)) (by push_cast; ring))).div_nat_coprime
              (hci.mul_left hcbi)
          have hcomb : (∑ t ∈ USet p q 1, (t : ℚ)⁻¹) +
                (∑ i ∈ Finset.Ico 1 j, ((q * p + i : ℕ) : ℚ)⁻¹) -
                ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹ =
              (∑ t ∈ USet p q 1, (t : ℚ)⁻¹) +
                ((∑ i ∈ Finset.Ico 1 j, ((q * p + i : ℕ) : ℚ)⁻¹) -
                  ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹) := by ring
          rw [hcomb]; exact hE1_p.add hp htail
        -- 3. Combine: k^(-3) * G58 p 2 1 q ≡ j^(-3) (mod p) and Qnd k - 1 ≡ -p^2 * (...) (mod p^3)
        have hinv_k_j : PDiv p 1 ((k : ℚ)⁻¹ - (j : ℚ)⁻¹) := by
          have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hrew_kj : (k : ℚ)⁻¹ - (j : ℚ)⁻¹ = (p : ℚ) * (-(q : ℚ)) / (((k * j : ℕ) : ℚ)) := by
            simp only [k, pow_one]; push_cast; field_simp [hk0, hj0]; ring
          rw [hrew_kj]
          exact ((PDiv.p p).mul_zero (PDiv.of_int_eq (-(q : ℤ)) (by push_cast; ring))).div_nat_coprime
            (hck.mul_left hcj)
        have hQnd_mod : PDiv p 3
            ((Qnd k - 1) - (-(p : ℚ) ^ 2 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹))) := by
          have h1 : PDiv p 1 (((k : ℚ)⁻¹ + 2 * ∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹) -
              ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) := by
            have hrew1 : ((k : ℚ)⁻¹ + 2 * ∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹) -
                ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹) =
                ((k : ℚ)⁻¹ - (j : ℚ)⁻¹) + 2 * ((∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹) -
                  ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹) := by ring
            rw [hrew1]; exact hinv_k_j.add hp ((PDiv.intCast p 2).zero_mul hS_mod)
          have h2 : PDiv p 3 ((p : ℚ) ^ 2 *
              (((k : ℚ)⁻¹ + 2 * ∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹) -
                ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹))) := by
            simpa using (PDiv.pow_p p 2).mul h1
          have hcomb : (Qnd k - 1) - (-(p : ℚ) ^ 2 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) =
              ((Qnd k - 1) + (p : ℚ) ^ 2 * ((k : ℚ)⁻¹ + 2 * ∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹)) -
              (p : ℚ) ^ 2 * (((k : ℚ)⁻¹ + 2 * ∑ t ∈ (Finset.Icc 1 (k - 1)).filter (fun t => ¬ p ∣ t), (t : ℚ)⁻¹) -
                ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) := by ring
          rw [hcomb]; exact hQnd_lin.sub hp h2
        have hG1 : PDiv p 1 (G58 p 2 1 q - 1) := by
          have := G58_step_pdiv (p := p) (r := 2) (d := 1) (t := q) hp (by norm_num)
          rw [Nat.div_eq_of_lt hq] at this
          simpa [G58] using this
        have hfront_diff : PDiv p 1 (((k : ℚ)⁻¹) ^ 3 * G58 p 2 1 q - ((j : ℚ)⁻¹) ^ 3) := by
          have hk3 : PDiv p 1 (((k : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3) :=
            PDiv.pow_sub_pow hp (PDiv.inv_nat_coprime hck) (PDiv.inv_nat_coprime hcj) hinv_k_j 3
          have hrew_f : ((k : ℚ)⁻¹) ^ 3 * G58 p 2 1 q - ((j : ℚ)⁻¹) ^ 3 =
              ((k : ℚ)⁻¹) ^ 3 * (G58 p 2 1 q - 1) + (((k : ℚ)⁻¹) ^ 3 - ((j : ℚ)⁻¹) ^ 3) := by ring
          rw [hrew_f]
          exact (((PDiv.inv_nat_coprime hck).pow 3).zero_mul hG1).add hp hk3
        have hB2 : PDiv p 2 (-(p : ℚ) ^ 2 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) := by
          have h0 : PDiv p 0 ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹) := by
            refine (PDiv.inv_nat_coprime hcj).add hp ((PDiv.intCast p 2).zero_mul ?_)
            apply PDiv.sum hp; intro i hi; rw [Finset.mem_Ico] at hi
            exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega))
          exact (PDiv.pow_p p 2).neg.mul_zero h0
        have hfront0 : PDiv p 0 (((k : ℚ)⁻¹) ^ 3 * G58 p 2 1 q) :=
          ((PDiv.inv_nat_coprime hck).pow 3).mul (G58_int p 2 1 q)
        rw [hk_div]
        have hfinal_rew : ((k : ℚ)⁻¹) ^ 3 * G58 p 2 1 q * (Qnd k - 1) - Cj j =
            (((k : ℚ)⁻¹) ^ 3 * G58 p 2 1 q) *
              ((Qnd k - 1) - (-(p : ℚ) ^ 2 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹))) +
            (((k : ℚ)⁻¹) ^ 3 * G58 p 2 1 q - ((j : ℚ)⁻¹) ^ 3) *
              (-(p : ℚ) ^ 2 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) := by
          simp only [Cj]; ring
        rw [hfinal_rew]
        exact (hfront0.zero_mul hQnd_mod).add hp (by simpa [add_comm] using hfront_diff.mul hB2)
      -- Now ∑_{q ∈ range p} ∑_j Cj j = p * ∑_j Cj j has PDiv p 3!
      have hconst_p3 : PDiv p 3 (∑ _q ∈ Finset.range p, ∑ j ∈ USet p 1 1, Cj j) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hCj2 : PDiv p 2 (∑ j ∈ USet p 1 1, Cj j) := by
          apply PDiv.sum hp; intro j hj
          have hjm := mem_USet.mp hj; rw [one_mul, pow_one] at hjm
          have hcj : Nat.Coprime j p := coprime_of_not_dvd hp hjm.2
          have h0 : PDiv p 0 (((j : ℚ)⁻¹) ^ 3 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) := by
            refine ((PDiv.inv_nat_coprime hcj).pow 3).mul
              ((PDiv.inv_nat_coprime hcj).add hp ((PDiv.intCast p 2).zero_mul ?_))
            apply PDiv.sum hp; intro i hi; rw [Finset.mem_Ico] at hi
            exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega))
          have hrew_c : Cj j = -(p : ℚ) ^ 2 *
              (((j : ℚ)⁻¹) ^ 3 * ((j : ℚ)⁻¹ + 2 * ∑ i ∈ Finset.Ico 1 j, (i : ℚ)⁻¹)) := by
            simp only [Cj]; ring
          rw [hrew_c]; exact (PDiv.pow_p p 2).neg.mul_zero h0
        simpa [add_comm] using (PDiv.p p).mul hCj2
      simpa using hdiff_q.add hp hconst_p3
  have hcomb : (∑ k ∈ USet p 1 r, ((k : ℚ)⁻¹) ^ 3 * G58 p r 1 (k / p) * Qnd k) =
      (∑ k ∈ USet p 1 r, G58 p r 1 (k / p) * ((k : ℚ)⁻¹) ^ 3) +
      (∑ k ∈ USet p 1 r, ((k : ℚ)⁻¹) ^ 3 * G58 p r 1 (k / p) * (Qnd k - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcomb]; exact hlead.add hp hdiff

-- ============================================================
-- Step 15: Conjecture 3 — S_div (p ∣ k) has PDiv p (3*r + 3)
-- ============================================================

private lemma f58_scale_pdiv_6 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm1 : 1 ≤ m) (hmp : m < p) :
    ∀ d : ℕ, PDiv p 6 ((f58 (p ^ (d + 1)) (m * p ^ d) : ℚ) - (f58 p m : ℚ))
  | 0 => by simp; exact PDiv.zero p 6
  | d + 1 => by
    have ih := f58_scale_pdiv_6 hp hp5 hm1 hmp d
    have hstep : PDiv p 6
        ((f58 (p ^ (d + 2)) (m * p ^ (d + 1)) : ℚ) - (f58 (p ^ (d + 1)) (m * p ^ d) : ℚ)) := by
      have hpow1 : p ^ (d + 2) = p * p ^ (d + 1) := by rw [pow_succ, mul_comm]
      have hpow2 : m * p ^ (d + 1) = p * (m * p ^ d) := by rw [pow_succ]; ring
      rw [hpow1, hpow2]
      have hmu1 : 1 ≤ m * p ^ d := by have := pow_pos hp.pos d; nlinarith
      have hmuM : m * p ^ d < p ^ (d + 1) := by
        rw [pow_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hmp (pow_pos hp.pos d)
      have hM_dvd : p ^ (d + 1 - 1) ∣ p ^ (d + 1) := by
        simp only [Nat.add_sub_cancel]; exact pow_dvd_pow p (by omega)
      -- Use f58_div_step_pdiv at r = d + 2:
      have hs := f58_div_step_pdiv (p := p) (M := p ^ (d + 1)) (u := m * p ^ d) (r := d + 2)
        hp hp5 (by omega) (by simp) hmu1 hmuM
      have : Fact p.Prime := ⟨hp⟩
      have hv : padicValNat p (m * p ^ d) = d := by
        have hm_nd : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        rw [padicValNat.mul (by omega) (pow_pos hp.pos d).ne',
            padicValNat.eq_zero_of_not_dvd hm_nd, zero_add, padicValNat.prime_pow]
      have hmin : min (padicValNat p (m * p ^ d)) (d + 2 - 1) = d := by rw [hv]; omega
      rw [hmin] at hs
      exact hs.mono (by omega)
    have hcomb : (f58 (p ^ (d + 2)) (m * p ^ (d + 1)) : ℚ) - (f58 p m : ℚ) =
        ((f58 (p ^ (d + 2)) (m * p ^ (d + 1)) : ℚ) - (f58 (p ^ (d + 1)) (m * p ^ d) : ℚ)) +
        ((f58 (p ^ (d + 1)) (m * p ^ d) : ℚ) - (f58 p m : ℚ)) := by ring
    rw [hcomb]; exact hstep.add hp ih

private lemma f58_scale_pdiv_9 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : m ∈ USet p 1 2) :
    ∀ d : ℕ, PDiv p 7 ((f58 (p ^ (d + 2)) (m * p ^ d) : ℚ) - (p : ℚ) ^ 6 / (m : ℚ) ^ 3)
  | 0 => by
    simp only [zero_add, pow_zero, mul_one]
    have hmm := mem_USet.mp hm; rw [one_mul] at hmm
    have hm1 := pos_of_mem_USet hm
    have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hmm.2
    rw [f58_eq_prod (p ^ 2) m hm1 hmm.1]
    have hIcc : Finset.Icc 1 (m - 1) = (Finset.Icc 1 (m - 1)) := rfl
    rw [Icc_split_dvd_prod p (m - 1) hp]
    have hdiv_mm1 : (m - 1) / p = m / p := by
      have hmod_pos : 1 ≤ m % p := by
        have : m % p ≠ 0 := fun h => hmm.2 (Nat.dvd_of_mod_eq_zero h); omega
      have hmod_lt : m % p < p := Nat.mod_lt m hp.pos
      have hm_eq : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
      have hmm1 : m - 1 = p * (m / p) + (m % p - 1) := by omega
      rw [hmm1, Nat.mul_add_div hp.pos, show (m % p - 1) / p = 0 from Nat.div_eq_of_lt (by omega),
        add_zero]
    rw [hdiv_mm1]
    -- p|t part is G58 p 2 1 (m/p), which ≡ 1 (mod p)
    have hdiv_prod : (∏ t ∈ Finset.Icc 1 (m / p),
          ((1 - ((p ^ 2 : ℕ) : ℚ) / ((p * t : ℕ) : ℚ)) ^ 3 *
            (1 + ((p ^ 2 : ℕ) : ℚ) / ((p * t : ℕ) : ℚ)))) = G58 p 2 1 (m / p) := by
      simp only [G58, show 2 - 1 = 1 by norm_num, pow_one]
      have hlt_p : m / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [← sq]; exact hmm.1)
      rw [choose_sub_one_eq_prod p (m / p) hlt_p, choose_add_eq_prod p (m / p)]
      have h1 : ∀ t ∈ Finset.Icc 1 (m / p),
          ((p : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (p : ℚ) / (t : ℚ)) := by
        intro t ht; have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        field_simp [ht0]; ring
      have h2 : ∀ t ∈ Finset.Icc 1 (m / p),
          ((p : ℚ) + (t : ℚ)) / (t : ℚ) = 1 + (p : ℚ) / (t : ℚ) := by
        intro t ht; have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        field_simp [ht0]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
      conv_rhs =>
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      have hsign : (-1 : ℚ) ^ (m / p) * ((-1 : ℚ) ^ (m / p)) ^ 3 = 1 := by
        rw [← pow_mul, ← pow_add, show m / p + m / p * 3 = 2 * (2 * (m / p)) by ring, pow_mul]; norm_num
      have hsimp : ∀ t ∈ Finset.Icc 1 (m / p),
          (1 - ((p ^ 2 : ℕ) : ℚ) / ((p * t : ℕ) : ℚ)) ^ 3 *
            (1 + ((p ^ 2 : ℕ) : ℚ) / ((p * t : ℕ) : ℚ)) =
            (1 - (p : ℚ) / (t : ℚ)) ^ 3 * (1 + (p : ℚ) / (t : ℚ)) := by
        intro t ht
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
        push_cast; field_simp [hp0, ht0]
      rw [Finset.prod_congr rfl hsimp, Finset.prod_mul_distrib, Finset.prod_pow]
      calc (∏ t ∈ Finset.Icc 1 (m / p), (1 - (p : ℚ) / (t : ℚ))) ^ 3 *
            ∏ t ∈ Finset.Icc 1 (m / p), (1 + (p : ℚ) / (t : ℚ))
          = 1 * ((∏ t ∈ Finset.Icc 1 (m / p), (1 - (p : ℚ) / (t : ℚ))) ^ 3 *
              ∏ t ∈ Finset.Icc 1 (m / p), (1 + (p : ℚ) / (t : ℚ))) := (one_mul _).symm
        _ = ((-1 : ℚ) ^ (m / p) * ((-1 : ℚ) ^ (m / p)) ^ 3) *
              ((∏ t ∈ Finset.Icc 1 (m / p), (1 - (p : ℚ) / (t : ℚ))) ^ 3 *
                ∏ t ∈ Finset.Icc 1 (m / p), (1 + (p : ℚ) / (t : ℚ))) := by rw [hsign]
        _ = _ := by ring
    rw [hdiv_prod]
    have hlt_p : m / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [← sq]; exact hmm.1)
    have hG1 : PDiv p 1 (G58 p 2 1 (m / p) - 1) := by
      have := G58_step_pdiv (p := p) (r := 2) (d := 1) (t := m / p) hp (by norm_num)
      rw [Nat.div_eq_of_lt hlt_p] at this
      simpa [G58] using this
    have hQ1 : PDiv p 1 (1 - ((p ^ 2 : ℕ) : ℚ) / (m : ℚ) - 1) := by
      have : 1 - ((p ^ 2 : ℕ) : ℚ) / (m : ℚ) - 1 = -(((p ^ 2 : ℕ) : ℚ) / (m : ℚ)) := by ring
      rw [this]; exact ((PDiv.natCast_pow_dvd (dvd_refl (p ^ 2))).div_nat_coprime hcm).neg.mono (by omega)
    have hQ2 : PDiv p 1
        ((∏ t ∈ (Finset.Icc 1 (m - 1)).filter (fun t => ¬ p ∣ t),
          ((1 - ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) ^ 3 * (1 + ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)))) - 1) := by
      have hrew : ∀ t ∈ (Finset.Icc 1 (m - 1)).filter (fun t => ¬ p ∣ t),
          (1 - ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) ^ 3 * (1 + ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) =
            1 + ((1 - ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) ^ 3 * (1 + ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) - 1) :=
        fun _ _ => by ring
      rw [Finset.prod_congr rfl hrew]
      apply prod_one_add_sub_one hp
      intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp ht.2
      have hrew_t : (1 - ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) ^ 3 * (1 + ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) - 1 =
          (p : ℚ) ^ 2 * (-2 * (t : ℚ) ^ 3 + 2 * (p : ℚ) ^ 4 * (t : ℚ) - (p : ℚ) ^ 6) /
            ((t ^ 4 : ℕ) : ℚ) := by
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [ht0]; ring
      rw [hrew_t]
      have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 3 + 2 * (p : ℚ) ^ 4 * (t : ℚ) - (p : ℚ) ^ 6) :=
        PDiv.of_int_eq (-2 * (t : ℤ) ^ 3 + 2 * (p : ℤ) ^ 4 * (t : ℤ) - (p : ℤ) ^ 6) (by push_cast; ring)
      exact (((PDiv.pow_p p 2).mul_zero hpoly).div_nat_coprime (hct.pow_left 4)).mono (by omega)
    have hprod1 := PDiv.mul_sub_one hp hQ1 (PDiv.mul_sub_one hp hG1 hQ2)
    have hfront : PDiv p 6 ((p : ℚ) ^ 6 / (m : ℚ) ^ 3) := by
      have : (p : ℚ) ^ 6 / (m : ℚ) ^ 3 = (p : ℚ) ^ 6 / ((m ^ 3 : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; exact (PDiv.pow_p p 6).div_nat_coprime (hcm.pow_left 3)
    have hrew_all : (((p ^ 2 : ℕ) : ℚ) ^ 3 / (m : ℚ) ^ 3) * (1 - ((p ^ 2 : ℕ) : ℚ) / (m : ℚ)) *
          (G58 p 2 1 (m / p) * ∏ t ∈ (Finset.Icc 1 (m - 1)).filter (fun t => ¬ p ∣ t),
            ((1 - ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) ^ 3 * (1 + ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)))) -
          (p : ℚ) ^ 6 / (m : ℚ) ^ 3 =
        ((p : ℚ) ^ 6 / (m : ℚ) ^ 3) *
          ((1 - ((p ^ 2 : ℕ) : ℚ) / (m : ℚ)) *
            (G58 p 2 1 (m / p) * ∏ t ∈ (Finset.Icc 1 (m - 1)).filter (fun t => ¬ p ∣ t),
              ((1 - ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)) ^ 3 * (1 + ((p ^ 2 : ℕ) : ℚ) / (t : ℚ)))) - 1) := by
      push_cast; ring
    rw [hrew_all]; simpa using hfront.mul hprod1
  | d + 1 => by
    have ih := f58_scale_pdiv_9 hp hp5 hm d
    have hmm := mem_USet.mp hm; rw [one_mul] at hmm
    have hm1 := pos_of_mem_USet hm
    have hstep : PDiv p 7
        ((f58 (p ^ (d + 3)) (m * p ^ (d + 1)) : ℚ) - (f58 (p ^ (d + 2)) (m * p ^ d) : ℚ)) := by
      have hpow1 : p ^ (d + 3) = p * p ^ (d + 2) := by rw [pow_succ, mul_comm]
      have hpow2 : m * p ^ (d + 1) = p * (m * p ^ d) := by rw [pow_succ]; ring
      rw [hpow1, hpow2]
      have hmu1 : 1 ≤ m * p ^ d := by have := pow_pos hp.pos d; nlinarith
      have hmuM : m * p ^ d < p ^ (d + 2) := by
        rw [show d + 2 = 2 + d by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hmm.1 (pow_pos hp.pos d)
      have hs := f58_div_step_pdiv (p := p) (M := p ^ (d + 2)) (u := m * p ^ d) (r := d + 3)
        hp hp5 (by omega) (by simp) hmu1 hmuM
      have : Fact p.Prime := ⟨hp⟩
      have hv : padicValNat p (m * p ^ d) = d := by
        rw [padicValNat.mul (by omega) (pow_pos hp.pos d).ne',
            padicValNat.eq_zero_of_not_dvd hmm.2, zero_add, padicValNat.prime_pow]
      have hmin : min (padicValNat p (m * p ^ d)) (d + 3 - 1) = d := by rw [hv]; omega
      rw [hmin] at hs
      exact hs.mono (by omega)
    have hcomb : (f58 (p ^ (d + 3)) (m * p ^ (d + 1)) : ℚ) - (p : ℚ) ^ 6 / (m : ℚ) ^ 3 =
        ((f58 (p ^ (d + 3)) (m * p ^ (d + 1)) : ℚ) - (f58 (p ^ (d + 2)) (m * p ^ d) : ℚ)) +
        ((f58 (p ^ (d + 2)) (m * p ^ d) : ℚ) - (p : ℚ) ^ 6 / (m : ℚ) ^ 3) := by ring
    rw [hcomb]; exact hstep.add hp ih

private lemma R1_cube_R2_quad {p r m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 2 ≤ r) (hvr : r ≤ 2 * v + 2) :
    let u := m * p ^ v
    let R1 : ℚ := ∏ t ∈ USet p u 1, (1 + ((-(p ^ r : ℤ) : ℚ)) / (t : ℚ))
    let R2 : ℚ := ∏ t ∈ USet p u 1, (1 + ((p ^ r : ℕ) : ℚ) / (t : ℚ))
    PDiv p (3 * r)
      (R1 ^ 3 * R2 - 1 + 2 * (p : ℚ) ^ r * E1 p u +
        2 * (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) := by
  intro u R1 R2
  set E1u : ℚ := E1 p u
  set E2u : ℚ := ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2
  have hUSet : USet p u 1 = USet p m (v + 1) := by
    simp only [u, USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hE1 : PDiv p (2 * v + 2) E1u := E1_pdiv_bound hp hp5
  have hE2 : PDiv p (v + 1) E2u := by
    simp only [E2u]; rw [hUSet]
    have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := v + 1) hp hp5 (by omega)).mono
      (by omega : v + 1 ≤ 2 * (v + 1))
    have hS2 : PDiv p (v + 1) ((m : ℚ) * S2 p (v + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hblk.add hp hS2
  have hf1 : ∀ t ∈ USet p u 1, PDiv p r (((-(p ^ r : ℤ) : ℚ)) / (t : ℚ)) := fun t ht =>
    (PDiv.intCast_pow_dvd (dvd_neg.mpr (dvd_refl ((p : ℤ) ^ r)))).div_nat_coprime
      (coprime_of_not_dvd hp (mem_USet.mp ht).2)
  have hf2 : ∀ t ∈ USet p u 1, PDiv p r (((p ^ r : ℕ) : ℚ) / (t : ℚ)) := fun t ht =>
    (PDiv.natCast_pow_dvd (dvd_refl (p ^ r))).div_nat_coprime
      (coprime_of_not_dvd hp (mem_USet.mp ht).2)
  have hq1 := prod_one_add_sub_quad hp (by omega) (USet p u 1) _ hf1
  have hq2 := prod_one_add_sub_quad hp (by omega) (USet p u 1) _ hf2
  have hsum1_n : ∑ t ∈ USet p u 1, ((-(p ^ r : ℤ) : ℚ)) / (t : ℚ) = -(p : ℚ) ^ r * E1u := by
    simp only [E1u, E1, div_eq_mul_inv, ← Finset.mul_sum]; push_cast; ring
  have hsum1_p : ∑ t ∈ USet p u 1, ((p ^ r : ℕ) : ℚ) / (t : ℚ) = (p : ℚ) ^ r * E1u := by
    simp only [E1u, E1, div_eq_mul_inv, ← Finset.mul_sum]; push_cast; rfl
  have hsum2_n : ∑ t ∈ USet p u 1, (((-(p ^ r : ℤ) : ℚ)) / (t : ℚ)) ^ 2 = (p : ℚ) ^ (2 * r) * E2u := by
    simp only [E2u, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by
      push_cast; rw [show (p : ℚ) ^ (2 * r) = ((p : ℚ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]; ring
  have hsum2_p : ∑ t ∈ USet p u 1, (((p ^ r : ℕ) : ℚ) / (t : ℚ)) ^ 2 = (p : ℚ) ^ (2 * r) * E2u := by
    simp only [E2u, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by
      push_cast; rw [show (p : ℚ) ^ (2 * r) = ((p : ℚ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]; ring
  rw [hsum1_n, hsum2_n] at hq1
  rw [hsum1_p, hsum2_p] at hq2
  set X : ℚ := -(p : ℚ) ^ r * E1u
  set Y : ℚ := -((p : ℚ) ^ (2 * r) * E2u) / 2
  have hX : PDiv p (r + (2 * v + 2)) X := by
    simp only [X]; exact (PDiv.pow_p p r).neg.mul hE1
  have hY : PDiv p (2 * r + (v + 1)) Y := by
    simp only [Y]
    have := ((PDiv.pow_p p (2 * r)).mul hE2).neg.div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
    simpa using this
  have hX2_div2 : PDiv p (3 * r) (X ^ 2 / 2) := by
    have := (hX.pow 2).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
    exact (by simpa using this : PDiv p (2 * (r + (2 * v + 2))) (X ^ 2 / 2)).mono (by omega)
  have hR1_app : PDiv p (3 * r) (R1 - (1 + X + Y)) := by
    have hrew : R1 - (1 + X + Y) =
        (R1 - 1 - -(p : ℚ) ^ r * E1u - ((-(p : ℚ) ^ r * E1u) ^ 2 - (p : ℚ) ^ (2 * r) * E2u) / 2) +
        X ^ 2 / 2 := by simp only [X, Y]; ring
    rw [hrew]; exact hq1.add hp hX2_div2
  have hR2_app : PDiv p (3 * r) (R2 - (1 - X + Y)) := by
    have hrew : R2 - (1 - X + Y) =
        (R2 - 1 - (p : ℚ) ^ r * E1u - (((p : ℚ) ^ r * E1u) ^ 2 - (p : ℚ) ^ (2 * r) * E2u) / 2) +
        X ^ 2 / 2 := by simp only [X, Y]; ring
    rw [hrew]; exact hq2.add hp hX2_div2
  set A1 : ℚ := 1 + X + Y
  set A2 : ℚ := 1 - X + Y
  have hX0 : PDiv p 0 X := hX.mono (Nat.zero_le _)
  have hY0 : PDiv p 0 Y := hY.mono (Nat.zero_le _)
  have hA10 : PDiv p 0 A1 := ((PDiv.intCast p 1).add hp hX0).add hp hY0
  have hA20 : PDiv p 0 A2 := ((PDiv.intCast p 1).sub hp hX0).add hp hY0
  have hR10 : PDiv p 0 R1 := by
    have := (hR1_app.mono (Nat.zero_le _)).add hp hA10; simpa using this
  have hR20 : PDiv p 0 R2 := by
    have := (hR2_app.mono (Nat.zero_le _)).add hp hA20; simpa using this
  have hdiff_R : PDiv p (3 * r) (R1 ^ 3 * R2 - A1 ^ 3 * A2) := by
    have h3 := PDiv.pow_sub_pow hp hR10 hA10 hR1_app 3
    have hrew : R1 ^ 3 * R2 - A1 ^ 3 * A2 =
        R1 ^ 3 * (R2 - A2) + (R1 ^ 3 - A1 ^ 3) * A2 := by ring
    rw [hrew]
    exact ((hR10.pow 3).zero_mul hR2_app).add hp (h3.mul_zero hA20)
  have hA_exp : PDiv p (3 * r) (A1 ^ 3 * A2 - (1 + 2 * X + 4 * Y)) := by
    have hrew : A1 ^ 3 * A2 - (1 + 2 * X + 4 * Y) =
        X ^ 2 * (-2 * X - 2 * X * Y - X ^ 2) +
        Y ^ 2 * (6 + 6 * X + 4 * Y + 2 * X * Y + Y ^ 2) +
        X * Y * (6) := by simp only [A1, A2]; ring
    rw [hrew]
    have hp1 : PDiv p 0 (-2 * X - 2 * X * Y - X ^ 2) :=
      (((PDiv.intCast p (-2)).zero_mul hX0).sub hp (((PDiv.intCast p 2).zero_mul hX0).mul hY0)).sub hp
        (hX0.pow 2)
    have hp2 : PDiv p 0 (6 + 6 * X + 4 * Y + 2 * X * Y + Y ^ 2) :=
      ((((PDiv.intCast p 6).add hp ((PDiv.intCast p 6).zero_mul hX0)).add hp
        ((PDiv.intCast p 4).zero_mul hY0)).add hp (((PDiv.intCast p 2).zero_mul hX0).mul hY0)).add hp
        (hY0.pow 2)
    have h1 : PDiv p (3 * r) (X ^ 2 * (-2 * X - 2 * X * Y - X ^ 2)) :=
      ((hX.pow 2).mul_zero hp1).mono (by omega)
    have h2 : PDiv p (3 * r) (Y ^ 2 * (6 + 6 * X + 4 * Y + 2 * X * Y + Y ^ 2)) :=
      ((hY.pow 2).mul_zero hp2).mono (by omega)
    have h3 : PDiv p (3 * r) (X * Y * 6) :=
      ((hX.mul hY).mul_zero (PDiv.intCast p 6)).mono (by omega)
    exact (h1.add hp h2).add hp h3
  have hfinal : R1 ^ 3 * R2 - 1 + 2 * (p : ℚ) ^ r * E1u + 2 * (p : ℚ) ^ (2 * r) * E2u =
      (R1 ^ 3 * R2 - A1 ^ 3 * A2) + (A1 ^ 3 * A2 - (1 + 2 * X + 4 * Y)) := by
    simp only [X, Y]; ring
  rw [hfinal]; exact hdiff_R.add hp hA_exp

private lemma S_div_v_sub3_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 3 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ m ∈ USet p 1 2,
        ((f58 (p ^ r) (p * (m * p ^ (r - 3))) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ (r - 3)) : ℚ))) := by
  set v := r - 3
  have hM_eq : p ^ (r - 1) = p ^ (v + 2) := by congr 1; omega
  have hN_eq : p ^ r = p * p ^ (r - 1) := pow_eq_mul_pow_sub_one p r (by omega)
  -- For each m ∈ USet p 1 2, f58(M, m*p^v) = p^6/m^3 + O(p^7) and ratio - 1 = m^2*p^(2r-2)*S2(r-2) + O(p^(3r-3))
  have hterm : ∀ m ∈ USet p 1 2,
      PDiv p (3 * r + 3)
        (((f58 (p ^ r) (p * (m * p ^ v)) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ v) : ℚ)) -
          (p : ℚ) ^ (2 * r + 4) * S2 p (v + 1) * (m : ℚ)⁻¹) := by
    intro m hm
    have hmm := mem_USet.mp hm; rw [one_mul] at hmm
    have hm1 := pos_of_mem_USet hm
    have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hmm.2
    have huM : m * p ^ v < p ^ (r - 1) := by
      rw [hM_eq, show v + 2 = 2 + v by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hmm.1 (pow_pos hp.pos v)
    set u := m * p ^ v
    set R1 : ℚ := ∏ t ∈ USet p u 1, (1 + ((-(p ^ r : ℤ) : ℚ)) / (t : ℚ))
    set R2 : ℚ := ∏ t ∈ USet p u 1, (1 + ((p ^ r : ℕ) : ℚ) / (t : ℚ))
    have hrat_eq : (f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ) =
        (f58 (p ^ (r - 1)) u : ℚ) * (R1 ^ 3 * R2 - 1) := by
      rw [hN_eq, f58_ratio_eq p (p ^ (r - 1)) u hp hp5 huM]
      have hcast1 : (∏ t ∈ USet p u 1, (1 + ((-(p * (p ^ (r - 1) : ℕ) : ℤ) : ℚ)) / (t : ℚ))) = R1 := by
        simp only [R1]; refine Finset.prod_congr rfl fun t _ => ?_
        have hN_Q : ((p : ℚ) * ((p ^ (r - 1) : ℕ) : ℚ)) = ((p ^ r : ℕ) : ℚ) := by exact_mod_cast hN_eq.symm
        push_cast at hN_Q ⊢; rw [← hN_Q]
      have hcast2 : (∏ t ∈ USet p u 1, (1 + ((p * p ^ (r - 1) : ℕ) : ℚ) / (t : ℚ))) = R2 := by
        simp only [R2]; refine Finset.prod_congr rfl fun t _ => by rw [← hN_eq]
      rw [hcast1, hcast2]; ring
    rw [hrat_eq]
    have hbase_diff : PDiv p 7 ((f58 (p ^ (r - 1)) u : ℚ) - (p : ℚ) ^ 6 / (m : ℚ) ^ 3) := by
      rw [hM_eq]; exact f58_scale_pdiv_9 hp hp5 hm v
    have hbase_6 : PDiv p 6 (f58 (p ^ (r - 1)) u : ℚ) := by
      have h6 : PDiv p 6 ((p : ℚ) ^ 6 / (m : ℚ) ^ 3) := by
        have : (p : ℚ) ^ 6 / (m : ℚ) ^ 3 = (p : ℚ) ^ 6 / ((m ^ 3 : ℕ) : ℚ) := by push_cast; rfl
        rw [this]; exact (PDiv.pow_p p 6).div_nat_coprime (hcm.pow_left 3)
      simpa using (hbase_diff.mono (by omega : 6 ≤ 7)).add hp h6
    -- Show R1^3*R2 - 1 ≡ m^2 * p^(2r - 2) * S2(v+1) (mod p^(3r - 3))
    have hR_app : PDiv p (3 * r - 3)
        ((R1 ^ 3 * R2 - 1) - (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1)) := by
      -- Linear part of R1, R2 via prod_one_add_sub_linear:
      have hf1 : ∀ t ∈ USet p u 1, PDiv p r (((-(p ^ r : ℤ) : ℚ)) / (t : ℚ)) := fun t ht =>
        (PDiv.intCast_pow_dvd (dvd_neg.mpr (dvd_refl ((p : ℤ) ^ r)))).div_nat_coprime
          (coprime_of_not_dvd hp (mem_USet.mp ht).2)
      have hf2 : ∀ t ∈ USet p u 1, PDiv p r (((p ^ r : ℕ) : ℚ) / (t : ℚ)) := fun t ht =>
        (PDiv.natCast_pow_dvd (dvd_refl (p ^ r))).div_nat_coprime
          (coprime_of_not_dvd hp (mem_USet.mp ht).2)
      have hl1 := prod_one_add_sub_linear hp (USet p u 1) _ hf1
      have hl2 := prod_one_add_sub_linear hp (USet p u 1) _ hf2
      have hsum1 : ∑ t ∈ USet p u 1, ((-(p ^ r : ℤ) : ℚ)) / (t : ℚ) = -(p : ℚ) ^ r * E1 p u := by
        simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]; push_cast; ring
      have hsum2 : ∑ t ∈ USet p u 1, ((p ^ r : ℕ) : ℚ) / (t : ℚ) = (p : ℚ) ^ r * E1 p u := by
        simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]; push_cast; rfl
      rw [hsum1] at hl1; rw [hsum2] at hl2
      -- Wait: 2*r < 3*r - 3 for r >= 4! So we need the QUADRATIC bound, not linear!
      -- Use prod_one_add_sub_quad directly (gives PDiv p (3*r)!) and bound E2 term:
      -- E2u has PDiv p (v+1), so p^(2r)*E2u has PDiv p (2r + v + 1) = PDiv p (3r - 2) ≥ PDiv p (3r - 3)!
      have hUSet : USet p u 1 = USet p m (v + 1) := by
        simp only [u, USet, pow_succ, pow_zero, one_mul, mul_assoc]
      have hE1 : PDiv p (2 * v + 2) (E1 p u) := E1_pdiv_bound hp hp5
      have hE2 : PDiv p (v + 1) (∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) := by
        rw [hUSet]
        have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := v + 1) hp hp5 (by omega)).mono
          (by omega : v + 1 ≤ 2 * (v + 1))
        have hS2 : PDiv p (v + 1) ((m : ℚ) * S2 p (v + 1)) :=
          (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
        simpa using hblk.add hp hS2
      have hq1 := prod_one_add_sub_quad hp (by omega) (USet p u 1) _ hf1
      have hq2 := prod_one_add_sub_quad hp (by omega) (USet p u 1) _ hf2
      have hsum2_n : ∑ t ∈ USet p u 1, (((-(p ^ r : ℤ) : ℚ)) / (t : ℚ)) ^ 2 =
          (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by
          push_cast; rw [show (p : ℚ) ^ (2 * r) = ((p : ℚ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]; ring
      have hsum2_p : ∑ t ∈ USet p u 1, (((p ^ r : ℕ) : ℚ) / (t : ℚ)) ^ 2 =
          (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by
          push_cast; rw [show (p : ℚ) ^ (2 * r) = ((p : ℚ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]; ring
      rw [hsum1, hsum2_n] at hq1; rw [hsum2, hsum2_p] at hq2
      have hq_err : PDiv p (3 * r - 3)
          ((((p : ℚ) ^ r * E1 p u) ^ 2 - (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2) := by
        have ha : PDiv p (3 * r - 3) (((p : ℚ) ^ r * E1 p u) ^ 2) :=
          (((PDiv.pow_p p r).mul hE1).pow 2).mono (by omega)
        have hb : PDiv p (3 * r - 3) ((p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) :=
          ((PDiv.pow_p p (2 * r)).mul hE2).mono (by omega)
        simpa using (ha.sub hp hb).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
      have hR1_lin : PDiv p (3 * r - 3) (R1 - (1 - (p : ℚ) ^ r * E1 p u)) := by
        have hrew : R1 - (1 - (p : ℚ) ^ r * E1 p u) =
            (R1 - 1 - -(p : ℚ) ^ r * E1 p u -
              ((-(p : ℚ) ^ r * E1 p u) ^ 2 - (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2) +
            (((p : ℚ) ^ r * E1 p u) ^ 2 - (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
        rw [hrew]; exact (hq1.mono (by omega)).add hp hq_err
      have hR2_lin : PDiv p (3 * r - 3) (R2 - (1 + (p : ℚ) ^ r * E1 p u)) := by
        have hrew : R2 - (1 + (p : ℚ) ^ r * E1 p u) =
            (R2 - 1 - (p : ℚ) ^ r * E1 p u -
              (((p : ℚ) ^ r * E1 p u) ^ 2 - (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2) +
            (((p : ℚ) ^ r * E1 p u) ^ 2 - (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
        rw [hrew]; exact (hq2.mono (by omega)).add hp hq_err
      set X : ℚ := (p : ℚ) ^ r * E1 p u
      have hX : PDiv p (r + (2 * v + 2)) X := (PDiv.pow_p p r).mul hE1
      have hX0 : PDiv p 0 X := hX.mono (Nat.zero_le _)
      have h1mX : PDiv p 0 (1 - X) := (PDiv.intCast p 1).sub hp hX0
      have h1pX : PDiv p 0 (1 + X) := (PDiv.intCast p 1).add hp hX0
      have hR10 : PDiv p 0 R1 := by
        have := (hR1_lin.mono (Nat.zero_le _)).add hp h1mX; simpa [X] using this
      have hdiff_prod : PDiv p (3 * r - 3) (R1 ^ 3 * R2 - (1 - X) ^ 3 * (1 + X)) := by
        have h3 := PDiv.pow_sub_pow hp hR10 h1mX hR1_lin 3
        have hrew : R1 ^ 3 * R2 - (1 - X) ^ 3 * (1 + X) =
            R1 ^ 3 * (R2 - (1 + X)) + (R1 ^ 3 - (1 - X) ^ 3) * (1 + X) := by ring
        rw [hrew]; exact ((hR10.pow 3).zero_mul hR2_lin).add hp (h3.mul_zero h1pX)
      have hpoly_X : PDiv p (3 * r - 3) ((1 - X) ^ 3 * (1 + X) - (1 - 2 * X)) := by
        have hrew : (1 - X) ^ 3 * (1 + X) - (1 - 2 * X) = X ^ 2 * (2 * X - X ^ 2) := by ring
        rw [hrew]
        have hpX : PDiv p 0 (2 * X - X ^ 2) := ((PDiv.intCast p 2).zero_mul hX0).sub hp (hX0.pow 2)
        exact ((hX.pow 2).mul_zero hpX).mono (by omega)
      have hE1_cong : PDiv p (3 * r - 3)
          ((-2 * X) - (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1)) := by
        have hc := E1_cong_general (p := p) (m := m) (v := v) hp hp5
        have hmul := (PDiv.pow_p p r).neg.mul hc
        have hrew : -((p : ℚ) ^ r) * (2 * E1 p u + (m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) =
            (-2 * X) - (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1) := by
          simp only [X]
          have hpow : (p : ℚ) ^ r * (p : ℚ) ^ (v + 1) = (p : ℚ) ^ (2 * r - 2) := by
            rw [← pow_add]; congr 1; omega
          calc -((p : ℚ) ^ r) * (2 * E1 p u + (m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1))
              = -2 * ((p : ℚ) ^ r * E1 p u) - (m : ℚ) ^ 2 * ((p : ℚ) ^ r * (p : ℚ) ^ (v + 1)) * S2 p (v + 1) := by ring
            _ = _ := by rw [hpow]
        rw [hrew] at hmul
        exact hmul.mono (by omega)
      have hcomb : (R1 ^ 3 * R2 - 1) - (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1) =
          (R1 ^ 3 * R2 - (1 - X) ^ 3 * (1 + X)) + ((1 - X) ^ 3 * (1 + X) - (1 - 2 * X)) +
          ((-2 * X) - (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1)) := by ring
      rw [hcomb]; exact (hdiff_prod.add hp hpoly_X).add hp hE1_cong
    have hlead_R : PDiv p (3 * r - 4) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1)) := by
      have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
      have ha : PDiv p (2 * r - 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2)) :=
        ((PDiv.natCast p m).pow 2).zero_mul (PDiv.pow_p p (2 * r - 2))
      exact (ha.mul hS2).mono (by omega)
    have hcomb : (f58 (p ^ (r - 1)) u : ℚ) * (R1 ^ 3 * R2 - 1) -
          (p : ℚ) ^ (2 * r + 4) * S2 p (v + 1) * (m : ℚ)⁻¹ =
        (f58 (p ^ (r - 1)) u : ℚ) *
          ((R1 ^ 3 * R2 - 1) - (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1)) +
        ((f58 (p ^ (r - 1)) u : ℚ) - (p : ℚ) ^ 6 / (m : ℚ) ^ 3) *
          ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r - 2) * S2 p (v + 1)) := by
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (p : ℚ) ^ 6 * (p : ℚ) ^ (2 * r - 2) = (p : ℚ) ^ (2 * r + 4) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hm0]; rw [← hpow]; ring
    rw [hcomb]
    exact ((hbase_6.mul hR_app).mono (by omega)).add hp ((hbase_diff.mul hlead_R).mono (by omega))
  have hdiff_sum : PDiv p (3 * r + 3)
      ((∑ m ∈ USet p 1 2,
          ((f58 (p ^ r) (p * (m * p ^ v)) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ v) : ℚ))) -
        (p : ℚ) ^ (2 * r + 4) * S2 p (v + 1) * ∑ m ∈ USet p 1 2, (m : ℚ)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact PDiv.sum hp _ _ hterm
  have hmain : PDiv p (3 * r + 3)
      ((p : ℚ) ^ (2 * r + 4) * S2 p (v + 1) * ∑ m ∈ USet p 1 2, (m : ℚ)⁻¹) := by
    have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
    have hE1_2 : PDiv p 4 (∑ m ∈ USet p 1 2, (m : ℚ)⁻¹) := by
      have h := E1_pdiv_bound (p := p) (m := 1) (v := 1) hp hp5
      have hUSet : USet p (1 * p ^ 1) 1 = USet p 1 2 := by simp [USet, pow_succ]
      simp only [E1] at h
      rwa [hUSet] at h
    have hm := ((PDiv.pow_p p (2 * r + 4)).mul hS2).mul hE1_2
    exact hm.mono (by omega)
  simpa using hdiff_sum.add hp hmain

private lemma S_div_v_sub2_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ m ∈ Finset.Ico 1 p,
        ((f58 (p ^ r) (p * (m * p ^ (r - 2))) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ (r - 2)) : ℚ))) := by
  set v := r - 2
  have hM_eq : p ^ (r - 1) = p ^ (v + 1) := by congr 1; omega
  have hN_eq : p ^ r = p * p ^ (r - 1) := pow_eq_mul_pow_sub_one p r (by omega)
  set A1 : ℚ := ∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹
  set A2 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹
  -- Define C_lin (has PDiv p (2*r)) and C_quad (= -2 * p^(2r) * S2(v+1), has PDiv p (3r - 1))
  -- For r = 2: -2*p^2*E1(m) ≡ -p^3*A1*m^2 + p^5*A2*m^2*(m^2 - 1)/2 (mod p^7)
  -- For r ≥ 3: -2*p^r*E1(m*p^v) ≡ p^(2r - 1)*S2(v+1)*m^2 (mod p^(3r))
  set C1 : ℚ := if r = 2 then -(p : ℚ) ^ 3 * A1 else (p : ℚ) ^ (2 * r - 1) * S2 p (v + 1)
  set C2 : ℚ := if r = 2 then (p : ℚ) ^ 5 * A2 / 2 else 0
  have hC1 : PDiv p (3 * r - 2) C1 := by
    by_cases hr2 : r = 2
    · subst hr2; simp only [C1, ite_true]
      have hA1 : PDiv p 1 A1 := A1_pdiv_one hp hp5
      simpa using (PDiv.pow_p p 3).neg.mul hA1
    · simp only [C1, hr2, ite_false]
      have hm := (PDiv.pow_p p (2 * r - 1)).mul (sum_USet_inv_sq (p := p) (e := v + 1) hp hp5 (by omega))
      exact hm.mono (by omega)
  have hC2 : PDiv p (3 * r - 1) C2 := by
    by_cases hr2 : r = 2
    · subst hr2; simp only [C2, ite_true]
      have hA20 : PDiv p 0 A2 := by
        apply PDiv.sum hp; intro j hj; rw [Finset.mem_Ico] at hj
        have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
        have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
        have hrew : ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹ = ((((j * (p - j)) ^ 2 : ℕ) : ℚ))⁻¹ := by
          push_cast; rfl
        rw [hrew]; exact PDiv.inv_nat_coprime ((hcj.mul_left hcpj).pow_left 2)
      have := ((PDiv.pow_p p 5).mul_zero hA20).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
      simpa using this
    · simp only [C2, hr2, ite_false]; exact PDiv.zero p _
  have hS2_v : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
  have hCq : PDiv p (3 * r - 1) (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) := by
    have hm := ((PDiv.intCast p (-2)).zero_mul (PDiv.pow_p p (2 * r))).mul hS2_v
    exact hm.mono (by omega)
  -- For each m ∈ Ico 1 p, expand (f58 N (p*u) - f58 M u) modulo p^(3r + 3)
  have hterm : ∀ m ∈ Finset.Ico 1 p,
      PDiv p (3 * r + 3)
        (((f58 (p ^ r) (p * (m * p ^ v)) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ v) : ℚ)) -
          (((p : ℚ) ^ 3 * C1 * (m : ℚ)⁻¹ -
            (p : ℚ) ^ 4 * C1 * (((m : ℚ)⁻¹) ^ 2 + 2 * (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹)) +
           (p : ℚ) ^ 3 * C2 * ((m : ℚ) - (m : ℚ)⁻¹) +
           (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * ((m : ℚ)⁻¹) ^ 2)) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hcm : Nat.Coprime m p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set u := m * p ^ v
    have huM : u < p ^ (r - 1) := by
      rw [hM_eq, pow_succ, mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hm.2 (pow_pos hp.pos v)
    set R1 : ℚ := ∏ t ∈ USet p u 1, (1 + ((-(p ^ r : ℤ) : ℚ)) / (t : ℚ))
    set R2 : ℚ := ∏ t ∈ USet p u 1, (1 + ((p ^ r : ℕ) : ℚ) / (t : ℚ))
    have hrat_eq : (f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ) =
        (f58 (p ^ (r - 1)) u : ℚ) * (R1 ^ 3 * R2 - 1) := by
      rw [hN_eq, f58_ratio_eq p (p ^ (r - 1)) u hp hp5 huM]
      have hcast1 : (∏ t ∈ USet p u 1, (1 + ((-(p * (p ^ (r - 1) : ℕ) : ℤ) : ℚ)) / (t : ℚ))) = R1 := by
        simp only [R1]; refine Finset.prod_congr rfl fun t _ => ?_
        have hN_Q : ((p : ℚ) * ((p ^ (r - 1) : ℕ) : ℚ)) = ((p ^ r : ℕ) : ℚ) := by exact_mod_cast hN_eq.symm
        push_cast at hN_Q ⊢; rw [← hN_Q]
      have hcast2 : (∏ t ∈ USet p u 1, (1 + ((p * p ^ (r - 1) : ℕ) : ℚ) / (t : ℚ))) = R2 := by
        simp only [R2]; refine Finset.prod_congr rfl fun t _ => by rw [← hN_eq]
      rw [hcast1, hcast2]; ring
    rw [hrat_eq]
    -- 1. Ratio expansion modulo p^(3*r):
    set R_approx : ℚ := C1 * (m : ℚ) ^ 2 + C2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1)) +
      (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ)
    have hR_err : PDiv p (3 * r) ((R1 ^ 3 * R2 - 1) - R_approx) := by
      have hquad := R1_cube_R2_quad (p := p) (r := r) (m := m) (v := v) hp hp5 hr (by omega)
      have hE1_part : PDiv p (3 * r)
          (-2 * (p : ℚ) ^ r * E1 p u - (C1 * (m : ℚ) ^ 2 + C2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1)))) := by
        by_cases hr2 : r = 2
        · subst hr2
          have hv0 : v = 0 := by omega
          simp only [C1, C2, ite_true, u, hv0, pow_zero, mul_one]
          have h0 := E1_cong_v0 (p := p) (m := m) hp hp5
          have hm0' := (PDiv.pow_p p 2).neg.mul h0
          have hrew : -((p : ℚ) ^ 2) * (2 * E1 p m - (p : ℚ) * A1 * (m : ℚ) ^ 2 +
              (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) =
              -2 * (p : ℚ) ^ 2 * E1 p m - (-(p : ℚ) ^ 3 * A1 * (m : ℚ) ^ 2 +
                (p : ℚ) ^ 5 * A2 / 2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1))) := by ring
          rw [hrew] at hm0'
          exact hm0'.mono (by omega)
        · simp only [C1, C2, hr2, ite_false, zero_mul, add_zero]
          have hc := E1_cong_general (p := p) (m := m) (v := v) hp hp5
          have hmul := (PDiv.pow_p p r).neg.mul hc
          have hpow : (p : ℚ) ^ r * (p : ℚ) ^ (v + 1) = (p : ℚ) ^ (2 * r - 1) := by
            rw [← pow_add]; congr 1; omega
          have hrew : -((p : ℚ) ^ r) * (2 * E1 p u + (m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) =
              -2 * (p : ℚ) ^ r * E1 p u - (p : ℚ) ^ (2 * r - 1) * S2 p (v + 1) * (m : ℚ) ^ 2 := by
            calc -((p : ℚ) ^ r) * (2 * E1 p u + (m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1))
                = -2 * (p : ℚ) ^ r * E1 p u - (m : ℚ) ^ 2 * ((p : ℚ) ^ r * (p : ℚ) ^ (v + 1)) * S2 p (v + 1) := by ring
              _ = _ := by rw [hpow]; ring
          rw [hrew] at hmul
          exact hmul.mono (by omega)
      have hE2_part : PDiv p (3 * r)
          (-2 * (p : ℚ) ^ (2 * r) * (∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) -
            (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ)) := by
        have hUSet : USet p u 1 = USet p m (v + 1) := by
          simp only [u, USet, pow_succ, pow_zero, one_mul, mul_assoc]
        rw [hUSet]
        have hblk := sum_USet_inv_sq_blocks (p := p) (m := m) (e := v + 1) hp hp5 (by omega)
        have hmul := ((PDiv.intCast p (-2)).zero_mul (PDiv.pow_p p (2 * r))).mul hblk
        have hrew : ((-2 : ℤ) : ℚ) * (p : ℚ) ^ (2 * r) *
              ((∑ t ∈ USet p m (v + 1), ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p (v + 1)) =
            -2 * (p : ℚ) ^ (2 * r) * (∑ t ∈ USet p m (v + 1), ((t : ℚ)⁻¹) ^ 2) -
              (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ) := by push_cast; ring
        rw [hrew] at hmul
        exact hmul.mono (by omega)
      have hcomb : (R1 ^ 3 * R2 - 1) - R_approx =
          (R1 ^ 3 * R2 - 1 + 2 * (p : ℚ) ^ r * E1 p u +
            2 * (p : ℚ) ^ (2 * r) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) +
          (-2 * (p : ℚ) ^ r * E1 p u - (C1 * (m : ℚ) ^ 2 + C2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1)))) +
          (-2 * (p : ℚ) ^ (2 * r) * (∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) -
            (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ)) := by
        simp only [R_approx]; ring
      rw [hcomb]; exact (hquad.add hp hE1_part).add hp hE2_part
    -- 2. Base expansion modulo p^5:
    set Hm : ℚ := ∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹
    set B_approx : ℚ := ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) * (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * Hm)
    have hB_err : PDiv p 5 ((f58 (p ^ (r - 1)) u : ℚ) - B_approx) := by
      have h1 : PDiv p 6 ((f58 (p ^ (r - 1)) u : ℚ) - (f58 p m : ℚ)) := by
        rw [hM_eq]; exact f58_scale_pdiv_6 hp hp5 hm.1 hm.2 v
      have h2 : PDiv p 5 ((f58 p m : ℚ) - B_approx) := f58_p_expand hp hm.1 hm.2
      have hcomb : (f58 (p ^ (r - 1)) u : ℚ) - B_approx =
          ((f58 (p ^ (r - 1)) u : ℚ) - (f58 p m : ℚ)) + ((f58 p m : ℚ) - B_approx) := by ring
      rw [hcomb]; exact (h1.mono (by omega)).add hp h2
    have hB3 : PDiv p 3 (f58 (p ^ (r - 1)) u : ℚ) := by
      have h3 : PDiv p 3 B_approx := by
        have hHm0 : PDiv p 0 Hm := by
          apply PDiv.sum hp; intro t ht; rw [Finset.mem_Ico] at ht
          exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega))
        have hmid0 : PDiv p 0 (1 - (p : ℚ) / (m : ℚ) - 2 * (p : ℚ) * Hm) :=
          ((PDiv.intCast p 1).sub hp (((PDiv.p p).div_nat_coprime hcm).mono (Nat.zero_le 1))).sub hp
            ((((PDiv.intCast p 2).zero_mul (PDiv.p p)).mul_zero hHm0).mono (Nat.zero_le 1))
        have hf3 : PDiv p 3 ((p : ℚ) ^ 3 / (m : ℚ) ^ 3) := by
          have : (p : ℚ) ^ 3 / (m : ℚ) ^ 3 = (p : ℚ) ^ 3 / ((m ^ 3 : ℕ) : ℚ) := by push_cast; rfl
          rw [this]; exact (PDiv.pow_p p 3).div_nat_coprime (hcm.pow_left 3)
        exact hf3.mul_zero hmid0
      simpa using (hB_err.mono (by omega : 3 ≤ 5)).add hp h3
    have hR_app_bound : PDiv p (3 * r - 2) R_approx := by
      have ha : PDiv p (3 * r - 2) (C1 * (m : ℚ) ^ 2) := hC1.mul_zero ((PDiv.natCast p m).pow 2)
      have hb : PDiv p (3 * r - 2) (C2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1))) :=
        (hC2.mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 2 * ((m : ℤ) ^ 2 - 1)) (by push_cast; ring))).mono (by omega)
      have hc : PDiv p (3 * r - 2) ((-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ)) :=
        (hCq.mul_zero (PDiv.natCast p m)).mono (by omega)
      exact (ha.add hp hb).add hp hc
    -- 3. Cross term: (B_approx - p^3/m^3) * (C2*m^2*(m^2-1) + Cq*m) has PDiv p (4 + (3r-1)) = PDiv p (3r+3)!
    have hB_sub : PDiv p 4 (B_approx - (p : ℚ) ^ 3 / (m : ℚ) ^ 3) := by
      have hHm0 : PDiv p 0 Hm := by
        apply PDiv.sum hp; intro t ht; rw [Finset.mem_Ico] at ht
        exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega))
      have hrew : B_approx - (p : ℚ) ^ 3 / (m : ℚ) ^ 3 =
          ((p : ℚ) ^ 4 / ((m ^ 3 : ℕ) : ℚ)) * (-(m : ℚ)⁻¹ - 2 * Hm) := by
        simp only [B_approx]; push_cast; field_simp [hm0]; ring
      rw [hrew]
      have h0 : PDiv p 0 (-(m : ℚ)⁻¹ - 2 * Hm) :=
        (PDiv.inv_nat_coprime hcm).neg.sub hp ((PDiv.intCast p 2).zero_mul hHm0)
      exact ((PDiv.pow_p p 4).div_nat_coprime (hcm.pow_left 3)).mul_zero h0
    have hR_tail : PDiv p (3 * r - 1)
        (C2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1)) + (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ)) :=
      (hC2.mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 2 * ((m : ℤ) ^ 2 - 1)) (by push_cast; ring))).add hp
        (hCq.mul_zero (PDiv.natCast p m))
    have hcomb_all : (f58 (p ^ (r - 1)) u : ℚ) * (R1 ^ 3 * R2 - 1) -
          (((p : ℚ) ^ 3 * C1 * (m : ℚ)⁻¹ -
            (p : ℚ) ^ 4 * C1 * (((m : ℚ)⁻¹) ^ 2 + 2 * Hm * (m : ℚ)⁻¹)) +
           (p : ℚ) ^ 3 * C2 * ((m : ℚ) - (m : ℚ)⁻¹) +
           (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * ((m : ℚ)⁻¹) ^ 2) =
        (f58 (p ^ (r - 1)) u : ℚ) * ((R1 ^ 3 * R2 - 1) - R_approx) +
        ((f58 (p ^ (r - 1)) u : ℚ) - B_approx) * R_approx +
        (B_approx - (p : ℚ) ^ 3 / (m : ℚ) ^ 3) *
          (C2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1)) + (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * (m : ℚ)) := by
      simp only [R_approx, B_approx]
      field_simp [hm0]; ring
    rw [hcomb_all]
    exact (((hB3.mul hR_err).mono (by omega)).add hp ((hB_err.mul hR_app_bound).mono (by omega))).add hp
      ((hB_sub.mul hR_tail).mono (by omega))
  -- Now sum each of the 4 explicit pieces over m ∈ Ico 1 p!
  have hdiff_sum : PDiv p (3 * r + 3)
      ((∑ m ∈ Finset.Ico 1 p,
          ((f58 (p ^ r) (p * (m * p ^ v)) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ v) : ℚ))) -
        ∑ m ∈ Finset.Ico 1 p,
          (((p : ℚ) ^ 3 * C1 * (m : ℚ)⁻¹ -
            (p : ℚ) ^ 4 * C1 * (((m : ℚ)⁻¹) ^ 2 + 2 * (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹)) +
           (p : ℚ) ^ 3 * C2 * ((m : ℚ) - (m : ℚ)⁻¹) +
           (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * ((m : ℚ)⁻¹) ^ 2)) := by
    rw [← Finset.sum_sub_distrib]
    exact PDiv.sum hp _ _ hterm
  have hmain_sum : PDiv p (3 * r + 3)
      (∑ m ∈ Finset.Ico 1 p,
        (((p : ℚ) ^ 3 * C1 * (m : ℚ)⁻¹ -
          (p : ℚ) ^ 4 * C1 * (((m : ℚ)⁻¹) ^ 2 + 2 * (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹)) +
         (p : ℚ) ^ 3 * C2 * ((m : ℚ) - (m : ℚ)⁻¹) +
         (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * ((m : ℚ)⁻¹) ^ 2)) := by
    have hsplit : (∑ m ∈ Finset.Ico 1 p,
          (((p : ℚ) ^ 3 * C1 * (m : ℚ)⁻¹ -
            (p : ℚ) ^ 4 * C1 * (((m : ℚ)⁻¹) ^ 2 + 2 * (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹)) +
           (p : ℚ) ^ 3 * C2 * ((m : ℚ) - (m : ℚ)⁻¹) +
           (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * ((m : ℚ)⁻¹) ^ 2)) =
        (p : ℚ) ^ 3 * C1 * (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) -
        (p : ℚ) ^ 4 * C1 * ((∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) +
          2 * ∑ m ∈ Finset.Ico 1 p, (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹) +
        (p : ℚ) ^ 3 * C2 * ((∑ m ∈ Finset.Ico 1 p, (m : ℚ)) - ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) +
        (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) *
          (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
      have ha : (p : ℚ) ^ 3 * C1 * (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) =
          ∑ m ∈ Finset.Ico 1 p, (p : ℚ) ^ 3 * C1 * (m : ℚ)⁻¹ := Finset.mul_sum _ _ _
      have hb : (p : ℚ) ^ 4 * C1 * ((∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) +
            2 * ∑ m ∈ Finset.Ico 1 p, (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹) =
          ∑ m ∈ Finset.Ico 1 p, (p : ℚ) ^ 4 * C1 *
            (((m : ℚ)⁻¹) ^ 2 + 2 * (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hc : (p : ℚ) ^ 3 * C2 * ((∑ m ∈ Finset.Ico 1 p, (m : ℚ)) - ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) =
          ∑ m ∈ Finset.Ico 1 p, (p : ℚ) ^ 3 * C2 * ((m : ℚ) - (m : ℚ)⁻¹) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hd : (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) *
            (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) =
          ∑ m ∈ Finset.Ico 1 p, (p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) * ((m : ℚ)⁻¹) ^ 2 :=
        Finset.mul_sum _ _ _
      rw [ha, hb, hc, hd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hsplit]
    have hH2_1 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
      have := sum_USet_inv_sq (p := p) (e := 1) hp hp5 le_rfl
      rwa [USet_one_eq_Ico hp] at this
    have h1 : PDiv p (3 * r + 3) ((p : ℚ) ^ 3 * C1 * ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) :=
      (((PDiv.pow_p p 3).mul hC1).mul (wolstenholme_H1 hp hp5)).mono (by omega)
    have h2 : PDiv p (3 * r + 3)
        ((p : ℚ) ^ 4 * C1 * ((∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) +
          2 * ∑ m ∈ Finset.Ico 1 p, (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹)) := by
      have hHself : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (∑ t ∈ Finset.Ico 1 m, (t : ℚ)⁻¹) * (m : ℚ)⁻¹) :=
        sum_H_div_self hp hp5
      exact (((PDiv.pow_p p 4).mul hC1).mul (hH2_1.add hp ((PDiv.intCast p 2).zero_mul hHself))).mono (by omega)
    have h3 : PDiv p (3 * r + 3)
        ((p : ℚ) ^ 3 * C2 * ((∑ m ∈ Finset.Ico 1 p, (m : ℚ)) - ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹)) := by
      have hsum_m : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (m : ℚ)) := by
        have hsum_nat : (∑ t ∈ Finset.Ico 1 p, t) * 2 = p * (p - 1) := by
          have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          have := Finset.sum_range_id_mul_two p
          rw [h0, Finset.sum_insert (by simp)] at this; simpa using this
        have h2Q : (2 : ℚ) * (∑ t ∈ Finset.Ico 1 p, (t : ℚ)) = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
          have hcast : ((∑ t ∈ Finset.Ico 1 p, t : ℕ) : ℚ) = ∑ t ∈ Finset.Ico 1 p, (t : ℚ) := by
            push_cast; rfl
          have : ((∑ t ∈ Finset.Ico 1 p, t : ℕ) : ℚ) * 2 = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
            exact_mod_cast hsum_nat
          rw [hcast] at this; linarith
        apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
        push_cast; rw [h2Q]; exact (PDiv.p p).mul_zero (PDiv.natCast p (p - 1))
      exact (((PDiv.pow_p p 3).mul hC2).mul
        (hsum_m.sub hp ((wolstenholme_H1 hp hp5).mono (by omega : 1 ≤ 2)))).mono (by omega)
    have h4 : PDiv p (3 * r + 3)
        ((p : ℚ) ^ 3 * (-2 * (p : ℚ) ^ (2 * r) * S2 p (v + 1)) *
          ∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) :=
      (((PDiv.pow_p p 3).mul hCq).mul hH2_1).mono (by omega)
    exact ((h1.sub hp h2).add hp h3).add hp h4
  simpa using hdiff_sum.add hp hmain_sum

private lemma S_div_part3_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3)
      (∑ u ∈ Finset.Ico 1 (p ^ (r - 1)),
        ((f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Stratify Finset.Ico 1 (p ^ (r - 1)) by padicValNat p u ∈ range (r - 1)
  have hfib : (∑ u ∈ Finset.Ico 1 (p ^ (r - 1)),
        ((f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ))) =
      ∑ v ∈ Finset.range (r - 1),
        ∑ u ∈ (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u = v),
          ((f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => padicValNat p u) (t := Finset.range (r - 1))]
    intro u hu
    rw [Finset.mem_Ico] at hu; rw [Finset.mem_range]
    by_contra hge
    have hd : p ^ (r - 1) ∣ u := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
    have := Nat.le_of_dvd (by omega) hd; omega
  rw [hfib]
  apply PDiv.sum hp
  intro v hv
  rw [Finset.mem_range] at hv
  by_cases hv_low : v + 3 ≤ r - 1
  · -- Term-by-term: 3*(r - 1 - v) + (2*v + r + 2) = 4*r - 1 - v ≥ 3*r + 3
    apply PDiv.sum hp; intro u hu
    simp only [Finset.mem_filter, Finset.mem_Ico] at hu
    have hN : p ^ r = p * p ^ (r - 1) := pow_eq_mul_pow_sub_one p r (by omega)
    rw [hN]
    have hs := f58_div_step_pdiv (p := p) (M := p ^ (r - 1)) (u := u) (r := r)
      hp hp5 (by omega) (dvd_refl _) hu.1.1 hu.1.2
    rw [hu.2, Nat.min_eq_left (by omega : v ≤ r - 1)] at hs
    exact hs.mono (by omega)
  · by_cases hv2 : v = r - 2
    · subst hv2
      have hbij : (∑ u ∈ (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u = r - 2),
            ((f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ))) =
          ∑ m ∈ Finset.Ico 1 p,
            ((f58 (p ^ r) (p * (m * p ^ (r - 2))) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ (r - 2)) : ℚ)) := by
        symm
        refine Finset.sum_bij (fun m _ => m * p ^ (r - 2)) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_Ico] at hm
          simp only [Finset.mem_filter, Finset.mem_Ico]
          have hpow : p ^ (r - 1) = p * p ^ (r - 2) := by
            have := pow_eq_mul_pow_sub_one p (r - 1) (by omega)
            simpa [show r - 1 - 1 = r - 2 by omega] using this
          have hnd : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
          refine ⟨⟨by have := pow_pos hp.pos (r - 2); nlinarith,
            by rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hm.2 (pow_pos hp.pos (r - 2))⟩, ?_⟩
          rw [padicValNat.mul (by omega) (pow_pos hp.pos (r - 2)).ne',
              padicValNat.eq_zero_of_not_dvd hnd, zero_add, padicValNat.prime_pow]
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (r - 2)) hab
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_Ico] at hu
          have hd : p ^ (r - 2) ∣ u := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
          rcases hd with ⟨m, rfl⟩
          have hpow : p ^ (r - 1) = p ^ (r - 2) * p := by
            have := pow_eq_mul_pow_sub_one p (r - 1) (by omega)
            rw [mul_comm] at this; simpa [show r - 1 - 1 = r - 2 by omega] using this
          have hm1 : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0; simp at hu
          have hmp : m < p := by
            rw [hpow] at hu
            exact Nat.lt_of_mul_lt_mul_left hu.1.2
          exact ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmp⟩, mul_comm _ _⟩
        · intro _ _; rfl
      rw [hbij]
      exact S_div_v_sub2_pdiv hp hp5 hr
    · have hv3 : v = r - 3 := by omega
      have hr3 : 3 ≤ r := by omega
      subst hv3
      have hbij : (∑ u ∈ (Finset.Ico 1 (p ^ (r - 1))).filter (fun u => padicValNat p u = r - 3),
            ((f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ))) =
          ∑ m ∈ USet p 1 2,
            ((f58 (p ^ r) (p * (m * p ^ (r - 3))) : ℚ) - (f58 (p ^ (r - 1)) (m * p ^ (r - 3)) : ℚ)) := by
        symm
        refine Finset.sum_bij (fun m _ => m * p ^ (r - 3)) ?_ ?_ ?_ ?_
        · intro m hm
          have hmm := mem_USet.mp hm; rw [one_mul] at hmm
          have hm1 := pos_of_mem_USet hm
          simp only [Finset.mem_filter, Finset.mem_Ico]
          have hpow : p ^ (r - 1) = p ^ 2 * p ^ (r - 3) := by
            rw [← pow_add]; congr 1; omega
          refine ⟨⟨by have := pow_pos hp.pos (r - 3); nlinarith,
            by rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hmm.1 (pow_pos hp.pos (r - 3))⟩, ?_⟩
          rw [padicValNat.mul (by omega) (pow_pos hp.pos (r - 3)).ne',
              padicValNat.eq_zero_of_not_dvd hmm.2, zero_add, padicValNat.prime_pow]
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (r - 3)) hab
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_Ico] at hu
          have hd : p ^ (r - 3) ∣ u := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
          rcases hd with ⟨m, rfl⟩
          have hpow : p ^ (r - 1) = p ^ (r - 3) * p ^ 2 := by
            rw [← pow_add]; congr 1; omega
          have hm1 : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0; simp at hu
          have hmp2 : m < p ^ 2 := by
            rw [hpow] at hu; exact Nat.lt_of_mul_lt_mul_left hu.1.2
          have hnd : ¬ p ∣ m := by
            intro hpm
            have h1 : 1 ≤ padicValNat p m := (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hpm)
            have hv_eq := hu.2
            rw [padicValNat.mul (pow_pos hp.pos (r - 3)).ne' (by omega), padicValNat.prime_pow] at hv_eq
            omega
          exact ⟨m, mem_USet.mpr ⟨by rw [one_mul]; exact hmp2, hnd⟩, mul_comm _ _⟩
        · intro _ _; rfl
      rw [hbij]
      exact S_div_v_sub3_pdiv hp hp5 hr3

private lemma part3 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r) :
    OMA.S_oeis_a376458.a (p ^ r) ≡ OMA.S_oeis_a376458.a (p ^ (r - 1))
      [ZMOD (p : ℤ) ^ (3 * r + 3)] := by
  rw [Int.modEq_iff_dvd]
  suffices h : PDiv p (3 * r + 3)
      (((OMA.S_oeis_a376458.a (p ^ r) - OMA.S_oeis_a376458.a (p ^ (r - 1)) : ℤ) : ℚ)) by
    simpa using dvd_neg.mpr (PDiv.int_dvd_of_pdiv hp h)
  have hN1 : 1 ≤ p ^ r := pow_pos hp.pos r
  have hM1 : 1 ≤ p ^ (r - 1) := pow_pos hp.pos (r - 1)
  have hN : p ^ r = p * p ^ (r - 1) := pow_eq_mul_pow_sub_one p r (by omega)
  rw [a_eq_sum _ hN1, a_eq_sum _ hM1]
  push_cast
  have hsumN : (∑ j ∈ Finset.range (p ^ r), (f58 (p ^ r) j : ℚ)) =
      1 + (∑ u ∈ Finset.Ico 1 (p ^ (r - 1)), (f58 (p ^ r) (p * u) : ℚ)) +
        ∑ k ∈ USet p 1 r, (f58 (p ^ r) k : ℚ) := by
    rw [hN, sum_range_split_p p (p ^ (r - 1)) hp hM1 (fun j => (f58 (p * p ^ (r - 1)) j : ℚ)),
        f58_zero, Int.cast_one, filter_Ico_p_mul_eq_USet p (p ^ (r - 1)) hp]
    have hUSet : USet p (p ^ (r - 1)) 1 = USet p 1 r := by
      simp only [USet, pow_one, one_mul]; rw [mul_comm, ← hN]
    rw [hUSet, ← hN]
  have hsumM : (∑ u ∈ Finset.range (p ^ (r - 1)), (f58 (p ^ (r - 1)) u : ℚ)) =
      1 + ∑ u ∈ Finset.Ico 1 (p ^ (r - 1)), (f58 (p ^ (r - 1)) u : ℚ) := by
    have hM0 : Finset.range (p ^ (r - 1)) = insert 0 (Finset.Ico 1 (p ^ (r - 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hM0, Finset.sum_insert (by simp), f58_zero, Int.cast_one]
  rw [hsumN, hsumM]
  have hrew : (1 + (∑ u ∈ Finset.Ico 1 (p ^ (r - 1)), (f58 (p ^ r) (p * u) : ℚ)) +
        ∑ k ∈ USet p 1 r, (f58 (p ^ r) k : ℚ)) -
      (1 + ∑ u ∈ Finset.Ico 1 (p ^ (r - 1)), (f58 (p ^ (r - 1)) u : ℚ)) =
      (∑ u ∈ Finset.Ico 1 (p ^ (r - 1)),
        ((f58 (p ^ r) (p * u) : ℚ) - (f58 (p ^ (r - 1)) u : ℚ))) +
      ∑ k ∈ USet p 1 r, (f58 (p ^ r) k : ℚ) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  exact (S_div_part3_pdiv hp hp5 hr).add hp (S_ndiv_part3_pdiv hp hp5 hr)

end OeisA376458Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a376458.main :=
  ⟨fun p hp hp5 n r hn hr => OeisA376458Proof.part1 p hp hp5 n r hn hr,
   fun p hp hp7 => OeisA376458Proof.part2 p hp hp7,
   fun p hp hp5 r hr => OeisA376458Proof.part3 p hp hp5 r hr⟩
