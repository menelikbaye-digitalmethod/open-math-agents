import OMAStatements.S_oeis_a198060
import Mathlib

/-!
# Proof of OEIS A198060 (Peter Bala's Three Conjectures for T(m, n))

-- Credit: Daniel Whorlow (@draonbioetl)

We prove all three conjectures of Peter Bala for the array
`T(m, n) = ∑_{k=0}^n ∑_{j=0}^m ∑_{i=0}^m (-1)^(j+i) C(i,j) C(n,k)^(m+1) (n+1)^j / (k+1)^j`:
1. Gauss congruences `T(m, n*p^r - 1) ≡ T(m, n*p^(r-1) - 1) (mod p^r)` for all `m`, primes `p ≥ 3`, `n, r ≥ 1`.
2. Even-row congruence `T(m, p^r - 1) ≡ 2^(p^r - 1) (mod p^2)` for even `m`, primes `p ≥ 3`, `r ≥ 1`.
3. Odd-row supercongruences `T(m, n*p^r - 1) ≡ T(m, n*p^(r-1) - 1) (mod p^(3r))` for odd `m`, primes `p ≥ 5`, `n, r ≥ 1`.

Method:
- Summing over `j` via the binomial theorem and using `C(n,k) * (n-k)/(k+1) = C(n,k+1)` simplifies
  `T(m, n)` identically to the integer sum `TNat(m, n) = ∑_{k=0}^n ∑_{i=0}^m C(n,k)^(m+1-i) C(n,k+1)^i`.
- Splitting `k = p*j + u` (`u = p - 1` vs `0 ≤ u ≤ p - 2`) separates `TNat(m, p*M - 1)` into `S_div`
  and `S_ndiv`.
- Part 1 follows from the `p`-adic binomial ratio on `S_div` and intra-block cancellation mod `p^r` on `S_ndiv`.
- Part 2 reduces via Part 1 and `2^(p^(r+1)-1) ≡ 2^(p^r-1) (mod p^2)` to `r = 1`, where linear
  harmonic expansion telescopes `TNat(2d, p-1) - TNat(0, p-1) ≡ p*d*H_{p-1} ≡ 0 (mod p^2)`.
- Part 3 pairs `k` with `N - 2 - k`, yielding the exact factorization
  `termNat(2d+1, L-1, k) + termNat(2d+1, L-1, L-2-k) = C(L, k+1)^2 * ∑_{t=0}^d C(L-1,k)^(2d-2t) C(L-1,k+1)^(2t)`.
  On `S_div`, Kazandzidis plus `v_p(C(M, j+1)^2)` gives `p^(3r)` term-by-term; on `S_ndiv`,
  factoring out `N^2` and applying scale-telescoping induction on `Wsum` yields `p^(3r)`.
-/

open scoped BigOperators
open Finset

namespace OMA_A198060

open scoped BigOperators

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

private lemma card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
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

private lemma prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hba : b ≤ a) :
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
  have hev := card_USet_one_even p b hp hp3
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
  · rw [hratio, prod_USet_pos_eq_neg p a b hp (by omega) hba]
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
-- Step 6: Block inverse-square lemma for positive shifts j * p^s + t
-- ============================================================

private lemma block_inv_sq_pdiv_pos {p d j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 1 ≤ d) :
    PDiv p d (∑ s ∈ USet p 1 d, (((j * p ^ d + s : ℕ) : ℚ)⁻¹) ^ 2) := by
  have hbase := sum_USet_inv_sq hp hp5 hd
  have hdiff : PDiv p d (∑ s ∈ USet p 1 d,
      ((((j * p ^ d + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2)) := by
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    rw [one_mul] at hsm
    have hs1 : 1 ≤ s := pos_of_mem_USet hs
    have hnd : ¬ p ∣ (j * p ^ d + s) := by
      intro hdvd
      have hpd : p ∣ j * p ^ d := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) j
      exact hsm.2 ((Nat.dvd_add_right hpd).mp hdvd)
    have hcop1 : Nat.Coprime (j * p ^ d + s) p := coprime_of_not_dvd hp hnd
    have hcop2 : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have h1_ne : ((j * p ^ d + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have halg : (((j * p ^ d + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 =
        ((p : ℚ) ^ d * (-(j : ℚ) * (2 * (s : ℚ) + (j : ℚ) * (p : ℚ) ^ d))) /
          (((j * p ^ d + s) ^ 2 * s ^ 2 : ℕ) : ℚ) := by
      push_cast
      field_simp [h1_ne, h2_ne]
      ring
    rw [halg]
    have hnum_int : PDiv p 0 (-(j : ℚ) * (2 * (s : ℚ) + (j : ℚ) * (p : ℚ) ^ d)) := by
      exact PDiv.of_int_eq (-(j : ℤ) * (2 * (s : ℤ) + (j : ℤ) * (p : ℤ) ^ d)) (by push_cast; ring)
    have hnum : PDiv p d ((p : ℚ) ^ d * (-(j : ℚ) * (2 * (s : ℚ) + (j : ℚ) * (p : ℚ) ^ d))) :=
      (PDiv.pow_p p d).mul_zero hnum_int
    have hcop_den : Nat.Coprime ((j * p ^ d + s) ^ 2 * s ^ 2) p :=
      (hcop1.pow_left 2).mul_left (hcop2.pow_left 2)
    exact hnum.div_nat_coprime hcop_den
  have hsum_eq : (∑ s ∈ USet p 1 d, (((j * p ^ d + s : ℕ) : ℚ)⁻¹) ^ 2) =
      (∑ s ∈ USet p 1 d, ((((j * p ^ d + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2)) +
      (∑ s ∈ USet p 1 d, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsum_eq]
  exact hdiff.add hp hbase

-- ============================================================
-- Step 7: Algebraic simplification of T(m, n) to TNat(m, n)
-- ============================================================

private def termNat (m n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), n.choose k ^ (m + 1 - i) * n.choose (k + 1) ^ i

private def TNat (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), termNat m n k

private lemma choose_mul_ratio_eq (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) * (((n : ℚ) - (k : ℚ)) / ((k : ℚ) + 1)) = (n.choose (k + 1) : ℚ) := by
  by_cases hkn : k = n
  · subst hkn
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp
  · have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have h := Nat.choose_succ_right_eq n k
      linarith
    have hq : (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - (k : ℚ)) := by
      have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
      have hq0 : ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((n.choose k * (n - k) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq0
      rwa [hcast] at hq0
    field_simp [hk1]
    linarith

private lemma T_eq_TNat (m n : ℕ) : OMA.S_oeis_a198060.T m n = (TNat m n : ℚ) := by
  unfold OMA.S_oeis_a198060.T TNat termNat
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  set x : ℚ := ((n : ℚ) + 1) / ((k : ℚ) + 1)
  have hinner : (∑ j ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ (j + i) * (i.choose j : ℚ) * (n.choose k : ℚ) ^ (m + 1) *
        ((n : ℚ) + 1) ^ j / ((k : ℚ) + 1) ^ j) =
      (n.choose k : ℚ) ^ (m + 1) * (-1 : ℚ) ^ i *
        ∑ j ∈ Finset.range (i + 1), (-x) ^ j * (1 : ℚ) ^ (i - j) * (i.choose j : ℚ) := by
    have hrew : ∀ j ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (j + i) * (i.choose j : ℚ) * (n.choose k : ℚ) ^ (m + 1) *
          ((n : ℚ) + 1) ^ j / ((k : ℚ) + 1) ^ j =
        (n.choose k : ℚ) ^ (m + 1) * (-1 : ℚ) ^ i *
          ((-x) ^ j * (1 : ℚ) ^ (i - j) * (i.choose j : ℚ)) := by
      intro j _
      rw [pow_add, one_pow, mul_one,
        show (-x) ^ j = (-1 : ℚ) ^ j * x ^ j by rw [neg_eq_neg_one_mul, mul_pow],
        div_pow]
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    congr 1
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hji
    have hij : i < j := by simp only [Finset.mem_range] at hji; omega
    rw [Nat.choose_eq_zero_of_lt hij]; simp
  rw [hinner, ← add_pow (-x) (1 : ℚ) i]
  have hx1 : (-1 : ℚ) ^ i * (-x + 1) ^ i = (x - 1) ^ i := by
    rw [← mul_pow]; congr 1; ring
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hxm1 : x - 1 = ((n : ℚ) - (k : ℚ)) / ((k : ℚ) + 1) := by
    dsimp only [x]; field_simp [hk1]; ring
  have hpow_split : (n.choose k : ℚ) ^ (m + 1) = (n.choose k : ℚ) ^ (m + 1 - i) * (n.choose k : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc (n.choose k : ℚ) ^ (m + 1) * (-1 : ℚ) ^ i * (-x + 1) ^ i
      = (n.choose k : ℚ) ^ (m + 1 - i) * ((n.choose k : ℚ) ^ i * ((-1 : ℚ) ^ i * (-x + 1) ^ i)) := by
        rw [hpow_split]; ring
    _ = (n.choose k : ℚ) ^ (m + 1 - i) * ((n.choose k : ℚ) * (((n : ℚ) - (k : ℚ)) / ((k : ℚ) + 1))) ^ i := by
        rw [hx1, hxm1, mul_pow]
    _ = (n.choose k : ℚ) ^ (m + 1 - i) * (n.choose (k + 1) : ℚ) ^ i := by
        rw [choose_mul_ratio_eq n k hkn]

private lemma TNat_zero (n : ℕ) : TNat 0 n = 2 ^ n := by
  unfold TNat termNat
  simp [Nat.sum_range_choose]

-- ============================================================
-- Step 8: Intra-block binomial expansion and S_div / S_ndiv split
-- ============================================================

private lemma choose_sub_one_block {p M j u : ℕ} (hj : j < M) (hu : u < p) :
    (((p * M - 1).choose (p * j + u) : ℕ) : ℚ) =
      (-1 : ℚ) ^ u * (((p * M - 1).choose (p * j) : ℕ) : ℚ) *
        ∏ t ∈ Finset.range u, (1 + (-((p * M : ℕ) : ℚ)) / ((p * j + t + 1 : ℕ) : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hu' : u < p := by omega
    have hN : p * j + u + 1 ≤ p * M := by
      have : p * (j + 1) ≤ p * M := Nat.mul_le_mul_left p hj
      nlinarith
    have hstep : (((p * M - 1).choose (p * j + (u + 1)) : ℕ) : ℚ) =
        (-1 : ℚ) * (1 + (-((p * M : ℕ) : ℚ)) / ((p * j + u + 1 : ℕ) : ℚ)) *
          (((p * M - 1).choose (p * j + u) : ℕ) : ℚ) := by
      have hlt : p * j + u ≤ p * M - 1 := by omega
      have hcr := choose_mul_ratio_eq (p * M - 1) (p * j + u) hlt
      have hden0 : ((p * j + u : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hcast_sub : ((p * M - 1 : ℕ) : ℚ) - ((p * j + u : ℕ) : ℚ) =
          ((p * M : ℕ) : ℚ) - ((p * j + u + 1 : ℕ) : ℚ) := by
        have h1 : 1 ≤ p * M := by omega
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [show p * j + (u + 1) = (p * j + u) + 1 by omega, ← hcr, hcast_sub]
      push_cast
      field_simp [hden0]
      ring
    rw [hstep, ih hu', Finset.prod_range_succ, pow_succ]
    ring

private lemma choose_sub_one_block_pdiv {p r M j u : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hMdvd : p ^ (r - 1) ∣ M) (hj : j < M) (hu : u < p) :
    PDiv p r ((((p * M - 1).choose (p * j + u) : ℕ) : ℚ) -
      (-1 : ℚ) ^ u * (((p * M - 1).choose (p * j) : ℕ) : ℚ)) := by
  rw [choose_sub_one_block hj hu]
  set Q : ℚ := ∏ t ∈ Finset.range u, (1 + (-((p * M : ℕ) : ℚ)) / ((p * j + t + 1 : ℕ) : ℚ))
  have hQ : PDiv p r (Q - 1) := by
    apply prod_one_add_sub_one hp
    intro t ht
    have htu : t < u := Finset.mem_range.mp ht
    have hnd : ¬ p ∣ (p * j + t + 1) := by
      intro hdvd
      have h1 : p ∣ (t + 1) := by
        have hrew : p * j + t + 1 = p * j + (t + 1) := by omega
        rw [hrew] at hdvd
        exact (Nat.dvd_add_right (dvd_mul_right p j)).mp hdvd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
    have hpM : p ^ r ∣ p * M := by
      rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left p hMdvd
    exact (PDiv.natCast_pow_dvd hpM).neg.div_nat_coprime (coprime_of_not_dvd hp hnd)
  have hrew : (-1 : ℚ) ^ u * (((p * M - 1).choose (p * j) : ℕ) : ℚ) * Q -
      (-1 : ℚ) ^ u * (((p * M - 1).choose (p * j) : ℕ) : ℚ) =
      ((-1 : ℚ) ^ u * (((p * M - 1).choose (p * j) : ℕ) : ℚ)) * (Q - 1) := by ring
  rw [hrew]
  have h0 : PDiv p 0 ((-1 : ℚ) ^ u * (((p * M - 1).choose (p * j) : ℕ) : ℚ)) :=
    ((PDiv.intCast p (-1)).pow u).zero_mul (PDiv.natCast p _)
  exact h0.zero_mul hQ

private lemma termNat_div_eq {m p M j : ℕ} (hp : p.Prime) (hj : j < M) :
    (termNat m (p * M - 1) (p * (j + 1) - 1) : ℚ) =
      ((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ)) ^ (m + 1) *
        (termNat m (M - 1) j : ℚ) := by
  set R : ℚ := (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMch0 : ((M.choose (j + 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ha : (((p * M - 1).choose (p * (j + 1) - 1) : ℕ) : ℚ) =
      R * (((M - 1).choose j : ℕ) : ℚ) := by
    have h1 : M * (M - 1).choose j = (j + 1) * M.choose (j + 1) := by
      have h := Nat.add_one_mul_choose_eq (M - 1) j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at h
      linarith
    have h2 : (p * M) * (p * M - 1).choose (p * (j + 1) - 1) =
        (p * (j + 1)) * (p * M).choose (p * (j + 1)) := by
      have h := Nat.add_one_mul_choose_eq (p * M - 1) (p * (j + 1) - 1)
      have hpM1 : 1 ≤ p * M := Nat.mul_pos hp.pos (by omega)
      have hpj1 : 1 ≤ p * (j + 1) := Nat.mul_pos hp.pos (by omega)
      rw [Nat.sub_add_cancel hpM1, Nat.sub_add_cancel hpj1] at h
      linarith
    have h1q : (M : ℚ) * (((M - 1).choose j : ℕ) : ℚ) = ((j : ℚ) + 1) * ((M.choose (j + 1) : ℕ) : ℚ) := by
      exact_mod_cast h1
    have h2q : ((p : ℚ) * (M : ℚ)) * (((p * M - 1).choose (p * (j + 1) - 1) : ℕ) : ℚ) =
        ((p : ℚ) * ((j : ℚ) + 1)) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) := by
      exact_mod_cast h2
    dsimp only [R]
    field_simp [hMch0]
    apply mul_left_cancel₀ (mul_ne_zero hp0 hM0)
    calc (p : ℚ) * (M : ℚ) * ((((p * M - 1).choose (p * (j + 1) - 1) : ℕ) : ℚ) * ((M.choose (j + 1) : ℕ) : ℚ))
        = ((p : ℚ) * (M : ℚ) * (((p * M - 1).choose (p * (j + 1) - 1) : ℕ) : ℚ)) * ((M.choose (j + 1) : ℕ) : ℚ) := by ring
      _ = ((p : ℚ) * ((j : ℚ) + 1) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ)) * ((M.choose (j + 1) : ℕ) : ℚ) := by rw [h2q]
      _ = (p : ℚ) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) * (((j : ℚ) + 1) * ((M.choose (j + 1) : ℕ) : ℚ)) := by ring
      _ = (p : ℚ) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) * ((M : ℚ) * (((M - 1).choose j : ℕ) : ℚ)) := by rw [← h1q]
      _ = (p : ℚ) * (M : ℚ) * ((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) * (((M - 1).choose j : ℕ) : ℚ)) := by ring
  have hb : (((p * M - 1).choose (p * (j + 1) - 1 + 1) : ℕ) : ℚ) =
      R * (((M - 1).choose (j + 1) : ℕ) : ℚ) := by
    have hpj1 : 1 ≤ p * (j + 1) := Nat.mul_pos hp.pos (by omega)
    rw [Nat.sub_add_cancel hpj1]
    by_cases hjm : j + 1 = M
    · rw [hjm]
      have h1 : (p * M - 1).choose (p * M) = 0 :=
        Nat.choose_eq_zero_of_lt (by have := Nat.mul_pos hp.pos (by omega : 0 < M); omega)
      have h2 : (M - 1).choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
    · have hlt : j + 1 < M := by omega
      have h1 : M * (M - 1).choose (j + 1) = (M - (j + 1)) * M.choose (j + 1) := by
        have h := Nat.add_one_mul_choose_eq (M - 1) (M - 1 - (j + 1))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at h
        have hc1 : (M - 1).choose (M - 1 - (j + 1)) = (M - 1).choose (j + 1) :=
          Nat.choose_symm (by omega)
        have hsub : M - 1 - (j + 1) + 1 = M - (j + 1) := by omega
        have hc2 : M.choose (M - (j + 1)) = M.choose (j + 1) := Nat.choose_symm (by omega)
        rw [hc1, hsub, hc2] at h
        linarith
      have h2 : (p * M) * (p * M - 1).choose (p * (j + 1)) =
          (p * (M - (j + 1))) * (p * M).choose (p * (j + 1)) := by
        have hpM1 : 1 ≤ p * M := Nat.mul_pos hp.pos (by omega)
        have hple : p * (j + 1) ≤ p * M - 1 := by
          have : p * (j + 1) < p * M := Nat.mul_lt_mul_of_pos_left hlt hp.pos
          omega
        have h := Nat.add_one_mul_choose_eq (p * M - 1) (p * M - 1 - p * (j + 1))
        rw [Nat.sub_add_cancel hpM1] at h
        have hc1 : (p * M - 1).choose (p * M - 1 - p * (j + 1)) = (p * M - 1).choose (p * (j + 1)) :=
          Nat.choose_symm hple
        have hsub : p * M - 1 - p * (j + 1) + 1 = p * (M - (j + 1)) := by
          rw [Nat.mul_sub_left_distrib]; omega
        have hc2 : (p * M).choose (p * (M - (j + 1))) = (p * M).choose (p * (j + 1)) := by
          rw [Nat.mul_sub_left_distrib]; exact Nat.choose_symm (by omega)
        rw [hc1, hsub, hc2] at h
        linarith
      have h1q : (M : ℚ) * (((M - 1).choose (j + 1) : ℕ) : ℚ) =
          (((M - (j + 1) : ℕ) : ℚ)) * ((M.choose (j + 1) : ℕ) : ℚ) := by exact_mod_cast h1
      have h2q : ((p : ℚ) * (M : ℚ)) * (((p * M - 1).choose (p * (j + 1)) : ℕ) : ℚ) =
          ((p : ℚ) * (((M - (j + 1) : ℕ) : ℚ))) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) := by
        exact_mod_cast h2
      dsimp only [R]
      field_simp [hMch0]
      apply mul_left_cancel₀ (mul_ne_zero hp0 hM0)
      calc (p : ℚ) * (M : ℚ) * ((((p * M - 1).choose (p * (j + 1)) : ℕ) : ℚ) * ((M.choose (j + 1) : ℕ) : ℚ))
          = ((p : ℚ) * (M : ℚ) * (((p * M - 1).choose (p * (j + 1)) : ℕ) : ℚ)) * ((M.choose (j + 1) : ℕ) : ℚ) := by ring
        _ = ((p : ℚ) * (((M - (j + 1) : ℕ) : ℚ)) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ)) * ((M.choose (j + 1) : ℕ) : ℚ) := by rw [h2q]
        _ = (p : ℚ) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) * ((((M - (j + 1) : ℕ) : ℚ)) * ((M.choose (j + 1) : ℕ) : ℚ)) := by ring
        _ = (p : ℚ) * (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) * ((M : ℚ) * (((M - 1).choose (j + 1) : ℕ) : ℚ)) := by rw [← h1q]
        _ = (p : ℚ) * (M : ℚ) * ((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) * (((M - 1).choose (j + 1) : ℕ) : ℚ)) := by ring
  unfold termNat
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ha, hb, mul_pow, mul_pow]
  have hR : R ^ (m + 1 - i) * R ^ i = R ^ (m + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc (R ^ (m + 1 - i) * (((M - 1).choose j : ℕ) : ℚ) ^ (m + 1 - i)) *
        (R ^ i * (((M - 1).choose (j + 1) : ℕ) : ℚ) ^ i)
      = (R ^ (m + 1 - i) * R ^ i) *
        ((((M - 1).choose j : ℕ) : ℚ) ^ (m + 1 - i) * (((M - 1).choose (j + 1) : ℕ) : ℚ) ^ i) := by ring
    _ = R ^ (m + 1) *
        ((((M - 1).choose j : ℕ) : ℚ) ^ (m + 1 - i) * (((M - 1).choose (j + 1) : ℕ) : ℚ) ^ i) := by rw [hR]

private lemma sum_range_mul_split {R : Type*} [AddCommMonoid R] (p M : ℕ) (hp : 1 ≤ p) (f : ℕ → R) :
    (∑ k ∈ Finset.range (p * M), f k) =
      (∑ j ∈ Finset.range M, f (p * (j + 1) - 1)) +
      (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), f (p * j + u)) := by
  have h1 : (∑ k ∈ Finset.range (p * M), f k) =
      ∑ j ∈ Finset.range M, ∑ u ∈ Finset.range p, f (p * j + u) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrng : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
  rw [hrng, Finset.sum_range_succ, add_comm]
  congr 1
  have : p * j + (p - 1) = p * (j + 1) - 1 := by
    rw [Nat.mul_succ]; omega
  rw [this]

private lemma TNat_split {m p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (TNat m (p * M - 1) : ℚ) =
      (∑ j ∈ Finset.range M, (termNat m (p * M - 1) (p * (j + 1) - 1) : ℚ)) +
      (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat m (p * M - 1) (p * j + u) : ℚ)) := by
  unfold TNat
  have hpM1 : 1 ≤ p * M := Nat.mul_pos hp.pos hM
  rw [Nat.sub_add_cancel hpM1]
  push_cast
  exact sum_range_mul_split p M hp.one_le (fun k => (termNat m (p * M - 1) k : ℚ))

-- ============================================================
-- Step 9: Part 1 — Gauss congruences mod p^r for all m and primes p >= 3
-- ============================================================

private lemma choose_ratio_pdiv_odd_prime {p r M b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : 1 ≤ r) (hMdvd : p ^ (r - 1) ∣ M) (hb : b ≤ M) :
    PDiv p r ((((p * M).choose (p * b) : ℕ) : ℚ) / ((M.choose b : ℕ) : ℚ) - 1) := by
  have hne : ((M.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
  rw [choose_p_mul_eq_choose_mul_prod p M b hp hb, mul_div_cancel_left₀ _ hne,
    prod_USet_pos_eq_neg p M b hp hp3 hb]
  apply prod_one_add_sub_one hp
  intro s hs
  have hsm := mem_USet.mp hs
  have hpM : p ^ r ∣ p * M := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left p hMdvd
  have hnum : PDiv p r ((-(p * M : ℤ) : ℚ)) := by
    have h := (PDiv.natCast_pow_dvd hpM).neg
    simpa [Nat.cast_mul] using h
  exact hnum.div_nat_coprime (coprime_of_not_dvd hp hsm.2)

private lemma sum_neg_one_pow_even_range (q : ℕ) :
    (∑ i ∈ Finset.range (2 * q), (-1 : ℚ) ^ i) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℚ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
    rw [pow_succ, h1]; ring

private lemma part1_pdiv {m p n r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p r ((TNat m (n * p ^ r - 1) : ℚ) - (TNat m (n * p ^ (r - 1) - 1) : ℚ)) := by
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hMdvd : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  have hN : n * p ^ r = p * M := by
    simp only [M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  rw [hN, TNat_split hp hM1]
  set S_div : ℚ := ∑ j ∈ Finset.range M, (termNat m (p * M - 1) (p * (j + 1) - 1) : ℚ)
  set S_ndiv : ℚ := ∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat m (p * M - 1) (p * j + u) : ℚ)
  have hrew : S_div + S_ndiv - (TNat m (M - 1) : ℚ) = (S_div - (TNat m (M - 1) : ℚ)) + S_ndiv := by ring
  rw [hrew]
  have hdiv : PDiv p r (S_div - (TNat m (M - 1) : ℚ)) := by
    have hTM : (TNat m (M - 1) : ℚ) = ∑ j ∈ Finset.range M, (termNat m (M - 1) j : ℚ) := by
      unfold TNat; rw [Nat.sub_add_cancel hM1]; push_cast; rfl
    rw [hTM, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro j hj
    have hjm : j < M := Finset.mem_range.mp hj
    rw [termNat_div_eq hp hjm]
    set R : ℚ := (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ)
    have hR : PDiv p r (R - 1) := choose_ratio_pdiv_odd_prime hp hp3 hr hMdvd (by omega)
    have hRm : PDiv p r (R ^ (m + 1) - 1) := PDiv.pow_sub_one hp hR (m + 1)
    have hsub : R ^ (m + 1) * (termNat m (M - 1) j : ℚ) - (termNat m (M - 1) j : ℚ) =
        (R ^ (m + 1) - 1) * (termNat m (M - 1) j : ℚ) := by ring
    rw [hsub]
    exact hRm.mul_zero (PDiv.natCast p _)
  have hndiv : PDiv p r S_ndiv := by
    apply PDiv.sum hp
    intro j hj
    have hjm : j < M := Finset.mem_range.mp hj
    set A : ℚ := (((p * M - 1).choose (p * j) : ℕ) : ℚ)
    have hA0 : PDiv p 0 A := PDiv.natCast p _
    have hterm_diff : ∀ u ∈ Finset.range (p - 1),
        PDiv p r ((termNat m (p * M - 1) (p * j + u) : ℚ) -
          A ^ (m + 1) * (-1 : ℚ) ^ ((m + 1) * u) * ∑ i ∈ Finset.range (m + 1), (-1 : ℚ) ^ i) := by
      intro u hu
      have hup : u < p - 1 := Finset.mem_range.mp hu
      unfold termNat
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      set a : ℚ := (((p * M - 1).choose (p * j + u) : ℕ) : ℚ)
      set b : ℚ := (((p * M - 1).choose (p * j + u + 1) : ℕ) : ℚ)
      set a0 : ℚ := (-1 : ℚ) ^ u * A
      set b0 : ℚ := (-1 : ℚ) ^ (u + 1) * A
      have ha_diff : PDiv p r (a - a0) := choose_sub_one_block_pdiv hp hr hMdvd hjm (by omega)
      have hb_diff : PDiv p r (b - b0) := by
        have h := choose_sub_one_block_pdiv hp hr hMdvd hjm (u := u + 1) (by omega)
        simpa [b, b0, Nat.add_assoc] using h
      have ha0 : PDiv p 0 a0 := ((PDiv.intCast p (-1)).pow u).zero_mul hA0
      have hb0 : PDiv p 0 b0 := ((PDiv.intCast p (-1)).pow (u + 1)).zero_mul hA0
      have ha_pow : PDiv p r (a ^ (m + 1 - i) - a0 ^ (m + 1 - i)) :=
        PDiv.pow_sub_pow hp (PDiv.natCast p _) ha0 ha_diff (m + 1 - i)
      have hb_pow : PDiv p r (b ^ i - b0 ^ i) :=
        PDiv.pow_sub_pow hp (PDiv.natCast p _) hb0 hb_diff i
      have hprod_eq : a0 ^ (m + 1 - i) * b0 ^ i = A ^ (m + 1) * (-1 : ℚ) ^ ((m + 1) * u) * (-1 : ℚ) ^ i := by
        dsimp only [a0, b0]
        rw [mul_pow, mul_pow, pow_succ, mul_pow, ← pow_mul, ← pow_mul]
        have hA_p : A ^ (m + 1 - i) * A ^ i = A ^ (m + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h1_p : (-1 : ℚ) ^ (u * (m + 1 - i)) * (-1 : ℚ) ^ (u * i) = (-1 : ℚ) ^ ((m + 1) * u) := by
          rw [← pow_add]
          congr 1
          have : u * (m + 1 - i) + u * i = u * (m + 1 - i + i) := by ring
          rw [this, Nat.sub_add_cancel (by omega), mul_comm]
        calc ((-1 : ℚ) ^ (u * (m + 1 - i)) * A ^ (m + 1 - i)) * (((-1 : ℚ) ^ (u * i) * (-1 : ℚ) ^ i) * A ^ i)
            = (A ^ (m + 1 - i) * A ^ i) * ((-1 : ℚ) ^ (u * (m + 1 - i)) * (-1 : ℚ) ^ (u * i)) * (-1 : ℚ) ^ i := by ring
          _ = A ^ (m + 1) * (-1 : ℚ) ^ ((m + 1) * u) * (-1 : ℚ) ^ i := by rw [hA_p, h1_p]
      rw [← hprod_eq]
      have hsplit : a ^ (m + 1 - i) * b ^ i - a0 ^ (m + 1 - i) * b0 ^ i =
          (a ^ (m + 1 - i) - a0 ^ (m + 1 - i)) * b ^ i + a0 ^ (m + 1 - i) * (b ^ i - b0 ^ i) := by ring
      rw [hsplit]
      exact (ha_pow.mul_zero ((PDiv.natCast p _).pow i)).add hp ((ha0.pow (m + 1 - i)).zero_mul hb_pow)
    have hmain_zero : (∑ u ∈ Finset.range (p - 1),
        A ^ (m + 1) * (-1 : ℚ) ^ ((m + 1) * u) * ∑ i ∈ Finset.range (m + 1), (-1 : ℚ) ^ i) = 0 := by
      rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
        rcases hp_odd with ⟨q, hq⟩
        have hpm1 : p - 1 = 2 * q := by omega
        have hpow : ∀ u : ℕ, (-1 : ℚ) ^ ((d + d + 1) * u) = (-1 : ℚ) ^ u := by
          intro u
          rw [pow_mul]
          have h1 : (-1 : ℚ) ^ (d + d + 1) = -1 := by
            rw [show d + d + 1 = 2 * d + 1 by omega, pow_succ, pow_mul]; norm_num
          rw [h1]
        have hrew : (∑ u ∈ Finset.range (p - 1),
            A ^ (d + d + 1) * (-1 : ℚ) ^ ((d + d + 1) * u) * ∑ i ∈ Finset.range (d + d + 1), (-1 : ℚ) ^ i) =
            (A ^ (d + d + 1) * ∑ i ∈ Finset.range (d + d + 1), (-1 : ℚ) ^ i) *
              ∑ u ∈ Finset.range (2 * q), (-1 : ℚ) ^ u := by
          rw [hpm1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [hpow u]; ring
        rw [hrew, sum_neg_one_pow_even_range q, mul_zero]
      · have hinner0 : (∑ i ∈ Finset.range (2 * d + 1 + 1), (-1 : ℚ) ^ i) = 0 := by
          rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega]
          exact sum_neg_one_pow_even_range (d + 1)
        simp [hinner0]
    have hsum_diff := PDiv.sum hp (Finset.range (p - 1)) _ hterm_diff
    rw [Finset.sum_sub_distrib, hmain_zero, sub_zero] at hsum_diff
    exact hsum_diff
  exact hdiv.add hp hndiv

-- ============================================================
-- Step 10: Part 2 — Even m congruence mod p^2 for primes p >= 3
-- ============================================================

private def Hharm (u : ℕ) : ℚ :=
  ∑ t ∈ Finset.range u, ((t + 1 : ℕ) : ℚ)⁻¹

private lemma Hharm_pdiv_zero {p u : ℕ} (hp : p.Prime) (hu : u < p) : PDiv p 0 (Hharm u) := by
  apply PDiv.sum hp
  intro t ht
  have htu : t < u := Finset.mem_range.mp ht
  have hnd : ¬ p ∣ (t + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp hnd)

private lemma Hharm_full_pdiv {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    PDiv p 1 (Hharm (p - 1)) := by
  have hcop2 : Nat.Coprime 2 p := by
    have hnd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact coprime_of_not_dvd hp hnd
  apply PDiv.of_mul_nat_coprime (by omega : (2 : ℕ) ≠ 0) hcop2
  have h2 : (2 : ℚ) * Hharm (p - 1) =
      ∑ t ∈ Finset.range (p - 1), (((t + 1 : ℕ) : ℚ)⁻¹ + ((p - 1 - t : ℕ) : ℚ)⁻¹) := by
    unfold Hharm
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    have h := Finset.sum_range_reflect (fun t => ((t + 1 : ℕ) : ℚ)⁻¹) (p - 1)
    rw [← h]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htp : t < p - 1 := Finset.mem_range.mp ht
    congr 2; omega
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htp : t < p - 1 := Finset.mem_range.mp ht
  have h10 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h20 : ((p - 1 - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have halg : ((t + 1 : ℕ) : ℚ)⁻¹ + ((p - 1 - t : ℕ) : ℚ)⁻¹ =
      (p : ℚ) / (((t + 1) * (p - 1 - t) : ℕ) : ℚ) := by
    have hadd : ((t + 1 : ℕ) : ℚ) + ((p - 1 - t : ℕ) : ℚ) = (p : ℚ) := by
      exact_mod_cast (show (t + 1) + (p - 1 - t) = p by omega)
    push_cast at hadd ⊢
    field_simp [h10, h20]
    linarith
  rw [halg]
  have hc1 : Nat.Coprime (t + 1) p := coprime_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hc2 : Nat.Coprime (p - 1 - t) p := coprime_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact (PDiv.p p).div_nat_coprime (hc1.mul_left hc2)

private lemma choose_p_sub_one_linear {p u : ℕ} (hp : p.Prime) (hu : u < p) :
    PDiv p 2 ((((p - 1).choose u : ℕ) : ℚ) - (-1 : ℚ) ^ u * (1 - (p : ℚ) * Hharm u)) := by
  have hbl := choose_sub_one_block (p := p) (M := 1) (j := 0) (u := u) (by omega) hu
  simp only [mul_one, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbl
  rw [hbl]
  set f : ℕ → ℚ := fun t => (-(p : ℚ)) / ((t + 1 : ℕ) : ℚ)
  have hf : ∀ t ∈ Finset.range u, PDiv p 1 (f t) := by
    intro t ht
    have htu : t < u := Finset.mem_range.mp ht
    exact (PDiv.p p).neg.div_nat_coprime (coprime_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hlin := prod_one_add_sub_linear hp (Finset.range u) f hf
  have hsum_f : (∑ t ∈ Finset.range u, f t) = -((p : ℚ) * Hharm u) := by
    unfold Hharm
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => by dsimp only [f]; ring
  rw [hsum_f] at hlin
  have hrew : (-1 : ℚ) ^ u * (∏ t ∈ Finset.range u, (1 + f t)) -
      (-1 : ℚ) ^ u * (1 - (p : ℚ) * Hharm u) =
      (-1 : ℚ) ^ u * ((∏ t ∈ Finset.range u, (1 + f t)) - (1 + -((p : ℚ) * Hharm u))) := by ring
  rw [show (∏ t ∈ Finset.range u, (1 + (-((p : ℚ)) / ((t + 1 : ℕ) : ℚ)))) =
      ∏ t ∈ Finset.range u, (1 + f t) by rfl]
  rw [hrew]
  exact ((PDiv.intCast p (-1)).pow u).zero_mul (by convert hlin using 1; ring)

private lemma one_sub_p_mul_pow_linear {p : ℕ} {x : ℚ} (hp : p.Prime) (hx : PDiv p 0 x) :
    ∀ e : ℕ, PDiv p 2 ((1 - (p : ℚ) * x) ^ e - (1 - (p : ℚ) * ((e : ℚ) * x)))
  | 0 => by simp; exact PDiv.zero p 2
  | e + 1 => by
    have ih := one_sub_p_mul_pow_linear hp hx e
    have hrew : (1 - (p : ℚ) * x) ^ (e + 1) - (1 - (p : ℚ) * (((e + 1 : ℕ) : ℚ) * x)) =
        (1 - (p : ℚ) * x) * ((1 - (p : ℚ) * x) ^ e - (1 - (p : ℚ) * ((e : ℚ) * x))) +
        ((p : ℚ) * x) * ((p : ℚ) * ((e : ℚ) * x)) := by push_cast; ring
    rw [hrew]
    have h1 : PDiv p 0 (1 - (p : ℚ) * x) :=
      (PDiv.intCast p 1).sub hp (((PDiv.p p).mul_zero hx).mono (Nat.zero_le 1))
    have h2 : PDiv p 2 (((p : ℚ) * x) * ((p : ℚ) * ((e : ℚ) * x))) := by
      have ha : PDiv p 1 ((p : ℚ) * x) := (PDiv.p p).mul_zero hx
      have hb : PDiv p 1 ((p : ℚ) * ((e : ℚ) * x)) :=
        (PDiv.p p).mul_zero ((PDiv.natCast p e).zero_mul hx)
      exact ha.mul hb
    exact (h1.zero_mul ih).add hp h2

private lemma sum_alt_even_one (d : ℕ) :
    (∑ i ∈ Finset.range (2 * d + 1), (-1 : ℚ) ^ i) = 1 := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_even_range d]
  have : (-1 : ℚ) ^ (2 * d) = 1 := by rw [pow_mul]; norm_num
  rw [this, zero_add]

private lemma sum_alt_even_id (d : ℕ) :
    (∑ i ∈ Finset.range (2 * d + 1), (-1 : ℚ) ^ i * (i : ℚ)) = (d : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) + 1 = (2 * d + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℚ) ^ (2 * d + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℚ) ^ (2 * d + 1 + 1) = 1 := by rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega, pow_mul]; norm_num
    rw [h1, h2]; push_cast; ring

private lemma sum_alt_Hharm_telesc (q : ℕ) :
    (∑ u ∈ Finset.range (2 * q), (-1 : ℚ) ^ u * (Hharm u + Hharm (u + 1))) = -Hharm (2 * q) := by
  induction q with
  | zero => simp [Hharm]
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℚ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℚ) ^ (2 * q + 1) = -1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]
    have hrew : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
    rw [hrew]; ring

private lemma part2_base {d p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    PDiv p 2 ((TNat (2 * d) (p - 1) : ℚ) - (2 ^ (p - 1) : ℚ)) := by
  rw [show (2 : ℚ) ^ (p - 1) = (TNat 0 (p - 1) : ℚ) by rw [TNat_zero]; push_cast; rfl]
  have hsplit : ∀ m : ℕ, (TNat m (p - 1) : ℚ) =
      1 + ∑ u ∈ Finset.range (p - 1), (termNat m (p - 1) u : ℚ) := by
    intro m
    unfold TNat
    rw [Nat.sub_add_cancel hp.one_le, show p = (p - 1) + 1 by omega, Finset.sum_range_succ]
    push_cast
    rw [add_comm]
    congr 1
    unfold termNat
    rw [Finset.sum_range_succ']
    have h0 : ∀ i ∈ Finset.range m, ((p - 1).choose (p - 1) ^ (m + 1 - (i + 1)) * (p - 1).choose (p - 1 + 1) ^ (i + 1) : ℕ) = 0 := by
      intro i _
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (p - 1)), zero_pow (by omega), mul_zero]
    rw [Finset.sum_eq_zero h0, zero_add, Nat.choose_self, one_pow, pow_zero, mul_one, Nat.cast_one]
  rw [hsplit (2 * d), hsplit 0]
  have hsub1 : (1 + ∑ u ∈ Finset.range (p - 1), (termNat (2 * d) (p - 1) u : ℚ)) -
      (1 + ∑ u ∈ Finset.range (p - 1), (termNat 0 (p - 1) u : ℚ)) =
      ∑ u ∈ Finset.range (p - 1), ((termNat (2 * d) (p - 1) u : ℚ) - (termNat 0 (p - 1) u : ℚ)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub1]
  have hterm_lin : ∀ k : ℕ, ∀ u ∈ Finset.range (p - 1),
      PDiv p 2 ((termNat (2 * k) (p - 1) u : ℚ) -
        (-1 : ℚ) ^ u * (1 - (p : ℚ) * (((k : ℚ) + 1) * Hharm u + (k : ℚ) * Hharm (u + 1)))) := by
    intro k u hu
    have hup : u < p - 1 := Finset.mem_range.mp hu
    have hHu0 : PDiv p 0 (Hharm u) := Hharm_pdiv_zero hp (by omega)
    have hHu1 : PDiv p 0 (Hharm (u + 1)) := Hharm_pdiv_zero hp (by omega)
    have ha_lin := choose_p_sub_one_linear hp (by omega : u < p)
    have hb_lin := choose_p_sub_one_linear hp (by omega : u + 1 < p)
    have hmain_eq : (-1 : ℚ) ^ u * (1 - (p : ℚ) * (((k : ℚ) + 1) * Hharm u + (k : ℚ) * Hharm (u + 1))) =
        ∑ i ∈ Finset.range (2 * k + 1),
          (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
            (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1))) := by
      have hrew : ∀ i ∈ Finset.range (2 * k + 1),
          (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
            (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1))) =
          (-1 : ℚ) ^ u * (((-1 : ℚ) ^ i) * (1 - (p : ℚ) * ((2 * k + 1 : ℚ) * Hharm u)) +
            ((p : ℚ) * (Hharm u - Hharm (u + 1))) * ((-1 : ℚ) ^ i * (i : ℚ))) := by
        intro i hi
        have hik : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.cast_sub (by omega : i ≤ 2 * k + 1)]
        push_cast; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, sum_alt_even_one k, sum_alt_even_id k]
      ring
    rw [hmain_eq]
    unfold termNat
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro i hi
    have hik : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set a : ℚ := (((p - 1).choose u : ℕ) : ℚ)
    set b : ℚ := (((p - 1).choose (u + 1) : ℕ) : ℚ)
    set la : ℚ := (-1 : ℚ) ^ u * (1 - (p : ℚ) * Hharm u)
    set lb : ℚ := (-1 : ℚ) ^ (u + 1) * (1 - (p : ℚ) * Hharm (u + 1))
    have hla0 : PDiv p 0 la :=
      ((PDiv.intCast p (-1)).pow u).zero_mul ((PDiv.intCast p 1).sub hp (((PDiv.p p).mul_zero hHu0).mono (Nat.zero_le 1)))
    have hlb0 : PDiv p 0 lb :=
      ((PDiv.intCast p (-1)).pow (u + 1)).zero_mul ((PDiv.intCast p 1).sub hp (((PDiv.p p).mul_zero hHu1).mono (Nat.zero_le 1)))
    have ha_p : PDiv p 2 (a ^ (2 * k + 1 - i) - la ^ (2 * k + 1 - i)) :=
      PDiv.pow_sub_pow hp (PDiv.natCast p _) hla0 ha_lin (2 * k + 1 - i)
    have hb_p : PDiv p 2 (b ^ i - lb ^ i) :=
      PDiv.pow_sub_pow hp (PDiv.natCast p _) hlb0 hb_lin i
    have hstep1 : PDiv p 2 (a ^ (2 * k + 1 - i) * b ^ i - la ^ (2 * k + 1 - i) * lb ^ i) := by
      have hsp : a ^ (2 * k + 1 - i) * b ^ i - la ^ (2 * k + 1 - i) * lb ^ i =
          (a ^ (2 * k + 1 - i) - la ^ (2 * k + 1 - i)) * b ^ i +
          la ^ (2 * k + 1 - i) * (b ^ i - lb ^ i) := by ring
      rw [hsp]
      exact (ha_p.mul_zero ((PDiv.natCast p _).pow i)).add hp ((hla0.pow _).zero_mul hb_p)
    have hsign : (-1 : ℚ) ^ (u * (2 * k + 1 - i)) * (-1 : ℚ) ^ ((u + 1) * i) = (-1 : ℚ) ^ u * (-1 : ℚ) ^ i := by
      rw [← pow_add, show u * (2 * k + 1 - i) + (u + 1) * i = u * (2 * k + 1) + i by
        have h1 : u * (2 * k + 1 - i) + u * i = u * (2 * k + 1 - i + i) := by ring
        rw [Nat.add_mul, one_mul, ← add_assoc, h1, Nat.sub_add_cancel (by omega)]]
      rw [pow_add, mul_comm u (2 * k + 1), pow_mul,
        show (-1 : ℚ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    have hll_eq : la ^ (2 * k + 1 - i) * lb ^ i =
        (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
          ((1 - (p : ℚ) * Hharm u) ^ (2 * k + 1 - i) * (1 - (p : ℚ) * Hharm (u + 1)) ^ i) := by
      dsimp only [la, lb]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc ((-1 : ℚ) ^ (u * (2 * k + 1 - i)) * (1 - (p : ℚ) * Hharm u) ^ (2 * k + 1 - i)) *
            ((-1 : ℚ) ^ ((u + 1) * i) * (1 - (p : ℚ) * Hharm (u + 1)) ^ i)
          = ((-1 : ℚ) ^ (u * (2 * k + 1 - i)) * (-1 : ℚ) ^ ((u + 1) * i)) *
            ((1 - (p : ℚ) * Hharm u) ^ (2 * k + 1 - i) * (1 - (p : ℚ) * Hharm (u + 1)) ^ i) := by ring
        _ = (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
            ((1 - (p : ℚ) * Hharm u) ^ (2 * k + 1 - i) * (1 - (p : ℚ) * Hharm (u + 1)) ^ i) := by rw [hsign]
    have hp1 := one_sub_p_mul_pow_linear hp hHu0 (2 * k + 1 - i)
    have hp2 := one_sub_p_mul_pow_linear hp hHu1 i
    have hprod_lin : PDiv p 2
        ((1 - (p : ℚ) * Hharm u) ^ (2 * k + 1 - i) * (1 - (p : ℚ) * Hharm (u + 1)) ^ i -
          (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1)))) := by
      set A1 := (1 - (p : ℚ) * Hharm u) ^ (2 * k + 1 - i)
      set B1 := (1 - (p : ℚ) * Hharm (u + 1)) ^ i
      set L1 := 1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u)
      set L2 := 1 - (p : ℚ) * ((i : ℚ) * Hharm (u + 1))
      have hB1 : PDiv p 0 B1 :=
        ((PDiv.intCast p 1).sub hp (((PDiv.p p).mul_zero hHu1).mono (Nat.zero_le 1))).pow i
      have hL1 : PDiv p 0 L1 :=
        (PDiv.intCast p 1).sub hp (((PDiv.p p).mul_zero ((PDiv.natCast p _).zero_mul hHu0)).mono (Nat.zero_le 1))
      have hcross : PDiv p 2 (L1 * L2 - (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1)))) := by
        have hrew : L1 * L2 - (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1))) =
            ((p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u)) * ((p : ℚ) * ((i : ℚ) * Hharm (u + 1))) := by
          dsimp only [L1, L2]; ring
        rw [hrew]
        exact ((PDiv.p p).mul_zero ((PDiv.natCast p _).zero_mul hHu0)).mul
          ((PDiv.p p).mul_zero ((PDiv.natCast p _).zero_mul hHu1))
      have hdecomp : A1 * B1 - (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1))) =
          (A1 - L1) * B1 + L1 * (B1 - L2) +
            (L1 * L2 - (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1)))) := by ring
      rw [hdecomp]
      exact ((hp1.mul_zero hB1).add hp (hL1.zero_mul hp2)).add hp hcross
    have hstep2 : PDiv p 2 (la ^ (2 * k + 1 - i) * lb ^ i -
        (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
          (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1)))) := by
      rw [hll_eq, ← mul_sub]
      exact (((PDiv.intCast p (-1)).pow u).zero_mul ((PDiv.intCast p (-1)).pow i)).zero_mul hprod_lin
    have hcomb : a ^ (2 * k + 1 - i) * b ^ i -
        (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
          (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1))) =
        (a ^ (2 * k + 1 - i) * b ^ i - la ^ (2 * k + 1 - i) * lb ^ i) +
        (la ^ (2 * k + 1 - i) * lb ^ i -
          (-1 : ℚ) ^ u * (-1 : ℚ) ^ i *
            (1 - (p : ℚ) * (((2 * k + 1 - i : ℕ) : ℚ) * Hharm u + (i : ℚ) * Hharm (u + 1)))) := by ring
    rw [hcomb]
    exact hstep1.add hp hstep2
  have hdiff_sum : PDiv p 2 (∑ u ∈ Finset.range (p - 1),
      (((termNat (2 * d) (p - 1) u : ℚ) - (termNat 0 (p - 1) u : ℚ)) +
        (p : ℚ) * (d : ℚ) * ((-1 : ℚ) ^ u * (Hharm u + Hharm (u + 1))))) := by
    apply PDiv.sum hp
    intro u hu
    have h1 := hterm_lin d u hu
    have h2 := hterm_lin 0 u hu
    have hrew : ((termNat (2 * d) (p - 1) u : ℚ) - (termNat 0 (p - 1) u : ℚ)) +
        (p : ℚ) * (d : ℚ) * ((-1 : ℚ) ^ u * (Hharm u + Hharm (u + 1))) =
        ((termNat (2 * d) (p - 1) u : ℚ) -
          (-1 : ℚ) ^ u * (1 - (p : ℚ) * (((d : ℚ) + 1) * Hharm u + (d : ℚ) * Hharm (u + 1)))) -
        ((termNat 0 (p - 1) u : ℚ) -
          (-1 : ℚ) ^ u * (1 - (p : ℚ) * (((0 : ℕ) : ℚ) + 1) * Hharm u - (p : ℚ) * (((0 : ℕ) : ℚ) * Hharm (u + 1)))) := by
      push_cast; ring
    have h2' : PDiv p 2 ((termNat 0 (p - 1) u : ℚ) -
        (-1 : ℚ) ^ u * (1 - (p : ℚ) * (((0 : ℕ) : ℚ) + 1) * Hharm u - (p : ℚ) * (((0 : ℕ) : ℚ) * Hharm (u + 1)))) := by
      convert h2 using 1; push_cast; ring
    rw [hrew]
    exact h1.sub hp h2'
  have htel : PDiv p 2 (∑ u ∈ Finset.range (p - 1),
      (p : ℚ) * (d : ℚ) * ((-1 : ℚ) ^ u * (Hharm u + Hharm (u + 1)))) := by
    rw [← Finset.mul_sum]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨q, hq⟩
    have hpm1 : p - 1 = 2 * q := by omega
    rw [hpm1, sum_alt_Hharm_telesc q, ← hpm1]
    have hH : PDiv p 1 (-Hharm (p - 1)) := (Hharm_full_pdiv hp hp3).neg
    have hpd : PDiv p 1 ((p : ℚ) * (d : ℚ)) := (PDiv.p p).mul_zero (PDiv.natCast p d)
    exact hpd.mul hH
  rw [Finset.sum_add_distrib] at hdiff_sum
  have hfinal := hdiff_sum.sub hp htel
  simpa using hfinal

private lemma two_pow_lift_pdiv {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    PDiv p 2 ((2 : ℚ) ^ (p ^ (r + 1) - 1) - (2 : ℚ) ^ (p ^ r - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hmod : (p : ℤ) ∣ ((2 : ℤ) ^ (p - 1) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hflt, sub_self]
  rcases hmod with ⟨q, hq⟩
  have h2eq : (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * (q : ℚ) := by
    have : (2 : ℤ) ^ (p - 1) = 1 + (p : ℤ) * q := by linarith
    exact_mod_cast this
  have hpow_p : PDiv p 2 ((1 + (p : ℚ) * (q : ℚ)) ^ p - 1) := by
    rw [add_pow]
    have hsplit : (∑ m ∈ Finset.range (p + 1), (1 : ℚ) ^ m * ((p : ℚ) * (q : ℚ)) ^ (p - m) * (p.choose m : ℚ)) - 1 =
        ∑ m ∈ Finset.range p, ((p : ℚ) * (q : ℚ)) ^ (p - m) * (p.choose m : ℚ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_pow, Nat.choose_self]
      simp
    rw [hsplit]
    apply PDiv.sum hp
    intro m hm
    have hmp : m < p := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h1 : PDiv p 1 ((p : ℚ) * (q : ℚ)) := (PDiv.p p).mul_zero (PDiv.intCast p q)
      exact (h1.pow p).mono (by omega)
    · have hpm1 : 1 ≤ p - m := by omega
      have hch : p ∣ p.choose m := hp.dvd_choose_self hm0 (by omega)
      have h1 : PDiv p 1 (((p : ℚ) * (q : ℚ)) ^ (p - m)) :=
        (((PDiv.p p).mul_zero (PDiv.intCast p q)).pow (p - m)).mono (by omega)
      exact h1.mul (PDiv.natCast_pow_dvd (k := 1) (by simpa using hch))
  have hpow_pr : PDiv p 2 (((2 : ℚ) ^ (p - 1)) ^ (p ^ r) - 1) := by
    rw [h2eq, show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr], pow_mul]
    exact PDiv.pow_sub_one hp hpow_p (p ^ (r - 1))
  have hexp : p ^ (r + 1) - 1 = (p ^ r - 1) + (p - 1) * p ^ r := by
    have hpr : 1 ≤ p ^ r := pow_pos hp.pos r
    have : p ^ (r + 1) = p ^ r + (p - 1) * p ^ r := by
      calc p ^ (r + 1) = p * p ^ r := pow_succ' p r
        _ = (1 + (p - 1)) * p ^ r := by rw [Nat.add_sub_of_le hp.one_le]
        _ = p ^ r + (p - 1) * p ^ r := by rw [add_mul, one_mul]
    omega
  rw [hexp, pow_add, pow_mul, show (2 : ℚ) ^ (p ^ r - 1) * ((2 : ℚ) ^ (p - 1)) ^ p ^ r - (2 : ℚ) ^ (p ^ r - 1) =
      (2 : ℚ) ^ (p ^ r - 1) * (((2 : ℚ) ^ (p - 1)) ^ p ^ r - 1) by ring]
  exact ((PDiv.natCast p 2).pow _).zero_mul hpow_pr

private lemma part2_pdiv {m p r : ℕ} (hm : Even m) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    PDiv p 2 ((TNat m (p ^ r - 1) : ℚ) - (2 : ℚ) ^ (p ^ r - 1)) := by
  rcases hm with ⟨d, rfl⟩
  rw [show d + d = 2 * d by omega]
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; simpa using part2_base (d := d) hp hp3
    · have hr1 : 1 ≤ r := by omega
      have hih := ih hr1
      have hp1 : PDiv p 2 ((TNat (2 * d) (p ^ (r + 1) - 1) : ℚ) - (TNat (2 * d) (p ^ r - 1) : ℚ)) := by
        have h := part1_pdiv (m := 2 * d) (p := p) (n := 1) (r := r + 1) hp hp3 le_rfl (by omega)
        simpa using h.mono (by omega : 2 ≤ r + 1)
      have h2 := two_pow_lift_pdiv hp hp3 hr1
      have hrew : (TNat (2 * d) (p ^ (r + 1) - 1) : ℚ) - (2 : ℚ) ^ (p ^ (r + 1) - 1) =
          ((TNat (2 * d) (p ^ (r + 1) - 1) : ℚ) - (TNat (2 * d) (p ^ r - 1) : ℚ)) +
          ((TNat (2 * d) (p ^ r - 1) : ℚ) - (2 : ℚ) ^ (p ^ r - 1)) -
          ((2 : ℚ) ^ (p ^ (r + 1) - 1) - (2 : ℚ) ^ (p ^ r - 1)) := by ring
      rw [hrew]
      exact (hp1.add hp hih).sub hp h2

-- ============================================================
-- Step 11: Part 3 — Odd m supercongruences mod p^(3r) for primes p >= 5
-- ============================================================

private lemma odd_poly_symm_id (d : ℕ) (a b : ℕ) :
    (∑ i ∈ Finset.range (2 * d + 2), a ^ (2 * d + 2 - i) * b ^ i) +
    (∑ i ∈ Finset.range (2 * d + 2), b ^ (2 * d + 2 - i) * a ^ i) =
      (a + b) ^ 2 * ∑ t ∈ Finset.range (d + 1), a ^ (2 * d - 2 * t) * b ^ (2 * t) := by
  have h1 : (∑ i ∈ Finset.range (2 * d + 2), b ^ (2 * d + 2 - i) * a ^ i) =
      ∑ i ∈ Finset.range (2 * d + 2), a ^ (2 * d + 1 - i) * b ^ (i + 1) := by
    have h := Finset.sum_range_reflect (fun i => b ^ (2 * d + 2 - i) * a ^ i) (2 * d + 2)
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hii : i < 2 * d + 2 := Finset.mem_range.mp hi
    have he1 : 2 * d + 2 - (2 * d + 2 - 1 - i) = i + 1 := by omega
    have he2 : 2 * d + 2 - 1 - i = 2 * d + 1 - i := by omega
    rw [he1, he2, mul_comm]
  rw [h1, ← Finset.sum_add_distrib]
  have h2 : (∑ i ∈ Finset.range (2 * d + 2), (a ^ (2 * d + 2 - i) * b ^ i + a ^ (2 * d + 1 - i) * b ^ (i + 1))) =
      (a + b) * ∑ i ∈ Finset.range (2 * d + 2), a ^ (2 * d + 1 - i) * b ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hii : i < 2 * d + 2 := Finset.mem_range.mp hi
    rw [show 2 * d + 2 - i = (2 * d + 1 - i) + 1 by omega, pow_succ, pow_succ]
    ring
  rw [h2, pow_two, mul_assoc]
  congr 1
  have h3 : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * k + 2), a ^ (2 * k + 1 - i) * b ^ i) =
      (a + b) * ∑ t ∈ Finset.range (k + 1), a ^ (2 * k - 2 * t) * b ^ (2 * t) := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ]
    | succ k ih =>
      have hsplit : (∑ i ∈ Finset.range (2 * (k + 1) + 2), a ^ (2 * (k + 1) + 1 - i) * b ^ i) =
          a ^ 2 * (∑ i ∈ Finset.range (2 * k + 2), a ^ (2 * k + 1 - i) * b ^ i) +
          (a * b ^ (2 * k + 2) + b ^ (2 * k + 3)) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2 + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.mul_sum]
        have hhead : (∑ i ∈ Finset.range (2 * k + 2), a ^ (2 * (k + 1) + 1 - i) * b ^ i) =
            ∑ i ∈ Finset.range (2 * k + 2), a ^ 2 * (a ^ (2 * k + 1 - i) * b ^ i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hii : i < 2 * k + 2 := Finset.mem_range.mp hi
          rw [show 2 * (k + 1) + 1 - i = 2 + (2 * k + 1 - i) by omega, pow_add]; ring
        rw [hhead]
        have he1 : 2 * (k + 1) + 1 - (2 * k + 2) = 1 := by omega
        have he2 : 2 * (k + 1) + 1 - (2 * k + 2 + 1) = 0 := by omega
        rw [he1, he2, pow_one, pow_zero, one_mul]
        ring
      rw [hsplit, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      have htail : (∑ t ∈ Finset.range (k + 1), a ^ (2 * (k + 1) - 2 * t) * b ^ (2 * t)) =
          a ^ 2 * ∑ t ∈ Finset.range (k + 1), a ^ (2 * k - 2 * t) * b ^ (2 * t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htk : t < k + 1 := Finset.mem_range.mp ht
        rw [show 2 * (k + 1) - 2 * t = 2 + (2 * k - 2 * t) by omega, pow_add]; ring
      rw [htail, Nat.sub_self, pow_zero, one_mul, show 2 * (k + 1) = 2 * k + 2 by omega,
        show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]
      ring
  exact h3 d

private lemma termNat_odd_add_symm (d L k : ℕ) (hk : k < L - 1) :
    termNat (2 * d + 1) (L - 1) k + termNat (2 * d + 1) (L - 1) (L - 2 - k) =
      (L.choose (k + 1)) ^ 2 *
        ∑ t ∈ Finset.range (d + 1),
          ((L - 1).choose k) ^ (2 * d - 2 * t) * ((L - 1).choose (k + 1)) ^ (2 * t) := by
  have hc1 : (L - 1).choose (L - 2 - k) = (L - 1).choose (k + 1) := by
    have h := Nat.choose_symm (show k + 1 ≤ L - 1 by omega)
    have hsub : L - 1 - (k + 1) = L - 2 - k := by omega
    rwa [hsub] at h
  have hc2 : (L - 1).choose (L - 2 - k + 1) = (L - 1).choose k := by
    have h := Nat.choose_symm (show k ≤ L - 1 by omega)
    have hsub : L - 1 - k = L - 2 - k + 1 := by omega
    rwa [hsub] at h
  have hpas : (L - 1).choose k + (L - 1).choose (k + 1) = L.choose (k + 1) := by
    have h := Nat.choose_succ_succ (L - 1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
    linarith
  unfold termNat
  rw [hc1, hc2, ← hpas]
  exact odd_poly_symm_id d ((L - 1).choose k) ((L - 1).choose (k + 1))

private lemma choose_dvd_of_padicVal {p r M b : ℕ} (hp : p.Prime) (hM1 : 1 ≤ M)
    (hMdvd : p ^ (r - 1) ∣ M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    p ^ ((r - 1) - min (r - 1) (padicValNat p b)) ∣ M.choose b := by
  have : Fact p.Prime := ⟨hp⟩
  set v := min (r - 1) (padicValNat p b)
  have h1 : b * M.choose b = M * (M - 1).choose (b - 1) := by
    have h := Nat.add_one_mul_choose_eq (M - 1) (b - 1)
    rw [Nat.sub_add_cancel hM1, Nat.sub_add_cancel hb1] at h
    linarith
  have hch_ne : M.choose b ≠ 0 := (Nat.choose_pos hbM).ne'
  by_cases hle : r - 1 ≤ padicValNat p b
  · have hv : v = r - 1 := min_eq_left hle
    rw [hv, Nat.sub_self, pow_zero]; exact one_dvd _
  · have hlt : padicValNat p b < r - 1 := by omega
    have hv : v = padicValNat p b := min_eq_right (le_of_lt hlt)
    rw [hv, padicValNat_dvd_iff_le hch_ne]
    have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hMdvd
    have hch2_ne : (M - 1).choose (b - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hval := congrArg (padicValNat p) h1
    rw [padicValNat.mul (by omega) hch_ne, padicValNat.mul (by omega) hch2_ne] at hval
    omega

private lemma S_div_odd_pdiv {d p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p (3 * r)
      ((∑ j ∈ Finset.range (n * p ^ (r - 1)),
          (termNat (2 * d + 1) (p * (n * p ^ (r - 1)) - 1) (p * (j + 1) - 1) : ℚ)) -
       (TNat (2 * d + 1) (n * p ^ (r - 1) - 1) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hMdvd : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  apply PDiv.of_mul_nat_coprime (by omega : (2 : ℕ) ≠ 0) (coprime_two_of_ge_five hp hp5)
  have hTM : (TNat (2 * d + 1) (M - 1) : ℚ) = ∑ j ∈ Finset.range M, (termNat (2 * d + 1) (M - 1) j : ℚ) := by
    unfold TNat; rw [Nat.sub_add_cancel hM1]; push_cast; rfl
  rw [hTM, ← Finset.sum_sub_distrib]
  -- Drop j = M - 1 since R_{M-1} = 1
  have hlast : (termNat (2 * d + 1) (p * M - 1) (p * (M - 1 + 1) - 1) : ℚ) -
      (termNat (2 * d + 1) (M - 1) (M - 1) : ℚ) = 0 := by
    rw [termNat_div_eq hp (by omega : M - 1 < M), Nat.sub_add_cancel hM1,
      Nat.choose_self, Nat.choose_self]
    simp
  have hdrop : (∑ j ∈ Finset.range M,
      ((termNat (2 * d + 1) (p * M - 1) (p * (j + 1) - 1) : ℚ) - (termNat (2 * d + 1) (M - 1) j : ℚ))) =
      ∑ j ∈ Finset.range (M - 1),
        ((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ) ^ (1 : ℕ)) ^ (2 * d + 2) *
          (termNat (2 * d + 1) (M - 1) j : ℚ) -
      ∑ j ∈ Finset.range (M - 1), (termNat (2 * d + 1) (M - 1) j : ℚ) := by
    have hMrng : Finset.range M = Finset.range ((M - 1) + 1) := by congr 1; omega
    rw [hMrng, Finset.sum_range_succ, hlast, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < M - 1 := Finset.mem_range.mp hj
    rw [termNat_div_eq hp (by omega : j < M), pow_one]
  set f : ℕ → ℚ := fun j =>
    (((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ)) ^ (2 * d + 2) - 1) *
      (termNat (2 * d + 1) (M - 1) j : ℚ)
  have hsum_f : (∑ j ∈ Finset.range M,
      ((termNat (2 * d + 1) (p * M - 1) (p * (j + 1) - 1) : ℚ) - (termNat (2 * d + 1) (M - 1) j : ℚ))) =
      ∑ j ∈ Finset.range (M - 1), f j := by
    rw [hdrop, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [f]; rw [pow_one]; ring
  rw [hsum_f]
  have hdouble : ((2 : ℕ) : ℚ) * (∑ j ∈ Finset.range (M - 1), f j) =
      ∑ j ∈ Finset.range (M - 1), (f j + f (M - 2 - j)) := by
    rw [Nat.cast_ofNat, two_mul, Finset.sum_add_distrib]
    congr 1
    have h := Finset.sum_range_reflect f (M - 1)
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => rfl
  rw [hdouble]
  apply PDiv.sum hp
  intro j hj
  have hjm : j < M - 1 := Finset.mem_range.mp hj
  have hR_sym : (((p * M).choose (p * (M - 2 - j + 1)) : ℕ) : ℚ) / ((M.choose (M - 2 - j + 1) : ℕ) : ℚ) =
      (((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ) := by
    have h1 : M.choose (M - 2 - j + 1) = M.choose (j + 1) := by
      rw [show M - 2 - j + 1 = M - (j + 1) by omega]
      exact Nat.choose_symm (by omega)
    have h2 : (p * M).choose (p * (M - 2 - j + 1)) = (p * M).choose (p * (j + 1)) := by
      rw [show p * (M - 2 - j + 1) = p * M - p * (j + 1) by rw [← Nat.mul_sub_left_distrib]; congr 1; omega]
      exact Nat.choose_symm (Nat.mul_le_mul_left p (by omega))
    rw [h1, h2]
  have hpair : f j + f (M - 2 - j) =
      (((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ)) ^ (2 * d + 2) - 1) *
        (((M.choose (j + 1) : ℕ) : ℚ) ^ 2 *
          ∑ t ∈ Finset.range (d + 1),
            (((M - 1).choose j : ℕ) : ℚ) ^ (2 * d - 2 * t) * (((M - 1).choose (j + 1) : ℕ) : ℚ) ^ (2 * t)) := by
    dsimp only [f]
    rw [hR_sym, ← mul_add]
    congr 1
    have hsym := termNat_odd_add_symm d M j hjm
    exact_mod_cast hsym
  rw [hpair]
  set v := min (r - 1) (padicValNat p (j + 1))
  have hv_le : v ≤ r - 1 := min_le_left _ _
  have hv_M : p ^ v ∣ M := dvd_trans (pow_dvd_pow p hv_le) hMdvd
  have hv_b : p ^ v ∣ (j + 1) :=
    (padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _)
  have hR_kaz : PDiv p (2 * v + (r - 1) + 3)
      ((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ) - 1) :=
    kazandzidis_choose_pdiv hp hp5 (by omega) hv_le hv_M hv_b (Or.inl hMdvd)
  have hR_pow : PDiv p (2 * v + (r - 1) + 3)
      (((((p * M).choose (p * (j + 1)) : ℕ) : ℚ) / ((M.choose (j + 1) : ℕ) : ℚ)) ^ (2 * d + 2) - 1) :=
    PDiv.pow_sub_one hp hR_kaz (2 * d + 2)
  have hch_dvd : p ^ ((r - 1) - v) ∣ M.choose (j + 1) :=
    choose_dvd_of_padicVal hp hM1 hMdvd (by omega) (by omega)
  have hch_sq : PDiv p (2 * ((r - 1) - v)) (((M.choose (j + 1) : ℕ) : ℚ) ^ 2) := by
    have h1 := (PDiv.natCast_pow_dvd hch_dvd).pow 2
    simpa [mul_comm] using h1
  have hsum0 : PDiv p 0 (∑ t ∈ Finset.range (d + 1),
      (((M - 1).choose j : ℕ) : ℚ) ^ (2 * d - 2 * t) * (((M - 1).choose (j + 1) : ℕ) : ℚ) ^ (2 * t)) := by
    apply PDiv.sum hp
    intro t _
    exact ((PDiv.natCast p _).pow _).zero_mul ((PDiv.natCast p _).pow _)
  have hmul := hR_pow.mul (hch_sq.mul_zero hsum0)
  exact hmul.mono (by omega)

-- Scale-telescoping induction for W(s, n * p^k):
private def Wsum (d p s M : ℕ) : ℚ :=
  ∑ j ∈ Finset.range M,
    ((((M - 1).choose j : ℕ) : ℚ) ^ (2 * d + 2)) *
      (∑ t ∈ USet p 1 s, (((j * p ^ s + t : ℕ) : ℚ)⁻¹) ^ 2)

private lemma USet_succ_split {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (f : ℕ → ℚ) :
    (∑ v ∈ Finset.range p, ∑ t ∈ USet p 1 s, f (v * p ^ s + t)) =
      ∑ w ∈ USet p 1 (s + 1), f w := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => x.1 * p ^ s + x.2) ?_ ?_ ?_ ?_
  · intro ⟨v, t⟩ hx
    simp only [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      have : (v + 1) * p ^ s ≤ p * p ^ s := Nat.mul_le_mul_right (p ^ s) hx.1
      nlinarith
    · intro hdvd
      have hps : p ∣ v * p ^ s := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) v
      exact hx.2.2 ((Nat.dvd_add_right hps).mp hdvd)
  · intro ⟨v₁, t₁⟩ h1 ⟨v₂, t₂⟩ h2 heq
    simp only [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at h1 h2
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    have hq1 : (v₁ * p ^ s + t₁) / p ^ s = v₁ := by
      rw [mul_comm, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt h1.2.1, add_zero]
    have hq2 : (v₂ * p ^ s + t₂) / p ^ s = v₂ := by
      rw [mul_comm, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt h2.2.1, add_zero]
    have hv : v₁ = v₂ := by rw [← hq1, ← hq2, heq]
    subst hv
    dsimp only at heq
    have ht : t₁ = t₂ := by omega
    subst ht; rfl
  · intro w hw
    simp only [mem_USet, one_mul] at hw
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    refine ⟨(w / p ^ s, w % p ^ s), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, mem_USet, one_mul]
      refine ⟨?_, Nat.mod_lt w hps_pos, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hps_pos, ← pow_succ']; exact hw.1
      · intro hmod
        have hps : p ∣ (w / p ^ s) * p ^ s := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
        have hdm : (w / p ^ s) * p ^ s + w % p ^ s = w := by rw [mul_comm]; exact Nat.div_add_mod w (p ^ s)
        exact hw.2 (hdm ▸ Nat.dvd_add hps hmod)
    · rw [mul_comm]; exact Nat.div_add_mod w (p ^ s)
  · intro _ _; rfl

private lemma Wsum_pdiv {d p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    ∀ k s : ℕ, 1 ≤ s → PDiv p (s + k) (Wsum d p s (n * p ^ k))
  | 0, s, hs => by
    rw [pow_zero, mul_one, add_zero]
    unfold Wsum
    apply PDiv.sum hp
    intro j _
    exact ((PDiv.natCast p _).pow _).zero_mul (block_inv_sq_pdiv_pos hp hp5 hs)
  | k + 1, s, hs => by
    set M' := n * p ^ k
    have hM'1 : 1 ≤ M' := Nat.mul_pos hn (pow_pos hp.pos k)
    have hM'dvd : p ^ k ∣ M' := dvd_mul_left _ _
    have hM_eq : n * p ^ (k + 1) = p * M' := by
      simp only [M', pow_succ, mul_comm p, mul_assoc]
    have hih := Wsum_pdiv (d := d) hp hp5 hn k (s + 1) (by omega)
    have hW_step : Wsum d p s (p * M') =
        Wsum d p (s + 1) M' +
        ∑ q ∈ Finset.range M', ∑ v ∈ Finset.range p,
          (((((p * M' - 1).choose (p * q + v) : ℕ) : ℚ) ^ (2 * d + 2)) -
            ((((M' - 1).choose q : ℕ) : ℚ) ^ (2 * d + 2))) *
            (∑ t ∈ USet p 1 s, ((((p * q + v) * p ^ s + t : ℕ) : ℚ)⁻¹) ^ 2) := by
      unfold Wsum
      have hsplit : (∑ j ∈ Finset.range (p * M'),
            ((((p * M' - 1).choose j : ℕ) : ℚ) ^ (2 * d + 2)) *
              (∑ t ∈ USet p 1 s, (((j * p ^ s + t : ℕ) : ℚ)⁻¹) ^ 2)) =
          ∑ q ∈ Finset.range M', ∑ v ∈ Finset.range p,
            ((((p * M' - 1).choose (p * q + v) : ℕ) : ℚ) ^ (2 * d + 2)) *
              (∑ t ∈ USet p 1 s, ((((p * q + v) * p ^ s + t : ℕ) : ℚ)⁻¹) ^ 2) := by
        have hgen : ∀ (m : ℕ) (g : ℕ → ℚ),
            (∑ j ∈ Finset.range (p * m), g j) = ∑ q ∈ Finset.range m, ∑ v ∈ Finset.range p, g (p * q + v) := by
          intro m g
          induction m with
          | zero => simp
          | succ m ihm => rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ihm]
        exact hgen M' _
      rw [hsplit]
      have hmain_eq : (∑ q ∈ Finset.range M',
            ((((M' - 1).choose q : ℕ) : ℚ) ^ (2 * d + 2)) *
              (∑ w ∈ USet p 1 (s + 1), (((q * p ^ (s + 1) + w : ℕ) : ℚ)⁻¹) ^ 2)) =
          ∑ q ∈ Finset.range M', ∑ v ∈ Finset.range p,
            ((((M' - 1).choose q : ℕ) : ℚ) ^ (2 * d + 2)) *
              (∑ t ∈ USet p 1 s, ((((p * q + v) * p ^ s + t : ℕ) : ℚ)⁻¹) ^ 2) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [← USet_succ_split hp hs (fun w => (((q * p ^ (s + 1) + w : ℕ) : ℚ)⁻¹) ^ 2)]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
        have harg : q * p ^ (s + 1) + (v * p ^ s + t) = (p * q + v) * p ^ s + t := by
          rw [pow_succ']; ring
        rw [harg]
      rw [hmain_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hM_eq, hW_step]
    have herr : PDiv p (s + (k + 1))
        (∑ q ∈ Finset.range M', ∑ v ∈ Finset.range p,
          (((((p * M' - 1).choose (p * q + v) : ℕ) : ℚ) ^ (2 * d + 2)) -
            ((((M' - 1).choose q : ℕ) : ℚ) ^ (2 * d + 2))) *
            (∑ t ∈ USet p 1 s, ((((p * q + v) * p ^ s + t : ℕ) : ℚ)⁻¹) ^ 2)) := by
      apply PDiv.sum hp
      intro q _
      apply PDiv.sum hp
      intro v hv
      have hvp : v < p := Finset.mem_range.mp hv
      have hdiv : (p * q + v) / p = q := by
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hvp, add_zero]
      have hsq : PDiv p (k + 1)
          ((((p * M' - 1).choose (p * q + v) : ℕ) : ℚ) ^ 2 - (((M' - 1).choose q : ℕ) : ℚ) ^ 2) := by
        have h := choose_sub_one_sq_pdiv (p := p) (e := k + 1) (M := M') (u := p * q + v)
          hp (by omega) hM'1 (by simpa using hM'dvd)
        rwa [hdiv] at h
      have hpow : PDiv p (k + 1)
          ((((p * M' - 1).choose (p * q + v) : ℕ) : ℚ) ^ (2 * d + 2) -
           (((M' - 1).choose q : ℕ) : ℚ) ^ (2 * d + 2)) := by
        have h := PDiv.pow_sub_pow hp ((PDiv.natCast p _).pow 2) ((PDiv.natCast p _).pow 2) hsq (d + 1)
        simpa only [← pow_mul, show 2 * (d + 1) = 2 * d + 2 by omega] using h
      have hblk := block_inv_sq_pdiv_pos (p := p) (d := s) (j := p * q + v) hp hp5 hs
      have hmul := hpow.mul hblk
      exact hmul.mono (by omega)
    have hih' : PDiv p (s + (k + 1)) (Wsum d p (s + 1) M') := by
      convert hih using 1; omega
    exact hih'.add hp herr

private lemma S_ndiv_odd_pdiv {d p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p (3 * r)
      (∑ j ∈ Finset.range (n * p ^ (r - 1)),
        ∑ u ∈ Finset.range (p - 1),
          (termNat (2 * d + 1) (p * (n * p ^ (r - 1)) - 1) (p * j + u) : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := p * M
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hN1 : 1 ≤ N := Nat.mul_pos hp.pos hM1
  have hMdvd : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  have hNdvd : p ^ r ∣ N := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left p hMdvd
  apply PDiv.of_mul_nat_coprime (by omega : (2 : ℕ) ≠ 0) (coprime_two_of_ge_five hp hp5)
  -- Pair (j, u) with (M - 1 - j, p - 2 - u), i.e. k = p*j + u with N - 2 - k!
  have hpair_eq : ∀ j ∈ Finset.range M, ∀ u ∈ Finset.range (p - 1),
      p * (M - 1 - j) + (p - 2 - u) = N - 2 - (p * j + u) := by
    intro j hj u hu
    have hjm : j < M := Finset.mem_range.mp hj
    have hup : u < p - 1 := Finset.mem_range.mp hu
    have h1 : p * (M - 1 - j) + p * j + p = p * M := by
      have : (M - 1 - j) + j + 1 = M := by omega
      calc p * (M - 1 - j) + p * j + p = p * ((M - 1 - j) + j + 1) := by ring
        _ = p * M := by rw [this]
    omega
  have hdouble : ((2 : ℕ) : ℚ) *
      (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ)) =
      ∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
        ((termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ) +
         (termNat (2 * d + 1) (N - 1) (N - 2 - (p * j + u)) : ℚ)) := by
    rw [Nat.cast_ofNat, two_mul]
    have hsplit_sum : (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
          ((termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ) +
           (termNat (2 * d + 1) (N - 1) (N - 2 - (p * j + u)) : ℚ))) =
        (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ)) +
        (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat (2 * d + 1) (N - 1) (N - 2 - (p * j + u)) : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    rw [hsplit_sum]
    congr 1
    have h1 := Finset.sum_range_reflect (fun j => ∑ u ∈ Finset.range (p - 1), (termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ)) M
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2 := Finset.sum_range_reflect (fun u => (termNat (2 * d + 1) (N - 1) (p * (M - 1 - j) + u) : ℚ)) (p - 1)
    rw [← h2]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hrew : p - 1 - 1 - u = p - 2 - u := by omega
    rw [hrew, hpair_eq j hj u hu]
  rw [hdouble]
  -- Rewrite each paired term via termNat_odd_add_symm and pull out N^2
  have hN2 : (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
        ((termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ) +
         (termNat (2 * d + 1) (N - 1) (N - 2 - (p * j + u)) : ℚ))) =
      (N : ℚ) ^ 2 *
        ∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
          ((((p * j + u + 1 : ℕ) : ℚ)⁻¹) ^ 2) *
            ((((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ 2 *
              ∑ t ∈ Finset.range (d + 1),
                (((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ (2 * d - 2 * t) *
                (((N - 1).choose (p * j + u + 1) : ℕ) : ℚ) ^ (2 * t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hjm : j < M := Finset.mem_range.mp hj
    have hup : u < p - 1 := Finset.mem_range.mp hu
    have hklt : p * j + u < N - 1 := by
      have h1 : p * (j + 1) ≤ p * M := Nat.mul_le_mul_left p (by omega)
      have hup1 : u + 1 < p := by omega
      have h2 : p * j + u + 1 < N := by dsimp only [N]; nlinarith
      omega
    have hsym := termNat_odd_add_symm d N (p * j + u) hklt
    have hsymq : (termNat (2 * d + 1) (N - 1) (p * j + u) : ℚ) +
        (termNat (2 * d + 1) (N - 1) (N - 2 - (p * j + u)) : ℚ) =
        ((N.choose (p * j + u + 1) : ℕ) : ℚ) ^ 2 *
          ∑ t ∈ Finset.range (d + 1),
            (((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ (2 * d - 2 * t) *
            (((N - 1).choose (p * j + u + 1) : ℕ) : ℚ) ^ (2 * t) := by
      exact_mod_cast hsym
    rw [hsymq]
    have hch : ((N.choose (p * j + u + 1) : ℕ) : ℚ) =
        (N : ℚ) * (((p * j + u + 1 : ℕ) : ℚ)⁻¹) * (((N - 1).choose (p * j + u) : ℕ) : ℚ) := by
      have hnat : (p * j + u + 1) * N.choose (p * j + u + 1) = N * (N - 1).choose (p * j + u) := by
        have h := Nat.add_one_mul_choose_eq (N - 1) (p * j + u)
        rw [Nat.sub_add_cancel hN1] at h
        linarith
      have hq : ((p * j + u + 1 : ℕ) : ℚ) * ((N.choose (p * j + u + 1) : ℕ) : ℚ) =
          (N : ℚ) * (((N - 1).choose (p * j + u) : ℕ) : ℚ) := by exact_mod_cast hnat
      have hden : ((p * j + u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hden]
      linarith
    rw [hch]; ring
  rw [hN2]
  have hN2_pdiv : PDiv p (2 * r) ((N : ℚ) ^ 2) := by
    have h := (PDiv.natCast_pow_dvd hNdvd).pow 2
    simpa [mul_comm] using h
  -- Show the inner double sum has PDiv p r by reducing to (d + 1) * Wsum d p 1 M!
  have hinner_pdiv : PDiv p r
      (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
        ((((p * j + u + 1 : ℕ) : ℚ)⁻¹) ^ 2) *
          ((((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ 2 *
            ∑ t ∈ Finset.range (d + 1),
              (((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ (2 * d - 2 * t) *
              (((N - 1).choose (p * j + u + 1) : ℕ) : ℚ) ^ (2 * t))) := by
    have hW_eq : ((d + 1 : ℕ) : ℚ) * Wsum d p 1 M =
        ∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
          ((((p * j + u + 1 : ℕ) : ℚ)⁻¹) ^ 2) *
            (((d + 1 : ℕ) : ℚ) * (((M - 1).choose j : ℕ) : ℚ) ^ (2 * d + 2)) := by
      unfold Wsum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hUS : (∑ t ∈ USet p 1 1, (((j * p ^ 1 + t : ℕ) : ℚ)⁻¹) ^ 2) =
          ∑ u ∈ Finset.range (p - 1), (((p * j + u + 1 : ℕ) : ℚ)⁻¹) ^ 2 := by
        rw [USet_one_eq_Ico hp]
        refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
        · intro t₁ h1 t₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
        · intro u hu; simp only [Finset.mem_range] at hu
          refine ⟨u + 1, ?_, by omega⟩
          simp only [Finset.mem_Ico]; omega
        · intro t ht; simp only [Finset.mem_Ico] at ht
          have heq_t : j * p ^ 1 + t = p * j + (t - 1) + 1 := by
            rw [pow_one, mul_comm j p]; omega
          rw [heq_t]
      rw [hUS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hdiff : PDiv p r
        ((∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1),
          ((((p * j + u + 1 : ℕ) : ℚ)⁻¹) ^ 2) *
            ((((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ 2 *
              ∑ t ∈ Finset.range (d + 1),
                (((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ (2 * d - 2 * t) *
                (((N - 1).choose (p * j + u + 1) : ℕ) : ℚ) ^ (2 * t))) -
         ((d + 1 : ℕ) : ℚ) * Wsum d p 1 M) := by
      rw [hW_eq, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp
      intro j hj
      have hjm : j < M := Finset.mem_range.mp hj
      rw [← Finset.sum_sub_distrib]
      apply PDiv.sum hp
      intro u hu
      have hup : u < p - 1 := Finset.mem_range.mp hu
      rw [← mul_sub]
      have hnd : ¬ p ∣ (p * j + u + 1) := by
        intro hdvd
        have h1 : p ∣ (u + 1) := by
          have hrew : p * j + u + 1 = p * j + (u + 1) := by omega
          rw [hrew] at hdvd
          exact (Nat.dvd_add_right (dvd_mul_right p j)).mp hdvd
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
      have hinv0 : PDiv p 0 ((((p * j + u + 1 : ℕ) : ℚ)⁻¹) ^ 2) :=
        (PDiv.inv_nat_coprime (coprime_of_not_dvd hp hnd)).pow 2
      apply hinv0.zero_mul
      -- Compare ((N-1).choose (p*j+u))^2 and ((N-1).choose (p*j+u+1))^2 with ((M-1).choose j)^2 mod p^r!
      set C0 : ℚ := (((M - 1).choose j : ℕ) : ℚ) ^ 2
      set Ca : ℚ := (((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ 2
      set Cb : ℚ := (((N - 1).choose (p * j + u + 1) : ℕ) : ℚ) ^ 2
      have hCa : PDiv p r (Ca - C0) := by
        have hdiv : (p * j + u) / p = j := by
          rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
        have h := choose_sub_one_sq_pdiv (p := p) (e := r) (M := M) (u := p * j + u) hp hr hM1 hMdvd
        rwa [hdiv] at h
      have hCb : PDiv p r (Cb - C0) := by
        have hdiv : (p * j + u + 1) / p = j := by
          rw [show p * j + u + 1 = p * j + (u + 1) by omega,
            Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
        have h := choose_sub_one_sq_pdiv (p := p) (e := r) (M := M) (u := p * j + u + 1) hp hr hM1 hMdvd
        rwa [hdiv] at h
      have hCa0 : PDiv p 0 Ca := (PDiv.natCast p _).pow 2
      have hCb0 : PDiv p 0 Cb := (PDiv.natCast p _).pow 2
      have hC00 : PDiv p 0 C0 := (PDiv.natCast p _).pow 2
      have hrhs : ((d + 1 : ℕ) : ℚ) * (((M - 1).choose j : ℕ) : ℚ) ^ (2 * d + 2) =
          ∑ _t ∈ Finset.range (d + 1), C0 ^ (d + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [C0]; rw [← pow_mul, show 2 * (d + 1) = 2 * d + 2 by omega]
      have hlhs : Ca * (∑ t ∈ Finset.range (d + 1),
            (((N - 1).choose (p * j + u) : ℕ) : ℚ) ^ (2 * d - 2 * t) *
            (((N - 1).choose (p * j + u + 1) : ℕ) : ℚ) ^ (2 * t)) =
          ∑ t ∈ Finset.range (d + 1), Ca ^ (d + 1 - t) * Cb ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htd : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        dsimp only [Ca, Cb]
        rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2; omega
      rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp
      intro t ht
      have htd : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 : PDiv p r (Ca ^ (d + 1 - t) - C0 ^ (d + 1 - t)) :=
        PDiv.pow_sub_pow hp hCa0 hC00 hCa (d + 1 - t)
      have h2 : PDiv p r (Cb ^ t - C0 ^ t) :=
        PDiv.pow_sub_pow hp hCb0 hC00 hCb t
      have hC0_split : C0 ^ (d + 1) = C0 ^ (d + 1 - t) * C0 ^ t := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hC0_split]
      have hsp : Ca ^ (d + 1 - t) * Cb ^ t - C0 ^ (d + 1 - t) * C0 ^ t =
          (Ca ^ (d + 1 - t) - C0 ^ (d + 1 - t)) * Cb ^ t + C0 ^ (d + 1 - t) * (Cb ^ t - C0 ^ t) := by ring
      rw [hsp]
      exact (h1.mul_zero (hCb0.pow t)).add hp ((hC00.pow _).zero_mul h2)
    have hW_pdiv : PDiv p r (((d + 1 : ℕ) : ℚ) * Wsum d p 1 M) := by
      have h := Wsum_pdiv (d := d) hp hp5 hn (r - 1) 1 le_rfl
      rw [show 1 + (r - 1) = r by omega] at h
      exact (PDiv.natCast p (d + 1)).zero_mul h
    have hcomb := hdiff.add hp hW_pdiv
    simpa using hcomb
  have hprod := hN2_pdiv.mul hinner_pdiv
  exact hprod.mono (by omega)

private lemma part3_pdiv {m p n r : ℕ} (hm : Odd m) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p (3 * r) ((TNat m (n * p ^ r - 1) : ℚ) - (TNat m (n * p ^ (r - 1) - 1) : ℚ)) := by
  rcases hm with ⟨d, rfl⟩
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hN : n * p ^ r = p * M := by
    simp only [M, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  rw [hN, TNat_split hp hM1]
  have hrew : (∑ j ∈ Finset.range M, (termNat (2 * d + 1) (p * M - 1) (p * (j + 1) - 1) : ℚ)) +
      (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat (2 * d + 1) (p * M - 1) (p * j + u) : ℚ)) -
      (TNat (2 * d + 1) (M - 1) : ℚ) =
      ((∑ j ∈ Finset.range M, (termNat (2 * d + 1) (p * M - 1) (p * (j + 1) - 1) : ℚ)) -
       (TNat (2 * d + 1) (M - 1) : ℚ)) +
      (∑ j ∈ Finset.range M, ∑ u ∈ Finset.range (p - 1), (termNat (2 * d + 1) (p * M - 1) (p * j + u) : ℚ)) := by ring
  rw [hrew]
  exact (S_div_odd_pdiv hp hp5 hn hr).add hp (S_ndiv_odd_pdiv hp hp5 hn hr)

end OMA_A198060

theorem OMA.solution : type_of% @OMA.S_oeis_a198060.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m p n r hp hp3 hn hr
    rw [OMA_A198060.T_eq_TNat, OMA_A198060.T_eq_TNat]
    have hdvd : ((p : ℤ) ^ r) ∣
        ((OMA_A198060.TNat m (n * p ^ r - 1) : ℤ) - (OMA_A198060.TNat m (n * p ^ (r - 1) - 1) : ℤ)) := by
      apply OMA_A198060.PDiv.int_dvd_of_pdiv hp
      simpa using OMA_A198060.part1_pdiv (m := m) hp hp3 hn hr
    rcases hdvd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hq : ((OMA_A198060.TNat m (n * p ^ r - 1) : ℤ) : ℚ) -
        ((OMA_A198060.TNat m (n * p ^ (r - 1) - 1) : ℤ) : ℚ) =
        (z : ℚ) * (p : ℚ) ^ r := by
      have : ((OMA_A198060.TNat m (n * p ^ r - 1) : ℤ) : ℚ) -
          ((OMA_A198060.TNat m (n * p ^ (r - 1) - 1) : ℤ) : ℚ) =
          (((p : ℤ) ^ r * z : ℤ) : ℚ) := by exact_mod_cast hz
      push_cast at this ⊢; linarith
    simpa using hq
  · intro m p r hm hp hp3 hr
    rw [OMA_A198060.T_eq_TNat]
    have hdvd : ((p : ℤ) ^ 2) ∣
        ((OMA_A198060.TNat m (p ^ r - 1) : ℤ) - ((2 : ℤ) ^ (p ^ r - 1))) := by
      apply OMA_A198060.PDiv.int_dvd_of_pdiv hp
      simpa using OMA_A198060.part2_pdiv hm hp hp3 hr
    rcases hdvd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hq : ((OMA_A198060.TNat m (p ^ r - 1) : ℤ) : ℚ) - (2 : ℚ) ^ (p ^ r - 1) =
        (z : ℚ) * (p : ℚ) ^ 2 := by
      have : ((OMA_A198060.TNat m (p ^ r - 1) : ℤ) : ℚ) - ((2 : ℤ) ^ (p ^ r - 1) : ℚ) =
          (((p : ℤ) ^ 2 * z : ℤ) : ℚ) := by exact_mod_cast hz
      push_cast at this ⊢; linarith
    simpa using hq
  · intro m p n r hm hp hp5 hn hr
    rw [OMA_A198060.T_eq_TNat, OMA_A198060.T_eq_TNat]
    have hdvd : ((p : ℤ) ^ (3 * r)) ∣
        ((OMA_A198060.TNat m (n * p ^ r - 1) : ℤ) - (OMA_A198060.TNat m (n * p ^ (r - 1) - 1) : ℤ)) := by
      apply OMA_A198060.PDiv.int_dvd_of_pdiv hp
      simpa using OMA_A198060.part3_pdiv hm hp hp5 hn hr
    rcases hdvd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hq : ((OMA_A198060.TNat m (n * p ^ r - 1) : ℤ) : ℚ) -
        ((OMA_A198060.TNat m (n * p ^ (r - 1) - 1) : ℤ) : ℚ) =
        (z : ℚ) * (p : ℚ) ^ (3 * r) := by
      have : ((OMA_A198060.TNat m (n * p ^ r - 1) : ℤ) : ℚ) -
          ((OMA_A198060.TNat m (n * p ^ (r - 1) - 1) : ℤ) : ℚ) =
          (((p : ℤ) ^ (3 * r) * z : ℤ) : ℚ) := by exact_mod_cast hz
      push_cast at this ⊢; linarith
    simpa using hq

