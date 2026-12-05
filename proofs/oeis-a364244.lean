import OMAStatements.S_oeis_a364244
import Mathlib

-- Credit: Daniel Whorlow (@draonbioetl)

/-!
# Proof of OEIS A364244 (Peter Bala's supercongruence conjecture)

For `T(n, k) = ∑_{i=0}^n C(n, i)^2 * C(n + k - i, n)^2` (A143007) and `a(n) = T(2*n - 1, n - 1)`,
we prove `a(n * p^r) ≡ a(n * p^(r - 1)) [MOD p^(3 * r)]` for all primes `p ≥ 5` and `n, r ≥ 1`.

Proof outline:
1. Reindex by `k = i + 1` (`1 ≤ k ≤ N`, since `C(3N - 2 - i, 2N - 1) = 0` for `i ≥ N`), so
   `a(N) = ∑_{k=1}^N C(2N - 1, k - 1)^2 * C(3N - 1 - k, 2N - 1)^2`.
2. Split `a(N) - a(M)` (`N = n * p^r`, `M = n * p^(r - 1)`) into `S_div` (`p ∣ k`) and `S_ndiv` (`p ∤ k`).
3. For `S_div`, each term `k = p * w` (`1 ≤ w ≤ M`) satisfies `p^(3*r) ∣ term(p*M, p*w) - term(M, w)`
   individually: setting `x = min (padicValNat p w) (r - 1)` and `y = r - 1`, Kazandzidis's congruence
   gives `PDiv p (2*x + y + 3)` on both binomial ratios `C(2pM, pw)/C(2M, w)` and
   `C(p(3M - w), 2pM)/C(3M - w, 2M)`, while `(3M - w) * C(3M - 1 - w, 2M - 1) = 2M * C(3M - w, 2M)`
   gives `p^(2*(y - x)) ∣ C(3M - 1 - w, 2M - 1)^2`, totaling `2*(y - x) + (2*x + y + 3) = 3*r`.
4. For `S_ndiv`, rewriting `C(3N - 1 - k, 2N - 1) = (2N / (3N - k)) * C(3N - k, 2N)` pulls out
   `(2N)^2` (`PDiv p (2*r)`), leaving `∑_{q < n} ∑_{s ∈ USet p 1 r} F(q*p^r + s) / (3N - q*p^r - s)^2`.
   Using `choose_sub_one_sq_pdiv` and `choose_right_pdiv`, `F` telescopes across scales `d = 1, ..., r`
   into pieces divisible by `p^(r - d)` that are constant on each `p^d`-block, where
   `∑_{s' ∈ USet p 1 d} 1 / (A * p^d - s')^2` has `PDiv p d` via `sum_USet_inv_sq`.
-/

namespace OeisA364244Proof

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
-- Step 2: Reindexing and term-by-term S_div congruence
-- ============================================================

private def term44 (N k : ℕ) : ℕ :=
  (2 * N - 1).choose (k - 1) ^ 2 * (3 * N - 1 - k).choose (2 * N - 1) ^ 2

private lemma a_eq_sum_Icc (N : ℕ) (hN : 1 ≤ N) :
    OMA.S_oeis_a364244.a N = ∑ k ∈ Finset.Icc 1 N, term44 N k := by
  unfold OMA.S_oeis_a364244.a OMA.S_oeis_a364244.T
  have hsub1 : 2 * N - 1 + 1 = 2 * N := by omega
  rw [hsub1]
  have htrunc : (∑ i ∈ Finset.range (2 * N),
        ((2 * N - 1).choose i) ^ 2 * (((2 * N - 1) + (N - 1) - i).choose (2 * N - 1)) ^ 2) =
      ∑ i ∈ Finset.range N,
        ((2 * N - 1).choose i) ^ 2 * (((2 * N - 1) + (N - 1) - i).choose (2 * N - 1)) ^ 2 := by
    refine (Finset.sum_subset (Finset.range_mono (by omega : N ≤ 2 * N)) ?_).symm
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    have hlt : 2 * N - 1 + (N - 1) - i < 2 * N - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [htrunc]
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro a _ b _ hab; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    unfold term44
    have h1 : i + 1 - 1 = i := by omega
    have h2 : 3 * N - 1 - (i + 1) = 2 * N - 1 + (N - 1) - i := by omega
    rw [h1, h2]

private lemma choose_2N_sub_one_eq (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (2 * N) * (2 * N - 1).choose (k - 1) = k * (2 * N).choose k := by
  have h := Nat.add_one_mul_choose_eq (2 * N - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * N), Nat.sub_add_cancel hk] at h
  linarith

private lemma choose_3N_sub_one_eq (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) :
    (3 * N - k) * (3 * N - 1 - k).choose (2 * N - 1) = (2 * N) * (3 * N - k).choose (2 * N) := by
  have h := Nat.add_one_mul_choose_eq (3 * N - 1 - k) (2 * N - 1)
  rw [show 3 * N - 1 - k + 1 = 3 * N - k by omega, Nat.sub_add_cancel (by omega : 1 ≤ 2 * N)] at h
  linarith

private lemma choose_3M_dvd {p M w y : ℕ} (hp : p.Prime) (hM1 : 1 ≤ M)
    (hMy : p ^ y ∣ M) (hw1 : 1 ≤ w) (hwM : w ≤ M) :
    p ^ (y - min (padicValNat p w) y) ∣ (3 * M - 1 - w).choose (2 * M - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set x := min (padicValNat p w) y
  by_cases hxy : y ≤ x
  · rw [show y - x = 0 by omega, pow_zero]; exact one_dvd _
  have hx_lt : x < y := by omega
  have hx_eq : padicValNat p w = x := by simp only [x]; omega
  have hmul := choose_3N_sub_one_eq M w hM1 hwM
  have h2M_dvd : p ^ y ∣ 2 * M := dvd_mul_of_dvd_right hMy 2
  have hdvd : p ^ y ∣ (3 * M - w) * (3 * M - 1 - w).choose (2 * M - 1) := by
    rw [hmul]; exact dvd_mul_of_dvd_left h2M_dvd _
  have hw_pos : w ≠ 0 := by omega
  have hpx_w : p ^ x ∣ w := hx_eq ▸ pow_padicValNat_dvd
  have hpx_3M : p ^ x ∣ 3 * M := dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (by omega)) hMy) 3
  have hpx_sub : p ^ x ∣ (3 * M - w) := Nat.dvd_sub hpx_3M hpx_w
  set q := (3 * M - w) / p ^ x
  have hsub_eq : 3 * M - w = p ^ x * q := (Nat.mul_div_cancel' hpx_sub).symm
  have hq_ndvd : ¬ p ∣ q := by
    intro hqp
    have hpx1_sub : p ^ (x + 1) ∣ (3 * M - w) := by
      rw [hsub_eq, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ x) hqp
    have hpx1_3M : p ^ (x + 1) ∣ 3 * M :=
      dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (by omega)) hMy) 3
    have hpx1_w : p ^ (x + 1) ∣ w := by
      have hadd : (3 * M - w) + w = 3 * M := by omega
      exact (Nat.dvd_add_right hpx1_sub).mp (hadd.symm ▸ hpx1_3M)
    have := (padicValNat_dvd_iff_le hw_pos).mp hpx1_w
    omega
  have hcop : Nat.Coprime (p ^ (y - x)) q := (hp.coprime_iff_not_dvd.mpr hq_ndvd).pow_left _
  have hdvd' : p ^ x * p ^ (y - x) ∣ p ^ x * (q * (3 * M - 1 - w).choose (2 * M - 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega), ← mul_assoc, ← hsub_eq]
    exact hdvd
  have hdvd'' := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos x)).mp hdvd'
  exact hcop.dvd_of_dvd_mul_left hdvd''

private lemma pow_eq_mul_pow_sub_one (p r : ℕ) (hr : 1 ≤ r) :
    p ^ r = p * p ^ (r - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']

private lemma S_div_term_pdiv {p n r w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hw1 : 1 ≤ w) (hwM : w ≤ n * p ^ (r - 1)) :
    PDiv p (3 * r)
      (((term44 (n * p ^ r) (p * w) : ℕ) : ℚ) - ((term44 (n * p ^ (r - 1)) w : ℕ) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (r - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  have hNpM : n * p ^ r = p * M := by
    simp only [M]; rw [pow_eq_mul_pow_sub_one p r hr]; ring
  rw [hNpM]
  set y := r - 1
  set x := min (padicValNat p w) y
  have hxy : x ≤ y := min_le_right _ _
  have hMy : p ^ y ∣ M := dvd_mul_left _ _
  have hMx : p ^ x ∣ M := dvd_trans (pow_dvd_pow p hxy) hMy
  have hwx : p ^ x ∣ w := dvd_trans (pow_dvd_pow p (min_le_left _ _)) pow_padicValNat_dvd
  -- Factor 1 ratio: C(2pM - 1, pw - 1) / C(2M - 1, w - 1) = C(2pM, pw) / C(2M, w)
  have hR1 : PDiv p (2 * x + y + 3)
      ((((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ) / (((2 * M - 1).choose (w - 1) : ℕ) : ℚ) - 1) := by
    have hkaz := kazandzidis_choose_pdiv (p := p) (a := 2 * M) (b := w) (x := x) (y := y)
      hp hp5 (by omega) hxy (dvd_mul_of_dvd_right hMx 2) hwx
      (Or.inl (dvd_mul_of_dvd_right hMy 2))
    have heq : (((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ) / (((2 * M - 1).choose (w - 1) : ℕ) : ℚ) =
        (((p * (2 * M)).choose (p * w) : ℕ) : ℚ) / (((2 * M).choose w : ℕ) : ℚ) := by
      have ha : ((2 * (p * M) : ℕ) : ℚ) * (((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ) =
          ((p * w : ℕ) : ℚ) * (((2 * (p * M)).choose (p * w) : ℕ) : ℚ) := by
        exact_mod_cast choose_2N_sub_one_eq (p * M) (p * w) (Nat.mul_pos hp.pos hM1) (Nat.mul_pos hp.pos hw1)
      have hb : ((2 * M : ℕ) : ℚ) * (((2 * M - 1).choose (w - 1) : ℕ) : ℚ) =
          (w : ℚ) * (((2 * M).choose w : ℕ) : ℚ) := by
        exact_mod_cast choose_2N_sub_one_eq M w hM1 hw1
      have hc1 : (((2 * M - 1).choose (w - 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (((2 * M).choose w : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hw0 : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show p * (2 * M) = 2 * (p * M) by ring]
      push_cast at ha hb ⊢
      field_simp [hc1, hc2]
      have ha' : (p : ℚ) * (2 * (M : ℚ) * (((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ)) =
          (p : ℚ) * ((w : ℚ) * (((2 * (p * M)).choose (p * w) : ℕ) : ℚ)) := by linarith
      have ha'' := mul_left_cancel₀ hp0 ha'
      have h2M0 : (2 * (M : ℚ)) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2M0
      calc 2 * (M : ℚ) * ((((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ) * (((2 * M).choose w : ℕ) : ℚ))
          = (2 * (M : ℚ) * (((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ)) * (((2 * M).choose w : ℕ) : ℚ) := by ring
        _ = ((w : ℚ) * (((2 * (p * M)).choose (p * w) : ℕ) : ℚ)) * (((2 * M).choose w : ℕ) : ℚ) := by rw [ha'']
        _ = ((w : ℚ) * (((2 * M).choose w : ℕ) : ℚ)) * (((2 * (p * M)).choose (p * w) : ℕ) : ℚ) := by ring
        _ = (2 * (M : ℚ) * (((2 * M - 1).choose (w - 1) : ℕ) : ℚ)) * (((2 * (p * M)).choose (p * w) : ℕ) : ℚ) := by rw [← hb]
        _ = 2 * (M : ℚ) * ((((2 * M - 1).choose (w - 1) : ℕ) : ℚ) * (((2 * (p * M)).choose (p * w) : ℕ) : ℚ)) := by ring
    rwa [heq]
  -- Factor 2 ratio: C(3pM - 1 - pw, 2pM - 1) / C(3M - 1 - w, 2M - 1) = C(p*(3M - w), p*(2M)) / C(3M - w, 2M)
  have hR2 : PDiv p (2 * x + y + 3)
      ((((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ) /
        (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ) - 1) := by
    have hkaz := kazandzidis_choose_pdiv (p := p) (a := 3 * M - w) (b := 2 * M) (x := x) (y := y)
      hp hp5 (by omega) hxy
      (Nat.dvd_sub (dvd_mul_of_dvd_right hMx 3) hwx) (dvd_mul_of_dvd_right hMx 2)
      (Or.inr (Or.inl (dvd_mul_of_dvd_right hMy 2)))
    have heq : (((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ) /
          (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ) =
        (((p * (3 * M - w)).choose (p * (2 * M)) : ℕ) : ℚ) / (((3 * M - w).choose (2 * M) : ℕ) : ℚ) := by
      have ha : ((3 * (p * M) - p * w : ℕ) : ℚ) * (((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ) =
          ((2 * (p * M) : ℕ) : ℚ) * (((3 * (p * M) - p * w).choose (2 * (p * M)) : ℕ) : ℚ) := by
        exact_mod_cast choose_3N_sub_one_eq (p * M) (p * w) (Nat.mul_pos hp.pos hM1) (Nat.mul_le_mul_left p hwM)
      have hb : ((3 * M - w : ℕ) : ℚ) * (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ) =
          ((2 * M : ℕ) : ℚ) * (((3 * M - w).choose (2 * M) : ℕ) : ℚ) := by
        exact_mod_cast choose_3N_sub_one_eq M w hM1 hwM
      have hsub_p : p * (3 * M - w) = 3 * (p * M) - p * w := by
        rw [Nat.mul_sub_left_distrib]; ring_nf
      rw [hsub_p, show p * (2 * M) = 2 * (p * M) by ring]
      have hc1 : (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (((3 * M - w).choose (2 * M) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hsub_cast : ((3 * (p * M) - p * w : ℕ) : ℚ) = (p : ℚ) * ((3 * M - w : ℕ) : ℚ) := by
        rw [← hsub_p, Nat.cast_mul]
      rw [hsub_cast] at ha
      push_cast at ha hb ⊢
      field_simp [hc1, hc2]
      have ha' : (p : ℚ) * (((3 * M - w : ℕ) : ℚ) * (((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ)) =
          (p : ℚ) * ((2 * (M : ℚ)) * (((3 * (p * M) - p * w).choose (2 * (p * M)) : ℕ) : ℚ)) := by linarith
      have ha'' := mul_left_cancel₀ hp0 ha'
      have h3Mw0 : ((3 * M - w : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ h3Mw0
      calc ((3 * M - w : ℕ) : ℚ) * ((((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ) *
              (((3 * M - w).choose (2 * M) : ℕ) : ℚ))
          = (((3 * M - w : ℕ) : ℚ) * (((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ)) *
              (((3 * M - w).choose (2 * M) : ℕ) : ℚ) := by ring
        _ = (2 * (M : ℚ) * (((3 * (p * M) - p * w).choose (2 * (p * M)) : ℕ) : ℚ)) *
              (((3 * M - w).choose (2 * M) : ℕ) : ℚ) := by rw [ha'']
        _ = (2 * (M : ℚ) * (((3 * M - w).choose (2 * M) : ℕ) : ℚ)) *
              (((3 * (p * M) - p * w).choose (2 * (p * M)) : ℕ) : ℚ) := by ring
        _ = (((3 * M - w : ℕ) : ℚ) * (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ)) *
              (((3 * (p * M) - p * w).choose (2 * (p * M)) : ℕ) : ℚ) := by rw [← hb]
        _ = ((3 * M - w : ℕ) : ℚ) * ((((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ) *
              (((3 * (p * M) - p * w).choose (2 * (p * M)) : ℕ) : ℚ)) := by ring
    rwa [heq]
  have hR1sq := PDiv.pow_sub_one hp hR1 2
  have hR2sq := PDiv.pow_sub_one hp hR2 2
  have hRprod := PDiv.mul_sub_one hp hR1sq hR2sq
  have hbase_dvd : p ^ (2 * (y - x)) ∣ (3 * M - 1 - w).choose (2 * M - 1) ^ 2 := by
    have hd := choose_3M_dvd hp hM1 hMy hw1 hwM
    rw [two_mul, pow_add, sq]
    exact mul_dvd_mul hd hd
  have hbase_pdiv : PDiv p (2 * (y - x)) (((term44 M w : ℕ) : ℚ)) := by
    unfold term44
    push_cast
    exact (PDiv.natCast p ((2 * M - 1).choose (w - 1) ^ 2)).zero_mul
      (by simpa [Nat.cast_pow] using PDiv.natCast_pow_dvd hbase_dvd)
  have hmul := hbase_pdiv.mul hRprod
  have hrew : ((term44 M w : ℕ) : ℚ) *
        (((((2 * (p * M) - 1).choose (p * w - 1) : ℕ) : ℚ) / (((2 * M - 1).choose (w - 1) : ℕ) : ℚ)) ^ 2 *
         ((((3 * (p * M) - 1 - p * w).choose (2 * (p * M) - 1) : ℕ) : ℚ) /
           (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ)) ^ 2 - 1) =
      ((term44 (p * M) (p * w) : ℕ) : ℚ) - ((term44 M w : ℕ) : ℚ) := by
    unfold term44
    push_cast
    have hc1 : (((2 * M - 1).choose (w - 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : (((3 * M - 1 - w).choose (2 * M - 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hc1, hc2]
  rw [hrew] at hmul
  exact hmul.mono (by omega)

-- ============================================================
-- Step 3: S_ndiv via scale telescoping and block inverse-square sums
-- ============================================================

private lemma block_inv_sq_pdiv {p d A : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 1 ≤ d) (hA : 1 ≤ A) :
    PDiv p d (∑ s ∈ USet p 1 d, (((A * p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2) := by
  have hbase := sum_USet_inv_sq hp hp5 hd
  have hdiff : PDiv p d (∑ s ∈ USet p 1 d,
      ((((A * p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2)) := by
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    rw [one_mul] at hsm
    have hs1 : 1 ≤ s := pos_of_mem_USet hs
    have hs_lt : s < A * p ^ d := lt_of_lt_of_le hsm.1 (Nat.le_mul_of_pos_left _ hA)
    have hnd : ¬ p ∣ (A * p ^ d - s) := by
      intro hdvd
      have hpd : p ∣ A * p ^ d := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) A
      have hadd : (A * p ^ d - s) + s = A * p ^ d := by omega
      exact hsm.2 ((Nat.dvd_add_right hdvd).mp (hadd.symm ▸ hpd))
    have hcop1 : Nat.Coprime (A * p ^ d - s) p := coprime_of_not_dvd hp hnd
    have hcop2 : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have h1_ne : ((A * p ^ d - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast_sub : ((A * p ^ d - s : ℕ) : ℚ) = (A : ℚ) * (p : ℚ) ^ d - (s : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hs_lt), Nat.cast_mul, Nat.cast_pow]
    have halg : (((A * p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 =
        ((p : ℚ) ^ d * ((A : ℚ) * (2 * (s : ℚ) - (A : ℚ) * (p : ℚ) ^ d))) /
          (((A * p ^ d - s) ^ 2 * s ^ 2 : ℕ) : ℚ) := by
      push_cast
      field_simp [h1_ne, h2_ne]
      rw [hcast_sub]; ring
    rw [halg]
    have hnum_int : PDiv p 0 ((A : ℚ) * (2 * (s : ℚ) - (A : ℚ) * (p : ℚ) ^ d)) := by
      have h1 : PDiv p 0 ((A : ℚ)) := PDiv.natCast p A
      have h2 : PDiv p 0 (2 * (s : ℚ)) := PDiv.of_int_eq (2 * (s : ℤ)) (by push_cast; ring)
      have h3 : PDiv p 0 ((A : ℚ) * (p : ℚ) ^ d) := PDiv.of_int_eq ((A : ℤ) * (p : ℤ) ^ d) (by push_cast; ring)
      exact h1.zero_mul (h2.sub hp h3)
    have hnum : PDiv p d ((p : ℚ) ^ d * ((A : ℚ) * (2 * (s : ℚ) - (A : ℚ) * (p : ℚ) ^ d))) :=
      (PDiv.pow_p p d).mul_zero hnum_int
    have hcop_den : Nat.Coprime ((A * p ^ d - s) ^ 2 * s ^ 2) p :=
      (hcop1.pow_left 2).mul_left (hcop2.pow_left 2)
    exact hnum.div_nat_coprime hcop_den
  have hsum_eq : (∑ s ∈ USet p 1 d, (((A * p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2) =
      (∑ s ∈ USet p 1 d, ((((A * p ^ d - s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2)) +
      (∑ s ∈ USet p 1 d, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsum_eq]
  exact hdiff.add hp hbase

private def G44 (p n r q d t : ℕ) : ℚ :=
  (((2 * n * p ^ (r - d) - 1).choose (q * p ^ (r - d) + t) : ℕ) : ℚ) ^ 2 *
  (((3 * n * p ^ (r - d) - 1 - (q * p ^ (r - d) + t)).choose (2 * n * p ^ (r - d)) : ℕ) : ℚ) ^ 2

private lemma G44_int (p n r q d t : ℕ) : PDiv p 0 (G44 p n r q d t) := by
  unfold G44
  exact ((PDiv.natCast p _).pow 2).zero_mul ((PDiv.natCast p _).pow 2)

private lemma G44_base_pdiv {p n r q s : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hq : q < n) (hs : s ∈ USet p 1 r) :
    PDiv p r
      ((((2 * (n * p ^ r) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
        (((3 * (n * p ^ r) - (q * p ^ r + s)).choose (2 * (n * p ^ r)) : ℕ) : ℚ) ^ 2 -
       G44 p n r q 1 (s / p)) := by
  have hsm := mem_USet.mp hs
  rw [one_mul] at hsm
  have hs1 : 1 ≤ s := pos_of_mem_USet hs
  have hpr : p ^ r = p * p ^ (r - 1) := pow_eq_mul_pow_sub_one p r hr
  have h2N : 2 * (n * p ^ r) = p * (2 * n * p ^ (r - 1)) := by rw [hpr]; ring
  have hM1 : 1 ≤ 2 * n * p ^ (r - 1) := Nat.mul_pos (by omega) (pow_pos hp.pos (r - 1))
  have hMdvd : p ^ (r - 1) ∣ 2 * n * p ^ (r - 1) := dvd_mul_left _ _
  have hdiv1 : (q * p ^ r + s - 1) / p = q * p ^ (r - 1) + s / p := by
    have hqpr : q * p ^ r = p * (q * p ^ (r - 1)) := by rw [hpr]; ring
    rw [show q * p ^ r + s - 1 = p * (q * p ^ (r - 1)) + (s - 1) by omega, Nat.mul_add_div hp.pos]
    congr 1
    have hsmod : 1 ≤ s % p := by
      have : s % p ≠ 0 := fun h0 => hsm.2 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hs_lt : s % p - 1 < p := by have := Nat.mod_lt s hp.pos; omega
    have hs_eq : s - 1 = p * (s / p) + (s % p - 1) := by
      have := Nat.div_add_mod s p; omega
    rw [hs_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hs_lt, add_zero]
  have hdiv2 : (3 * (n * p ^ r) - (q * p ^ r + s)) / p =
      3 * n * p ^ (r - 1) - 1 - (q * p ^ (r - 1) + s / p) := by
    have hqpr : q * p ^ r = p * (q * p ^ (r - 1)) := by rw [hpr]; ring
    have h3N : 3 * (n * p ^ r) = p * (3 * n * p ^ (r - 1)) := by rw [hpr]; ring
    have hsmod : 1 ≤ s % p := by
      have : s % p ≠ 0 := fun h0 => hsm.2 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hs_lt_mod : s % p < p := Nat.mod_lt s hp.pos
    have hlt_rem : p - s % p < p := by omega
    have hdiv_lt : s / p < p ^ (r - 1) := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; rw [mul_comm, ← hpr]; exact hsm.1
    have hbound : q * p ^ (r - 1) + s / p + 1 ≤ 3 * n * p ^ (r - 1) := by
      have h1 : (q + 1) * p ^ (r - 1) ≤ n * p ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith [pow_pos hp.pos (r - 1)]
    have hrew : 3 * (n * p ^ r) - (q * p ^ r + s) =
        p * (3 * n * p ^ (r - 1) - 1 - (q * p ^ (r - 1) + s / p)) + (p - s % p) := by
      set sd := s / p
      set sm := s % p
      have hs_eq : s = p * sd + sm := (Nat.div_add_mod s p).symm
      have hle_b : q * p ^ (r - 1) + sd ≤ 3 * n * p ^ (r - 1) - 1 := by dsimp only [sd]; omega
      have h1_3 : 1 ≤ 3 * n * p ^ (r - 1) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
      have hle_m : sm ≤ p := by omega
      have hmul_sub : p * (3 * n * p ^ (r - 1) - 1 - (q * p ^ (r - 1) + sd)) + (p - sm) +
          (q * p ^ r + s) = 3 * (n * p ^ r) := by
        rw [h3N, hqpr, hs_eq]
        zify [hle_b, h1_3, hle_m]; ring
      omega
    rw [hrew, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt_rem, add_zero]
  have h1 : PDiv p r
      ((((2 * (n * p ^ r) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 -
       (((2 * n * p ^ (r - 1) - 1).choose (q * p ^ (r - 1) + s / p) : ℕ) : ℚ) ^ 2) := by
    rw [h2N, ← hdiv1]
    exact choose_sub_one_sq_pdiv hp hr hM1 hMdvd
  have h2_lin : PDiv p r
      ((((3 * (n * p ^ r) - (q * p ^ r + s)).choose (2 * (n * p ^ r)) : ℕ) : ℚ) -
       (((3 * n * p ^ (r - 1) - 1 - (q * p ^ (r - 1) + s / p)).choose (2 * n * p ^ (r - 1)) : ℕ) : ℚ)) := by
    rw [h2N, ← hdiv2]
    exact choose_right_pdiv hp hr hMdvd
  have h2 : PDiv p r
      ((((3 * (n * p ^ r) - (q * p ^ r + s)).choose (2 * (n * p ^ r)) : ℕ) : ℚ) ^ 2 -
       (((3 * n * p ^ (r - 1) - 1 - (q * p ^ (r - 1) + s / p)).choose (2 * n * p ^ (r - 1)) : ℕ) : ℚ) ^ 2) :=
    PDiv.pow_sub_pow hp (PDiv.natCast p _) (PDiv.natCast p _) h2_lin 2
  unfold G44
  set a1 : ℚ := (((2 * (n * p ^ r) - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2
  set b1 : ℚ := (((2 * n * p ^ (r - 1) - 1).choose (q * p ^ (r - 1) + s / p) : ℕ) : ℚ) ^ 2
  set a2 : ℚ := (((3 * (n * p ^ r) - (q * p ^ r + s)).choose (2 * (n * p ^ r)) : ℕ) : ℚ) ^ 2
  set b2 : ℚ := (((3 * n * p ^ (r - 1) - 1 - (q * p ^ (r - 1) + s / p)).choose (2 * n * p ^ (r - 1)) : ℕ) : ℚ) ^ 2
  have hsplit : a1 * a2 - b1 * b2 = (a1 - b1) * a2 + b1 * (a2 - b2) := by ring
  rw [hsplit]
  exact (h1.mul_zero ((PDiv.natCast p _).pow 2)).add hp (((PDiv.natCast p _).pow 2).zero_mul h2)

private lemma G44_step_pdiv {p n r q d t : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hq : q < n) (hdr : d < r) (ht : t < p ^ (r - d)) :
    PDiv p (r - d) (G44 p n r q d t - G44 p n r q (d + 1) (t / p)) := by
  have he1 : 1 ≤ r - d := by omega
  have hsub_eq : r - d - 1 = r - (d + 1) := by omega
  have hpow : p ^ (r - d) = p * p ^ (r - (d + 1)) := by
    rw [← hsub_eq]; exact pow_eq_mul_pow_sub_one p (r - d) he1
  have h2N : 2 * n * p ^ (r - d) = p * (2 * n * p ^ (r - (d + 1))) := by rw [hpow]; ring
  have hM1 : 1 ≤ 2 * n * p ^ (r - (d + 1)) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hMdvd : p ^ (r - d - 1) ∣ 2 * n * p ^ (r - (d + 1)) := by
    rw [hsub_eq]; exact dvd_mul_left _ _
  have hdiv1 : (q * p ^ (r - d) + t) / p = q * p ^ (r - (d + 1)) + t / p := by
    rw [show q * p ^ (r - d) = p * (q * p ^ (r - (d + 1))) by rw [hpow]; ring, Nat.mul_add_div hp.pos]
  have hdiv2 : (3 * n * p ^ (r - d) - 1 - (q * p ^ (r - d) + t)) / p =
      3 * n * p ^ (r - (d + 1)) - 1 - (q * p ^ (r - (d + 1)) + t / p) := by
    have ht_lt_div : t / p < p ^ (r - (d + 1)) := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; rw [mul_comm, ← hpow]; exact ht
    have hbound : q * p ^ (r - (d + 1)) + t / p + 1 ≤ 3 * n * p ^ (r - (d + 1)) := by
      have h1 : (q + 1) * p ^ (r - (d + 1)) ≤ n * p ^ (r - (d + 1)) := Nat.mul_le_mul_right _ (by omega)
      nlinarith [pow_pos hp.pos (r - (d + 1))]
    have ht_mod : t % p < p := Nat.mod_lt t hp.pos
    have hlt_rem : p - 1 - t % p < p := by have := hp.pos; omega
    have hrew : 3 * n * p ^ (r - d) - 1 - (q * p ^ (r - d) + t) =
        p * (3 * n * p ^ (r - (d + 1)) - 1 - (q * p ^ (r - (d + 1)) + t / p)) + (p - 1 - t % p) := by
      set td := t / p
      set tm := t % p
      have ht_eq : t = p * td + tm := (Nat.div_add_mod t p).symm
      have h3N : 3 * n * p ^ (r - d) = p * (3 * n * p ^ (r - (d + 1))) := by rw [hpow]; ring
      have hqN : q * p ^ (r - d) = p * (q * p ^ (r - (d + 1))) := by rw [hpow]; ring
      have hle_b : q * p ^ (r - (d + 1)) + td ≤ 3 * n * p ^ (r - (d + 1)) - 1 := by dsimp only [td]; omega
      have h1_3 : 1 ≤ 3 * n * p ^ (r - (d + 1)) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
      have h1_p : 1 ≤ p := hp.one_le
      have hle_m : tm ≤ p - 1 := by omega
      have hsum_eq : p * (3 * n * p ^ (r - (d + 1)) - 1 - (q * p ^ (r - (d + 1)) + td)) +
          (p - 1 - tm) + 1 + (q * p ^ (r - d) + t) = 3 * n * p ^ (r - d) := by
        rw [h3N, hqN, ht_eq]
        zify [hle_b, h1_3, h1_p, hle_m]; ring
      omega
    rw [hrew, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt_rem, add_zero]
  unfold G44
  have h1 : PDiv p (r - d)
      ((((2 * n * p ^ (r - d) - 1).choose (q * p ^ (r - d) + t) : ℕ) : ℚ) ^ 2 -
       (((2 * n * p ^ (r - (d + 1)) - 1).choose (q * p ^ (r - (d + 1)) + t / p) : ℕ) : ℚ) ^ 2) := by
    rw [h2N, ← hdiv1]
    exact choose_sub_one_sq_pdiv hp he1 hM1 hMdvd
  have h2_lin : PDiv p (r - d)
      ((((3 * n * p ^ (r - d) - 1 - (q * p ^ (r - d) + t)).choose (2 * n * p ^ (r - d)) : ℕ) : ℚ) -
       (((3 * n * p ^ (r - (d + 1)) - 1 - (q * p ^ (r - (d + 1)) + t / p)).choose
           (2 * n * p ^ (r - (d + 1))) : ℕ) : ℚ)) := by
    rw [h2N, ← hdiv2]
    exact choose_right_pdiv hp he1 hMdvd
  have h2 : PDiv p (r - d)
      ((((3 * n * p ^ (r - d) - 1 - (q * p ^ (r - d) + t)).choose (2 * n * p ^ (r - d)) : ℕ) : ℚ) ^ 2 -
       (((3 * n * p ^ (r - (d + 1)) - 1 - (q * p ^ (r - (d + 1)) + t / p)).choose
           (2 * n * p ^ (r - (d + 1))) : ℕ) : ℚ) ^ 2) :=
    PDiv.pow_sub_pow hp (PDiv.natCast p _) (PDiv.natCast p _) h2_lin 2
  set a1 : ℚ := (((2 * n * p ^ (r - d) - 1).choose (q * p ^ (r - d) + t) : ℕ) : ℚ) ^ 2
  set b1 : ℚ := (((2 * n * p ^ (r - (d + 1)) - 1).choose (q * p ^ (r - (d + 1)) + t / p) : ℕ) : ℚ) ^ 2
  set a2 : ℚ := (((3 * n * p ^ (r - d) - 1 - (q * p ^ (r - d) + t)).choose (2 * n * p ^ (r - d)) : ℕ) : ℚ) ^ 2
  set b2 : ℚ := (((3 * n * p ^ (r - (d + 1)) - 1 - (q * p ^ (r - (d + 1)) + t / p)).choose
      (2 * n * p ^ (r - (d + 1))) : ℕ) : ℚ) ^ 2
  have hsplit : a1 * a2 - b1 * b2 = (a1 - b1) * a2 + b1 * (a2 - b2) := by ring
  rw [hsplit]
  exact (h1.mul_zero ((PDiv.natCast p _).pow 2)).add hp (((PDiv.natCast p _).pow 2).zero_mul h2)

private lemma fiber_inv_sq_pdiv {p n r q d t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hq : q < n) (hd1 : 1 ≤ d) (hdr : d ≤ r) (ht : t < p ^ (r - d)) :
    PDiv p d (∑ s ∈ (USet p 1 r).filter (fun s => s / p ^ d = t),
      (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
  set A := (3 * n - q) * p ^ (r - d) - t
  have hpr : p ^ r = p ^ (r - d) * p ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdr]
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ 3 * n - q := by omega
    have h2 : p ^ (r - d) ≤ (3 * n - q) * p ^ (r - d) := Nat.le_mul_of_pos_left _ h1
    omega
  have hbij : (∑ s ∈ (USet p 1 r).filter (fun s => s / p ^ d = t),
        (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) =
      ∑ s' ∈ USet p 1 d, (((A * p ^ d - s' : ℕ) : ℚ)⁻¹) ^ 2 := by
    refine Finset.sum_bij (fun s _ => s % p ^ d) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, mem_USet, one_mul] at hs ⊢
      refine ⟨Nat.mod_lt s (pow_pos hp.pos d), ?_⟩
      intro hdvd
      have hpd : p ∣ p ^ d := dvd_pow_self p (by omega)
      have hmod : s = p ^ d * (s / p ^ d) + s % p ^ d := (Nat.div_add_mod s (p ^ d)).symm
      exact hs.1.2 (hmod ▸ dvd_add (dvd_mul_of_dvd_left hpd _) hdvd)
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      have h1 := Nat.div_add_mod a (p ^ d)
      have h2 := Nat.div_add_mod b (p ^ d)
      rw [ha.2] at h1; rw [hb.2] at h2; omega
    · intro s' hs'
      have hs'm := mem_USet.mp hs'
      rw [one_mul] at hs'm
      refine ⟨t * p ^ d + s', ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_USet, one_mul]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have : (t + 1) * p ^ d ≤ p ^ (r - d) * p ^ d := Nat.mul_le_mul_right _ (by omega)
          rw [← hpr] at this; linarith
        · intro hdvd
          have hpd : p ∣ t * p ^ d := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
          exact hs'm.2 ((Nat.dvd_add_right hpd).mp hdvd)
        · rw [mul_comm t, Nat.mul_add_div (pow_pos hp.pos d), Nat.div_eq_of_lt hs'm.1, add_zero]
      · rw [mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hs'm.1]
    · intro s hs
      simp only [Finset.mem_filter, mem_USet, one_mul] at hs
      have hs_eq : s = t * p ^ d + s % p ^ d := by
        have := Nat.div_add_mod s (p ^ d); rw [hs.2] at this; linarith
      have harg : 3 * (n * p ^ r) - (q * p ^ r + s) = A * p ^ d - s % p ^ d := by
        set sm := s % p ^ d
        have hs_eq' : s = t * p ^ d + sm := hs_eq
        have h2 : A * p ^ d = (3 * n - q) * p ^ r - t * p ^ d := by
          simp only [A, Nat.sub_mul, mul_assoc, ← hpr]
        have hs_mod_lt : sm < p ^ d := Nat.mod_lt s (pow_pos hp.pos d)
        have hle1 : t * p ^ d ≤ (3 * n - q) * p ^ r := by
          rw [hpr, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (le_trans (le_of_lt ht) (Nat.le_mul_of_pos_left _ (by omega)))
        have hle_s : sm ≤ A * p ^ d :=
          le_trans (le_of_lt hs_mod_lt) (Nat.le_mul_of_pos_left _ hA1)
        have hsum : A * p ^ d - sm + (q * p ^ r + s) = 3 * (n * p ^ r) := by
          rw [hs_eq', h2]
          have hle_s' : sm ≤ (3 * n - q) * p ^ r - t * p ^ d := h2 ▸ hle_s
          zify [hle_s', hle1, show q ≤ 3 * n by omega]
          ring
        omega
      rw [harg]
  rw [hbij]
  exact block_inv_sq_pdiv hp hp5 hd1 hA1

private lemma sum_G44_inv_sq_pdiv {p n r q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hq : q < n) :
    PDiv p r (∑ s ∈ USet p 1 r,
      G44 p n r q 1 (s / p) * (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
  have htelesc : ∀ s ∈ USet p 1 r,
      G44 p n r q 1 (s / p) =
        G44 p n r q r 0 +
          ∑ d ∈ Finset.Ico 1 r,
            (G44 p n r q d (s / p ^ d) - G44 p n r q (d + 1) (s / p ^ (d + 1))) := by
    intro s hs
    have hsm := mem_USet.mp hs
    rw [one_mul] at hsm
    have htel := sum_Ico_telesc (fun d => G44 p n r q d (s / p ^ d)) r hr
    simp only [pow_one, Nat.div_eq_of_lt hsm.1] at htel
    linarith
  have hrew : (∑ s ∈ USet p 1 r,
        G44 p n r q 1 (s / p) * (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) =
      G44 p n r q r 0 * (∑ s ∈ USet p 1 r, (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) +
      ∑ d ∈ Finset.Ico 1 r,
        ∑ s ∈ USet p 1 r,
          (G44 p n r q d (s / p ^ d) - G44 p n r q (d + 1) (s / p ^ (d + 1))) *
            (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2 := by
    calc (∑ s ∈ USet p 1 r,
            G44 p n r q 1 (s / p) * (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2)
        = ∑ s ∈ USet p 1 r,
            (G44 p n r q r 0 * (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2 +
              ∑ d ∈ Finset.Ico 1 r,
                (G44 p n r q d (s / p ^ d) - G44 p n r q (d + 1) (s / p ^ (d + 1))) *
                  (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [htelesc s hs, add_mul, Finset.sum_mul]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  rw [hrew]
  have htop : PDiv p r (G44 p n r q r 0 *
      ∑ s ∈ USet p 1 r, (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
    have hinv : PDiv p r (∑ s ∈ USet p 1 r, (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
      have harg : ∀ s ∈ USet p 1 r,
          3 * (n * p ^ r) - (q * p ^ r + s) = (3 * n - q) * p ^ r - s := by
        intro s hs
        have hsm := mem_USet.mp hs; rw [one_mul] at hsm
        zify [show q * p ^ r + s ≤ 3 * (n * p ^ r) by
            have : (q + 1) * p ^ r ≤ 3 * n * p ^ r := Nat.mul_le_mul_right _ (by omega)
            linarith,
          show s ≤ (3 * n - q) * p ^ r by
            exact le_trans (le_of_lt hsm.1) (Nat.le_mul_of_pos_left _ (by omega)),
          show q ≤ 3 * n by omega]
        ring
      rw [Finset.sum_congr rfl fun s hs => by rw [harg s hs]]
      exact block_inv_sq_pdiv hp hp5 hr (by omega)
    exact (G44_int p n r q r 0).zero_mul hinv
  have hmid : PDiv p r (∑ d ∈ Finset.Ico 1 r,
      ∑ s ∈ USet p 1 r,
        (G44 p n r q d (s / p ^ d) - G44 p n r q (d + 1) (s / p ^ (d + 1))) *
          (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
    apply PDiv.sum hp
    intro d hd
    simp only [Finset.mem_Ico] at hd
    have hfib : (∑ s ∈ USet p 1 r,
          (G44 p n r q d (s / p ^ d) - G44 p n r q (d + 1) (s / p ^ (d + 1))) *
            (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) =
        ∑ t ∈ Finset.range (p ^ (r - d)),
          (G44 p n r q d t - G44 p n r q (d + 1) (t / p)) *
            ∑ s ∈ (USet p 1 r).filter (fun s => s / p ^ d = t),
              (((3 * (n * p ^ r) - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => s / p ^ d) (t := Finset.range (p ^ (r - d)))]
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
        exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos d)).mpr (hpr ▸ hsm.1)
    rw [hfib]
    apply PDiv.sum hp
    intro t ht
    rw [Finset.mem_range] at ht
    have hstep := G44_step_pdiv hp hn hq hd.2 ht
    have hinv := fiber_inv_sq_pdiv hp hp5 hn hq hd.1 (by omega) ht
    have hm := hstep.mul hinv
    rwa [Nat.sub_add_cancel (by omega : d ≤ r)] at hm
  exact htop.add hp hmid

private lemma S_ndiv_pdiv {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    PDiv p (3 * r)
      (∑ k ∈ (Finset.Icc 1 (n * p ^ r)).filter (fun k => ¬ p ∣ k),
        ((term44 (n * p ^ r) k : ℕ) : ℚ)) := by
  set N := n * p ^ r
  have hN1 : 1 ≤ N := Nat.mul_pos hn (pow_pos hp.pos r)
  have hterm_rew : ∀ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ p ∣ k),
      ((term44 N k : ℕ) : ℚ) =
        ((2 * N : ℕ) : ℚ) ^ 2 *
          ((((2 * N - 1).choose (k - 1) : ℕ) : ℚ) ^ 2 *
            (((3 * N - k).choose (2 * N) : ℕ) : ℚ) ^ 2 *
            (((3 * N - k : ℕ) : ℚ)⁻¹) ^ 2) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    unfold term44
    have hrel : ((3 * N - k : ℕ) : ℚ) * (((3 * N - 1 - k).choose (2 * N - 1) : ℕ) : ℚ) =
        ((2 * N : ℕ) : ℚ) * (((3 * N - k).choose (2 * N) : ℕ) : ℚ) := by
      exact_mod_cast choose_3N_sub_one_eq N k hN1 hk.1.2
    have hden0 : ((3 * N - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (((3 * N - 1 - k).choose (2 * N - 1) : ℕ) : ℚ) =
        ((2 * N : ℕ) : ℚ) * (((3 * N - k).choose (2 * N) : ℕ) : ℚ) * ((3 * N - k : ℕ) : ℚ)⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff hden0, mul_comm, hrel]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hdiv]; ring
  rw [Finset.sum_congr rfl hterm_rew, ← Finset.mul_sum]
  have h2N_pdiv : PDiv p (2 * r) (((2 * N : ℕ) : ℚ) ^ 2) := by
    have h1 : PDiv p r ((2 * N : ℕ) : ℚ) := PDiv.natCast_pow_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) 2)
    simpa [two_mul] using h1.pow 2
  have hfilt_eq : (Finset.Icc 1 N).filter (fun k => ¬ p ∣ k) = USet p n r := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet, N]
    constructor
    · intro ⟨⟨_, hle⟩, hnd⟩
      refine ⟨?_, hnd⟩
      by_contra hge
      have hkeq : k = n * p ^ r := by omega
      rw [hkeq] at hnd
      exact hnd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) n)
    · intro ⟨hlt, hnd⟩
      refine ⟨⟨?_, by omega⟩, hnd⟩
      by_contra hk0
      have : k = 0 := by omega
      subst this; exact hnd (dvd_zero p)
  rw [hfilt_eq, sum_USet_split_blocks p n r hr]
  have hsum_pdiv : PDiv p r (∑ q ∈ Finset.range n, ∑ s ∈ USet p 1 r,
      ((((2 * N - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
        (((3 * N - (q * p ^ r + s)).choose (2 * N) : ℕ) : ℚ) ^ 2 *
        (((3 * N - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2)) := by
    apply PDiv.sum hp
    intro q hq
    rw [Finset.mem_range] at hq
    have hdiff : PDiv p r (∑ s ∈ USet p 1 r,
        (((((2 * N - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
          (((3 * N - (q * p ^ r + s)).choose (2 * N) : ℕ) : ℚ) ^ 2 -
          G44 p n r q 1 (s / p)) *
          (((3 * N - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2)) := by
      apply PDiv.sum hp
      intro s hs
      have hsm := mem_USet.mp hs; rw [one_mul] at hsm
      have hnd : ¬ p ∣ (3 * N - (q * p ^ r + s)) := by
        intro hdvd
        have hpr : p ∣ 3 * N := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) n) 3
        have hqp : p ∣ q * p ^ r := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
        have hadd : (3 * N - (q * p ^ r + s)) + (q * p ^ r + s) = 3 * N := by
          refine Nat.sub_add_cancel ?_
          have : (q + 1) * p ^ r ≤ 3 * n * p ^ r := Nat.mul_le_mul_right _ (by omega)
          simp only [N]; linarith
        have hqs : p ∣ q * p ^ r + s := (Nat.dvd_add_right hdvd).mp (hadd.symm ▸ hpr)
        exact hsm.2 ((Nat.dvd_add_right hqp).mp hqs)
      have hinv : PDiv p 0 ((((3 * N - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) :=
        (PDiv.inv_nat_coprime (coprime_of_not_dvd hp hnd)).pow 2
      exact (G44_base_pdiv hp hn hr hq hs).mul_zero hinv
    have hG := sum_G44_inv_sq_pdiv hp hp5 hn hr hq
    have hsplit : (∑ s ∈ USet p 1 r,
          ((((2 * N - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
            (((3 * N - (q * p ^ r + s)).choose (2 * N) : ℕ) : ℚ) ^ 2 *
            (((3 * N - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2)) =
        (∑ s ∈ USet p 1 r,
          (((((2 * N - 1).choose (q * p ^ r + s - 1) : ℕ) : ℚ) ^ 2 *
            (((3 * N - (q * p ^ r + s)).choose (2 * N) : ℕ) : ℚ) ^ 2 -
            G44 p n r q 1 (s / p)) *
            (((3 * N - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2)) +
        (∑ s ∈ USet p 1 r,
          G44 p n r q 1 (s / p) * (((3 * N - (q * p ^ r + s) : ℕ) : ℚ)⁻¹) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    exact hdiff.add hp hG
  have hm := h2N_pdiv.mul hsum_pdiv
  rwa [show 2 * r + r = 3 * r by omega] at hm

-- ============================================================
-- Step 4: Combine S_div and S_ndiv
-- ============================================================

private lemma main_proof {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    OMA.S_oeis_a364244.a (n * p ^ r) ≡ OMA.S_oeis_a364244.a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hN1 : 1 ≤ N := Nat.mul_pos hn (pow_pos hp.pos r)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  have hNpM : N = p * M := by
    simp only [N, M]; rw [pow_eq_mul_pow_sub_one p r hr]; ring
  have hdvd_z : ((p : ℤ) ^ (3 * r)) ∣
      ((OMA.S_oeis_a364244.a N : ℤ) - (OMA.S_oeis_a364244.a M : ℤ)) := by
    apply PDiv.int_dvd_of_pdiv hp
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        a_eq_sum_Icc N hN1, a_eq_sum_Icc M hM1, Nat.cast_sum, Nat.cast_sum]
    have hsplit : Finset.Icc 1 N =
        (Finset.Icc 1 N).filter (fun k => p ∣ k) ∪ (Finset.Icc 1 N).filter (fun k => ¬ p ∣ k) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun k => p ∣ k))
        ((Finset.Icc 1 N).filter (fun k => ¬ p ∣ k)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hdiv_bij : (∑ k ∈ (Finset.Icc 1 N).filter (fun k => p ∣ k), ((term44 N k : ℕ) : ℚ)) =
        ∑ w ∈ Finset.Icc 1 M, ((term44 N (p * w) : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        rcases hk.2 with ⟨w, rfl⟩
        rw [Nat.mul_div_cancel_left w hp.pos]
        rw [hNpM] at hk
        exact ⟨Nat.pos_of_ne_zero fun hw0 => by rw [hw0, mul_zero] at hk; omega,
          Nat.le_of_mul_le_mul_left hk.1.2 hp.pos⟩
      · intro a ha b hb hab; simp only [Finset.mem_filter] at ha hb
        rcases ha.2 with ⟨wa, rfl⟩; rcases hb.2 with ⟨wb, rfl⟩
        rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hab
        rw [hab]
      · intro w hw; simp only [Finset.mem_Icc] at hw
        refine ⟨p * w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], ?_⟩,
          dvd_mul_right p w⟩, Nat.mul_div_cancel_left w hp.pos⟩
        rw [hNpM]; exact Nat.mul_le_mul_left p hw.2
      · intro k hk; simp only [Finset.mem_filter] at hk
        rcases hk.2 with ⟨w, rfl⟩
        rw [Nat.mul_div_cancel_left w hp.pos]
    rw [hdiv_bij, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine PDiv.add hp ?_ (S_ndiv_pdiv hp hp5 hn hr)
    apply PDiv.sum hp
    intro w hw
    rw [Finset.mem_Icc] at hw
    exact S_div_term_pdiv hp hp5 hn hr hw.1 hw.2
  rw [← Int.natCast_modEq_iff]
  exact Int.modEq_iff_dvd.mpr (by
    rw [Nat.cast_pow]
    simpa [neg_sub] using hdvd_z.neg_right)

end OeisA364244Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364244.main :=
  fun _ _ _ hp hp5 hn hr => OeisA364244Proof.main_proof hp hp5 hn hr
