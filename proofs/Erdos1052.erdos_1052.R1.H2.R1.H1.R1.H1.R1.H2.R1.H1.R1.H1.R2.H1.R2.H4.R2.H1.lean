import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R2

/-!
Direct exhaustive proof of R2.H1.R2.H4.R2.H1:
The 2^96 lower window implies the 2^66 lower window (since 2^66 < 2^96).
With window (4096, 6561) at horizon 2^66 and ternary shift budget <= 7,
SharpCheck (s = 12, target 3^8 / 2^12, budget v = 9, bits = 66) refutes every support
avoiding the two frontier states {11, 19, 31} and {11, 19, 23, 31} (71,533 nodes total).
At both frontier states, 11, 19, 31 belong to T, and 5 | 19 + 1 forces 5 in T,
contradicting ¬ ({5, 11, 19, 31} ⊆ T).
-/

section -- TernaryData

/-
Section: Shared interface: H1 of the Erdős 1052 reduction PR 45425 (terminal factor `9^k`)

Step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1`.
`TernaryStructure.H1_of_finite` reduces the exact `H1` to `Finite k B` for `k = 1, 2, 3, 4`
(one `B` per `k`, chosen by the search half).

This file imports only Mathlib, so the finite search can be built and checked without the
reduction chain.

`X` is the set `T` of the balance `(2^p+1) ∏_T (r+1) = 2^(p-3k) 9^k ∏_T r` with `p > B`.
`Data k B X` records what the balance gives:
* the support is closed and simple: every prime `t ≠ 2, 3` of an `r+1` is in `X`, once,
  and divides exactly one `r+1` (`closed`, `unique`);
* ternary budget: `∑_X v₃(r+1) ≤ 2k-1`, since `3 ∣ 2^p+1` (`budget`);
* reserved prime: a prime `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3` lies in `X` with `r₀ > p > B`, so the
  primes `≤ B` spend at most `2k-2` units (`cap`);
* weight window: `W/(1+1/B) < weight X < W` with `W = (9/8)^k` (`window`, written without division
  so that `B = 0` is harmless).

`Gap k X` is the coarse Graham envelope that the structural half proves for every `Data` set
(`TernaryStructure.gap`): if every prime of `X \ K` exceeds `N`, then
`weight X ≤ weight K · ((N+2)/N)^card(tops K) · ((N+2)/(N-2))^(2k - spent K)`.
-/

open scoped BigOperators

namespace TernarySupport

/-- The six primes removed by the parent reduction. -/
def excluded : Finset ℕ := {7, 17, 67, 83, 331, 661}

/-- The weight target `W = (9/8)^k`. -/
def target (k : ℕ) : ℚ := (9/8 : ℚ)^k

/-- Same body as `SparseCard.weight`. -/
def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (1 + 1/(r:ℚ))

/-- Same body as `SparseCard.tops`: elements of `K` that divide no `r+1` with `r ∈ K`. -/
def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ r ∈ K, ¬ t ∣ r+1)

/-- Ternary units spent by the shifts of `K`. -/
def spent (K : Finset ℕ) : ℕ := ∑ r ∈ K, (r+1).factorization 3

structure Data (k B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ 2*k - 1
  cap : spent (X.filter (· ≤ B)) ≤ 2*k - 2
  window : (B:ℚ) * target k < ((B:ℚ)+1) * weight X ∧ weight X < target k

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun r _ => by positivity)
    (fun r _ _ => le_add_of_nonneg_right (by positivity))

theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

/-- The least unseen prime `r` of `X` (above the known part `K`) has `r+1 = 2^h 3^j ∏ U` with
`h ≥ 1`, `j = v₃(r+1)` and `U` a set of tops of `K`. -/
theorem Data.least_shift {k B r : ℕ} {X K : Finset ℕ} (c : Data k B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

end TernarySupport

end

section -- TernaryStructure

/-
Section: Structural half of H1 for the Erdős 1052 reduction PR 45425

`H1_of_finite : (∀ k ∈ [1,4], ∃ B, TernarySupport.Finite k B) → H1` for the exact
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1`.

* `extract`: a solution `(p, k, T)` of the balance with `B < p` gives `Data k B T`. Closure,
  uniqueness and simplicity come from the merged `facts` (applied to the balance with `2^(3k+1)`
  moved to the left). The ternary count is `v₃(2^p+1) + spent T = 2k`. The reserved prime is a prime
  `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3` (merged `exists_quot_mod`, `exists_prime_mod3`); the order of `2`
  modulo `r₀` is a multiple of `p`, so `r₀ > p > B`. The window is
  `(2^p+1) · weight T = (9/8)^k · 2^p` with `B < 2^p`.
* `gap`: `Gap` from Graham's path bound (`partial_weight_of_leaf_bound`, verbatim from the merged
  proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1`, credit @i-kacba) with attachment points
  `tops K`, and `budget_leaf_bound`: leaves `2^h 3^j - 1` above `N` with `∑ j ≤ m` give at most one
  doubling chain per exponent, at most `m+1` exponents, so `((N+2)/(N-2))^(m+1)`.
-/

open scoped BigOperators

namespace TernaryStructure

open TernarySupport

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

abbrev IsLeaf (p : ℕ) : Prop :=
  2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ ({3} : Finset ℕ)

/-- Canonical leaf form `p+1 = 2^v₂(p+1) 3^v₃(p+1)` (after `FixedLeaf.leaf_form` with `q = 3`). -/
theorem leaf_form {p : ℕ} (hp : IsLeaf p) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  have hm : p+1 ≠ 0 := by omega
  set c := ordCompl[2] (p+1) with hc
  have he : 2^(p+1).factorization 2 * c = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he; omega
  have hcq : c = 3 ^ c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hc0
    intro d hd hdc
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hm hdc
    exact Finset.mem_singleton.mp (hp.2 d hd hd2 (hdc.trans (Dvd.intro_left _ he)))
  obtain ⟨n, hn⟩ : ∃ n, c = 3^n := ⟨_, hcq⟩
  have h3 : (p+1).factorization 3 = n := by
    rw [← he, hn, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  rw [h3, ← hn, he]

/-- Equal ternary exponent and `p < p'` force `2p+1 ≤ p'` (the shifts double). -/
theorem fiber_double {p p' : ℕ} (hp : IsLeaf p) (hp' : IsLeaf p')
    (hv : (p+1).factorization 3 = (p'+1).factorization 3) (hlt : p < p') : 2*p+1 ≤ p' := by
  have e := leaf_form hp
  have e' := leaf_form hp'
  rw [hv] at e
  set Q := 3 ^ (p'+1).factorization 3
  set h := (p+1).factorization 2
  set h' := (p'+1).factorization 2
  have hQ : 0 < Q := pow_pos (by norm_num) _
  have hhh : h < h' := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hge)
    omega
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hhh)
  have h3 : 2*(p+1) ≤ p'+1 := by
    calc 2*(p+1) = 2^(h+1) * Q := by rw [e, pow_succ]; ring
      _ ≤ 2^h' * Q := h2
      _ = p'+1 := e'.symm
  omega

end Graham
end TernaryStructure
end

section -- BalanceProfile

/- Finite reduction for a general balance with terminal exponents `s` and `v`.
The seven-threes branch of 45425 uses `(s,v)=(11,7)`. -/

open scoped BigOperators

namespace BalanceProfile

open TernarySupport (weight tops spent excluded)
open TernaryStructure (IsLeaf)

def target (s v : ℕ) : ℚ := (3:ℚ)^(v - 1) / 2^s

structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  cap : spent (X.filter (· ≤ B)) ≤ v - 2
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

theorem Data.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Data s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := TernarySupport.two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

end BalanceProfile
end

section -- TernarySearchData

/-
Section: Least-step interface for the ternary balances of PR 45425 H1

The balance is `(2^p+1) ∏_T (r+1) = 2^(p-s) 3^v ∏_T r`, with `p > 2^bits`, `s = 3k`, `v = 2k`.
`X = T` is the squarefree support. `Steps s v bits X` and `Gap s v bits X` are everything that
`TernarySound.refute` uses about it.

* `Steps.least`: for `K = X ∩ [1, p)` with `p < 2^bits` the least unseen prime, `p + 1` is
  `2^j 3^w ∏ U` with `j ≥ 1`, `U ⊆ tops K` and `spent K + w + 2 ≤ v`. The `+ 2` covers the unit
  of `2^p + 1` and the unit of `r₀ + 1`, where `r₀ ≡ 2 (mod 3)` divides `2^p + 1` and
  `r₀ > 2^bits`.
* `Gap`: Graham's path estimate. If every prime of `X \ K` exceeds `N`, then
  `weight X ≤ weight K · ((N+2)/N)^|tops K| · ((N+2)/(N-2))^(v - spent K)`, which counts one
  leaf fibre `2^i 3^j` for `j = 0` and one for each remaining ternary unit. Combined with
  `weight X = 3^v / (2^s (1 + 2^-p))` and `p > bits`, this gives the strict inequality below.

`Data` collects the raw facts of the balance. `Data.steps` derives `Steps` from them.
-/

namespace TernaryData

/-- The six primes that the reduction removes from `T`. -/
def excl : Finset ℕ := {7, 17, 67, 83, 331, 661}

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

/-- The primes of `K` that divide no shift `r + 1` with `r ∈ K`. -/
def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

/-- The ternary budget spent by the shifts of `K`. -/
def spent (K : Finset ℕ) : ℕ := ∑ p ∈ K, (p+1).factorization 3

structure Steps (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  upper : 2^s * weight X < 3^(v - 1)
  least : ∀ K ⊆ X, ∀ p ∈ X \ K, (∀ t ∈ K, t < p) → (∀ t ∈ X \ K, p ≤ t) → p < 2^bits →
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 2 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t

end TernaryData
end

section -- TernaryCheck

/-
Section: Kernel-evaluable least-unseen search for the ternary balances of PR 45425 H1 (core Lean only)

The balance is `(2^p+1) ∏_T (r+1) = 2^(p-s) 3^v ∏_T r` with `p > 2^bits`; H1 has `s = 3k`,
`v = 2k`. It transcribes `../e1052_new_leaf_scan/least_budget.py`, which `replay.py` replays
exactly in Lean order.

A node `(num, den, tops, H, sp)` stands for `K = T ∩ [1, H]`: `num/den` is the weight of `K`,
`tops` lists the primes of `K` that divide no shift `r + 1` of `K`, and `sp` is at most the
3-adic budget `∑_K v₃(r+1)` spent by `K`.

The least unseen `p` lies in `(D, N]`. Its shift is `p + 1 = 2^j 3^e ∏ U` with `j ≥ 1`,
`U ⊆ tops` and `e ≤ v - 2 - sp`. Every such `p` that passes `keep` is a candidate. A candidate
is cut when the envelope already fails at `p - 1`, which is `least_budget.py`'s `break`.
Otherwise the search recurses on `(num (p+1), den p, p :: tops \ U, p, sp + e)`.
-/

namespace TernaryCheck

/-- `b^e % m` by base-256 digits of `e`, most significant first. Each step is one
kernel-accelerated `Nat.pow` of a residue, so a 40-bit exponent takes 5 steps rather than 40. -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    cond (Nat.beq e 0) (1 % m) (powModAux f b (e / 256) m ^ 256 * b ^ (e % 256) % m)

def powMod (b e m : Nat) : Nat := powModAux (e + 1) b e m

/-- The six primes that the reduction removes from `T`. -/
def excl : List Nat := [7, 17, 67, 83, 331, 661]

/-- Fermat test to base `b`, vacuous at `r = b`. Every prime `r` passes it when `b` is prime. -/
def fermat (b r : Nat) : Bool := Nat.beq r b || Nat.beq (powMod b (r - 1) r) 1

/-- A superset of the admissible primes: above 3, not excluded, Fermat to bases 2, 3, 5, 7. -/
def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 661 r || !excl.contains r) &&
    fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r

/-- `num/den · ((N+2)/N)^T · ((N+2)/(N-2))^f < 3^v / (2^s (1 + 2^-bits))`, cross-multiplied,
with `4 ≤ N`. -/
def upperLt (s v bits num den T f N : Nat) : Bool :=
  Nat.ble 4 N &&
    Nat.blt (num * (N + 2) ^ T * (N + 2) ^ f * 2 ^ s * (2 ^ bits + 1))
      (3 ^ v * 2 ^ bits * den * N ^ T * (N - 2) ^ f)

/-- A candidate: the prime, its used tops, its exponent of 3. -/
abbrev Cand := Nat × List Nat × Nat

/-- Candidates `w - 1` for `w = 2^i * w0` and `D + 1 < w ≤ N + 1`. -/
def emitW (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc) <|
    emitW D N g e f (2 * w) (cond (keep (w - 1)) ((w - 1, g, e) :: acc) acc)

/-- The largest `w * 2^a ≤ D + 1` (or `w` itself): skips the multiples of `w` below the window
in one kernel-accelerated `Nat.log2`. -/
def jump (D w : Nat) : Nat := w * 2 ^ Nat.log2 ((D + 1) / w)

/-- Odd parts `m, 3m, 9m, …`, with 3-exponents `e, e+1, …`. At most `f` of them, each with
`2m ≤ N + 1`. -/
def emitV (D N : Nat) (g : List Nat) : Nat → Nat → Nat → List Cand → List Cand
  | 0, _, _, acc => acc
  | f+1, e, m, acc =>
    cond (Nat.blt (N + 1) (2 * m)) acc
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (jump D (2 * m)) acc))

/-- Nonempty sublists of the tops, with odd part `m` times their product. -/
def subsets (D N b : Nat) : List Nat → Nat → List Nat → List Cand → List Cand
  | [], _, _, acc => acc
  | t :: rest, m, g, acc =>
    subsets D N b rest m g <|
      cond (Nat.blt (N + 1) (2 * (m * t))) acc
        (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))

/-- All candidates in `(D, N]` that use at most `b` powers of 3, that is `e < b`. -/
def successors (tops : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b tops 1 [] (emitV D N [] b 0 1 [])

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

/-- The first doubling `N = D·2^i` with the envelope below the floor, and `N < 2^bits`. -/
def findN (s v bits num den T f : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, N =>
    cond (upperLt s v bits num den T f N) (cond (Nat.blt N (2 ^ bits)) (some N) none)
      (findN s v bits num den T f k (2 * N))

/-- Each candidate is either cut by the envelope at `p - 1` or its child closes. -/
def all (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Bool) (num den sp : Nat)
    (tops : List Nat) : List Cand → Bool
  | [] => true
  | (p, g, e) :: rest =>
    (cut (p - 1) || rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e)) &&
      all cut rec num den sp tops rest

/-- A node `(num, den, tops, H, sp)`. -/
abbrev State := Nat × Nat × List Nat × Nat × Nat

/-- States refuted separately (each by its own kernel check). Use `[]` for a self-contained run. -/
abbrev Frontier := List State

def closed (s v bits : Nat) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) true <|
    cond (Nat.ble (3 ^ v * den) (num * 2 ^ s)) true <|
    cond (Nat.ble (3 ^ v * 2 ^ bits * den) (num * 2 ^ s * (2 ^ bits + 1))) false <|
    let D := Nat.max H (num * 2 ^ s / (3 ^ v * den - num * 2 ^ s))
    match findN s v bits num den tops.length (v - sp) 128 D with
    | none => false
    | some N =>
      all (upperLt s v bits num den tops.length (v - sp)) (closed s v bits fr f) num den sp tops
        (successors tops D N (v - 1 - sp))

end TernaryCheck

end

section -- TernarySound

/-
Section: Soundness of the ternary kernel certificate

`TernaryCheck.closed s v bits fr f num den tops H sp = true`, for a state satisfying `Inv`,
refutes every `X` with `TernaryData.Steps s v bits X` and `TernaryData.Gap s v bits X`.
Every state of the frontier `fr` must be refuted separately; `fr = []` gives a self-contained check.
The proof follows `../e1052_fixed_cert/FixedSound.lean`.
-/

namespace TernaryCheck

/- ## Boolean comparisons -/

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

/- ## Modular exponentiation and the prime filter -/

theorem powModAux_eq {b m : ℕ} : ∀ f e, e < f → powModAux f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    rw [powModAux]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [beq_false (by omega), cond_false, ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powMod_eq {b e m : ℕ} : powMod b e m = b ^ e % m :=
  powModAux_eq (e + 1) e (by omega)

/-- Every prime passes the Fermat test to a prime base. -/
theorem fermat_ok {b r : ℕ} (hb : b.Prime) (hr : r.Prime) : fermat b r = true := by
  unfold fermat
  by_cases h : r = b
  · subst h; simp
  · have hcop : Nat.Coprime b r := (Nat.coprime_primes hb hr).mpr (Ne.symm h)
    have hf := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at hf
    unfold Nat.ModEq at hf
    rw [powMod_eq, hf, Nat.mod_eq_of_lt hr.one_lt]
    simp

theorem keep_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r) (hx : r ∉ TernaryData.excl) :
    keep r = true := by
  have hex : (Nat.blt 661 r || !excl.contains r) = true := by
    by_cases hb : 661 < r
    · rw [blt_iff.mpr hb]; rfl
    · simp only [TernaryData.excl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
      simp [excl, a1, a2, a3, a4, a5, a6]
  unfold keep
  rw [blt_iff.mpr h3, hex, fermat_ok Nat.prime_two hr, fermat_ok Nat.prime_three hr,
    fermat_ok Nat.prime_five hr, fermat_ok (by norm_num : Nat.Prime 7) hr]
  rfl

/- ## Completeness of the candidate enumeration -/

theorem emitW_acc {D N : ℕ} {g : List ℕ} {e : ℕ} {x : Cand} :
    ∀ f w acc, x ∈ acc → x ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [emitW] using h
  | succ f ih =>
    intro w acc h
    rw [emitW]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases keep (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem emitW_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g, e) ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [emitW]
    rw [blt_false (by omega), cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      rw [ble_false (by omega), cond_false]
      exact emitW_acc _ _ _ (by simp [hk])
    · have e2 : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e2] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem emitV_acc {D N : ℕ} {g : List ℕ} {x : Cand} :
    ∀ f e m acc, x ∈ acc → x ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc h; simpa [emitV] using h
  | succ f ih =>
    intro e m acc h
    rw [emitV]
    cases Nat.blt (N + 1) (2 * m) <;> simp only [cond_true, cond_false]
    · exact ih _ _ _ (emitW_acc _ _ _ h)
    · exact h

theorem jump_spec (D w : ℕ) : ∃ a, jump D w = 2 ^ a * w ∧ (a = 0 ∨ 2 ^ a * w ≤ D + 1) := by
  refine ⟨Nat.log2 ((D + 1) / w), by rw [jump, mul_comm], ?_⟩
  by_cases h : (D + 1) / w = 0
  · left; rw [h]; rfl
  · right
    calc 2 ^ Nat.log2 ((D + 1) / w) * w ≤ (D + 1) / w * w :=
          Nat.mul_le_mul_right _ (Nat.log2_self_le h)
      _ ≤ D + 1 := Nat.div_mul_le_self _ _

/-- Starting the doubling at `jump D w` misses no multiple `2^i w` above `D + 1`. -/
theorem emitJ_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ w acc, 1 ≤ w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true →
      (2 ^ i * w - 1, g, e) ∈ emitW D N g e (N + 2) (jump D w) acc := by
  intro w acc hw i hlo hhi hk
  obtain ⟨a, hj, ha⟩ := jump_spec D w
  rw [hj]
  have hai : a ≤ i := by
    rcases ha with rfl | ha
    · exact Nat.zero_le _
    · by_contra hlt
      push Not at hlt
      have : 2 ^ i * w ≤ 2 ^ a * w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt.le)
      omega
  have e2 : 2 ^ i * w = 2 ^ (i - a) * (2 ^ a * w) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
  rw [e2] at hlo hhi hk ⊢
  have hpos : 1 ≤ 2 ^ a * w := Nat.mul_pos (by positivity) hw
  exact emitW_mem _ _ _ hpos (by omega) (i - a) hlo hhi hk

theorem emitV_mem {D N : ℕ} {g : List ℕ} :
    ∀ f e m acc, 1 ≤ m → ∀ k i, k < f → D + 1 < 2 ^ i * (2 * (3 ^ k * m)) →
      2 ^ i * (2 * (3 ^ k * m)) ≤ N + 1 → keep (2 ^ i * (2 * (3 ^ k * m)) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * m)) - 1, g, e + k) ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc _ k i hk; omega
  | succ f ih =>
    intro e m acc hm k i hk hlo hhi hkp
    rw [emitV]
    have h2m : 2 * m ≤ N + 1 := by
      have a : m ≤ 3 ^ k * m := Nat.le_mul_of_pos_left m (by positivity)
      have b : 2 * (3 ^ k * m) ≤ 2 ^ i * (2 * (3 ^ k * m)) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [blt_false (by omega), cond_false]
    rcases k with _ | k
    · simp only [pow_zero, one_mul, Nat.add_zero] at hlo hhi hkp ⊢
      exact emitV_acc _ _ _ _ (emitJ_mem _ _ (by omega) i hlo hhi hkp)
    · have e3 : 3 ^ (k + 1) * m = 3 ^ k * (3 * m) := by ring
      rw [e3] at hlo hhi hkp ⊢
      rw [show e + (k + 1) = (e + 1) + k by omega]
      exact ih _ _ _ (by omega) k i (by omega) hlo hhi hkp

theorem subsets_acc {D N b : ℕ} {x : Cand} :
    ∀ (ts : List ℕ) m g acc, x ∈ acc → x ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc h; simpa [subsets] using h
  | cons t rest ih =>
    intro m g acc h
    rw [subsets]
    apply ih
    cases Nat.blt (N + 1) (2 * (m * t))
    · exact ih _ _ _ (emitV_acc _ _ _ _ h)
    · exact h

theorem subsets_mem {D N b : ℕ} :
    ∀ (ts : List ℕ) m g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ m →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ k i, k < b →
      D + 1 < 2 ^ i * (2 * (3 ^ k * (m * s.prod))) →
      2 ^ i * (2 * (3 ^ k * (m * s.prod))) ≤ N + 1 →
      keep (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1, s.reverse ++ g, k) ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro m g acc hpos hm s hs hne k i hk hlo hhi hkp
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [subsets]
    cases hs with
    | cons _ hs' => exact ih _ _ _ hpos' hm s hs' hne k i hk hlo hhi hkp
    | cons_cons _ hs' =>
      rename_i s'
      apply subsets_acc
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hp : m * (t :: s').prod = m * t * s'.prod := by rw [List.prod_cons]; ring
      rw [hp] at hlo hhi hkp
      have hbig : 2 * (m * t) ≤ N + 1 := by
        have a : m * t ≤ m * t * s'.prod := Nat.le_mul_of_pos_right _ hprod
        have b : m * t * s'.prod ≤ 3 ^ k * (m * t * s'.prod) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have c : 2 * (3 ^ k * (m * t * s'.prod)) ≤ 2 ^ i * (2 * (3 ^ k * (m * t * s'.prod))) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [blt_false (by omega), cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hmt : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hkp ⊢
        have := emitV_mem (D := D) (N := N) (g := t :: g) b 0 (m * t) acc hmt k i hk hlo hhi hkp
        rw [Nat.zero_add] at this
        exact subsets_acc _ _ _ _ this
      · exact ih (m * t) (t :: g) _ hpos' hmt (a :: s'') hs' (by simp) k i hk hlo hhi hkp

theorem successors_mem {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t)
    {D N b p j w : ℕ} {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j)
    (hp : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) (hlo : D < p) (hhi : p ≤ N) (hw : w < b)
    (hk : keep p = true) :
    ∃ g : List ℕ, (p, g, w) ∈ successors ts D N b ∧ ∀ t, t ∈ g ↔ t ∈ U := by
  classical
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw' : p + 1 = 2 ^ i * (2 * (3 ^ w * (1 * s.prod))) := by rw [hp, hprod]; ring
  have hk' : keep (2 ^ i * (2 * (3 ^ w * (1 * s.prod))) - 1) = true := by rw [← hw']; simpa using hk
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply subsets_acc
      rw [hne, List.prod_nil, mul_one] at hw' hk'
      have := emitV_mem (D := D) (N := N) (g := []) b 0 1 [] le_rfl w i hw
        (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rwa [Nat.zero_add, ← hw', Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := subsets_mem (D := D) (N := N) (b := b) ts 1 [] (emitV D N [] b 0 1 []) hpos le_rfl
        s hs hne w i hw (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rw [← hw', Nat.add_sub_cancel] at this
      exact this
    · intro t; simp [hsU]

end TernaryCheck

namespace TernarySound
open TernaryCheck TernaryData

/-- The known part of a node: all primes of `X` up to `H`. -/
def Kset (X : Finset ℕ) (H : ℕ) : Finset ℕ := X.filter (· ≤ H)

/-- Node invariant. -/
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (Kset X H) ∧ ts.Nodup ∧
    (∀ t, t ∈ ts ↔ t ∈ tops (Kset X H)) ∧ sp ≤ spent (Kset X H)

theorem weight_insert {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K := by
  unfold weight; rw [Finset.prod_insert hp]

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

theorem tops_insert {s v bits : ℕ} {X K U : Finset ℕ} (c : Steps s v bits X) (hKX : K ⊆ X)
    {p j w : ℕ} (hpX : p ∈ X) (hpK : p ∉ K) (hlt : ∀ t ∈ K, t < p) (hU : U ⊆ tops K)
    (hshift : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) :
    tops (insert p K) = insert p ((tops K).filter (· ∉ U)) := by
  have hpo := c.prime p hpX
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun r hr => hno r (Or.inr hr)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      rintro r (hr | hr) hdvd
      · subst hr
        have := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
        exact hpo.1.one_lt.ne' (Nat.dvd_one.mp this)
      · have hro := c.prime r (hKX hr)
        have hrp := hlt r hr
        obtain ⟨a, ha⟩ := hro.1.odd_of_ne_two (by omega)
        obtain ⟨b, hb⟩ := hpo.1.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      have hto := c.prime t (hKX htK)
      rintro r (hr | hr) hdvd
      · subst hr
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h23 | hU'
        · rcases (Nat.Prime.dvd_mul hto.1).mp h23 with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2)
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_three).mp (hto.1.dvd_of_dvd_pow h3)
            omega
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (c.prime u (hKX huK)).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno r hr hdvd

end TernarySound
end

section -- TernaryPaths

/-
Section: Sharp path machinery for the finite search (H1 of PR 45425)

Everything here is a theorem about a `Support X` set (`c.support` for `c : TernarySupport.Data k B X`;
the general `(s,v)` profile data give it by `⟨c.prime, c.closed, c.unique⟩`), so a search certificate can
prove `Finite` (`fun X c _ => …`) with these lemmas and `TernaryStructure.H1_of_finite` stays the
entry point. The coarse interface (`Data`, `Gap`, `Finite`, `H1_of_finite`) is unchanged.

* **Largest child.** `bigChild p` is the largest odd prime factor `≠ 3` of `p+1` (`0` for a leaf
  `p+1 = 2^a 3^b`). Every descent of the path decomposition uses it.
* **Sharp chain mass.** `mass X r = 1 - 1/W(r)`, `W(r)` the product of `1 + 1/s` over the chain
  `r, parent r, parent (parent r), …` in `X` (the parent of `r` is the unique `y ∈ X` with
  `bigChild y = r`). It satisfies `mass r = (1 + r·mass y)/(r+1)` for the parent `y`
  (`mass_parent`), `mass r = 1/(r+1)` without parent (`mass_root`), `mass r ≤ 2/(r+1)`
  (`mass_le_two`, Graham) and the certificate step `mass_le_of_parents`. `parent_shape` gives the
  parent as `y + 1 = 2·r·m` with every odd non-3 prime of `m` in `X` and below `r`, and
  `v₃(y+1) = v₃(m)`.
* **Sharp envelope at an exact prefix `K = X.filter (· ≤ n)`.** The merged `path_bound` with
  `β = 1/(1 - mass)` gives `weight X ≤ weight K · ∏_{q ∈ bottoms X n} 1/(1 - mass q)`
  (`sharp_envelope`). Additive forms: `sharp_additive` (one sum) and `sharp_split` (attachments and
  leaves separately).
* **Bottoms.** A chain bottom `q > n` is a leaf (`bottom_leaf`) or attaches to the prefix
  (`bottom_attach`): all odd non-3 prime factors of `q+1` are open tops of `K`, the largest is
  `bigChild q`, and `q ↦ bigChild q` is injective (`bigChild_inj`), so attachments are classified by
  their largest open top (`attach_sum_le`).
* **Large leaves.** Leaves above `N` with ternary exponents summing to `≤ m` have total mass
  `≤ 4(m+1)/(N+2)` (`leaf_mass_le`).
-/

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

/-- The structural part of a balance support that the path machinery uses. Both
`TernarySupport.Data` (`Data.support`) and the general `(s,v)` profile data provide it. -/
structure Support (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u

theorem _root_.TernarySupport.Data.support {k B : ℕ} {X : Finset ℕ} (c : Data k B X) :
    Support X :=
  ⟨c.prime, c.closed, c.unique⟩

/- The largest odd non-3 child. -/

/-- Odd prime factors of `n` other than `3`. -/
def odd3 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun t => t ≠ 2 ∧ t ≠ 3)

theorem mem_odd3 {n t : ℕ} : t ∈ odd3 n ↔ t.Prime ∧ t ∣ n ∧ n ≠ 0 ∧ t ≠ 2 ∧ t ≠ 3 := by
  simp [odd3, Nat.mem_primeFactors, and_assoc]

/-- The largest odd prime factor `≠ 3` of `p+1`, or `0` if there is none. -/
def bigChild (p : ℕ) : ℕ := (odd3 (p+1)).sup id

theorem le_bigChild {p t : ℕ} (ht : t ∈ odd3 (p+1)) : t ≤ bigChild p :=
  Finset.le_sup (f := id) ht

theorem bigChild_mem {p : ℕ} (h : bigChild p ≠ 0) : bigChild p ∈ odd3 (p+1) := by
  have hne : (odd3 (p+1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h (by simp [bigChild, he])
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [bigChild, he]
  exact ht

theorem odd3_eq_empty {p : ℕ} (h : bigChild p = 0) : odd3 (p+1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have h1 := le_bigChild ht
  have h2 := (mem_odd3.mp ht).1.two_le
  omega

/-- `n = 2^v₂(n) · 3^v₃(n) · ∏_{t ∈ odd3 n} t^v_t(n)`. -/
theorem shift_split {n : ℕ} (hn : n ≠ 0) :
    n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ odd3 n, t^n.factorization t := by
  classical
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun t => t ≠ 2 ∧ t ≠ 3)] at hself
  have hsmall : (∏ t ∈ n.primeFactors.filter (fun t => ¬ (t ≠ 2 ∧ t ≠ 3)), t^n.factorization t) =
      ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t := by
    apply Finset.prod_subset
    · intro t ht
      have := (Finset.mem_filter.mp ht).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro t ht hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have hprime : t.Prime := by rcases ht with rfl | rfl <;> norm_num
      have hnd : ¬ t ∣ n := fun hd => hnot (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn⟩, by omega⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  have hpair : ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t =
      2^n.factorization 2 * 3^n.factorization 3 := by
    rw [Finset.prod_pair (by decide)]
  rw [hsmall, hpair] at hself
  change (∏ t ∈ odd3 n, t^n.factorization t) * (2^n.factorization 2 * 3^n.factorization 3) = n
    at hself
  rw [mul_comm] at hself
  exact hself.symm

section Support

variable {X : Finset ℕ}

/-- The shift of a support prime: `q+1 = 2^v₂ · 3^v₃ · ∏ (odd non-3 primes of q+1)`. -/
theorem shift_eq (c : Support X) {q : ℕ} (hq : q ∈ X) :
    q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  have h := shift_split (n := q+1) (by omega)
  have hprod : (∏ t ∈ odd3 (q+1), t^(q+1).factorization t) = ∏ t ∈ odd3 (q+1), t := by
    refine Finset.prod_congr rfl (fun t ht => ?_)
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hsq := (c.closed q hq t htp ht2 ht3 htd).2
    have hpos := htp.factorization_pos_of_dvd (by omega) htd
    have hlt : ¬ 2 ≤ (q+1).factorization t := fun h2 =>
      hsq (by simpa only [pow_two] using (htp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
    rw [show (q+1).factorization t = 1 by omega, pow_one]
  rw [hprod] at h
  exact h

/-- The largest child of a support prime is a support prime and at most half of the shift. -/
theorem bigChild_closed (c : Support X) {q : ℕ} (hq : q ∈ X) (h : bigChild q ≠ 0) :
    bigChild q ∈ X ∧ 2 * bigChild q ≤ q+1 := by
  obtain ⟨hp, hd, -, h2, h3⟩ := mem_odd3.mp (bigChild_mem h)
  exact ⟨(c.closed q hq _ hp h2 h3 hd).1,
    two_mul_le_succ hp h2 (c.prime q hq).1 (by have := (c.prime q hq).2; omega) hd⟩

/-- A support prime is the largest child of at most one support prime. -/
theorem bigChild_inj (c : Support X) {q q' : ℕ} (hq : q ∈ X) (hq' : q' ∈ X)
    (h0 : bigChild q ≠ 0) (he : bigChild q = bigChild q') : q = q' := by
  have hd := (mem_odd3.mp (bigChild_mem h0)).2.1
  have hd' : bigChild q ∣ q'+1 := by
    rw [he]; exact (mem_odd3.mp (bigChild_mem (he ▸ h0))).2.1
  exact c.unique _ (bigChild_closed c hq h0).1 q hq q' hq' hd hd'

/-- The parent `y` of `r = bigChild y`: `y+1 = 2·r·m`, `v₃(y+1) = v₃(m)`, and every odd non-3 prime
of `m` lies in `X` below `r`. -/
theorem parent_shape (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    ∃ m : ℕ, y+1 = 2 * bigChild y * m ∧ (y+1).factorization 3 = m.factorization 3 ∧
      ∀ t ∈ odd3 m, t ∈ X ∧ t < bigChild y := by
  set r := bigChild y with hr
  obtain ⟨hrp, hrd, -, hr2, hr3⟩ := mem_odd3.mp (bigChild_mem h0)
  have hyo := c.prime y hy
  have h2 : 2 ∣ y+1 := even_iff_two_dvd.mp ((hyo.1.odd_of_ne_two (by omega)).add_one)
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hrd
  have hm0 : m ≠ 0 := by rintro rfl; omega
  refine ⟨m, hm, ?_, ?_⟩
  · rw [hm, Nat.factorization_mul (by positivity) hm0, Nat.factorization_mul (by norm_num) hrp.ne_zero,
      Nat.prime_two.factorization, hrp.factorization]
    simp [Ne.symm hr3]
  · intro t ht
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hty : t ∣ y+1 := htd.trans ⟨2 * r, by rw [hm]; ring⟩
    have htX := c.closed y hy t htp ht2 ht3 hty
    have hle : t ≤ r := le_bigChild (mem_odd3.mpr ⟨htp, hty, by omega, ht2, ht3⟩)
    refine ⟨htX.1, lt_of_le_of_ne hle (fun htr => htX.2 ?_)⟩
    rw [htr] at htd ⊢
    obtain ⟨m', hm'⟩ := htd
    exact ⟨2 * m', by rw [hm, hm']; ring⟩

end Support

/- Sharp chain mass `1 - 1/W`. -/

/-- `mass X r = 1 - 1/∏ (1 + 1/s)` over the chain of `r` and its successive parents in `X`
(the parent of `r` is a `y ∈ X` with `bigChild y = r`; it is unique for `Data` sets). -/
noncomputable def mass (X : Finset ℕ) (r : ℕ) : ℚ :=
  if h : ∃ y ∈ X, bigChild y = r ∧ r < y then
    (1 + r * mass X h.choose) / (r + 1)
  else 1 / (r + 1)
termination_by X.sup id + 1 - r
decreasing_by
  obtain ⟨hy, -, _hlt⟩ := h.choose_spec
  have := Finset.le_sup (f := id) hy
  simp only [id] at this
  omega

theorem mass_le_of_parents {X : Finset ℕ} {r : ℕ} {M : ℚ} (hM : 0 ≤ M)
    (h : ∀ y ∈ X, bigChild y = r → r < y → mass X y ≤ M) :
    mass X r ≤ (1 + r * M) / ((r:ℚ) + 1) := by
  rw [mass]
  split_ifs with hex
  · obtain ⟨hy, hb, hlt⟩ := hex.choose_spec
    gcongr
    exact h _ hy hb hlt
  · gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hM]

theorem mass_ge (X : Finset ℕ) (r : ℕ) : 1 / ((r:ℚ) + 1) ≤ mass X r := by
  induction r using mass.induct X with
  | case1 r h ih =>
    rw [mass, dif_pos h]
    have hm : 0 ≤ mass X h.choose := le_trans (by positivity) ih
    gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hm]
  | case2 r h => rw [mass, dif_neg h]

section Support

variable {X : Finset ℕ}

/-- Graham: `mass r ≤ 2/(r+1)`, since every parent `y` has `y+1 ≥ 2r`. -/
theorem mass_le_two (c : Support X) (r : ℕ) (hr : 1 ≤ r) : mass X r ≤ 2 / ((r:ℚ) + 1) := by
  induction r using mass.induct X with
  | case1 r h ih =>
    obtain ⟨hy, hb, -⟩ := h.choose_spec
    have h0 : bigChild h.choose ≠ 0 := by omega
    have h2 := (bigChild_closed c hy h0).2
    rw [hb] at h2
    have ihy := ih (by omega)
    rw [mass, dif_pos h]
    have hy1 : (2:ℚ) * r ≤ (h.choose : ℚ) + 1 := by exact_mod_cast h2
    have hm : (r:ℚ) * mass X h.choose ≤ 1 := by
      calc (r:ℚ) * mass X h.choose ≤ r * (2 / ((h.choose : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left ihy (by positivity)
        _ = 2 * r / ((h.choose : ℚ) + 1) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hy1
    gcongr
    linarith
  | case2 r h =>
    rw [mass, dif_neg h]
    gcongr
    norm_num

theorem mass_lt_one (c : Support X) {r : ℕ} (hr : 2 ≤ r) : mass X r < 1 := by
  have h := mass_le_two c r (by omega)
  have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
  have : 2 / ((r:ℚ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

/-- The exact recursion at a parent: `mass r = (1 + r·mass y)/(r+1)` for `r = bigChild y`. -/
theorem mass_parent (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    mass X (bigChild y) = (1 + (bigChild y : ℚ) * mass X y) / ((bigChild y : ℚ) + 1) := by
  have hex : ∃ y' ∈ X, bigChild y' = bigChild y ∧ bigChild y < y' := by
    refine ⟨y, hy, rfl, ?_⟩
    have := (bigChild_closed c hy h0).2
    have := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    omega
  conv_lhs => rw [mass, dif_pos hex]
  obtain ⟨hy', hb', -⟩ := hex.choose_spec
  rw [bigChild_inj c hy' hy (by rw [hb']; exact h0) hb']

/-- Sharp chain bound over any `R ⊆ X`: the merged Graham `path_bound` with the largest-child map
and `β = 1/(1 - mass)`; its step hypothesis is the recursion `mass_parent`. -/
theorem prod_le_bottoms (c : Support X) {R : Finset ℕ} (hR : R ⊆ X) :
    ∏ p ∈ R, (1 + 1/(p:ℚ)) ≤ ∏ q ∈ R.filter (fun q => bigChild q ∉ R), 1/(1 - mass X q) := by
  have hne {p : ℕ} (hg : bigChild p ∈ R) : bigChild p ≠ 0 := fun h => by
    rw [h] at hg; have := (c.prime 0 (hR hg)).2; omega
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound bigChild (fun q => 1/(1 - mass X q))
    R.card R rfl
  · intro p hp
    exact (c.prime p (hR hp)).1.pos
  · intro p hp hg
    have := (bigChild_closed c (hR hp) (hne hg)).2
    have := (c.prime _ (hR hg)).2
    omega
  · intro p hp p' hp' hg he
    exact bigChild_inj c (hR hp) (hR hp') (hne hg) he
  · intro p hp
    have hp3 := (c.prime p (hR hp)).2
    have hlo := mass_ge X p
    have hhi := mass_lt_one c (r := p) (by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    show 1 + 1/(p:ℚ) ≤ 1/(1 - mass X p)
    rw [le_div_iff₀ (by linarith)]
    calc (1 + 1/(p:ℚ)) * (1 - mass X p) ≤ (1 + 1/(p:ℚ)) * (1 - 1/((p:ℚ)+1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp; ring
  · intro p hp hg
    have h0 := hne hg
    have hhi := mass_lt_one c (r := p) (by have := (c.prime p (hR hp)).2; omega)
    have hc := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    show (1 + 1/((bigChild p : ℕ) : ℚ)) * (1/(1 - mass X p)) ≤ 1/(1 - mass X (bigChild p))
    rw [mass_parent c (hR hp) h0]
    set C : ℚ := (bigChild p : ℚ) with hC
    have hC2 : (2:ℚ) ≤ C := by rw [hC]; exact_mod_cast hc
    have h1 : (0:ℚ) < 1 - mass X p := by linarith
    have e : 1 - (1 + C * mass X p) / (C + 1) = C * (1 - mass X p) / (C + 1) := by
      field_simp; ring
    rw [e]
    apply le_of_eq
    field_simp

/-- The known part `X.filter (· ≤ n)` and the unseen part `above X n`. -/
def above (X : Finset ℕ) (n : ℕ) : Finset ℕ := X.filter (fun r => n < r)

/-- Bottoms of the largest-child chains of the unseen part: leaves and first attaching parents. -/
def bottoms (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (above X n).filter (fun q => bigChild q ∉ above X n)

theorem weight_split (X : Finset ℕ) (n : ℕ) :
    weight X = weight (X.filter (· ≤ n)) * ∏ p ∈ above X n, (1 + 1/(p:ℚ)) := by
  rw [weight, weight, above, ← Finset.prod_filter_mul_prod_filter_not X (fun r => r ≤ n)]
  congr 1
  rw [Finset.filter_congr (fun x _ => not_le)]

/-- Sharp envelope at the exact prefix `X.filter (· ≤ n)`. -/
theorem sharp_envelope (c : Support X) (n : ℕ) :
    weight X ≤ weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q) := by
  rw [weight_split X n]
  exact mul_le_mul_of_nonneg_left (prod_le_bottoms c (Finset.filter_subset _ _))
    (Finset.prod_nonneg (fun p _ => by positivity))

theorem mem_bottoms {X : Finset ℕ} {n q : ℕ} (h : q ∈ bottoms X n) :
    q ∈ X ∧ n < q ∧ bigChild q ∉ above X n := by
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp ha
  exact ⟨hx, hn, hb⟩

theorem mass_nonneg (X : Finset ℕ) (r : ℕ) : 0 ≤ mass X r :=
  le_trans (by positivity) (mass_ge X r)

theorem bottom_attach (c : Support X) {n q : ℕ} (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
    bigChild q ∈ odd3 (q+1) ∧ (∀ t ∈ odd3 (q+1), t ≤ bigChild q) ∧
      odd3 (q+1) ⊆ tops (X.filter (· ≤ n)) ∧
      q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  obtain ⟨hqX, hnq, hb⟩ := mem_bottoms hq
  have hbn : bigChild q ≤ n := by
    by_contra h
    exact hb (Finset.mem_filter.mpr ⟨(bigChild_closed c hqX h0).1, by omega⟩)
  refine ⟨bigChild_mem h0, fun t ht => le_bigChild ht, fun t ht => ?_, shift_eq c hqX⟩
  obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
  have htX := (c.closed q hqX t htp ht2 ht3 htd).1
  have htn : t ≤ n := (le_bigChild ht).trans hbn
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htX, htn⟩, fun u hu hdu => ?_⟩
  obtain ⟨huX, hun⟩ := Finset.mem_filter.mp hu
  have := c.unique t htX q hqX u huX htd hdu
  omega

/-- Attachments are classified by their largest open top: a per-top bound `M` bounds their sum. -/
theorem attach_sum_le (c : Support X) (n : ℕ) {f M : ℕ → ℚ} (hM : ∀ t, 0 ≤ M t)
    (h : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → f q ≤ M (bigChild q)) :
    ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), f q ≤
      ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
  classical
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  have hA {q} (hq : q ∈ A) := Finset.mem_filter.mp hq
  calc ∑ q ∈ A, f q ≤ ∑ q ∈ A, M (bigChild q) :=
        Finset.sum_le_sum (fun q hq => h q (hA hq).1 (hA hq).2)
    _ = ∑ t ∈ A.image bigChild, M t := by
        rw [Finset.sum_image (fun q hq q' hq' he => bigChild_inj c
          (mem_bottoms (hA hq).1).1 (mem_bottoms (hA hq').1).1 (hA hq).2 he)]
    _ ≤ ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
          have hat := bottom_attach c (hA hq).1 (hA hq).2
          exact hat.2.2.1 hat.1
        · exact fun t _ _ => hM t

end Support

/- Additive forms. -/

/-- `1 - ∑ φ ≤ ∏ (1 - φ)` for `0 ≤ φ ≤ 1`. -/
theorem one_sub_sum_le_prod {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (h1 : ∀ s ∈ S, φ s ≤ 1) : 1 - ∑ s ∈ S, φ s ≤ ∏ s ∈ S, (1 - φ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS := ih (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
      (fun s hs => h1 s (Finset.mem_insert_of_mem hs))
    have ha0 := h0 a (Finset.mem_insert_self a S)
    have ha1 := h1 a (Finset.mem_insert_self a S)
    have hsum : 0 ≤ ∑ s ∈ S, φ s :=
      Finset.sum_nonneg (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 1 - φ a), mul_nonneg ha0 hsum]

/-- The weighted additive chain bound: `∏ 1/(1 - φ) · (1 - ∑ φ) ≤ 1` when `0 ≤ φ`, `∑ φ < 1`. -/
theorem prod_inv_mul_le {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (hlt : ∑ s ∈ S, φ s < 1) : (∏ s ∈ S, 1/(1 - φ s)) * (1 - ∑ s ∈ S, φ s) ≤ 1 := by
  have h1 : ∀ s ∈ S, φ s < 1 := fun s hs =>
    (Finset.single_le_sum h0 hs).trans_lt hlt
  have hP := one_sub_sum_le_prod h0 (fun s hs => (h1 s hs).le)
  have hpos : 0 < ∏ s ∈ S, (1 - φ s) := Finset.prod_pos (fun s hs => by linarith [h1 s hs])
  rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_eq_mul_div, one_mul,
    div_le_one hpos]
  exact hP

section Support

variable {X : Finset ℕ}

/-- One additive sum over all bottoms (the attachment/leaf knapsack of the search). -/
theorem sharp_additive (c : Support X) (n : ℕ) (hlt : ∑ q ∈ bottoms X n, mass X q < 1) :
    weight X * (1 - ∑ q ∈ bottoms X n, mass X q) ≤ weight (X.filter (· ≤ n)) := by
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  calc weight X * (1 - ∑ q ∈ bottoms X n, mass X q)
      ≤ (weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q) :=
        mul_le_mul_of_nonneg_right (sharp_envelope c n) (by linarith)
    _ = weight (X.filter (· ≤ n)) * ((∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q)) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * 1 :=
        mul_le_mul_of_nonneg_left (prod_inv_mul_le (fun q _ => mass_nonneg X q) hlt) hK
    _ = _ := mul_one _

/-- Attachments (`bigChild ≠ 0`) and leaves (`bigChild = 0`) as two separate additive sums. -/
theorem sharp_split (c : Support X) (n : ℕ)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q < 1) :
    weight X * (1 - ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q) *
      (1 - ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q) ≤
      weight (X.filter (· ≤ n)) := by
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  set L := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  have h0 : ∀ q ∈ bottoms X n, 0 ≤ mass X q := fun q _ => mass_nonneg X q
  have hPA := prod_inv_mul_le (S := A) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hA
  have hPL := prod_inv_mul_le (S := L) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hL
  have hsplit : (∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q)) =
      ∏ q ∈ bottoms X n, 1/(1 - mass X q) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  have hA1 : 0 ≤ 1 - ∑ q ∈ A, mass X q := by linarith
  have hL1 : 0 ≤ 1 - ∑ q ∈ L, mass X q := by linarith
  have hPA0 : 0 ≤ ∏ q ∈ A, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hA
    exact div_nonneg zero_le_one (by linarith))
  have hPL0 : 0 ≤ ∏ q ∈ L, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hL
    exact div_nonneg zero_le_one (by linarith))
  calc weight X * (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q)
      ≤ weight (X.filter (· ≤ n)) * ((∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q))) *
          (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sharp_envelope c n) hA1) hL1
    _ = weight (X.filter (· ≤ n)) * (((∏ q ∈ A, 1/(1 - mass X q)) * (1 - ∑ q ∈ A, mass X q)) *
          ((∏ q ∈ L, 1/(1 - mass X q)) * (1 - ∑ q ∈ L, mass X q))) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPA hPL (mul_nonneg hPL0 hL1) zero_le_one) hK
    _ = _ := by ring

end Support

/- Large leaves. -/

/-- A doubling set of reals `2/(q+1)` above `a` sums to at most `4/(a+1)`. -/
theorem geom_tail : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ 4/((a:ℚ)+1) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro Q a hcard hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have ih' := ih (Q.erase q) (2*q+1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have haq : (a:ℚ) ≤ q := by exact_mod_cast hge q hqQ
    rw [← Finset.add_sum_erase Q _ hqQ]
    have e : 4/(((2*q+1 : ℕ) : ℚ)+1) = 2/((q:ℚ)+1) := by push_cast; field_simp; ring
    rw [e] at ih'
    calc 2/((q:ℚ)+1) + ∑ x ∈ Q.erase q, 2/((x:ℚ)+1) ≤ 2/((q:ℚ)+1) + 2/((q:ℚ)+1) := by linarith
      _ = 4/((q:ℚ)+1) := by ring
      _ ≤ 4/((a:ℚ)+1) := by gcongr

/-- At most `∑ v + 1` distinct values of `v` occur. -/
theorem card_image_le (F : Finset ℕ) (v : ℕ → ℕ) : (F.image v).card ≤ ∑ p ∈ F, v p + 1 := by
  classical
  set J := F.image v
  have hpos : (J.filter (fun j => j ≠ 0)).card ≤ ∑ p ∈ F, v p := calc
    (J.filter (fun j => j ≠ 0)).card = ∑ j ∈ J.filter (fun j => j ≠ 0), 1 :=
        Finset.card_eq_sum_ones _
    _ ≤ ∑ j ∈ J.filter (fun j => j ≠ 0), j :=
        Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    _ ≤ ∑ j ∈ J, j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ j ∈ J, ∑ p ∈ F.filter (fun p => v p = j), v p := Finset.sum_le_sum (fun j hj => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hp, rfl⟩))
    _ = ∑ p ∈ F, v p := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem v hp) v
  have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
  omega

section Support

variable {X : Finset ℕ}

/-- Leaves above `N` whose ternary exponents sum to at most `m` have total mass `≤ 4(m+1)/(N+2)`:
`mass ≤ 2/(q+1)` and one doubling geometric tail per exponent. -/
theorem leaf_mass_le (c : Support X) {N m : ℕ} {F : Finset ℕ} (hF : F ⊆ X)
    (hleaf : ∀ q ∈ F, bigChild q = 0) (hN : ∀ q ∈ F, N < q)
    (hsum : ∑ q ∈ F, (q+1).factorization 3 ≤ m) :
    ∑ q ∈ F, mass X q ≤ 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by
  classical
  let v : ℕ → ℕ := fun q => (q+1).factorization 3
  let J := F.image v
  have hform (q) (hq : q ∈ F) : TernaryStructure.IsLeaf q := by
    have hqX := c.prime q (hF hq)
    refine ⟨even_iff_two_dvd.mp ((hqX.1.odd_of_ne_two (by omega)).add_one), fun r hr hr2 hd => ?_⟩
    by_contra h3
    have hmem : r ∈ odd3 (q+1) :=
      mem_odd3.mpr ⟨hr, hd, by omega, hr2, fun h => h3 (Finset.mem_singleton.mpr h)⟩
    rw [odd3_eq_empty (hleaf q hq)] at hmem
    exact absurd hmem (Finset.notMem_empty r)
  have hfib : ∀ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) ≤ 4/((N:ℚ)+2) := by
    intro j _
    set G := F.filter (fun q => v q = j)
    have hG (q) (hq : q ∈ G) := Finset.mem_filter.mp hq
    have h := geom_tail G.card G (N+1) rfl (fun q hq => hN q (hG q hq).1)
      (fun q hq q' hq' hlt => TernaryStructure.fiber_double (hform q (hG q hq).1)
        (hform q' (hG q' hq').1) ((hG q hq).2.trans (hG q' hq').2.symm) hlt)
    have e : 4/(((N+1:ℕ):ℚ)+1) = 4/((N:ℚ)+2) := by push_cast; ring
    rwa [e] at h
  have hJ : (J.card : ℚ) ≤ (m:ℚ)+1 := by
    have h1 : J.card ≤ ∑ p ∈ F, v p + 1 := card_image_le F v
    have h2 : ∑ p ∈ F, v p ≤ m := hsum
    exact_mod_cast (show J.card ≤ m+1 by omega)
  calc ∑ q ∈ F, mass X q ≤ ∑ q ∈ F, 2/((q:ℚ)+1) :=
        Finset.sum_le_sum (fun q hq => mass_le_two c q (by have := (c.prime q (hF hq)).2; omega))
    _ = ∑ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem v hq) _).symm
    _ ≤ ∑ j ∈ J, 4/((N:ℚ)+2) := Finset.sum_le_sum hfib
    _ = (J.card : ℚ) * (4/((N:ℚ)+2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m:ℚ)+1) * (4/((N:ℚ)+2)) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by ring

end Support

/- Computable path masses at integer scale `P`, as `path_mass` in `largest_ternary.py`. -/

/-- Ceiling division `⌈a/b⌉` (for `0 < b`). -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a:ℚ) / b ≤ cdiv a b := by
  have h : a ≤ b * cdiv a b := by
    unfold cdiv
    have e := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    set q := (a + b - 1) / b
    set t := b * q
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : (a:ℚ) ≤ (b:ℚ) * (cdiv a b : ℚ) := by exact_mod_cast h
  linarith

/-- Parent scan of `path_mass`: multipliers `k = 1, …, L` (parent `y = 2rk - 1`, tested by `keep`,
bounded by `f`); stop once the Graham tail `⌈P/(rk)⌉` is at most the running maximum; after `k = L`
add the Graham fallback `⌈P/((L+1)r)⌉`. The argument `n` counts the multipliers left (`k = L - n`). -/
def scan (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

/-- `path_mass` of `largest_ternary.py` (there `L = 4`, depth `3`): an upper bound for
`P · mass X r` (`mass_le_pathMass`). -/
def pathMass (P L : ℕ) (keep : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

section Support

variable {X : Finset ℕ}

/-- The scan bounds the mass of every parent `y = 2rm - 1` of `r` in `X`. -/
theorem scan_spec (c : Support X) {P L r : ℕ} {keep : ℕ → Bool} {f : ℕ → ℕ}
    (hkeep : ∀ y ∈ X, keep y = true) {y m : ℕ} (hy : y ∈ X) (hym : y + 1 = 2 * r * m)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hf : (P:ℚ) * mass X y ≤ f y) :
    ∀ n (acc : ℕ), n ≤ L → (L - n < m ∨ (P:ℚ) * mass X y ≤ acc) →
      (P:ℚ) * mass X y ≤ scan P L r keep f n acc := by
  have hG : ∀ k, 1 ≤ k → k ≤ m → (P:ℚ) * mass X y ≤ cdiv P (r*k) := by
    intro k hk hkm
    have h2 := mass_le_two c y (by have := (c.prime y hy).2; omega)
    have hy1 : (y:ℚ) + 1 = 2 * r * m := by exact_mod_cast hym
    have hrk : (0:ℚ) < r * k := by exact_mod_cast (show 0 < r * k by positivity)
    have hkm' : (r:ℚ) * k ≤ r * m := by exact_mod_cast Nat.mul_le_mul_left r hkm
    calc (P:ℚ) * mass X y ≤ P * (2 / ((y:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = P / (r * m) := by rw [hy1]; field_simp
      _ ≤ P / (r * k) := div_le_div_of_nonneg_left (by positivity) hrk hkm'
      _ = ((P:ℕ):ℚ) / ((r*k : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv P (r*k) := le_cdiv (by exact_mod_cast hrk)
  intro n
  induction n with
  | zero =>
    intro acc _ h
    unfold scan
    rcases h with h | h
    · have := hG (L+1) (by omega) (by omega)
      rw [mul_comm r] at this
      exact this.trans (by exact_mod_cast le_max_right _ _)
    · exact h.trans (by exact_mod_cast le_max_left _ _)
  | succ n ih =>
    intro acc hn h
    unfold scan
    by_cases h1 : cdiv P (r*(L-n)) ≤ acc
    · rw [if_pos h1]
      rcases h with h | h
      · exact (hG (L-n) (by omega) (by omega)).trans (by exact_mod_cast h1)
      · exact h
    · rw [if_neg h1]
      have hacc : acc ≤ (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc) := by
        split
        · exact le_max_left _ _
        · exact le_rfl
      apply ih _ (by omega)
      rcases lt_trichotomy (L-n) m with hlt | heq | hgt
      · exact Or.inl hlt
      · right
        have hyk : 2*r*(L-n)-1 = y := by rw [heq]; omega
        rw [hyk, hkeep y hy, if_pos rfl]
        exact hf.trans (by exact_mod_cast le_max_right _ _)
      · right
        rcases h with h | h
        · omega
        · exact h.trans (by exact_mod_cast hacc)

/-- Soundness of the computable path mass: `P · mass X r ≤ pathMass P L keep d r` whenever `keep`
accepts every support prime. -/
theorem mass_le_pathMass (c : Support X) {P L : ℕ} {keep : ℕ → Bool}
    (hkeep : ∀ y ∈ X, keep y = true) :
    ∀ d r, 1 ≤ r → (P:ℚ) * mass X r ≤ pathMass P L keep d r := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [pathMass]
    calc (P:ℚ) * mass X r ≤ P * (2 / ((r:ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left (mass_le_two c r hr) (by positivity)
      _ = ((2*P : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv (2*P) (r+1) := le_cdiv (by omega)
  | succ d ih =>
    intro r hr
    rw [pathMass]
    set S := scan P L r keep (pathMass P L keep d) L 0
    have hS : ∀ y ∈ X, bigChild y = r → r < y → (P:ℚ) * mass X y ≤ S := by
      intro y hy hb _
      have h0 : bigChild y ≠ 0 := by omega
      obtain ⟨m, hym, -, -⟩ := parent_shape c hy h0
      rw [hb] at hym
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hym)
      exact scan_spec c hkeep hy hym hm hr (ih y (by omega)) L 0 le_rfl (Or.inl (by omega))
    rcases Nat.eq_zero_or_pos P with hP | hP
    · subst hP
      simp
    · have hP' : (0:ℚ) < P := by exact_mod_cast hP
      have hM := mass_le_of_parents (X := X) (r := r) (M := (S:ℚ) / P) (by positivity)
        (fun y hy hb hlt => by
          rw [le_div_iff₀ hP']
          linarith [hS y hy hb hlt])
      calc (P:ℚ) * mass X r ≤ P * ((1 + r * ((S:ℚ) / P)) / ((r:ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = ((P + r * S : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; field_simp
        _ ≤ cdiv (P + r * S) (r+1) := le_cdiv (by omega)

end Support

/- The final check of the solvers, for any target `W` with `B · W < (B+1) · weight X`. -/

section Support

variable {X : Finset ℕ}

/-- One additive sum (`attachment_bound`): `(B+1) · weight K ≤ B · W · (1 - M)` with
`∑_{bottoms} mass ≤ M < 1` is impossible. -/
theorem refute_additive (c : Support X) {B n : ℕ} {W M : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hM : ∑ q ∈ bottoms X n, mass X q ≤ M) (hM1 : M < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - M)) : False := by
  have hs := sharp_additive c n (hM.trans_lt hM1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - M) ≤ weight (X.filter (· ≤ n)) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hX) hs
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have h2 : ((B:ℚ)+1) * weight X * (1 - M) ≤ (B:ℚ) * W * (1 - M) := by
    calc ((B:ℚ)+1) * weight X * (1 - M) = ((B:ℚ)+1) * (weight X * (1 - M)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := hK
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 (by linarith)
  linarith

/-- Attachments and leaves separately (`forces_next`):
`(B+1) · weight K ≤ B · W · (1 - M_A)(1 - M_L)` is impossible. -/
theorem refute_split (c : Support X) {B n : ℕ} {W MA ML : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ MA) (hA1 : MA < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ ML) (hL1 : ML < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - MA) * (1 - ML)) : False := by
  have hs := sharp_split c n (hA.trans_lt hA1) (hL.trans_lt hL1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - MA) * (1 - ML) ≤ weight (X.filter (· ≤ n)) := by
    refine le_trans ?_ hs
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hX) (by linarith) (by linarith)
    exact mul_nonneg hX (by linarith [Finset.sum_nonneg (fun q (_ : q ∈ (bottoms X n).filter
      (fun q => bigChild q ≠ 0)) => mass_nonneg X q)])
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have hpos : (0:ℚ) < (1 - MA) * (1 - ML) := mul_pos (by linarith) (by linarith)
  have h2 : ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) ≤ (B:ℚ) * W * ((1 - MA) * (1 - ML)) := by
    calc ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) =
          ((B:ℚ)+1) * (weight X * (1 - MA) * (1 - ML)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := by linarith [hK]
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 hpos
  linarith

end Support

end TernaryPaths

end

section -- TernaryNode

/-
Section: Node checks of `largest_ternary.py` at an exact prefix

For the exact prefix `K = X.filter (· ≤ n)` (every unseen prime exceeds `n`) and `n ≤ B`:

* **Small leaves** (`n < q ≤ B`): `knapBest w b items` is the 0/1 knapsack `best[b]` over candidate
  pairs `(r, j)` with value `w r` (e.g. `pathMass`); `sum_le_knapBest` shows it dominates every
  selection with `∑ j ≤ b` (free `j = 0` items count once). The budget is `b = v - 2 - spent K`.
* **Large leaves** (`q > B`): `beyond P B m = ⌈4P(m+1)/(B+2)⌉` with `m = v - 1 - spent K`.
* `leaf_sum_le`: `P · ∑_{leaf bottoms} mass ≤ knapBest + beyond`.
* `node_refute` (`attachment_bound`, per-top maxima `M t`) and `node_refute_split` (`forces_next`,
  attachments `≤ 2/n` each) turn the solver's cross-multiplied check into `False`.

All statements take `Support X` and the balance facts `2 ≤ v`, `spent X ≤ v - 1`,
`spent (X.filter (· ≤ B)) ≤ v - 2` and `B·W < (B+1)·weight X` explicitly, so they serve every terminal
pair `(s, v)` (`TernarySupport.Data` with `v = 2k`, `W = (9/8)^k`, and the general profile data).
-/

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

/- 0/1 knapsack. -/

/-- Best value of a 0/1 selection of items `(r, j)` with `∑ j ≤ b` (specification). -/
def knap (w : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (r, j) :: rest, b =>
    if j ≤ b then max (knap w rest b) (knap w rest (b - j) + w r) else knap w rest b

/-- The table `[best 0, …, best b]` of `largest_ternary.py`, one pass per item. -/
def knapTable (w : ℕ → ℕ) (b : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

/-- `best[b]` after all items. -/
def knapBest (w : ℕ → ℕ) (b : ℕ) (items : List (ℕ × ℕ)) : ℕ := (knapTable w b items).getD b 0

theorem knapTable_getD (w : ℕ → ℕ) (b : ℕ) :
    ∀ (items : List (ℕ × ℕ)) (i : ℕ), i ≤ b → (knapTable w b items).getD i 0 = knap w items i := by
  intro items
  induction items with
  | nil =>
    intro i hi
    simp [knapTable, knap, List.getD_eq_getElem?_getD, hi]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro i hi
    simp only [knapTable, knap]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [ih i hi, ih (i - j) (by omega)]

/-- The knapsack dominates every selection `F` whose pairs `(q, cost q)` are items and whose
costs sum to at most `b`. -/
theorem sum_le_knap (w : ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (b : ℕ) (F : Finset ℕ) (cost : ℕ → ℕ),
      (∀ q ∈ F, (q, cost q) ∈ items) → ∑ q ∈ F, cost q ≤ b → ∑ q ∈ F, w q ≤ knap w items b := by
  classical
  intro items
  induction items with
  | nil =>
    intro b F cost hF _
    have : F = ∅ := Finset.eq_empty_of_forall_notMem (fun q hq => by simpa using hF q hq)
    simp [this]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b F cost hF hb
    by_cases htake : r ∈ F ∧ cost r = j
    · obtain ⟨hrF, hcr⟩ := htake
      have hsplit := Finset.sum_erase_add F cost hrF
      have hjb : j ≤ b := by omega
      have hrest : ∀ q ∈ F.erase r, (q, cost q) ∈ rest := by
        intro q hq
        obtain ⟨hqr, hqF⟩ := Finset.mem_erase.mp hq
        rcases List.mem_cons.mp (hF q hqF) with h | h
        · exact absurd (Prod.mk.inj h).1 hqr
        · exact h
      have hih := ih (b - j) (F.erase r) cost hrest (by omega)
      simp only [knap, if_pos hjb]
      rw [← Finset.sum_erase_add F w hrF]
      exact le_max_of_le_right (by omega)
    · have hrest : ∀ q ∈ F, (q, cost q) ∈ rest := by
        intro q hq
        rcases List.mem_cons.mp (hF q hq) with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          subst h1
          exact absurd ⟨hq, h2⟩ htake
        · exact h
      have hih := ih b F cost hrest hb
      simp only [knap]
      split
      · exact le_max_of_le_left hih
      · exact hih

theorem sum_le_knapBest {w : ℕ → ℕ} {b : ℕ} {items : List (ℕ × ℕ)} {F : Finset ℕ}
    {cost : ℕ → ℕ} (hF : ∀ q ∈ F, (q, cost q) ∈ items) (hb : ∑ q ∈ F, cost q ≤ b) :
    ∑ q ∈ F, w q ≤ knapBest w b items := by
  rw [knapBest, knapTable_getD w b items b le_rfl]
  exact sum_le_knap w items b F cost hF hb

/-- The beyond-`B` leaf term `⌈4P(m+1)/(B+2)⌉` (`beyond` in `largest_ternary.py`, `m+1 = v - spent`). -/
def beyond (P B m : ℕ) : ℕ := cdiv (4 * P * (m+1)) (B+2)

section Support

variable {X : Finset ℕ}

/-- `spent` of a disjoint union with the prefix. -/
theorem spent_union {K F : Finset ℕ} (h : Disjoint K F) :
    spent (K ∪ F) = spent K + ∑ q ∈ F, (q+1).factorization 3 := by
  unfold spent
  rw [Finset.sum_union h]

/-- A bottom up to `B` fits the reserved ternary cap together with the prefix. -/
theorem bottom_cost_le {v B n q : ℕ} (hv : 2 ≤ v) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2)
    (hn : n ≤ B) (hq : q ∈ bottoms X n) (hqB : q ≤ B) :
    spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v := by
  classical
  obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
  have hnot : q ∉ X.filter (· ≤ n) := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hsub : insert q (X.filter (· ≤ n)) ⊆ X.filter (· ≤ B) := by
    refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hqX, hqB⟩) ?_
    intro t ht
    obtain ⟨htX, htn⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htX, by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
  rw [Finset.sum_insert hnot] at h
  unfold spent at hcap ⊢
  omega

/-- Free mass of a prime above `E`: `P · mass q ≤ ⌈2P/(E+2)⌉`. -/
theorem mass_le_free (c : Support X) {P E q : ℕ} (hq : q ∈ X) (hE : E < q) :
    (P:ℚ) * mass X q ≤ cdiv (2*P) (E+2) := by
  have h2 := mass_le_two c q (by have := (c.prime q hq).2; omega)
  have hq' : (E:ℚ) + 2 ≤ (q:ℚ) + 1 := by exact_mod_cast (show E + 2 ≤ q + 1 by omega)
  calc (P:ℚ) * mass X q ≤ P * (2 / ((q:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ P * (2 / ((E:ℚ) + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq')
          (by positivity)
    _ = ((2*P : ℕ):ℚ) / ((E+2 : ℕ):ℚ) := by push_cast; ring
    _ ≤ cdiv (2*P) (E+2) := le_cdiv (by omega)

/-- Leaf bottoms at the exact prefix: knapsack below `B`, analytic term above `B`. -/
theorem leaf_sum_le (c : Support X) {v B n P : ℕ} (hv : 2 ≤ v)
    (hbudget : spent X ≤ v - 1) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2) (hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v →
      (q, (q+1).factorization 3) ∈ items) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
        beyond P B (v - 1 - spent (X.filter (· ≤ n))) : ℕ) : ℚ) := by
  classical
  set K := X.filter (· ≤ n) with hKdef
  set Lf := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  set S := Lf.filter (· ≤ B)
  set G := Lf.filter (fun q => ¬ q ≤ B)
  have hLf {q} (hq : q ∈ Lf) : q ∈ bottoms X n ∧ bigChild q = 0 := by
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hq
    exact ⟨hb, by simpa using h0⟩
  have hS {q} (hq : q ∈ S) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ q ≤ B := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, hB⟩
  have hG {q} (hq : q ∈ G) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ B < q := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, by omega⟩
  have hdisj {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ bottoms X n) : Disjoint K F :=
    Finset.disjoint_left.mpr (fun q hqK hqF => by
      have := (mem_bottoms (hF q hqF)).2.1
      have := (Finset.mem_filter.mp hqK).2
      omega)
  -- small leaves: the knapsack
  have hSsum : ∑ q ∈ S, (q+1).factorization 3 ≤ v - 2 - spent K := by
    have hsub : K ∪ S ⊆ X.filter (· ≤ B) := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · obtain ⟨htX, htn⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨htX, by omega⟩
      · exact Finset.mem_filter.mpr ⟨(mem_bottoms (hS h).1).1, (hS h).2.2⟩
    have h1 : spent (K ∪ S) ≤ spent (X.filter (· ≤ B)) := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hS hq).1))
    omega
  have hknap : ∑ q ∈ S, w q ≤ knapBest w (v - 2 - spent K) items :=
    sum_le_knapBest (cost := fun q => (q+1).factorization 3)
      (fun q hq => hcov q (mem_bottoms (hS hq).1).1 (mem_bottoms (hS hq).1).2.1 (hS hq).2.2
        (hS hq).2.1 (bottom_cost_le hv hcap hn (hS hq).1 (hS hq).2.2)) hSsum
  have hSq : (P:ℚ) * ∑ q ∈ S, mass X q ≤ (knapBest w (v - 2 - spent K) items : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ S, (P:ℚ) * mass X q ≤ ∑ q ∈ S, (w q : ℚ) :=
          Finset.sum_le_sum (fun q hq => hw q (mem_bottoms (hS hq).1).1)
      _ = ((∑ q ∈ S, w q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast hknap
  -- large leaves: the analytic term
  have hGsum : ∑ q ∈ G, (q+1).factorization 3 ≤ v - 1 - spent K := by
    have hsub : K ∪ G ⊆ X := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hG h).1).1
    have h1 : spent (K ∪ G) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hG hq).1))
    omega
  have hGm := leaf_mass_le c (N := B) (F := G) (fun q hq => (mem_bottoms (hG hq).1).1)
    (fun q hq => (hG hq).2.1) (fun q hq => (hG hq).2.2) hGsum
  have hGq : (P:ℚ) * ∑ q ∈ G, mass X q ≤ (beyond P B (v - 1 - spent K) : ℚ) := by
    calc (P:ℚ) * ∑ q ∈ G, mass X q ≤ P * (4 * (((v - 1 - spent K : ℕ) : ℚ) + 1) / ((B:ℚ) + 2)) :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ = ((4 * P * (v - 1 - spent K + 1) : ℕ) : ℚ) / ((B + 2 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ _ := le_cdiv (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B), mul_add]
  push_cast
  linarith

end Support

end TernaryPaths

end

section -- AttachmentCover

/- The least-step enumerator covers the first attaching parents and the small leaves
needed by the sharp path estimate. -/

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)

private theorem shift_even_cost {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    1 ≤ (q+1).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one))

/-- Every small first parent is enumerated, and the largest factor of its group
is the child whose attachment bound pays for it. -/
theorem attach_cover_of_spent_le {s v B D n E q sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      TernaryCheck.successors ts D E (v - 1 - sp) ∧
      g.max? = some (bigChild q) := by
  classical
  let support : Support X := ⟨c.prime, c.closed, c.unique⟩
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  obtain ⟨hb, hmax, hsub, hshift⟩ := bottom_attach support hq h0
  have cost := bottom_cost_le hv c.cap hn hq (hsmall.trans hE)
  have hpos (t : ℕ) (ht : t ∈ ts) : 1 ≤ t := by
    have h := List.mem_toFinset.mpr ht
    rw [hts] at h
    have hxp := (c.prime t (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    omega
  have keep := TernaryCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, hg⟩ := TernaryCheck.successors_mem hnd hpos (hts.symm ▸ hsub)
    (shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift (hD.trans_lt hnq) hsmall
    (by omega : (q+1).factorization 3 < v - 1 - sp) keep
  refine ⟨g, hm, List.max?_eq_some_iff.mpr ⟨(hg _).mpr hb, ?_⟩⟩
  exact fun t ht => hmax t ((hg t).mp ht)

end BalanceProfile

end

section -- SharpCheck

/-
Section: Kernel-evaluable sharp least-unseen search (`largest_ternary.py`), generic in `(s, v, bits)`

The balance is `(2^p+1) ∏_T (r+1) = 2^(p-s) 3^v ∏_T r` with `p > 2^bits`. H1 of 45425 uses
`(s, v) = (3k, 2k)`. The seven-threes H2 uses `(11, 7)`. Core Lean only.

A node `(num, den, tops, H, sp)` stands for the exact prefix `K = X ∩ [1, H]`, as in
`TernaryCheck`. Masses are integers at scale `P = 2^(bits+40)`. Two scalar bounds are
parameters of `Cfg`, so explicit witness tables can replace the recursions:

* `pm r ≥ P · mass X r`, the sharp chain mass of `r` (`pathMass P 4 keep 3` reproduces
  `path_mass` of `largest_ternary.py`);
* `leaf sp n ≥ P · ∑ mass` over the leaf bottoms above `n`, when the prefix has spent at least
  `sp` (`leafAt (leafTables …)` reproduces its `suffix` table).

At a node, with `D = start` and `E = end`:

* `forcesNext n` (`forces_next`): `w · n/(n - 2|tops|) · P/(P - leaf) < lower`;
* `attachCut n` (`attachment_bound`): `w · P/(P - leaf - ∑_tops best_t) < lower`, where `best_t`
  bounds the first attaching parent whose largest open child is `t`. Candidates come from the
  successors up to `PE = min(2^bits - 1, 8E)`; the scan stops at the first Graham bound
  `⌈2P/(r+1)⌉ ≤ best`, and parents above `PE` count `⌈2P/(PE+2)⌉`;
* the candidates in `(D, PE]` are sorted by prime. The loop stops at the first candidate above
  `E` or with `attachCut (p-1) || forcesNext (p-1)` (the solver's `break`) and recurses on the
  others.

`run` returns the number of nodes of a closed subtree and `0` on failure (window reached,
horizon reached, out of fuel). `closed := 0 < run`.
-/

namespace SharpCheck

open TernaryCheck (Cand keep successors update)

/-- Ceiling division. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Parent scan of `path_mass` (same text as `TernaryPaths.scan`). -/
def scan (P L r : Nat) (keep : Nat → Bool) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

/-- `path_mass` of `largest_ternary.py` (same text as `TernaryPaths.pathMass`). -/
def pathMass (P L : Nat) (keep : Nat → Bool) : Nat → Nat → Nat
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

/-- The fixed data of one search. -/
structure Cfg where
  s : Nat
  v : Nat
  bits : Nat
  /-- mass scale -/
  P : Nat
  /-- chain-mass oracle -/
  pm : Nat → Nat
  /-- leaf-mass oracle `(sp, n)` -/
  leaf : Nat → Nat → Nat

namespace Cfg
variable (C : Cfg)
def B : Nat := 2 ^ C.bits
def tnum : Nat := 3 ^ (C.v - 1)
def tden : Nat := 2 ^ C.s
/-- The floor `3^v·B / (2^s·(B+1))`. -/
def lnum : Nat := 3 ^ (C.v - 1) * 2 ^ C.bits
def lden : Nat := 2 ^ C.s * (2 ^ C.bits + 1)
end Cfg

/- ## Leaf tables (the `suffix` lists of `largest_ternary.py`) -/

/-- `bisect_right`: the entry of the first leaf above `n`, else `last`. Entries ascend. -/
def leafAt : List (Nat × Nat) → Nat → Nat → Nat
  | [], last, _ => last
  | (r, m) :: rest, last, n => cond (Nat.ble r n) (leafAt rest last n) m

/-- Leaves `w - 1`, `w = 2^i·w0 ≤ B + 1`, kept by `keep`, with exponent `j`, ascending. -/
def leavesW (B j : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f+1, w => cond (Nat.blt (B + 1) w) [] <|
      cond (keep (w - 1)) ((w - 1, j) :: leavesW B j f (2 * w)) (leavesW B j f (2 * w))

/-- Insert by first component (ascending). -/
def insFst : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insFst x ys)

/-- All leaves `2·3^j·2^i - 1 ≤ B` with `j < f`, ascending. -/
def leaves (B f : Nat) : List (Nat × Nat) :=
  ((List.range f).map (fun j => leavesW B j (B + 2) (2 * 3 ^ j))).flatten.foldr insFst []

/-- `TernaryPaths.knapTable` (same text): `[best 0, …, best b]`, items processed from the last. -/
def knapTable (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

/-- `TernaryPaths.knapBest`. -/
def knapBest (w : Nat → Nat) (b : Nat) (items : List (Nat × Nat)) : Nat := (knapTable w b items).getD b 0

/-- One pass from the largest leaf: the entries `(r_i, beyond + knapBest w b (ℓ.drop i))` and
`knapTable w b ℓ`. This is the `suffix` list of `largest_ternary.py`. -/
def suffixTab (w : Nat → Nat) (b beyond : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], List.replicate (b+1) 0)
  | (r, j) :: rest =>
    match suffixTab w b beyond rest with
    | (es, t) =>
      let t' := (List.range (b+1)).map (fun i =>
        if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)
      ((r, beyond + t'.getD b 0) :: es, t')

/-- The table for `sp` spent units: `(entries, beyond)`, budget `v - 2 - sp` below `2^bits`,
`⌈4P(v-sp)/(2^bits+2)⌉` above. -/
def leafTable (v bits P : Nat) (pm : Nat → Nat) (sp : Nat) : List (Nat × Nat) × Nat :=
  let beyond := cdiv (4 * P * (v - 1 - sp + 1)) (2 ^ bits + 2)
  ((suffixTab pm (v - 2 - sp) beyond (leaves (2 ^ bits) (v - 1 - sp))).1, beyond)

/-- Tables for `sp = 0, …, v - 2`. -/
def leafTables (v bits P : Nat) (pm : Nat → Nat) : List (List (Nat × Nat) × Nat) :=
  (List.range (v - 1)).map (leafTable v bits P pm)

/-- The leaf oracle of a table list. -/
def leafOf (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  let t := tabs.getD sp ([], 0)
  leafAt t.1 t.2 n

/-- The path-mass oracle of `largest_ternary.py`. -/
def pmOf (bits : Nat) : Nat → Nat := pathMass (2 ^ (bits + 40)) 4 keep 3

/-- The leaf tables of `largest_ternary.py s v bits`. -/
def tablesOf (v bits : Nat) : List (List (Nat × Nat) × Nat) :=
  leafTables v bits (2 ^ (bits + 40)) (pmOf bits)

/-- The configuration of `largest_ternary.py s v bits`, from given tables. -/
def cfgOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) : Cfg :=
  { s, v, bits, P := 2 ^ (bits + 40), pm := pmOf bits, leaf := leafOf tabs }

/- ## The two cuts -/

/-- `(1+2/n)^t ≤ n/(n-2t)` for the tops, the leaf table for leaves. -/
def forcesNext (C : Cfg) (num den t sp n : Nat) : Bool :=
  Nat.blt (2 * t) n && Nat.blt (C.leaf sp n) C.P &&
    Nat.blt (num * n * C.P * C.lden) (den * C.lnum * (n - 2 * t) * (C.P - C.leaf sp n))

/-- Candidate parents whose largest open child is `t` (`g.max? = some t`), in list order. -/
def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  cs.filterMap (fun c => cond (c.2.1.max? == some t) (some c.1) none)

/-- Running maximum of `pm` over the candidates above `n`, stopped by the Graham bound. -/
def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) : List Nat → Nat → Nat
  | [], best => best
  | r :: rs, best =>
    cond (Nat.ble r n) (bestAt P pm n rs best) <|
      cond (Nat.ble (cdiv (2 * P) (r + 1)) best) best (bestAt P pm n rs (max best (pm r)))

/-- `∑_tops best_t`, each starting at the Graham bound of a parent above `PE`. -/
def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) : List (List Nat) → Nat
  | [] => 0
  | ps :: rest => bestAt P pm n ps (cdiv (2 * P) (PE + 2)) + attachSum P pm PE n rest

/-- `w · P/(P - m) < lower`. -/
def massCut (C : Cfg) (num den m : Nat) : Bool :=
  Nat.blt m C.P && Nat.blt (num * C.P * C.lden) (den * C.lnum * (C.P - m))

def attachCut (C : Cfg) (num den sp : Nat) (pars : List (List Nat)) (PE n : Nat) : Bool :=
  massCut C num den (C.leaf sp n + attachSum C.P C.pm PE n pars)

/- ## The search -/

/-- `end`: the first doubling `E ≥ E0` with `forcesNext E`, provided `E < 2^bits`. -/
def findEnd (C : Cfg) (num den t sp : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, E => cond (Nat.ble C.B E) none <|
      cond (forcesNext C num den t sp E) (some E) (findEnd C num den t sp k (2 * E))

/-- Insertion by prime (candidate primes are distinct). -/
def insCand : Cand → List Cand → List Cand
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insCand x ys)

def sortCands (cs : List Cand) : List Cand := cs.foldr insCand []

/-- Continue with `k c` unless the child count `c` is `0` (failure). -/
def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  match c with
  | 0 => 0
  | c+1 => k (c+1)

/-- The candidate loop: stop at the first prime above `E` or cut at `p - 1`; otherwise recurse
and add the child count. -/
def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) : List Cand → Nat → Nat
  | [], acc => acc
  | (p, g, e) :: rest, acc =>
    cond (Nat.blt E p || cut (p - 1)) acc <|
      bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun c => loop E cut rec num den sp tops rest (acc + c))

/-- A node `(num, den, tops, H, sp)`: start, end and parent cutoff, sorted candidates and the
parent lists of the tops, then the loop. Split out so that the computed values are arguments. -/
def body (C : Cfg) (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat)
    (tops : List Nat) (E : Nat) (cs : List Cand) : Nat :=
  loop E (fun n => attachCut C num den sp (tops.map (fun t => parentsOf t cs)) (Nat.min (C.B - 1) (8 * E)) n ||
      forcesNext C num den tops.length sp n) rec num den sp tops cs 1

/-- States refuted separately (each by its own check). -/
abbrev Frontier := List TernaryCheck.State

def run (C : Cfg) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) 1 <|
    cond (Nat.ble (C.tnum * den) (num * C.tden)) 1 <|
    cond (Nat.ble (C.lnum * den) (num * C.lden)) 0 <|
    let D := Nat.max H (num * C.tden / (C.tnum * den - num * C.tden))
    match findEnd C num den tops.length sp 128 (Nat.max D (2 * tops.length + 1)) with
    | none => 0
    | some E =>
      body C (run C fr f) num den sp tops E
        (sortCands (successors tops D (Nat.min (C.B - 1) (8 * E)) (C.v - 1 - sp)))

def closed (C : Cfg) (fr : Frontier) (f num den : Nat) (tops : List Nat) (H sp : Nat) : Bool :=
  Nat.blt 0 (run C fr f num den tops H sp)

end SharpCheck

end

section -- SharpLemmas

/-
Section: Pure lemmas about the sharp checker

* `pathMass_eq`: the core copy equals `TernaryPaths.pathMass`, so `pm_le` bounds every chain mass.
* `mem_sortCands`, `sorted_sortCands`; `loop_spec` (the `break` of the solver); `findEnd_spec`;
  `successors_gt` (every candidate exceeds `D`).
-/

namespace SharpCheck

open TernaryCheck (Cand keep successors emitW emitV subsets jump)

/- ## Copies of the `TernaryPaths` recursions -/

theorem cdiv_eq (a b : ℕ) : cdiv a b = TernaryPaths.cdiv a b := rfl

theorem scan_eq (P L r : ℕ) (kp : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n acc, scan P L r kp f n acc = TernaryPaths.scan P L r kp f n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [scan, TernaryPaths.scan, ← cdiv_eq]
    split <;> simp only [ih]

theorem pathMass_eq (P L : ℕ) (kp : ℕ → Bool) :
    ∀ d r, pathMass P L kp d r = TernaryPaths.pathMass P L kp d r := by
  intro d
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have hf : pathMass P L kp d = TernaryPaths.pathMass P L kp d := funext ih
    rw [pathMass, TernaryPaths.pathMass, scan_eq, hf, cdiv_eq]

/-- The path-mass oracle of `largest_ternary.py` bounds every chain mass of a support whose
primes all pass `keep`. -/
theorem pm_le {X : Finset ℕ} (c : TernaryPaths.Support X) (hkeep : ∀ y ∈ X, keep y = true)
    (bits : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((2 ^ (bits + 40) : ℕ) : ℚ) * TernaryPaths.mass X q ≤ pmOf bits q := by
  rw [pmOf, pathMass_eq]
  exact TernaryPaths.mass_le_pathMass c hkeep 3 q hq

/- ## Sorting, the loop, the end search -/

theorem mem_insCand {x y : Cand} : ∀ {l : List Cand}, y ∈ insCand x l ↔ y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => simp [insCand]
  | cons z zs ih =>
    unfold insCand
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_sortCands {y : Cand} : ∀ {l : List Cand}, y ∈ sortCands l ↔ y ∈ l := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    rw [mem_insCand, ih, List.mem_cons]

theorem insCand_sorted (x : Cand) :
    ∀ {l : List Cand}, l.Pairwise (fun a b => a.1 ≤ b.1) →
      (insCand x l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => intro _; simp [insCand]
  | cons y ys ih =>
    intro h
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold insCand
    by_cases hxy : x.1 ≤ y.1
    · rw [TernaryCheck.ble_iff.mpr hxy, cond_true]
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hy z hz)
    · rw [TernaryCheck.ble_false hxy, cond_false]
      refine List.Pairwise.cons ?_ (ih hys)
      intro z hz
      rcases mem_insCand.mp hz with rfl | hz
      · omega
      · exact hy z hz

theorem sorted_sortCands : ∀ l : List Cand, (sortCands l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    exact insCand_sorted z ih

theorem bind0_ne {c : ℕ} {k : ℕ → ℕ} (h : bind0 c k ≠ 0) : c ≠ 0 ∧ k c ≠ 0 := by
  cases c with
  | zero => exact absurd rfl h
  | succ c => exact ⟨by omega, h⟩

/-- The candidate loop: every candidate is either preceded (or met) by a candidate above `E` or
cut at its predecessor, or its child closes. -/
theorem loop_spec {E : ℕ} {cut : ℕ → Bool} {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    {num den sp : ℕ} {ts : List ℕ} :
    ∀ (cs : List Cand) (acc : ℕ), cs.Pairwise (fun a b => a.1 ≤ b.1) →
      loop E cut rec num den sp ts cs acc ≠ 0 → ∀ x ∈ cs,
        (∃ y ∈ cs, y.1 ≤ x.1 ∧ (E < y.1 ∨ cut (y.1 - 1) = true)) ∨
          rec (num * (x.1 + 1)) (den * x.1) (TernaryCheck.update ts x.2.1 x.1) x.1 (sp + x.2.2) ≠ 0 := by
  intro cs
  induction cs with
  | nil => intro _ _ _ x hx; simp at hx
  | cons y rest ih =>
    intro acc hs h x hx
    obtain ⟨p, g, e⟩ := y
    obtain ⟨hy, hrest⟩ := List.pairwise_cons.mp hs
    rw [loop] at h
    by_cases hc : (Nat.blt E p || cut (p - 1)) = true
    · left
      refine ⟨(p, g, e), List.mem_cons_self, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hy x hx
      · rcases Bool.or_eq_true_iff.mp hc with h1 | h1
        · exact Or.inl (TernaryCheck.blt_iff.mp h1)
        · exact Or.inr h1
    · rw [Bool.not_eq_true] at hc
      rw [hc, cond_false] at h
      obtain ⟨h1, h2⟩ := bind0_ne h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr h1
      · rcases ih _ hrest h2 x hx with ⟨z, hz, hzx, hz'⟩ | h
        · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hzx, hz'⟩
        · exact Or.inr h

theorem findEnd_spec {C : Cfg} {num den t sp : ℕ} :
    ∀ k E0 E, findEnd C num den t sp k E0 = some E →
      forcesNext C num den t sp E = true ∧ E < C.B ∧ E0 ≤ E := by
  intro k
  induction k with
  | zero => intro E0 E h; simp [findEnd] at h
  | succ k ih =>
    intro E0 E h
    rw [findEnd] at h
    by_cases hb : C.B ≤ E0
    · rw [TernaryCheck.ble_iff.mpr hb, cond_true] at h; simp at h
    rw [TernaryCheck.ble_false hb, cond_false] at h
    cases hf : forcesNext C num den t sp E0 <;> rw [hf] at h <;>
      simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases h; exact ⟨hf, by omega, le_rfl⟩

/- ## Every candidate lies above `D` -/

theorem emitW_gt {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitW D N g e f w acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro w acc h x hx; exact h x hx
  | succ f ih =>
    intro w acc h x hx
    rw [emitW] at hx
    by_cases h1 : N + 1 < w
    · rw [TernaryCheck.blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [TernaryCheck.blt_false h1, cond_false] at hx
    by_cases h2 : w ≤ D + 1
    · rw [TernaryCheck.ble_iff.mpr h2, cond_true] at hx; exact ih _ _ h x hx
    rw [TernaryCheck.ble_false h2, cond_false] at hx
    refine ih _ _ ?_ x hx
    intro y hy
    cases hk : keep (w - 1) <;> rw [hk] at hy <;> simp only [cond_true, cond_false] at hy
    · exact h y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · show D < w - 1; omega
      · exact h y hy

theorem emitV_gt {D N : ℕ} {g : List ℕ} :
    ∀ f e m (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitV D N g f e m acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro e m acc h x hx; exact h x hx
  | succ f ih =>
    intro e m acc h x hx
    rw [emitV] at hx
    by_cases h1 : N + 1 < 2 * m
    · rw [TernaryCheck.blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [TernaryCheck.blt_false h1, cond_false] at hx
    exact ih _ _ _ (emitW_gt _ _ _ h) x hx

theorem subsets_gt {D N b : ℕ} :
    ∀ (ts : List ℕ) m (g : List ℕ) (acc : List Cand), (∀ x ∈ acc, D < x.1) →
      ∀ x ∈ subsets D N b ts m g acc, D < x.1 := by
  intro ts
  induction ts with
  | nil => intro m g acc h x hx; exact h x hx
  | cons t rest ih =>
    intro m g acc h x hx
    rw [subsets] at hx
    refine ih _ _ _ ?_ x hx
    by_cases h1 : N + 1 < 2 * (m * t)
    · rw [TernaryCheck.blt_iff.mpr h1, cond_true]; exact h
    rw [TernaryCheck.blt_false h1, cond_false]
    exact ih _ _ _ (emitV_gt _ _ _ _ h)

theorem successors_gt {ts : List ℕ} {D N b : ℕ} {x : Cand} (hx : x ∈ successors ts D N b) :
    D < x.1 :=
  subsets_gt ts 1 [] _ (emitV_gt b 0 1 [] (by simp)) x hx

end SharpCheck

end

section -- SharpAttachments

/- Soundness of the sorted, early-terminating attachment scan. -/

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)
open SharpCheck (parentsOf bestAt sortCands attachSum)
open TernaryCheck (Cand)

private theorem ble_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq_true_of_le h]
  · simpa [h] using TernaryCheck.ble_false h

theorem mem_parentsOf {q t j : ℕ} {g : List ℕ} {cs : List Cand}
    (hm : (q,g,j) ∈ cs) (ht : g.max? = some t) : q ∈ parentsOf t cs := by
  exact List.mem_filterMap.mpr ⟨(q,g,j), hm, by simp [ht]⟩

theorem pairwise_parentsOf (t : ℕ) {cs : List Cand}
    (hs : cs.Pairwise (fun a b => a.1 ≤ b.1)) : (parentsOf t cs).Pairwise (· ≤ ·) := by
  induction cs with
  | nil => simp [parentsOf]
  | cons a cs ih =>
    obtain ⟨ha, hcs⟩ := List.pairwise_cons.mp hs
    by_cases h : (a.2.1.max? == some t) = true
    · simp only [parentsOf, List.filterMap_cons, h, cond_true, List.pairwise_cons]
      refine ⟨?_, ih hcs⟩
      intro z hz
      obtain ⟨b, hb, hval⟩ := List.mem_filterMap.mp hz
      cases hbval : (b.2.1.max? == some t) <;>
        simp only [hbval, cond_true, cond_false, reduceCtorEq, Option.some.injEq] at hval
      exact hval ▸ ha b hb
    · simpa [parentsOf, h] using ih hcs

theorem bestAt_ge_start (P : ℕ) (pm : ℕ → ℕ) (n : ℕ) (rs : List ℕ) (b : ℕ) :
    b ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : x ≤ n
    · simpa [bestAt,ble_decide,h] using ih b
    · by_cases hc : SharpCheck.cdiv (2*P) (x+1) ≤ b
      · simp [bestAt,ble_decide,h,hc]
      · simpa [bestAt,ble_decide,h,hc] using (le_max_left b (pm x)).trans (ih _)

/-- The early exit accounts for every later parent using the monotone Graham bound. -/
theorem bestAt_covers {X : Finset ℕ} (c : Support X) {P n q : ℕ} {pm : ℕ → ℕ}
    (hq : q ∈ X) (hn : n < q) (hw : (P:ℚ) * mass X q ≤ pm q) (rs : List ℕ)
    (hs : rs.Pairwise (· ≤ ·)) (hm : q ∈ rs) (b : ℕ) :
    (P:ℚ) * mass X q ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hr, hsorted⟩ := List.pairwise_cons.mp hs
    by_cases h : r ≤ n
    · have htail : q ∈ rs := (List.mem_cons.mp hm).resolve_left (by omega)
      simpa [bestAt,ble_decide,h] using ih hsorted htail b
    · by_cases hc : SharpCheck.cdiv (2*P) (r+1) ≤ b
      · have hrq : r ≤ q := by
          rcases List.mem_cons.mp hm with rfl | hmem
          · rfl
          · exact hr _ hmem
        have he : r-1 < q := by omega
        have hb := mass_le_free (P := P) c hq he
        have hden : r-1+2 = r+1 := by omega
        rw [hden] at hb
        simpa [bestAt,ble_decide,h,hc] using hb.trans (by exact_mod_cast hc : (TernaryPaths.cdiv (2*P) (r+1) : ℚ) ≤ b)
      · simp only [bestAt, ble_decide, h, hc, decide_false, cond_false]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hw.trans (by exact_mod_cast (le_max_right b (pm q)).trans (bestAt_ge_start ..))
        · exact ih hsorted hm _

/-- The list sum in the executable equals the sum over distinct tops. -/
theorem attachSum_eq (P : ℕ) (pm : ℕ → ℕ) (E n : ℕ) (cs : List Cand) {ts : List ℕ}
    (hd : ts.Nodup) :
    attachSum P pm E n (ts.map (fun t => parentsOf t cs)) =
    ∑ t ∈ ts.toFinset, bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) := by
  induction ts with
  | nil => simp [attachSum]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hd
    simpa [attachSum, ht] using congrArg
      (fun a => bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) + a) (ih hts)

/-- The actual attachment sum of the executable bounds all attaching bottoms at the prefix. -/
theorem sharp_attach_sum {s v B D n E P sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {pm : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ pm q) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤
      attachSum P pm E n (ts.map (fun t => parentsOf t
        (sortCands (TernaryCheck.successors ts D E (v - 1 - sp))))) := by
  classical
  let cands := TernaryCheck.successors ts D E (v - 1 - sp)
  let M (t : ℕ) := bestAt P pm n (parentsOf t (sortCands cands)) (SharpCheck.cdiv (2*P) (E+2))
  let support : Support X := ⟨c.prime, c.closed, c.unique⟩
  have hbound (q : ℕ) (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
      (P:ℚ) * mass X q ≤ M (bigChild q) := by
    have qx := (mem_bottoms hq).1
    by_cases hsmall : q ≤ E
    · obtain ⟨g, hm, hmax⟩ := attach_cover_of_spent_le c hv hn hD hE hsp hd hts hq h0 hsmall
      apply bestAt_covers support qx (mem_bottoms hq).2.1 (hw q qx) _
        (pairwise_parentsOf _ (SharpCheck.sorted_sortCands cands))
      exact mem_parentsOf (SharpCheck.mem_sortCands.mpr hm) hmax
    · exact (mass_le_free support qx (by omega : E < q)).trans (by
        exact_mod_cast bestAt_ge_start P pm n (parentsOf (bigChild q) (sortCands cands))
          (SharpCheck.cdiv (2*P) (E+2)))
  rw [Finset.mul_sum, attachSum_eq _ _ _ _ _ hd, hts, Nat.cast_sum]
  exact attach_sum_le support n (f := fun q => (P:ℚ) * mass X q) (M := fun t => (M t : ℚ))
    (fun _ => by positivity) hbound

end BalanceProfile

end

section -- SharpCuts

/- The executable's integer cut tests contradict the strict lower weight bound. -/

namespace BalanceProfile

open TernarySupport (weight tops)
open TernaryPaths
open SharpCheck (Cfg)

theorem refute_massCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n m : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hm : (C.P:ℚ) * ∑ q ∈ bottoms X n, mass X q ≤ m)
    (hcut : SharpCheck.massCut C num den m = true) : False := by
  simp only [SharpCheck.massCut, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨hmP, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  have hmlt : (m:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hmP)
  apply refute_additive (n := n) ⟨c.prime,c.closed,c.unique⟩ c.window.1
    ((le_div_iff₀ hP).mpr (by linarith only [hm])) hmlt
  have hiq : (num:ℚ) * C.P * ((2:ℚ)^C.s * ((2:ℚ)^C.bits+1)) <
      (den:ℚ) * ((3:ℚ)^(C.v - 1) * (2:ℚ)^C.bits) * ((C.P:ℚ)-m) := by
    unfold Cfg.lden Cfg.lnum at hi
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hmP.le] using
      (Nat.cast_lt (α := ℚ)).mpr hi
  rw [← hw]
  unfold target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

theorem refute_forcesNext {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n t sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (ht : t = (tops (X.filter (· ≤ n))).card)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n) (hcut : SharpCheck.forcesNext C num den t sp n = true) : False := by
  simp only [SharpCheck.forcesNext, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨⟨htn, hlP⟩, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  let support : Support X := ⟨c.prime,c.closed,c.unique⟩
  have hatt := attach_sum_le support n (f := mass X) (M := fun _ => 2 / (n:ℚ))
    (fun _ => by positivity) (fun q hq _ => by
      obtain ⟨hqx, hnq, _⟩ := mem_bottoms hq
      apply (mass_le_two support q (by omega)).trans
      apply div_le_div_of_nonneg_left (by norm_num) hn
      exact_mod_cast (show n ≤ q+1 by omega))
  simp only [Finset.sum_const, nsmul_eq_mul, ← ht] at hatt
  have hA : (t:ℚ) * (2/n) < 1 := by
    rw [mul_div_assoc', div_lt_one hn]
    exact_mod_cast (show t * 2 < n by omega)
  have hL : (C.leaf sp n:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hlP)
  apply refute_split support c.window.1 hatt hA
    ((le_div_iff₀ hP).mpr (by linarith only [hleaf])) hL
  unfold Cfg.lden Cfg.lnum at hi
  have hiq := (Nat.cast_lt (α := ℚ)).mpr hi
  push_cast [Nat.cast_sub htn.le, Nat.cast_sub hlP.le] at hiq
  rw [← hw]
  unfold target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

/-- The sorted successors and the leaf bound together discharge the executable attachment cut. -/
theorem refute_attachCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den D n E sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hv : 2 ≤ C.v) (hn : n ≤ C.B) (hD : D ≤ n) (hE : E ≤ C.B)
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n)
    (hcut : SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands
        (TernaryCheck.successors ts D E (C.v - 1 - sp)))))
      E n = true) : False := by
  apply refute_massCut c hd hw _ hcut
  have ha := sharp_attach_sum c hv hn hD hE hsp hnd hts hpm
  rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0), mul_add]
  push_cast
  linarith only [ha, hleaf]

end BalanceProfile

end

section -- SearchBridge

/- The structural balance data imply the finite checker’s least-step and gap hypotheses. -/

namespace BalanceProfile

open TernarySupport (weight spent tops)

theorem steps {s v bits : ℕ} (hv : 2 ≤ v) {X : Finset ℕ} (c : Data s v (2^bits) X) :
    TernaryData.Steps s v bits X := by
  classical
  refine ⟨fun p hp => ⟨(c.prime p hp).1, (c.prime p hp).2, c.excl p hp⟩, ?_, ?_⟩
  · change (2:ℚ)^s * weight X < 3^(v - 1)
    have hu : weight X < (3:ℚ)^(v - 1) / 2^s := c.window.2
    simpa [mul_comm] using (lt_div_iff₀ (by positivity)).mp hu
  · intro K hK p hp hlt hmin hbits
    obtain ⟨j, hj, U, hU, he⟩ := c.least_shift hK hp hmin
    refine ⟨j, (p+1).factorization 3, hj, ?_, U, hU, he⟩
    have hsub : insert p K ⊆ X.filter (· ≤ 2^bits) := by
      refine Finset.insert_subset (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hbits.le⟩) ?_
      exact fun t ht => Finset.mem_filter.mpr ⟨hK ht, ((hlt t ht).trans hbits).le⟩
    have hsum : spent (insert p K) ≤ v-2 := (Finset.sum_le_sum_of_subset hsub).trans c.cap
    unfold TernarySupport.spent at hsum
    rw [Finset.sum_insert (Finset.mem_sdiff.mp hp).2] at hsum
    change spent K + (p+1).factorization 3 + 2 ≤ v
    unfold TernarySupport.spent
    omega

end BalanceProfile
end

section -- SharpSound

/-
Section: Soundness of the sharp search recursion

`run C fr f num den ts H sp ≠ 0`, for a node state satisfying `Inv` (the exact prefix
`K = X ∩ [1, H]`, its weight, its open tops and its exact ternary spending), refutes every
`BalanceProfile.Data C.s C.v (2^C.bits) X` set, given:

* `CutOK C X`: each of the two Boolean cuts (`forcesNext`, `attachCut` with the node's parent
  lists) is contradictory at an exact prefix `X ∩ [1, n]` with `n < 2^bits`. This is where the
  numerical lemmas enter (`TernaryPaths.node_refute_split`, `node_refute`, the leaf table and the
  attachment bound); it is a named hypothesis here.
* every frontier state refuted separately.

The recursion itself (start, end, candidate completeness, the `break` of the solver, the child
invariant) is proved here: `run_sound`, `Refuted`, `refuted_of_run`, `finite_of_refuted`,
`finite_of_root`.
-/

namespace SharpCheck

open TernaryCheck (Cand keep successors update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)

/-- Node invariant at the exact prefix `X ∩ [1, H]`; `sp` is its exact ternary spending. -/
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧ ts.Nodup ∧
    ts.toFinset = tops (X.filter (· ≤ H)) ∧ sp = spent (X.filter (· ≤ H))

/-- The two cuts are contradictory at every exact prefix `X ∩ [1, n]` with `n < 2^bits`
(`attachCut` with the parent lists of the successors in `(D, E]`, `D ≤ n`, `E < 2^bits`). -/
structure CutOK (C : Cfg) (X : Finset ℕ) : Prop where
  forces : ∀ (num den : ℕ) (ts : List ℕ) (n sp : ℕ), Inv X num den ts n sp → n < C.B →
    forcesNext C num den ts.length sp n = true → False
  attach : ∀ (num den : ℕ) (ts : List ℕ) (n sp D E : ℕ), Inv X num den ts n sp → D ≤ n →
    n < C.B → E < C.B →
    attachCut C num den sp (ts.map (fun t => parentsOf t (sortCands (successors ts D E (C.v - 1 - sp)))))
      E n = true → False

theorem weight_mono' {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  TernarySound.weight_mono h

theorem weight_insert' {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K :=
  TernarySound.weight_insert hp

/-- With no prime of `X` in `(H, n]`, the prefix at `n` is the prefix at `H`. -/
theorem filter_shift {X : Finset ℕ} {H n : ℕ} (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    X.filter (· ≤ n) = X.filter (· ≤ H) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxn⟩
    refine ⟨hx, ?_⟩
    by_contra h
    have := hmiss x hx (by omega)
    omega
  · rintro ⟨hx, hxH⟩
    exact ⟨hx, by omega⟩

theorem inv_shift {X : Finset ℕ} {num den : ℕ} {ts : List ℕ} {H sp n : ℕ}
    (hI : Inv X num den ts H sp) (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    Inv X num den ts n sp := by
  unfold Inv at hI ⊢
  rwa [filter_shift hHn hmiss]

theorem B_pos (C : Cfg) : 0 < C.B := by unfold Cfg.B; positivity

theorem run_sound {C : Cfg} {X : Finset ℕ} (c : BalanceProfile.Data C.s C.v C.B X) (hv : 2 ≤ C.v)
    (cut : CutOK C X) (fr : Frontier)
    (hfr : ∀ st ∈ fr, Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, run C fr f num den ts H sp ≠ 0 → Inv X num den ts H sp →
      False := by
  have steps : TernaryData.Steps C.s C.v C.bits X := BalanceProfile.steps (bits := C.bits) hv c
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd rfl h
  | succ f ih =>
    intro num den ts H sp hrun hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ C.s := by positivity
    have hupper : weight X < (3 : ℚ) ^ (C.v - 1) / 2 ^ C.s := c.window.2
    rw [run] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun
    -- the prefix already reaches the target
    by_cases h1 : C.tnum * den ≤ num * C.tden
    · have h1q : ((3 ^ (C.v - 1) * den : ℕ) : ℚ) ≤ ((num * 2 ^ C.s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ (C.v - 1) / 2 ^ C.s ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h2s hdq]; linarith
      linarith [weight_mono' hKX]
    rw [ble_false h1, cond_false] at hrun
    -- the window
    by_cases h2 : C.lnum * den ≤ num * C.lden
    · rw [ble_iff.mpr h2, cond_true] at hrun; exact hrun rfl
    rw [ble_false h2, cond_false] at hrun
    dsimp only at hrun
    generalize hD : Nat.max H (num * C.tden / (C.tnum * den - num * C.tden)) = D at hrun
    cases hEq : findEnd C num den ts.length sp 128 (Nat.max D (2 * ts.length + 1)) with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0⟩ := findEnd_spec _ _ _ hEq
      have hDE : D ≤ E := le_trans (Nat.le_max_left _ _) hE0
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      set PE := Nat.min (C.B - 1) (8 * E) with hPE
      have hPEB : PE < C.B := by
        have := B_pos C; rw [hPE]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hEPE : E ≤ PE := by rw [hPE]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      set cs := sortCands (successors ts D PE (C.v - 1 - sp)) with hcs
      rw [body] at hrun
      -- both cuts are contradictory once every unseen prime exceeds `n ≥ D`
      have hcut : ∀ n, D ≤ n → n < C.B → (∀ p ∈ X, H < p → n < p) →
          (attachCut C num den sp (ts.map (fun t => parentsOf t cs)) PE n ||
            forcesNext C num den ts.length sp n) = true → False := by
        intro n hDn hnB hmiss hc
        have hI' := inv_shift ⟨hden, hw, hnd, hts, hsp⟩ (hHD.trans hDn) hmiss
        rcases Bool.or_eq_true_iff.mp hc with ha | hf
        · exact cut.attach num den ts n sp D PE hI' hDn hnB hPEB ha
        · exact cut.forces num den ts n sp hI' hnB hf
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      · -- the least unseen prime `p`
        have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
        have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
          obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
          exact hpmin t htX (by
            by_contra h
            exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))
        -- `p` exceeds the start `D`
        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (C.tnum * den - num * C.tden) ≤ num * C.tden :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * C.tden ≤ C.tnum * den := by omega
          have hmq : (p : ℚ) * (3 ^ (C.v - 1) * den - num * 2 ^ C.s) ≤ num * 2 ^ C.s := by
            have : ((p * (C.tnum * den - num * C.tden) : ℕ) : ℚ) ≤ ((num * C.tden : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [Cfg.tnum, Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ (C.v - 1) / 2 ^ C.s ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h2s (by positivity)]
            nlinarith
          linarith
        -- its shift and its candidate
        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        set w := (p + 1).factorization 3 with hwdef
        have hpB : p < C.B := lt_of_le_of_lt hpE hEB
        have hcap : sp + w + 2 ≤ C.v := by
          have hsub : insert p K ⊆ X.filter (· ≤ C.B) := by
            refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hpX, hpB.le⟩) ?_
            intro t ht
            obtain ⟨htX, htH⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htX, by omega⟩
          have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub).trans
            c.cap
          rw [Finset.sum_insert hpK] at hle
          rw [hsp]
          unfold spent
          omega
        have hpo := c.prime p hpX
        have hkeep := TernaryCheck.keep_of_prime hpo.1 hpo.2 (c.excl p hpX)
        have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have h := List.mem_toFinset.mpr ht
          rw [hts] at h
          exact (c.prime t (hKX (Finset.mem_filter.mp h).1)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := TernaryCheck.successors_mem hnd hpos hUts hj hshift hpD
          (hpE.trans hEPE) (show w < C.v - 1 - sp by omega) hkeep
        have hgc : (p, g, w) ∈ cs := mem_sortCands.mpr hg
        rcases loop_spec cs 1 (sorted_sortCands _) hrun (p, g, w) hgc with
          ⟨y, hy, hyp, hyc⟩ | hchild
        · -- an earlier candidate stopped the loop
          have hyD : D < y.1 := successors_gt (mem_sortCands.mp hy)
          rcases hyc with hyE | hyc
          · simp only at hyp; omega
          · exact hcut (y.1 - 1) (by omega) (by simp only at hyp; omega)
              (fun q hq hHq => by have := hpmin q hq hHq; simp only at hyp; omega) hyc
        · -- the child of `p`
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
            constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
          · simp only
            rw [hK', weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast
            field_simp
          · simp only [update]
            refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
            intro hm
            have h := List.mem_toFinset.mpr (List.mem_of_mem_filter hm)
            rw [hts] at h
            exact hpK (Finset.mem_filter.mp h).1
          · simp only
            rw [hK']
            have ht := TernarySound.tops_insert steps hKX hpX hpK hlt hU hshift
            change tops (insert p K) = _ at ht
            rw [ht]
            ext t
            have hm : t ∈ ts ↔ t ∈ TernaryData.tops K := by
              rw [← List.mem_toFinset, hts]; exact Iff.rfl
            simp only [update, List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
              Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, hgU, hm]
          · simp only
            rw [hK']
            unfold spent at hsp ⊢
            rw [Finset.sum_insert hpK]
            omega
      · -- every unseen prime exceeds `E`: the end cut
        push Not at hex
        exact hcut E hDE hEB (fun q hq hHq => hex q hq hHq) (by rw [hfE, Bool.or_true])

theorem root_inv {s v B : ℕ} {X : Finset ℕ} (c : BalanceProfile.Data s v B X) : Inv X 1 1 [] 3 0 := by
  have hK : X.filter (· ≤ 3) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx; exact (c.prime x hx).2
  refine ⟨one_pos, ?_, List.nodup_nil, ?_, ?_⟩
  · rw [hK]; simp [weight]
  · rw [hK]; simp [tops]
  · rw [hK]; simp [spent]

end SharpCheck

end

section -- SharpLeafSound

/-
Section: Soundness of the leaf oracle of `SharpCheck`

`leaf_sound`: for `c : BalanceProfile.Data s v (2^bits) X`, `2 ≤ v`, the exact prefix
`K = X.filter (· ≤ n)` with `n ≤ 2^bits`, and any charge `sp ≤ spent K`,

  `P · ∑_{leaf bottoms above n} mass X q ≤ (cfgOf s v bits (tablesOf v bits)).leaf sp n`

with `P = 2^(bits+40)`. It is `TernaryPaths.leaf_sum_le` with the executable pieces identified:

* `SharpCheck.{cdiv, scan, pathMass}` are the `TernaryPaths` definitions (`pathMass_eq`);
* `suffixTab` lists `(r, beyond + knapBest (suffix from r))` (`suffixTab_eq`);
* `leafAt` returns `beyond + knapBest ℓ'` for a suffix `ℓ'` holding every item above `n`
  (`leafAt_suffix`, no sortedness needed);
* every leaf `q = 2^a 3^j - 1 ≤ B` with `keep q` and `j < f` is in `leaves B f` (`mem_leaves`);
* a smaller charge `sp` only enlarges the budget, `beyond` and the enumeration (`knapBest_mono`,
  `beyond_mono`).
-/

open scoped BigOperators

namespace SharpLeafSound

open TernarySupport TernaryPaths

/- The executable recursions are the `TernaryPaths` ones. -/

theorem cdiv_eq (a b : ℕ) : SharpCheck.cdiv a b = TernaryPaths.cdiv a b := rfl

theorem scan_eq (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n acc, SharpCheck.scan P L r keep f n acc = TernaryPaths.scan P L r keep f n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [SharpCheck.scan, TernaryPaths.scan, ← cdiv_eq]
    split <;> simp only [ih]

theorem pathMass_eq (P L : ℕ) (keep : ℕ → Bool) :
    ∀ d r, SharpCheck.pathMass P L keep d r = TernaryPaths.pathMass P L keep d r := by
  intro d
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have hf : SharpCheck.pathMass P L keep d = TernaryPaths.pathMass P L keep d := funext ih
    rw [SharpCheck.pathMass, TernaryPaths.pathMass, scan_eq, hf]
    rfl

/- Knapsack tables. -/

/-- Ascending entries of the leaf table: `(r, be + knapBest w b (suffix from r))`. -/
def specEntries (w : ℕ → ℕ) (b be : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (r, j) :: L => (r, be + knapBest w b ((r, j) :: L)) :: specEntries w b be L

/-- `suffixTab` builds the entries and the knapsack table of the whole list. -/
theorem suffixTab_eq (w : ℕ → ℕ) (b be : ℕ) :
    ∀ ℓ, SharpCheck.suffixTab w b be ℓ = (specEntries w b be ℓ, knapTable w b ℓ) := by
  intro ℓ
  induction ℓ with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    rw [SharpCheck.suffixTab, ih]
    simp only [specEntries, knapBest, knapTable]

theorem knapBest_nil (w : ℕ → ℕ) (b : ℕ) : knapBest w b [] = 0 := by
  simp [knapBest, knapTable, List.getD_eq_getElem?_getD]

/-- `leafAt` (`bisect_right`) picks the entry of a suffix that contains every item above `n`. -/
theorem leafAt_suffix (w : ℕ → ℕ) (b be n : ℕ) :
    ∀ ℓ : List (ℕ × ℕ), ∃ ℓ' : List (ℕ × ℕ), (∀ x ∈ ℓ, n < x.1 → x ∈ ℓ') ∧
      SharpCheck.leafAt (specEntries w b be ℓ) be n = be + knapBest w b ℓ' := by
  intro ℓ
  induction ℓ with
  | nil => exact ⟨[], by simp, by simp [SharpCheck.leafAt, specEntries, knapBest_nil]⟩
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    by_cases hr : r ≤ n
    · obtain ⟨ℓ', h1, h2⟩ := ih
      refine ⟨ℓ', fun x hx hxn => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with h | h
        · subst h; simp at hxn; omega
        · exact h1 x h hxn
      · rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_iff.mpr hr, cond_true]
        exact h2
    · refine ⟨(r, j) :: rest, fun x hx _ => hx, ?_⟩
      rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_false hr, cond_false]

theorem knap_mono (w : ℕ → ℕ) : ∀ (items : List (ℕ × ℕ)) (b b' : ℕ), b ≤ b' →
    knap w items b ≤ knap w items b' := by
  intro items
  induction items with
  | nil => intro b b' _; simp [knap]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b b' hb
    simp only [knap]
    by_cases hj : j ≤ b
    · rw [if_pos hj, if_pos (by omega)]
      exact max_le_max (ih b b' hb) (Nat.add_le_add_right (ih _ _ (by omega)) _)
    · rw [if_neg hj]
      refine (ih b b' hb).trans ?_
      split
      · exact le_max_left _ _
      · exact le_rfl

theorem knapBest_mono (w : ℕ → ℕ) {b b' : ℕ} (hb : b ≤ b') (items : List (ℕ × ℕ)) :
    knapBest w b items ≤ knapBest w b' items := by
  rw [knapBest, knapBest, knapTable_getD w b items b le_rfl, knapTable_getD w b' items b' le_rfl]
  exact knap_mono w items b b' hb

theorem beyond_mono (P B : ℕ) {m m' : ℕ} (hm : m ≤ m') : beyond P B m ≤ beyond P B m' := by
  unfold beyond cdiv
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_left (4 * P) (show m + 1 ≤ m' + 1 by omega)
  omega

/- Membership in the enumerated leaves. -/

theorem mem_insFst (x y : ℕ × ℕ) : ∀ ys, y ∈ SharpCheck.insFst x ys ↔ y = x ∨ y ∈ ys := by
  intro ys
  induction ys with
  | nil => simp [SharpCheck.insFst]
  | cons z zs ih =>
    unfold SharpCheck.insFst
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_foldr_insFst (y : ℕ × ℕ) :
    ∀ L : List (ℕ × ℕ), y ∈ L.foldr SharpCheck.insFst [] ↔ y ∈ L := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, mem_insFst, ih, List.mem_cons]

theorem mem_leavesW (B j : ℕ) : ∀ (fuel w i x : ℕ), i < fuel → x + 1 = w * 2^i → x ≤ B →
    TernaryCheck.keep x = true → (x, j) ∈ SharpCheck.leavesW B j fuel w := by
  intro fuel
  induction fuel with
  | zero => intro w i x hi; omega
  | succ f ih =>
    intro w i x hi hx hxB hk
    have hw : w ≤ B + 1 := by
      have : w ≤ w * 2^i := Nat.le_mul_of_pos_right w (by positivity)
      omega
    rw [SharpCheck.leavesW, TernaryCheck.blt_false (by omega), cond_false]
    rcases i with _ | i
    · have hxw : w - 1 = x := by simp at hx; omega
      rw [hxw, hk, cond_true]
      exact List.mem_cons_self
    · have hmem := ih (2 * w) i x (by omega) (by rw [hx, pow_succ]; ring) hxB hk
      cases TernaryCheck.keep (w - 1)
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem

/-- A leaf `q = 2^a 3^j - 1 ≤ B` (`a ≥ 1`) with `keep q` and `j < f` is enumerated. -/
theorem mem_leaves {B f q a j : ℕ} (ha : 1 ≤ a) (hq : q + 1 = 2^a * 3^j) (hB : q ≤ B)
    (hk : TernaryCheck.keep q = true) (hj : j < f) : (q, j) ∈ SharpCheck.leaves B f := by
  unfold SharpCheck.leaves
  rw [mem_foldr_insFst, List.mem_flatten]
  refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have hx : q + 1 = 2 * 3^j * 2^i := by rw [hq, pow_succ]; ring
  have hi : i < B + 2 := by
    have h1 : 2^i ≤ 2 * 3^j * 2^i := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : i < 2^i := Nat.lt_two_pow_self
    omega
  exact mem_leavesW B j (B + 2) (2 * 3^j) i q hi hx hB hk

/-- The leaf oracle at charge `sp ≤ v - 2`: `beyond + knapBest` over a suffix of the leaves that
holds every leaf above `n`. -/
theorem leafOf_eq {s v bits sp n : ℕ} (hsp : sp ≤ v - 2) (hv : 2 ≤ v) :
    ∃ ℓ' : List (ℕ × ℕ),
      (∀ x ∈ SharpCheck.leaves (2^bits) (v - 1 - sp), n < x.1 → x ∈ ℓ') ∧
      (SharpCheck.cfgOf s v bits (SharpCheck.tablesOf v bits)).leaf sp n =
        beyond (2^(bits+40)) (2^bits) (v - 1 - sp) +
          knapBest (SharpCheck.pmOf bits) (v - 2 - sp) ℓ' := by
  obtain ⟨ℓ', hsub, hval⟩ := leafAt_suffix (SharpCheck.pmOf bits) (v - 2 - sp)
    (beyond (2^(bits+40)) (2^bits) (v - 1 - sp)) n (SharpCheck.leaves (2^bits) (v - 1 - sp))
  refine ⟨ℓ', hsub, ?_⟩
  have htab : (SharpCheck.tablesOf v bits).getD sp ([], 0) =
      SharpCheck.leafTable v bits (2^(bits+40)) (SharpCheck.pmOf bits) sp := by
    unfold SharpCheck.tablesOf SharpCheck.leafTables
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  show SharpCheck.leafOf (SharpCheck.tablesOf v bits) sp n = _
  unfold SharpCheck.leafOf
  rw [htab]
  unfold SharpCheck.leafTable
  simp only []
  rw [suffixTab_eq]
  exact hval

/-- The scaled leaf-bottom mass at the exact prefix `X.filter (· ≤ n)` is at most the `SharpCheck`
leaf oracle at any charge `sp ≤ spent (X.filter (· ≤ n))`. -/
theorem leaf_sound {s v bits n sp : ℕ} {X : Finset ℕ} (c : BalanceProfile.Data s v (2^bits) X)
    (hv : 2 ≤ v) (hn : n ≤ 2^bits) (hsp : sp ≤ spent (X.filter (· ≤ n))) :
    ((2^(bits+40) : ℕ) : ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((SharpCheck.cfgOf s v bits (SharpCheck.tablesOf v bits)).leaf sp n : ℚ) := by
  classical
  set spK := spent (X.filter (· ≤ n)) with hspK
  have cs : Support X := ⟨c.prime, c.closed, c.unique⟩
  have hK : spK ≤ v - 2 := by
    refine le_trans ?_ c.cap
    exact Finset.sum_le_sum_of_subset (fun t ht => by
      obtain ⟨htX, htn⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htX, by omega⟩)
  have hkeep : ∀ y ∈ X, TernaryCheck.keep y = true := fun y hy =>
    TernaryCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  have hw : ∀ q ∈ X, ((2^(bits+40) : ℕ) : ℚ) * mass X q ≤ SharpCheck.pmOf bits q := by
    intro q hq
    rw [SharpCheck.pmOf, pathMass_eq]
    exact mass_le_pathMass cs hkeep 3 q (by have := (c.prime q hq).2; omega)
  obtain ⟨ℓ', hsub, hval⟩ := leafOf_eq (s := s) (bits := bits) (n := n) (show sp ≤ v - 2 by omega) hv
  have hcov : ∀ q ∈ X, n < q → q ≤ 2^bits → bigChild q = 0 →
      spK + (q+1).factorization 3 + 2 ≤ v → (q, (q+1).factorization 3) ∈ ℓ' := by
    intro q hq hnq hqB h0 hcost
    refine hsub _ ?_ hnq
    have hsh := shift_eq cs hq
    rw [odd3_eq_empty h0, Finset.prod_empty, mul_one] at hsh
    have hqo := c.prime q hq
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hqo.1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    exact mem_leaves ha hsh hqB (hkeep q hq) (by omega)
  have hnode := leaf_sum_le cs hv c.budget c.cap hn hw hcov
  have hmono : knapBest (SharpCheck.pmOf bits) (v - 2 - spK) ℓ' +
      beyond (2^(bits+40)) (2^bits) (v - 1 - spK) ≤
      beyond (2^(bits+40)) (2^bits) (v - 1 - sp) + knapBest (SharpCheck.pmOf bits) (v - 2 - sp) ℓ' := by
    have h1 := knapBest_mono (SharpCheck.pmOf bits) (show v - 2 - spK ≤ v - 2 - sp by omega) ℓ'
    have h2 := beyond_mono (2^(bits+40)) (2^bits) (show v - 1 - spK ≤ v - 1 - sp by omega)
    omega
  rw [hval]
  refine hnode.trans ?_
  exact_mod_cast hmono

end SharpLeafSound

end

section -- SharpBridge

/- Instantiate the sharp recurrence's two cut obligations from a sound table of leaf masses. -/

namespace BalanceProfile

open TernaryPaths
open TernarySupport (spent)
open SharpCheck (Cfg)

theorem cutOK_of_bounds {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (hv : 2 ≤ C.v)
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hL : ∀ n < C.B, (C.P:ℚ) *
      ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf (spent (X.filter (· ≤ n))) n) : SharpCheck.CutOK C X := by
  constructor
  · intro num den ts n sp hi hn hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_forcesNext c hd hw _ (hL n hn) hcut
    rw [← ht, List.toFinset_card_of_nodup hnd]
  · intro num den ts n sp D E hi hD hn hE hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    exact refute_attachCut c hd hw hv hn.le hD hE.le le_rfl hnd ht hpm (hL n hn) hcut

theorem cfg_cuts_of_leaf {s v bits : ℕ} {tabs : List (List (ℕ × ℕ) × ℕ)} {X : Finset ℕ}
    (c : Data s v (2^bits) X) (hv : 2 ≤ v)
    (hL : ∀ n < 2^bits, ((2^(bits+40) : ℕ):ℚ) *
      ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      SharpCheck.leafOf tabs (spent (X.filter (· ≤ n))) n) :
    SharpCheck.CutOK (SharpCheck.cfgOf s v bits tabs) X := by
  refine cutOK_of_bounds c hv (fun q hq => ?_) hL
  apply SharpCheck.pm_le (X := X) ⟨c.prime, c.closed, c.unique⟩
  · intro y hy
    exact TernaryCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  · have := (c.prime q hq).2
    omega

/-- The large checks need only evaluate the executable at the root. -/
abbrev sharpCfg (s v bits : ℕ) : Cfg :=
  SharpCheck.cfgOf s v bits (SharpCheck.tablesOf v bits)

theorem sharp_cuts {s v bits : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X) (hv : 2 ≤ v) :
    SharpCheck.CutOK (sharpCfg s v bits) X :=
  cfg_cuts_of_leaf c hv (fun _ hn => SharpLeafSound.leaf_sound c hv hn.le le_rfl)

end BalanceProfile
end

section -- FastSharp

/-
Section: `SharpCheck.run`, written for the kernel

The same function as `SharpCheck.run` (`FastSharpEq.run_eq` proves equality), with every
recursion through `Nat.rec`/`List.rec`/`Bool.rec`, every comparison and arithmetic operation a
direct `Nat.*` call, and two caches:

* `keepLit r` is `TernaryCheck.keep r` (Fermat to bases 2, 3, 5, 7, base-256 `powMod`) behind a
  match on `r`, so every repeated value is one whnf-cache hit;
* `pmLit r` is the chain mass `pathMass P 4 keep 3 r` behind a match on `r`.

The leaf oracle is a literal table (`leafF`), equal to `SharpCheck.leafOf` of that table.
Everything is `noncomputable`: the code generator does not support `Bool.rec`/`List.rec`.
-/

namespace FastSharp

open TernaryCheck (Cand State)

universe u

noncomputable section

/-- `sel c t e` is `if c then t else e` as a bare recursor. -/
abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

/- ## `TernaryCheck.keep` -/

/-- `TernaryCheck.powModAux` with the fuel as a `Nat.rec`. -/
def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

def powModF (b e m : Nat) : Nat := powModAuxF b m (Nat.succ e) e

def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 7) false (sel (Nat.beq r 17) false (sel (Nat.beq r 67) false
    (sel (Nat.beq r 83) false (sel (Nat.beq r 331) false (sel (Nat.beq r 661) false true)))))

def keepF (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (sel (Nat.blt 661 r) true (notExcl r))
      (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
      false)
    false

/-- `keepF` behind a match on its argument: repeated values share one whnf-cache entry. -/
def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepF (Nat.succ n)) true false) r

/- ## Arithmetic helpers -/

def cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b

def maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a

def minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

/- ## Chain masses (`SharpCheck.scan`, `pathMass`) -/

def scanF (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => maxF acc (cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      sel (Nat.ble (cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (sel (keepLit (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

def pathMassF (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => cdivF (Nat.add P (Nat.mul r (scanF P L r ih L 0))) (Nat.add r 1))
    d

/-- `pathMass P 4 keep 3 r` behind a match on `r` (cached per value). -/
def pmLit (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF P 4 3 0)
    (fun k _ => Nat.add (pathMassF P 4 3 (Nat.succ k)) 0) r

/- ## Leaf table -/

def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

def getTab (tabs : List (List (Nat × Nat) × Nat)) (sp : Nat) : List (Nat × Nat) × Nat :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) × Nat) (fun _ => ([], 0))
    (fun x _ ih k => Nat.rec (motive := fun _ => List (Nat × Nat) × Nat) x (fun k' _ => ih k') k)
    tabs sp

def leafF (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  (fun t => leafAtF t.1 t.2 n) (getTab tabs sp)

/- ## Candidates (`TernaryCheck.successors`, `SharpCheck.sortCands`) -/

def emitW (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt (Nat.add N 1) w) acc
        (sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (sel (keepLit (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

def jump (D w : Nat) : Nat := Nat.mul w (Nat.pow 2 (Nat.log2 (Nat.div (Nat.add D 1) w)))

def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)))
    f

def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

def insCand (x : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

def sortCands (cs : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [] (fun x _ ih => insCand x ih) cs

/- ## Attachment and forcing cuts -/

/-- `l.foldl max a`. -/
def foldMax (a : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun x _ ih acc => ih (maxF acc x)) l a

/-- `g.max? == some t`. -/
def isMax (t : Nat) (g : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a as _ => Nat.beq (foldMax a as) t) g

def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => sel (isMax t c.2.1) (c.1 :: ih) ih) cs

def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) (rs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun best => best)
    (fun r _ ih best =>
      sel (Nat.ble r n) (ih best)
        (sel (Nat.ble (cdivF (Nat.mul 2 P) (Nat.add r 1)) best) best (ih (maxF best (pm r)))))
    rs

/-- `attachSum P pm PE n (tops.map (parentsOf · cs))`. -/
def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) (cs : List Cand) (tops : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun t _ ih => Nat.add (bestAt P pm n (parentsOf t cs) (cdivF (Nat.mul 2 P) (Nat.add PE 2))) ih)
    tops

/-- The constants of one search: `P`, `B`, `tnum`, `tden`, `lnum`, `lden`. -/
structure K where
  P : Nat
  B : Nat
  tnum : Nat
  tden : Nat
  lnum : Nat
  lden : Nat
  v : Nat

def forcesNext (k : K) (leaf : Nat → Nat → Nat) (num den t sp n : Nat) : Bool :=
  sel (Nat.blt (Nat.mul 2 t) n)
    (sel (Nat.blt (leaf sp n) k.P)
      (Nat.blt (Nat.mul (Nat.mul (Nat.mul num n) k.P) k.lden)
        (Nat.mul (Nat.mul (Nat.mul den k.lnum) (Nat.sub n (Nat.mul 2 t))) (Nat.sub k.P (leaf sp n))))
      false)
    false

def massCut (k : K) (num den m : Nat) : Bool :=
  sel (Nat.blt m k.P)
    (Nat.blt (Nat.mul (Nat.mul num k.P) k.lden) (Nat.mul (Nat.mul den k.lnum) (Nat.sub k.P m)))
    false

def findEnd (k : K) (leaf : Nat → Nat → Nat) (num den t sp f : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun _ ih E => sel (Nat.ble k.B E) none
      (sel (forcesNext k leaf num den t sp E) (some E) (ih (Nat.mul 2 E))))
    f

/- ## The search -/

def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: List.rec (motive := fun _ => List Nat) [] (fun t _ ih => sel (memNat g t) ih (t :: ih)) tops

def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => sel (Nat.beq x y) (ih ys) false) b)
    a b

def eqState (a b : State) : Bool :=
  sel (Nat.beq a.1 b.1)
    (sel (Nat.beq a.2.1 b.2.1)
      (sel (Nat.beq a.2.2.2.1 b.2.2.2.1)
        (sel (Nat.beq a.2.2.2.2 b.2.2.2.2) (eqList a.2.2.1 b.2.2.1) false) false) false) false

def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (eqState x st) true ih) fr

/-- `SharpCheck.bind0`. -/
def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c' _ => k (Nat.succ c')) c

/-- `SharpCheck.loop`, the cut supplied as a function of the candidate prime. -/
def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) (cs : List Cand) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      sel (sel (Nat.blt E c.1) true (cut (Nat.sub c.1 1))) acc
        (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1) (update tops c.2.1 c.1) c.1
            (Nat.add sp c.2.2))
          (fun n => ih (Nat.add acc n))))
    cs

/-- `SharpCheck.body`. -/
def body (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat) (tops : List Nat) (E : Nat)
    (cs : List Cand) : Nat :=
  (fun PE t => loop E
      (fun n => sel (massCut k num den (Nat.add (leaf sp n) (attachSum k.P pm PE n cs tops))) true
        (forcesNext k leaf num den t sp n))
      rec num den sp tops cs 1)
    (minF (Nat.sub k.B 1) (Nat.mul 8 E)) (lenL tops)

/-- One node of `SharpCheck.run`. -/
def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  sel (memState fr (num, den, tops, H, sp)) 1
    (sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => body k pm leaf rec num den sp tops E
              (sortCands (successors tops D (minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (findEnd k leaf num den t sp 128 (maxF D (Nat.add (Nat.mul 2 t) 1))))
          (maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (lenL tops))))

def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

/-- The constants of `largest_ternary.py s v bits`. -/
def kOf (s v bits : Nat) : K :=
  { P := Nat.pow 2 (Nat.add bits 40), B := Nat.pow 2 bits, tnum := Nat.pow 3 (Nat.sub v 1),
    tden := Nat.pow 2 s, lnum := Nat.mul (Nat.pow 3 (Nat.sub v 1)) (Nat.pow 2 bits),
    lden := Nat.mul (Nat.pow 2 s) (Nat.add (Nat.pow 2 bits) 1), v := v }

/-- The fast search of `largest_ternary.py s v bits` with leaf table `tabs`, fuel 96. -/
def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (kOf s v bits) (pmLit (Nat.pow 2 (Nat.add bits 40))) (leafF tabs) fr 96 num den tops H sp

end

end FastSharp

end

section -- FastSharpEq

/-
Section: `FastSharp.run = SharpCheck.run`

Function by function, the fast transliteration equals the reference: same values, same lists,
same order. `run_eq` is the result. `runOf_eq` specializes it to `SharpCheck.cfgOf s v bits tabs`,
so a kernel check of `FastSharp.runOf … ≠ 0` gives `SharpCheck.run (cfgOf s v bits tabs) fr 96 …
≠ 0`, which `SharpCheck.refuted_of_run` consumes.
-/

namespace FastSharp

open TernaryCheck (Cand State ble_iff blt_iff ble_false blt_false)

theorem sel_eq {α : Sort _} (c : Bool) (t e : α) :
    Bool.rec (motive := fun _ => α) e t c = cond c t e := by cases c <;> rfl

theorem sel_cond {α : Sort _} (c : Bool) (t e : α) : sel c t e = cond c t e := by cases c <;> rfl

theorem powModAuxF_eq (b m : ℕ) : ∀ f e, e < f → powModAuxF b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    show Bool.rec (motive := fun _ => ℕ)
      ((powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m) (1 % m) (Nat.beq e 0) = _
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [TernaryCheck.beq_false (by omega)]
      show (powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m = _
      rw [ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powModF_eq (b e m : ℕ) : powModF b e m = TernaryCheck.powMod b e m := by
  rw [TernaryCheck.powMod_eq]; exact powModAuxF_eq b m _ _ (Nat.lt_succ_self e)

theorem fermatF_eq (b r : ℕ) : fermatF b r = TernaryCheck.fermat b r := by
  unfold fermatF TernaryCheck.fermat
  rw [powModF_eq]
  cases Nat.beq r b <;> rfl

theorem notExcl_eq (r : ℕ) : notExcl r = !TernaryCheck.excl.contains r := by
  unfold notExcl
  by_cases h7 : r = 7
  · subst h7; rfl
  by_cases h17 : r = 17
  · subst h17; rfl
  by_cases h67 : r = 67
  · subst h67; rfl
  by_cases h83 : r = 83
  · subst h83; rfl
  by_cases h331 : r = 331
  · subst h331; rfl
  by_cases h661 : r = 661
  · subst h661; rfl
  rw [TernaryCheck.beq_false h7, TernaryCheck.beq_false h17, TernaryCheck.beq_false h67, TernaryCheck.beq_false h83, TernaryCheck.beq_false h331, TernaryCheck.beq_false h661]
  simp [TernaryCheck.excl, h7, h17, h67, h83, h331, h661]

theorem keepF_eq (r : ℕ) : keepF r = TernaryCheck.keep r := by
  unfold keepF TernaryCheck.keep
  simp only [fermatF_eq, notExcl_eq]
  cases Nat.blt 3 r <;> cases Nat.blt 661 r <;> cases TernaryCheck.excl.contains r <;>
    cases TernaryCheck.fermat 2 r <;> cases TernaryCheck.fermat 3 r <;>
    cases TernaryCheck.fermat 5 r <;> cases TernaryCheck.fermat 7 r <;> rfl

theorem keepLit_eq (r : ℕ) : keepLit r = TernaryCheck.keep r := by
  cases r with
  | zero => rfl
  | succ n =>
    show Bool.rec (motive := fun _ => Bool) false true (keepF (n + 1)) = _
    rw [keepF_eq]
    cases TernaryCheck.keep (n + 1) <;> rfl

/- ## Arithmetic helpers -/

theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
  unfold maxF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (max_eq_right h).symm
  · rw [ble_false h]; show a = max a b; exact (max_eq_left (by omega)).symm

theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  unfold minF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (min_eq_left h).symm
  · rw [ble_false h]; show b = min a b; exact (min_eq_right (by omega)).symm

theorem natMax_eq (a b : ℕ) : Nat.max a b = max a b := rfl
theorem natMin_eq (a b : ℕ) : Nat.min a b = min a b := rfl

/- ## Chain masses -/

theorem scanF_eq (P L r : ℕ) {f f' : ℕ → ℕ} (hf : ∀ x, f x = f' x) :
    ∀ n acc, scanF P L r f n acc = SharpCheck.scan P L r TernaryCheck.keep f' n acc := by
  intro n
  induction n with
  | zero =>
    intro acc
    rw [SharpCheck.scan]
    show maxF acc (cdivF P ((L + 1) * r)) = _
    rw [maxF_eq]; rfl
  | succ n ih =>
    intro acc
    rw [SharpCheck.scan]
    show Bool.rec (motive := fun _ => ℕ)
      (scanF P L r f n (Bool.rec (motive := fun _ => ℕ) acc
        (maxF acc (f (2 * r * (L - n) - 1))) (keepLit (2 * r * (L - n) - 1))))
      acc (Nat.ble (SharpCheck.cdiv P (r * (L - n))) acc) = _
    by_cases h : SharpCheck.cdiv P (r * (L - n)) ≤ acc
    · rw [if_pos h, ble_iff.mpr h]
    · rw [if_neg h, ble_false h]
      show scanF P L r f n _ = _
      rw [ih, keepLit_eq, maxF_eq, hf, sel_eq]
      cases TernaryCheck.keep (2 * r * (L - n) - 1) <;> rfl

theorem pathMassF_eq (P L : ℕ) : ∀ d r, pathMassF P L d r =
    SharpCheck.pathMass P L TernaryCheck.keep d r := by
  intro d
  induction d with
  | zero => intro r; rw [SharpCheck.pathMass]; rfl
  | succ d ih =>
    intro r
    rw [SharpCheck.pathMass]
    show cdivF (P + r * scanF P L r (pathMassF P L d) L 0) (r + 1) = _
    rw [scanF_eq P L r ih]
    rfl

theorem pmLit_eq (P r : ℕ) : pmLit P r = SharpCheck.pathMass P 4 TernaryCheck.keep 3 r := by
  rw [← pathMassF_eq]
  cases r <;> rfl

/- ## Leaf table -/

theorem leafAtF_eq (last n : ℕ) : ∀ ents, leafAtF ents last n = SharpCheck.leafAt ents last n := by
  intro ents
  induction ents with
  | nil => rw [SharpCheck.leafAt]; rfl
  | cons e rest ih =>
    obtain ⟨r, m⟩ := e
    rw [SharpCheck.leafAt]
    show Bool.rec (motive := fun _ => ℕ) m (leafAtF rest last n) (Nat.ble r n) = _
    rw [sel_eq, ih]

theorem getTab_eq : ∀ (tabs : List (List (ℕ × ℕ) × ℕ)) (sp : ℕ),
    getTab tabs sp = tabs.getD sp ([], 0) := by
  intro tabs
  induction tabs with
  | nil => intro sp; simp [getTab]
  | cons x xs ih =>
    intro sp
    cases sp with
    | zero => rfl
    | succ k =>
      show getTab xs k = _
      rw [ih]; simp

theorem leafF_eq (tabs : List (List (ℕ × ℕ) × ℕ)) (sp n : ℕ) :
    leafF tabs sp n = SharpCheck.leafOf tabs sp n := by
  show leafAtF (getTab tabs sp).1 (getTab tabs sp).2 n = _
  rw [getTab_eq, leafAtF_eq]
  rfl

/- ## Candidates -/

theorem emitW_eq (D N : ℕ) (g : List ℕ) (e : ℕ) : ∀ f w acc,
    emitW D N g e f w acc = TernaryCheck.emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc; rw [TernaryCheck.emitW]; rfl
  | succ f ih =>
    intro w acc
    rw [TernaryCheck.emitW]
    show Bool.rec (motive := fun _ => List Cand)
      (Bool.rec (motive := fun _ => List Cand)
        (emitW D N g e f (2 * w) (Bool.rec (motive := fun _ => List Cand) acc
          ((w - 1, g, e) :: acc) (keepLit (w - 1))))
        (emitW D N g e f (2 * w) acc) (Nat.ble w (D + 1)))
      acc (Nat.blt (N + 1) w) = _
    simp only [ih, keepLit_eq, sel_eq]

theorem emitV_eq (D N : ℕ) (g : List ℕ) : ∀ f e m acc,
    emitV D N g f e m acc = TernaryCheck.emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc; rw [TernaryCheck.emitV]; rfl
  | succ f ih =>
    intro e m acc
    rw [TernaryCheck.emitV]
    show Bool.rec (motive := fun _ => List Cand)
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (TernaryCheck.jump D (2 * m)) acc))
      acc (Nat.blt (N + 1) (2 * m)) = _
    simp only [ih, emitW_eq, sel_eq]

theorem subsets_eq (D N b : ℕ) : ∀ (ts : List ℕ) m g acc,
    subsets D N b ts m g acc = TernaryCheck.subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc; rw [TernaryCheck.subsets]; rfl
  | cons t rest ih =>
    intro m g acc
    rw [TernaryCheck.subsets]
    show subsets D N b rest m g (Bool.rec (motive := fun _ => List Cand)
      (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))
      acc (Nat.blt (N + 1) (2 * (m * t)))) = _
    simp only [ih, emitV_eq, sel_eq]

theorem successors_eq (ts : List ℕ) (D N b : ℕ) :
    successors ts D N b = TernaryCheck.successors ts D N b := by
  unfold successors TernaryCheck.successors
  rw [subsets_eq, emitV_eq]

theorem insCand_eq (x : Cand) : ∀ l, insCand x l = SharpCheck.insCand x l := by
  intro l
  induction l with
  | nil => rw [SharpCheck.insCand]; rfl
  | cons y ys ih =>
    rw [SharpCheck.insCand]
    show Bool.rec (motive := fun _ => List Cand) (y :: insCand x ys) (x :: y :: ys)
      (Nat.ble x.1 y.1) = _
    rw [sel_eq, ih]

theorem sortCands_eq : ∀ cs, sortCands cs = SharpCheck.sortCands cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    show insCand x (sortCands cs) = _
    rw [ih, insCand_eq]
    rfl

/- ## Parents and the attachment sum -/

theorem foldMax_eq : ∀ (l : List ℕ) (a : ℕ), foldMax a l = l.foldl max a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    show foldMax (maxF a x) xs = _
    rw [ih, maxF_eq]
    rfl

theorem isMax_eq (t : ℕ) (g : List ℕ) : isMax t g = (g.max? == some t) := by
  cases g with
  | nil => rfl
  | cons a as =>
    show Nat.beq (foldMax a as) t = (some (as.foldl max a) == some t)
    rw [foldMax_eq]
    cases h : Nat.beq (as.foldl max a) t
    · have hne : as.foldl max a ≠ t := Nat.ne_of_beq_eq_false h
      simp [hne]
    · have := Nat.eq_of_beq_eq_true h
      simp [this]

theorem parentsOf_eq (t : ℕ) : ∀ cs, parentsOf t cs = SharpCheck.parentsOf t cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Bool.rec (motive := fun _ => List ℕ) (parentsOf t cs) (c.1 :: parentsOf t cs)
      (isMax t c.2.1) = _
    rw [isMax_eq, ih]
    unfold SharpCheck.parentsOf
    rw [List.filterMap_cons]
    cases (c.2.1.max? == some t) <;> rfl

theorem bestAt_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (n : ℕ) :
    ∀ rs best, bestAt P pm n rs best = SharpCheck.bestAt P pm' n rs best := by
  intro rs
  induction rs with
  | nil => intro best; rw [SharpCheck.bestAt]; rfl
  | cons r rs ih =>
    intro best
    rw [SharpCheck.bestAt]
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) (bestAt P pm n rs (maxF best (pm r))) best
        (Nat.ble (SharpCheck.cdiv (2 * P) (r + 1)) best))
      (bestAt P pm n rs best) (Nat.ble r n) = _
    simp only [ih, maxF_eq, hpm, sel_eq]

theorem attachSum_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (PE n : ℕ)
    (cs : List Cand) : ∀ tops, attachSum P pm PE n cs tops =
      SharpCheck.attachSum P pm' PE n (tops.map (fun t => SharpCheck.parentsOf t cs)) := by
  intro tops
  induction tops with
  | nil => rw [List.map_nil, SharpCheck.attachSum]; rfl
  | cons t ts ih =>
    rw [List.map_cons, SharpCheck.attachSum]
    show bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2 * P) (PE + 2)) +
      attachSum P pm PE n cs ts = _
    rw [ih, parentsOf_eq, bestAt_eq P hpm]

/- ## Cuts -/

/-- The constants of `k` are those of `C`. -/
def Match (k : K) (C : SharpCheck.Cfg) : Prop :=
  k.P = C.P ∧ k.B = C.B ∧ k.tnum = C.tnum ∧ k.tden = C.tden ∧ k.lnum = C.lnum ∧
    k.lden = C.lden ∧ k.v = C.v

theorem forcesNext_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp n : ℕ) :
    forcesNext k leaf num den t sp n = SharpCheck.forcesNext C num den t sp n := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Nat.blt (num * n * k.P * k.lden) (den * k.lnum * (n - 2 * t) * (k.P - leaf sp n)))
      (Nat.blt (leaf sp n) k.P)) (Nat.blt (2 * t) n) = _
  rw [hP, hln, hld, hleaf]
  unfold SharpCheck.forcesNext
  cases Nat.blt (2 * t) n <;> cases Nat.blt (C.leaf sp n) C.P <;> rfl

theorem massCut_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) (num den m : ℕ) :
    massCut k num den m = SharpCheck.massCut C num den m := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Nat.blt (num * k.P * k.lden) (den * k.lnum * (k.P - m))) (Nat.blt m k.P) = _
  rw [hP, hln, hld]
  unfold SharpCheck.massCut
  cases Nat.blt m C.P <;> rfl

theorem findEnd_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp : ℕ) :
    ∀ f E, findEnd k leaf num den t sp f E = SharpCheck.findEnd C num den t sp f E := by
  intro f
  induction f with
  | zero => intro E; rw [SharpCheck.findEnd]; rfl
  | succ f ih =>
    intro E
    rw [SharpCheck.findEnd]
    show Bool.rec (motive := fun _ => Option ℕ)
      (Bool.rec (motive := fun _ => Option ℕ) (findEnd k leaf num den t sp f (2 * E)) (some E)
        (forcesNext k leaf num den t sp E)) none (Nat.ble k.B E) = _
    rw [hk.2.1, forcesNext_eq hk hleaf, ih]
    simp only [sel_eq]

/- ## Lists and frontier states -/

theorem memNat_eq (t : ℕ) : ∀ g : List ℕ, memNat g t = g.contains t := by
  intro g
  induction g with
  | nil => rfl
  | cons x g ih =>
    show Bool.rec (motive := fun _ => Bool) (memNat g t) true (Nat.beq x t) = _
    rw [ih, List.contains_cons]
    by_cases h : x = t
    · subst h; rw [Nat.beq_refl]; simp
    · rw [TernaryCheck.beq_false h]; simp [Ne.symm h]

theorem update_eq (tops g : List ℕ) (p : ℕ) : update tops g p = TernaryCheck.update tops g p := by
  unfold update TernaryCheck.update
  congr 1
  induction tops with
  | nil => rfl
  | cons t ts ih =>
    show Bool.rec (motive := fun _ => List ℕ) (t :: _) _ (memNat g t) = _
    rw [ih, memNat_eq, List.filter_cons]
    cases g.contains t <;> rfl

theorem lenL_eq (ts : List ℕ) : lenL ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons x ts ih => show Nat.succ (lenL ts) = _; rw [ih]; rfl

theorem eqList_iff : ∀ a b : List ℕ, eqList a b = true ↔ a = b := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons y b => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
  | cons x a ih =>
    intro b
    cases b with
    | nil => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
    | cons y b =>
      show Bool.rec (motive := fun _ => Bool) false (eqList a b) (Nat.beq x y) = true ↔ _
      by_cases h : x = y
      · subst h; rw [Nat.beq_refl]; simp [ih]
      · rw [TernaryCheck.beq_false h]; simp [h]

theorem eqState_iff (a b : State) : eqState a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (eqList a3 b3) (Nat.beq a5 b5))
        (Nat.beq a4 b4)) (Nat.beq a2 b2)) (Nat.beq a1 b1) = true ↔ _
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h4 : a4 = b4 <;>
    by_cases h5 : a5 = b5 <;>
    simp [h1, h2, h4, h5, Nat.beq_refl, TernaryCheck.beq_false, eqList_iff]

theorem memState_eq (fr : List State) (st : State) : memState fr st = fr.contains st := by
  induction fr with
  | nil => rfl
  | cons x fr ih =>
    show Bool.rec (motive := fun _ => Bool) (memState fr st) true (eqState x st) = _
    rw [ih, List.contains_cons]
    by_cases h : x = st
    · subst h; rw [(eqState_iff x x).mpr rfl]; simp
    · have : eqState x st = false := by
        cases hc : eqState x st
        · rfl
        · exact absurd ((eqState_iff x st).mp hc) h
      rw [this]; simp [Ne.symm h]

/- ## The loop, the body and the search -/

theorem bind0_eq (c : ℕ) (kf : ℕ → ℕ) : bind0 c kf = SharpCheck.bind0 c kf := by
  cases c <;> rfl

theorem loop_eq (E : ℕ) {cut cut' : ℕ → Bool} (hcut : ∀ n, cut n = cut' n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ) :
    ∀ cs acc, loop E cut rec num den sp tops cs acc =
      SharpCheck.loop E cut' rec' num den sp tops cs acc := by
  intro cs
  induction cs with
  | nil => intro acc; rw [SharpCheck.loop]; rfl
  | cons c cs ih =>
    intro acc
    obtain ⟨p, g, e⟩ := c
    rw [SharpCheck.loop]
    show Bool.rec (motive := fun _ => ℕ)
      (bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun n => loop E cut rec num den sp tops cs (acc + n)))
      acc (Bool.rec (motive := fun _ => Bool) (cut (p - 1)) true (Nat.blt E p)) = _
    simp only [ih, hcut, hrec, update_eq, bind0_eq, sel_eq]
    cases Nat.blt E p <;> rfl

theorem body_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ)
    (E : ℕ) (cs : List Cand) :
    body k pm leaf rec num den sp tops E cs = SharpCheck.body C rec' num den sp tops E cs := by
  unfold body SharpCheck.body
  dsimp only
  rw [minF_eq, lenL_eq]
  apply loop_eq E _ hrec
  intro n
  unfold SharpCheck.attachCut
  rw [massCut_eq hk, attachSum_eq _ hpm, forcesNext_eq hk hleaf, hleaf, sel_cond, hk.1, hk.2.1,
    natMin_eq]
  cases SharpCheck.massCut C num den _ <;> rfl

theorem run_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    (fr : List State) : ∀ f num den tops H sp,
      run k pm leaf fr f num den tops H sp = SharpCheck.run C fr f num den tops H sp := by
  intro f
  induction f with
  | zero => intro num den tops H sp; rw [SharpCheck.run]; rfl
  | succ f ih =>
    intro num den tops H sp
    rw [SharpCheck.run]
    obtain ⟨hP, hB, htn, htd, hln, hld, hv⟩ := hk
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (Bool.rec (motive := fun _ => ℕ)
          (Option.rec (motive := fun _ => ℕ) 0
            (fun E => body k pm leaf (run k pm leaf fr f) num den sp tops E
              (sortCands (successors tops
                (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (minF (k.B - 1) (8 * E)) (k.v - 1 - sp))))
            (findEnd k leaf num den (lenL tops) sp 128
              (maxF (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (2 * lenL tops + 1))))
          0 (Nat.ble (k.lnum * den) (num * k.lden)))
        1 (Nat.ble (k.tnum * den) (num * k.tden)))
      1 (memState fr (num, den, tops, H, sp)) = _
    rw [memState_eq, htn, htd, hln, hld, hB, hv, lenL_eq, maxF_eq, maxF_eq, findEnd_eq
      ⟨hP, hB, htn, htd, hln, hld, hv⟩ hleaf]
    simp only [sel_eq, minF_eq, natMax_eq, natMin_eq, successors_eq, sortCands_eq]
    cases fr.contains (num, den, tops, H, sp) <;> try rfl
    cases Nat.ble (C.tnum * den) (num * C.tden) <;> try rfl
    cases Nat.ble (C.lnum * den) (num * C.lden) <;> try rfl
    cases SharpCheck.findEnd C num den tops.length sp 128
      (max (max H (num * C.tden / (C.tnum * den - num * C.tden))) (2 * tops.length + 1)) with
    | none => rfl
    | some E =>
      exact body_eq ⟨hP, hB, htn, htd, hln, hld, hv⟩ hpm hleaf ih num den sp tops E _

/- ## The configuration of `largest_ternary.py` -/

theorem kOf_match (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) :
    Match (kOf s v bits) (SharpCheck.cfgOf s v bits tabs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runOf_eq (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :
    runOf s v bits tabs fr num den tops H sp =
      SharpCheck.run (SharpCheck.cfgOf s v bits tabs) fr 96 num den tops H sp :=
  run_eq (kOf_match s v bits tabs) (fun r => pmLit_eq _ r) (fun sp n => leafF_eq tabs sp n) fr
    96 num den tops H sp

end FastSharp

end

section -- SevenRows

/-
Section: Precomputed rows for `FastSharp.emitW`

`fullRow f w` lists, ascending, the kept `q = 2^i w - 1` for `i < f`, stopping once
`2^i w > 2^66`. At `f = 66`, `w = 2m` with `0 < m` it is the generator's `primes(m)`.
`emitRow` walks such a list as `emitW` walks the doublings: stop at the first `q > N`, keep the
`q > D`. `emitRow_full_eq`: for `0 < m` and `N < 2^66`, walking the row of `2m` gives the same list
as the fast engine's `emitW D N g e (N + 2) (jump D (2m))`, for every `D`.
-/

namespace SevenRows

open TernaryCheck (Cand blt_iff ble_iff blt_false ble_false)
open FastSharp (sel keepLit emitW jump)

noncomputable section

/-- Ascending `2^i w - 1` with `keepLit`, for `i < f` and `2^i w ≤ 2^66`. -/
def fullRow (f w : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih w => sel (Nat.blt (Nat.pow 2 66) w) []
      (sel (keepLit (Nat.sub w 1)) (Nat.sub w 1 :: ih (Nat.mul 2 w)) (ih (Nat.mul 2 w))))
    f w

def emitRow (D N : Nat) (g : List Nat) (e : Nat) (qs : List Nat) : List Cand → List Cand :=
  List.rec (motive := fun _ => List Cand → List Cand) (fun acc => acc)
    (fun q _ ih acc => sel (Nat.blt N q) acc (ih (sel (Nat.ble q D) acc ((q,g,e)::acc)))) qs

end

theorem fullRow_succ (f w : ℕ) :
    fullRow (f + 1) w = cond (Nat.blt (2 ^ 66) w) []
      (cond (keepLit (w - 1)) ((w - 1) :: fullRow f (2 * w)) (fullRow f (2 * w))) := by
  show sel (Nat.blt (2 ^ 66) w) []
    (sel (keepLit (w - 1)) ((w - 1) :: fullRow f (2 * w)) (fullRow f (2 * w))) = _
  rw [FastSharp.sel_cond, FastSharp.sel_cond]

section

variable (D N : ℕ) (g : List ℕ) (e : ℕ)

theorem emitRow_cons (q : ℕ) (qs : List ℕ) (acc : List Cand) :
    emitRow D N g e (q :: qs) acc =
      cond (Nat.blt N q) acc (emitRow D N g e qs (cond (Nat.ble q D) acc ((q, g, e) :: acc))) := by
  show sel (Nat.blt N q) acc (emitRow D N g e qs (sel (Nat.ble q D) acc ((q, g, e) :: acc))) = _
  rw [FastSharp.sel_cond, FastSharp.sel_cond]

theorem emitW_succ (f w : ℕ) (acc : List Cand) :
    emitW D N g e (f + 1) w acc =
      cond (Nat.blt (N + 1) w) acc
        (cond (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc)
          (emitW D N g e f (2 * w) (cond (keepLit (w - 1)) ((w - 1, g, e) :: acc) acc))) := by
  show sel (Nat.blt (N + 1) w) acc
    (sel (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc)
      (emitW D N g e f (2 * w) (sel (keepLit (w - 1)) ((w - 1, g, e) :: acc) acc))) = _
  rw [FastSharp.sel_cond, FastSharp.sel_cond, FastSharp.sel_cond]

theorem emitRow_stop : ∀ f w acc, N + 1 < w → emitRow D N g e (fullRow f w) acc = acc := by
  intro f
  induction f with
  | zero => intro w acc _; rfl
  | succ k ih =>
    intro w acc hw
    rw [fullRow_succ]
    cases Nat.blt (2 ^ 66) w
    · cases keepLit (w - 1)
      · exact ih _ _ (by omega)
      · rw [cond_false, cond_true, emitRow_cons, blt_iff.mpr (by omega), cond_true]
    · rfl

theorem emitW_stop (f w : ℕ) (acc : List Cand) (hw : N + 1 < w) : emitW D N g e f w acc = acc := by
  cases f with
  | zero => rfl
  | succ f => rw [emitW_succ, blt_iff.mpr hw, cond_true]

/-- The row of `w` against `emitW` started `a` doublings later, when those `a` are all `≤ D + 1`. -/
theorem emitRow_shift (hN : N < 2 ^ 66) : ∀ f a f' w acc, 1 ≤ w → (a = 0 ∨ 2 ^ a * w ≤ D + 1) →
    N + 1 < 2 ^ f * w → N + 1 < 2 ^ f' * (2 ^ a * w) →
    emitRow D N g e (fullRow f w) acc = emitW D N g e f' (2 ^ a * w) acc := by
  intro f
  induction f with
  | zero =>
    intro a f' w acc _ _ hf _
    rw [pow_zero, one_mul] at hf
    rw [emitRow_stop _ _ _ _ _ _ _ hf,
      emitW_stop _ _ _ _ _ _ _ (lt_of_lt_of_le hf (Nat.le_mul_of_pos_left w (by positivity)))]
  | succ k ih =>
    intro a f' w acc hw ha hf hf'
    by_cases hs : N + 1 < w
    · rw [emitRow_stop _ _ _ _ _ _ _ hs,
        emitW_stop _ _ _ _ _ _ _ (lt_of_lt_of_le hs (Nat.le_mul_of_pos_left w (by positivity)))]
    have hf2 : N + 1 < 2 ^ k * (2 * w) := by
      rw [show 2 ^ k * (2 * w) = 2 ^ (k + 1) * w by ring]; exact hf
    rw [fullRow_succ, blt_false (by omega), cond_false]
    rcases a with _ | b
    · rw [pow_zero, one_mul] at hf' ⊢
      obtain ⟨s, rfl⟩ : ∃ s, f' = s + 1 := by
        rcases f' with _ | s
        · rw [pow_zero, one_mul] at hf'; omega
        · exact ⟨s, rfl⟩
      have hs2 : N + 1 < 2 ^ s * (2 * w) := by
        rw [show 2 ^ s * (2 * w) = 2 ^ (s + 1) * w by ring]; exact hf'
      have ih0 : ∀ acc, emitRow D N g e (fullRow k (2 * w)) acc = emitW D N g e s (2 * w) acc := by
        intro acc
        have := ih 0 s (2 * w) acc (by omega) (Or.inl rfl) hf2 (by rw [pow_zero, one_mul]; exact hs2)
        rwa [pow_zero, one_mul] at this
      rw [emitW_succ, blt_false (by omega), cond_false]
      have hb : Nat.ble (w - 1) D = Nat.ble w (D + 1) :=
        Bool.eq_iff_iff.mpr (by rw [ble_iff, ble_iff]; omega)
      cases hk : keepLit (w - 1)
      · rw [cond_false]
        cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;> exact ih0 acc
      · rw [cond_true, emitRow_cons, blt_false (by omega), cond_false, hb, cond_true]
        cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;> exact ih0 _
    · rcases ha with ha | ha
      · exact absurd ha (Nat.succ_ne_zero b)
      have hwD : w ≤ D + 1 := le_trans (Nat.le_mul_of_pos_left w (by positivity)) ha
      have hskip : emitRow D N g e
          (cond (keepLit (w - 1)) ((w - 1) :: fullRow k (2 * w)) (fullRow k (2 * w))) acc =
          emitRow D N g e (fullRow k (2 * w)) acc := by
        cases keepLit (w - 1)
        · rfl
        · rw [cond_true, emitRow_cons, blt_false (by omega), cond_false,
            ble_iff.mpr (by omega), cond_true]
      have e2 : 2 ^ b * (2 * w) = 2 ^ (b + 1) * w := by ring
      rw [hskip, ← e2]
      exact ih b f' (2 * w) acc (by omega) (Or.inr (e2 ▸ ha)) hf2 (e2 ▸ hf')

end

/-- The row of `2m` replaces the doubling loop of `FastSharp.emitV` for `0 < m`, `N < 2^66`. -/
theorem emitRow_full_eq (D N : ℕ) (g : List ℕ) (e m : ℕ) (acc : List Cand) (hm : 0 < m)
    (hN : N < 2 ^ 66) :
    emitRow D N g e (fullRow 66 (Nat.mul 2 m)) acc =
      emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc := by
  obtain ⟨a, hj, ha⟩ := TernaryCheck.jump_spec D (2 * m)
  have hj' : jump D (Nat.mul 2 m) = 2 ^ a * (2 * m) := hj
  rw [hj']
  refine emitRow_shift D N g e hN 66 a (N + 2) (2 * m) acc (by omega) ha ?_ ?_
  · calc N + 1 ≤ 2 ^ 66 := hN
      _ < 2 ^ 66 * (2 * m) := by
        have : 0 < 2 ^ 66 := by positivity
        nlinarith
  · calc N + 1 < 2 ^ (N + 2) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
      _ ≤ 2 ^ (N + 2) * (2 ^ a * (2 * m)) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (by omega))

end SevenRows

end

section
namespace SevenRows
open FastSharp
open TernaryCheck (Cand State)
noncomputable section
inductive Tree where
  | z
  | t (key : Nat) (values : List Nat) (left right : Tree)
open SevenRows.Tree (z t)
private def rows257 : Tree :=
  (t 257 [4111, 16447, 263167, 16842751, 4311744511] (t 71 [283, 1163263] (t 43 [5503, 92341796863] (t 3 [5, 11, 23, 47, 191, 383, 6143, 786431, 51539607551, 824633720831, 26388279066623, 108086391056891903, 55340232221128654847] (t 1 [31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951] z z) (t 23 [367, 1471, 94207, 1618481116086271] z z)) (t 61 [487, 1951, 31231, 499711, 7995391, 31981567, 2046820351, 33535104647167] (t 47 [751, 770047] z z) (t 69 [137, 1103, 2207, 8831, 35327, 141311, 565247, 9043967, 36175871, 578813951, 37044092927, 9483287789567, 38843546786070527] z z))) (t 137 [547, 35913727, 37658273251327] (t 127 [4261412863] (t 73 [9343, 149503, 38273023] z z) (t 129 [257, 1031, 2063, 4127, 33023, 66047, 528383, 8454143, 34628173823, 290482175965396991, 9295429630892703743] z z)) (t 213 [3407, 218111, 111673343, 228707008511, 14637248544767, 29977085019684863] (t 191 [] z z) (t 219 [28031] z z)))) (t 563 [2251, 9007, 9224191, 36896767, 147587071, 590348287, 40568425443353427967] (t 381 [761, 1523, 48767, 195071, 780287, 49938431, 799014911, 51136954367, 214483932253519871] (t 283 [579583, 10196149556366802943] (t 281 [1123, 77240691851263] z z) (t 367 [733, 11743, 12314476543, 12912664556601343] z z)) (t 463 [59263, 4072591069282303] (t 383 [1531, 98047, 1568767, 25100287, 105278238359551, 26951229020045311, 1724878657282899967] z z) (t 547 [1093] z z))) (t 761 [3191865343, 817117528063, 209182087184383] (t 733 [384303103] (t 573 [4583, 36671, 9388031, 2461016260607, 19688130084863, 40321290413801471, 2580562586483294207] z z) (t 751 [6007, 6152191, 1574961151, 1612760219647, 412866616229887] z z)) (t 1031 [65983] (t 989 [15823, 64815103] z z) (t 1093 [2347199627263] z z)))))
private def rows3431 : Tree :=
  (t 3431 [13723] (t 2251 [72031] (t 1633 [13063, 53510143, 856162303, 897751244079103] (t 1523 [6091, 24952831, 25551699967] (t 1471 [12050431] z z) (t 1531 [3061, 48991, 195967, 3135487, 3210739711, 51371835391, 55160088236033835007] z z)) (t 1679 [26863, 429823, 1760559103, 450703130623, 7211250089983] (t 1641 [6563, 13127, 52511, 105023, 3360767, 13443071, 26886143, 430178303, 6882852863, 3524020666367, 14434388649443327, 115475109195546623, 14780813977029967871, 59123255908119871487] z z) (t 2021 [2069503, 529793023, 135627014143, 34720515620863, 142215231983058943, 2275443711728943103] z z))) (t 3061 [6121, 26293789786111] (t 2921 [2991103] (t 2253 [9011, 288383, 9228287, 590610431, 2362441727, 2419140329471, 619299924344831] z z) (t 3053 [12211, 48847, 781567, 3201302527, 204883361791, 214835775974408191] z z)) (t 3279 [419711, 1678847, 26861567, 110024982527, 880199860223, 1845912897268482047] (t 3139 [6277, 25111, 100447, 6428671, 102858751, 105327362047, 1725683499794431, 6902733999177727, 28273598460631973887] z z) (t 3337 [6673, 106783, 1708543, 30057023913070690303] z z)))) (t 6091 [194911, 12474367, 3193438207, 51095011327, 3270080724991, 53577002598268927] (t 5503 [2885156863] (t 5183 [20731, 331711, 1424692191690751, 91180300268208127] (t 4111 [8221, 32887, 8621391871, 8828305276927, 35313221107711] z z) (t 5461 [699007, 11184127, 183240753151, 187638531227647] z z)) (t 5969 [1602291236863, 410186556637183] (t 5891 [23563] z z) (t 6007 [49209343, 3224983568383] z z))) (t 8191 [16381, 262111, 1048447, 1125762467889151, 18012199486226431] (t 6143 [24571, 1572607, 25161727, 100646911, 1688574982356991, 27017199717711871] (t 6121 [12241, 783487, 12535807, 3209166847, 52578989637631, 210315958550527, 841263834202111] z z) (t 6277 [12553, 220852303601598463] z z)) (t 8221 [263071, 1052287, 4209151, 1077542911, 4310171647, 4413615767551, 70617852280831, 1129885636493311, 289250722942287871] (t 8213 [33640447, 36121155995697151, 36988063739593883647] z z) (t 8831 [35323, 565183, 2314993663, 9482214047743] z z)))))
private def rows13943 : Tree :=
  (t 13943 [223087, 892351, 57110527, 3655073791, 3832622656520191, 61321962504323071] (t 11743 [98507423743] (t 9271 [18541, 74167, 303792127, 19909320900607, 1274196537638911] (t 9011 [576703, 2362179583] (t 9007 [18013, 73785343, 302224769023] z z) (t 9017 [36067, 144271, 9233407, 590938111, 634514966249996287] z z)) (t 9417 [602687, 4821503, 77144063, 2468610047, 39497760767, 315982086143] (t 9343 [306151423] z z) (t 10001 [163856383, 2621702143] z z))) (t 12241 [24481, 97927, 391711, 1566847, 100278271, 1604452351, 6417809407, 1682390229450751] (t 12169 [24337, 6230527, 24922111, 398753791, 6533182128127] (t 12079 [395804671] z z) (t 12211 [24421, 97687, 390751, 6252031, 25008127, 6402080767, 6713068243386367, 26852272973545471, 27496727524910563327] z z)) (t 13063 [1672063, 109580386303, 114903363149103103] (t 12553 [1606783] z z) (t 13723 [471518689624063, 7544299033985023, 1931340552700166143] z z)))) (t 17399 [] (t 16383 [131063, 262127, 2097023, 16776191, 1073676287, 8589410303, 17591112302591, 1125831187365887, 72053195991416831] (t 15823 [126583] (t 15781 [504991, 2019967, 32319487, 542231031185407, 35535652859766898687] z z) (t 16381 [33548287, 144088799796789247, 2305420796748627967] z z)) (t 17249 [] (t 16447 [] z z) (t 17273 [4528013311] z z))) (t 20513 [82051, 21005311, 1344339967] (t 18541 [2373247, 9492991, 151887871, 607551487, 2430205951, 155533180927, 2488530894847, 9954123579391, 2548255636324351, 10437655086384545791] (t 18021 [144167, 576671, 1153343, 295256063, 590512127, 2362048511, 4724097023, 2418737676287, 2476787380518911, 9907149522075647, 158514392353210367, 2536230277651365887, 40579684442421854207] z z) (t 18761 [] z z)) (t 20731 [42457087] (t 20659 [10577407, 169238527, 43325063167, 2839351339778047, 726873942983180287] z z) (t 23521 [47041, 3082944511, 808175406153727] z z)))))
private def rows31519 : Tree :=
  (t 31519 [252151, 1008607, 1032814591, 69311013991743487] (t 25111 [50221, 205709311] (t 24481 [12534271, 200548351, 802193407] (t 24337 [48673, 53517628970369023] (t 24257 [388111, 99356671, 416732086796287] z z) (t 24421 [12803637247] z z)) (t 24573 [196583, 1610416127, 412266528767, 1688643701833727, 108073196917358591, 55333476821687599103] (t 24571 [786271, 206116487167, 844253131440127, 13832243305515057151] z z) (t 24639 [49277, 394223, 50460671, 1614741503, 12917932031, 206686912511, 52911849603071, 211647398412287, 3386358374596607, 13545433498386431, 27090866996772863] z z))) (t 27813 [911376383, 15290358451666943] (t 26791 [14046199807, 942624512631898111] (t 25709 [6581503, 105304063, 110419314212863] z z) (t 26863 [55015423, 3780631149689176063] z z)) (t 28029 [896927, 3587711, 940497174527, 246545691319468031] (t 27959 [7157503] z z) (t 31231 [1098843124706312191] z z)))) (t 35941 [71881, 4600447, 294428671, 1177714687, 4710858751, 301494960127, 1234923356684287] (t 32887 [17656073682943] (t 32639 [8355583] (t 32293 [16930832383] z z) (t 32723 [2094271, 8377087, 2144534527, 137250209791, 2196003356671, 35979318995714047] z z)) (t 35327 [141307, 2485916625564336127] (t 35323 [4521343] z z) (t 35687 [570991] z z))) (t 46609 [372871, 381820927] (t 39931 [79861, 1277791] (t 36067 [18466303, 295460863, 75637981183, 309813170929663, 4957010734874623] z z) (t 41829 [1370652671, 43860885503, 5614193344511, 11773816800830029823] z z)) (t 48289 [6180991, 98895871] (t 46999 [93997, 1503967, 6459493374230527, 103351893987688447] z z) z))))
private def rows69469 : Tree :=
  (t 69469 [138937, 2223007, 9547746658746367, 39107570314225123327] (t 53671 [429367] (t 49143 [393143, 412241362943, 824482725887, 3377081245237247] (t 48991 [25083391, 102741573631, 26933087078187007] (t 48673 [6532779474943] z z) (t 49087 [] z z)) (t 53321 [223644483583] (t 50221 [411410431, 6582566911, 26962194071551] z z) (t 53509 [1712287, 6849151, 7013531647, 1838555240333311, 470670141525327871] z z))) (t 59263 [] (t 55553 [15270292364460031] (t 54823 [30139262984781823] z z) (t 58801 [1881631] z z)) (t 65983 [135133183] (t 65833 [134825983, 2157215743, 34515451903, 2262004655980543] z z) (t 69137 [4424767, 283185151, 4639705530367, 19004233852387327] z z)))) (t 81979 [41973247, 171922423807, 2750758780927, 11003035123711, 11267107966681087] (t 72031 [144061, 9899865257541631] (t 70563 [2312208383, 73990668287, 9470805540863, 19396209747689471, 4965429695408504831, 9930859390817009663] (t 70097 [17944831, 71779327, 1148469247, 19268116643053567] z z) (t 71957 [4605247, 18420991, 1207238131711, 77263240429567] z z)) (t 74167 [607576063, 155539472383, 2609519324712402943] (t 73153 [] z z) (t 79789 [43864466634309631] z z))) (t 94207 [] (t 93091 [744727, 190650367, 199911400275967, 51177318470647807, 52405574113943355391] (t 82051 [656407] z z) (t 93997 [] z z)) (t 95377 [190753, 3355779856716529663] (t 94319 [24145663, 405097020391423] z z) (t 96879 [193757, 3100127, 12400511, 6349062143, 203169988607, 106519586987311103] z z)))))
private def rows138161 : Tree :=
  (t 138161 [579489234943] (t 107623 [56425447423] (t 103861 [207721, 830887, 53176831, 892159196659711] (t 98047 [55195554083099377663] (t 97927 [50138623, 205367803903, 841186524790783, 3445500005543051263] z z) (t 100447 [51428863] z z)) (t 104477 [6686527, 106984447, 27388018687, 438208299007, 112181324546047, 1794901192736767] (t 104441 [417763, 106947583] z z) (t 107383 [] z z))) (t 126569 [2025103, 33975607230463] (t 119793 [958343, 1916687, 31403016191] (t 111763 [] z z) (t 125603 [2009647, 32926072831, 2157843109117951] z z)) (t 131029 [1073389567, 4293558271, 274787729407, 4610173090427568127, 73762769446841090047] (t 126583 [1012663, 66365947903] z z) (t 131071 [4194271, 67108351, 68718952447, 1099503239167, 4611650834055299071, 73786413344884785151] z z)))) (t 144167 [2306671, 9226687, 9448128511, 2476770200649727] (t 141289 [282577, 1157439487] (t 138937 [4445983] (t 138811 [284284927, 18194235391, 298094352662527, 305248617126428671] z z) (t 140003 [2293809151, 36700946431, 9395442286591] z z)) (t 143441 [573763] (t 142621 [1140967, 19142266585087] z z) (t 143743 [1149943, 19292858875903] z z))) (t 153851 [615403, 2520694783, 40331116543, 42290240861241343] (t 145351 [290701, 1162807, 74419711, 297678847, 304823140351, 312138895720447] (t 144271 [75639554047, 4957113814089727, 19828455256358911] z z) (t 149503 [1254122061823] z z)) (t 190753 [1600152141823] (t 188393 [790177513471] z z) (t 194437 [99551743] z z)))))
private def rows263203 : Tree :=
  (t 263203 [2207906791423] (t 214889 [3438223, 880185343, 3780367266898509823] (t 207391 [1824230527968739327] (t 195967 [] (t 195071 [12484543, 818187075583] z z) (t 205973 [13182271, 53994586111, 215978344447, 863913377791, 55290456178687, 14494061344505987071] z z)) (t 208407 [1707270143, 27316322303, 3496489254911, 55943828078591, 28643239976239103, 458291839619825663, 7332669433917210623, 58661355471337684991] (t 207439 [26552191] z z) (t 214493 [219640831, 14394381565951] z z))) (t 258301 [529000447, 35500619120771071] (t 223453 [28601983, 29991353974783, 122844585880715263] (t 223087 [114220543, 29240459263] z z) (t 252151 [8068831, 129101311] z z)) (t 263071 [2104567, 8418271, 8620310527, 2206799495167] (t 262111 [524221, 549686607871, 562879086460927] z z) (t 263167 [] z z)))) (t 313431 [626861, 1253723, 10029791, 20059583, 160476671, 2567626751, 10516999176191, 689242058010918911] (t 285877 [153479045709823] (t 280739 [] (t 264149 [1134511316271103] z z) (t 282577 [38837087155257343] z z)) (t 292421 [1169683] (t 288383 [1153531, 302391492607, 4838263881727, 19353055526911, 309648888430591, 1238595553722367] z z) (t 300103 [157340401663] z z))) (t 372871 [745741] (t 339379 [678757, 43440511, 173762047, 11120771071, 728810852974591] (t 331711 [2653687] z z) (t 352213 [45083263, 2954576789503, 756371658113023] z z)) (t 384977 [98554111, 1576865791, 25229852671, 6458842284031] (t 376763 [1543221247, 6321034231807, 404546190835711, 26512339162609221631] z z) (t 387731 [] z z)))))
private def rows436153 : Tree :=
  (t 436153 [893241343, 239777647494692863, 61383077758641373183] (t 401749 [803497, 12855967, 205695487] (t 391711 [783421, 802224127, 51342344191, 52574560452607, 53836349903470591] (t 390713 [] (t 388747 [] z z) (t 390751 [3126007, 12504031, 51216515071, 3277856964607, 13426102127034367] z z)) (t 398653 [13063061503, 3506588871582285823] (t 393213 [402650111, 103078428671, 206156857343, 422209243840511, 432342265692684287] z z) (t 401719 [3369863217151, 220847355799273471] z z))) (t 426497 [] (t 412141 [824281, 3376259071, 3540264232681471, 3625230574265827327] (t 410797 [3365249023] z z) (t 419711 [1678843, 429784063, 1760395526143, 28166328418303, 450661254692863] z z)) (t 429941 [1719763, 1803303256063] (t 429367 [230514652872703, 944188018166595583] z z) (t 435737 [1742947, 6971791, 1827613442047, 7485904658628607] z z)))) (t 522097 [1044193, 71756465290870783] (t 446833 [14641823743, 59972910055423] (t 439121 [1756483, 115112935423] (t 438511 [14713987530751, 15067123231490047, 61714936756183236607] z z) (t 445667 [1782667, 456363007, 1869262880767, 119632824369151, 1960064194464186367, 31361027111426981887] z z)) (t 499711 [63963007, 67070075076607, 1073121201225727, 4292484804902911] (t 448439 [1836806143, 29388898303] z z) (t 504991 [] z z))) (t 550483 [73884577562623] (t 524287 [1048573, 16777183, 281474439839743] (t 524221 [274842779647, 70359751589887] z z) (t 528383 [33816511, 2216198930431, 580963252419166207] z z)) (t 561877 [4602896383] (t 551921 [2427374228455030783] z z) z))))
private def rows744727 : Tree :=
  (t 744727 [381300223, 97612857343] (t 599549 [9592783] (t 576671 [38699735711743] (t 571511 [585227263, 149818179583] (t 570991 [4677558271, 78476405481930751] z z) (t 573763 [73441663] z z)) (t 581561 [] (t 579583 [4636663, 1186985983, 77790313447423] z z) (t 597943 [5259562249978118143] z z))) (t 663353 [42454591] (t 655321 [335524351, 21473558527, 1407291131691007] (t 600133 [76817023] z z) (t 656407 [1312813, 336080383, 5377286143, 22025364045823] z z)) (t 699007 [22368223] (t 698881 [1397761, 1431308287, 375208879849471, 24013368310366207] z z) (t 704383 [1442576383] z z)))) (t 776221 [99356287, 397425151, 104182619045887, 6667687618936831, 106683001902989311, 6827712121791315967] (t 762889 [24412447, 97649791, 6249586687, 6399576768511] (t 753911 [3015643, 48250303, 12352077823, 809505772273663] (t 745741 [23863711, 1527277567, 1563932229631, 25022915674111, 400366650785791, 1639901801618604031] z z) (t 755723 [12381765631, 49527062527, 3245805569835007, 51932889117360127] z z)) (t 770047 [100931600383, 1614905606143] (t 769907 [3079627, 197096191, 3153539071, 12614156287, 50456625151, 807306002431, 13226901543845887, 211630424701534207] z z) (t 773009 [12368143, 12968938962943, 53120773992218623, 849932383875497983] z z))) (t 781567 [25010143] (t 780161 [3120643, 49930303, 837691495153663, 214449022759337983] (t 777367 [1554733, 398011903] z z) (t 780287 [199753471, 204547555327, 3351307146493951, 3431738518009806847] z z)) (t 783487 [6730102083682303] (t 783421 [6267367, 410738229247, 26287246671871] z z) (t 786271 [1610283007, 103058112511, 26382876803071] z z)))))
private def rows1122167 : Tree :=
  (t 1122167 [4488667, 287274751, 294169346047, 1176677384191, 75307352588287, 77114729050406911] (t 1040257 [136348565503] (t 820843 [] (t 797179 [408155647] (t 786431 [] z z) (t 803497 [] z z)) (t 892351 [114220927, 7665236723105791] (t 824281 [1688127487, 432160636927] z z) (t 1012663 [129620863] z z))) (t 1048573 [2147477503, 8796067856383] (t 1044067 [2088133, 8968467239665663, 143495475834650623] (t 1043051 [] z z) (t 1048447 [2096893, 8588877823, 137422045183] z z)) (t 1052287 [538770943] (t 1051073 [67268671, 4305195007] z z) (t 1052683 [8421463, 9259497590896984063] z z)))) (t 1163263 [148897663] (t 1147337 [1174873087] (t 1140079 [9793204039712767] (t 1123433 [1150395391, 308806911631818751, 1235227646527275007] z z) (t 1140967 [584175103, 2392781225983, 38284499615743, 9800831901630463] z z)) (t 1152013 [] (t 1149943 [9199543, 37681332223, 154342736789503, 632187849889808383] z z) (t 1163051 [] z z))) (t 1195813 [153064063, 10031206498303] (t 1169683 [38328172543] (t 1169111 [1197169663, 78457711099903] z z) (t 1186561 [9720307711, 155524923391, 9953595097087, 39814380388351, 10437100932524146687, 41748403730096586751] z z)) (t 1277791 [171502204878847, 43904564448985087] (t 1232391 [9859127, 78873023, 630984191, 161531953151, 10338045001727, 41352180006911, 82704360013823, 677514117233246207, 43360903502927757311] z z) (t 1312813 [2688641023, 176202778148863] z z)))))
private def rows1719313 : Tree :=
  (t 1719313 [3521153023] (t 1572607 [12882796543] (t 1554607 [3109213] (t 1503967 [] (t 1491361 [763576831, 195475668991, 3279537521423286271] z z) (t 1546343 [395863807, 6485832630271] z z)) (t 1566847 [] (t 1564481 [6561908916223] z z) (t 1568767 [50200543, 205621428223] z z))) (t 1649983 [13199863, 54066642943, 56692984191647743] (t 1594231 [3188461, 13059940351, 3343344730111] (t 1572861 [3145721, 805304831, 3221219327, 824632147967, 52776457469951, 3377693278076927] z z) (t 1606783 [205668223] z z)) (t 1712287 [3424573, 3590926106623] (t 1699981 [3399961, 54399391, 55704977407, 3565118554111, 57041896865791] z z) (t 1717033 [13736263, 3516483583] z z)))) (t 2004187 [4203084775423, 70516061143599939583] (t 1770761 [1901340146008063, 30421442336129023] (t 1744541 [1786409983, 29970986166124543] (t 1719763 [13758103, 945449707759468543] z z) (t 1756483 [14734447345663, 60352296327839743] z z)) (t 1787113 [14296903, 3660007423] (t 1784513 [467799375871, 29939160055807, 7848371173669732351] z z) (t 1793683 [14349463, 3673462783, 61630478595129343] z z))) (t 2088769 [1069449727, 1148312901619023871, 4593251606476095487] (t 2019967 [16547569663, 4441954408447606783] (t 2009521 [64304671, 1028874751, 1053567746047, 69046615805001727] z z) (t 2080387 [66572383, 17042530303, 4574819393548058623] z z)) (t 2104567 [67346143, 1077538303, 4413596893183] (t 2096893 [] z z) (t 2105087 [134725567] z z)))))
private def rows3013363 : Tree :=
  (t 3013363 [24106903, 98741878783] (t 2373247 [4746493] (t 2301671 [2356911103, 154462526111743] (t 2242913 [9407458967551, 39457742777439223807] (t 2223007 [] z z) (t 2288667 [1171797503, 153589842444287] z z)) (t 2338031 [] (t 2318053 [] z z) (t 2357389 [4714777, 18859111, 301745791, 19311730687, 1235950764031, 316403395592191] z z))) (t 2795521 [5591041, 89456671, 357826687, 5725227007, 96053370162249727, 6147415690383982591] (t 2677053 [43860836351, 5748927542329343] (t 2653687 [5307373, 84917983, 21739003903, 89042959990783] z z) (t 2781241 [93322962010111, 382250852393418751] z z)) (t 2991103 [23928823, 6125778943] (t 2987167 [5974333] z z) (t 3006097 [96195103, 100867877371903, 25822176607207423] z z)))) (t 3145719 [6291437, 6442432511, 25769730047] (t 3120517 [6241033, 6862089452345360383] (t 3104887 [6209773] (t 3014633 [12058531, 3086984191] z z) (t 3109087 [] z z)) (t 3135487 [100335583] (t 3128771 [] z z) (t 3145341 [6290681, 402603647, 824532271103, 6596258168831, 432292375352573951, 6916678005641183231] z z))) (t 3402457 [7135469502463] (t 3299783 [211186111, 54063644671, 3460073259007, 55361172144127, 907037444409393151] (t 3145721 [201326143, 3377692204335103] z z) (t 3360767 [860356351] z z)) (t 3428881 [449430290431, 7363465878437887] (t 3424573 [438345343] z z) z))))
private def rows4675871 : Tree :=
  (t 4675871 [] (t 4209151 [33673207, 8827229437951, 37024083740519825407] (t 4033699 [528704995327, 2165575660863487] (t 3525097 [7050193, 28877594623] (t 3438569 [880273663] z z) (t 3541331 [15574938449214439423] z z)) (t 4132753 [2166752804863] (t 4101211 [524955007, 2099820031, 134388482047, 2254664591231418367] z z) (t 4194271 [33554167, 137437872127] z z))) (t 4492511 [] (t 4480477 [] (t 4403131 [8806261, 140900191, 577127186431, 151290429160030207, 605161716640120831] z z) (t 4486693 [] z z)) (t 4635823 [622209630470143] (t 4613393 [73814287, 4837493178367] z z) (t 4636663 [593492863] z z)))) (t 5636053 [] (t 4816759 [631342235647, 40405903081471, 646494449303551, 662010316086837247] (t 4746493 [607551103, 41750593957259116543] (t 4714027 [2413581823, 9886031151103, 40493183594921983, 647890937518751743] z z) (t 4805809 [9611617, 153785887, 2519627988991] z z)) (t 5117081 [] (t 5071237 [162279583, 41543573503] z z) (t 5591041 [11450451967, 45801807871, 2931315703807, 187604205043711, 192106705964761087] z z))) (t 6004003 [] (t 5968873 [12224251903, 205088914631819263] (t 5940923 [] z z) (t 5974333 [50116337598463] z z)) (t 6028553 [] (t 6014779 [12318267391] z z) (t 6132703 [] z z)))))
private def rows6714299 : Tree :=
  (t 6714299 [] (t 6290679 [12581357, 3220827647, 12883310591, 105540080369663, 13509130287316991] (t 6180949 [12361897, 791161471, 202537336831] (t 6160337 [1577046271] (t 6152191 [49217527, 196870111, 12599687167, 806379978751, 51608318640127, 825733098242047] z z) (t 6167963 [394749631] z z)) (t 6209773 [203481841663] (t 6193217 [103904939343871] z z) (t 6267367 [200555743] z z))) (t 6565651 [3442292031487, 55076672503807, 14438019236838244351] (t 6428629 [205716127, 862835978534911, 3451343914139647] (t 6291437 [402651967, 6442431487, 1649262460927] z z) (t 6428671 [] z z)) (t 6688697 [107019151, 438350446591] (t 6686527 [224362615537663] z z) (t 6690253 [229875342695727103] z z)))) (t 8426581 [67412647] (t 7026641 [] (t 6962521 [222800671, 891202687, 14259243007, 934493749772287, 239230399941705727] (t 6848419 [219149407] z z) (t 7016593 [941751170760703] z z)) (t 8379841 [16759681, 268154911] (t 7626821 [8189236691861503] z z) (t 8418271 [] z z))) (t 8952763 [] (t 8836297 [72386945023] (t 8806261 [1181956343595007, 18911301497520127] z z) (t 8902319 [583422377983, 9334758047743] z z)) (t 9198493 [] (t 8972653 [71781223] z z) (t 9199543 [5057502249362653183] z z)))))
private def rows12007273 : Tree :=
  (t 12007273 [25785422424571903] (t 10211899 [1307123071, 20913969151, 83655876607, 21415904411647, 87719544470110207] (t 9592741 [82401017747996671] (t 9492991 [311066329087, 79632980246527] (t 9306041 [37224163] z z) (t 9568183 [] z z)) (t 9844651 [] (t 9809431 [80358858751, 321435435007] z z) (t 10133203 [81065623] z z))) (t 10614713 [43477864447, 11397461297856511] (t 10471193 [167539087, 10722501631, 719574903761666047] (t 10220219 [41862017023, 702328101807325183] z z) (t 10493239 [1375369822207, 1442179786691575807] z z)) (t 11270773 [90166183, 23082543103] (t 11184127 [22368253, 375277028900863, 6004432462413823] z z) (t 11964289 [23928577, 1531428991, 1568183287807, 6423278746861567] z z)))) (t 12474367 [1635040231423, 418570299244543] (t 12302131 [] (t 12057083 [48228331, 12346452991] (t 12050431 [24100861] z z) (t 12058601 [] z z)) (t 12387253 [99098023, 103911809613823] (t 12319217 [3153719551] z z) (t 12436729 [407526735871, 104326844383231] z z))) (t 12582813 [1610600063, 3221200127, 3298508931071, 1688836572708863, 27021385163341823, 216171081306734591, 432342162613469183] (t 12535807 [6418333183] (t 12534271 [102680748031, 1642891968511, 420580343939071, 1722697088774438911] z z) (t 12540421 [100323367, 102731128831, 410924515327] z z)) (t 13182271 [431956656127, 7247030122497179647] (t 12855967 [1685057306623] z z) (t 13268579 [] z z)))))
private def rows17944831 : Tree :=
  (t 17944831 [143558647, 147004055551, 588016222207, 2466318792871903231] (t 16777183 [] (t 14304133 [29294864383, 468717830143, 119991764516863] (t 13743553 [1759174783, 7205579915263, 29514055332921343] (t 13720429 [27440857, 109763431, 112397754367] z z) (t 13924291 [445577311, 28516947967, 1825084669951] z z)) (t 16646017 [33292033, 8522760703] (t 14305591 [1831115647, 117191401471, 468765605887, 30000998776831, 7864581823353847807] z z) (t 16688773 [139995574697983] z z))) (t 17722063 [2268424063] (t 17546447 [73595132837887] (t 16842751 [134742007, 551903264767, 35321808945151, 565148943122431, 36169532359835647] z z) (t 17664271 [35328541, 9261165314047] z z)) (t 17904433 [615191633507385343] (t 17780381 [1137944383] z z) (t 17944573 [2408479817990143] z z)))) (t 18609881 [1191032383] (t 18255361 [584171551, 9346744831, 37386979327, 598191669247] (t 17978533 [143828263, 36820035583] (t 17956727 [1149230527, 18387688447, 294203015167] z z) (t 18217007 [72868027, 1222522645250047] z z)) (t 18452821 [39627131356971007, 158508525427884031] (t 18339371 [73357483, 315067994696843263, 5041087915149492223] z z) (t 18456573 [9676559745023] z z))) (t 20265313 [] (t 19134103 [2449165183] (t 18986881 [151895047, 10438148217349603327] z z) (t 19692791 [82597552062463] z z)) (t 22368223 [2863132543, 732961931263] (t 21031093 [] z z) z))))
private def rows25100287 : Tree :=
  (t 25100287 [50200573] (t 24160711 [773142751, 12667170848767, 830155708744859647] (t 24096451 [197398126591, 12633480101887, 12936683624333311, 3311791007829327871, 52988656125269245951] (t 22544341 [] (t 22541503 [774520145501487103, 12392322328023793663] z z) (t 23863711 [48872880127, 50045829251071, 13119213863193018367] z z)) (t 24114281 [] (t 24100861 [3158948052991] z z) (t 24117179 [] z z))) (t 24887809 [199102471, 815523725311] (t 24638387 [105821066391191551, 1693137062259064831] (t 24412447 [12499172863, 209701322960666623] z z) (t 24641489 [] z z)) (t 25034561 [6562659958783] (t 24948607 [798355423, 54862566986627416063] z z) (t 25083391 [802668511] z z)))) (t 28332049 [58024036351, 3713538326527, 59416613224447, 243370447767339007] (t 26757733 [876797394943] (t 25711549 [205692391, 3370064150527, 3533768386704048127] (t 25161727 [55331222822850658303] z z) (t 26755049 [6849292543, 448875236163583] z z)) (t 26886143 [6882852607, 1847601678409269247] (t 26856103 [3437581183, 55001298943, 57673042041503743] z z) (t 27454913 [109819651, 1757114431, 28113830911, 112455323647, 449821294591, 460617005662207] z z))) (t 32319487 [] (t 28555073 [29240394751, 467846316031, 119768656904191, 31396634795492507647] (t 28332103 [226656823, 14854181617663, 60842727905951743] z z) (t 29988181 [3838487167, 4024945520672767] z z)) (t 33056521 [66113041, 277298196512767] (t 32804227 [65608453, 4299715641343] z z) (t 33112021 [1059584671, 67813419007, 71107523649732607, 18203526054331547647] z z)))))
private def rows37429697 : Tree :=
  (t 37429697 [2395500607] (t 35913727 [19281035367809023] (t 33640447 [67280893, 275582541823] (t 33548287 [4610841456058302463] (t 33292033 [279273814360063] z z) (t 33554167 [1073733343] z z)) (t 33685247 [9259330190251655167, 37037320761006620671] (t 33673207 [4413614587903, 18078165352054783] z z) (t 33816533 [2216200306687, 580963613196419071] z z))) (t 37093093 [] (t 36830951 [39546932506394623] (t 36169961 [] z z) (t 36901001 [147604003, 604586000383] z z)) (t 37224163 [297793303, 1219761373183] (t 37219691 [2382060223, 39964338903056383, 639429422448902143] z z) (t 37224377 [2439536771071, 2498085653577727] z z)))) (t 44728351 [] (t 38273023 [20066086682623, 321057386921983] (t 38268133 [] (t 37705939 [75411877, 19305440767, 77221763071, 1235548209151, 79075085385727] z z) (t 38272951 [1224734431, 4898937727, 1254128058367, 80264195735551, 1284227131768831, 5136908527075327, 328762145732820991] z z)) (t 41017021 [1312544671, 21000714751, 1344045744127, 5376182976511, 5505211367948287, 352333527548690431] (t 38371093 [5150080923336703] z z) (t 41884699 [335077591, 343119454207] z z))) (t 45083263 [] (t 45075073 [5769609343, 96797982199906303] (t 44731051 [5862988316671, 1536947209285664767] z z) (t 45083221 [24203869974167551] z z)) (t 48103057 [] (t 45088639 [] z z) (t 49203337 [] z z)))))
private def rows51027511 : Tree :=
  (t 51027511 [102055021, 1712199147978751] (t 50137111 [401096887, 102680803327, 410723213311, 1642892853247, 105145142607871, 1682322281725951, 6729289126903807] (t 49282931 [12919224664063] (t 49217527 [98435053] (t 49211527 [] z z) (t 49277009 [] z z)) (t 50020309 [400162471, 1600649887, 25610398207, 409766371327, 26225047764991, 104900191059967, 1678403056959487, 6713612227837951] (t 49747297 [407529857023, 26707876709924863] z z) (t 50063201 [13123767762943] z z))) (t 50200573 [] (t 50200193 [200800771, 12851249407] (t 50138623 [] z z) (t 50200543 [] z z)) (t 50331549 [100663097, 3298528395263, 844423269187583, 1688846538375167, 6917515421184688127] (t 50317313 [] z z) (t 51022123 [408176983, 104493307903] z z)))) (t 56213431 [112426861, 115125106687, 120717423870476287] (t 52753681 [1688117791, 442529950466047, 1770119801864191] (t 51414907 [26324432383, 107824875044863, 7066411010940207103] (t 51414529 [411316231, 6739005145087, 26956020580351, 431296329285631, 28265436236063178751] z z) (t 52171219 [104342437, 26711664127, 427386626047] z z)) (t 54867601 [1755763231, 112368846847, 28766424793087] (t 54165119 [866641903, 13866270463] z z) (t 56123401 [7532755369852927] z z))) (t 57409463 [229637851, 14696822527, 235149160447, 246571766065922047] (t 57110527 [467849437183] (t 56664133 [116048144383, 475333199396863] z z) (t 57394049 [3761376395263, 63105424240645505023] z z)) (t 64815103 [33981780721663] (t 64621729 [33086325247, 2220385701327798271] z z) (t 66572383 [2287409662414290943] z z)))))
private def rows76528513 : Tree :=
  (t 76528513 [612228103, 40122981023743] (t 71919889 [575359111, 2301436447, 617787142373900287] (t 67346143 [137924900863] (t 67108351 [536866807, 2199006445567] (t 66584449 [558550841556991] z z) (t 67268671 [134537341, 2257162046799871] z z)) (t 71695837 [143391673, 2294266783, 2405713087299583] (t 67622101 [135244201, 553960251391] z z) (t 71827319 [] z z))) (t 74448683 [1191178927, 19058862847, 1279018634861084671] (t 73653191 [19307742101503, 79084511647760383, 1265352186364166143] (t 73441663 [] z z) (t 74439737 [297758947, 76226290687] z z)) (t 75938761 [38880645631, 2548081992138751] (t 74816801 [1225798467583] z z) (t 76142723 [1218283567, 19492537087, 1247522373631, 319365727649791, 5232488081814192127, 20929952327256768511] z z)))) (t 90166183 [721329463] (t 81778141 [686004767817727] (t 76545829 [612366631, 2508253724671, 40132059594751, 41095229025026047] (t 76536631 [39186755071, 42076457867650531327] z z) (t 78462227 [321381281791, 336992698936328191] z z)) (t 84918199 [679345591, 10869529471, 43478117887, 695649886207, 44521592717311] (t 83945839 [10745067391, 11267019785633791] z z) (t 90144643 [] z z))) (t 96186913 [] (t 95589301 [191178601, 764714407, 783067553791, 12529080860671, 3207444700332031] (t 90166399 [3025482303930367, 12392375516898787327] z z) (t 96075043 [196761688063] z z)) (t 96195103 [] (t 96194737 [] z z) z))))
private def rows100646911 : Tree :=
  (t 100646911 [12882804607, 216137595594211327] (t 99356287 [853464006633979903] (t 98434321 [12599593087, 13211630921842687, 211386094749483007] (t 97795969 [195591937, 12517884031, 3204578312191, 13440975633140154367] (t 97649791 [819145817980927, 52425332350779391] z z) (t 98400667 [] z z)) (t 98553971 [1614708260863, 413365314781183] (t 98435053 [] z z) (t 98895871 [50634685951, 3240619900927] z z))) (t 100126211 [400504843, 102529240063, 6719356276834303, 107509700429348863] (t 99494467 [] (t 99356671 [12717653887, 3333856660815871] z z) (t 99876737 [] z z)) (t 100278271 [51342474751, 52574694146047, 3364780425347071] (t 100138817 [410168594431, 6562697510911, 420012640698367] z z) (t 100335583 [205487273983] z z)))) (t 111375787 [3564025183, 59794420341407743] (t 105416911 [863575334911, 3537204571799551, 56595273148792831] (t 100663097 [25769752831, 412316045311, 6917515352465211391] (t 100662501 [201325001, 805300007, 3298508832767, 26388070662143, 211104565297151, 216171074864283647] z z) (t 102858751 [822870007, 56547196371508133887] z z)) (t 109585699 [] (t 106984447 [3589802351919103] z z) (t 109714849 [219429697, 3510875167, 3595136172031, 942443376681156607] z z))) (t 114220543 [913764343] (t 113328577 [] (t 112276753 [] z z) (t 114207113 [29237020927, 119754837721087, 7848253044889223167] z z)) (t 114367663 [3747599581183, 959385492783103] (t 114220927 [58481114623] z z) (t 129620863 [67958663020543] z z)))))
private def rows147192733 : Tree :=
  (t 147192733 [18840669823] (t 135133183 [] (t 134718943 [] (t 133510337 [136714585087] (t 133168771 [272729643007] z z) (t 134537341 [4622667837486399487] z z)) (t 134742007 [269484013, 17660904341503, 72339064182800383, 18518800430796898303] (t 134741759 [551902244863] z z) (t 134825941 [] z z))) (t 143374717 [286749433, 1174525681663] (t 142436737 [284873473, 1166841749503] (t 142436531 [9115937983, 145855007743] z z) (t 143260603 [307649802345119743] z z)) (t 147057367 [1204693950463] (t 143558647 [19730550205536272383] z z) (t 147078977 [588315907] z z)))) (t 150208321 [307626641407, 80642478285258751] (t 147734401 [4727500831, 1210240212991, 309821494525951] (t 147324647 [589298587, 150860438527, 9886789699371007, 39547158797484031] (t 147306101 [9427590463] z z) (t 147597997 [4723135903] z z)) (t 148373221 [] (t 147834289 [295668577, 79367929560301567] z z) (t 148897663 [319755296517914623] z z))) (t 153073189 [4898342047, 1284070977830911, 5136283911323647] (t 151895047 [81548032411172863] (t 151887871 [303775741, 79632988110847] z z) (t 153047683 [] z z)) (t 163406779 [1307254231, 1370755413573631, 1403653543499399167] (t 162279511 [1298236087, 340324801052671] z z) (t 167891869 [352094768857087, 5633516301713407, 360545043309658111] z z)))))
private def rows200548351 : Tree :=
  (t 200548351 [105145093849087, 26917144025366527] (t 196870111 [100797496831, 6451039797247] (t 192413329 [384826657, 403519997739007, 103301119421186047, 26445086571823628287] (t 192362083 [1538896663, 393957545983, 6303320735743] (t 192127363 [393476839423] z z) (t 192389107 [1576051564543] z z)) (t 192805441 [1542443527, 6169774111] (t 192660511 [25252398497791, 101009593991167] z z) (t 196845361 [100784824831, 6605034280189951] z z))) (t 199721089 [6391074847, 428897772788252671] (t 198689087 [] (t 197130737 [] z z) (t 198712831 [397425661] z z)) (t 200277443 [3204439087] (t 200253377 [839923540164607] z z) (t 200523871 [25667055487, 6570766204927, 6728464593846271] z z)))) (t 228890551 [457781101] (t 212296717 [27826155290623] (t 200669701 [1683339459166207] (t 200555743 [1604445943] z z) (t 205716127 [28273409207193042943] z z)) (t 226633151 [] (t 220070941 [440141881, 28169080447, 450705287167, 1890394988789891071] z z) (t 228889093 [] z z))) (t 284284927 [145553882623, 39071822854743916543] (t 266305411 [532610821, 34905182830591, 139620731322367] (t 264544213 [568104371590529023] z z) (t 282607249 [9043431967, 2315118583807, 37041897340927] z z)) (t 286487323 [] (t 284849951 [] z z) (t 286784989 [587335657471, 150357928312831, 153966518592339967, 615866074369359871] z z)))))
private def rows385875209 : Tree :=
  (t 385875209 [] (t 327074821 [41865577087, 43899239360626687, 175596957442506751, 702387829770027007] (t 303775741 [2430205927, 38883294847, 622132717567, 39816493924351, 652353436456583167] (t 296746159 [9723778138111] (t 294649013 [1178596051] z z) (t 297793241 [1191172963] z z)) (t 306151423 [10519282795270897663] (t 303792127 [] z z) (t 306181783 [] z z))) (t 384303103 [] (t 384253993 [3074031943] (t 382356829 [12235418527, 783066785791] z z) (t 384302371 [805940485947391] z z)) (t 384826291 [206602041810747391] (t 384780049 [3078240391, 49251846271, 3227768997281791, 51644303956508671] z z) (t 384826657 [197031248383] z z)))) (t 400506563 [6408105007, 25632420031, 1640474882047, 107510161869897727] (t 397425151 [3179401207, 12717604831, 813926709247, 3413856052305723391] (t 393739537 [13211706519977983] (t 393689971 [201569265151, 825627710062591, 54108337606662029311] z z) (t 395658737 [26552208371744767, 1699341335791665151] z z)) (t 398206849 [796413697, 13048442028031, 53446418546819071, 54729132591942729727] (t 397425661 [3255711014911] z z) (t 400504843 [13761241620596916223] z z))) (t 430177757 [1804296286896127] (t 411431869 [862835166937087] (t 401291941 [] z z) (t 424594337 [1780877726056447] z z)) (t 488115997 [3998646247423] (t 449109943 [57486072703] z z) z))))
private def rows607551103 : Tree :=
  (t 607551103 [77766541183, 1304706059016863743] (t 573500509 [1174529042431] (t 536866807 [70368206127103] (t 532610821 [17043546271, 4363147845631, 69810365530111] (t 529000447 [16928014303, 4333571661823, 284004952429297663] z z) (t 532672417 [] z z)) (t 572973553 [18775197384703, 4806450530484223, 19687221372863381503] (t 565901449 [4747125422292991, 19444225729712095231] z z) (t 573045691 [18337462111, 75110244810751, 1230606250979360767] z z))) (t 588775423 [] (t 588700183 [] (t 573569431 [18354221791] z z) (t 588774301 [308687300722687, 1234749202890751] z z)) (t 598878017 [2453004357631, 156992278888447, 2572161497308332031, 41154583956933312511] (t 590610333 [2362441331, 4954398564286463, 1268326032457334783, 20293216519317356543] z z) (t 600832329 [153813076223, 1260036720427007, 161284700214657023, 2580555203434512383] z z)))) (t 768604009 [24595328287, 1650564541114744831] (t 715778731 [1431557461, 1501096797274111] (t 612366631 [] (t 607551487 [] z z) (t 670155601 [22486690543173631, 89946762172694527] z z)) (t 721418869 [369366460927, 23639453499391] (t 721283713 [92324315263, 1477189044223] z z) (t 768511651 [25182589779967, 402921436479487, 6446742983671807] z z))) (t 781328257 [] (t 771226177 [] (t 769559731 [394014582271, 25822139663777791] z z) (t 771745841 [3086983363, 3236936667889663] z z)) (t 787383697 [1574767393, 6450247245823, 1651263294930943, 6763574456037146623] (t 787343497 [403119870463, 103198686838783] z z) (t 787478323 [6299826583] z z)))))
private def rows1069120417 : Tree :=
  (t 1069120417 [] (t 805169153 [3220676611] (t 802224127 [] (t 801105761 [820332299263, 13762892176528769023] (t 794851327 [406963879423] z z) (t 802193407 [] z z)) (t 802582351 [6420658807, 430883118736474111] (t 802285591 [410770222591, 6572323561471, 420628707934207] z z) (t 802683397 [6575582388223] z z))) (t 859394203 [1845534998128492543, 29528559970055880703] (t 822766429 [6740102586367, 431366565527551] (t 822715009 [28268272460666765311] z z) (t 822870007 [27610935694721023] z z)) (t 898064521 [28738064671] (t 873610513 [6988884103, 111822145663] z z) (t 918396929 [14694350863] z z)))) (t 1175068481 [] (t 1145952571 [2346910865407, 9387643461631, 150202295386111, 600809181544447, 38451787618844671] (t 1073733343 [35184094183423] (t 1073602561 [2147205121, 2251507758006271, 576385986049605631, 9222175776793690111] z z) (t 1131814889 [] z z)) (t 1147000471 [2294000941, 38486949308137471, 39410636091532771327] (t 1146090289 [150220346359807] z z) (t 1150723729 [36823159327, 9426728787967, 150827660607487] z z))) (t 1224579073 [9796632583] (t 1177547479 [602904309247] (t 1177405981 [9876797231464447] z z) (t 1191179993 [1219768312831] z z)) (t 1224734359 [] (t 1224596353 [] z z) (t 1224734431 [] z z)))))
private def rows1645739989 : Tree :=
  (t 1645739989 [210654718591, 3370475497471, 14136798860948799487, 56547195443795197951] (t 1574766643 [12598133143, 211361600953647103] (t 1539166753 [50435416162303, 206583464600797183, 3305335433612754943] (t 1442829181 [48413313641480191, 12393808292218929151] (t 1442576341 [11540610727, 738599086591, 2954396346367] z z) (t 1537022569 [12296180551, 50365155540991, 201460622163967, 206295677095903231] z z)) (t 1543492073 [98783492671] (t 1539297457 [12609924767743] z z) (t 1574500777 [] z z))) (t 1605365263 [55159930421755510783] (t 1604452351 [210298778550271, 3445535187767656447] (t 1574961151 [201595027327, 3382203318007758847] z z) (t 1605172357 [51365515423, 821848246783] z z)) (t 1610283007 [] (t 1607889761 [1646479115263] z z) (t 1645736893 [3370469156863, 3534193066627825663] z z)))) (t 2147483647 [] (t 2130702241 [4468406466117631, 4575648221304455167] (t 2116001749 [4232003497, 1109394324979711] (t 1798832081 [7195328323, 115125253183, 29472064815103] z z) (t 2116353661 [4232707321, 16930829287, 1083573074431] z z)) (t 2147205121 [274842255487, 1152771971562340351] (t 2147074051 [4294148101, 72043850243244031] z z) (t 2147477503 [70368542818303] z z))) (t 2381928377 [2439094658047] (t 2294000941 [4588001881, 293632120447] (t 2293809151 [] z z) (t 2294266237 [19707596912463970303] z z)) (t 2449024951 [4898049901] (t 2448903073 [] z z) (t 2449454191 [4898908381, 20065928732671, 1284219438891007] z z)))))
private def rows3210739711 : Tree :=
  (t 3210739711 [25685917687, 102743670751, 1723752756839186431] (t 3149392009 [6298784017] (t 2885659093 [1512916434550783] (t 2885151361 [6195815369752444927] (t 2884788163 [1512459816402943] z z) (t 2885156863 [369300078463] z z)) (t 3082944511 [404087702945791, 1616350811783167] (t 3074400643 [] z z) (t 3148995547 [] z z))) (t 3204439087 [420012240011263, 6720195840180223] (t 3179017201 [101728550431, 6510627227647, 27307549823432916991] (t 3149897521 [26423255543840767] z z) (t 3179401207 [26045654687743] z z)) (t 3209160727 [] (t 3204441953 [3281348559871, 210006307831807] z z) (t 3209166847 [6418333693, 102693339103] z z)))) (t 4232707279 [135446632927] (t 3291470647 [] (t 3220695041 [216137185491943423] (t 3220545541 [103057457311] z z) (t 3221200029 [51539200463, 6597017659391, 1688836520804351, 1729368597303656447] z z)) (t 3592879471 [459888572287, 7534814368366591, 120557029893865471, 7715649913207390207] (t 3365248477 [107687951263, 112919001184600063] z z) (t 3655073791 [479077831933951] z z))) (t 4294434817 [] (t 4261379209 [8522758417, 8727304620031, 571952635578417151, 9151242169254674431, 36604968677018697727] (t 4260632449 [2287409628591423487, 9149638514365693951] z z) (t 4261412863 [] z z)) (t 4588001881 [587264240767, 2405434330185727] (t 4584338203 [615299457990262783] z z) z))))
private def rows6250625929 : Tree :=
  (t 6250625929 [12501251857, 800080118911, 209736202692067327] (t 5725566337 [183218122783] (t 4898413441 [642044846538751, 10272717544620031] (t 4897796803 [39182374423] (t 4860673921 [2488665047551, 9954660190207, 41752871054430175231] z z) (t 4898342047 [] z z)) (t 4898909623 [] (t 4898908381 [156765068191, 41095022036123647] z z) (t 4898937727 [] z z))) (t 6155927203 [] (t 5769603841 [11816148666367] (t 5726257153 [] z z) (t 5770297219 [] z z)) (t 6157226161 [] (t 6156702241 [12911540418117631] z z) (t 6249586561 [51196613107711, 3355221236627013631, 13420884946508054527] z z)))) (t 6582147127 [] (t 6408845897 [6562658198527, 6720161995292671] (t 6298778011 [51599589466111] (t 6298021129 [201536676127] z z) (t 6408105007 [13438770231640063] z z)) (t 6442432509 [3298525444607, 1729377308302639103] (t 6441383939 [] z z) (t 6442450941 [206158430111, 3298534881791, 844424929738751] z z))) (t 8465414773 [71013046088105983] (t 7185758869 [14371517737, 57486070951, 58865736654847, 241114057338257407] (t 6987720841 [55901766727, 223607066911, 57243409129471, 58617250948579327, 15006016242836307967] z z) (t 7310147393 [122643921804197887, 490575687216791551] z z)) (t 8522760577 [] (t 8522758417 [4575621084090466303] z z) (t 8588345347 [] z z)))))
private def rows14620253339 : Tree :=
  (t 14620253339 [3924594371889987583] (t 12297675139 [24595350277, 100742554738687, 103160376052416511] (t 9528287233 [312222916050943] (t 8611930049 [564391447691263] (t 8588877823 [] z z) (t 9177119101 [4926928301286490111] z z)) (t 9796817539 [313498161247, 20545415495548927] (t 9721320283 [19909263939583, 5096771568533503] z z) (t 11451132673 [23451919714303] z z))) (t 12599664433 [6605852866248703, 105693645859979263, 27057573340154691583] (t 12314476543 [6456332277776383] (t 12313392739 [25217828329471] z z) (t 12596036251 [] z z)) (t 12817695041 [] (t 12599687167 [6764405540261986303] z z) (t 14371518103 [] z z)))) (t 23081073313 [] (t 18354129349 [9397314226687] (t 17221782209 [288933560025350143] (t 17176674313 [35177828993023] z z) (t 18337461019 [37555120166911, 153825772203671551] z z)) (t 18910003201 [] (t 18801095123 [19252321405951, 315430033915117567, 1261720135660470271] z z) (t 19595507713 [] z z))) (t 25002504097 [52434051472031743] (t 24595204411 [] (t 23085272701 [] z z) (t 24628764817 [788120474143, 12609927586303] z z)) (t 25199179417 [50398358833, 13528706435256418303] (t 25194985897 [12899832779263] z z) z))))
private def rows73401892673 : Tree :=
  (t 73401892673 [293607570691] (t 46170533749 [] (t 34355150881 [72047973380390911] (t 25764487183 [] (t 25435235261 [] z z) (t 29236979099 [1916074662232063] z z)) (t 37602191201 [] (t 34355273761 [] z z) (t 39191276911 [5136879047278591] z z))) (t 68182084489 [2287811117604405247] (t 49321020253 [25858419066404863, 413734705062477823] (t 49190421283 [] z z) (t 49392123881 [207165582762573823] z z)) (t 68718821377 [35184036545023] (t 68710170691 [562873718300671] z z) (t 68718952447 [] z z)))) (t 92341796863 [] (t 78651905953 [629215247623] (t 78382479361 [164379973356879871, 10520318294840311807] (t 75362678173 [154342764898303] z z) (t 78382534039 [10032964356991] z z)) (t 92341532629 [11819716176511] (t 92324838049 [738598704391] z z) (t 92341796821 [11819749993087] z z))) (t 100797496831 [] (t 98855756353 [202456589010943] (t 98507423743 [201743203825663] z z) (t 100780538281 [3224977224991, 211352107417075711] z z)) (t 105326530213 [13481795867263] (t 100931731409 [25838523240703] z z) (t 107687950717 [55136230767103, 14114875076378623] z z)))))
private def rows274842181897 : Tree :=
  (t 274842181897 [8794949820703, 2251507154100223] (t 156749220769 [1284089616539647, 82181735458537471, 1314907767336599551, 5259631069346398207] (t 137437511683 [1099500093463] (t 137421905953 [1152778499652583423] (t 137420996737 [] z z) (t 137422045183 [1099376361463] z z)) (t 152471338937 [] (t 137437872127 [1125891048464383] z z) (t 156745971841 [5015871098911] z z))) (t 183240753109 [] (t 156765857719 [5136903625736191] (t 156764809219 [328759633183244287] z z) (t 156766306231 [313532612461] z z)) (t 272729642881 [34909394288767, 142988879006793727] (t 205083068513 [3281329096207] z z) (t 272730423169 [9151314438555435007] z z)))) (t 549686607871 [4503032691679231] (t 311083138999 [] (t 274842517603 [144096633869041663] (t 274842255427 [140719234778623, 2251507756457983, 9222175770451902463] z z) (t 274842779647 [] z z)) (t 410169376577 [] (t 410168203073 [1640672812291, 6562691249167, 105003059986687, 1680048959787007, 430092533705474047, 27525922157150339071] z z) (t 549683986633 [] z z))) (t 1099503239167 [] (t 788126498449 [1576252996897, 26445136999605075967] (t 549687132289 [1099374264577, 4611109875416563711, 18444439501666254847] z z) (t 813929856833 [3413869254234079231] z z)) (t 1574105513251 [51580289458208767] (t 1174673554909 [39415503920392306687] z z) z))))
def table : Tree :=
  (t 22368253 [732962914303] (t 565133 [9042127, 37036556287, 148146225151, 9708911011561471, 39767699503355789311] (t 48641 [213925380346609663, 54764897368732073983] (t 8977 [] (t 1123 [143743, 588775423] rows257 rows3431) (t 23563 [3316197438116593663] rows13943 rows31519)) (t 194911 [24948607, 6540127895551, 26788363860180991] (t 97687 [] rows69469 rows138161) (t 388111 [776221, 3104887, 198712831, 794851327, 12717621247, 208365506527231] rows263203 rows436153))) (t 3438223 [7041480703] (t 1397761 [2795521, 44728351, 11450458111, 183207329791, 3001668891312127, 48026702260994047] (t 786333 [100650623, 25766559743, 3298119647231, 864582276803985407, 3458329107215941631] rows744727 rows1122167) (t 2107649 [33722383, 2210030157823, 565767720402943] rows1719313 rows3013363)) (t 9233407 [4957147636957183] (t 6151441 [49211527] rows4675871 rows6714299) (t 13441431 [26882861, 1720503167, 13764025343, 28188723904511, 29558019356897574911] rows12007273 rows17944831)))) (t 488116471 [1023654433390591, 16378470934249471] (t 96468233 [1580535529471, 6322142117887] (t 49209343 [] (t 33288097 [] rows25100287 rows37429697) (t 66576067 [2130434143] rows51027511 rows76528513)) (t 180353653 [] (t 133152769 [4260888607, 272696870911, 1116966383255551, 4467865533022207] rows100646911 rows147192733) (t 294350653 [] rows200548351 rows385875209))) (t 4764692921 [] (t 1442396833 [11539174663] (t 788527601 [3154110403] rows607551103 rows1069120417) (t 2863131307 [] rows1645739989 rows3210739711)) (t 25317343189 [810154982047] (t 8588861443 [] rows6250625929 rows14620253339) (t 136364134561 [69818436895231, 17873519845179391] rows73401892673 rows274842181897)))))
def lookupTree (n : Nat) (tree : Tree) : Option (List Nat) :=
  Tree.rec none (fun m vals _ _ l r => sel (Nat.beq n m) (some vals) (sel (Nat.blt n m) l r)) tree

def lookup (n : Nat) : Option (List Nat) :=
  Nat.rec (motive := fun _ => Option (List Nat)) none (fun i _ =>
    Option.rec (motive := fun _ => Option (List Nat)) none (fun z => some z)
      (lookupTree (Nat.succ i) table)) n

def useRow (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand) :=
  sel (Nat.blt N 73786976294838206464)
    (Option.rec (motive := fun _ => List Cand)
      (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)
      (fun qs => emitRow D N g e qs acc) (lookup m))
    (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)

def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (useRow D N g e m acc)))
    f

def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  sel (memState fr (num, den, tops, H, sp)) 1
    (sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => body k pm leaf rec num den sp tops E
              (sortCands (successors tops D (minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (findEnd k leaf num den t sp 128 (maxF D (Nat.add (Nat.mul 2 t) 1))))
          (maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (lenL tops))))

def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (kOf s v bits) (pmLit (Nat.pow 2 (Nat.add bits 40))) (leafF tabs) fr 96 num den tops H sp
def valid (rows : Nat → List Nat) : Tree → Bool
  | .z => true
  | .t m vals l r => (vals == rows m) && valid rows l && valid rows r

theorem lookupTree_sound {rows : Nat → List Nat} {n : Nat} {qs : List Nat} (tree : Tree)
    (ok : valid rows tree = true) (hit : lookupTree n tree = some qs) : qs = rows n := by
  induction tree with
  | z => simp [lookupTree] at hit
  | t m vals l r hl hr =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
    change sel (Nat.beq n m) (some vals) (sel (Nat.blt n m) (lookupTree n l) (lookupTree n r)) = some qs at hit
    by_cases h : n = m
    · subst m
      simpa [sel, ok.1.1, eq_comm] using hit
    · rw [TernaryCheck.beq_false h] at hit
      change sel (Nat.blt n m) (lookupTree n l) (lookupTree n r) = some qs at hit
      cases hlt : Nat.blt n m
      · rw [hlt] at hit; exact hr ok.2 hit
      · rw [hlt] at hit; exact hl ok.1.2 hit

theorem lookup_sound {rows : Nat → List Nat} (ok : valid rows table = true) {m : Nat} {qs : List Nat}
    (hit : lookup m = some qs) : 0 < m ∧ qs = rows m := by
  cases m with
  | zero => simp [lookup] at hit
  | succ m =>
    refine ⟨Nat.succ_pos _, lookupTree_sound table ok ?_⟩
    change Option.rec (motive := fun _ => Option (List Nat)) none (fun z => some z) (lookupTree (Nat.succ m) table) = some qs at hit
    cases r : lookupTree (Nat.succ m) table <;> simpa only [r] using hit

theorem useRow_eq_of (rows : Nat → List Nat) (ok : valid rows table = true)
    (correct : ∀ D N g e m acc, 0 < m → N < 73786976294838206464 →
      emitRow D N g e (rows m) acc = FastSharp.emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)
    (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand) :
    useRow D N g e m acc = FastSharp.emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc := by
  unfold useRow
  cases h : Nat.blt N 73786976294838206464 with
  | false => rfl
  | true =>
    cases hrow : lookup m with
    | none => rfl
    | some qs =>
      obtain ⟨pos, eq⟩ := lookup_sound ok hrow
      exact eq ▸ correct D N g e m acc pos (TernaryCheck.blt_iff.mp h)

section
variable (correct : ∀ D N g e m acc, useRow D N g e m acc =
    FastSharp.emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)

include correct

theorem emitV_correct (D N : Nat) (g : List Nat) (f : Nat) : SevenRows.emitV D N g f = FastSharp.emitV D N g f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    funext e m acc
    change sel _ acc (SevenRows.emitV D N g f _ _ (useRow D N g e m acc)) = sel _ acc (FastSharp.emitV D N g f _ _ _)
    rw [correct, ih]

theorem subsets_correct (D N b : Nat) (ts : List Nat) : SevenRows.subsets D N b ts = FastSharp.subsets D N b ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    funext m g acc
    change SevenRows.subsets D N b ts m g (sel _ acc (SevenRows.subsets D N b ts _ _ (SevenRows.emitV _ _ _ _ _ _ _))) = FastSharp.subsets D N b ts m g _
    rw [ih, emitV_correct correct]; rfl

theorem successors_correct : SevenRows.successors = FastSharp.successors := by
  funext ts D N b
  unfold SevenRows.successors FastSharp.successors
  rw [subsets_correct correct, emitV_correct correct]

theorem node_correct : SevenRows.node = FastSharp.node := by
  unfold SevenRows.node FastSharp.node
  rw [successors_correct correct]

theorem run_correct : SevenRows.run = FastSharp.run := by
  unfold SevenRows.run FastSharp.run
  rw [node_correct correct]

theorem runOf_correct : SevenRows.runOf = FastSharp.runOf := by
  unfold SevenRows.runOf FastSharp.runOf
  rw [run_correct correct]

end

/-- Every cached entry is checked against the original primality predicate. -/
private def table_ok_box : { _u : Unit // valid (fun m => fullRow 66 (Nat.mul 2 m)) table = true } := ⟨(), by decide +kernel⟩
theorem table_ok : valid (fun m => fullRow 66 (Nat.mul 2 m)) table = true := table_ok_box.2

theorem runOf_eq : SevenRows.runOf = FastSharp.runOf :=
  runOf_correct (useRow_eq_of _ table_ok emitRow_full_eq)

end
end SevenRows
end

section
namespace H4R2H1Cert
open scoped BigOperators

private def tab_12_9_66 : List (List (Nat × Nat) × Nat) := [
  ([(5, 42300026050815051303458698609022), (11, 22524676687254672640110128605156), (23, 14699672982142145470377392769501), (31, 10981231221472672559320396700398), (47, 6924749300742338474530946443193), (53, 5175860972649688652095679983924), (71, 3973940403544404478824731759567), (107, 2594783500518321565159337068533), (127, 1937483189288869282901787258339), (191, 1176892829151931642003765335112), (383, 690568848879188078404875802923), (431, 411216216606670858445417133589), (647, 279756154360780401993907171549), (863, 238749772639711219085489391240), (971, 208939870829512031107825912238), (1151, 163505943066702420228565214793), (2591, 72882618906867964944097967894), (4373, 52195265361476721239117047530), (6143, 52195265361476721239117047530), (6911, 35152957487314652788005770713), (8191, 27964924027381749954507138436), (8747, 12119291524528882435798348367), (15551, 8570869705474382267857045241), (23327, 6749111030377872036153642682), (27647, 6749111030377872036153642682), (62207, 4006284210825408085512949338), (73727, 3070442296353291392101553784), (131071, 2080090264924987172182254405), (139967, 1337326241353759007242779870), (165887, 1337326241353759007242779870), (294911, 921624808466249149208813759), (442367, 597095388445255361865466958), (497663, 567054328078337761830299165), (524287, 469241781764431172208639967), (786431, 221653773907355117228815121), (995327, 103445804820664894510570210), (10616831, 14805073670280195524027042), (17915903, 7161579542913095351749437), (18874367, 7161579542913095351749437), (63700991, 1575662760227362321212267), (95551487, 1151011079911182118182362), (169869311, 679647648362065097738422), (2147483647, 73211741611650342770846), (4076863487, 27877023376101748719363), (6115295231, 22387515259852353527022), (7247757311, 22387515259852353527022), (9172942847, 10965701257057481600877), (10871635967, 10965701257057481600877), (32614907903, 5489508198053060298881), (51539607551, 2036931455907207513527), (824633720831, 157412297899319946995), (1174136684543, 89826531592132066249), (2348273369087, 43042484642320726976), (3710851743743, 43042484642320726976), (7421703487487, 18140280862738306394), (16698832846847, 9520413415949336903), (18786186952703, 5182376983768969596), (26388279066623, 5147851857736702445), (66795331387391, 2789867172837230084), (79164837199871, 1355120411548709403), (150289495621631, 647868701178089418), (4274901208793087, 23758040924875883), (108086391056891903, 989842808725042), (2305843009213693951, 121341439612944), (2462343096264818687, 79120193106345), (17509995351216488447, 46901636744343), (55340232221128654847, 42731637089371), (70039981404865953791, 40972418484928)], 39582418599936),
  ([(5, 41667765751441959103746247042398), (11, 22017616447163380875113400811900), (23, 13735632525672282118668273203443), (31, 10474170981381380794323668907142), (47, 6417689060651046709534218649937), (53, 4858948322592631297323457671475), (71, 3657027753487347124052509447118), (107, 2520005808861339972995532100598), (127, 1862705497631887690737982290404), (191, 1102115137494950049839960367177), (383, 669832589060639877007037541856), (431, 373656198822130723632653490474), (647, 259019894542232200596068910482), (863, 238625978635782676659952967712), (971, 146339841188611809351917514448), (1151, 146339841188611809351917514448), (2591, 71685943535558759613648970041), (6143, 49407607791530379036853249283), (6911, 35029163483386110362469347185), (8191, 23219826837018044456116837457), (15551, 7374194334165176937408047388), (23327, 6542787690496970925623944208), (27647, 6542787690496970925623944208), (62207, 2946648292424748966565130256), (73727, 2946648292424748966565130256), (131071, 1956296260996444746645830877), (165887, 1213532237425216581706356342), (294911, 921622919519651603304217175), (442367, 597093499498657815960870374), (497663, 567052439131740215925702581), (524287, 469239892817833626304043383), (786431, 221651884960757571324218537), (995327, 97859769978812691692391593), (10616831, 14803184723682649619430458), (18874367, 6254138927691790467928019), (63700991, 1575544701060892533570820), (95551487, 1149122133313636213585778), (169869311, 668222145006057437390849), (2147483647, 73093682445180555129399), (4076863487, 27758964209631961077916), (6115295231, 15920010870684685916666), (7247757311, 15443204288269172773870), (10871635967, 10962011903844693179449), (32614907903, 5371449031583272657434), (51539607551, 2036930550789235528323), (824633720831, 147984858361302916943), (3710851743743, 39353131429532305548), (7421703487487, 18139375744766321190), (16698832846847, 9519508297977351699), (26388279066623, 5146946739764717241), (66795331387391, 1458498644948281017), (79164837199871, 1333244734530586037), (4274901208793087, 23751883659760336), (108086391056891903, 983685543609495), (2305843009213693951, 84724836739838), (17509995351216488447, 42503590233239), (55340232221128654847, 38333590578267), (70039981404865953791, 36574371973824)], 35184372088832),
  ([(5, 40703725294972095752037127476340), (11, 21385356147790288675400949245276), (23, 13228572285580990353671545410187), (31, 9510130524911517442614549341084), (47, 5453648604181183357825099083879), (53, 4351888082501339532326729878219), (71, 3149967513396055359055781653862), (107, 2502839706983249362118884400253), (127, 1845539395753797079861334590059), (191, 1084949035616859438963312666832), (383, 595054897403658284843232573921), (431, 352919939003582522234815229407), (647, 221459876757692065783305267367), (863, 221459876757692065783305267367), (971, 127266394657400019977647459746), (1151, 127266394657400019977647459746), (2591, 71562149531630217188112546513), (6143, 48210932420221173706404251430), (6911, 32241505913439768160205548938), (8191, 23096032833089502030580413929), (15551, 7250400330236634511871623860), (27647, 6418993686568428500087520680), (62207, 2764778089122324503440846582), (73727, 2764778089122324503440846582), (131071, 1749972921115543636116132403), (165887, 1007208897544315471176657868), (294911, 797828915591109177767793647), (442367, 591507464656805613142691757), (497663, 443258435203197790389279053), (524287, 380597272720851381412903631), (786431, 133009264863775326433078785), (995327, 97857881032215145787795009), (10616831, 9217149881830446801251841), (18874367, 5646691015856338008941095), (63700991, 1573655754463346628974236), (169869311, 668104085839587649749402), (2147483647, 71204735847634650532815), (4076863487, 25870017612086056481332), (7247757311, 15439514935056384352442), (10871635967, 10843952737374905538002), (32614907903, 3482502434037368060850), (51539607551, 2033241197576447106895), (824633720831, 147983953243330931739), (3710851743743, 29925691891515275496), (7421703487487, 16808007216877372123), (16698832846847, 5830155085188930271), (26388279066623, 5022589151225985257), (66795331387391, 1457593526976295813), (79164837199871, 1333240336484074933), (4274901208793087, 22846765687775132), (108086391056891903, 975486716162870), (2305843009213693951, 78567571624291), (17509995351216488447, 36346325117692), (55340232221128654847, 32545544182171), (70039981404865953791, 32176325462720)], 30786325577728),
  ([(5, 40196665054880803987040399683084), (11, 20421315691320425323691829679218), (23, 12596311986207898153959093843563), (31, 9003070284820225677617821547828), (47, 4946588364089891592828371290623), (53, 3387847626031476180617610312161), (71, 3072499976715441335677381057986), (107, 2185927056926192007346662087804), (127, 1693343073689358422011986366952), (191, 932752713552420781113964443725), (383, 577888795525567673966584873576), (431, 278142247346600930071010261472), (647, 167076101007159997555616242202), (863, 146682185100710473619500299432), (1151, 126069719286090814647198461893), (2591, 54396047653539606311464846168), (6143, 48087138416292631280867827902), (6911, 31044830542130562829756551085), (8191, 21067950818112090688347312896), (27647, 5222318315259223169638522827), (73727, 2640984085193782077904423054), (131071, 1626178917187001210579708875), (165887, 883414893615773045640234340), (294911, 701546579259946128420547250), (442367, 591505575710208067238095173), (524287, 377017159238952341077200449), (786431, 129429151381876286097375603), (10616831, 9215260935232900896655257), (18874367, 5635265512500330348593522), (169869311, 666215139242041745152818), (2147483647, 60656174004135190762478), (7247757311, 15321455768586596710995), (10871635967, 8955006139829000941418), (51539607551, 2010696073363792173470), (824633720831, 144294600030542510311), (3710851743743, 29924786773543290292), (7421703487487, 16807102098905386919), (26388279066623, 5022582993960869710), (79164837199871, 1333235938437563829), (108086391056891903, 971088669651766), (2305843009213693951, 70368744177666), (55340232221128654847, 28147497671067)], 26388279066624),
  ([(5, 38130864076731096809832910911366), (11, 19914255451229133558695101885962), (23, 11632271529738034802249974277505), (31, 8370809985447133477905369981204), (47, 4314328064716799393115919723999), (53, 2880787385940184415620882518905), (71, 2755587326658383980905158745537), (107, 1678866816834900242349934294548), (127, 1618565382032376829848181399017), (191, 857975021895439188950159475790), (383, 425692473461129016117236650469), (431, 260976145468510319194362561127), (863, 129516083222619862742852599087), (1151, 125945925282162272221662038365), (6143, 35322601122327816937194791466), (6911, 30921036538202020404220127557), (8191, 20944156814183548262810889368), (27647, 5098524311330680744102099299), (73727, 2434660745312880967374724580), (131071, 1444308713884576747455425201), (294911, 701544690313348582515950666), (442367, 467711571781665641701671645), (524287, 377015270292354795172603865), (786431, 129427262435278740192779019), (18874367, 5635147453333860560952075), (2147483647, 58767227406589286165894), (7247757311, 13432509171040692114411), (51539607551, 2010695168245820188266), (824633720831, 121749475817887576886), (3710851743743, 26235433560754868864), (7421703487487, 13117748886116965491), (26388279066623, 5021677875988884506), (79164837199871, 1333229781172448282), (108086391056891903, 966690623140662), (2305843009213693951, 65970697666562), (55340232221128654847, 23749451159963)], 21990232555520),
  ([(5, 33905362075970332133779187049007), (11, 17848454473079426381487613114244), (23, 11125211289646743037253246484249), (31, 7406769528977270126196250415146), (47, 3350287608246936041406800157941), (71, 2248527086567092215908430952281), (127, 1601399280154286218971533698672), (191, 840808920017348578073511775445), (383, 350914781804147423953431682534), (1151, 108779823404071661345014338020), (6143, 34125925751018611606745793613), (8191, 18156499244237206060547091121), (73727, 2310866741384338541838301052), (131071, 1320514709956034321919001673), (294911, 577750686384806156979527138), (524287, 371429235450502592354425248), (786431, 123841227593426537374600402), (18874367, 5633258506736314656355491), (2147483647, 47341724050581625818321), (51539607551, 2007005815033031766838), (824633720831, 121748570699915591682), (26388279066623, 3690309348099935439), (79164837199871, 1332324663200463078), (108086391056891903, 962292576629558), (2305843009213693951, 61572651155458), (55340232221128654847, 19351404648859)], 17592186044416),
  ([(5, 25116317914387941612337331647294), (11, 13622952472318661705433889251885), (23, 9059410311497035860045757712531), (31, 6899709288885978361199522621890), (47, 2843227368155644276410072364685), (127, 1284486630097228864199311386223), (191, 523896269960291223301289462996), (383, 333748679926056813076783982189), (6143, 34002131747090069181209370085), (8191, 16959823872928000730098093268), (131071, 1114191370075133211389303199), (524287, 371427346503905046449828664), (786431, 123839338646828991470003818), (2147483647, 47223664884111838176874), (51539607551, 1888946648563244125391), (824633720831, 118059217487127170254), (26388279066623, 3689404230127950235), (108086391056891903, 956135311514011), (2305843009213693951, 57174604644354), (55340232221128654847, 14953358137755)], 13194139533312),
  ([(31, 4833908310736271183992033850172), (127, 777426390005937099202583592967), (8191, 16836029868999458304561669740), (131071, 990397366146590785852879671), (524287, 247633342575362620913405136), (2147483647, 45334718286565933580290), (2305843009213693951, 51017339528807)], 8796093022208)
]

private def tab_12_9_66_box : { _u : Unit // SharpCheck.tablesOf 9 66 = tab_12_9_66 } := ⟨(), by decide +kernel⟩
private theorem tab_12_9_66_ok : SharpCheck.tablesOf 9 66 = tab_12_9_66 := tab_12_9_66_box.2

private def s0 : TernaryCheck.State := (46080, 32395, [31, 19, 11], 31, 2)
private def s1 : TernaryCheck.State := (1105920, 745085, [31, 23, 19, 11], 31, 3)

private def fr2 : List TernaryCheck.State := [s0, s1]

private abbrev cfg9 := SharpCheck.cfgOf 12 9 66 tab_12_9_66

private def ReachFr2 (st : TernaryCheck.State) : Prop :=
  ∀ T : Finset ℕ, BalanceProfile.Data 12 9 (2^66) T → SharpCheck.CutOK cfg9 T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
    ∃ f ∈ fr2, SharpCheck.Inv T f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2

private abbrev RBranch := { st : TernaryCheck.State // ReachFr2 st }

private def leafBranch (st : TernaryCheck.State) (hm : st ∈ fr2) : RBranch :=
  ⟨st, fun _ _ _ hI => ⟨st, hm, hI⟩⟩

private noncomputable def stepBranch (st : TernaryCheck.State) (children : List RBranch)
    (check : SevenRows.runOf 12 9 66 tab_12_9_66 (children.map Subtype.val)
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : RBranch := by
  refine ⟨st, fun T c cut hI => ?_⟩
  by_contra! hno
  have hrun : SharpCheck.run cfg9 (children.map Subtype.val) 96
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0 := by
    rw [SevenRows.runOf_eq] at check
    rwa [← FastSharp.runOf_eq 12 9 66 tab_12_9_66]
  refine SharpCheck.run_sound c (by decide) cut (children.map Subtype.val) ?_ 96
    st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 hrun hI
  intro ch hch hIch
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hch
  obtain ⟨f, hf, hIf⟩ := b.2 T c cut hIch
  exact hno f hf hIf

private def rbranch0 : RBranch := leafBranch s0 (by decide)
private def rbranch1 : RBranch := leafBranch s1 (by decide)
private noncomputable def rbranch2 : RBranch :=
  stepBranch (11083494850560, 6953619039455, [73, 53, 47, 43, 23], 73, 7) [] (by decide +kernel)
private noncomputable def rbranch3 : RBranch :=
  stepBranch (394060447838857405745237852160, 246010693300388845288236694555, [8191, 6143, 5503, 751, 127, 73, 71, 23], 8191, 7) [] (by decide +kernel)
private noncomputable def rbranch4 : RBranch :=
  stepBranch (64137442682105697549680640, 40047321064689702960806885, [8191, 5503, 751, 127, 73, 71, 23], 8191, 6) [] (by decide +kernel)
private noncomputable def rbranch5 : RBranch :=
  stepBranch (7829277671155480657920, 4889185821595617502235, [5503, 751, 127, 73, 71, 23], 5503, 6) [rbranch3, rbranch4] (by decide +kernel)
private noncomputable def rbranch6 : RBranch :=
  stepBranch (4633337085626662745398105994081069650061685518499840, 2892572114004855940294552449585950397653478577843315, [1048447, 524287, 149503, 131071, 6143, 6007, 127, 71, 43, 23], 1048447, 7) [] (by decide +kernel)
private noncomputable def rbranch7 : RBranch :=
  stepBranch (4633893909115084640910253626920518258648766396497920, 2892919736809217640836856556144172062411071797434585, [1048573, 149503, 131071, 8191, 6143, 6007, 127, 71, 43, 23], 1048573, 7) [] (by decide +kernel)
private noncomputable def rbranch8 : RBranch :=
  stepBranch (7746872688928709600548444648863870491358658560, 4836357307462042825320084172436228559348756295, [524221, 131071, 6143, 6007, 127, 73, 71, 43, 23], 524221, 7) [] (by decide +kernel)
private noncomputable def rbranch9 : RBranch :=
  stepBranch (14777847341257538982622714515727822356480, 9225798484726943074237934330055889709395, [262111, 131071, 6143, 6007, 127, 73, 71, 43, 23], 262111, 7) [rbranch8] (by decide +kernel)
private noncomputable def rbranch10 : RBranch :=
  stepBranch (56379896156061298157362938422231040, 35198059160916341070149418872370445, [131071, 8191, 6143, 6007, 127, 73, 71, 43, 23], 131071, 7) [rbranch6, rbranch7, rbranch9] (by decide +kernel)
private noncomputable def rbranch11 : RBranch :=
  stepBranch (430144471405496964701560504320, 268541928885232744620468439795, [8191, 6143, 6007, 127, 73, 71, 43, 23], 8191, 7) [rbranch10] (by decide +kernel)
private noncomputable def rbranch12 : RBranch :=
  stepBranch (5427279150372210057422842753693085859840, 3388234843265642508552591516910942465985, [131071, 94207, 8191, 6277, 6007, 127, 71], 131071, 6) [] (by decide +kernel)
private noncomputable def rbranch13 : RBranch :=
  stepBranch (439525877520135082095767715840, 274399753803126475334963437505, [8191, 6277, 6007, 127, 71, 23], 8191, 6) [rbranch12] (by decide +kernel)
private noncomputable def rbranch14 : RBranch :=
  stepBranch (618332677645401886758493224960, 386048148133727880147054662515, [8831, 8191, 6007, 127, 73, 71, 43], 8831, 7) [] (by decide +kernel)
private noncomputable def rbranch15 : RBranch :=
  stepBranch (10351713467354221453519521243463680, 6462592401666440729364402839660285, [15823, 9343, 8191, 6007, 127, 71], 15823, 6) [] (by decide +kernel)
private noncomputable def rbranch16 : RBranch :=
  stepBranch (591735375980830552196802674934411255786460906782720, 369418218497693104683853761369624482812525902056255, [803497, 524287, 131071, 16381, 6007, 127, 71, 23], 803497, 6) [] (by decide +kernel)
private noncomputable def rbranch17 : RBranch :=
  stepBranch (660541815048368988498756474345389308784886593617920, 412373878760568344753962868092815752262410960779705, [896927, 524287, 131071, 16381, 6007, 127, 71, 43, 23], 896927, 7) [] (by decide +kernel)
private noncomputable def rbranch18 : RBranch :=
  stepBranch (736449096302455702686008770319790784527728640, 459763033959919084556449820434456485602965415, [524287, 131071, 16381, 9343, 6007, 127, 71, 43, 23], 524287, 6) [rbranch16, rbranch17] (by decide +kernel)
private noncomputable def rbranch19 : RBranch :=
  stepBranch (10716744819400711315189383026442240, 6690496500770900940890999362729895, [16381, 9343, 6007, 127, 71, 43, 23], 16381, 6) [rbranch18] (by decide +kernel)
private noncomputable def rbranch20 : RBranch :=
  stepBranch (14006088156519850875545028415979520, 8744263381238731819460557981193915, [16381, 12211, 6007, 127, 73, 23], 16381, 6) [] (by decide +kernel)
private noncomputable def rbranch21 : RBranch :=
  stepBranch (1146911902761206262327630888960, 716097238656844797269720578265, [16381, 6007, 127, 73, 71, 43, 23], 16381, 6) [] (by decide +kernel)
private noncomputable def rbranch22 : RBranch :=
  stepBranch (70010493392821771598561280, 43715111327565154585783565, [8191, 6007, 127, 73, 71, 43, 23], 8191, 6) [rbranch14, rbranch15, rbranch19, rbranch20, rbranch21] (by decide +kernel)
private noncomputable def rbranch23 : RBranch :=
  stepBranch (8546202806740938915840, 5336968786175699497715, [6007, 127, 73, 71, 43, 23], 6007, 6) [rbranch11, rbranch13, rbranch22] (by decide +kernel)
private noncomputable def rbranch24 : RBranch :=
  stepBranch (16438332387759011737208252761374720, 10262747713123469178470720677469305, [24571, 9343, 8191, 751, 127, 71, 43, 23], 24571, 7) [] (by decide +kernel)
private noncomputable def rbranch25 : RBranch :=
  stepBranch (668986341679920712079124725760, 417677250137294744962383324955, [9343, 8191, 6143, 751, 127, 71, 43, 23], 9343, 7) [rbranch24] (by decide +kernel)
private noncomputable def rbranch26 : RBranch :=
  stepBranch (874321618642464868997246484480, 545890709774858838781511589535, [12211, 8191, 6143, 751, 127, 73, 23], 12211, 7) [] (by decide +kernel)
private noncomputable def rbranch27 : RBranch :=
  stepBranch (4017280475046967637608099186441506090447452023315570611978240, 2507971350338627433842614194354051618519540863700079917454165, [1012663, 524287, 131071, 24571, 16381, 751, 127, 73, 71], 1012663, 7) [] (by decide +kernel)
private noncomputable def rbranch28 : RBranch :=
  stepBranch (71595284854443569357783040, 44704832509610911373475685, [8191, 6143, 751, 127, 73, 71, 43, 23], 8191, 7) [rbranch25, rbranch26, rbranch27] (by decide +kernel)
private noncomputable def rbranch29 : RBranch :=
  stepBranch (8739658795708443525120, 5457799109951277179035, [6143, 751, 127, 73, 71, 43, 23], 6143, 7) [rbranch28] (by decide +kernel)
private noncomputable def rbranch30 : RBranch :=
  stepBranch (11652878394277924700160, 7277361632689388144795, [8191, 751, 127, 73, 71, 43, 23], 8191, 6) [] (by decide +kernel)
private noncomputable def rbranch31 : RBranch :=
  stepBranch (1422470507114004480, 888458263055718245, [751, 127, 73, 71, 43, 23], 751, 6) [rbranch5, rbranch23, rbranch29, rbranch30] (by decide +kernel)
private noncomputable def rbranch32 : RBranch :=
  stepBranch (203587658067942414432666148782735360, 127099554429790616924475716405544685, [131071, 65983, 8191, 1471, 127, 73, 71, 47], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch33 : RBranch :=
  stepBranch (32416624977809568823950352755342704640, 20237737316052278159736269687554726705, [16381, 9343, 6091, 1471, 71, 47, 43], 16381, 7) [] (by decide +kernel)
private noncomputable def rbranch34 : RBranch :=
  stepBranch (4243441380030645534720, 2650389302059129724335, [1523, 1471, 73, 71, 47, 43], 1523, 7) [rbranch33] (by decide +kernel)
private noncomputable def rbranch35 : RBranch :=
  stepBranch (1891583121162240, 1183033639221995, [127, 73, 71, 47, 43, 23], 127, 6) [rbranch31, rbranch32, rbranch34] (by decide +kernel)
private noncomputable def rbranch36 : RBranch :=
  stepBranch (1044153882881556480, 652969362272001445, [367, 191, 73, 71, 47, 43], 367, 7) [] (by decide +kernel)
private noncomputable def rbranch37 : RBranch :=
  stepBranch (511495004290416210902353583818942709760, 319324665119836745980130172169062653635, [524287, 131071, 8191, 1531, 367, 283, 73, 47, 43], 524287, 7) [] (by decide +kernel)
private noncomputable def rbranch38 : RBranch :=
  stepBranch (7443231942167275860299612160, 4646829772704946752074882755, [8191, 1531, 367, 283, 73, 47, 43], 8191, 7) [rbranch37] (by decide +kernel)
private noncomputable def rbranch39 : RBranch :=
  stepBranch (1544477618428968960, 967488636245949785, [367, 283, 73, 47, 43], 367, 6) [rbranch38] (by decide +kernel)
private noncomputable def rbranch40 : RBranch :=
  stepBranch (51232783552506449314143497103605760, 31995735055632136642119772916583415, [6121, 1471, 751, 283, 73, 43], 6121, 7) [] (by decide +kernel)
private noncomputable def rbranch41 : RBranch :=
  stepBranch (19896301076113663975309324922774941742483374080, 12422494458052835499054878254250860731258649435, [12211, 8191, 6121, 6007, 733, 73], 12211, 7) [] (by decide +kernel)
private noncomputable def rbranch42 : RBranch :=
  stepBranch (14777993134080, 9315225505685, [73, 71, 47, 43, 23], 73, 6) [rbranch35, rbranch36, rbranch39, rbranch40, rbranch41] (by decide +kernel)
private noncomputable def rbranch43 : RBranch :=
  stepBranch (2629652330803626755229195530403840, 1641683984347202469751285748085095, [131071, 48991, 191, 137, 127, 73, 47, 43], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch44 : RBranch :=
  stepBranch (80734362815382450715442211494150799360, 50402111297040312215226159306386913505, [262111, 131071, 751, 547, 191, 127, 73, 43], 262111, 6) [] (by decide +kernel)
private noncomputable def rbranch45 : RBranch :=
  stepBranch (6469153474114665209716869955088454738292892996127990743040, 4038660757838593511441609574302724644736293361302357451055, [16777183, 6152191, 388111, 131071, 8191, 547, 73, 43], 16777183, 6) [] (by decide +kernel)
private noncomputable def rbranch46 : RBranch :=
  stepBranch (62675600872192021176728465036290335367495680, 39128078652139718747561194607954309020505935, [524287, 388111, 131071, 8191, 751, 547, 73, 43], 524287, 6) [rbranch45] (by decide +kernel)
private noncomputable def rbranch47 : RBranch :=
  stepBranch (119544221634277384141404085228520079360, 74631029669131065137150443569942243505, [388111, 131071, 8191, 751, 547, 73, 43], 388111, 6) [rbranch46] (by decide +kernel)
private noncomputable def rbranch48 : RBranch :=
  stepBranch (118350603580300027200169216567365309739113916661760, 73885731464344227447887826009640556465562829174465, [1048447, 699007, 524287, 131071, 751, 547, 191, 73], 1048447, 6) [] (by decide +kernel)
private noncomputable def rbranch49 : RBranch :=
  stepBranch (112881710471382488402065926557507200871301120, 70471594142903005538561153791885099070876095, [699007, 524287, 131071, 8191, 751, 547, 191, 73], 699007, 6) [rbranch48] (by decide +kernel)
private noncomputable def rbranch50 : RBranch :=
  stepBranch (126007490758752545193003824994426642833080320, 78665977277743080516600358807291841567704895, [780287, 524287, 131071, 8191, 751, 547, 191, 73, 43], 780287, 7) [] (by decide +kernel)
private noncomputable def rbranch51 : RBranch :=
  stepBranch (126999675725356895942555036214855199075860480, 79285395215494771223601747532865894543843135, [786431, 524287, 131071, 8191, 751, 547, 191, 127, 73, 43], 786431, 7) [] (by decide +kernel)
private noncomputable def rbranch52 : RBranch :=
  stepBranch (44586571166616715551660999716323169162234910516239004431703977031106560, 27835176931444184985267396458802919538686309963331434805133531978314245, [33554167, 2096893, 892351, 524287, 751, 547, 127, 43], 33554167, 6) [] (by decide +kernel)
private noncomputable def rbranch53 : RBranch :=
  stepBranch (151086107463845749794173172184469374994732223037440, 94322383549719867908833744765830328169247884751745, [1048447, 892351, 524287, 131071, 751, 547, 127, 43], 1048447, 6) [rbranch52] (by decide +kernel)
private noncomputable def rbranch54 : RBranch :=
  stepBranch (154761476177649725704411778292705778634588160, 96616999465945398310519510975393009653523655, [958343, 524287, 131071, 8191, 751, 191, 127, 43], 958343, 7) [] (by decide +kernel)
private noncomputable def rbranch55 : RBranch :=
  stepBranch (136271567266362783731664251060776987574989165681894201037076895201251452974461567372449305067520, 85073668641627142242610932918346635537721241337281403614106294834569738718406445771447917373905, [2147477503, 196870111, 33554167, 2096893, 547, 191, 127, 73, 43], 2147477503, 6) [] (by decide +kernel)
private noncomputable def rbranch56 : RBranch :=
  stepBranch (136271957143559506409390260592543666986878204373045933613257200464390598989435177588144461578240, 85073912040041981961265689229231187943543927042644425643838731602767847099928655314801079931345, [2147483647, 196870111, 33554167, 2096893, 1048573, 547, 191, 127, 73, 43], 2147483647, 6) [] (by decide +kernel)
private noncomputable def rbranch57 : RBranch :=
  stepBranch (63456574987414994467697227649643862148224471310640654346559755720380041277704377466880, 39615627415318791464243308032618135202751523929366818430463573910869388380459530137135, [196870111, 33554167, 2096893, 1048573, 547, 191, 127, 73, 43], 196870111, 6) [rbranch55, rbranch56] (by decide +kernel)
private noncomputable def rbranch58 : RBranch :=
  stepBranch (9606172138266179033833671093419691076390039049059595309890269798727680, 5997086191099418341747373007234160843299414550657509212071081681864855, [6152191, 4194271, 2096893, 1048573, 547, 191, 127, 73, 43], 6152191, 6) [rbranch57] (by decide +kernel)
private noncomputable def rbranch59 : RBranch :=
  stepBranch (14409258207399268550750506640129536614585058573589392964835404698091520, 8995629774043471340650646185531286734454282125740818793521821113923735, [9228287, 4194271, 2096893, 1048573, 547, 191, 127, 73, 43], 9228287, 7) [] (by decide +kernel)
private noncomputable def rbranch60 : RBranch :=
  stepBranch (14658686112454116075597053359599155757047915779257385120018973620961280, 9151346418164400857238166363898247999108130109000804244489302921980055, [9388031, 4194271, 2096893, 1048573, 751, 547, 127, 73, 43], 9388031, 7) [] (by decide +kernel)
private noncomputable def rbranch61 : RBranch :=
  stepBranch (17463151147493876066499892756712694063970041027601348198172690869125120, 10902160480908698114254258625793440679895626023347050917546758635638935, [11184127, 4194271, 2096893, 1048573, 751, 547, 191, 73], 11184127, 6) [] (by decide +kernel)
private noncomputable def rbranch62 : RBranch :=
  stepBranch (19644817762701862639650311381791169339557092644410046358899466247864320, 12264164478962373673033185025656154070146878137043649673401717862092085, [12581357, 4194271, 1048573, 751, 547, 191, 127, 73, 43], 12581357, 7) [] (by decide +kernel)
private noncomputable def rbranch63 : RBranch :=
  stepBranch (20990317548461784014009393161520257065720444846214109059294184739962880, 13104153538157227047536755507059572409551963530215819538279225741871255, [13443071, 4194271, 2096893, 1048573, 751, 191, 127, 73, 43], 13443071, 7) [] (by decide +kernel)
private noncomputable def rbranch64 : RBranch :=
  stepBranch (21448114187702324225252436567061226213963696735763700630574363899330560, 13389953783068482348689401090842162723469174805180523404089884835594015, [13736263, 4194271, 2096893, 1048573, 751, 191, 127], 13736263, 6) [] (by decide +kernel)
private noncomputable def rbranch65 : RBranch :=
  stepBranch (26194726721240814099749839135069041095955061541402022297259036303687680, 16353241208757390999410974613370206489348599334775131351735336544584855, [16776191, 4194271, 2096893, 1048573, 751, 547, 191, 73], 16776191, 7) [] (by decide +kernel)
private noncomputable def rbranch66 : RBranch :=
  stepBranch (29447045255876499987503802306879306922644856030271552419673395408404480, 18383648062049949772763823733988889866331728850073915002634194765467455, [18859111, 4194271, 2096893, 1048573, 547, 191, 127], 18859111, 6) [] (by decide +kernel)
private noncomputable def rbranch67 : RBranch :=
  stepBranch (31321489466845318333404641358206008590254726293960115861915541291663360, 19553854587497794440712876741078625463922462750314808271200368274838615, [20059583, 4194271, 2096893, 1048573, 751, 127, 73, 43], 20059583, 7) [] (by decide +kernel)
private noncomputable def rbranch68 : RBranch :=
  stepBranch (41980635096923568028018786323040514131440889692428218118588369479925760, 26208308051103141751132684363479235758114247659940749027388848665995415, [26886143, 4194271, 2096893, 1048573, 751, 191, 127, 73, 43], 26886143, 7) [] (by decide +kernel)
private noncomputable def rbranch69 : RBranch :=
  stepBranch (1561422682885413692198434491872115024431948653270183263118295040, 974788687656059173349360090939010320599509109950830397182252905, [4194271, 2096893, 1048573, 751, 547, 191, 127, 73, 43], 4194271, 6) [rbranch58, rbranch59, rbranch60, rbranch61, rbranch62, rbranch63, rbranch64, rbranch65, rbranch66, rbranch67, rbranch68] (by decide +kernel)
private noncomputable def rbranch70 : RBranch :=
  stepBranch (372275017663473826256006880782198919009532203269168824320, 232409562390236389911228933690505530186177552654759408055, [2096893, 1048573, 131071, 751, 547, 191, 127, 73, 43], 2096893, 6) [rbranch69] (by decide +kernel)
private noncomputable def rbranch71 : RBranch :=
  stepBranch (1655331702716368934751426377731848475045671031444051800128225280, 1033415666025988514802539246245781981133492718982068054378038595, [4194271, 2223007, 1048573, 1048447, 751, 191, 73, 43], 4194271, 6) [] (by decide +kernel)
private noncomputable def rbranch72 : RBranch :=
  stepBranch (169312230447004937282791064719381337179422720, 105700989352530414499265137558909362088738495, [1048447, 524287, 131071, 751, 547, 191, 127, 73, 43], 1048447, 6) [rbranch70, rbranch71] (by decide +kernel)
private noncomputable def rbranch73 : RBranch :=
  stepBranch (161488438574926879809767451241626992640, 100816721639272576009340612886401851585, [524287, 131071, 8191, 751, 547, 191, 127, 73, 43], 524287, 6) [rbranch49, rbranch50, rbranch51, rbranch53, rbranch54, rbranch72] (by decide +kernel)
private noncomputable def rbranch74 : RBranch :=
  stepBranch (308014752530912170047316458209280, 192293002953101213666065748123455, [131071, 8191, 751, 547, 191, 127, 73, 43], 131071, 6) [rbranch44, rbranch47, rbranch73] (by decide +kernel)
private noncomputable def rbranch75 : RBranch :=
  stepBranch (351329327105571693960220335144960, 219334412802965497682308272170815, [149503, 8191, 751, 547, 191, 127, 43], 149503, 6) [] (by decide +kernel)
private noncomputable def rbranch76 : RBranch :=
  stepBranch (524249230290345262081266281349120, 327288791187970569028401473641135, [223087, 8191, 751, 547, 127, 43], 223087, 6) [] (by decide +kernel)
private noncomputable def rbranch77 : RBranch :=
  stepBranch (615954306147632222865617458298880, 384540526104480107844039942522655, [262111, 751, 547, 191, 127, 73, 43], 262111, 6) [] (by decide +kernel)
private noncomputable def rbranch78 : RBranch :=
  stepBranch (2349966068503663406733066240, 1467090378139338325533991105, [8191, 751, 547, 191, 127, 73, 43], 8191, 6) [rbranch74, rbranch75, rbranch76, rbranch77] (by decide +kernel)
private noncomputable def rbranch79 : RBranch :=
  stepBranch (286861092346638599454720, 179110044944370446286655, [751, 547, 191, 127, 73, 43], 751, 6) [rbranch78] (by decide +kernel)
private noncomputable def rbranch80 : RBranch :=
  stepBranch (2381215617286956803099197440, 1486625536303643762624989655, [8191, 761, 547, 191, 73, 47, 43], 8191, 7) [] (by decide +kernel)
private noncomputable def rbranch81 : RBranch :=
  stepBranch (417321855089391792291840, 260675471536880023690165, [1093, 191, 127, 73, 47, 43], 1093, 6) [] (by decide +kernel)
private noncomputable def rbranch82 : RBranch :=
  stepBranch (3476293818096112739941679162216939520, 2170245014042434006903250966235379535, [131071, 16447, 8191, 547, 383, 127, 73, 47], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch83 : RBranch :=
  stepBranch (1612476717217939252492369920, 1006735682340706009583287055, [8191, 547, 383, 257, 127, 73, 47], 8191, 7) [rbranch82] (by decide +kernel)
private noncomputable def rbranch84 : RBranch :=
  stepBranch (10418146905309855128607655691550720, 6504965081572151872394819081968285, [6007, 4111, 1093, 127, 73], 6007, 6) [] (by decide +kernel)
private noncomputable def rbranch85 : RBranch :=
  stepBranch (250786882632475649997493378598518055173242224640, 156565451594693266755461604552965313637829743555, [131071, 16381, 8221, 1093, 751, 127, 73], 131071, 6) [] (by decide +kernel)
private noncomputable def rbranch86 : RBranch :=
  stepBranch (74401446044341816036056355615579548464356117268398080, 46448738761048065997652701931203385838371038597027405, [262111, 131071, 18541, 8221, 1093, 751], 262111, 6) [] (by decide +kernel)
private noncomputable def rbranch87 : RBranch :=
  stepBranch (116795999930743824181398184524943196160, 72920378093979985767832096329017258305, [8221, 8191, 1093, 751, 127, 73], 8221, 6) [rbranch85, rbranch86] (by decide +kernel)
private noncomputable def rbranch88 : RBranch :=
  stepBranch (385469592840795618017280, 241001474087451333485185, [751, 547, 257, 127, 73], 751, 6) [rbranch84, rbranch87] (by decide +kernel)
private noncomputable def rbranch89 : RBranch :=
  stepBranch (935387853414727680, 586668047934749605, [257, 137, 127, 73, 47], 257, 6) [rbranch83, rbranch88] (by decide +kernel)
private noncomputable def rbranch90 : RBranch :=
  stepBranch (74895243320269040033422580946718516167479132160, 46757158848319122693851125925336794728378414905, [131071, 8191, 6121, 5503, 1123, 137, 127, 73], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch91 : RBranch :=
  stepBranch (11875477727322521108673206457861993385017999360, 7413874581696023324328158983397815473750145655, [12241, 9343, 8191, 1123, 137, 127, 43], 12241, 7) [] (by decide +kernel)
private noncomputable def rbranch92 : RBranch :=
  stepBranch (1270920133489139673445334595233518127677440, 793521843272613006992203680123923308760585, [12241, 8191, 1123, 137, 127, 73, 43], 12241, 7) [] (by decide +kernel)
private noncomputable def rbranch93 : RBranch :=
  stepBranch (2070058484847754153985499463680, 1292952834878467902023389884335, [3061, 1123, 137, 127, 73, 43], 3061, 7) [rbranch90, rbranch91, rbranch92] (by decide +kernel)
private noncomputable def rbranch94 : RBranch :=
  stepBranch (17968944823320340029173536315807945619125234960232112633937920, 11217934692174471327436454680557003607226442239425310712178415, [524287, 262111, 131071, 9007, 6121, 1093, 127, 73, 43], 524287, 7) [] (by decide +kernel)
private noncomputable def rbranch95 : RBranch :=
  stepBranch (110745847105371029421866532905742048952320, 69146753609634974179533477581840819207135, [8191, 6121, 1093, 563, 127, 73, 43], 8191, 7) [rbranch94] (by decide +kernel)
private noncomputable def rbranch96 : RBranch :=
  stepBranch (721172228492557598692359536640, 450556396894511292795323389685, [1531, 1093, 563, 127, 73, 43], 1531, 7) [rbranch95] (by decide +kernel)
private noncomputable def rbranch97 : RBranch :=
  stepBranch (1259088364559575298407138882418105731157852160, 786112550607340403452874261668582923726323015, [12241, 8191, 761, 751, 547, 73, 43], 12241, 7) [] (by decide +kernel)
private noncomputable def rbranch98 : RBranch :=
  stepBranch (2050787050697000684708538372587520, 1280880242249511995471108457499265, [3061, 761, 751, 547, 73, 43], 3061, 7) [rbranch97] (by decide +kernel)
private noncomputable def rbranch99 : RBranch :=
  stepBranch (3662147215947516572795224009856131058500884234240, 2286673039840672799236845329295263807890776168035, [6143, 6121, 6007, 5503, 1093, 127, 73], 6143, 7) [] (by decide +kernel)
private noncomputable def rbranch100 : RBranch :=
  stepBranch (1048960801784705668154847776196995198741587828023672900222229667559505920, 654861694213471131124559395820482308070979551862852397664249928554887245, [524287, 131071, 24481, 9343, 8191, 6143, 6007, 1093, 127, 43], 524287, 7) [] (by decide +kernel)
private noncomputable def rbranch101 : RBranch :=
  stepBranch (5450637716759094433927775270483543901024571883520, 3403623272639460457668362728013357414216490567395, [8191, 6143, 6121, 6007, 1093, 127, 73, 43], 8191, 7) [rbranch100] (by decide +kernel)
private noncomputable def rbranch102 : RBranch :=
  stepBranch (14022286701008957897871992918095323992185823585392637761290240, 8754229643005843821470123184290211983885231707899128594365765, [16381, 12553, 12241, 6007, 1093, 127], 16381, 6) [] (by decide +kernel)
private noncomputable def rbranch103 : RBranch :=
  stepBranch (2944305818192281822928006534922240, 1839687391299233391655613067078445, [3061, 1093, 751, 127, 73, 43], 3061, 6) [rbranch99, rbranch101, rbranch102] (by decide +kernel)
private noncomputable def rbranch104 : RBranch :=
  stepBranch (573722184693277198909440, 359157838815151209046015, [751, 547, 383, 127, 73, 43], 751, 6) [rbranch98, rbranch103] (by decide +kernel)
private noncomputable def rbranch105 : RBranch :=
  stepBranch (3625534315560960, 2282755050329765, [137, 127, 73, 47, 43], 137, 5) [rbranch43, rbranch79, rbranch80, rbranch81, rbranch89, rbranch93, rbranch96, rbranch104] (by decide +kernel)
private noncomputable def rbranch106 : RBranch :=
  stepBranch (18126780600587440664280941199360, 11316617154791616371300719903715, [131071, 751, 383, 367, 257, 191, 127, 73], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch107 : RBranch :=
  stepBranch (3547398426234238192387431617003520, 2214909934084286786025314516861915, [4111, 3061, 367, 191, 127, 73, 47], 4111, 7) [] (by decide +kernel)
private noncomputable def rbranch108 : RBranch :=
  stepBranch (529654305650353960978505460147291873607680, 330662387808393043716513832060954608246515, [12241, 8191, 367, 257, 191, 127, 73, 47], 12241, 7) [] (by decide +kernel)
private noncomputable def rbranch109 : RBranch :=
  stepBranch (77827085585475301387044105467764436729195397120, 48587390609467380019459903001987446919449707695, [131071, 13723, 8191, 6121, 367, 257, 191, 127], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch110 : RBranch :=
  stepBranch (43265341092170720550441550412293079040, 27012694045289849172168436570619606915, [8191, 6121, 367, 257, 191, 127, 73, 47], 8191, 7) [rbranch108, rbranch109] (by decide +kernel)
private noncomputable def rbranch111 : RBranch :=
  stepBranch (5281413707540371160942572071813120, 3297850573225472979143991767869565, [6121, 367, 257, 191, 127, 73, 47], 6121, 7) [rbranch110] (by decide +kernel)
private noncomputable def rbranch112 : RBranch :=
  stepBranch (219946045338622528065677787070266447392522036243060490240, 137312249611402345570928740243358736604536724800392532845, [195967, 131071, 11743, 9343, 8221, 8191, 191, 127, 47], 195967, 7) [] (by decide +kernel)
private noncomputable def rbranch113 : RBranch :=
  stepBranch (187758552157250649628866554315313642517037949471677538552462017137030558757987454812160, 117216739832060883763936821427406696992036042257293376889710323354885770543081396204235, [8418271, 1048573, 524221, 131071, 11743, 9343, 1531, 191, 127, 47], 8418271, 7) [] (by decide +kernel)
private noncomputable def rbranch114 : RBranch :=
  stepBranch (77391368828884286057426689399089086143634480463408776368619520, 48315286720985197438746644888364930285193040523208554405682835, [263071, 262111, 131071, 11743, 9343, 1531, 191, 127, 47], 263071, 7) [rbranch113] (by decide +kernel)
private noncomputable def rbranch115 : RBranch :=
  stepBranch (8562903920418391115040882947718468286745149440, 5345886393855659333025270528952459300439311085, [11743, 9343, 8221, 8191, 1531, 191, 127, 47], 11743, 7) [rbranch112, rbranch114] (by decide +kernel)
private noncomputable def rbranch116 : RBranch :=
  stepBranch (36485614565550793876107607132343380642056801980440903680, 22777893262898037184016861889361319792343759947446280645, [131071, 18541, 16381, 11743, 8221, 1531, 191, 47], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch117 : RBranch :=
  stepBranch (1835939404220222925979726475427840, 1146322036531617634347626456925095, [4111, 2251, 733, 191, 127, 73], 4111, 7) [] (by decide +kernel)
private noncomputable def rbranch118 : RBranch :=
  stepBranch (1656584755495334363050978773565440, 1034576457978319402145079988539995, [4111, 1523, 751, 733, 191, 73], 4111, 7) [] (by decide +kernel)
private noncomputable def rbranch119 : RBranch :=
  stepBranch (6492926984468899275555012237188336794875746783888450724281154042593280, 4053540084751613226261145200203095257722303190232479754808844485216045, [131071, 16381, 12241, 9343, 8221, 6007, 1471, 191, 127], 131071, 7) [] (by decide +kernel)
private noncomputable def rbranch120 : RBranch :=
  stepBranch (499741127946094510080, 313259326354530933245, [383, 257, 191, 127, 73, 47, 23], 383, 7) [rbranch119] (by decide +kernel)
private noncomputable def rbranch121 : RBranch :=
  stepBranch (1301409187359621120, 817909468288592515, [257, 191, 127, 73, 47, 23], 257, 6) [rbranch106, rbranch107, rbranch111, rbranch115, rbranch116, rbranch117, rbranch118, rbranch120] (by decide +kernel)
private noncomputable def rbranch122 : RBranch :=
  stepBranch (13868532909991317600538818342941788010582025523490337555307555368017005117440, 8658057034021404892195329538227017319604267139904314063750351139214302693515, [33554167, 1568767, 524287, 524221, 5503, 733, 281, 191, 127, 73], 33554167, 7) [] (by decide +kernel)
private noncomputable def rbranch123 : RBranch :=
  stepBranch (228551235345932788143794975393752014315847680, 142684088134542299306809513792021056440032655, [262111, 131071, 5503, 733, 383, 281, 191, 127, 73], 262111, 7) [rbranch122] (by decide +kernel)
private noncomputable def rbranch124 : RBranch :=
  stepBranch (871960212985032307348747769631882608640, 544365128264522661417527359752246401105, [131071, 8191, 5503, 733, 383, 281, 191, 127, 73], 131071, 7) [rbranch123] (by decide +kernel)
private noncomputable def rbranch125 : RBranch :=
  stepBranch (28009599801026762213694798438038646905526854615040, 17486284905968340707412510759541416222005763141035, [524287, 143743, 131071, 8191, 1531, 367, 191, 127, 73, 43], 524287, 7) [] (by decide +kernel)
private noncomputable def rbranch126 : RBranch :=
  stepBranch (55564840572556333916538480681607287306977280, 34688990687460460620370983375946167184808405, [149503, 131071, 8191, 1531, 1123, 367, 191, 127, 43], 149503, 7) [] (by decide +kernel)
private noncomputable def rbranch127 : RBranch :=
  stepBranch (14820382379965634163176313803231512650808985658127810560, 9252300756901532541697942604411332192933958869189858565, [524287, 388111, 195967, 131071, 8191, 1123, 367, 73, 43], 524287, 7) [] (by decide +kernel)
private noncomputable def rbranch128 : RBranch :=
  stepBranch (72833707976527180844366792742757497317621760, 45469973432302790488433278925734216334825045, [195967, 131071, 8191, 1123, 367, 191, 127, 73, 43], 195967, 7) [rbranch127] (by decide +kernel)
private noncomputable def rbranch129 : RBranch :=
  stepBranch (1082736454461971763683896679243299134957385678844669617195375376808007434240, 675947040469331678895931934837293011866795210418307741289001992310277446035, [67108351, 1048573, 776221, 262111, 1531, 1123, 367, 73, 43], 67108351, 7) [] (by decide +kernel)
private noncomputable def rbranch130 : RBranch :=
  stepBranch (97416868392510473268486022102535378923683840, 60817281513287016271687249243511005310778485, [262111, 131071, 1531, 1123, 367, 191, 127, 73, 43], 262111, 7) [rbranch129] (by decide +kernel)
private noncomputable def rbranch131 : RBranch :=
  stepBranch (371661230285185238632668561922137784320, 232028726429974385934536319511622958635, [131071, 8191, 1531, 1123, 367, 191, 127, 73, 43], 131071, 7) [rbranch125, rbranch126, rbranch128, rbranch130] (by decide +kernel)
private noncomputable def rbranch132 : RBranch :=
  stepBranch (407593321885022483383287885779844464640, 254461362339677031207422344954713238955, [143743, 8191, 1531, 367, 191, 127, 73, 43], 143743, 7) [] (by decide +kernel)
private noncomputable def rbranch133 : RBranch :=
  stepBranch (2835550157815439137517307753922560, 1770252202470221375701233068425685, [8191, 1531, 1123, 367, 191, 127, 73, 43], 8191, 7) [rbranch131, rbranch132] (by decide +kernel)
private noncomputable def rbranch134 : RBranch :=
  stepBranch (37421085155995465617073113833802291314109941022720, 23363428153854369860801449105582335289064185075355, [12241, 11743, 8191, 5503, 281, 191, 127, 73], 12241, 7) [] (by decide +kernel)
private noncomputable def rbranch135 : RBranch :=
  stepBranch (942944790250934276548554915840, 589090190291099599795474587245, [3061, 367, 281, 191, 127, 73, 43], 3061, 7) [rbranch134] (by decide +kernel)
private noncomputable def rbranch136 : RBranch :=
  stepBranch (201012152301294201077760, 125702313420092262851195, [383, 367, 281, 191, 127, 73, 43], 383, 7) [rbranch124, rbranch133, rbranch135] (by decide +kernel)
private noncomputable def rbranch137 : RBranch :=
  stepBranch (1324620015142712064877378159019534964775637571836707518868307160135106560, 826957191204449826850127713765013119387273860423538970534101541622472745, [391711, 262111, 131071, 9343, 5503, 2251, 733, 191, 127], 391711, 7) [] (by decide +kernel)
private noncomputable def rbranch138 : RBranch :=
  stepBranch (98430027444880489049349625949148183725990685829937233920, 61450497095965885242596298517304507778761265529468596695, [12241, 9343, 8191, 5503, 2251, 733, 191, 127], 12241, 7) [rbranch137] (by decide +kernel)
private noncomputable def rbranch139 : RBranch :=
  stepBranch (172568569092683237543498027857335781870631358654327029760, 107740617888153394644008344858392929671827923647460674565, [16381, 12241, 5503, 2251, 733, 191, 127, 73], 16381, 7) [] (by decide +kernel)
private noncomputable def rbranch140 : RBranch :=
  stepBranch (1406390839321785462260851074316369920, 878221448056774750664040969811766135, [3061, 761, 751, 733, 191, 73, 43], 3061, 7) [] (by decide +kernel)
private noncomputable def rbranch141 : RBranch :=
  stepBranch (3370590211582625969779568819033682639219782690923249338499863674880, 2104251073532035250729570431268216230342458027698849280411426543785, [149503, 131071, 24481, 8191, 6007, 1031, 733, 191, 127], 149503, 7) [] (by decide +kernel)
private noncomputable def rbranch142 : RBranch :=
  stepBranch (22545150708894918997348357361901237687418281055511888233758720, 14074975575955233344679173202331834346751958339958725111947095, [131071, 24481, 8191, 6007, 1031, 733, 191, 127, 73], 131071, 7) [rbranch141] (by decide +kernel)
private noncomputable def rbranch143 : RBranch :=
  stepBranch (573910205688461743963852076645677192797266903040, 358339749036168321165391146345280214617902159545, [8191, 6121, 6007, 1031, 733, 191, 127, 73], 8191, 7) [rbranch142] (by decide +kernel)
private noncomputable def rbranch144 : RBranch :=
  stepBranch (347888371691539648978882813560752167308039080692428759367680, 217190704230493755809662193341448961631151998823202870503105, [12241, 8191, 6091, 6007, 5503, 733, 191, 73], 12241, 7) [] (by decide +kernel)
private noncomputable def rbranch145 : RBranch :=
  stepBranch (712809050713809223680, 447339193665808764595, [383, 367, 191, 127, 73, 47, 43], 383, 6) [rbranch138, rbranch139, rbranch140, rbranch143, rbranch144] (by decide +kernel)
private noncomputable def rbranch146 : RBranch :=
  stepBranch (1576938113466974817339632424949617664662007971840, 984502791595318910488621425530767797532249516595, [8221, 8191, 6121, 733, 281, 127, 73], 8221, 7) [] (by decide +kernel)
private noncomputable def rbranch147 : RBranch :=
  stepBranch (23412469995630512573860295396343058268160, 14620269487042340796499946004368423116145, [6121, 4111, 733, 281, 127, 73], 6121, 7) [rbranch146] (by decide +kernel)
private noncomputable def rbranch148 : RBranch :=
  stepBranch (294930376772847631460080728145920, 184155778440001577233313632750165, [5503, 751, 733, 463, 283, 127, 61], 5503, 7) [] (by decide +kernel)
private noncomputable def rbranch149 : RBranch :=
  stepBranch (22651542801350841689183291298898110648397332480, 14141318223397968613322924312999300154267579145, [524287, 16381, 6007, 733, 463, 283, 127, 61, 43], 524287, 7) [] (by decide +kernel)
private noncomputable def rbranch150 : RBranch :=
  stepBranch (43204389193250354174009878728672238632960, 26972475425478733238327336579009779289335, [16381, 6007, 733, 463, 283, 127, 61, 43], 16381, 7) [rbranch149] (by decide +kernel)
private noncomputable def rbranch151 : RBranch :=
  stepBranch (55341283288436419972373537739131867627520, 34549994008474467953105579844781283122405, [20983, 8191, 6007, 733, 463, 283, 127], 20983, 7) [] (by decide +kernel)
private noncomputable def rbranch152 : RBranch :=
  stepBranch (2637308582178632289952989789321953280, 1646570748152050133589361856969036035, [8191, 6007, 733, 463, 283, 127, 61, 43], 8191, 7) [rbranch150, rbranch151] (by decide +kernel)
private noncomputable def rbranch153 : RBranch :=
  stepBranch (72, 55, [11, 5], 11, 2) [rbranch1, rbranch2, rbranch42, rbranch105, rbranch121, rbranch136, rbranch145, rbranch147, rbranch0, rbranch148, rbranch152] (by decide +kernel)
private noncomputable def rbranch154 : RBranch :=
  stepBranch (1, 1, [], 3, 0) [rbranch153] (by decide +kernel)

private theorem mem_of_inv_top {T : Finset ℕ} {num den : ℕ} {ts : List ℕ} {H sp q : ℕ}
    (hI : SharpCheck.Inv T num den ts H sp) (hq : q ∈ ts) : q ∈ T := by
  have hm : q ∈ ts.toFinset := List.mem_toFinset.mpr hq
  rw [hI.2.2.2.1] at hm
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1

theorem forces_four {T : Finset ℕ} (c : BalanceProfile.Data 12 9 (2^66) T) :
    ({5, 11, 19, 31} : Finset ℕ) ⊆ T := by
  have hcut : SharpCheck.CutOK cfg9 T := by
    have hc := BalanceProfile.sharp_cuts c (by decide)
    unfold BalanceProfile.sharpCfg at hc
    rwa [tab_12_9_66_ok] at hc
  obtain ⟨st, hst, hI⟩ := rbranch154.2 T c hcut (SharpCheck.root_inv c)
  simp only [fr2, List.mem_cons, List.not_mem_nil, or_false] at hst
  have h11_19_31 : 11 ∈ T ∧ 19 ∈ T ∧ 31 ∈ T := by
    rcases hst with rfl | rfl
    · exact ⟨mem_of_inv_top hI (by decide), mem_of_inv_top hI (by decide), mem_of_inv_top hI (by decide)⟩
    · exact ⟨mem_of_inv_top hI (by decide), mem_of_inv_top hI (by decide), mem_of_inv_top hI (by decide)⟩
  obtain ⟨h11, h19, h31⟩ := h11_19_31
  have h5 : 5 ∈ T := (c.closed 19 h19 5 (by decide) (by decide) (by decide) (by decide)).1
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

end H4R2H1Cert
end

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R2.H1 := by
  intro T hnot_sub hT hclose huniq hsq hbud hup hlo
  have hw_eq : TernarySupport.weight T = (∏ r ∈ T, ((r : ℚ) + 1)) / (∏ r ∈ T, (r : ℚ)) := by
    unfold TernarySupport.weight
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr0 : (r : ℚ) ≠ 0 := by
      have := (hT r hr).2.1
      exact_mod_cast (show r ≠ 0 by omega)
    field_simp
  have hQ_pos : 0 < (∏ r ∈ T, (r : ℚ)) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hup_q : 4096 * (∏ r ∈ T, ((r : ℚ) + 1)) < 6561 * (∏ r ∈ T, (r : ℚ)) := by
    have h := (Nat.cast_lt (α := ℚ)).mpr hup
    push_cast at h
    norm_num at h ⊢
    exact h
  have hlo66_nat : 6561 * 2 ^ 66 * (∏ r ∈ T, r) < 4096 * (2 ^ 66 + 1) * (∏ r ∈ T, (r + 1)) := by
    have hQ_nat_pos : 0 < ∏ r ∈ T, r := Finset.prod_pos (fun r hr => (hT r hr).1.pos)
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ 96 + 1)
    have hstep1 : (2 ^ 96 + 1) * (6561 * 2 ^ 66 * (∏ r ∈ T, r)) <
        (2 ^ 66 + 1) * (6561 * 2 ^ 96 * (∏ r ∈ T, r)) := by
      have hdiff : (2 ^ 96 + 1) * (6561 * 2 ^ 66) < (2 ^ 66 + 1) * (6561 * 2 ^ 96) := by decide
      simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right hdiff hQ_nat_pos
    have hstep2 : (2 ^ 66 + 1) * (6561 * 2 ^ 96 * (∏ r ∈ T, r)) <
        (2 ^ 66 + 1) * (4096 * (2 ^ 96 + 1) * (∏ r ∈ T, (r + 1))) :=
      Nat.mul_lt_mul_of_pos_left hlo (by positivity)
    calc (2 ^ 96 + 1) * (6561 * 2 ^ 66 * (∏ r ∈ T, r))
        < (2 ^ 66 + 1) * (4096 * (2 ^ 96 + 1) * (∏ r ∈ T, (r + 1))) := hstep1.trans hstep2
      _ = (2 ^ 96 + 1) * (4096 * (2 ^ 66 + 1) * (∏ r ∈ T, (r + 1))) := by ring
  have hlo_q : 6561 * (2 : ℚ) ^ 66 * (∏ r ∈ T, (r : ℚ)) <
      4096 * ((2 : ℚ) ^ 66 + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) := by
    have h := (Nat.cast_lt (α := ℚ)).mpr hlo66_nat
    push_cast at h
    norm_num at h ⊢
    exact h
  have c : BalanceProfile.Data 12 9 (2^66) T := by
    refine ⟨fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩,
      fun r hr => (hT r hr).2.2,
      fun r hr t ht ht2 ht3 hd => ?_,
      huniq,
      by unfold TernarySupport.spent; omega,
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hbud,
      ⟨?_, ?_⟩⟩
    · have ht3' : 3 < t := by have := ht.two_le; omega
      have htT : t ∈ T := hclose t ht ht3' r hr hd
      exact ⟨htT, hsq t htT r hr⟩
    · rw [hw_eq]
      unfold BalanceProfile.target
      push_cast
      norm_num
      have hQ_ne : (∏ r ∈ T, (r : ℚ)) ≠ 0 := hQ_pos.ne'
      field_simp
      linarith
    · rw [hw_eq]
      unfold BalanceProfile.target
      norm_num
      rw [div_lt_div_iff₀ hQ_pos (by norm_num)]
      linarith
  exact hnot_sub (H4R2H1Cert.forces_four c)
