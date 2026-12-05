import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1

/-!
Reduction R1 of R2.H1.R2.H3.R1.H2.R1.H2:
Combines the disjoint balances of U and V into the global seven-threes balance on U ∪ V
with minimum prime > 18 (since 17 is excluded and all primes exceed 14) and spent(U ∪ V) = 6.
Runs a 46,458-node SharpCheck + SevenRows certificate at horizon 2^66 starting at H = 18,
closing 23 ∈ U ∪ V, 47-first, 31->53, and 31->71 completely, leaving only {31, 47} and {31, 61},
and splits by separate closure of U and V into four disjoint component regimes H1..H4.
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
private def excluded : Finset ℕ := {7, 17, 67, 83, 331, 661}

/-- The weight target `W = (9/8)^k`. -/
private def target (k : ℕ) : ℚ := (9/8 : ℚ)^k

/-- Same body as `SparseCard.weight`. -/
private def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (1 + 1/(r:ℚ))

/-- Same body as `SparseCard.tops`: elements of `K` that divide no `r+1` with `r ∈ K`. -/
private def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ r ∈ K, ¬ t ∣ r+1)

/-- Ternary units spent by the shifts of `K`. -/
private def spent (K : Finset ℕ) : ℕ := ∑ r ∈ K, (r+1).factorization 3

private structure Data (k B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ 2*k - 1
  cap : spent (X.filter (· ≤ B)) ≤ 2*k - 2
  window : (B:ℚ) * target k < ((B:ℚ)+1) * weight X ∧ weight X < target k

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
private def envelope (k N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
private def Gap (k : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope k N K

/-- The finite certificate for one `k` (search half). -/
private def Finite (k B : ℕ) : Prop := ∀ X : Finset ℕ, Data k B X → Gap k X → False

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun r _ => by positivity)
    (fun r _ _ => le_add_of_nonneg_right (by positivity))

/-- Every known part stays below the target; with `K ∪ {r}` this bounds the least unseen `r`. -/
theorem Data.weight_lt {k B : ℕ} {X K : Finset ℕ} (c : Data k B X) (hK : K ⊆ X) :
    weight K < target k :=
  (weight_mono hK).trans_lt c.window.2

/-- Primes up to `B` spend at most `2k-2` ternary units (one unit is reserved for `r₀ > B`). -/
theorem Data.spent_le {k B : ℕ} {X K : Finset ℕ} (c : Data k B X) (hK : K ⊆ X)
    (hB : ∀ t ∈ K, t ≤ B) : spent K ≤ 2*k - 2 :=
  (Finset.sum_le_sum_of_subset (fun t ht => Finset.mem_filter.mpr ⟨hK ht, hB t ht⟩)).trans c.cap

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

/-- Same body as `SparseCard.chainWeight`. -/
private def chainWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- An incomplete search configuration consists of known primes K, possible attachment points T,
and a lower bound Y on each unknown parent at an attachment point.
(Verbatim `SparseCard.partial_weight_of_leaf_bound` of the merged proof of
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1`.) -/
theorem partial_weight_of_leaf_bound {P S K T : Finset ℕ} {Y : ℕ → ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hbound : ∀ F ⊆ P \ K, (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S) →
      (∏ p ∈ F, chainWeight p) ≤ C) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) * (∏ t ∈ T, chainWeight (Y t)) * C := by
  classical
  let R := P \ K
  obtain ⟨g,hg⟩ := exists_child S
  have hRP {p} (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hdouble {p} (hp : p ∈ R) (hgp : g p ∈ P) : 2 * g p ≤ p+1 :=
    two_mul_le (hP _ hgp).1 (hP _ hgp).2 (hP _ (hRP hp)).1 (hP _ (hRP hp)).2 (hg p).1
  have hinj {p q} (hp : p ∈ R) (hq : q ∈ R) (hgp : g p ∈ P) (he : g p = g q) : p=q :=
    huniq _ hgp _ (hRP hp) _ (hRP hq) (hg p).1 (he ▸ (hg q).1)
  let L := R.filter (fun p => g p ∉ R)
  have hpath : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, chainWeight p :=
    path_bound g chainWeight R.card R rfl (fun p hp => (hP _ (hRP hp)).1.pos)
      (fun p hp hgp => by have := hdouble hp (hRP hgp); have := (hP _ (hRP hgp)).1.two_le; omega)
      (fun _ hp _ hq hgp he => hinj hp hq (hRP hgp) he)
      (fun _ hp => one_add_le_B (hP _ (hRP hp)).1.two_le)
      (fun _ hp hgp => B_step (hP _ (hRP hgp)).1.two_le (hdouble hp (hRP hgp)))
  let A := L.filter (fun p => g p ∈ K)
  let F := L.filter (fun p => g p ∉ K)
  have hAL {p} (hp : p ∈ A) : p ∈ R ∧ g p ∈ K := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hl).1,hc⟩
  have hopen {p} (hp : p ∈ A) : g p ∈ T ∧ Y (g p) ≤ p :=
    hattach _ (hAL hp).1 _ (hAL hp).2 (hg p).1
  have hweight {p} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
    (show (1:ℚ) ≤ 1+1/(p:ℚ) by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]).trans (one_add_le_B hp)
  have ha : (∏ p ∈ A, chainWeight p) ≤ ∏ t ∈ T, chainWeight (Y t) := calc
    _ ≤ ∏ p ∈ A, chainWeight (Y (g p)) := Finset.prod_le_prod
      (fun p hp => (hweight (hP _ (hRP (hAL hp).1)).1.two_le).trans' zero_le_one)
      (fun p hp => B_anti (hY _ (hopen hp).1) (hopen hp).2)
    _ = ∏ t ∈ A.image g, chainWeight (Y t) := by
      rw [Finset.prod_image (fun p hp q hq he =>
        hinj (hAL hp).1 (hAL hq).1 (hK (hAL hp).2) he)]
    _ ≤ _ := by
      have ht : A.image g ⊆ T := fun t ht => by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht; exact (hopen hp).1
      exact Finset.prod_le_prod_of_subset_of_one_le ht (fun t ht' => zero_le_one.trans (hweight (hY _ (ht ht'))))
        (fun t ht' _ => hweight (hY _ ht'))
  have hFR {p} (hp : p ∈ F) : p ∈ R ∧ g p = 1 := by
    obtain ⟨hl,hgK⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hnr⟩ := Finset.mem_filter.mp hl
    refine ⟨hr, by_contra (fun h => ?_)⟩
    obtain ⟨hpr,h2,hs⟩ := (hg p).2.2.1 h
    exact hnr (Finset.mem_sdiff.mpr ⟨hchild _ (hRP hr) _ hpr h2 hs (hg p).1,hgK⟩)
  have hf := hbound F (fun p hp => (hFR hp).1) (fun p hp => by
    have hpm := hP _ (hRP (hFR hp).1)
    exact ⟨even_iff_two_dvd.mp ((hpm.1.odd_of_ne_two hpm.2).add_one), (hg p).2.1 (hFR hp).2⟩)
  have hf0 : 0 ≤ ∏ p ∈ F, chainWeight p := Finset.prod_nonneg (fun p hp =>
    zero_le_one.trans (hweight (hP _ (hRP (hFR hp).1)).1.two_le))
  have ht0 : 0 ≤ ∏ t ∈ T, chainWeight (Y t) := Finset.prod_nonneg (fun t ht => zero_le_one.trans (hweight (hY _ ht)))
  have hsplit : (∏ p ∈ A, chainWeight p) * (∏ p ∈ F, chainWeight p) = ∏ p ∈ L, chainWeight p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => g p ∈ K) chainWeight
  rw [← hsplit] at hpath
  have h := hpath.trans (mul_le_mul ha hf hf0 ht0)
  have hK0 : 0 ≤ ∏ p ∈ K, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun p hp => by positivity)
  have hfull := mul_le_mul_of_nonneg_right h hK0
  rw [Finset.prod_sdiff hK] at hfull
  calc
    _ ≤ ((∏ t ∈ T, chainWeight (Y t)) * C) *
        (∏ p ∈ K, (1+1/(p:ℚ))) := hfull
    _ = _ := by ring

/-- A ternary leaf: `p+1` is even and `3` is its only odd prime factor. -/
private abbrev IsLeaf (p : ℕ) : Prop :=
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

/-- Leaves above `N` with ternary exponents summing to at most `m`: one doubling chain per
exponent and at most `m+1` exponents. -/
theorem budget_leaf_bound {N m : ℕ} (hN : 4 ≤ N) {F : Finset ℕ}
    (hmin : ∀ p ∈ F, N < p) (hform : ∀ p ∈ F, IsLeaf p)
    (hsum : ∑ p ∈ F, (p+1).factorization 3 ≤ m) :
    ∏ p ∈ F, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(m+1) := by
  classical
  let v : ℕ → ℕ := fun p => (p+1).factorization 3
  let J := F.image v
  have hN' : (4:ℚ) ≤ N := by exact_mod_cast hN
  have hc : (1:ℚ) ≤ ((N:ℚ)+2)/((N:ℚ)-2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfib : ∀ j ∈ J, ∏ p ∈ F.filter (fun p => v p = j), chainWeight p ≤
      ((N:ℚ)+2)/((N:ℚ)-2) := by
    intro j _
    set G := F.filter (fun p => v p = j)
    have hG (p) (hp : p ∈ G) := Finset.mem_filter.mp hp
    have h := tail_bound G.card G (N+1) rfl (by omega)
      (fun p hp => hmin p (hG p hp).1)
      (fun p hp p' hp' hlt => fiber_double (hform p (hG p hp).1) (hform p' (hG p' hp').1)
        ((hG p hp).2.trans (hG p' hp').2.symm) hlt)
    have eq : (((N+1:ℕ):ℚ)+1)/(((N+1:ℕ):ℚ)-3) = ((N:ℚ)+2)/((N:ℚ)-2) := by
      push_cast; ring
    rw [eq] at h
    exact h
  have hJ : J.card ≤ m+1 := by
    have hpos : (J.filter (fun j => j ≠ 0)).card ≤ m := calc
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
      _ ≤ m := hsum
    have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
    have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
    omega
  rw [← Finset.prod_fiberwise_of_maps_to (g := v) (t := J) (fun p hp => Finset.mem_image_of_mem v hp)]
  calc _ ≤ ∏ j ∈ J, ((N:ℚ)+2)/((N:ℚ)-2) := Finset.prod_le_prod
        (fun j _ => Finset.prod_nonneg (fun p hp => by
          have : (N:ℚ) < p := by exact_mod_cast hmin p (Finset.mem_filter.mp hp).1
          exact div_nonneg (by linarith) (by linarith))) hfib
    _ = (((N:ℚ)+2)/((N:ℚ)-2))^J.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hc hJ

end Graham
end TernaryStructure
end

section -- BalanceProfile

/- Finite reduction for a general balance with terminal exponents `s` and `v`.
The seven-threes branch of 45425 uses `(s,v)=(11,7)`. -/

open scoped BigOperators

namespace BalanceProfile

open TernarySupport (weight tops spent excluded)
open TernaryStructure (IsLeaf chainWeight partial_weight_of_leaf_bound budget_leaf_bound)

private def target (s v : ℕ) : ℚ := (3:ℚ)^(v - 1) / 2^s

private structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  cap : spent (X.filter (· ≤ B)) ≤ v - 2
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
private def envelope (v N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
private def Gap (v : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope v N K

/-- The finite certificate for a terminal pair `(s,v)`. -/
private def Finite (s v B : ℕ) : Prop := ∀ X : Finset ℕ, Data s v B X → Gap v X → False

/-- The least unseen prime `r` of `X` (above the known part `K`) has `r+1 = 2^h 3^j ∏ U` with
`h ≥ 1`, `j = v₃(r+1)` and `U` a set of tops of `K`. -/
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
private def excl : Finset ℕ := {7, 17, 67, 83, 331, 661}

private def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

/-- The primes of `K` that divide no shift `r + 1` with `r ∈ K`. -/
private def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

/-- The ternary budget spent by the shifts of `K`. -/
private def spent (K : Finset ℕ) : ℕ := ∑ p ∈ K, (p+1).factorization 3

/-- The search envelope stays above the floor `3^v / (2^s (1 + 2^-bits))`. -/
private def Gap (s v bits : ℕ) (X : Finset ℕ) : Prop :=
  ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N → N < 2^bits → (∀ p ∈ X \ K, N < p) →
    (3:ℚ)^v * 2^bits < 2^s * (2^bits + 1) *
      (weight K * (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))

/-- The least-step interface. -/
private structure Steps (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  upper : 2^s * weight X < 3^(v - 1)
  least : ∀ K ⊆ X, ∀ p ∈ X \ K, (∀ t ∈ K, t < p) → (∀ t ∈ X \ K, p ≤ t) → p < 2^bits →
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 2 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t

/-- What the kernel certificate proves for one `(s, v, bits)`. -/
private def Finite (s v bits : ℕ) : Prop := ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X → False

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
private def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    cond (Nat.beq e 0) (1 % m) (powModAux f b (e / 256) m ^ 256 * b ^ (e % 256) % m)

private def powMod (b e m : Nat) : Nat := powModAux (e + 1) b e m

/-- The six primes that the reduction removes from `T`. -/
private def excl : List Nat := [7, 17, 67, 83, 331, 661]

/-- Fermat test to base `b`, vacuous at `r = b`. Every prime `r` passes it when `b` is prime. -/
private def fermat (b r : Nat) : Bool := Nat.beq r b || Nat.beq (powMod b (r - 1) r) 1

/-- A superset of the admissible primes: above 3, not excluded, Fermat to bases 2, 3, 5, 7. -/
private def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 661 r || !excl.contains r) &&
    fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r

/-- `num/den · ((N+2)/N)^T · ((N+2)/(N-2))^f < 3^v / (2^s (1 + 2^-bits))`, cross-multiplied,
with `4 ≤ N`. -/
private def upperLt (s v bits num den T f N : Nat) : Bool :=
  Nat.ble 4 N &&
    Nat.blt (num * (N + 2) ^ T * (N + 2) ^ f * 2 ^ s * (2 ^ bits + 1))
      (3 ^ v * 2 ^ bits * den * N ^ T * (N - 2) ^ f)

/-- A candidate: the prime, its used tops, its exponent of 3. -/
private abbrev Cand := Nat × List Nat × Nat

/-- Candidates `w - 1` for `w = 2^i * w0` and `D + 1 < w ≤ N + 1`. -/
private def emitW (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc) <|
    emitW D N g e f (2 * w) (cond (keep (w - 1)) ((w - 1, g, e) :: acc) acc)

/-- The largest `w * 2^a ≤ D + 1` (or `w` itself): skips the multiples of `w` below the window
in one kernel-accelerated `Nat.log2`. -/
private def jump (D w : Nat) : Nat := w * 2 ^ Nat.log2 ((D + 1) / w)

/-- Odd parts `m, 3m, 9m, …`, with 3-exponents `e, e+1, …`. At most `f` of them, each with
`2m ≤ N + 1`. -/
private def emitV (D N : Nat) (g : List Nat) : Nat → Nat → Nat → List Cand → List Cand
  | 0, _, _, acc => acc
  | f+1, e, m, acc =>
    cond (Nat.blt (N + 1) (2 * m)) acc
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (jump D (2 * m)) acc))

/-- Nonempty sublists of the tops, with odd part `m` times their product. -/
private def subsets (D N b : Nat) : List Nat → Nat → List Nat → List Cand → List Cand
  | [], _, _, acc => acc
  | t :: rest, m, g, acc =>
    subsets D N b rest m g <|
      cond (Nat.blt (N + 1) (2 * (m * t))) acc
        (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))

/-- All candidates in `(D, N]` that use at most `b` powers of 3, that is `e < b`. -/
private def successors (tops : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b tops 1 [] (emitV D N [] b 0 1 [])

private def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

/-- The first doubling `N = D·2^i` with the envelope below the floor, and `N < 2^bits`. -/
private def findN (s v bits num den T f : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, N =>
    cond (upperLt s v bits num den T f N) (cond (Nat.blt N (2 ^ bits)) (some N) none)
      (findN s v bits num den T f k (2 * N))

/-- Each candidate is either cut by the envelope at `p - 1` or its child closes. -/
private def all (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Bool) (num den sp : Nat)
    (tops : List Nat) : List Cand → Bool
  | [] => true
  | (p, g, e) :: rest =>
    (cut (p - 1) || rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e)) &&
      all cut rec num den sp tops rest

/-- A node `(num, den, tops, H, sp)`. -/
private abbrev State := Nat × Nat × List Nat × Nat × Nat

/-- States refuted separately (each by its own kernel check). Use `[]` for a self-contained run. -/
private abbrev Frontier := List State

private def closed (s v bits : Nat) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Bool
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

/-- The root: `K = ∅` (every prime of `T` exceeds 3), weight 1, no tops, nothing spent. -/
private def root (s v bits : Nat) (fr : Frontier) : Bool := closed s v bits fr 64 1 1 [] 3 0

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

theorem all_mem {cut : ℕ → Bool} {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool} {num den sp : ℕ}
    {ts : List ℕ} : ∀ L : List Cand, all cut rec num den sp ts L = true → ∀ p g e, (p, g, e) ∈ L →
      cut (p - 1) = true ∨ rec (num * (p + 1)) (den * p) (update ts g p) p (sp + e) = true := by
  intro L
  induction L with
  | nil => intro _ p g e h; simp at h
  | cons x rest ih =>
    intro h p g e hm
    obtain ⟨q, g', e'⟩ := x
    simp only [all, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact ih h.2 p g e hm

theorem findN_spec {s v bits num den T f : ℕ} : ∀ k N0 N, findN s v bits num den T f k N0 = some N →
    upperLt s v bits num den T f N = true ∧ N < 2 ^ bits ∧ N0 ≤ N := by
  intro k
  induction k with
  | zero => intro N0 N h; simp [findN] at h
  | succ k ih =>
    intro N0 N h
    rw [findN] at h
    cases hu : upperLt s v bits num den T f N0 <;> rw [hu] at h <;>
      simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases hb : Nat.blt N0 (2 ^ bits) <;> rw [hb] at h <;> simp only [cond_true, cond_false] at h
      · simp at h
      · cases h; exact ⟨hu, blt_iff.mp hb, le_rfl⟩

theorem upperLt_spec {s v bits num den T f N : ℕ} (hden : 0 < den)
    (h : upperLt s v bits num den T f N = true) :
    4 ≤ N ∧ (2 : ℚ) ^ s * (2 ^ bits + 1) *
      ((num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ f) <
      3 ^ v * 2 ^ bits := by
  simp only [upperLt, Bool.and_eq_true] at h
  obtain ⟨h4, h⟩ := h
  have hN := ble_iff.mp h4
  refine ⟨hN, ?_⟩
  have hc : ((num * (N + 2) ^ T * (N + 2) ^ f * 2 ^ s * (2 ^ bits + 1) : ℕ) : ℚ) <
      ((3 ^ v * 2 ^ bits * den * N ^ T * (N - 2) ^ f : ℕ) : ℚ) := by
    exact_mod_cast blt_iff.mp h
  push_cast [Nat.cast_sub (by omega : 2 ≤ N)] at hc
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ f := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    have : (0 : ℚ) < N := by linarith
    positivity
  have e : (2 : ℚ) ^ s * (2 ^ bits + 1) *
      ((num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ f) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) ^ f * 2 ^ s * (2 ^ bits + 1)) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ f) := by
    have : (N : ℚ) - 2 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    rw [div_pow, div_pow]
    field_simp
  rw [e, div_lt_iff₀ hY]
  linarith

end TernaryCheck

namespace TernarySound
open TernaryCheck TernaryData

/-- The known part of a node: all primes of `X` up to `H`. -/
private def Kset (X : Finset ℕ) (H : ℕ) : Finset ℕ := X.filter (· ≤ H)

/-- Node invariant. -/
private def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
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
private structure Support (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u

theorem _root_.TernarySupport.Data.support {k B : ℕ} {X : Finset ℕ} (c : Data k B X) :
    Support X :=
  ⟨c.prime, c.closed, c.unique⟩

/- The largest odd non-3 child. -/

/-- Odd prime factors of `n` other than `3`. -/
private def odd3 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun t => t ≠ 2 ∧ t ≠ 3)

theorem mem_odd3 {n t : ℕ} : t ∈ odd3 n ↔ t.Prime ∧ t ∣ n ∧ n ≠ 0 ∧ t ≠ 2 ∧ t ≠ 3 := by
  simp [odd3, Nat.mem_primeFactors, and_assoc]

/-- The largest odd prime factor `≠ 3` of `p+1`, or `0` if there is none. -/
private def bigChild (p : ℕ) : ℕ := (odd3 (p+1)).sup id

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
private noncomputable def mass (X : Finset ℕ) (r : ℕ) : ℚ :=
  if h : ∃ y ∈ X, bigChild y = r ∧ r < y then
    (1 + r * mass X h.choose) / (r + 1)
  else 1 / (r + 1)
termination_by X.sup id + 1 - r
decreasing_by
  obtain ⟨hy, -, _hlt⟩ := h.choose_spec
  have := Finset.le_sup (f := id) hy
  simp only [id] at this
  omega

theorem mass_root {X : Finset ℕ} {r : ℕ} (h : ¬ ∃ y ∈ X, bigChild y = r ∧ r < y) :
    mass X r = 1 / ((r:ℚ) + 1) := by
  rw [mass, dif_neg h]

/-- Certificate step: if every parent of `r` has mass at most `M ≥ 0`, then
`mass r ≤ (1 + r·M)/(r+1)`. -/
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
private def above (X : Finset ℕ) (n : ℕ) : Finset ℕ := X.filter (fun r => n < r)

/-- Bottoms of the largest-child chains of the unseen part: leaves and first attaching parents. -/
private def bottoms (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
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

theorem bottoms_sub (X : Finset ℕ) (n : ℕ) : bottoms X n ⊆ X :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem mem_bottoms {X : Finset ℕ} {n q : ℕ} (h : q ∈ bottoms X n) :
    q ∈ X ∧ n < q ∧ bigChild q ∉ above X n := by
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp ha
  exact ⟨hx, hn, hb⟩

theorem mass_nonneg (X : Finset ℕ) (r : ℕ) : 0 ≤ mass X r :=
  le_trans (by positivity) (mass_ge X r)

/-- A leaf bottom: `q+1 = 2^a 3^b`. -/
theorem bottom_leaf (c : Support X) {n q : ℕ} (hq : q ∈ bottoms X n) (h0 : bigChild q = 0) :
    q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 := by
  have h := shift_eq c (mem_bottoms hq).1
  rwa [odd3_eq_empty h0, Finset.prod_empty, mul_one] at h

/-- A first attaching parent at the exact prefix `K = X.filter (· ≤ n)`: all odd non-3 prime
factors of `q+1` are open tops of `K` (so they are in the prefix), the largest is `bigChild q`. -/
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
private def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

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
private def scan (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

/-- `path_mass` of `largest_ternary.py` (there `L = 4`, depth `3`): an upper bound for
`P · mass X r` (`mass_le_pathMass`). -/
private def pathMass (P L : ℕ) (keep : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

theorem scan_ge {P L r : ℕ} {keep : ℕ → Bool} {f : ℕ → ℕ} :
    ∀ n acc, acc ≤ scan P L r keep f n acc := by
  intro n
  induction n with
  | zero => intro acc; exact le_max_left _ _
  | succ n ih =>
    intro acc
    unfold scan
    by_cases h1 : cdiv P (r*(L-n)) ≤ acc
    · rw [if_pos h1]
    · rw [if_neg h1]
      refine le_trans ?_ (ih _)
      split
      · exact le_max_left _ _
      · exact le_rfl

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

/-- `refute_additive` for `TernarySupport.Data` (`W = (9/8)^k`). -/
theorem sharp_refute {k B : ℕ} {X : Finset ℕ} (c : Data k B X) (n : ℕ) {M : ℚ}
    (hM : ∑ q ∈ bottoms X n, mass X q ≤ M) (hM1 : M < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * target k * (1 - M)) : False :=
  refute_additive c.support c.window.1 hM hM1 hK

/-- `refute_split` for `TernarySupport.Data` (`W = (9/8)^k`). -/
theorem sharp_refute_split {k B : ℕ} {X : Finset ℕ} (c : Data k B X) (n : ℕ) {MA ML : ℚ}
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ MA) (hA1 : MA < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ ML) (hL1 : ML < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * target k * (1 - MA) * (1 - ML)) :
    False :=
  refute_split c.support c.window.1 hA hA1 hL hL1 hK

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
private def knap (w : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (r, j) :: rest, b =>
    if j ≤ b then max (knap w rest b) (knap w rest (b - j) + w r) else knap w rest b

/-- The table `[best 0, …, best b]` of `largest_ternary.py`, one pass per item. -/
private def knapTable (w : ℕ → ℕ) (b : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

/-- `best[b]` after all items. -/
private def knapBest (w : ℕ → ℕ) (b : ℕ) (items : List (ℕ × ℕ)) : ℕ := (knapTable w b items).getD b 0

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
private def beyond (P B m : ℕ) : ℕ := cdiv (4 * P * (m+1)) (B+2)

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

/-- `attachment_bound(n)` of `largest_ternary.py`: per-top maxima `M t ≥ P · mass` of the attaching
bottom with largest top `t`, plus the leaf term, in scale `P`. -/
theorem node_refute (c : Support X) {v B n P : ℕ} {W : ℚ} (hv : 2 ≤ v)
    (hbudget : spent X ≤ v - 1) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2)
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X) (hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v →
      (q, (q+1).factorization 3) ∈ items)
    {M : ℕ → ℕ} (hM : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → (P:ℚ) * mass X q ≤ M (bigChild q))
    (hlt : knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
      beyond P B (v - 1 - spent (X.filter (· ≤ n))) + ∑ t ∈ tops (X.filter (· ≤ n)), M t < P)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) * P ≤ (B:ℚ) * W *
      ((P:ℚ) - ((knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
        beyond P B (v - 1 - spent (X.filter (· ≤ n))) +
        ∑ t ∈ tops (X.filter (· ≤ n)), M t : ℕ) : ℚ))) : False := by
  classical
  set K := X.filter (· ≤ n)
  set L := knapBest w (v - 2 - spent K) items + beyond P B (v - 1 - spent K)
  set A := ∑ t ∈ tops K, M t
  have hP : 0 < P := by omega
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  have hleaf := leaf_sum_le c hv hbudget hcap hn hw hcov
  have hatt := attach_sum_le c n (f := mass X) (M := fun t => (M t : ℚ) / P)
    (fun t => by positivity)
    (fun q hq h0 => by rw [le_div_iff₀ hP']; linarith [hM q hq h0])
  rw [← Finset.sum_div] at hatt
  have htot : ∑ q ∈ bottoms X n, mass X q ≤ ((L + A : ℕ) : ℚ) / P := by
    rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0)]
    have hl : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ (L : ℚ) / P := by
      rw [le_div_iff₀ hP']; linarith [hleaf]
    have ha : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ (A : ℚ) / P := by
      simpa [A] using hatt
    calc _ ≤ (A : ℚ) / P + (L : ℚ) / P := add_le_add ha hl
      _ = _ := by push_cast; ring
  have hlt' : ((L + A : ℕ) : ℚ) / P < 1 := by
    rw [div_lt_one hP']; exact_mod_cast hlt
  refine refute_additive c hwin htot hlt' ?_
  have e : (B:ℚ) * W * (1 - ((L + A : ℕ) : ℚ) / P) * P = (B:ℚ) * W * ((P:ℚ) - ((L + A : ℕ) : ℚ)) := by
    field_simp
  have h := hK
  rw [← e] at h
  exact le_of_mul_le_mul_right h hP'

/-- `forces_next(n)` of `largest_ternary.py`: each attachment has mass `≤ 2/n`. -/
theorem node_refute_split (c : Support X) {v B n P : ℕ} {W : ℚ} (hv : 2 ≤ v)
    (hbudget : spent X ≤ v - 1) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2)
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X) (hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v →
      (q, (q+1).factorization 3) ∈ items)
    (hT : 2 * (tops (X.filter (· ≤ n))).card < n)
    (hlt : knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
      beyond P B (v - 1 - spent (X.filter (· ≤ n))) < P)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) * n * P ≤
      (B:ℚ) * W * ((n:ℚ) - 2 * (tops (X.filter (· ≤ n))).card) *
        ((P:ℚ) - ((knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
          beyond P B (v - 1 - spent (X.filter (· ≤ n))) : ℕ) : ℚ))) : False := by
  classical
  set K := X.filter (· ≤ n)
  set L := knapBest w (v - 2 - spent K) items + beyond P B (v - 1 - spent K)
  set t := (tops K).card
  have hP : 0 < P := by omega
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  have hn0 : 0 < n := by omega
  have hn' : (0:ℚ) < n := by exact_mod_cast hn0
  have hleaf := leaf_sum_le c hv hbudget hcap hn hw hcov
  have hatt := attach_sum_le c n (f := mass X) (M := fun _ => 2 / (n:ℚ)) (fun _ => by positivity)
    (fun q hq h0 => by
      obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
      have h2 := mass_le_two c q (by have := (c.prime q hqX).2; omega)
      have hq' : (n:ℚ) ≤ (q:ℚ) + 1 := by exact_mod_cast (show n ≤ q + 1 by omega)
      exact h2.trans (div_le_div_of_nonneg_left (by norm_num) hn' hq'))
  rw [Finset.sum_const, nsmul_eq_mul] at hatt
  have hl : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ (L : ℚ) / P := by
    rw [le_div_iff₀ hP']; linarith [hleaf]
  have hA1 : (t:ℚ) * (2 / n) < 1 := by
    rw [mul_div_assoc', div_lt_one hn']; exact_mod_cast (show t * 2 < n by omega)
  have hL1 : (L : ℚ) / P < 1 := by rw [div_lt_one hP']; exact_mod_cast hlt
  refine refute_split c hwin hatt hA1 hl hL1 ?_
  have e : (B:ℚ) * W * (1 - (t:ℚ) * (2 / n)) * (1 - (L:ℚ) / P) * (n * P) =
      (B:ℚ) * W * ((n:ℚ) - 2 * t) * ((P:ℚ) - (L:ℚ)) := by
    field_simp
  have hnP : (0:ℚ) < n * P := mul_pos hn' hP'
  have h : ((B:ℚ)+1) * weight K * (n * P) ≤
      (B:ℚ) * W * (1 - (t:ℚ) * (2 / n)) * (1 - (L:ℚ) / P) * (n * P) := by
    rw [e]
    calc ((B:ℚ)+1) * weight K * (n * P) = ((B:ℚ)+1) * weight K * n * P := by ring
      _ ≤ _ := by simpa [L] using hK
  exact le_of_mul_le_mul_right h hnP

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

theorem attach_cover {s v B D n E q : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      TernaryCheck.successors ts D E (v - 1 - spent (X.filter (· ≤ n))) ∧
      g.max? = some (bigChild q) :=
  attach_cover_of_spent_le c hv hn hD hE le_rfl hnd hts hq h0 hsmall

/-- Generate small leaves with the same enumerator, starting from no tops. -/
private def leafItems (n B b : ℕ) : List (ℕ × ℕ) :=
  (TernaryCheck.successors [] n B b).map (fun cand => (cand.1, cand.2.2))

theorem leaf_cover {s v B n q : ℕ} {X : Finset ℕ} (c : Data s v B X) (hv : 2 ≤ v)
    (hn : n ≤ B) (hq : q ∈ bottoms X n) (h0 : bigChild q = 0) (hsmall : q ≤ B) :
    (q, (q+1).factorization 3) ∈ leafItems n B (v-1-spent (X.filter (· ≤ n))) := by
  let support : Support X := ⟨c.prime, c.closed, c.unique⟩
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  have cost := bottom_cost_le hv c.cap hn hq hsmall
  have shift := bottom_leaf support hq h0
  have hshift : q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ (∅ : Finset ℕ), t := by
    simpa using shift
  have hk := TernaryCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, _⟩ := TernaryCheck.successors_mem (ts := []) (by simp) (by simp) (Finset.empty_subset _)
    (shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift hnq hsmall
    (by omega : (q+1).factorization 3 < v - 1 - spent (X.filter (· ≤ n))) hk
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

/-- Bound the first parent of a particular top by scanning the precomputed candidate list. -/
private def firstMax (w : ℕ → ℕ) (n t free : ℕ) : List TernaryCheck.Cand → ℕ
  | [] => free
  | (q, g, _) :: rest =>
    let later := firstMax w n t free rest
    if n < q ∧ g.max? = some t then max (w q) later else later

theorem free_le_firstMax (w : ℕ → ℕ) (n t free : ℕ) (cs : List TernaryCheck.Cand) :
    free ≤ firstMax w n t free cs := by
  induction cs with
  | nil => exact le_rfl
  | cons a cs ih =>
    rcases a with ⟨q, g, e⟩
    simp only [firstMax]
    split <;> first | exact ih.trans (le_max_right ..) | exact ih

theorem weight_le_firstMax {w : ℕ → ℕ} {n t free q e : ℕ} {g : List ℕ}
    {cs : List TernaryCheck.Cand} (hm : (q, g, e) ∈ cs) (hn : n < q) (ht : g.max? = some t) :
    w q ≤ firstMax w n t free cs := by
  induction cs with
  | nil => simp at hm
  | cons a cs ih =>
    rcases a with ⟨r, h, e'⟩
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      simp [firstMax, hn, ht]
    · simp only [firstMax]
      split <;> first | exact (ih hm).trans (le_max_right ..) | exact ih hm

theorem attachment_bound {s v B D n E P q : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {w : ℕ → ℕ} (hw : ∀ r ∈ X, (P:ℚ) * mass X r ≤ w r)
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
    (P:ℚ) * mass X q ≤ firstMax w n (bigChild q) (cdiv (2*P) (E+2))
      (TernaryCheck.successors ts D E (v - 1 - spent (X.filter (· ≤ n)))) := by
  by_cases hsmall : q ≤ E
  · obtain ⟨g, hm, hg⟩ := attach_cover c hv hn hD hE hnd hts hq h0 hsmall
    exact (hw q (mem_bottoms hq).1).trans (by exact_mod_cast weight_le_firstMax hm (mem_bottoms hq).2.1 hg)
  · let support : Support X := ⟨c.prime, c.closed, c.unique⟩
    exact (mass_le_free (P := P) support (mem_bottoms hq).1 (by omega : E < q)).trans
      (by exact_mod_cast free_le_firstMax ..)

theorem leaf_item_of_mem {s v B n q : ℕ} {X : Finset ℕ} (c : Data s v B X) (hv : 2 ≤ v)
    (hn : n ≤ B) (hx : q ∈ X) (hnq : n < q) (hq : q ≤ B) (h0 : bigChild q = 0) :
    (q, (q+1).factorization 3) ∈ leafItems n B (v-1-spent (X.filter (· ≤ n))) := by
  apply leaf_cover c hv hn _ h0 hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hnq⟩, by simp [h0, above]⟩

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
private def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Parent scan of `path_mass` (same text as `TernaryPaths.scan`). -/
private def scan (P L r : Nat) (keep : Nat → Bool) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

/-- `path_mass` of `largest_ternary.py` (same text as `TernaryPaths.pathMass`). -/
private def pathMass (P L : Nat) (keep : Nat → Bool) : Nat → Nat → Nat
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

/-- The fixed data of one search. -/
private structure Cfg where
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
private def B : Nat := 2 ^ C.bits
private def tnum : Nat := 3 ^ (C.v - 1)
private def tden : Nat := 2 ^ C.s
/-- The floor `3^v·B / (2^s·(B+1))`. -/
private def lnum : Nat := 3 ^ (C.v - 1) * 2 ^ C.bits
private def lden : Nat := 2 ^ C.s * (2 ^ C.bits + 1)
end Cfg

/- ## Leaf tables (the `suffix` lists of `largest_ternary.py`) -/

/-- `bisect_right`: the entry of the first leaf above `n`, else `last`. Entries ascend. -/
private def leafAt : List (Nat × Nat) → Nat → Nat → Nat
  | [], last, _ => last
  | (r, m) :: rest, last, n => cond (Nat.ble r n) (leafAt rest last n) m

/-- Leaves `w - 1`, `w = 2^i·w0 ≤ B + 1`, kept by `keep`, with exponent `j`, ascending. -/
private def leavesW (B j : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f+1, w => cond (Nat.blt (B + 1) w) [] <|
      cond (keep (w - 1)) ((w - 1, j) :: leavesW B j f (2 * w)) (leavesW B j f (2 * w))

/-- Insert by first component (ascending). -/
private def insFst : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insFst x ys)

/-- All leaves `2·3^j·2^i - 1 ≤ B` with `j < f`, ascending. -/
private def leaves (B f : Nat) : List (Nat × Nat) :=
  ((List.range f).map (fun j => leavesW B j (B + 2) (2 * 3 ^ j))).flatten.foldr insFst []

/-- `TernaryPaths.knapTable` (same text): `[best 0, …, best b]`, items processed from the last. -/
private def knapTable (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

/-- `TernaryPaths.knapBest`. -/
private def knapBest (w : Nat → Nat) (b : Nat) (items : List (Nat × Nat)) : Nat := (knapTable w b items).getD b 0

/-- One pass from the largest leaf: the entries `(r_i, beyond + knapBest w b (ℓ.drop i))` and
`knapTable w b ℓ`. This is the `suffix` list of `largest_ternary.py`. -/
private def suffixTab (w : Nat → Nat) (b beyond : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], List.replicate (b+1) 0)
  | (r, j) :: rest =>
    match suffixTab w b beyond rest with
    | (es, t) =>
      let t' := (List.range (b+1)).map (fun i =>
        if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)
      ((r, beyond + t'.getD b 0) :: es, t')

/-- The table for `sp` spent units: `(entries, beyond)`, budget `v - 2 - sp` below `2^bits`,
`⌈4P(v-sp)/(2^bits+2)⌉` above. -/
private def leafTable (v bits P : Nat) (pm : Nat → Nat) (sp : Nat) : List (Nat × Nat) × Nat :=
  let beyond := cdiv (4 * P * (v - 1 - sp + 1)) (2 ^ bits + 2)
  ((suffixTab pm (v - 2 - sp) beyond (leaves (2 ^ bits) (v - 1 - sp))).1, beyond)

/-- Tables for `sp = 0, …, v - 2`. -/
private def leafTables (v bits P : Nat) (pm : Nat → Nat) : List (List (Nat × Nat) × Nat) :=
  (List.range (v - 1)).map (leafTable v bits P pm)

/-- The leaf oracle of a table list. -/
private def leafOf (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  let t := tabs.getD sp ([], 0)
  leafAt t.1 t.2 n

/-- The path-mass oracle of `largest_ternary.py`. -/
private def pmOf (bits : Nat) : Nat → Nat := pathMass (2 ^ (bits + 40)) 4 keep 3

/-- The leaf tables of `largest_ternary.py s v bits`. -/
private def tablesOf (v bits : Nat) : List (List (Nat × Nat) × Nat) :=
  leafTables v bits (2 ^ (bits + 40)) (pmOf bits)

/-- The configuration of `largest_ternary.py s v bits`, from given tables. -/
private def cfgOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) : Cfg :=
  { s, v, bits, P := 2 ^ (bits + 40), pm := pmOf bits, leaf := leafOf tabs }

/- ## The two cuts -/

/-- `(1+2/n)^t ≤ n/(n-2t)` for the tops, the leaf table for leaves. -/
private def forcesNext (C : Cfg) (num den t sp n : Nat) : Bool :=
  Nat.blt (2 * t) n && Nat.blt (C.leaf sp n) C.P &&
    Nat.blt (num * n * C.P * C.lden) (den * C.lnum * (n - 2 * t) * (C.P - C.leaf sp n))

/-- Candidate parents whose largest open child is `t` (`g.max? = some t`), in list order. -/
private def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  cs.filterMap (fun c => cond (c.2.1.max? == some t) (some c.1) none)

/-- Running maximum of `pm` over the candidates above `n`, stopped by the Graham bound. -/
private def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) : List Nat → Nat → Nat
  | [], best => best
  | r :: rs, best =>
    cond (Nat.ble r n) (bestAt P pm n rs best) <|
      cond (Nat.ble (cdiv (2 * P) (r + 1)) best) best (bestAt P pm n rs (max best (pm r)))

/-- `∑_tops best_t`, each starting at the Graham bound of a parent above `PE`. -/
private def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) : List (List Nat) → Nat
  | [] => 0
  | ps :: rest => bestAt P pm n ps (cdiv (2 * P) (PE + 2)) + attachSum P pm PE n rest

/-- `w · P/(P - m) < lower`. -/
private def massCut (C : Cfg) (num den m : Nat) : Bool :=
  Nat.blt m C.P && Nat.blt (num * C.P * C.lden) (den * C.lnum * (C.P - m))

private def attachCut (C : Cfg) (num den sp : Nat) (pars : List (List Nat)) (PE n : Nat) : Bool :=
  massCut C num den (C.leaf sp n + attachSum C.P C.pm PE n pars)

/- ## The search -/

/-- `end`: the first doubling `E ≥ E0` with `forcesNext E`, provided `E < 2^bits`. -/
private def findEnd (C : Cfg) (num den t sp : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, E => cond (Nat.ble C.B E) none <|
      cond (forcesNext C num den t sp E) (some E) (findEnd C num den t sp k (2 * E))

/-- Insertion by prime (candidate primes are distinct). -/
private def insCand : Cand → List Cand → List Cand
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insCand x ys)

private def sortCands (cs : List Cand) : List Cand := cs.foldr insCand []

/-- Continue with `k c` unless the child count `c` is `0` (failure). -/
private def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  match c with
  | 0 => 0
  | c+1 => k (c+1)

/-- The candidate loop: stop at the first prime above `E` or cut at `p - 1`; otherwise recurse
and add the child count. -/
private def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) : List Cand → Nat → Nat
  | [], acc => acc
  | (p, g, e) :: rest, acc =>
    cond (Nat.blt E p || cut (p - 1)) acc <|
      bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun c => loop E cut rec num den sp tops rest (acc + c))

/-- A node `(num, den, tops, H, sp)`: start, end and parent cutoff, sorted candidates and the
parent lists of the tops, then the loop. Split out so that the computed values are arguments. -/
private def body (C : Cfg) (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat)
    (tops : List Nat) (E : Nat) (cs : List Cand) : Nat :=
  loop E (fun n => attachCut C num den sp (tops.map (fun t => parentsOf t cs)) (Nat.min (C.B - 1) (8 * E)) n ||
      forcesNext C num den tops.length sp n) rec num den sp tops cs 1

/-- States refuted separately (each by its own check). -/
private abbrev Frontier := List TernaryCheck.State

private def run (C : Cfg) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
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

private def closed (C : Cfg) (fr : Frontier) (f num den : Nat) (tops : List Nat) (H sp : Nat) : Bool :=
  Nat.blt 0 (run C fr f num den tops H sp)

/-- The root: `K = ∅`, weight 1, no tops, nothing spent; fuel 96. -/
private def rootCount (C : Cfg) (fr : Frontier) : Nat := run C fr 96 1 1 [] 3 0

private def root (C : Cfg) (fr : Frontier) : Bool := closed C fr 96 1 1 [] 3 0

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
private def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧ ts.Nodup ∧
    ts.toFinset = tops (X.filter (· ≤ H)) ∧ sp = spent (X.filter (· ≤ H))

/-- The two cuts are contradictory at every exact prefix `X ∩ [1, n]` with `n < 2^bits`
(`attachCut` with the parent lists of the successors in `(D, E]`, `D ≤ n`, `E < 2^bits`). -/
private structure CutOK (C : Cfg) (X : Finset ℕ) : Prop where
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

/-- No admissible `X` with sound cuts reaches the state `st`. -/
private def Refuted (C : Cfg) (st : TernaryCheck.State) : Prop :=
  ∀ X : Finset ℕ, BalanceProfile.Data C.s C.v C.B X → CutOK C X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- A check of `st` against a refuted frontier refutes `st`; frontiers can be nested. -/
theorem refuted_of_run {C : Cfg} (hv : 2 ≤ C.v) {fr : Frontier}
    (hfr : ∀ st ∈ fr, Refuted C st) {st : TernaryCheck.State}
    (h : run C fr 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Refuted C st :=
  fun X c cut hI => run_sound c hv cut fr (fun st' hs => hfr st' hs X c cut) 96 _ _ _ _ _ h hI

theorem finite_of_refuted {C : Cfg} (hcut : ∀ X, BalanceProfile.Data C.s C.v C.B X → CutOK C X)
    (h : Refuted C (1, 1, [], 3, 0)) : BalanceProfile.Finite C.s C.v C.B :=
  fun X c _ => h X c (hcut X c) (root_inv c)

/-- A self-contained root check proves `Finite`. -/
theorem finite_of_root {C : Cfg} (hv : 2 ≤ C.v)
    (hcut : ∀ X, BalanceProfile.Data C.s C.v C.B X → CutOK C X) (h : rootCount C [] ≠ 0) :
    BalanceProfile.Finite C.s C.v C.B :=
  finite_of_refuted hcut (refuted_of_run hv (fr := []) (by simp) h)

theorem rootCount_ne_of_root {C : Cfg} {fr : Frontier} (h : root C fr = true) :
    rootCount C fr ≠ 0 := by
  unfold root closed at h
  have := Nat.blt_eq.mp h
  unfold rootCount
  omega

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
private def specEntries (w : ℕ → ℕ) (b be : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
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
private abbrev sharpCfg (s v bits : ℕ) : Cfg :=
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
private abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

/- ## `TernaryCheck.keep` -/

/-- `TernaryCheck.powModAux` with the fuel as a `Nat.rec`. -/
private def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

private def powModF (b e m : Nat) : Nat := powModAuxF b m (Nat.succ e) e

private def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

private def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 7) false (sel (Nat.beq r 17) false (sel (Nat.beq r 67) false
    (sel (Nat.beq r 83) false (sel (Nat.beq r 331) false (sel (Nat.beq r 661) false true)))))

private def keepF (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (sel (Nat.blt 661 r) true (notExcl r))
      (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
      false)
    false

/-- `keepF` behind a match on its argument: repeated values share one whnf-cache entry. -/
private def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepF (Nat.succ n)) true false) r

/- ## Arithmetic helpers -/

private def cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b

private def maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a

private def minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

/- ## Chain masses (`SharpCheck.scan`, `pathMass`) -/

private def scanF (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => maxF acc (cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      sel (Nat.ble (cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (sel (keepLit (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

private def pathMassF (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => cdivF (Nat.add P (Nat.mul r (scanF P L r ih L 0))) (Nat.add r 1))
    d

/-- `pathMass P 4 keep 3 r` behind a match on `r` (cached per value). -/
private def pmLit (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF P 4 3 0)
    (fun k _ => Nat.add (pathMassF P 4 3 (Nat.succ k)) 0) r

/- ## Leaf table -/

private def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

private def getTab (tabs : List (List (Nat × Nat) × Nat)) (sp : Nat) : List (Nat × Nat) × Nat :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) × Nat) (fun _ => ([], 0))
    (fun x _ ih k => Nat.rec (motive := fun _ => List (Nat × Nat) × Nat) x (fun k' _ => ih k') k)
    tabs sp

private def leafF (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  (fun t => leafAtF t.1 t.2 n) (getTab tabs sp)

/- ## Candidates (`TernaryCheck.successors`, `SharpCheck.sortCands`) -/

private def emitW (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt (Nat.add N 1) w) acc
        (sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (sel (keepLit (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

private def jump (D w : Nat) : Nat := Nat.mul w (Nat.pow 2 (Nat.log2 (Nat.div (Nat.add D 1) w)))

private def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)))
    f

private def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

private def insCand (x : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

private def sortCands (cs : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [] (fun x _ ih => insCand x ih) cs

/- ## Attachment and forcing cuts -/

/-- `l.foldl max a`. -/
private def foldMax (a : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun x _ ih acc => ih (maxF acc x)) l a

/-- `g.max? == some t`. -/
private def isMax (t : Nat) (g : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a as _ => Nat.beq (foldMax a as) t) g

private def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => sel (isMax t c.2.1) (c.1 :: ih) ih) cs

private def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) (rs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun best => best)
    (fun r _ ih best =>
      sel (Nat.ble r n) (ih best)
        (sel (Nat.ble (cdivF (Nat.mul 2 P) (Nat.add r 1)) best) best (ih (maxF best (pm r)))))
    rs

/-- `attachSum P pm PE n (tops.map (parentsOf · cs))`. -/
private def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) (cs : List Cand) (tops : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun t _ ih => Nat.add (bestAt P pm n (parentsOf t cs) (cdivF (Nat.mul 2 P) (Nat.add PE 2))) ih)
    tops

/-- The constants of one search: `P`, `B`, `tnum`, `tden`, `lnum`, `lden`. -/
private structure K where
  P : Nat
  B : Nat
  tnum : Nat
  tden : Nat
  lnum : Nat
  lden : Nat
  v : Nat

private def forcesNext (k : K) (leaf : Nat → Nat → Nat) (num den t sp n : Nat) : Bool :=
  sel (Nat.blt (Nat.mul 2 t) n)
    (sel (Nat.blt (leaf sp n) k.P)
      (Nat.blt (Nat.mul (Nat.mul (Nat.mul num n) k.P) k.lden)
        (Nat.mul (Nat.mul (Nat.mul den k.lnum) (Nat.sub n (Nat.mul 2 t))) (Nat.sub k.P (leaf sp n))))
      false)
    false

private def massCut (k : K) (num den m : Nat) : Bool :=
  sel (Nat.blt m k.P)
    (Nat.blt (Nat.mul (Nat.mul num k.P) k.lden) (Nat.mul (Nat.mul den k.lnum) (Nat.sub k.P m)))
    false

private def findEnd (k : K) (leaf : Nat → Nat → Nat) (num den t sp f : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun _ ih E => sel (Nat.ble k.B E) none
      (sel (forcesNext k leaf num den t sp E) (some E) (ih (Nat.mul 2 E))))
    f

/- ## The search -/

private def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

private def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

private def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: List.rec (motive := fun _ => List Nat) [] (fun t _ ih => sel (memNat g t) ih (t :: ih)) tops

private def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => sel (Nat.beq x y) (ih ys) false) b)
    a b

private def eqState (a b : State) : Bool :=
  sel (Nat.beq a.1 b.1)
    (sel (Nat.beq a.2.1 b.2.1)
      (sel (Nat.beq a.2.2.2.1 b.2.2.2.1)
        (sel (Nat.beq a.2.2.2.2 b.2.2.2.2) (eqList a.2.2.1 b.2.2.1) false) false) false) false

private def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (eqState x st) true ih) fr

/-- `SharpCheck.bind0`. -/
private def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c' _ => k (Nat.succ c')) c

/-- `SharpCheck.loop`, the cut supplied as a function of the candidate prime. -/
private def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) (cs : List Cand) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      sel (sel (Nat.blt E c.1) true (cut (Nat.sub c.1 1))) acc
        (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1) (update tops c.2.1 c.1) c.1
            (Nat.add sp c.2.2))
          (fun n => ih (Nat.add acc n))))
    cs

/-- `SharpCheck.body`. -/
private def body (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat) (tops : List Nat) (E : Nat)
    (cs : List Cand) : Nat :=
  (fun PE t => loop E
      (fun n => sel (massCut k num den (Nat.add (leaf sp n) (attachSum k.P pm PE n cs tops))) true
        (forcesNext k leaf num den t sp n))
      rec num den sp tops cs 1)
    (minF (Nat.sub k.B 1) (Nat.mul 8 E)) (lenL tops)

/-- One node of `SharpCheck.run`. -/
private def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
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

private def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

/-- The constants of `largest_ternary.py s v bits`. -/
private def kOf (s v bits : Nat) : K :=
  { P := Nat.pow 2 (Nat.add bits 40), B := Nat.pow 2 bits, tnum := Nat.pow 3 (Nat.sub v 1),
    tden := Nat.pow 2 s, lnum := Nat.mul (Nat.pow 3 (Nat.sub v 1)) (Nat.pow 2 bits),
    lden := Nat.mul (Nat.pow 2 s) (Nat.add (Nat.pow 2 bits) 1), v := v }

/-- The fast search of `largest_ternary.py s v bits` with leaf table `tabs`, fuel 96. -/
private def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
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

theorem div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mod_eq' (a b : ℕ) : Nat.mod a b = a % b := rfl

/- ## `keep` -/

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

theorem cdivF_eq (a b : ℕ) : cdivF a b = SharpCheck.cdiv a b := rfl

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
private def Match (k : K) (C : SharpCheck.Cfg) : Prop :=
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
private def fullRow (f w : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih w => sel (Nat.blt (Nat.pow 2 66) w) []
      (sel (keepLit (Nat.sub w 1)) (Nat.sub w 1 :: ih (Nat.mul 2 w)) (ih (Nat.mul 2 w))))
    f w

private def emitRow (D N : Nat) (g : List Nat) (e : Nat) (qs : List Nat) : List Cand → List Cand :=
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
private inductive Tree where
  | z
  | t (key : Nat) (values : List Nat) (left right : Tree)
private def rows93 : Tree :=
  (Tree.t 93 [743, 1487, 11903, 95231, 3047423, 24379391, 48758783, 1560281087, 12482248703, 51127290691583] (Tree.t 31 [61, 991, 3967, 63487, 253951, 260046847, 266287972351, 1065151889407, 4260607557631, 4362862139015167] (Tree.t 9 [71, 1151, 73727, 294911, 18874367, 79164837199871] (Tree.t 3 [5, 11, 23, 47, 191, 383, 6143, 786431, 51539607551, 824633720831, 26388279066623, 108086391056891903, 55340232221128654847] (Tree.t 1 [31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951] Tree.z Tree.z) Tree.z) (Tree.t 23 [367, 1471, 94207, 1618481116086271] Tree.z Tree.z)) (Tree.t 69 [137, 1103, 2207, 8831, 35327, 141311, 565247, 9043967, 36175871, 578813951, 37044092927, 9483287789567, 38843546786070527] (Tree.t 53 [211, 3391, 13567, 233096465088511, 59672695062659071] Tree.z Tree.z) (Tree.t 71 [283, 1163263] Tree.z Tree.z))) (Tree.t 211 [421, 1728511, 1769996287, 28999619182591, 1855975627685887] (Tree.t 137 [547, 35913727, 37658273251327] (Tree.t 127 [4261412863] (Tree.t 107 [109567, 438271, 28049407, 1795162111, 28722593791, 117647744172031] Tree.z Tree.z) Tree.z) (Tree.t 191 [] Tree.z Tree.z)) (Tree.t 317 [20287, 1329594367, 21784074125311, 1394180744019967] (Tree.t 283 [579583, 10196149556366802943] Tree.z Tree.z) (Tree.t 381 [761, 1523, 48767, 195071, 780287, 49938431, 799014911, 51136954367, 214483932253519871] Tree.z Tree.z))))
private def rows1143 : Tree :=
  (Tree.t 1143 [18287, 4681727, 599261183, 2454573809663, 321725898380279807] (Tree.t 761 [3191865343, 817117528063, 209182087184383] (Tree.t 733 [384303103] (Tree.t 573 [4583, 36671, 9388031, 2461016260607, 19688130084863, 40321290413801471, 2580562586483294207] (Tree.t 421 [53887, 862207, 3448831, 55181311, 220725247, 3703155162349567] Tree.z Tree.z) Tree.z) (Tree.t 751 [6007, 6152191, 1574961151, 1612760219647, 412866616229887] Tree.z Tree.z)) (Tree.t 991 [7927, 2029567, 139470850960130047] (Tree.t 849 [1697, 6791, 55640063, 1780482047, 29871531903418367] Tree.z Tree.z) (Tree.t 1093 [2347199627263] Tree.z Tree.z))) (Tree.t 1523 [6091, 24952831, 25551699967] (Tree.t 1263 [5051, 10103, 80831, 5173247, 5297405951, 86792699117567, 11109465487048703, 2844023164684468223, 45504370634951491583] (Tree.t 1151 [4603, 1178623] (Tree.t 1149 [2297, 36767, 9638510591, 38554042367, 4934917423103, 41397087774789599231] Tree.z Tree.z) Tree.z) (Tree.t 1471 [12050431] Tree.z Tree.z)) (Tree.t 1697 [434431, 27803647, 113883742207] (Tree.t 1531 [3061, 48991, 195967, 3135487, 3210739711, 51371835391, 55160088236033835007] Tree.z Tree.z) (Tree.t 2283 [36527, 292223, 584447, 9575596031, 9805410336767] Tree.z Tree.z))))
private def rows5921 : Tree :=
  (Tree.t 5921 [] (Tree.t 3967 [7933, 126943, 2031103, 519962623] (Tree.t 3391 [6781, 27127, 1736191, 111116287, 1777860607, 113783078911, 455132315647, 7282117050367, 29128468201471] (Tree.t 3061 [6121, 26293789786111] (Tree.t 2971 [23767, 95071, 380287, 97353727, 398760869887, 1595043479551, 6533298092244991, 26133192368979967] Tree.z Tree.z) Tree.z) (Tree.t 3937 [7873, 32251903] Tree.z Tree.z)) (Tree.t 4603 [] (Tree.t 4583 [73327, 293311, 18771967, 4805623807, 20156247160389631] Tree.z Tree.z) (Tree.t 5091 [10181, 651647, 5213183, 11463912851471597567] Tree.z Tree.z))) (Tree.t 6791 [28483518463] (Tree.t 6143 [24571, 1572607, 25161727, 100646911, 1688574982356991, 27017199717711871] (Tree.t 6121 [12241, 783487, 12535807, 3209166847, 52578989637631, 210315958550527, 841263834202111] (Tree.t 6091 [194911, 12474367, 3193438207, 51095011327, 3270080724991, 53577002598268927] Tree.z Tree.z) Tree.z) (Tree.t 6781 [216991, 55549951] Tree.z Tree.z)) (Tree.t 7927 [16624123903, 265985982463, 278906517548171263] (Tree.t 7873 [62983, 16123903] Tree.z Tree.z) (Tree.t 7933 [63463, 1015423] Tree.z Tree.z))))
private def rows16381 : Tree :=
  (Tree.t 16381 [33548287, 144088799796789247, 2305420796748627967] (Tree.t 12241 [24481, 97927, 391711, 1566847, 100278271, 1604452351, 6417809407, 1682390229450751] (Tree.t 11873 [47491, 189967, 12449742847, 50994146705407] (Tree.t 9187 [293983, 78915729096703] (Tree.t 8773 [70183] Tree.z Tree.z) Tree.z) (Tree.t 11901 [23801, 24373247, 99832823807, 13399334791334068223] Tree.z Tree.z)) (Tree.t 13567 [455232978943] (Tree.t 13561 [1735807, 7109869567, 28439478271, 1820126609407, 119283817474162687] Tree.z Tree.z) (Tree.t 13749 [219983, 3519743, 7208435711, 14416871423, 59051505352703, 15117185370292223, 1934999727397404671] Tree.z Tree.z))) (Tree.t 23767 [47533, 49843011583, 3266511607169023] (Tree.t 18429 [36857, 2358911, 9662103551, 19324207103] (Tree.t 18371 [73483, 1175743, 300990463, 4815847423, 77053558783, 5049782028468223, 80796512455491583] Tree.z Tree.z) (Tree.t 20287 [649183] Tree.z Tree.z)) (Tree.t 24257 [388111, 99356671, 416732086796287] (Tree.t 23799 [190391, 761567, 194961407] Tree.z Tree.z) (Tree.t 24481 [12534271, 200548351, 802193407] Tree.z Tree.z))))
private def rows36857 : Tree :=
  (Tree.t 36857 [589711, 37741567, 150966271, 9661841407, 9893725601791, 39574902407167, 2532793754058751, 2593580804156162047] (Tree.t 35941 [71881, 4600447, 294428671, 1177714687, 4710858751, 301494960127, 1234923356684287] (Tree.t 27253 [] (Tree.t 27127 [233019155677183] (Tree.t 24573 [196583, 1610416127, 412266528767, 1688643701833727, 108073196917358591, 55333476821687599103] Tree.z Tree.z) Tree.z) (Tree.t 35311 [70621, 282487, 1129951] Tree.z Tree.z)) (Tree.t 36671 [146683, 600817663, 153809321983, 39375186427903] (Tree.t 36067 [18466303, 295460863, 75637981183, 309813170929663, 4957010734874623] Tree.z Tree.z) (Tree.t 36767 [] Tree.z Tree.z))) (Tree.t 48991 [25083391, 102741573631, 26933087078187007] (Tree.t 48641 [213925380346609663, 54764897368732073983] (Tree.t 47237 [755791, 12092671, 48370687, 773931007, 53184133899525029887] (Tree.t 40259 [644143, 675433938943] Tree.z Tree.z) Tree.z) (Tree.t 48767 [3121087, 3272697970687, 53619883551752191] Tree.z Tree.z)) (Tree.t 52607 [215478271, 14807554099817480191] (Tree.t 49143 [393143, 412241362943, 824482725887, 3377081245237247] Tree.z Tree.z) (Tree.t 53887 [107773] Tree.z Tree.z))))
private def rows73483 : Tree :=
  (Tree.t 73483 [587863, 2407890943] (Tree.t 71881 [36803071, 2411926126591, 40465405601877327871] (Tree.t 63487 [] (Tree.t 63463 [] (Tree.t 62983 [] Tree.z Tree.z) Tree.z) (Tree.t 71207 [291663871, 4666621951, 4778620878847, 305831736246271, 1252686791664730111] Tree.z Tree.z)) (Tree.t 73153 [] (Tree.t 72771 [582167, 4657343, 37258751, 596140031, 38152962047, 2500392520777727, 40006280332443647, 40966431060422295551] Tree.z Tree.z) (Tree.t 73327 [] Tree.z Tree.z))) (Tree.t 81381 [2604191, 5208383, 41667071, 666673151, 10666770431, 2730693230591, 43691091689471, 22369838945009663, 715834846240309247] (Tree.t 73727 [18874111, 1236933804031] (Tree.t 73713 [4717631, 9435263, 150964223, 301928447, 2415427583, 309174730751, 5065518788640767] Tree.z Tree.z) (Tree.t 80411 [21079261183] Tree.z Tree.z)) (Tree.t 95071 [760567, 48676351, 12461146111, 816653671596031] (Tree.t 94207 [] Tree.z Tree.z) (Tree.t 97927 [50138623, 205367803903, 841186524790783, 3445500005543051263] Tree.z Tree.z))))
private def rows162159 : Tree :=
  (Tree.t 162159 [1297271, 170036035583, 1360288284671, 356591412097056767, 5705462593552908287] (Tree.t 145351 [290701, 1162807, 74419711, 297678847, 304823140351, 312138895720447] (Tree.t 126943 [16248703, 259979263, 4159668223] (Tree.t 108389 [27747583, 113654104063, 29095450640383] (Tree.t 107823 [862583, 28265152511] Tree.z Tree.z) Tree.z) (Tree.t 131071 [4194271, 67108351, 68718952447, 1099503239167, 4611650834055299071, 73786413344884785151] Tree.z Tree.z)) (Tree.t 146683 [1173463, 18775423, 4806508543, 76904136703, 5039989503033343] (Tree.t 145923 [2334767, 37356287, 626734512734207, 160444035259957247] Tree.z Tree.z) (Tree.t 161661 [646643, 1293287, 331081727, 42378461183, 5424443031551, 355496298515791871] Tree.z Tree.z))) (Tree.t 190391 [49909858303] (Tree.t 189967 [1556209663] (Tree.t 188949 [3023183, 386967551, 12382961663, 24765923327, 26592207687250870271] (Tree.t 188393 [790177513471] Tree.z Tree.z) Tree.z) (Tree.t 190389 [380777, 389916671, 399274672127, 1597098688511, 6388394754047, 102214316064767, 817714528518143, 6541716228145151, 3349358708810317823] Tree.z Tree.z)) (Tree.t 190461 [12189503, 195032063, 49928208383] (Tree.t 190433 [761731, 3120054271, 53602124239940354047] Tree.z Tree.z) (Tree.t 194911 [24948607, 6540127895551, 26788363860180991] Tree.z Tree.z))))
private def rows253921 : Tree :=
  (Tree.t 253921 [2130043731967, 136322798845951] (Tree.t 216211 [1729687, 27675007] (Tree.t 215519 [225988050943] (Tree.t 196583 [3145327, 805203967, 3298115452927, 13509080895193087, 216145294323089407] (Tree.t 195967 [] Tree.z Tree.z) Tree.z) (Tree.t 215643 [862571, 27602303, 55204607, 904472297471, 1808944594943, 14471556759551, 30349054201407995903] Tree.z Tree.z)) (Tree.t 219133 [448784383, 7529352547794943, 1927514252235505663] (Tree.t 216991 [433981, 6943711, 444397567, 1820252438527, 477168255245484031] Tree.z Tree.z) (Tree.t 219459 [1797808127, 460238880767, 7363822092287, 29455288369151, 15081107645005823] Tree.z Tree.z))) (Tree.t 291719 [74680063] (Tree.t 262111 [524221, 549686607871, 562879086460927] (Tree.t 253951 [507901, 8126431, 32505727, 33285865471, 8521181560831, 34084726243327, 2181422479572991, 8725689918291967] Tree.z Tree.z) (Tree.t 290701 [9302431, 37209727, 2381422591, 152411045887, 156068910989311, 9988410303315967] Tree.z Tree.z)) (Tree.t 293983 [2351863, 602077183] (Tree.t 293311 [150175231, 615117750271, 157470144069631] Tree.z Tree.z) (Tree.t 294141 [9412511, 602400767, 2409603071, 2467433545727] Tree.z Tree.z))))
private def rows393213 : Tree :=
  (Tree.t 393213 [402650111, 103078428671, 206156857343, 422209243840511, 432342265692684287] (Tree.t 380829 [48746111, 418725913694306303] (Tree.t 380287 [] (Tree.t 325167 [5202671, 21310144511, 5586326522953727] (Tree.t 324127 [165953023, 679743586303, 44547675672018943] Tree.z Tree.z) Tree.z) (Tree.t 380777 [1523107, 24369727, 6388377976831] Tree.z Tree.z)) (Tree.t 391711 [783421, 802224127, 51342344191, 52574560452607, 53836349903470591] (Tree.t 388111 [776221, 3104887, 198712831, 794851327, 12717621247, 208365506527231] Tree.z Tree.z) (Tree.t 393143 [105533520478207, 6754145310605311] Tree.z Tree.z))) (Tree.t 507811 [16249951, 266239213567, 272628954693631] (Tree.t 438727 [3768636233744383] (Tree.t 434431 [233233367171071] (Tree.t 433981 [3471847, 222198271, 3555172351, 14220689407] Tree.z Tree.z) Tree.z) (Tree.t 503809 [16121887, 17726203317702361087] Tree.z Tree.z)) (Tree.t 524221 [274842779647, 70359751589887] (Tree.t 507901 [266286399487] Tree.z Tree.z) (Tree.t 524287 [1048573, 16777183, 281474439839743] Tree.z Tree.z))))
private def rows751967 : Tree :=
  (Tree.t 751967 [12031471, 192503551, 3080056831, 788494548991, 3153978195967, 201854604541951] (Tree.t 649183 [21272428543, 1394109877059583] (Tree.t 587863 [4702903] (Tree.t 582167 [38152896511, 10241590172919529471] (Tree.t 582041 [2441256894463] Tree.z Tree.z) Tree.z) (Tree.t 644143 [] Tree.z Tree.z)) (Tree.t 650051 [43624184152063] (Tree.t 649951 [85190377471, 89328585248079871] Tree.z Tree.z) (Tree.t 651647 [2606587, 699700638384127] Tree.z Tree.z))) (Tree.t 761853 [3047411, 12189647, 97517183, 798860771327, 13088534877437951] (Tree.t 760567 [1521133, 24338143, 99689037823, 6533220782833663] (Tree.t 755791 [24185311, 96741247, 1623048813805567, 1662001985336901631] Tree.z Tree.z) (Tree.t 761567 [48740287] Tree.z Tree.z)) (Tree.t 780161 [3120643, 49930303, 837691495153663, 214449022759337983] (Tree.t 776221 [99356287, 397425151, 104182619045887, 6667687618936831, 106683001902989311, 6827712121791315967] Tree.z Tree.z) (Tree.t 780287 [199753471, 204547555327, 3351307146493951, 3431738518009806847] Tree.z Tree.z))))
private def rows1048447 : Tree :=
  (Tree.t 1048447 [2096893, 8588877823, 137422045183] (Tree.t 862207 [1724413, 113011195903] (Tree.t 786333 [100650623, 25766559743, 3298119647231, 864582276803985407, 3458329107215941631] (Tree.t 786271 [1610283007, 103058112511, 26382876803071] (Tree.t 783487 [6730102083682303] Tree.z Tree.z) Tree.z) (Tree.t 786431 [] Tree.z Tree.z)) (Tree.t 1015423 [8123383] (Tree.t 1007491 [128958847, 2112861765631, 2163570448007167, 8861984555037360127] Tree.z Tree.z) (Tree.t 1040257 [136348565503] Tree.z Tree.z))) (Tree.t 1173313 [150184063] (Tree.t 1163263 [148897663] (Tree.t 1162807 [2325613, 2438583025663] (Tree.t 1048573 [2147477503, 8796067856383] Tree.z Tree.z) Tree.z) (Tree.t 1164333 [18629327] Tree.z Tree.z)) (Tree.t 1179639 [19791058305023] (Tree.t 1173463 [] Tree.z Tree.z) (Tree.t 1296989 [20751823] Tree.z Tree.z))))
private def rows1572663 : Tree :=
  (Tree.t 1572663 [1649056677887, 6596226711551, 105539627384831] (Tree.t 1564481 [6561908916223] (Tree.t 1523703 [12189623, 24379247, 195033983, 1560271871, 6241087487, 6390873587711] (Tree.t 1515203 [1588805500927, 26655733071057256447] (Tree.t 1303293 [5213171, 20852687, 83410751, 166821503, 333643007, 85412610047, 174925025378303, 5731943231596265471] Tree.z Tree.z) Tree.z) (Tree.t 1554607 [3109213] Tree.z Tree.z)) (Tree.t 1568767 [50200543, 205621428223] (Tree.t 1566847 [] Tree.z Tree.z) (Tree.t 1572607 [12882796543] Tree.z Tree.z))) (Tree.t 1729687 [3459373, 14169595903] (Tree.t 1724413 [] (Tree.t 1572861 [3145721, 805304831, 3221219327, 824632147967, 52776457469951, 3377693278076927] Tree.z Tree.z) (Tree.t 1728511 [55312351, 226559393791, 906237575167, 3801035886477443071] Tree.z Tree.z)) (Tree.t 1738469 [27815503, 7466667500109823] (Tree.t 1736191 [222232447] Tree.z Tree.z) (Tree.t 1738749 [13909991, 27819983, 445119743, 56975327231, 933483761369087, 3733935045476351] Tree.z Tree.z))))
private def rows2352769 : Tree :=
  (Tree.t 2352769 [4705537, 4818470911, 19273883647, 5052532955021311, 323362109121363967, 5173793745941823487] (Tree.t 2245039 [71841247, 4597839871] (Tree.t 2080387 [66572383, 17042530303, 4574819393548058623] (Tree.t 2031103 [16248823] (Tree.t 1755289 [56169247, 57517309951, 942363606253567, 3859921331214614527] Tree.z Tree.z) Tree.z) (Tree.t 2096893 [] Tree.z Tree.z)) (Tree.t 2325613 [4762855423, 79907454225219583] (Tree.t 2318053 [] Tree.z Tree.z) (Tree.t 2328663 [37258607, 596137727] Tree.z Tree.z))) (Tree.t 3014633 [12058531, 3086984191] (Tree.t 2576449 [5276567551, 5532882097405951] (Tree.t 2359293 [9437171, 18874343, 301989503, 2415916031, 38654656511] (Tree.t 2358813 [37741007, 150964031, 77293584383, 316594521636863, 2532756173094911] Tree.z Tree.z) Tree.z) (Tree.t 2606587 [83410783, 5466409140223] Tree.z Tree.z)) (Tree.t 3038339 [] (Tree.t 3022473 [6490711344021503, 3323244208139010047, 53171907330224160767] Tree.z Tree.z) (Tree.t 3039457 [97262623, 398387707903] Tree.z Tree.z))))
private def rows3145341 : Tree :=
  (Tree.t 3145341 [6290681, 402603647, 824532271103, 6596258168831, 432292375352573951, 6916678005641183231] (Tree.t 3121087 [] (Tree.t 3120643 [] (Tree.t 3120517 [6241033, 6862089452345360383] (Tree.t 3104887 [6209773] Tree.z Tree.z) Tree.z) (Tree.t 3120771 [24966167, 6391339007, 25565356031, 51130712063] Tree.z Tree.z)) (Tree.t 3137153 [200777791, 3212444671, 51399114751, 3289543344127, 52632693506047, 55189379225797787647] (Tree.t 3128771 [] Tree.z Tree.z) (Tree.t 3145327 [1610407423] Tree.z Tree.z))) (Tree.t 3459373 [] (Tree.t 3145721 [201326143, 3377692204335103] (Tree.t 3145719 [6291437, 6442432511, 25769730047] Tree.z Tree.z) (Tree.t 3448831 [452045176831, 1851577044303871, 118500930835447807] Tree.z Tree.z)) (Tree.t 4063201 [8126401, 558442093186383871] (Tree.t 3471847 [111099103] Tree.z Tree.z) (Tree.t 4194271 [33554167, 137437872127] Tree.z Tree.z))))
private def rows4717631 : Tree :=
  (Tree.t 4717631 [] (Tree.t 4693061 [1230257782783] (Tree.t 4657217 [18628867, 312540542271487] (Tree.t 4636663 [593492863] (Tree.t 4635823 [622209630470143] Tree.z Tree.z) Tree.z) (Tree.t 4657343 [18629371, 298069951, 19076476927, 1220894523391, 312548997988351] Tree.z Tree.z)) (Tree.t 4705537 [150577183, 2526265940639743] (Tree.t 4693443 [18773771, 1201521407, 307589480447, 1230357921791, 4921431687167, 5039546047660031] Tree.z Tree.z) (Tree.t 4706301 [602406527, 38554017791, 154216071167, 616864284671, 646829084164227071] Tree.z Tree.z))) (Tree.t 6209773 [203481841663] (Tree.t 5192777 [5317403647, 21269614591, 21780085342207] (Tree.t 5181257 [] (Tree.t 4718583 [37748663, 75497327, 2473896443903] Tree.z Tree.z) Tree.z) (Tree.t 5213171 [1366601498623, 22927768528338550783] Tree.z Tree.z)) (Tree.t 6241033 [] (Tree.t 6233351 [6382951423, 1634035564543] Tree.z Tree.z) (Tree.t 6267367 [200555743] Tree.z Tree.z))))
private def rows8123383 : Tree :=
  (Tree.t 8123383 [71454032523023089663] (Tree.t 6864731 [] (Tree.t 6291437 [402651967, 6442431487, 1649262460927] (Tree.t 6290681 [422160455696383] (Tree.t 6290679 [12581357, 3220827647, 12883310591, 105540080369663, 13509130287316991] Tree.z Tree.z) Tree.z) (Tree.t 6735117 [215523743] Tree.z Tree.z)) (Tree.t 8059801 [] (Tree.t 6953593 [] Tree.z Tree.z) (Tree.t 8062849 [64502791, 4128178687, 1056813744127, 17730392457004187647] Tree.z Tree.z))) (Tree.t 9115017 [597361754111, 2389447016447] (Tree.t 8126401 [16252801, 68169192439807] (Tree.t 8125441 [] Tree.z Tree.z) (Tree.t 8126431 [16252861, 65011447, 260045791, 266286891007, 1065147564031, 4260590256127, 272677776392191, 1090711105568767, 4362844422275071, 17451377689100287] Tree.z Tree.z)) (Tree.t 9306041 [37224163] (Tree.t 9290431 [1189175167, 1217715372031] Tree.z Tree.z) (Tree.t 9314497 [18628993, 5000682499211263, 1280174719798083583, 20482795516769337343] Tree.z Tree.z))))
private def rows12436729 : Tree :=
  (Tree.t 12436729 [407526735871, 104326844383231] (Tree.t 9412511 [37650043, 2467433283583] (Tree.t 9410693 [9636549631, 9867826823167, 646697898683138047] (Tree.t 9388031 [] (Tree.t 9361551 [1198278527, 306759303167, 1256486105776127, 2573283544629510143, 5146567089259020287, 41172536714072162303] Tree.z Tree.z) Tree.z) (Tree.t 9411459 [18822917, 301166687, 19274668031, 78949040259071, 40421908612644863] Tree.z Tree.z)) (Tree.t 12058601 [] (Tree.t 9435263 [603856831, 2415427327, 38646837247, 618349395967, 158297445367807, 10131036503539711] Tree.z Tree.z) (Tree.t 12121433 [] Tree.z Tree.z))) (Tree.t 12582813 [1610600063, 3221200127, 3298508931071, 1688836572708863, 27021385163341823, 216171081306734591, 432342162613469183] (Tree.t 12484543 [] (Tree.t 12465941 [836575139201023] (Tree.t 12451969 [99615751, 102006530047, 1632104480767, 104454686769151, 1711385588025786367] Tree.z Tree.z) Tree.z) (Tree.t 12581357 [13192508997631] Tree.z Tree.z)) (Tree.t 13729271 [878673343] (Tree.t 13467361 [1723822207, 110324621311, 441298485247, 7060775763967, 1807558595575807, 115683750116851711] Tree.z Tree.z) (Tree.t 13765403 [225532362751, 15135220659522633727] Tree.z Tree.z))))
private def rows16250851 : Tree :=
  (Tree.t 16250851 [2130031542271] (Tree.t 16121761 [8254341631, 35452127359451267071] (Tree.t 14079183 [56316731, 225266927, 14417083391, 922693337087, 7381546696703, 60469630539399167, 483757044315193343] (Tree.t 13909991 [890239423] (Tree.t 13909989 [27819977, 222559823, 56975314943, 1911774330967031807] Tree.z Tree.z) Tree.z) (Tree.t 14110471 [28898244607] Tree.z Tree.z)) (Tree.t 16248703 [2079833983, 2180863999606783] (Tree.t 16123903 [] Tree.z Tree.z) (Tree.t 16248823 [] Tree.z Tree.z))) (Tree.t 16777183 [] (Tree.t 16252897 [32505793] (Tree.t 16252861 [] (Tree.t 16252801 [2130287132671] Tree.z Tree.z) Tree.z) (Tree.t 16646017 [33292033, 8522760703] Tree.z Tree.z)) (Tree.t 18628741 [37257481, 9537915391, 38151661567, 2441706340351, 10241258670163755007] (Tree.t 17960029 [35920057, 143680231] Tree.z Tree.z) (Tree.t 18629319 [298069103, 76305690623, 610445524991, 160024631703502847] Tree.z Tree.z))))
private def rows25100287 : Tree :=
  (Tree.t 25100287 [50200573] (Tree.t 24179403 [96717611, 386870447, 101415766720511] (Tree.t 18814727 [308260487167, 1262634955440127] (Tree.t 18771967 [600702943, 9611247103, 161249968693182463] (Tree.t 18726977 [74907907, 78546634539007, 80431753767944191] Tree.z Tree.z) Tree.z) (Tree.t 20702299 [43415867752447, 2778615536156671] Tree.z Tree.z)) (Tree.t 24370149 [49910065151, 817726507450367, 52334496476823551, 13397631098066829311] (Tree.t 24306329 [25487033237503] Tree.z Tree.z) (Tree.t 25034561 [6562659958783] Tree.z Tree.z))) (Tree.t 27675007 [55350013, 226713657343, 928619140481023] (Tree.t 27530423 [110121691, 112764612607, 29560566607511551] (Tree.t 27458797 [] (Tree.t 25161727 [55331222822850658303] Tree.z Tree.z) Tree.z) (Tree.t 27655981 [906231185407, 59390766966898687] Tree.z Tree.z)) (Tree.t 27747583 [] (Tree.t 27747301 [14547576946687, 232761231147007] Tree.z Tree.z) (Tree.t 27803647 [14926969321816063, 61140866342158598143] Tree.z Tree.z))))
private def rows35913727 : Tree :=
  (Tree.t 35913727 [19281035367809023] (Tree.t 33288097 [] (Tree.t 32505727 [] (Tree.t 32501857 [65003713, 279188825748537343] (Tree.t 32251777 [264206557183, 1082190058225663, 17315040931610623, 70922407655877115903] Tree.z Tree.z) Tree.z) (Tree.t 32505763 [17042381471743, 4362849656766463] Tree.z Tree.z)) (Tree.t 33548287 [4610841456058302463] (Tree.t 33292033 [279273814360063] Tree.z Tree.z) (Tree.t 33554167 [1073733343] Tree.z Tree.z))) (Tree.t 36803071 [1264543890698928127] (Tree.t 36356939 [2498429823802671103] (Tree.t 35920057 [] Tree.z Tree.z) (Tree.t 36364299 [72728597, 4654630271, 1191585349631, 76261462376447] Tree.z Tree.z)) (Tree.t 37250497 [] (Tree.t 37093093 [] Tree.z Tree.z) (Tree.t 37258561 [] Tree.z Tree.z))))
private def rows50200193 : Tree :=
  (Tree.t 50200193 [200800771, 12851249407] (Tree.t 48732419 [12475499263, 13081509116248063, 53581861340152070143] (Tree.t 41549507 [10636673791, 170186780671, 713815094919692287] (Tree.t 41164129 [21076034047] (Tree.t 37539353 [150157411, 600629647, 39362864611327] Tree.z Tree.z) Tree.z) (Tree.t 48504641 [3104297023, 12715200610303, 203443209764863, 3255091356237823] Tree.z Tree.z)) (Tree.t 49938431 [] (Tree.t 49938051 [3196035263, 209455367061503] Tree.z Tree.z) (Tree.t 50063201 [13123767762943] Tree.z Tree.z))) (Tree.t 55172737 [] (Tree.t 50317313 [] (Tree.t 50200573 [] (Tree.t 50200543 [] Tree.z Tree.z) Tree.z) (Tree.t 50331549 [100663097, 3298528395263, 844423269187583, 1688846538375167, 6917515421184688127] Tree.z Tree.z)) (Tree.t 55181311 [113011324927, 462894386905087] (Tree.t 55180891 [28930678980607, 115722715922431] Tree.z Tree.z) (Tree.t 55350271 [442802167, 1813717680127, 7254870720511, 29715950471217151] Tree.z Tree.z))))
private def rows73607041 : Tree :=
  (Tree.t 73607041 [9647822077951] (Tree.t 66576067 [2130434143] (Tree.t 65003683 [520029463, 545290415243263] (Tree.t 64979203 [2129238523903, 139541775902572543] (Tree.t 64503427 [129006853, 528412073983] Tree.z Tree.z) Tree.z) (Tree.t 65011447 [2080366303, 33285860863, 558444077461274623] Tree.z Tree.z)) (Tree.t 67108351 [536866807, 2199006445567] (Tree.t 66584449 [558550841556991] Tree.z Tree.z) (Tree.t 71841247 [588523495423] Tree.z Tree.z))) (Tree.t 75300861 [602406887, 38554040831] (Tree.t 74907907 [] (Tree.t 74177413 [] Tree.z Tree.z) (Tree.t 75103683 [300414731] Tree.z Tree.z)) (Tree.t 97009091 [25430351151103] (Tree.t 82976321 [331905283, 1425522340149592063] Tree.z Tree.z) (Tree.t 97263233 [389052931, 6224846911, 24899387647, 1593560809471, 26735513909646589951] Tree.z Tree.z))))
private def rows100388513 : Tree :=
  (Tree.t 100388513 [401554051, 1644765396991] (Tree.t 99864291 [798914327, 6391314623, 209430597599231] (Tree.t 99745031 [418360982503423] (Tree.t 99615751 [796926007, 208909371441151, 835637485764607, 54764338267069349887] (Tree.t 99356671 [12717653887, 3333856660815871] Tree.z Tree.z) Tree.z) (Tree.t 99856417 [857760090621476863] Tree.z Tree.z)) (Tree.t 100126211 [400504843, 102529240063, 6719356276834303, 107509700429348863] (Tree.t 99876737 [] Tree.z Tree.z) (Tree.t 100138817 [410168594431, 6562697510911, 420012640698367] Tree.z Tree.z))) (Tree.t 100663097 [25769752831, 412316045311, 6917515352465211391] (Tree.t 100650623 [1610409967, 6441639871, 26384956915711, 27018195881689087] (Tree.t 100646911 [12882804607, 216137595594211327] (Tree.t 100628483 [1648697065471, 26379153047551, 105516612190207, 6753063180173311] Tree.z Tree.z) Tree.z) (Tree.t 100662501 [201325001, 805300007, 3298508832767, 26388070662143, 211104565297151, 216171074864283647] Tree.z Tree.z)) (Tree.t 110700353 [113357161471, 116077733347327] (Tree.t 109835413 [878683303] Tree.z Tree.z) (Tree.t 128958721 [257917441, 4126679071, 1056429842431, 4327136634601471] Tree.z Tree.z))))
private def rows149034817 : Tree :=
  (Tree.t 149034817 [] (Tree.t 143680231 [287360461] (Tree.t 133152769 [4260888607, 272696870911, 1116966383255551, 4467865533022207] (Tree.t 130022401 [4160716831, 16642867327, 272676738301951, 69805245005299711] (Tree.t 129950473 [1039603783, 17441657238585343, 71441028049245569023] Tree.z Tree.z) Tree.z) (Tree.t 133168771 [272729643007] Tree.z Tree.z)) (Tree.t 148373221 [] (Tree.t 148354543 [] Tree.z Tree.z) (Tree.t 148646513 [9975498624991231] Tree.z Tree.z))) (Tree.t 150601719 [1204813751, 2409627503, 1233729282047, 4934917128191] (Tree.t 150208321 [307626641407, 80642478285258751] (Tree.t 150177761 [] Tree.z Tree.z) (Tree.t 150601629 [1204813031, 38554017023, 1293658142558650367] Tree.z Tree.z)) (Tree.t 166387073 [665548291, 10904343216127, 174469491458047, 11434032592194633727] (Tree.t 166385759 [2662172143] Tree.z Tree.z) (Tree.t 193945793 [775783171, 13015481845809151] Tree.z Tree.z))))
private def rows200776643 : Tree :=
  (Tree.t 200776643 [3289524518911, 13797265847770677247] (Tree.t 199721089 [6391074847, 428897772788252671] (Tree.t 198712831 [397425661] (Tree.t 198689087 [] (Tree.t 194921743 [418591255732158463] Tree.z Tree.z) Tree.z) (Tree.t 199233409 [] Tree.z Tree.z)) (Tree.t 200253377 [839923540164607] (Tree.t 199753347 [799013387, 26182070697983] Tree.z Tree.z) (Tree.t 200277443 [3204439087] Tree.z Tree.z))) (Tree.t 201325053 [805300211, 824627417087, 1688836950196223, 864684518500466687, 3458738074001866751] (Tree.t 201261061 [26379689787391, 105518759149567, 108051209369157631] (Tree.t 200801921 [3289938673663, 52639018778623] (Tree.t 200800771 [6425624671, 102809994751, 1644959916031, 26951023264268287] Tree.z Tree.z) Tree.z) (Tree.t 201325001 [805300003, 55339794890378706943] Tree.z Tree.z)) (Tree.t 219670543 [1842730074374143] (Tree.t 219670249 [] Tree.z Tree.z) (Tree.t 220724827 [7406296198283263] Tree.z Tree.z))))
private def rows285119953 : Tree :=
  (Tree.t 285119953 [9796646988576456703] (Tree.t 257917441 [132053729791, 8451438706687, 33805754826751, 2215493948326019071, 35447903173216305151] (Tree.t 222559973 [14585690390527] (Tree.t 222514693 [] (Tree.t 222427487 [58308031152127, 932928498434047] Tree.z Tree.z) Tree.z) (Tree.t 222921703 [1783373623, 7659531391629000703] Tree.z Tree.z)) (Tree.t 260046847 [139611587911614463] (Tree.t 260045791 [8321465311, 133143444991, 532573779967, 34084721917951, 2181422202748927] Tree.z Tree.z) (Tree.t 266305411 [532610821, 34905182830591, 139620731322367] Tree.z Tree.z))) (Tree.t 297292643 [77933482606591, 4987742886821887] (Tree.t 296710501 [593421001, 2548723796349550591] (Tree.t 287364709 [2298917671, 2354091696127, 9416366784511, 150661868552191, 617111013589778431] Tree.z Tree.z) (Tree.t 296746159 [9723778138111] Tree.z Tree.z)) (Tree.t 300367937 [19684913119231] (Tree.t 299634497 [4909211598847, 314189542326271] Tree.z Tree.z) (Tree.t 301141793 [1293394152393801727] Tree.z Tree.z))))
private def rows443961061 : Tree :=
  (Tree.t 443961061 [3636929011711, 232763456749567, 59587444927889407] (Tree.t 399506313 [3196050503, 6392101007, 409094464511, 6863466195522158591] (Tree.t 397425151 [3179401207, 12717604831, 813926709247, 3413856052305723391] (Tree.t 388907009 [6222512143] (Tree.t 385869053 [1543476211, 395129910271, 26516719410775851007] Tree.z Tree.z) Tree.z) (Tree.t 397425661 [3255711014911] Tree.z Tree.z)) (Tree.t 401555201 [25699532863, 411192525823, 6579080413183] (Tree.t 400506563 [6408105007, 25632420031, 1640474882047, 107510161869897727] Tree.z Tree.z) (Tree.t 401603459 [26319484289023, 6737787977990143, 1724873722365476863] Tree.z Tree.z))) (Tree.t 532672417 [] (Tree.t 520092673 [4160741383, 17042396708863] (Tree.t 519825433 [66537655423, 4360611785867263] (Tree.t 444802367 [116602271694847] Tree.z Tree.z) Tree.z) (Tree.t 532610821 [17043546271, 4363147845631, 69810365530111] Tree.z Tree.z)) (Tree.t 588856201 [75373593727, 5058236250683604991] (Tree.t 536866807 [70368206127103] Tree.z Tree.z) (Tree.t 593420719 [4747365751, 1215325632511] Tree.z Tree.z))))
private def rows861907997 : Tree :=
  (Tree.t 861907997 [13790527951, 3701866659275866111] (Tree.t 794851327 [406963879423] (Tree.t 600702943 [] (Tree.t 600698393 [2402793571, 2519511672553471] (Tree.t 596018747 [610323196927, 159992564135493631] Tree.z Tree.z) Tree.z) (Tree.t 777806851 [6222454807, 1631179193188351] Tree.z Tree.z)) (Tree.t 803102977 [105264313401343, 26947664230744063] (Tree.t 801105761 [820332299263, 13762892176528769023] Tree.z Tree.z) (Tree.t 803110019 [] Tree.z Tree.z))) (Tree.t 1031669641 [2063339281, 8253357127, 132053714047, 8861974736742121471] (Tree.t 889603037 [932816394125311] (Tree.t 885602633 [906857096191, 232155416625151, 15214537383945961471, 60858149535783845887] Tree.z Tree.z) (Tree.t 889715039 [3644272799743, 3821296995264364543, 61140751924229832703] Tree.z Tree.z)) (Tree.t 1073602561 [2147205121, 2251507758006271, 576385986049605631, 9222175776793690111] (Tree.t 1039786243 [] Tree.z Tree.z) (Tree.t 1073733343 [35184094183423] Tree.z Tree.z))))
private def rows1779428381 : Tree :=
  (Tree.t 1779428381 [7117713523, 29154154594303] (Tree.t 1559349373 [] (Tree.t 1539421991 [98523007423] (Tree.t 1201254713 [307521206527, 19681357217791] (Tree.t 1186985983 [151934205823] Tree.z Tree.z) Tree.z) (Tree.t 1551566153 [] Tree.z Tree.z)) (Tree.t 1610283007 [] (Tree.t 1606405793 [411239883007, 1684438560800767, 27597841380159782911] Tree.z Tree.z) (Tree.t 1775841929 [] Tree.z Tree.z))) (Tree.t 2147483647 [] (Tree.t 2147074051 [4294148101, 72043850243244031] (Tree.t 2130702241 [4468406466117631, 4575648221304455167] (Tree.t 2079326563 [68135372816383] Tree.z Tree.z) Tree.z) (Tree.t 2147477503 [70368542818303] Tree.z Tree.z)) (Tree.t 2384039809 [76289273887] (Tree.t 2378343059 [2493873451433983] Tree.z Tree.z) (Tree.t 2409112837 [19735452360703, 5052275804340223] Tree.z Tree.z))))
private def rows4261412863 : Tree :=
  (Tree.t 4261412863 [] (Tree.t 4158645193 [] (Tree.t 3204441953 [3281348559871, 210006307831807] (Tree.t 3187736449 [] (Tree.t 3179389247 [12717556987, 213365200579985407, 853460802319941631] Tree.z Tree.z) Tree.z) (Tree.t 3220545541 [103057457311] Tree.z Tree.z)) (Tree.t 4260632449 [2287409628591423487, 9149638514365693951] (Tree.t 4159168771 [33273350167, 532373602687, 558234182812172287] Tree.z Tree.z) (Tree.t 4261379209 [8522758417, 8727304620031, 571952635578417151, 9151242169254674431, 36604968677018697727] Tree.z Tree.z))) (Tree.t 4747364353 [] (Tree.t 4597831939 [9416359811071, 2410588111634431, 38569409786150911] (Tree.t 4294434817 [] Tree.z Tree.z) (Tree.t 4653683609 [] Tree.z Tree.z)) (Tree.t 4794154817 [306825908287, 80432570902249471] (Tree.t 4747942789 [] Tree.z Tree.z) (Tree.t 4805032601 [307522086463, 78725654134783] Tree.z Tree.z))))
private def rows6442450941 : Tree :=
  (Tree.t 6442450941 [206158430111, 3298534881791, 844424929738751] (Tree.t 6425661089 [] (Tree.t 6375472771 [213925367562371071] (Tree.t 6375468961 [12750937921] (Tree.t 4805623807 [2579999635993001983] Tree.z Tree.z) Tree.z) (Tree.t 6408845897 [6562658198527, 6720161995292671] Tree.z Tree.z)) (Tree.t 6441656321 [] (Tree.t 6440345761 [206091064351, 13189828118527, 52759312474111] Tree.z Tree.z) (Tree.t 6442432509 [3298525444607, 1729377308302639103] Tree.z Tree.z))) (Tree.t 8522760577 [] (Tree.t 8318158873 [] (Tree.t 8317330051 [] (Tree.t 6860730887 [439086776767, 449624859410431] Tree.z Tree.z) Tree.z) (Tree.t 8318329609 [] Tree.z Tree.z)) (Tree.t 8588861443 [] (Tree.t 8588345347 [] Tree.z Tree.z) (Tree.t 8588877823 [] Tree.z Tree.z))))
private def rows25764487183 : Tree :=
  (Tree.t 25764487183 [] (Tree.t 12851245961 [] (Tree.t 12849770497 [6898668005715083263] (Tree.t 12817695041 [] (Tree.t 9588309443 [2513517790625791, 2573842217600811007] Tree.z Tree.z) Tree.z) (Tree.t 12851118337 [431211976362819583] Tree.z Tree.z)) (Tree.t 12882255877 [1688503042310143] (Tree.t 12880634191 [422072621170687, 27012647754924031, 432202364078784511, 6915237825260552191] Tree.z Tree.z) (Tree.t 25702498433 [102809993731, 411239974927] Tree.z Tree.z))) (Tree.t 137437511683 [1099500093463] (Tree.t 51404767489 [102809534977, 105276963817471, 107803610949091327, 431214443796365311] (Tree.t 34355273761 [] Tree.z Tree.z) (Tree.t 136364134561 [69818436895231, 17873519845179391] Tree.z Tree.z)) (Tree.t 410169376577 [] (Tree.t 272730423169 [9151314438555435007] Tree.z Tree.z) (Tree.t 822486236801 [55196117007350104063] Tree.z Tree.z))))
private def table : Tree :=
  (Tree.t 9314661 [1220891246591, 312548159127551, 160024657473306623] (Tree.t 294911 [20752516714179067903] (Tree.t 24571 [786271, 206116487167, 844253131440127, 13832243305515057151] (Tree.t 2297 [9187] (Tree.t 383 [1531, 98047, 1568767, 25100287, 105278238359551, 26951229020045311, 1724878657282899967] rows93 rows1143) (Tree.t 8191 [16381, 262111, 1048447, 1125762467889151, 18012199486226431] rows5921 rows16381)) (Tree.t 98047 [55195554083099377663] (Tree.t 54053 [216211, 55350271, 226714714111, 14509741703167, 928623469002751, 59431902016176127, 3803641729035272191] rows36857 rows73483) (Tree.t 195071 [12484543, 818187075583] rows162159 rows253921))) (Tree.t 1746123 [27937967, 447007487, 1788029951] (Tree.t 783421 [6267367, 410738229247, 26287246671871] (Tree.t 579583 [4636663, 1186985983, 77790313447423] rows393213 rows751967) (Tree.t 1297081 [2594161, 43522816212991] rows1048447 rows1572663)) (Tree.t 4600447 [147214303] (Tree.t 3046269 [51107913007103, 418676023354195967] rows2352769 rows3145341) (Tree.t 6273923 [100382767, 25697988607, 26314740334591] rows4717631 rows8123383)))) (Tree.t 194526083 [] (Tree.t 37355907 [597694511, 1253456241229823] (Tree.t 18698531 [306356731903] (Tree.t 13900127 [222402031, 14233730047, 910958723071, 3643834892287] rows12436729 rows16250851) (Tree.t 27819977 [28487656447, 1823210012671] rows25100287 rows35913727)) (Tree.t 99356287 [853464006633979903] (Tree.t 56180931 [112361861, 7191159167, 235639903617023, 1885119228936191, 7721448361722642431] rows50200193 rows73607041) (Tree.t 128958847 [4126683103] rows100388513 rows149034817))) (Tree.t 1186978693 [] (Tree.t 301203073 [38553993343] (Tree.t 221980289 [] rows200776643 rows285119953) (Tree.t 593492863 [] rows443961061 rows861907997)) (Tree.t 4805610059 [] (Tree.t 3111255689 [3262388045348863] rows1779428381 rows4261412863) (Tree.t 9588303713 [2513516288540671] rows6442450941 rows25764487183)))))
private def lookupTree (n : Nat) (tree : Tree) : Option (List Nat) :=
  Tree.rec none (fun m vals _ _ l r => sel (Nat.beq n m) (some vals) (sel (Nat.blt n m) l r)) tree

private def lookup (n : Nat) : Option (List Nat) :=
  Nat.rec (motive := fun _ => Option (List Nat)) none (fun i _ =>
    Option.rec (motive := fun _ => Option (List Nat)) none (fun z => some z)
      (lookupTree (Nat.succ i) table)) n

private def useRow (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand) :=
  sel (Nat.blt N 73786976294838206464)
    (Option.rec (motive := fun _ => List Cand)
      (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)
      (fun qs => emitRow D N g e qs acc) (lookup m))
    (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)

private def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (useRow D N g e m acc)))
    f

private def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

private def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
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

private def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

private def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (kOf s v bits) (pmLit (Nat.pow 2 (Nat.add bits 40))) (leafF tabs) fr 96 num den tops H sp
private def valid (rows : Nat → List Nat) : Tree → Bool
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
private theorem table_ok : valid (fun m => fullRow 66 (Nat.mul 2 m)) table = true := table_ok_box.2

theorem runOf_eq : SevenRows.runOf = FastSharp.runOf :=
  runOf_correct (useRow_eq_of _ table_ok emitRow_full_eq)

end
end SevenRows
end

section
namespace H3R1H2Split
open scoped BigOperators

private def tab_11_8_66 : List (List (Nat × Nat) × Nat) := [
  ([(5, 41667765751441959103746247042398), (11, 22017616447163380875113400811900), (23, 13735632525672282118668273203443), (31, 10474170981381380794323668907142), (47, 6417689060651046709534218649937), (53, 4858948322592631297323457671475), (71, 3657027753487347124052509447118), (107, 2520005808861339972995532100598), (127, 1862705497631887690737982290404), (191, 1102115137494950049839960367177), (383, 669832589060639877007037541856), (431, 373656198822130723632653490474), (647, 259019894542232200596068910482), (863, 238625978635782676659952967712), (971, 146339841188611809351917514448), (1151, 146339841188611809351917514448), (2591, 71685943535558759613648970041), (6143, 49407607791530379036853249283), (6911, 35029163483386110362469347185), (8191, 23219826837018044456116837457), (15551, 7374194334165176937408047388), (23327, 6542787690496970925623944208), (27647, 6542787690496970925623944208), (62207, 2946648292424748966565130256), (73727, 2946648292424748966565130256), (131071, 1956296260996444746645830877), (165887, 1213532237425216581706356342), (294911, 921622919519651603304217175), (442367, 597093499498657815960870374), (497663, 567052439131740215925702581), (524287, 469239892817833626304043383), (786431, 221651884960757571324218537), (995327, 97859769978812691692391593), (10616831, 14803184723682649619430458), (18874367, 6254138927691790467928019), (63700991, 1575544701060892533570820), (95551487, 1149122133313636213585778), (169869311, 668222145006057437390849), (2147483647, 73093682445180555129399), (4076863487, 27758964209631961077916), (6115295231, 15920010870684685916666), (7247757311, 15443204288269172773870), (10871635967, 10962011903844693179449), (32614907903, 5371449031583272657434), (51539607551, 2036930550789235528323), (824633720831, 147984858361302916943), (3710851743743, 39353131429532305548), (7421703487487, 18139375744766321190), (16698832846847, 9519508297977351699), (26388279066623, 5146946739764717241), (66795331387391, 1458498644948281017), (79164837199871, 1333244734530586037), (4274901208793087, 23751883659760336), (108086391056891903, 983685543609495), (2305843009213693951, 84724836739838), (17509995351216488447, 42503590233239), (55340232221128654847, 38333590578267), (70039981404865953791, 36574371973824)], 35184372088832),
  ([(5, 40703725294972095752037127476340), (11, 21385356147790288675400949245276), (23, 13228572285580990353671545410187), (31, 9510130524911517442614549341084), (47, 5453648604181183357825099083879), (53, 4351888082501339532326729878219), (71, 3149967513396055359055781653862), (107, 2502839706983249362118884400253), (127, 1845539395753797079861334590059), (191, 1084949035616859438963312666832), (383, 595054897403658284843232573921), (431, 352919939003582522234815229407), (647, 221459876757692065783305267367), (863, 221459876757692065783305267367), (971, 127266394657400019977647459746), (1151, 127266394657400019977647459746), (2591, 71562149531630217188112546513), (6143, 48210932420221173706404251430), (6911, 32241505913439768160205548938), (8191, 23096032833089502030580413929), (15551, 7250400330236634511871623860), (27647, 6418993686568428500087520680), (62207, 2764778089122324503440846582), (73727, 2764778089122324503440846582), (131071, 1749972921115543636116132403), (165887, 1007208897544315471176657868), (294911, 797828915591109177767793647), (442367, 591507464656805613142691757), (497663, 443258435203197790389279053), (524287, 380597272720851381412903631), (786431, 133009264863775326433078785), (995327, 97857881032215145787795009), (10616831, 9217149881830446801251841), (18874367, 5646691015856338008941095), (63700991, 1573655754463346628974236), (169869311, 668104085839587649749402), (2147483647, 71204735847634650532815), (4076863487, 25870017612086056481332), (7247757311, 15439514935056384352442), (10871635967, 10843952737374905538002), (32614907903, 3482502434037368060850), (51539607551, 2033241197576447106895), (824633720831, 147983953243330931739), (3710851743743, 29925691891515275496), (7421703487487, 16808007216877372123), (16698832846847, 5830155085188930271), (26388279066623, 5022589151225985257), (66795331387391, 1457593526976295813), (79164837199871, 1333240336484074933), (4274901208793087, 22846765687775132), (108086391056891903, 975486716162870), (2305843009213693951, 78567571624291), (17509995351216488447, 36346325117692), (55340232221128654847, 32545544182171), (70039981404865953791, 32176325462720)], 30786325577728),
  ([(5, 40196665054880803987040399683084), (11, 20421315691320425323691829679218), (23, 12596311986207898153959093843563), (31, 9003070284820225677617821547828), (47, 4946588364089891592828371290623), (53, 3387847626031476180617610312161), (71, 3072499976715441335677381057986), (107, 2185927056926192007346662087804), (127, 1693343073689358422011986366952), (191, 932752713552420781113964443725), (383, 577888795525567673966584873576), (431, 278142247346600930071010261472), (647, 167076101007159997555616242202), (863, 146682185100710473619500299432), (1151, 126069719286090814647198461893), (2591, 54396047653539606311464846168), (6143, 48087138416292631280867827902), (6911, 31044830542130562829756551085), (8191, 21067950818112090688347312896), (27647, 5222318315259223169638522827), (73727, 2640984085193782077904423054), (131071, 1626178917187001210579708875), (165887, 883414893615773045640234340), (294911, 701546579259946128420547250), (442367, 591505575710208067238095173), (524287, 377017159238952341077200449), (786431, 129429151381876286097375603), (10616831, 9215260935232900896655257), (18874367, 5635265512500330348593522), (169869311, 666215139242041745152818), (2147483647, 60656174004135190762478), (7247757311, 15321455768586596710995), (10871635967, 8955006139829000941418), (51539607551, 2010696073363792173470), (824633720831, 144294600030542510311), (3710851743743, 29924786773543290292), (7421703487487, 16807102098905386919), (26388279066623, 5022582993960869710), (79164837199871, 1333235938437563829), (108086391056891903, 971088669651766), (2305843009213693951, 70368744177666), (55340232221128654847, 28147497671067)], 26388279066624),
  ([(5, 38130864076731096809832910911366), (11, 19914255451229133558695101885962), (23, 11632271529738034802249974277505), (31, 8370809985447133477905369981204), (47, 4314328064716799393115919723999), (53, 2880787385940184415620882518905), (71, 2755587326658383980905158745537), (107, 1678866816834900242349934294548), (127, 1618565382032376829848181399017), (191, 857975021895439188950159475790), (383, 425692473461129016117236650469), (431, 260976145468510319194362561127), (863, 129516083222619862742852599087), (1151, 125945925282162272221662038365), (6143, 35322601122327816937194791466), (6911, 30921036538202020404220127557), (8191, 20944156814183548262810889368), (27647, 5098524311330680744102099299), (73727, 2434660745312880967374724580), (131071, 1444308713884576747455425201), (294911, 701544690313348582515950666), (442367, 467711571781665641701671645), (524287, 377015270292354795172603865), (786431, 129427262435278740192779019), (18874367, 5635147453333860560952075), (2147483647, 58767227406589286165894), (7247757311, 13432509171040692114411), (51539607551, 2010695168245820188266), (824633720831, 121749475817887576886), (3710851743743, 26235433560754868864), (7421703487487, 13117748886116965491), (26388279066623, 5021677875988884506), (79164837199871, 1333229781172448282), (108086391056891903, 966690623140662), (2305843009213693951, 65970697666562), (55340232221128654847, 23749451159963)], 21990232555520),
  ([(5, 33905362075970332133779187049007), (11, 17848454473079426381487613114244), (23, 11125211289646743037253246484249), (31, 7406769528977270126196250415146), (47, 3350287608246936041406800157941), (71, 2248527086567092215908430952281), (127, 1601399280154286218971533698672), (191, 840808920017348578073511775445), (383, 350914781804147423953431682534), (1151, 108779823404071661345014338020), (6143, 34125925751018611606745793613), (8191, 18156499244237206060547091121), (73727, 2310866741384338541838301052), (131071, 1320514709956034321919001673), (294911, 577750686384806156979527138), (524287, 371429235450502592354425248), (786431, 123841227593426537374600402), (18874367, 5633258506736314656355491), (2147483647, 47341724050581625818321), (51539607551, 2007005815033031766838), (824633720831, 121748570699915591682), (26388279066623, 3690309348099935439), (79164837199871, 1332324663200463078), (108086391056891903, 962292576629558), (2305843009213693951, 61572651155458), (55340232221128654847, 19351404648859)], 17592186044416),
  ([(5, 25116317914387941612337331647294), (11, 13622952472318661705433889251885), (23, 9059410311497035860045757712531), (31, 6899709288885978361199522621890), (47, 2843227368155644276410072364685), (127, 1284486630097228864199311386223), (191, 523896269960291223301289462996), (383, 333748679926056813076783982189), (6143, 34002131747090069181209370085), (8191, 16959823872928000730098093268), (131071, 1114191370075133211389303199), (524287, 371427346503905046449828664), (786431, 123839338646828991470003818), (2147483647, 47223664884111838176874), (51539607551, 1888946648563244125391), (824633720831, 118059217487127170254), (26388279066623, 3689404230127950235), (108086391056891903, 956135311514011), (2305843009213693951, 57174604644354), (55340232221128654847, 14953358137755)], 13194139533312),
  ([(31, 4833908310736271183992033850172), (127, 777426390005937099202583592967), (8191, 16836029868999458304561669740), (131071, 990397366146590785852879671), (524287, 247633342575362620913405136), (2147483647, 45334718286565933580290), (2305843009213693951, 51017339528807)], 8796093022208)
]

private def tab_11_8_66_box : { _u : Unit // SharpCheck.tablesOf 8 66 = tab_11_8_66 } := ⟨(), by decide +kernel⟩
private theorem tab_11_8_66_ok : SharpCheck.tablesOf 8 66 = tab_11_8_66 := tab_11_8_66_box.2

private def s0 : TernaryCheck.State := (1536, 1457, [47, 31], 47, 1)
private def s1 : TernaryCheck.State := (1984, 1891, [61], 61, 0)
private def fr2 : List TernaryCheck.State := [s0, s1]

private abbrev cfg8 := SharpCheck.cfgOf 11 8 66 tab_11_8_66

private def ReachFr2 (st : TernaryCheck.State) : Prop :=
  ∀ T : Finset ℕ, BalanceProfile.Data 11 8 (2^66) T → SharpCheck.CutOK cfg8 T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
    ∃ f ∈ fr2, SharpCheck.Inv T f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2

private abbrev RBranch := { st : TernaryCheck.State // ReachFr2 st }

private def leafBranch (st : TernaryCheck.State) (hm : st ∈ fr2) : RBranch :=
  ⟨st, fun _ _ _ hI => ⟨st, hm, hI⟩⟩

private noncomputable def stepBranch (st : TernaryCheck.State) (children : List RBranch)
    (check : SevenRows.runOf 11 8 66 tab_11_8_66 (children.map Subtype.val)
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : RBranch := by
  refine ⟨st, fun T c cut hI => ?_⟩
  by_contra! hno
  have hrun : SharpCheck.run cfg8 (children.map Subtype.val) 96
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0 := by
    rw [SevenRows.runOf_eq] at check
    rwa [← FastSharp.runOf_eq 11 8 66 tab_11_8_66]
  refine SharpCheck.run_sound c (by decide) cut (children.map Subtype.val) ?_ 96
    st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 hrun hI
  intro ch hch hIch
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hch
  obtain ⟨f, hf, hIf⟩ := b.2 T c cut hIch
  exact hno f hf hIf

private def rbranch0 : RBranch := leafBranch s0 (by decide)
private def rbranch1 : RBranch := leafBranch s1 (by decide)
private noncomputable def rbranch2 : RBranch :=
  stepBranch (15669651308544, 14675904940247, [8191, 2207, 751], 8191, 3) [] (by decide +kernel)
private noncomputable def rbranch3 : RBranch :=
  stepBranch (1327104, 1244231, [1151, 47, 23], 1151, 4) [] (by decide +kernel)
private noncomputable def rbranch4 : RBranch :=
  stepBranch (1152, 1081, [47, 23], 47, 2) [rbranch2, rbranch3] (by decide +kernel)
private noncomputable def rbranch5 : RBranch :=
  stepBranch (4321747375504960290496019493650694144, 4047113183759495694629456242746926537, [131071, 12241, 8191, 6781, 23], 131071, 5) [] (by decide +kernel)
private noncomputable def rbranch6 : RBranch :=
  stepBranch (48478519287374413824, 45414147813446844077, [6121, 3391, 23], 6121, 5) [rbranch5] (by decide +kernel)
private noncomputable def rbranch7 : RBranch :=
  stepBranch (497664, 466877, [383, 53, 23], 383, 5) [rbranch6] (by decide +kernel)
private noncomputable def rbranch8 : RBranch :=
  stepBranch (337084416, 315856493, [1523, 71, 23], 1523, 4) [] (by decide +kernel)
private noncomputable def rbranch9 : RBranch :=
  stepBranch (221184, 207391, [127, 71, 23], 127, 3) [rbranch8] (by decide +kernel)
private noncomputable def rbranch10 : RBranch :=
  stepBranch (94224384, 88268549, [283, 191, 23], 283, 4) [] (by decide +kernel)
private noncomputable def rbranch11 : RBranch :=
  stepBranch (195179839488, 182891497819, [1531, 191, 71, 23], 1531, 5) [] (by decide +kernel)
private noncomputable def rbranch12 : RBranch :=
  stepBranch (9389820505114017792, 8793139120523973041, [36671, 8191, 383, 137, 127], 36671, 5) [] (by decide +kernel)
private noncomputable def rbranch13 : RBranch :=
  stepBranch (81395712, 76433807, [191, 137, 127], 191, 3) [rbranch12] (by decide +kernel)
private noncomputable def rbranch14 : RBranch :=
  stepBranch (3072, 2921, [127, 23], 127, 1) [rbranch13] (by decide +kernel)
private noncomputable def rbranch15 : RBranch :=
  stepBranch (24, 23, [23], 23, 1) [rbranch4, rbranch7, rbranch9, rbranch10, rbranch11, rbranch14] (by decide +kernel)
private noncomputable def rbranch16 : RBranch :=
  stepBranch (2609290687866476691456, 2443604031199645995743, [8191, 3391, 2971, 191, 127], 8191, 5) [] (by decide +kernel)
private noncomputable def rbranch17 : RBranch :=
  stepBranch (31595692032, 29611708493, [743, 191, 127, 53], 743, 5) [rbranch16] (by decide +kernel)
private noncomputable def rbranch18 : RBranch :=
  stepBranch (2953895997446251610112, 2766578789650387712327, [6781, 3967, 761, 191], 6781, 5) [] (by decide +kernel)
private noncomputable def rbranch19 : RBranch :=
  stepBranch (3568020644511898140672, 3341844398470185186797, [8191, 3967, 3391, 761, 191], 8191, 5) [] (by decide +kernel)
private noncomputable def rbranch20 : RBranch :=
  stepBranch (435549395082018816, 407989793489218067, [3967, 3391, 761, 191], 3967, 5) [rbranch18, rbranch19] (by decide +kernel)
private noncomputable def rbranch21 : RBranch :=
  stepBranch (42127589376, 39495562741, [991, 191, 127, 53], 991, 4) [] (by decide +kernel)
private noncomputable def rbranch22 : RBranch :=
  stepBranch (78518805331968, 73530587509397, [3967, 421, 127], 3967, 3) [] (by decide +kernel)
private noncomputable def rbranch23 : RBranch :=
  stepBranch (4143417724309846081826978732703744, 3880083064280490968829266066151337, [524287, 131071, 47237, 8191, 421], 524287, 4) [] (by decide +kernel)
private noncomputable def rbranch24 : RBranch :=
  stepBranch (10537256175511286625739997184, 9867632548509772036661444909, [131071, 62983, 8191, 421], 131071, 3) [] (by decide +kernel)
private noncomputable def rbranch25 : RBranch :=
  stepBranch (1276401699476471808, 1195316770845728213, [8191, 7873, 421], 8191, 3) [rbranch23, rbranch24] (by decide +kernel)
private noncomputable def rbranch26 : RBranch :=
  stepBranch (162103340040192, 151824815298581, [8191, 421, 127, 31], 8191, 3) [] (by decide +kernel)
private noncomputable def rbranch27 : RBranch :=
  stepBranch (19788005376, 18535565291, [421, 127, 31], 421, 3) [rbranch22, rbranch25, rbranch26] (by decide +kernel)
private noncomputable def rbranch28 : RBranch :=
  stepBranch (34886909952, 32712410953, [743, 211, 127], 743, 4) [] (by decide +kernel)
private noncomputable def rbranch29 : RBranch :=
  stepBranch (54018441216, 50675619121, [1151, 211, 127, 31], 1151, 5) [] (by decide +kernel)
private noncomputable def rbranch30 : RBranch :=
  stepBranch (46891008, 44027471, [211, 127, 31], 211, 3) [rbranch27, rbranch28, rbranch29] (by decide +kernel)
private noncomputable def rbranch31 : RBranch :=
  stepBranch (481966121840371826688, 451506665695082496883, [3803, 3061, 127, 31], 3803, 6) [] (by decide +kernel)
private noncomputable def rbranch32 : RBranch :=
  stepBranch (308662103363346378753908794195968, 289052177064450110122506965158337, [12241, 8191, 3967, 317, 127], 12241, 5) [] (by decide +kernel)
private noncomputable def rbranch33 : RBranch :=
  stepBranch (7829423345494204454317213728802603008, 7332211264391985835848454767032343613, [16381, 12241, 6143, 317, 127, 31], 16381, 6) [] (by decide +kernel)
private noncomputable def rbranch34 : RBranch :=
  stepBranch (4765632360026054376554496, 4464170113941757185194383, [6143, 6121, 317, 127, 31], 6143, 6) [rbranch33] (by decide +kernel)
private noncomputable def rbranch35 : RBranch :=
  stepBranch (126699821724598272, 118723814276908361, [3061, 317, 127, 31], 3061, 5) [rbranch31, rbranch32, rbranch34] (by decide +kernel)
private noncomputable def rbranch36 : RBranch :=
  stepBranch (84934656, 79917163, [383, 127, 53, 31], 383, 4) [] (by decide +kernel)
private noncomputable def rbranch37 : RBranch :=
  stepBranch (221184, 208661, [127, 53, 31], 127, 3) [rbranch17, rbranch20, rbranch21, rbranch30, rbranch35, rbranch36] (by decide +kernel)
private noncomputable def rbranch38 : RBranch :=
  stepBranch (573674642615197237248, 537219411836680158037, [8191, 6143, 421, 383, 191, 31], 8191, 6) [] (by decide +kernel)
private noncomputable def rbranch39 : RBranch :=
  stepBranch (1728, 1643, [53, 31], 53, 3) [rbranch37, rbranch38] (by decide +kernel)
private noncomputable def rbranch40 : RBranch :=
  stepBranch (31850496, 29909389, [127, 107, 71, 31], 127, 5) [] (by decide +kernel)
private noncomputable def rbranch41 : RBranch :=
  stepBranch (12771774090574962742001664, 11960165974548116201695759, [73483, 283, 191, 127, 31], 73483, 5) [] (by decide +kernel)
private noncomputable def rbranch42 : RBranch :=
  stepBranch (346925800265713975296, 324892947435557243473, [36671, 1531, 283, 127, 31], 36671, 5) [] (by decide +kernel)
private noncomputable def rbranch43 : RBranch :=
  stepBranch (9460236700090368, 8859669696369263, [1531, 283, 191, 127, 31], 1531, 4) [rbranch41, rbranch42] (by decide +kernel)
private noncomputable def rbranch44 : RBranch :=
  stepBranch (1103874071877495042979506683904, 1033717887102319675636306469827, [131071, 98047, 8191, 1697, 191, 127, 31], 131071, 5) [] (by decide +kernel)
private noncomputable def rbranch45 : RBranch :=
  stepBranch (8421890807170830100856832, 7886701765473061742386237, [98047, 8191, 1697, 191, 127, 31], 98047, 5) [rbranch44] (by decide +kernel)
private noncomputable def rbranch46 : RBranch :=
  stepBranch (152491741260697330353308739026930458129713856512, 142799911130929741113541825661174922763674303757, [524287, 388111, 262111, 253951, 131071, 1697, 383], 524287, 5) [] (by decide +kernel)
private noncomputable def rbranch47 : RBranch :=
  stepBranch (380626707333120648685615135394362822754304, 356436330475210557167679340631894483274601, [507901, 262111, 131071, 1697, 383, 191, 127], 507901, 5) [] (by decide +kernel)
private noncomputable def rbranch48 : RBranch :=
  stepBranch (392857074340292364856351299082704276946944, 367889430416646853400560407688491178234921, [524221, 253951, 131071, 1697, 383, 191, 127], 524221, 5) [] (by decide +kernel)
private noncomputable def rbranch49 : RBranch :=
  stepBranch (749409743086502216344127676981706752, 701783084646831877014771265722836701, [262111, 253951, 131071, 1697, 383, 191, 127], 262111, 5) [rbranch46, rbranch47, rbranch48] (by decide +kernel)
private noncomputable def rbranch50 : RBranch :=
  stepBranch (555654197613145507137616941667627344250730094612863709609984, 520338845492306068354427976617686279732176303803596883974087, [2096893, 524287, 434431, 388111, 253951, 131071, 383], 2096893, 5) [] (by decide +kernel)
private noncomputable def rbranch51 : RBranch :=
  stepBranch (264989168557469050480194488451789811144831400448884736, 248147542813250875630958745447519868554178159688451859, [1048447, 524287, 434431, 388111, 253951, 131071, 383], 1048447, 5) [rbranch50] (by decide +kernel)
private noncomputable def rbranch52 : RBranch :=
  stepBranch (482071336259127497280438804936076101156864, 451434149058425487306247837753666468298131, [434431, 388111, 253951, 131071, 8191, 383], 434431, 5) [rbranch51] (by decide +kernel)
private noncomputable def rbranch53 : RBranch :=
  stepBranch (1109658902334836055540196866105802752, 1039138894458327069905802849597902701, [388111, 253951, 131071, 8191, 1697, 383], 388111, 5) [rbranch52] (by decide +kernel)
private noncomputable def rbranch54 : RBranch :=
  stepBranch (2859120311494713009492612612096, 2677427061995993594373266538691, [253951, 131071, 8191, 1697, 383, 191, 127], 253951, 5) [rbranch49, rbranch53] (by decide +kernel)
private noncomputable def rbranch55 : RBranch :=
  stepBranch (2950989726745614196163557195776, 2763458638268137857361346345251, [262111, 131071, 1697, 383, 191, 127, 31], 262111, 5) [] (by decide +kernel)
private noncomputable def rbranch56 : RBranch :=
  stepBranch (11258506770943772876341248, 10543085327468659679911741, [131071, 8191, 1697, 383, 191, 127, 31], 131071, 5) [rbranch54, rbranch55] (by decide +kernel)
private noncomputable def rbranch57 : RBranch :=
  stepBranch (10485301512241152, 9820287050776381, [1697, 383, 191, 127, 31], 1697, 5) [rbranch45, rbranch56] (by decide +kernel)
private noncomputable def rbranch58 : RBranch :=
  stepBranch (93614762279363537213809754112, 87665232624497363478057692363, [131071, 8191, 6143, 2297, 283, 191, 127, 31], 131071, 6) [] (by decide +kernel)
private noncomputable def rbranch59 : RBranch :=
  stepBranch (87185541428032831488, 81655200731676871883, [6143, 2297, 283, 191, 127, 31], 6143, 6) [rbranch58] (by decide +kernel)
private noncomputable def rbranch60 : RBranch :=
  stepBranch (1068081006187687540948992, 1000262477915938339819777, [9187, 8191, 283, 191, 127, 31], 9187, 5) [] (by decide +kernel)
private noncomputable def rbranch61 : RBranch :=
  stepBranch (131494745203333742607584254342149531393589248, 123137328628911887021595042550346594544163873, [524287, 262111, 131071, 7933, 4583, 383, 283, 127], 524287, 5) [] (by decide +kernel)
private noncomputable def rbranch62 : RBranch :=
  stepBranch (309588193722528204552933201219397722932327426219034279936, 289911728861554721985370492425168144274567700555470622851, [1048573, 1015423, 579583, 131071, 8191, 4583, 383, 127], 1048573, 5) [] (by decide +kernel)
private noncomputable def rbranch63 : RBranch :=
  stepBranch (295246872154495729011908745800866436639023498788864, 276482160862004573821155506030737148748411126889087, [1015423, 579583, 524287, 131071, 8191, 4583, 383, 127], 1015423, 5) [rbranch62] (by decide +kernel)
private noncomputable def rbranch64 : RBranch :=
  stepBranch (304849001615715935501896449874561576012888122851328, 285474026203154852124749022655000203258962423298943, [1048447, 579583, 524287, 131071, 7933, 4583, 383, 127], 1048447, 5) [] (by decide +kernel)
private noncomputable def rbranch65 : RBranch :=
  stepBranch (509411702452958896401399531044449875495223296, 477036353485186028267142939028123924870831489, [1015423, 524287, 131071, 8191, 4583, 383, 283, 127], 1015423, 5) [] (by decide +kernel)
private noncomputable def rbranch66 : RBranch :=
  stepBranch (501673884459062319190209736075225595904, 469790770432800939379099093705897862143, [524287, 131071, 8191, 7933, 4583, 383, 283, 127], 524287, 5) [rbranch63, rbranch64, rbranch65] (by decide +kernel)
private noncomputable def rbranch67 : RBranch :=
  stepBranch (956866997640728605633182022238208, 896056492785060356978332656933889, [131071, 8191, 7933, 4583, 383, 283, 127], 131071, 5) [rbranch61, rbranch66] (by decide +kernel)
private noncomputable def rbranch68 : RBranch :=
  stepBranch (112320624629108441088, 105209364656193428053, [4583, 3967, 383, 283, 127], 4583, 5) [rbranch67] (by decide +kernel)
private noncomputable def rbranch69 : RBranch :=
  stepBranch (34657318976282560413653351346802262016, 32454702466706460696867864865766386849, [216211, 16381, 7933, 6143, 383, 127], 216211, 5) [] (by decide +kernel)
private noncomputable def rbranch70 : RBranch :=
  stepBranch (18904210549412072172236742741244785231267964649472, 17702741438575953164207519191292208796752497720629, [579583, 524287, 388111, 16381, 7933, 6143, 383], 579583, 5) [] (by decide +kernel)
private noncomputable def rbranch71 : RBranch :=
  stepBranch (62211724522796963569384814431715721216, 58258030484369024552506967272328688949, [388111, 16381, 7933, 6143, 383, 283], 388111, 5) [rbranch70] (by decide +kernel)
private noncomputable def rbranch72 : RBranch :=
  stepBranch (160293225983213514576680995258368, 150106620230730447095050043086459, [16381, 7933, 6143, 383, 283, 191, 127], 16381, 5) [rbranch69, rbranch71] (by decide +kernel)
private noncomputable def rbranch73 : RBranch :=
  stepBranch (776217076557427471826977069412439568977009573888, 726884538282457057380343379631260123560762373707, [388111, 131071, 63463, 24571, 8191, 383, 283], 388111, 5) [] (by decide +kernel)
private noncomputable def rbranch74 : RBranch :=
  stepBranch (607732451734472800274816477639278750248719196836855808, 569107366180142192434466576838054572109771386094505477, [579583, 524287, 131071, 63463, 24571, 8191, 383, 191, 127], 579583, 5) [] (by decide +kernel)
private noncomputable def rbranch75 : RBranch :=
  stepBranch (864401964948489654126859758798332272436828547324759320297472, 809463569210790755069603987141149400480421974482319786714203, [1048447, 786271, 524287, 131071, 63463, 383, 283, 191, 127], 1048447, 5) [] (by decide +kernel)
private noncomputable def rbranch76 : RBranch :=
  stepBranch (1048566647344427727947659834707788258904178163712, 981925567485834112516182456762973676090864269819, [524287, 131071, 63463, 24571, 8191, 383, 283, 191, 127], 524287, 5) [rbranch74, rbranch75] (by decide +kernel)
private noncomputable def rbranch77 : RBranch :=
  stepBranch (3999476045555531754912474055817114947682304, 3745312961747357081213245499471043601188517, [262111, 63463, 24571, 383, 283, 191, 127], 262111, 5) [] (by decide +kernel)
private noncomputable def rbranch78 : RBranch :=
  stepBranch (5810159358116165114806121223087570945048576, 5440935457250071104658469051478516999781619, [380777, 24571, 8191, 383, 283, 191, 127], 380777, 6) [] (by decide +kernel)
private noncomputable def rbranch79 : RBranch :=
  stepBranch (15258652963448952184228398760137326592, 14289033889258203895346801543891876347, [63463, 24571, 8191, 383, 283, 191, 127], 63463, 5) [rbranch73, rbranch76, rbranch77, rbranch78] (by decide +kernel)
private noncomputable def rbranch80 : RBranch :=
  stepBranch (2265264050693124684933249359200140983795712, 2121304393227207831273888280369452723223819, [131071, 71881, 24571, 8191, 7933, 383, 191], 131071, 5) [] (by decide +kernel)
private noncomputable def rbranch81 : RBranch :=
  stepBranch (275397467318137965129255812166716717121579395155905768062976, 257894644465055098174295816788616117621464523646976472000791, [786271, 524287, 216211, 131071, 98047, 8191, 7933, 127], 786271, 5) [] (by decide +kernel)
private noncomputable def rbranch82 : RBranch :=
  stepBranch (668062684121112794010898102923360406727993327616, 625606102408875750533018514457150594684568204983, [216211, 131071, 98047, 24571, 8191, 7933, 127], 216211, 5) [rbranch81] (by decide +kernel)
private noncomputable def rbranch83 : RBranch :=
  stepBranch (129010741894916640247715239890464747184018063463813762976720093184, 120811306387684200731783639315378633466081318820881634165899597703, [579583, 524287, 524221, 131071, 98047, 24571, 7933, 191, 127], 579583, 5) [] (by decide +kernel)
private noncomputable def rbranch84 : RBranch :=
  stepBranch (809886806746864728432207849487761284888386338816, 758417661952873960381109267534390939976998657683, [262111, 131071, 98047, 24571, 7933, 283, 191, 127], 262111, 5) [rbranch83] (by decide +kernel)
private noncomputable def rbranch85 : RBranch :=
  stepBranch (364402037257226060082306986494822917547384693146750573084672, 341243093653401584336077905365652136439264670212085040810243, [579583, 524287, 388111, 131071, 98047, 24571, 8191, 7933], 579583, 5) [] (by decide +kernel)
private noncomputable def rbranch86 : RBranch :=
  stepBranch (3089850166138386370834635001403069240967168, 2893498029281006750503066515844016237307853, [131071, 98047, 24571, 8191, 7933, 283, 191, 127], 131071, 5) [rbranch82, rbranch84, rbranch85] (by decide +kernel)
private noncomputable def rbranch87 : RBranch :=
  stepBranch (240430054258303166901367684988928, 225155348616645981049537550129869, [24571, 8191, 7933, 383, 283, 191, 127], 24571, 5) [rbranch79, rbranch80, rbranch86] (by decide +kernel)
private noncomputable def rbranch88 : RBranch :=
  stepBranch (22887979445173428276342598140205989888, 21433841604183371493663142098539859449, [63463, 36857, 8191, 383, 283, 191, 127], 63463, 6) [] (by decide +kernel)
private noncomputable def rbranch89 : RBranch :=
  stepBranch (150544920968857387008, 141021411102552090013, [6143, 3967, 383, 283, 191, 127], 6143, 5) [rbranch72, rbranch87, rbranch88] (by decide +kernel)
private noncomputable def rbranch90 : RBranch :=
  stepBranch (6175089229824, 5786851532573, [383, 283, 191, 127, 31], 383, 4) [rbranch43, rbranch57, rbranch59, rbranch60, rbranch68, rbranch89] (by decide +kernel)
private noncomputable def rbranch91 : RBranch :=
  stepBranch (27094973158917144576, 25381640502968959423, [2971, 761, 283, 191], 2971, 5) [] (by decide +kernel)
private noncomputable def rbranch92 : RBranch :=
  stepBranch (1, 1, [], 18, 0) [rbranch15, rbranch0, rbranch39, rbranch1, rbranch40, rbranch90, rbranch91] (by decide +kernel)

private theorem mem_of_inv_top {T : Finset ℕ} {num den : ℕ} {ts : List ℕ} {H sp q : ℕ}
    (hI : SharpCheck.Inv T num den ts H sp) (hq : q ∈ ts) : q ∈ T := by
  have hm : q ∈ ts.toFinset := List.mem_toFinset.mpr hq
  rw [hI.2.2.2.1] at hm
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1

private theorem notMem_of_inv {T : Finset ℕ} (c : BalanceProfile.Data 11 8 (2^66) T)
    {num den : ℕ} {ts : List ℕ} {H sp q : ℕ} (hI : SharpCheck.Inv T num den ts H sp)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqH : q ≤ H) (hbig : H + 1 < 2 * q) (hnot : q ∉ ts) :
    q ∉ T := by
  intro hqT
  have hqK : q ∈ T.filter (· ≤ H) := Finset.mem_filter.mpr ⟨hqT, hqH⟩
  have hqTop : q ∈ TernarySupport.tops (T.filter (· ≤ H)) := by
    refine Finset.mem_filter.mpr ⟨hqK, fun r hr hd => ?_⟩
    obtain ⟨hrT, hrH⟩ := Finset.mem_filter.mp hr
    have hro := c.prime r hrT
    have h2 := TernarySupport.two_mul_le_succ hq hq2 hro.1 (by omega) hd
    omega
  rw [← hI.2.2.2.1, List.mem_toFinset] at hqTop
  exact hnot hqTop

private theorem notMem_of_inv_no2 {T : Finset ℕ} (c : BalanceProfile.Data 11 8 (2^66) T)
    {num den : ℕ} {ts : List ℕ} {H sp q : ℕ} (hI : SharpCheck.Inv T num den ts H sp)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqH : q ≤ H) (hcomp : ¬ (2 * q - 1).Prime)
    (hbig : H + 1 < 4 * q) (hnot : q ∉ ts) : q ∉ T := by
  intro hqT
  have hqK : q ∈ T.filter (· ≤ H) := Finset.mem_filter.mpr ⟨hqT, hqH⟩
  have hqTop : q ∈ TernarySupport.tops (T.filter (· ≤ H)) := by
    refine Finset.mem_filter.mpr ⟨hqK, fun r hr hd => ?_⟩
    obtain ⟨hrT, hrH⟩ := Finset.mem_filter.mp hr
    have hro := c.prime r hrT
    have h2 : 2 ∣ r + 1 := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two (by omega)).add_one)
    have hc2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    obtain ⟨m, hm⟩ := hc2.mul_dvd_of_dvd_of_dvd h2 hd
    rcases m with _ | _ | m'
    · omega
    · have hr_eq : r = 2 * q - 1 := by omega
      exact hcomp (hr_eq ▸ hro.1)
    · nlinarith
  rw [← hI.2.2.2.1, List.mem_toFinset] at hqTop
  exact hnot hqTop

private theorem primes_15_18 : ∀ r ∈ Finset.range 19, r.Prime → 14 < r → r = 17 := by decide

private theorem inv_18 {T : Finset ℕ} (h14 : ∀ r ∈ T, 14 < r) (c : BalanceProfile.Data 11 8 (2^66) T) :
    SharpCheck.Inv T 1 1 [] 18 0 := by
  have hf : T.filter (· ≤ 18) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hrT hr18
    have hr17 := primes_15_18 r (Finset.mem_range.mpr (by omega)) (c.prime r hrT).1 (h14 r hrT)
    exact c.excl 17 (hr17 ▸ hrT) (by decide)
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · rw [hf]; unfold TernarySupport.weight; norm_num
  · rw [hf]; unfold TernarySupport.tops; decide
  · rw [hf]; unfold TernarySupport.spent; simp

theorem union_split {p q K a b : ℕ} {U V : Finset ℕ}
    (hp : 2 ^ 66 < p) (hqp : q.Prime) (_hqK : q < K) (hseed : 2 ^ p + 1 = 3 * q * K)
    (hthree : ¬ 3 ∣ K) (ha : a ≤ p - 11) (hb : b ≤ 6)
    (hd : Disjoint U V)
    (hpr : ∀ r ∈ U ∪ V, r.Prime ∧ 14 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (hqU : q ∈ U)
    (hu : q * (∏ r ∈ U, (r + 1)) = 2 ^ a * 3 ^ b * (∏ r ∈ U, r))
    (hv : K * (∏ r ∈ V, (r + 1)) = 2 ^ (p - 11 - a) * 3 ^ (6 - b) * (∏ r ∈ V, r)) :
    (23 ∉ U ∪ V ∧ 31 ∈ U ∧ 47 ∈ U ∧ 1 ≤ b) ∨
    (23 ∉ U ∪ V ∧ 31 ∈ U ∧ 47 ∈ V ∧ b ≤ 5) ∨
    (23 ∉ U ∪ V ∧ 31 ∈ U ∧ 47 ∉ U ∪ V ∧ 61 ∈ U) ∨
    (23 ∉ U ∪ V ∧ 31 ∈ V ∧ (47 ∈ U ∪ V ∨ 61 ∈ V)) := by
  classical
  set T := U ∪ V
  have hprU : ∀ r ∈ U, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(hpr r (Finset.mem_union_left _ hr)).1, by have := (hpr r (Finset.mem_union_left _ hr)).2.1; omega⟩
  have hprV : ∀ r ∈ V, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(hpr r (Finset.mem_union_right _ hr)).1, by have := (hpr r (Finset.mem_union_right _ hr)).2.1; omega⟩
  have hprT : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(hpr r hr).1, by have := (hpr r hr).2.1; omega⟩
  obtain ⟨-, hedgeU, -, hbudU⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1.ledger_data hqp.ne_zero hprU hu
  have hK0 : K ≠ 0 := by have := hqp.pos; omega
  obtain ⟨-, hedgeV, -, hbudV⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1.ledger_data hK0 hprV hv
  have hq3_gt : 3 < q := (hprU q hqU).2
  have hq_f3 : q.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3; omega)
  have hK_f3 : K.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hthree
  have hspU : (∑ r ∈ U, (r + 1).factorization 3) = b := by omega
  have hspV : (∑ r ∈ V, (r + 1).factorization 3) = 6 - b := by omega
  have hspT : TernarySupport.spent T = 6 := by
    unfold TernarySupport.spent
    rw [Finset.sum_union hd, hspU, hspV]
    omega
  have hprod_succ : (∏ r ∈ T, (r + 1)) = (∏ r ∈ U, (r + 1)) * (∏ r ∈ V, (r + 1)) := Finset.prod_union hd
  have hprod_val : (∏ r ∈ T, r) = (∏ r ∈ U, r) * (∏ r ∈ V, r) := Finset.prod_union hd
  have E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 11) * 3 ^ 7 * (∏ r ∈ T, r) := by
    have h2 : 2 ^ a * 2 ^ (p - 11 - a) = 2 ^ (p - 11) := by
      rw [← pow_add, Nat.add_sub_of_le ha]
    have h3 : 3 * (3 ^ b * 3 ^ (6 - b)) = 3 ^ 7 := by
      have hb' : 3 ^ b * 3 ^ (6 - b) = 3 ^ 6 := by rw [← pow_add, Nat.add_sub_of_le hb]
      rw [hb']
      decide
    calc (2 ^ p + 1) * (∏ r ∈ T, (r + 1))
        = 3 * (q * (∏ r ∈ U, (r + 1))) * (K * (∏ r ∈ V, (r + 1))) := by rw [hseed, hprod_succ]; ring
      _ = 3 * (2 ^ a * 3 ^ b * (∏ r ∈ U, r)) * (2 ^ (p - 11 - a) * 3 ^ (6 - b) * (∏ r ∈ V, r)) := by rw [hu, hv]
      _ = (2 ^ a * 2 ^ (p - 11 - a)) * (3 * (3 ^ b * 3 ^ (6 - b))) * ((∏ r ∈ U, r) * (∏ r ∈ V, r)) := by ring
      _ = 2 ^ (p - 11) * 3 ^ 7 * (∏ r ∈ T, r) := by rw [h2, h3, ← hprod_val]
  have hp11 : 11 ≤ p := by omega
  have hpow : 2 ^ (p + 1) = 2 ^ (p - 11) * 2 ^ 12 := by rw [← pow_add]; congr 1; omega
  have E' : (2 ^ p + 1) * 2 ^ 12 * (∏ r ∈ T, (r + 1)) = 2 ^ (p + 1) * 3 ^ 7 * (∏ r ∈ T, r) := by
    rw [hpow, mul_right_comm, E]; ring
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := fun c hc hdc =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hdc))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hprT r hr).1, by have := (hprT r hr).2; omega⟩) hK3 E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  have hEq : ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) = 2 ^ (p - 11) * 3 ^ 7 * (∏ r ∈ T, (r : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0 : ℚ) < ∏ r ∈ T, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hprT r hr).1.pos)
  have hw : TernarySupport.weight T * (∏ r ∈ T, (r : ℚ)) = ∏ r ∈ T, ((r : ℚ) + 1) := by
    rw [TernarySupport.weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r : ℚ) ≠ 0 := by exact_mod_cast (hprT r hr).1.ne_zero
    field_simp
  have h2p : (2 : ℚ) ^ p = 2 ^ (p - 11) * 2 ^ 11 := by rw [← pow_add, Nat.sub_add_cancel hp11]
  have key : ((2 : ℚ) ^ p + 1) * TernarySupport.weight T = BalanceProfile.target 11 8 * 2 ^ p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, BalanceProfile.target, h2p, show 8 - 1 = 7 by rfl]
    ring
  have ht : 0 < BalanceProfile.target 11 8 := by unfold BalanceProfile.target; positivity
  have hBp : ((2 ^ 66 : ℕ) : ℚ) < 2 ^ p := by exact_mod_cast hp.trans Nat.lt_two_pow_self
  have h2pos : (0 : ℚ) < 2 ^ p := by positivity
  have c : BalanceProfile.Data 11 8 (2^66) T := by
    refine ⟨hprT, fun r hr => (hpr r hr).2.2,
      fun r hr t htp ht2 ht3 hdt => ⟨F1 t htp ht2 (hn3 ht3) r hr hdt, F6 t htp ht2 (hn3 ht3) r hr⟩,
      fun t ht r hr u hu' hd1 hd2 => F3 t (hprT t ht).1 (by have := (hprT t ht).2; omega)
        (hn3 (by have := (hprT t ht).2; omega)) r hr u hu' hd1 hd2,
      by omega,
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by unfold TernarySupport.spent at hspT; omega),
      ⟨?_, ?_⟩⟩
    · have hpos : 0 < ((2 : ℚ) ^ p + 1) * ((((2 ^ 66 : ℕ) : ℚ) + 1) * TernarySupport.weight T - ((2 ^ 66 : ℕ) : ℚ) * BalanceProfile.target 11 8) := by
        have e : ((2 : ℚ) ^ p + 1) * ((((2 ^ 66 : ℕ) : ℚ) + 1) * TernarySupport.weight T - ((2 ^ 66 : ℕ) : ℚ) * BalanceProfile.target 11 8) =
            BalanceProfile.target 11 8 * (2 ^ p - ((2 ^ 66 : ℕ) : ℚ)) := by
          linear_combination (((2 ^ 66 : ℕ) : ℚ) + 1) * key
        rw [e]
        exact mul_pos ht (by linarith)
      have := pos_of_mul_pos_right hpos (by positivity)
      linarith
    · nlinarith
  have hcut : SharpCheck.CutOK cfg8 T := by
    have hc := BalanceProfile.sharp_cuts c (by decide)
    unfold BalanceProfile.sharpCfg at hc
    rwa [tab_11_8_66_ok] at hc
  have hI0 := inv_18 (fun r hr => (hpr r hr).2.1) c
  obtain ⟨f, hf, hIf⟩ := rbranch92.2 T c hcut hI0
  have h48_3 : (48 : ℕ).factorization 3 = 1 := by
    rw [show (48 : ℕ) = 3 * 16 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp only [fr2, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · have hn23 : 23 ∉ T := notMem_of_inv_no2 c hIf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h31 : 31 ∈ T := mem_of_inv_top hIf (by decide)
    have h47 : 47 ∈ T := mem_of_inv_top hIf (by decide)
    rcases Finset.mem_union.mp h31 with h31U | h31V
    · rcases Finset.mem_union.mp h47 with h47U | h47V
      · have h1b : 1 ≤ b := by
          have hle := Finset.single_le_sum (f := fun r : ℕ => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) h47U
          change (48 : ℕ).factorization 3 ≤ _ at hle
          omega
        exact Or.inl ⟨hn23, h31U, h47U, h1b⟩
      · have hb5 : b ≤ 5 := by
          have hle := Finset.single_le_sum (f := fun r : ℕ => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) h47V
          change (48 : ℕ).factorization 3 ≤ _ at hle
          omega
        exact Or.inr (Or.inl ⟨hn23, h31U, h47V, hb5⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hn23, h31V, Or.inl h47⟩))
  · have hn23 : 23 ∉ T := notMem_of_inv_no2 c hIf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hn47 : 47 ∉ T := notMem_of_inv c hIf (by decide) (by decide) (by decide) (by decide) (by decide)
    have h61 : 61 ∈ T := mem_of_inv_top hIf (by decide)
    rcases Finset.mem_union.mp h61 with h61U | h61V
    · have h31U : 31 ∈ U := hedgeU 61 h61U 31 (by decide) (by decide) (by decide)
      exact Or.inr (Or.inr (Or.inl ⟨hn23, h31U, hn47, h61U⟩))
    · have h31V : 31 ∈ V := hedgeV 61 h61V 31 (by decide) (by decide) (by decide)
      exact Or.inr (Or.inr (Or.inr ⟨hn23, h31V, Or.inr h61V⟩))

end H3R1H2Split
end

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1_H2_R1

/-- Regime 1: `23 ∉ U ∪ V`, `31 ∈ U`, `47 ∈ U`, and `1 ≤ b`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) →
    ¬ K.Prime → Squarefree K → (q + 2 * p) * (q + 4 * p) ≤ K →
    2048 * (2 ^ a * 3 ^ b) < 2187 * q → (2 ^ a * 3 ^ b) ^ 3 < 2 ^ (p - 1) →
    23 ∉ U ∪ V → 31 ∈ U → 47 ∈ U → 1 ≤ b → p ≤ L

/-- Regime 2: `23 ∉ U ∪ V`, `31 ∈ U`, `47 ∈ V`, and `b ≤ 5`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) →
    ¬ K.Prime → Squarefree K → (q + 2 * p) * (q + 4 * p) ≤ K →
    2048 * (2 ^ a * 3 ^ b) < 2187 * q → (2 ^ a * 3 ^ b) ^ 3 < 2 ^ (p - 1) →
    23 ∉ U ∪ V → 31 ∈ U → 47 ∈ V → b ≤ 5 → p ≤ L

/-- Regime 3: `23 ∉ U ∪ V`, `31 ∈ U`, `47 ∉ U ∪ V`, and `61 ∈ U`. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) →
    ¬ K.Prime → Squarefree K → (q + 2 * p) * (q + 4 * p) ≤ K →
    2048 * (2 ^ a * 3 ^ b) < 2187 * q → (2 ^ a * 3 ^ b) ^ 3 < 2 ^ (p - 1) →
    23 ∉ U ∪ V → 31 ∈ U → 47 ∉ U ∪ V → 61 ∈ U → p ≤ L

/-- Regime 4: `23 ∉ U ∪ V`, `31 ∈ V`, and `47 ∈ U ∪ V ∨ 61 ∈ V`. -/
def H4 : Prop :=
  ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) →
    ¬ K.Prime → Squarefree K → (q + 2 * p) * (q + 4 * p) ≤ K →
    2048 * (2 ^ a * 3 ^ b) < 2187 * q → (2 ^ a * 3 ^ b) ^ 3 < 2 ^ (p - 1) →
    23 ∉ U ∪ V → 31 ∈ V → (47 ∈ U ∪ V ∨ 61 ∈ V) → p ≤ L

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1.H2 := by
  rintro ⟨L1, h1⟩ ⟨L2, h2⟩ ⟨L3, h3⟩ ⟨L4, h4⟩
  refine ⟨max (2^66) (max (max L1 L2) (max L3 L4)), ?_⟩
  intro p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb U V hd hqU hpr hu hv hK hsq hspace hsmall hpow3
  by_cases hp66 : p ≤ 2^66
  · exact hp66.trans (le_max_left _ _)
  · push Not at hp66
    rcases H3R1H2Split.union_split hp66 hqp hqK hseed hthree ha hb hd hpr hqU hu hv with
      ⟨hn23, h31U, h47U, h1b⟩ |
      ⟨hn23, h31U, h47V, hb5⟩ |
      ⟨hn23, h31U, hn47, h61U⟩ |
      ⟨hn23, h31V, h47_61⟩
    · have := h1 p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb U V hd hqU hpr hu hv hK hsq hspace hsmall hpow3 hn23 h31U h47U h1b
      exact this.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · have := h2 p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb U V hd hqU hpr hu hv hK hsq hspace hsmall hpow3 hn23 h31U h47V hb5
      exact this.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · have := h3 p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb U V hd hqU hpr hu hv hK hsq hspace hsmall hpow3 hn23 h31U hn47 h61U
      exact this.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · have := h4 p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb U V hd hqU hpr hu hv hK hsq hspace hsmall hpow3 hn23 h31V h47_61
      exact this.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1_H2_R1
