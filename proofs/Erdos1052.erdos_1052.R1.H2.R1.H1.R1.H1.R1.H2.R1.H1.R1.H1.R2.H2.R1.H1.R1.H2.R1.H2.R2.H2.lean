import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2

/-! Exhaustive certificate for the k = 3 (9^3 = 3^6) ternary balance case via SharpCheck (9, 6, 66). -/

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
`weight X ≤ weight K · ((N+2)/N)^#(tops K) · ((N+2)/(N-2))^(2k - spent K)`.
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

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
def envelope (k N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
def Gap (k : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope k N K

/-- The finite certificate for one `k` (search half). -/
def Finite (k B : ℕ) : Prop := ∀ X : Finset ℕ, Data k B X → Gap k X → False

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

/-- Same body as `SparseCard.chainWeight`. -/
def chainWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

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

/-- The coarse Graham envelope for every `Data` set. -/
theorem gap {k B : ℕ} (hk : 1 ≤ k) {X : Finset ℕ} (c : Data k B X) : Gap k X := by
  classical
  intro K hK N hN hmiss
  have hsplit : spent (X \ K) + spent K = spent X := Finset.sum_sdiff hK
  have hbudget := c.budget
  have hleaf : ∀ F ⊆ X \ K, (∀ p ∈ F, IsLeaf p) →
      (∏ p ∈ F, chainWeight p) ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K) := by
    intro F hF hform
    have h1 : ∑ p ∈ F, (p+1).factorization 3 ≤ spent (X \ K) := Finset.sum_le_sum_of_subset hF
    have h := budget_leaf_bound (m := 2*k - 1 - spent K) hN (fun p hp => hmiss p (hF hp)) hform
      (by omega)
    rwa [show 2*k - 1 - spent K + 1 = 2*k - spent K by omega] at h
  have hbound := partial_weight_of_leaf_bound (P := X) (S := ({3} : Finset ℕ)) (K := K)
    (T := tops K) (Y := fun _ => N+1) (C := (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K))
    (fun r hr => ⟨(c.prime r hr).1, by have := (c.prime r hr).2; omega⟩) hK (fun _ _ => by omega)
    (fun r hr t ht ht2 ht3 hd => (c.closed r hr t ht ht2 (by simpa using ht3) hd).1)
    c.unique
    (fun r hr t ht hd => ⟨Finset.mem_filter.mpr ⟨ht, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2
        ((c.unique t (hK ht) r (Finset.mem_sdiff.mp hr).1 u (hK hu) hd hdu).symm ▸ hu)⟩,
      hmiss r hr⟩)
    hleaf
  have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
  rw [Finset.prod_const, chain] at hbound
  calc weight X ≤ _ := hbound
    _ = weight K * envelope k N K := by unfold weight envelope; ring

/-- A prime `q ≠ 3` dividing `2^p+1` (`p` prime) exceeds `p`: the order of `2` mod `q` divides
`2p`, it is not `1` or `2` (else `q ∣ 3`), so `p` divides it and it divides `q-1`.
(Order argument as in PR #56545.) -/
theorem lt_of_dvd_two_pow_add_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ 2^p+1) : p < q := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^p := dvd_pow_self 2 hp.ne_zero
    omega
  have hz : ((2^p+1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q)^p = -1 := by linear_combination hz
  have hone : (2 : ZMod q)^(2*p) = 1 := by rw [pow_mul', hneg]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have ho : orderOf (2 : ZMod q) ∣ 2*p := orderOf_dvd_of_pow_eq_one hone
  have hpo : p ∣ orderOf (2 : ZMod q) := by
    by_contra hpo
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpo).symm
    have h4 : (2 : ZMod q)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right ho)
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h4
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
  have hcard := ZMod.orderOf_dvd_card_sub_one h2ne
  have hle : p ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) (hpo.trans hcard)
  have := hq.two_le
  omega

/-- A solution of the balance with `B < p` is a `Data k B` set. -/
theorem extract {p k B : ℕ} (hp : p.Prime) (h400 : 400 < p) (hp3 : p % 3 = 2) (hk4 : k ≤ 4)
    (hB : B < p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) : Data k B T := by
  classical
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h9 : (9:ℕ)^k = 3^(2*k) := by rw [pow_mul]; norm_num
  -- `facts` on the balance with the binary factor `2^(3k+1)` moved to the left
  have hpow : 2^(p+1) = 2^(p-3*k) * 2^(3*k+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(3*k+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 9^k * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 9^k → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow (h9 ▸ hd)))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2.1; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  -- the reserved prime `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3`
  obtain ⟨d, s, dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at s
  change d%3 = p%3 at dm
  obtain ⟨r, rp, rd, rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans hp3)
  have rSeed : r ∣ 2^p+1 := rd.trans ⟨3, by rw [Nat.add_comm, s, Nat.mul_comm]⟩
  have r3 : r ≠ 3 := by omega
  have r2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^p := dvd_pow_self 2 hp.ne_zero
    omega
  have rbig : p < r := lt_of_dvd_two_pow_add_one hp rp r3 rSeed
  have rT : r ∈ T := by
    have inRight : r ∣ 2^(p-3*k)*9^k*(∏ q ∈ T, q) := E ▸ dvd_mul_of_dvd_left rSeed _
    have no2 : ¬ r ∣ 2^(p-3*k) := fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
    have no9 : ¬ r ∣ 9^k := fun h => r3 (Finset.mem_singleton.mp (hK r rp h))
    have inProd := (rp.dvd_mul.mp inRight).resolve_left (fun h => (rp.dvd_mul.mp h).elim no2 no9)
    obtain ⟨q, hq, dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp inProd
    exact ((Nat.prime_dvd_prime_iff_eq rp (hT q hq).1).mp dq) ▸ hq
  have r3d : 1 ≤ (r+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hcap : spent (T.filter (· ≤ B)) + (r+1).factorization 3 ≤ spent T := by
    have hnot : r ∉ T.filter (· ≤ B) := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hsub : insert r (T.filter (· ≤ B)) ⊆ T := Finset.insert_subset rT (Finset.filter_subset _ _)
    have := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
    rw [Finset.sum_insert hnot] at this
    unfold spent
    omega
  -- the ternary count `v₃(2^p+1) + spent T = 2k`
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2.1
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp ⟨d, by rw [Nat.add_comm]; exact s⟩
  have hcount : (2^p+1).factorization 3 + spent T = 2*k := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity), h9] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  -- the weight window: `(2^p+1) · weight T = (9/8)^k · 2^p`
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-3*k) * 9^k * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-3*k) * 8^k := by
    rw [show (8:ℚ)^k = 2^(3*k) by rw [pow_mul]; norm_num, ← pow_add]
    congr 1
    omega
  have key : ((2:ℚ)^p+1) * weight T = target k * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p, div_pow]
    field_simp
  have ht : 0 < target k := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB.trans Nat.lt_two_pow_self
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩, fun r hr => (hT r hr).2.2,
    fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2.1; omega)
      (hn3 (by have := (hT t ht).2.1; omega)) r hr u hu hd hd',
    by omega, by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target k) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target k) = target k * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

end TernaryStructure

end

section -- BalanceProfile

/- Finite reduction for a general balance with terminal exponents `s` and `v`.
The seven-threes branch of 45425 uses `(s,v)=(11,7)`. -/

open scoped BigOperators

namespace BalanceProfile

open TernarySupport (weight tops spent excluded)
open TernaryStructure (IsLeaf chainWeight partial_weight_of_leaf_bound budget_leaf_bound lt_of_dvd_two_pow_add_one)

def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  cap : spent (X.filter (· ≤ B)) ≤ v - 2
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
def envelope (v N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
def Gap (v : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope v N K

/-- The finite certificate for a terminal pair `(s,v)`. -/
def Finite (s v B : ℕ) : Prop := ∀ X : Finset ℕ, Data s v B X → Gap v X → False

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

/-- The coarse Graham envelope for every `Data` set. -/
theorem gap {s v B : ℕ} (hv : 1 ≤ v) {X : Finset ℕ} (c : Data s v B X) : Gap v X := by
  classical
  intro K hK N hN hmiss
  have hsplit : spent (X \ K) + spent K = spent X := Finset.sum_sdiff hK
  have hbudget := c.budget
  have hleaf : ∀ F ⊆ X \ K, (∀ p ∈ F, IsLeaf p) →
      (∏ p ∈ F, chainWeight p) ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K) := by
    intro F hF hform
    have h1 : ∑ p ∈ F, (p+1).factorization 3 ≤ spent (X \ K) := Finset.sum_le_sum_of_subset hF
    have h := budget_leaf_bound (m := v - 1 - spent K) hN (fun p hp => hmiss p (hF hp)) hform
      (by omega)
    rwa [show v - 1 - spent K + 1 = v - spent K by omega] at h
  have hbound := partial_weight_of_leaf_bound (P := X) (S := ({3} : Finset ℕ)) (K := K)
    (T := tops K) (Y := fun _ => N+1) (C := (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))
    (fun r hr => ⟨(c.prime r hr).1, by have := (c.prime r hr).2; omega⟩) hK (fun _ _ => by omega)
    (fun r hr t ht ht2 ht3 hd => (c.closed r hr t ht ht2 (by simpa using ht3) hd).1)
    c.unique
    (fun r hr t ht hd => ⟨Finset.mem_filter.mpr ⟨ht, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2
        ((c.unique t (hK ht) r (Finset.mem_sdiff.mp hr).1 u (hK hu) hd hdu).symm ▸ hu)⟩,
      hmiss r hr⟩)
    hleaf
  have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
  rw [Finset.prod_const, chain] at hbound
  calc weight X ≤ _ := hbound
    _ = weight K * envelope v N K := by unfold weight envelope; ring

/-- A solution of the balance with `B < p` is a `Data s v B` set. -/
theorem extract {p s v B : ℕ} (hp : p.Prime) (h400 : 400 < p) (hp3 : p % 3 = 2) (hs : s ≤ p)
    (hB : B < p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-s)*3^v*(∏ r ∈ T, r)) : Data s v B T := by
  classical
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  -- Match the merged balance lemma by moving a binary factor to the left.
  have hpow : 2^(p+1) = 2^(p-s) * 2^(s+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(s+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 3^v * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2.1; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  -- the reserved prime `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3`
  obtain ⟨d, hsource, dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at hsource
  change d%3 = p%3 at dm
  obtain ⟨r, rp, rd, rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans hp3)
  have rSeed : r ∣ 2^p+1 := rd.trans ⟨3, by rw [Nat.add_comm, hsource, Nat.mul_comm]⟩
  have r3 : r ≠ 3 := by omega
  have r2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^p := dvd_pow_self 2 hp.ne_zero
    omega
  have rbig : p < r := lt_of_dvd_two_pow_add_one hp rp r3 rSeed
  have rT : r ∈ T := by
    have inRight : r ∣ 2^(p-s)*3^v*(∏ q ∈ T, q) := E ▸ dvd_mul_of_dvd_left rSeed _
    have no2 : ¬ r ∣ 2^(p-s) := fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
    have no9 : ¬ r ∣ 3^v := fun h => r3 (Finset.mem_singleton.mp (hK r rp h))
    have inProd := (rp.dvd_mul.mp inRight).resolve_left (fun h => (rp.dvd_mul.mp h).elim no2 no9)
    obtain ⟨q, hq, dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp inProd
    exact ((Nat.prime_dvd_prime_iff_eq rp (hT q hq).1).mp dq) ▸ hq
  have r3d : 1 ≤ (r+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hcap : spent (T.filter (· ≤ B)) + (r+1).factorization 3 ≤ spent T := by
    have hnot : r ∉ T.filter (· ≤ B) := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hsub : insert r (T.filter (· ≤ B)) ⊆ T := Finset.insert_subset rT (Finset.filter_subset _ _)
    have := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
    rw [Finset.sum_insert hnot] at this
    unfold spent
    omega
  -- the ternary count `v₃(2^p+1) + spent T = v`
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2.1
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp ⟨d, by rw [Nat.add_comm]; exact hsource⟩
  have hcount : (2^p+1).factorization 3 + spent T = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  -- the weight window: `(2^p+1) · weight T = (3^v/2^s) · 2^p`
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-s) * 3^v * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-s) * 2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have key : ((2:ℚ)^p+1) * weight T = target s v * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p]
    field_simp
  have ht : 0 < target s v := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB.trans Nat.lt_two_pow_self
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩, fun r hr => (hT r hr).2.2,
    fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2.1; omega)
      (hn3 (by have := (hT t ht).2.1; omega)) r hr u hu hd hd',
    by omega, by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) = target s v * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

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

/-- The search envelope stays above the floor `3^v / (2^s (1 + 2^-bits))`. -/
def Gap (s v bits : ℕ) (X : Finset ℕ) : Prop :=
  ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N → N < 2^bits → (∀ p ∈ X \ K, N < p) →
    (3:ℚ)^v * 2^bits < 2^s * (2^bits + 1) *
      (weight K * (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))

/-- The least-step interface. -/
structure Steps (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  upper : 2^s * weight X < 3^v
  least : ∀ K ⊆ X, ∀ p ∈ X \ K, (∀ t ∈ K, t < p) → (∀ t ∈ X \ K, p ≤ t) → p < 2^bits →
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 2 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t

/-- What the kernel certificate proves for one `(s, v, bits)`. -/
def Finite (s v bits : ℕ) : Prop := ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X → False

/-- The raw facts of the balance for `p > 2^bits`. -/
structure Data (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  closed : ∀ p ∈ X, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p+1 → r ∈ X ∧ ¬ r*r ∣ p+1
  unique : ∀ t ∈ X, ∀ p ∈ X, ∀ u ∈ X, t ∣ p+1 → t ∣ u+1 → p = u
  /-- `v₃(2^p+1) = 1`, so the shifts of `X` spend `v - 1`. -/
  three : spent X + 1 = v
  /-- `r₀ ≡ 2 (mod 3)` divides `2^p+1`, so `r₀ ≥ 2p+1 > 2^bits`. -/
  seed : ∃ r ∈ X, 2^bits < r ∧ 3 ∣ r+1
  upper : 2^s * weight X < 3^v

theorem Data.least_shift {s v bits : ℕ} {X K : Finset ℕ} (c : Data s v bits X) (hK : K ⊆ X)
    {p : ℕ} (hp : p ∈ X \ K) (hlt : ∀ t ∈ K, t < p) (hmin : ∀ t ∈ X \ K, p ≤ t)
    (hbits : p < 2^bits) :
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 2 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t := by
  classical
  let n := p+1
  obtain ⟨hpX, hpK⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpp, hp3, -⟩ := c.prime p hpX
  have hn : n ≠ 0 := by omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hpp.odd_of_ne_two (by omega)).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed p hpX t hpr ht2 ht3 hd
    have hle : t ≤ n := Nat.le_of_dvd (by omega) hd
    have htp : t < p := by
      rcases Nat.lt_or_ge t p with h | h
      · exact h
      · exfalso
        rcases Nat.eq_or_lt_of_le hle with h' | h'
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (h' ▸ h2d); omega
        · have : t = p := by omega
          subst this
          exact hpr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl t)).mp hd))
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      hpK ((c.unique t htX p hpX u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt2 : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors, ← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  have hj : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn h2d
  have hshift : p+1 = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t := by
    by_cases h3A : 3 ∈ A
    · rw [← Finset.mul_prod_erase _ _ h3A] at hself
      change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
      rw [← hprod, mul_assoc]; exact hself.symm
    · have hUA : U = A := Finset.erase_eq_of_notMem h3A
      have h3 : n.factorization 3 = 0 := by
        by_contra h0
        exact h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
          ⟨Nat.prime_three, Nat.dvd_of_factorization_pos h0, hn⟩⟩)
      rw [h3, pow_zero, mul_one, ← hprod, hUA]; exact hself.symm
  refine ⟨_, n.factorization 3, hj, ?_, U, fun t hm => (ht hm).1, hshift⟩
  -- the budget: `K`, `p` and `r₀` are disjoint parts of `X`
  obtain ⟨r, hrX, hrbig, hr3⟩ := c.seed
  have hrK : r ∉ K := fun h => by have := hlt r h; omega
  have hrp : r ≠ p := by omega
  have hr1 : 1 ≤ (r+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) hr3
  have hsub : insert r (insert p K) ⊆ X :=
    Finset.insert_subset hrX (Finset.insert_subset hpX hK)
  have hle := Finset.sum_le_sum_of_subset (f := fun q => (q+1).factorization 3) hsub
  rw [Finset.sum_insert (by simp [hrp, hrK]), Finset.sum_insert hpK] at hle
  have := c.three
  unfold spent at this ⊢
  change (r+1).factorization 3 + (n.factorization 3 + ∑ x ∈ K, (x+1).factorization 3) ≤
    ∑ x ∈ X, (x+1).factorization 3 at hle
  omega

theorem Data.steps {s v bits : ℕ} {X : Finset ℕ} (c : Data s v bits X) : Steps s v bits X :=
  ⟨c.prime, c.upper, fun _ hK _ hp hlt hmin hbits => c.least_shift hK hp hlt hmin hbits⟩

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

theorem root_inv {s v bits : ℕ} {X : Finset ℕ} (c : Steps s v bits X) : Inv X 1 1 [] 3 0 := by
  have hK : Kset X 3 = ∅ := by
    ext x
    simp only [Kset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx; exact (c.prime x hx).2.1
  refine ⟨one_pos, ?_, List.nodup_nil, ?_, Nat.zero_le _⟩
  · rw [hK]; simp [weight]
  · intro t; rw [hK]; simp [tops]

def Refuted (s v bits : ℕ) (st : State) : Prop :=
  ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

theorem finite_of_refuted {s v bits : ℕ} (h : Refuted s v bits (1, 1, [], 3, 0)) :
    Finite s v bits :=
  fun X c gap => h X c gap (root_inv c)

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
def tnum : Nat := 3 ^ C.v
def tden : Nat := 2 ^ C.s
/-- The floor `3^v·B / (2^s·(B+1))`. -/
def lnum : Nat := 3 ^ C.v * 2 ^ C.bits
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
      (den:ℚ) * ((3:ℚ)^C.v * (2:ℚ)^C.bits) * ((C.P:ℚ)-m) := by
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
  · change (2:ℚ)^s * weight X < 3^v
    have hu : weight X < (3:ℚ)^v / 2^s := c.window.2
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
    have hupper : weight X < (3 : ℚ) ^ C.v / 2 ^ C.s := c.window.2
    rw [run] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun
    -- the prefix already reaches the target
    by_cases h1 : C.tnum * den ≤ num * C.tden
    · have h1q : ((3 ^ C.v * den : ℕ) : ℚ) ≤ ((num * 2 ^ C.s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ weight K := by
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
          have hmq : (p : ℚ) * (3 ^ C.v * den - num * 2 ^ C.s) ≤ num * 2 ^ C.s := by
            have : ((p * (C.tnum * den - num * C.tden) : ℕ) : ℚ) ≤ ((num * C.tden : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [Cfg.tnum, Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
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
def Refuted (C : Cfg) (st : TernaryCheck.State) : Prop :=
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

theorem finite_of_sharp_frontier {s v bits : ℕ} (hv : 2 ≤ v)
    (hr : SharpCheck.Refuted (sharpCfg s v bits) (1,1,[],3,0)) : Finite s v (2^bits) :=
  SharpCheck.finite_of_refuted (C := sharpCfg s v bits) (fun _ c => sharp_cuts c hv) hr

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
  { P := Nat.pow 2 (Nat.add bits 40), B := Nat.pow 2 bits, tnum := Nat.pow 3 v,
    tden := Nat.pow 2 s, lnum := Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits),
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
section -- SharpBranch

/- Store each certified state once, including the proof needed by its parent. -/

namespace SharpCheck

abbrev ProvedState (C : Cfg) := {st : TernaryCheck.State // Refuted C st}

def proveBranch {C : Cfg} (hv : 2 ≤ C.v) (st : TernaryCheck.State) (children : List (ProvedState C))
    (check : run C (children.map Subtype.val) 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) :
    ProvedState C := by
  refine ⟨st, refuted_of_run hv (fr := children.map Subtype.val) ?_ check⟩
  intro t ht
  obtain ⟨child, _, rfl⟩ := List.mem_map.mp ht
  exact child.property

end SharpCheck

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
section -- SharpTab_9_6_66
namespace SharpCheck
def tab_9_6_66 : List (List (Nat × Nat) × Nat) := [
  ([(5, 40196665054880803987040399683084), (11, 20421315691320425323691829679218), (23, 12596311986207898153959093843563), (31, 9003070284820225677617821547828), (47, 4946588364089891592828371290623), (53, 3387847626031476180617610312161), (71, 3072499976715441335677381057986), (107, 2185927056926192007346662087804), (127, 1693343073689358422011986366952), (191, 932752713552420781113964443725), (383, 577888795525567673966584873576), (431, 278142247346600930071010261472), (647, 167076101007159997555616242202), (863, 146682185100710473619500299432), (1151, 126069719286090814647198461893), (2591, 54396047653539606311464846168), (6143, 48087138416292631280867827902), (6911, 31044830542130562829756551085), (8191, 21067950818112090688347312896), (27647, 5222318315259223169638522827), (73727, 2640984085193782077904423054), (131071, 1626178917187001210579708875), (165887, 883414893615773045640234340), (294911, 701546579259946128420547250), (442367, 591505575710208067238095173), (524287, 377017159238952341077200449), (786431, 129429151381876286097375603), (10616831, 9215260935232900896655257), (18874367, 5635265512500330348593522), (169869311, 666215139242041745152818), (2147483647, 60656174004135190762478), (7247757311, 15321455768586596710995), (10871635967, 8955006139829000941418), (51539607551, 2010696073363792173470), (824633720831, 144294600030542510311), (3710851743743, 29924786773543290292), (7421703487487, 16807102098905386919), (26388279066623, 5022582993960869710), (79164837199871, 1333235938437563829), (108086391056891903, 971088669651766), (2305843009213693951, 70368744177666), (55340232221128654847, 28147497671067)], 26388279066624),
  ([(5, 38130864076731096809832910911366), (11, 19914255451229133558695101885962), (23, 11632271529738034802249974277505), (31, 8370809985447133477905369981204), (47, 4314328064716799393115919723999), (53, 2880787385940184415620882518905), (71, 2755587326658383980905158745537), (107, 1678866816834900242349934294548), (127, 1618565382032376829848181399017), (191, 857975021895439188950159475790), (383, 425692473461129016117236650469), (431, 260976145468510319194362561127), (863, 129516083222619862742852599087), (1151, 125945925282162272221662038365), (6143, 35322601122327816937194791466), (6911, 30921036538202020404220127557), (8191, 20944156814183548262810889368), (27647, 5098524311330680744102099299), (73727, 2434660745312880967374724580), (131071, 1444308713884576747455425201), (294911, 701544690313348582515950666), (442367, 467711571781665641701671645), (524287, 377015270292354795172603865), (786431, 129427262435278740192779019), (18874367, 5635147453333860560952075), (2147483647, 58767227406589286165894), (7247757311, 13432509171040692114411), (51539607551, 2010695168245820188266), (824633720831, 121749475817887576886), (3710851743743, 26235433560754868864), (7421703487487, 13117748886116965491), (26388279066623, 5021677875988884506), (79164837199871, 1333229781172448282), (108086391056891903, 966690623140662), (2305843009213693951, 65970697666562), (55340232221128654847, 23749451159963)], 21990232555520),
  ([(5, 33905362075970332133779187049007), (11, 17848454473079426381487613114244), (23, 11125211289646743037253246484249), (31, 7406769528977270126196250415146), (47, 3350287608246936041406800157941), (71, 2248527086567092215908430952281), (127, 1601399280154286218971533698672), (191, 840808920017348578073511775445), (383, 350914781804147423953431682534), (1151, 108779823404071661345014338020), (6143, 34125925751018611606745793613), (8191, 18156499244237206060547091121), (73727, 2310866741384338541838301052), (131071, 1320514709956034321919001673), (294911, 577750686384806156979527138), (524287, 371429235450502592354425248), (786431, 123841227593426537374600402), (18874367, 5633258506736314656355491), (2147483647, 47341724050581625818321), (51539607551, 2007005815033031766838), (824633720831, 121748570699915591682), (26388279066623, 3690309348099935439), (79164837199871, 1332324663200463078), (108086391056891903, 962292576629558), (2305843009213693951, 61572651155458), (55340232221128654847, 19351404648859)], 17592186044416),
  ([(5, 25116317914387941612337331647294), (11, 13622952472318661705433889251885), (23, 9059410311497035860045757712531), (31, 6899709288885978361199522621890), (47, 2843227368155644276410072364685), (127, 1284486630097228864199311386223), (191, 523896269960291223301289462996), (383, 333748679926056813076783982189), (6143, 34002131747090069181209370085), (8191, 16959823872928000730098093268), (131071, 1114191370075133211389303199), (524287, 371427346503905046449828664), (786431, 123839338646828991470003818), (2147483647, 47223664884111838176874), (51539607551, 1888946648563244125391), (824633720831, 118059217487127170254), (26388279066623, 3689404230127950235), (108086391056891903, 956135311514011), (2305843009213693951, 57174604644354), (55340232221128654847, 14953358137755)], 13194139533312),
  ([(31, 4833908310736271183992033850172), (127, 777426390005937099202583592967), (8191, 16836029868999458304561669740), (131071, 990397366146590785852879671), (524287, 247633342575362620913405136), (2147483647, 45334718286565933580290), (2305843009213693951, 51017339528807)], 8796093022208)
]
theorem tab_9_6_66_ok : tablesOf 6 66 = tab_9_6_66 := by decide +kernel
end SharpCheck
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
private def rows61 : Tree :=
  (t 61 [487, 1951, 31231, 499711, 7995391, 31981567, 2046820351, 33535104647167] (t 23 [367, 1471, 94207, 1618481116086271] (t 11 [43, 738197503, 12384898975268863, 198158383604301823] (t 3 [5, 11, 23, 47, 191, 383, 6143, 786431, 51539607551, 824633720831, 26388279066623, 108086391056891903, 55340232221128654847] (t 1 [31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951] z z) (t 5 [19, 79, 1279, 5119, 20479, 81919, 1310719, 21474836479, 1407374883553279, 90071992547409919] z z)) (t 19 [37, 151, 607, 39845887, 41781441855487, 10696049115004927] (t 15 [29, 59, 239, 479, 15359, 245759, 1966079, 32212254719, 32985348833279] z z) z)) (t 43 [5503, 92341796863] (t 33 [131, 263, 2111, 8447, 33791, 138412031, 1133871366143, 145135534866431, 290271069732863, 2322168557862911, 2377900603251621887] (t 31 [61, 991, 3967, 63487, 253951, 260046847, 266287972351, 1065151889407, 4260607557631, 4362862139015167] z z) (t 37 [73] z z)) (t 55 [109, 439, 1759, 7039, 1802239, 472446402559, 120946279055359, 7926335344172072959] (t 47 [751, 770047] z z) z))) (t 131 [523, 2146303, 2250562863103, 36009005809663, 576144092954623] (t 93 [743, 1487, 11903, 95231, 3047423, 24379391, 48758783, 1560281087, 12482248703, 51127290691583] (t 73 [9343, 149503, 38273023] (t 69 [137, 1103, 2207, 8831, 35327, 141311, 565247, 9043967, 36175871, 578813951, 37044092927, 9483287789567, 38843546786070527] z z) (t 79 [157, 631, 10111, 2588671, 694891348754431, 11385099857992613887] z z)) (t 129 [257, 1031, 2063, 4127, 33023, 66047, 528383, 8454143, 34628173823, 290482175965396991, 9295429630892703743] (t 127 [4261412863] z z) z)) (t 157 [313, 5023, 1348619730943] (t 151 [4831] (t 141 [281, 563, 18047, 144383, 288767, 1155071, 38757784879103, 9921992929050623] z z) z) (t 191 [] (t 183 [2927, 374783, 767557631, 392989507583, 824158731808800767, 13186539708940812287] z z) z))))
private def rows547 : Tree :=
  (t 547 [1093] (t 341 [349183, 5586943, 89391103, 93733366267903] (t 263 [1051, 16831, 17649631231] (t 253 [] (t 235 [1879, 120319, 7700479] z z) (t 257 [4111, 16447, 263167, 16842751, 4311744511] z z)) (t 313 [2503, 40063, 164102143, 42010148863] (t 283 [579583, 10196149556366802943] z z) z)) (t 487 [15583, 261456134143] (t 381 [761, 1523, 48767, 195071, 780287, 49938431, 799014911, 51136954367, 214483932253519871] (t 367 [733, 11743, 12314476543, 12912664556601343] z z) (t 383 [1531, 98047, 1568767, 25100287, 105278238359551, 26951229020045311, 1724878657282899967] z z)) (t 523 [66943, 17137663, 4387241983, 70195871743, 287522290663423] (t 517 [1033, 4235263, 67764223, 4440996184063, 71055938945023] z z) z))) (t 761 [3191865343, 817117528063, 209182087184383] (t 671 [2683, 42943, 175898623] (t 631 [82706431] (t 607 [1213, 19423, 1272971263, 20367540223] z z) (t 635 [2539, 10159, 40639, 10403839, 665845759, 170456514559, 681826058239, 43636867727359, 174547470909439, 2792759534551039, 44684152552816639] z z)) (t 751 [6007, 6152191, 1574961151, 1612760219647, 412866616229887] (t 733 [384303103] z z) z)) (t 991 [7927, 2029567, 139470850960130047] (t 893 [3571, 936378367, 251357154202615807] (t 859 [6871, 27487, 1759231, 28147711, 115293028351, 472240244129791, 7555843906076671, 120893502497226751] z z) z) (t 1033 [8263, 2326109207536861183] (t 1031 [65983] z z) z))))
private def rows1951 : Tree :=
  (t 1951 [15607, 249727, 3995647, 255721471, 4091543551, 16366174207, 261858787327, 1047435149311, 16758962388991, 4393261436499918847] (t 1461 [5843, 46751, 93503, 1568736804863, 200798311022591, 3212772976361471, 205617470487134207] (t 1333 [10663, 2729983, 2862595702783, 45801531244543] (t 1213 [635961343, 2604897665023] (t 1103 [] z z) (t 1279 [2557, 40927, 2619391, 10477567, 2746631585791, 2812550743851007] z z)) (t 1457 [5827, 23311, 1491967, 400497110417407, 1640436164269703167] (t 1397 [5722111, 366215167, 1500017328127] z z) z)) (t 1531 [3061, 48991, 195967, 3135487, 3210739711, 51371835391, 55160088236033835007] (t 1487 [6090751, 97452031, 24947720191, 6386616369151, 6539895162011647, 104638322592186367, 6696852645899927551] (t 1471 [12050431] z z) (t 1523 [6091, 24952831, 25551699967] z z)) (t 1759 [3517, 14071, 900607, 15472327626063871] (t 1727 [6907, 27631, 110527, 1810890751, 463588032511, 7595426324676607] z z) z))) (t 2539 [5077, 324991, 1331167231, 1363115245567, 22333280183386111, 89333120733544447] (t 2111 [8443, 2266668990463] (t 2063 [528127, 2112511, 2163212287, 8860517531647, 35442070126591, 141768280506367, 2322731507816333311] (t 2021 [2069503, 529793023, 135627014143, 34720515620863, 142215231983058943, 2275443711728943103] z z) (t 2101 [4201, 67231, 268927, 4302847, 17211391, 275382271, 72189810311167, 288759241244671, 1182757852138176511] z z)) (t 2503 [20023, 82018303] (t 2435 [9739, 38959, 2553282559, 163410083839] z z) z)) (t 2683 [343423] (t 2623 [20983, 335743, 1375207423, 5906470911296405503] (t 2557 [5113, 20946943, 21964462751743] z z) z) (t 2921 [2991103] (t 2867 [11467, 183487, 46972927, 751566847, 3006267391, 12313671237631, 806988758229450751, 51647280526684848127] z z) z))))
private def rows5119 : Tree :=
  (t 5119 [2620927] (t 4191 [16763, 536447, 4291583, 8583167, 1098645503] (t 3967 [7933, 126943, 2031103, 519962623] (t 3511 [28087, 7190527, 123532330403889151] (t 3443 [220351, 881407, 14440988671, 236601158402047] z z) (t 3937 [7873, 32251903] z z)) (t 4127 [264127, 4327473151, 17725330030591] (t 4111 [8221, 32887, 8621391871, 8828305276927, 35313221107711] z z) z)) (t 5023 [] (t 4413 [70607, 18509463551, 37018927103, 77634317014007807, 310537268056031231] (t 4201 [34414591, 2202533887, 2255394701311] z z) (t 4831 [9661, 154591] z z)) (t 5113 [40903, 10471423, 2810901476409343, 44974423622549503, 11513452447372673023] (t 5077 [] z z) z))) (t 5969 [1602291236863, 410186556637183] (t 5827 [195521675263] (t 5461 [699007, 11184127, 183240753151, 187638531227647] (t 5357 [85711, 342847, 351076351, 92032559218687] z z) (t 5503 [2885156863] z z)) (t 5853 [749183, 95895551, 383582207, 49098522623] (t 5843 [23371, 93487, 373951, 5983231, 23932927, 100381975642111, 1606111610273791] z z) z)) (t 6121 [12241, 783487, 12535807, 3209166847, 52578989637631, 210315958550527, 841263834202111] (t 6091 [194911, 12474367, 3193438207, 51095011327, 3270080724991, 53577002598268927] (t 6007 [49209343, 3224983568383] z z) z) (t 7671 [245471, 981887, 3927551, 7855103, 251363327, 1005453311, 16087252991, 263573553020927, 8636778185389768703] (t 6143 [24571, 1572607, 25161727, 100646911, 1688574982356991, 27017199717711871] z z) z))))
private def rows9343 : Tree :=
  (t 9343 [306151423] (t 8221 [263071, 1052287, 4209151, 1077542911, 4310171647, 4413615767551, 70617852280831, 1129885636493311, 289250722942287871] (t 8063 [32251, 8256511, 2113667071, 8865362254757887, 35461449019031551, 36312523795488309247] (t 7927 [16624123903, 265985982463, 278906517548171263] (t 7873 [62983, 16123903] z z) (t 7933 [63463, 1015423] z z)) (t 8213 [33640447, 36121155995697151, 36988063739593883647] (t 8191 [16381, 262111, 1048447, 1125762467889151, 18012199486226431] z z) z)) (t 8447 [135151, 34598911, 35429285887, 580473419988991] (t 8263 [66103, 1057663, 69315067903, 72682116642504703] (t 8261 [8459263, 141922899329023] z z) (t 8443 [] z z)) (t 9271 [18541, 74167, 303792127, 19909320900607, 1274196537638911] (t 8831 [35323, 565183, 2314993663, 9482214047743] z z) z))) (t 11743 [98507423743] (t 10159 [357438036050444287] (t 10033 [80263, 1284223, 328761343, 5260181503, 88251201291812863] (t 9661 [] z z) (t 10111 [20707327, 88937296547545087] z z)) (t 11651 [] (t 10901 [] z z) z)) (t 14069 [57626623, 922025983] (t 12241 [24481, 97927, 391711, 1566847, 100278271, 1604452351, 6417809407, 1682390229450751] (t 11901 [23801, 24373247, 99832823807, 13399334791334068223] z z) z) (t 15493 [1983103] (t 14071 [118036103167, 472144412671] z z) z))))
private def rows19939 : Tree :=
  (t 19939 [39877, 638047, 2552191, 10704669114367, 42818676457471, 43846324692451327] (t 16841 [1077823] (t 16383 [131063, 262127, 2097023, 16776191, 1073676287, 8589410303, 17591112302591, 1125831187365887, 72053195991416831] (t 16181 [17374216454143] (t 15607 [499423] z z) (t 16381 [33548287, 144088799796789247, 2305420796748627967] z z)) (t 16753 [2144383] (t 16509 [132071, 33810431, 8655470591, 4431600943103, 141811230179327, 567244920717311, 2268979682869247, 37174963124129759231] z z) z)) (t 19177 [674730703547531263] (t 18047 [288751, 18480127, 1182728191, 75694604287, 1211113668607, 4844454674431, 19842886346473471] (t 17907 [146694143, 39377909437169663, 315023275497357311] z z) (t 18541 [2373247, 9492991, 151887871, 607551487, 2430205951, 155533180927, 2488530894847, 9954123579391, 2548255636324351, 10437655086384545791] z z)) (t 19835 [5077759, 21297669079039, 85190676316159] (t 19423 [155383, 636452863] z z) z))) (t 24257 [388111, 99356671, 416732086796287] (t 22889 [] (t 20479 [10994579406847, 175913270509567, 703653082038271] (t 20023 [160183, 2562943, 41007103, 176124170583670783] z z) (t 22793 [364687, 5835007, 1493762047] z z)) (t 23311 [745951] (t 23241 [743711, 12184977407, 12477416865791, 798554679410687] z z) z)) (t 24573 [196583, 1610416127, 412266528767, 1688643701833727, 108073196917358591, 55333476821687599103] (t 24571 [786271, 206116487167, 844253131440127, 13832243305515057151] (t 24481 [12534271, 200548351, 802193407] z z) z) (t 27515 [110059, 440239, 1760959, 115406274559, 1846500392959, 29544006287359, 30253062438256639] (t 27487 [54973, 879583, 14073343] z z) z))))
private def rows40639 : Tree :=
  (t 40639 [85226160127, 22341526520594431] (t 33023 [2113471] (t 29845 [238759, 955039, 4005728092159, 65629849061949439] (t 28029 [896927, 3587711, 940497174527, 246545691319468031] (t 27631 [221047, 57946406911, 3708570042367] z z) (t 28127 [112507, 7200511, 120804545134591, 483218180538367] z z)) (t 32887 [17656073682943] (t 31231 [1098843124706312191] z z) z)) (t 39751 [318007, 325640191, 20840972287, 83363889151] (t 34451 [137803, 2204863, 9031122943, 2311967473663] (t 33791 [2162623] z z) (t 36723 [146891, 37604351, 38506856447, 646037848109088767, 5168302784872710143] z z)) (t 40063 [5128063] (t 39877 [5226758143, 342540821725183] z z) z))) (t 46749 [93497, 11967743, 23935487, 382967807, 98039758847, 200785426120703, 401570852241407] (t 42943 [343543, 87947263, 23608163915792383] (t 40927 [81853] (t 40903 [87838523654143] z z) (t 40955 [163819, 2621119, 41937919, 167751679, 671006719] z z)) (t 45811 [91621, 5863807, 93820927, 96072630271, 6296215897505791] (t 43637 [2792767, 44684287, 183026843647, 2928429498367, 2998711806328831, 191917555605045247] z z) z)) (t 48767 [3121087, 3272697970687, 53619883551752191] (t 48641 [213925380346609663, 54764897368732073983] (t 46821 [24547688447, 196381507583, 392763015167, 25740116962050047] z z) z) (t 49143 [393143, 412241362943, 824482725887, 3377081245237247] (t 48991 [25083391, 102741573631, 26933087078187007] z z) z))))
private def rows70607 : Tree :=
  (t 70607 [282427, 18075391, 4627300351, 18509201407, 74036805631] (t 65659 [131317, 8404351, 8606056447, 577542671745155071] (t 62983 [] (t 56243 [230371327, 3685941247, 235900239871, 3864989530062847] (t 54997 [] z z) (t 61849 [] z z)) (t 63487 [] (t 63463 [] z z) z)) (t 67231 [537847, 8605567, 550756351, 35248406527, 9240158280876031, 37847688318468227071] (t 66103 [528823, 8461183, 34657009663, 8872194473983, 141955111583743] (t 66077 [] z z) (t 66943 [] z z)) (t 70097 [17944831, 71779327, 1148469247, 19268116643053567] (t 67573 [8649343] z z) z))) (t 81919 [655351, 167770111, 687186378751, 10994982060031] (t 80137 [656482303, 10503716863, 176223126630170623] (t 73443 [4700351, 150411263] (t 73327 [] z z) (t 78019 [2496607, 39945727, 2556526591] z z)) (t 81905 [327619, 20967679, 1341931519, 5367726079, 1374137876479, 1407117185515519] (t 81853 [10477183] z z) z)) (t 87263 [349051, 1396207, 22339327, 1429716991, 5718867967, 91501887487, 5856120799231, 95946683174617087] (t 85711 [47120120564154367] (t 83893 [10738303] z z) z) (t 93091 [744727, 190650367, 199911400275967, 51177318470647807, 52405574113943355391] (t 90101 [5766463, 23619436543] z z) z))))
private def rows131071 : Tree :=
  (t 131071 [4194271, 67108351, 68718952447, 1099503239167, 4611650834055299071, 73786413344884785151] (t 109951 [879607, 900718591, 3602874367, 57645989887, 944471898324991, 15111550373199871] (t 97927 [50138623, 205367803903, 841186524790783, 3445500005543051263] (t 94207 [] (t 93693 [374771, 749543, 11992703, 383766527, 1535066111, 25150523179007, 824132343529734143] z z) (t 95377 [190753, 3355779856716529663] z z)) (t 109093 [] (t 98047 [55195554083099377663] z z) z)) (t 125857 [16496328703] (t 120179 [1922863] (t 112507 [921657343, 235944280063, 63335810409571549183] z z) (t 120189 [961511, 30768383, 984588287] z z)) (t 130937 [2094991, 8581087231, 549189582847, 140592533209087, 575867016024424447] (t 126943 [16248703, 259979263, 4159668223] z z) z))) (t 140003 [2293809151, 36700946431, 9395442286591] (t 133477 [266953, 4478744920063, 71659918721023] (t 131623 [] (t 131191 [1049527, 4198111, 268679167] z z) (t 132071 [] z z)) (t 135151 [17299327, 4428627967, 70858047487, 74300048002777087] (t 134651 [137882623, 35297951743] z z) z)) (t 149503 [1254122061823] (t 143441 [573763] (t 141289 [282577, 1157439487] z z) z) (t 155383 [5091590143, 5338919226834943] (t 154591 [1236727] z z) z))))
private def rows189281 : Tree :=
  (t 189281 [793902055423] (t 182321 [764709699583] (t 171413 [2808430591, 179739557887, 184053307277311] (t 170581 [1397399551, 22358392831] (t 162433 [348822211395583] z z) (t 170593 [5589991423, 366345677963263] z z)) (t 180191 [720763, 2952249343, 193478613008383] (t 171677 [175797247] z z) z)) (t 186521 [782325776383] (t 185547 [25501385499869183] (t 185039 [2960623, 49671028342783, 794736453484543] z z) (t 186449 [] z z)) (t 188393 [790177513471] (t 186817 [5978143, 24486477823] z z) z))) (t 221047 [7073503, 1810817023] (t 195071 [12484543, 818187075583] (t 194437 [99551743] (t 190753 [1600152141823] z z) (t 194911 [24948607, 6540127895551, 26788363860180991] z z)) (t 196583 [3145327, 805203967, 3298115452927, 13509080895193087, 216145294323089407] (t 195967 [] z z) z)) (t 253921 [2130043731967, 136322798845951] (t 249727 [127860223, 2045763583] (t 247777 [7928863, 8314016497663, 544867385190907903] z z) z) (t 256667 [1026667, 16426687, 1051308031, 4205232127, 275594092740607] (t 253951 [507901, 8126431, 32505727, 33285865471, 8521181560831, 34084726243327, 2181422479572991, 8725689918291967] z z) z))))
private def rows293781 : Tree :=
  (t 293781 [1175123] (t 266827 [143251654836223] (t 263203 [2207906791423] (t 262111 [524221, 549686607871, 562879086460927] (t 262001 [268289023] z z) (t 263071 [2104567, 8418271, 8620310527, 2206799495167] z z)) (t 264149 [1134511316271103] (t 264127 [] z z) z)) (t 280961 [17981503, 287704063] (t 270281 [1081123, 17297983, 70852542463, 18138250870783, 74294275566731263] (t 268927 [537853] z z) (t 275617 [551233, 36125671423, 578010742783] z z)) (t 288751 [9921408813498367] (t 282427 [9037663] z z) z))) (t 335683 [42967423, 10999660543, 184543680873365503] (t 324739 [2597911, 10641047551] (t 317881 [10172191] (t 311239 [622477, 159354367, 10198679551, 2610861965311, 167095165779967, 10950748784555982847] z z) (t 318007 [162819583] z z)) (t 327619 [2620951, 10483807, 11527068799371051007] (t 324991 [649981, 170388881407, 11434604269521600511] z z) z)) (t 343543 [] (t 343541 [21986623, 5901989439340543, 24174548743538868223] (t 342847 [] z z) z) (t 366427 [11725663] (t 352213 [45083263, 2954576789503, 756371658113023] z z) z))))
private def rows507901 : Tree :=
  (t 507901 [266286399487] (t 393213 [402650111, 103078428671, 206156857343, 422209243840511, 432342265692684287] (t 388747 [] (t 384977 [98554111, 1576865791, 25229852671, 6458842284031] (t 376763 [1543221247, 6321034231807, 404546190835711, 26512339162609221631] z z) (t 388111 [776221, 3104887, 198712831, 794851327, 12717621247, 208365506527231] z z)) (t 393143 [105533520478207, 6754145310605311] (t 391711 [783421, 802224127, 51342344191, 52574560452607, 53836349903470591] z z) z)) (t 499711 [63963007, 67070075076607, 1073121201225727, 4292484804902911] (t 499423 [63926143] (t 440693 [1762771, 118297626411007] z z) (t 499651 [4093140991, 65490255871, 16765505503231, 67062022012927, 268248088051711, 274686042164953087, 4394976674639249407, 17579906698556997631, 70319626794227990527] z z)) (t 507811 [16249951, 266239213567, 272628954693631] (t 503809 [16121887, 17726203317702361087] z z) z))) (t 528823 [] (t 526363 [] (t 524221 [274842779647, 70359751589887] (t 524129 [8793425444863] z z) (t 524287 [1048573, 16777183, 281474439839743] z z)) (t 528383 [33816511, 2216198930431, 580963252419166207] (t 528127 [] z z) z)) (t 537853 [] (t 537847 [1075693] (t 533527 [69930450943] z z) z) (t 597943 [5259562249978118143] (t 538901 [2155603, 551834623, 2260314619903] z z) z))))
private def rows732401 : Tree :=
  (t 732401 [2929603, 11999657983, 191994527743] (t 671101 [21475231] (t 650113 [5200903, 5718454422946709503] (t 649351 [5194807, 340446937087, 87154415894527, 348617663578111] (t 638047 [20417503] z z) (t 649981 [20799391] z z)) (t 655355 [] (t 655351 [5242807, 1342158847, 85898166271] z z) z)) (t 699007 [22368223] (t 698093 [] (t 680339 [11414194356223] z z) (t 698881 [1397761, 1431308287, 375208879849471, 24013368310366207] z z)) (t 720763 [377887391743] (t 704383 [1442576383] z z) z))) (t 769907 [3079627, 197096191, 3153539071, 12614156287, 50456625151, 807306002431, 13226901543845887, 211630424701534207] (t 746701 [1565945495551] (t 744727 [381300223, 97612857343] (t 733529 [769160904703] z z) (t 745951 [381926911, 1527707647, 25029962104831] z z)) (t 762889 [24412447, 97649791, 6249586687, 6399576768511] (t 761853 [3047411, 12189647, 97517183, 798860771327, 13088534877437951] z z) z)) (t 777367 [1554733, 398011903] (t 776221 [99356287, 397425151, 104182619045887, 6667687618936831, 106683001902989311, 6827712121791315967] (t 770047 [100931600383, 1614905606143] z z) z) (t 780287 [199753471, 204547555327, 3351307146493951, 3431738518009806847] (t 780161 [3120643, 49930303, 837691495153663, 214449022759337983] z z) z))))
private def rows1040257 : Tree :=
  (t 1040257 [136348565503] (t 907057 [29025823] (t 786431 [] (t 786271 [1610283007, 103058112511, 26382876803071] (t 783487 [6730102083682303] z z) (t 786333 [100650623, 25766559743, 3298119647231, 864582276803985407, 3458329107215941631] z z)) (t 879607 [1759213, 472235412291583] (t 879583 [461154811903] z z) z)) (t 1007491 [128958847, 2112861765631, 2163570448007167, 8861984555037360127] (t 999241 [31975711, 511611391, 35157667150416576511] (t 962513 [246403327, 985613311, 4037072125951, 16535847427899391, 66143389711597567, 264573558846390271, 16932707766168977407] z z) (t 1006729 [2013457, 128861311, 515445247, 131953983487, 2111263735807, 33780219772927, 135120879091711] z z)) (t 1036277 [66321727, 71212413193551871] (t 1015423 [8123383] z z) z))) (t 1057663 [34657501183, 36341023961513983] (t 1049401 [2098801, 134323327, 550188351487] (t 1048447 [2096893, 8588877823, 137422045183] (t 1044067 [2088133, 8968467239665663, 143495475834650623] z z) (t 1048573 [2147477503, 8796067856383] z z)) (t 1056553 [36302884651925503] (t 1052683 [8421463, 9259497590896984063] z z) z)) (t 1154837 [4730212351, 302733590527, 309999196700671, 317439177421488127] (t 1147337 [1174873087] (t 1075693 [8605543, 137688703, 2203019263, 563972931583, 2310033127768063, 591368480708624383] z z) z) (t 1186561 [9720307711, 155524923391, 9953595097087, 39814380388351, 10437100932524146687, 41748403730096586751] (t 1155071 [4620283] z z) z))))
private def rows1564481 : Tree :=
  (t 1564481 [6561908916223] (t 1441781 [377954238463, 6047267815423, 96756285046783, 396313743551627263, 6341019896826036223] (t 1310719 [10485751, 2684352511] (t 1281463 [164027263, 44030733408272383] (t 1236727 [2473453, 43513462940304932863] z z) (t 1310555 [20968879] z z)) (t 1397761 [2795521, 44728351, 11450458111, 183207329791, 3001668891312127, 48026702260994047] (t 1342933 [] z z) z)) (t 1499133 [1535112191, 6287819538431, 824157082541359103] (t 1493341 [47786911, 191147647, 3058362367, 195735191551, 782940766207, 3131763064831, 12527052259327, 52542265399508467711] (t 1457761 [46648351, 2985494527, 47767912447, 50088286563074047] z z) (t 1498831 [47962591, 191850367, 3143276429311] z z)) (t 1554733 [199005823] (t 1554607 [3109213] z z) z))) (t 1759231 [3518461, 14073847, 3602905087, 14411620351, 14757499240447] (t 1572663 [1649056677887, 6596226711551, 105539627384831] (t 1568767 [50200543, 205621428223] (t 1566847 [] z z) (t 1572607 [12882796543] z z)) (t 1759213 [60446098413584383] (t 1572861 [3145721, 805304831, 3221219327, 824632147967, 52776457469951, 3377693278076927] z z) z)) (t 1982089 [] (t 1979041 [16601399164927, 4249958186221567, 17407828730763542527] (t 1762013 [28192207, 28868820991, 7567788210126847, 30271152840507391] z z) z) (t 1994623 [255311743, 4084987903] (t 1983103 [17443558460619751423] z z) z))))
private def rows2542921 : Tree :=
  (t 2542921 [5085841, 5460881265655807, 87374100250492927] (t 2107649 [33722383, 2210030157823, 565767720402943] (t 2096893 [] (t 2080387 [66572383, 17042530303, 4574819393548058623] (t 2031103 [16248823] z z) (t 2096643 [8386571, 34351398911, 137405595647, 4502506558193663] z z)) (t 2104567 [67346143, 1077538303, 4413596893183] (t 2097021 [16776167, 1073674751, 4397771784191, 140728697094143, 18445591785523642367, 73782367142094569471] z z) z)) (t 2310141 [4620281, 73924511, 9689433636863, 77515469094911, 1240247505518591, 4960990022074367, 5080053782604152831] (t 2113471 [16907767, 67631071, 1108067483647, 4432269934591] (t 2112511 [16900087, 17305690111] z z) z) (t 2495329 [] (t 2490349 [342270960340041727, 21905341461762670591] z z) z))) (t 2619391 [83820511] (t 2588671 [82837471] (t 2562943 [] (t 2552191 [85637319360511, 5480788439072767, 21923153756291071] z z) (t 2563783 [5250627583, 21506570584063, 5505682069520383] z z)) (t 2600833 [20806663, 89363941418860543, 1429823062701768703] (t 2597911 [21282086911, 1394742847864831] z z) z)) (t 2679961 [] (t 2621435 [167771839, 703686099599359] (t 2620927 [] z z) z) (t 2883221 [] (t 2795521 [5591041, 89456671, 357826687, 5725227007, 96053370162249727, 6147415690383982591] z z) z))))
private def rows3135487 : Tree :=
  (t 3135487 [100335583] (t 3109087 [] (t 3014633 [12058531, 3086984191] (t 2980937 [47694991, 3052479487, 195358687231, 200047295725567] (t 2925409 [24540109340671] z z) (t 2983889 [195552149503] z z)) (t 3104887 [6209773] (t 3079627 [] z z) z)) (t 3120771 [24966167, 6391339007, 25565356031, 51130712063] (t 3120517 [6241033, 6862089452345360383] (t 3109213 [] z z) (t 3120643 [] z z)) (t 3128771 [] (t 3121087 [] z z) z))) (t 3494405 [13977619, 61474222874537492479] (t 3145719 [6291437, 6442432511, 25769730047] (t 3145327 [1610407423] (t 3137153 [200777791, 3212444671, 51399114751, 3289543344127, 52632693506047, 55189379225797787647] z z) (t 3145341 [6290681, 402603647, 824532271103, 6596258168831, 432292375352573951, 6916678005641183231] z z)) (t 3490849 [6981697, 27926791, 1919114533155110911] (t 3145721 [201326143, 3377692204335103] z z) z)) (t 3850235 [15400939, 64596224245759, 16536633406914559] (t 3572129 [914465023, 3745648738303, 15342177232093183] (t 3518461 [7036921, 118059960369151] z z) z) (t 3989017 [522848436223, 34265395116376063] (t 3966337 [2030764543, 34070575399829503] z z) z))))
private def rows5591041 : Tree :=
  (t 5591041 [11450451967, 45801807871, 2931315703807, 187604205043711, 192106705964761087] (t 5128063 [2688581894143] (t 4620281 [] (t 4194271 [33554167, 137437872127] (t 4063201 [8126401, 558442093186383871] z z) (t 4403131 [8806261, 140900191, 577127186431, 151290429160030207, 605161716640120831] z z)) (t 5088001 [40704007, 651264127, 41680904191] (t 4993033 [10225731583] z z) z)) (t 5242865 [83885839] (t 5197729 [174406844284927, 714370434191065087] (t 5194681 [10389361, 11155492504076287, 44621970016305151] z z) (t 5242807 [10485613] z z)) (t 5586911 [91535949823, 95982400122650623] (t 5493653 [22502002687, 5760512688127, 24161341409866022911] z z) z))) (t 5965121 [] (t 5766463 [12383384999297023] (t 5722111 [2929720831, 12000136527871, 12288139804540927, 12583055159849910271] (t 5636053 [] z z) (t 5766431 [23065723, 94477205503, 1511635288063, 25361031741071949823] z z)) (t 5961367 [11922733, 12501892726783, 200030283628543] (t 5767157 [1476392191] z z) z)) (t 6011827 [] (t 6004003 [] (t 5973547 [] z z) z) (t 6152191 [49217527, 196870111, 12599687167, 806379978751, 51608318640127, 825733098242047] (t 6151441 [49211527] z z) z))))
private def rows7995391 : Tree :=
  (t 7995391 [15990781, 255852511, 16374560767, 4191887556607, 16767550226431] (t 6290679 [12581357, 3220827647, 12883310591, 105540080369663, 13509130287316991] (t 6241161 [12482321, 49929287, 3195474431, 1636082909183, 209418612375551, 418837224751103, 6701395596017663, 214444659072565247, 857778636290260991] (t 6221857 [50969452543, 815511240703, 13048179851263, 208770877620223] (t 6209773 [203481841663] z z) (t 6241033 [] z z)) (t 6273923 [100382767, 25697988607, 26314740334591] (t 6267367 [200555743] z z) z)) (t 7928863 [4157007724543] (t 7038337 [3603628543, 922528907263] (t 6291437 [402651967, 6442431487, 1649262460927] z z) (t 7073503 [59336843853823, 62219190380867354623] z z)) (t 7995331 [255850591, 67069697589247, 274717481325559807] (t 7977547 [] z z) z))) (t 8425093 [67400743, 1078411903, 70674802540543] (t 8123383 [71454032523023089663] (t 8062849 [64502791, 4128178687, 1056813744127, 17730392457004187647] (t 8059801 [] z z) (t 8117281 [1063948255231, 17850089690850394111] z z)) (t 8418271 [] (t 8126431 [16252861, 65011447, 260045791, 266286891007, 1065147564031, 4260590256127, 272677776392191, 1090711105568767, 4362844422275071, 17451377689100287] z z) z)) (t 8648981 [553534783, 141704904703, 9286772634681343, 148588362154901503] (t 8605543 [1101509503, 281986433023] (t 8470517 [33882067, 135528271, 138780950527, 2220495208447] z z) z) (t 9568183 [] (t 8818993 [1128831103, 18938643259326463] z z) z))))
private def rows11270773 : Tree :=
  (t 11270773 [90166183, 23082543103] (t 10477183 [] (t 10403713 [] (t 10389361 [20778721, 332459551, 87152276799487, 348609107197951] (t 10354609 [20709217, 331347487, 5559088377233407] z z) (t 10395331 [5322409471, 5450147299327, 89295213352189951] z z)) (t 10476289 [20952577] (t 10471423 [83771383, 1405450603986943, 5756725673930522623] z z) z)) (t 10738261 [5497989631, 5629941383167, 360316248522751, 1475855353949192191] (t 10485613 [343592566783, 1407355153547263] (t 10477567 [20955133, 90001615213297663] z z) (t 10485751 [85899272191, 87960854724607, 90071915237998591, 23058410300927639551] z z)) (t 11184127 [22368253, 375277028900863, 6004432462413823] (t 11169653 [44678611, 178714447, 714857791, 11712230064127, 749582724104191, 49124653406892326911] z z) z))) (t 12007273 [25785422424571903] (t 11935697 [800991066718207] (t 11532917 [46131667, 3023284994047] (t 11442827 [732340927, 191978780229631, 3145380335282290687] z z) (t 11534303 [46137211] z z)) (t 11966077 [1568417644543] (t 11942071 [1528585087, 24457361407] z z) z)) (t 12058601 [] (t 12050431 [24100861] (t 12048961 [24097921, 1579281416191, 6317125664767] z z) z) (t 12319217 [3153719551] (t 12302131 [] z z) z))))
private def rows16233571 : Tree :=
  (t 16233571 [2178833016946687, 557781252338352127] (t 12582813 [1610600063, 3221200127, 3298508931071, 1688836572708863, 27021385163341823, 216171081306734591, 432342162613469183] (t 12534271 [102680748031, 1642891968511, 420580343939071, 1722697088774438911] (t 12474367 [1635040231423, 418570299244543] (t 12451969 [99615751, 102006530047, 1632104480767, 104454686769151, 1711385588025786367] z z) (t 12484543 [] z z)) (t 12540421 [100323367, 102731128831, 410924515327] (t 12535807 [6418333183] z z) z)) (t 15980641 [8182088191, 130913411071, 523653644287, 536221331750911] (t 14073343 [118055757676543] (t 13963777 [27927553, 7149453823] z z) (t 15400939 [30801877, 1971320191] z z)) (t 15990781 [] (t 15988771 [] z z) z))) (t 19510681 [39957874687, 159831498751] (t 16252897 [32505793] (t 16248823 [] (t 16248703 [2079833983, 2180863999606783] z z) (t 16252861 [] z z)) (t 16777183 [] (t 16646017 [33292033, 8522760703] z z) z)) (t 20946943 [] (t 20944387 [171576418303] (t 20343241 [166651830271, 174747109579292671, 2795953753268682751] z z) z) (t 20967679 [41935357, 2748275621887, 11256936947253247] (t 20955133 [] z z) z))))
private def rows24412447 : Tree :=
  (t 24412447 [12499172863, 209701322960666623] (t 23065823 [92263291, 1476212671, 377910444031, 6046567104511] (t 22544341 [] (t 22368253 [732962914303] (t 22368223 [2863132543, 732961931263] z z) (t 22541503 [774520145501487103, 12392322328023793663] z z)) (t 23065723 [] (t 22884257 [6290376666128580607] z z) z)) (t 24096451 [197398126591, 12633480101887, 12936683624333311, 3311791007829327871, 52988656125269245951] (t 23871457 [12815890890358783] (t 23871347 [381941551, 410106618705870847] z z) (t 23894317 [47788633, 3131875917823, 12828163759407103] z z)) (t 24117179 [] (t 24100861 [3158948052991] z z) z))) (t 25034561 [6562659958783] (t 24948607 [798355423, 54862566986627416063] (t 24641489 [] (t 24638387 [105821066391191551, 1693137062259064831] z z) (t 24887809 [199102471, 815523725311] z z)) (t 24966041 [428913318422380543] (t 24952831 [209319517749247, 54871855660858867711] z z) z)) (t 25100287 [50200573] (t 25083391 [802668511] (t 25072651 [50145301, 200581207, 52581160189951] z z) z) (t 28147711 [225181687, 900726751, 14411628031, 967147985618075647] (t 25161727 [55331222822850658303] z z) z))))
private def rows33548287 : Tree :=
  (t 33548287 [4610841456058302463] (t 32493697 [16636772863, 279118731882266623, 71454395361860255743] (t 31981507 [1023408223] (t 31959331 [63918661, 1022698591, 65452709887, 261810839551, 1047243358207, 16755893731327, 67023574925311, 274528562894077951] (t 31715329 [68108150418440191] z z) (t 31977481 [1023279391, 65489881087, 268246552936447, 17167779387932671] z z)) (t 32251777 [264206557183, 1082190058225663, 17315040931610623, 70922407655877115903] (t 31981567 [] z z) z)) (t 33112021 [1059584671, 67813419007, 71107523649732607, 18203526054331547647] (t 32505763 [17042381471743, 4362849656766463] (t 32505727 [] z z) (t 32847407 [525558511, 2102234047, 33635744767, 34443002642431, 35269634705850367] z z)) (t 33292033 [279273814360063] (t 33288097 [] z z) z))) (t 41025223 [] (t 36962257 [] (t 33804929 [] (t 33554167 [1073733343] z z) (t 33816533 [2216200306687, 580963613196419071] z z)) (t 38273023 [20066086682623, 321057386921983] (t 38272951 [1224734431, 4898937727, 1254128058367, 80264195735551, 1284227131768831, 5136908527075327, 328762145732820991] z z) z)) (t 44728351 [] (t 43541569 [] (t 41886217 [21445743103, 343131889663, 5756797829381095423] z z) z) (t 45083221 [24203869974167551] (t 45075073 [5769609343, 96797982199906303] z z) z))))
private def rows49938431 : Tree :=
  (t 49938431 [] (t 49209343 [] (t 47962531 [402338871246847] (t 46137211 [92274421, 94489008127] (t 46136981 [] z z) (t 47788681 [24467804671, 391484874751, 6263757996031, 400880511746047] z z)) (t 49203337 [] (t 48103057 [] z z) z)) (t 49282931 [12919224664063] (t 49277009 [] (t 49217527 [98435053] z z) z) (t 49938051 [3196035263, 209455367061503] (t 49747297 [407529857023, 26707876709924863] z z) z))) (t 50317313 [] (t 50142241 [1643060953087, 1682494415962111, 6891497127780810751] (t 50137111 [401096887, 102680803327, 410723213311, 1642892853247, 105145142607871, 1682322281725951, 6729289126903807] (t 50063201 [13123767762943] z z) (t 50138623 [] z z)) (t 50200543 [] (t 50200193 [200800771, 12851249407] z z) z)) (t 63426721 [] (t 61603793 [64596258848767, 67734086718605754367] (t 50331549 [100663097, 3298528395263, 844423269187583, 1688846538375167, 6917515421184688127] z z) z) (t 63831577 [2042610463] (t 63463297 [133092180230143] z z) z))))
private def rows83820511 : Tree :=
  (t 83820511 [2682256351, 10729025407, 686657626111, 45000794184876031, 180003176739504127] (t 66572383 [2287409662414290943] (t 64503427 [129006853, 528412073983] (t 63962953 [511703623] (t 63955267 [] z z) (t 63963007 [127926013, 2046816223, 134140148056063, 34339877902352383] z z)) (t 65011447 [2080366303, 33285860863, 558444077461274623] (t 64946143 [2128155213823] z z) z)) (t 79857667 [159715333, 10975554179195469823] (t 66584449 [558550841556991] (t 66576067 [2130434143] z z) (t 67108351 [536866807, 2199006445567] z z)) (t 83771383 [43920330850303] (t 83229577 [] z z) z))) (t 97778189 [] (t 92274421 [3096215784783871] (t 90144643 [] (t 89456671 [183207262207] z z) (t 90166399 [3025482303930367, 12392375516898787327] z z)) (t 96468233 [1580535529471, 6322142117887] (t 96075043 [196761688063] z z) z)) (t 98434321 [12599593087, 13211630921842687, 211386094749483007] (t 98400667 [] (t 97795969 [195591937, 12517884031, 3204578312191, 13440975633140154367] z z) z) (t 98553971 [1614708260863, 413365314781183] (t 98435053 [] z z) z))))
private def rows111707041 : Tree :=
  (t 111707041 [3574625311, 14298501247, 3660416319487] (t 100278271 [51342474751, 52574694146047, 3364780425347071] (t 99876737 [] (t 99856417 [857760090621476863] (t 99502849 [3184091167, 815127339007, 3260509356031, 3338761580576767] z z) (t 99864291 [798914327, 6391314623, 209430597599231] z z)) (t 100138817 [410168594431, 6562697510911, 420012640698367] (t 100126211 [400504843, 102529240063, 6719356276834303, 107509700429348863] z z) z)) (t 100646911 [12882804607, 216137595594211327] (t 100628483 [1648697065471, 26379153047551, 105516612190207, 6753063180173311] (t 100335583 [205487273983] z z) (t 100644861 [6441271103, 216133193252732927] z z)) (t 100663097 [25769752831, 412316045311, 6917515352465211391] (t 100662501 [201325001, 805300007, 3298508832767, 26388070662143, 211104565297151, 216171074864283647] z z) z))) (t 133152769 [4260888607, 272696870911, 1116966383255551, 4467865533022207] (t 127926013 [16374529663, 1073121176059903, 4395504337141366783] (t 127860223 [16366108543, 67035580596223] (t 127648057 [] z z) (t 127910473 [16372540543, 70319526188914049023] z z)) (t 129891361 [1064070029311, 17025120468991, 17433723360247807] (t 128958721 [257917441, 4126679071, 1056429842431, 4327136634601471] z z) z)) (t 135214213 [17307419263] (t 134718943 [] (t 133168771 [272729643007] z z) z) (t 164027263 [335927834623, 85997525663743] (t 162745801 [1333213601791, 85325670514687, 87373486607040511] z z) z))))
private def rows199621133 : Tree :=
  (t 199621133 [12775752511, 51103010047, 817648160767, 13082370572287, 837271716626431, 53585389864091647, 857366237825466367, 13717859805207461887] (t 192413329 [384826657, 403519997739007, 103301119421186047, 26445086571823628287] (t 180353653 [] (t 166461313 [] (t 164102143 [5377299021823] z z) (t 167639809 [335279617, 5364473887, 5625058571583487, 90000937145335807] z z)) (t 184549013 [738196051, 12094604115967, 50728446422021046271] (t 183106187 [192000753139711, 12582961357764165631] z z) z)) (t 197130737 [] (t 196870111 [100797496831, 6451039797247] (t 192805441 [1542443527, 6169774111] z z) (t 197096191 [100913249791, 6458447986687] z z)) (t 199233409 [] (t 198989569 [25470664831, 101882659327] z z) z))) (t 200555743 [1604445943] (t 200277443 [3204439087] (t 199728201 [399456401, 1636173422591] (t 199721089 [6391074847, 428897772788252671] z z) (t 199753347 [799013387, 26182070697983] z z)) (t 200548351 [105145093849087, 26917144025366527] (t 200523871 [25667055487, 6570766204927, 6728464593846271] z z) z)) (t 201325053 [805300211, 824627417087, 1688836950196223, 864684518500466687, 3458738074001866751] (t 201261061 [26379689787391, 105518759149567, 108051209369157631] (t 200669701 [1683339459166207] z z) z) (t 255265123 [32673935743, 8770842840755339263] (t 253317121 [518793463807, 2075173855231] z z) z))))
private def rows335148547 : Tree :=
  (t 335148547 [670297093, 171596056063, 2745536897023] (t 255852511 [511705021, 8584985682378751] (t 255721471 [511442941, 2196630709660024831] (t 255327769 [8170488607, 2141844565655551, 34269513050488831] (t 255311743 [32679903103] z z) (t 255719521 [2094854316031, 35145823348601126911] z z)) (t 255850531 [32748867967] (t 255813121 [8186019871] z z) z)) (t 306151423 [10519282795270897663] (t 260045791 [8321465311, 133143444991, 532573779967, 34084721917951, 2181422202748927] (t 257755009 [8648822922149887] z z) (t 266305411 [532610821, 34905182830591, 139620731322367] z z)) (t 332662657 [665325313, 170323280383] (t 325493761 [41663201407, 2730439567474687, 43687033079595007, 44735521873505288191] z z) z))) (t 393739537 [13211706519977983] (t 369095837 [94488534271, 24189064773631] (t 366215167 [] (t 357826687 [46901059518463] z z) (t 369031157 [5904498511, 24184825905151] z z)) (t 384303103 [] (t 384302371 [805940485947391] z z) z)) (t 402497551 [12879921631, 824314984447, 864356909132546047] (t 401208331 [12838666591, 821674661887, 52587178360831, 215397082565967871, 55141653136887775231] (t 398206849 [796413697, 13048442028031, 53446418546819071, 54729132591942729727] z z) z) (t 507447169 [4059577351, 68108406103212031] (t 450437059 [] z z) z))))
private def rows771226177 : Tree :=
  (t 771226177 [] (t 651264001 [] (t 532610821 [17043546271, 4363147845631, 69810365530111] (t 511442941 [] (t 510655051 [16340961631, 261455386111, 16733144711167] z z) (t 511705021 [1023410041, 261992970751, 1098878165196996607] z z)) (t 536866807 [70368206127103] (t 532672417 [] z z) z)) (t 732428939 [187501808383, 768007407140863] (t 721283713 [92324315263, 1477189044223] (t 670217827 [343151527423, 87846791020543, 22488778501259263] z z) (t 721418869 [369366460927, 23639453499391] z z)) (t 738197503 [] (t 738191861 [] z z) z))) (t 802521571 [6420172567, 6732038870663167, 430850487722442751] (t 801105761 [820332299263, 13762892176528769023] (t 788527601 [3154110403] (t 787343497 [403119870463, 103198686838783] z z) (t 795955609 [1709301654861381631] z z)) (t 802224127 [] (t 802193407 [] z z) z)) (t 1015414657 [32493269023, 34071662060109823] (t 805169153 [3220676611] (t 802683397 [6575582388223] z z) z) (t 1022883937 [2145143094247423] (t 1021186891 [8169495127] z z) z))))
private def rows1604445943 : Tree :=
  (t 1604445943 [841191754563583] (t 1442396833 [11539174663] (t 1330602241 [42579271711, 178590409658728447] (t 1073602561 [2147205121, 2251507758006271, 576385986049605631, 9222175776793690111] (t 1023410041 [32749121311, 130996485247, 523985940991] z z) (t 1073733343 [35184094183423] z z)) (t 1431308287 [12294844566317563903] (t 1330651009 [] z z) z)) (t 1576769489 [] (t 1476392191 [] (t 1464856481 [1572877669807161343] z z) (t 1574961151 [201595027327, 3382203318007758847] z z)) (t 1591852417 [] (t 1577045849 [1653652428161023] z z) z))) (t 2130434143 [285942030327087103] (t 2045763583 [67035581087743, 17161108758462463] (t 1610283007 [] (t 1610147873 [6753449664315391] z z) (t 2042609977 [4085219953] z z)) (t 2046820351 [16767552315391, 17582052936664481791] (t 2046816223 [4191879624703, 70328069909657944063] z z) z)) (t 2147477503 [70368542818303] (t 2147074051 [4294148101, 72043850243244031] (t 2130702241 [4468406466117631, 4575648221304455167] z z) z) (t 2660261761 [21282094087, 1428217157786796031] (t 2147483647 [] z z) z))))
private def rows4261412863 : Tree :=
  (t 4261412863 [] (t 3149392009 [6298784017] (t 2884788163 [1512459816402943] (t 2682256351 [21458050807, 87892176109567, 22500397084049407, 90001588336197631] (t 2681201161 [] z z) (t 2684352511 [85899280351, 22517980948594687, 90071923794378751] z z)) (t 2885156863 [369300078463] (t 2885151361 [6195815369752444927] z z) z)) (t 3220695041 [216137185491943423] (t 3204441953 [3281348559871, 210006307831807] (t 3154092497 [807447679231] z z) (t 3220545541 [103057457311] z z)) (t 4261379209 [8522758417, 8727304620031, 571952635578417151, 9151242169254674431, 36604968677018697727] (t 4260632449 [2287409628591423487, 9149638514365693951] z z) z))) (t 6442450941 [206158430111, 3298534881791, 844424929738751] (t 5905534877 [24189070856191, 396313736907849727] (t 4326849313 [] (t 4294434817 [] z z) (t 5770297219 [] z z)) (t 6440345761 [206091064351, 13189828118527, 52759312474111] (t 6298778011 [51599589466111] z z) z)) (t 8522760577 [] (t 8319926281 [1064950563967, 1116681602563309567, 17866905641012953087] (t 8170488121 [261455619871, 16733159671807, 267730554748927, 1096624352251609087, 17545989636025745407] z z) z) (t 8588861443 [] (t 8588345347 [] z z) z))))
private def rows68706353251 : Tree :=
  (t 68706353251 [] (t 25469640577 [815028498463, 3338356729708543] (t 17176674313 [35177828993023] (t 12835070047 [] (t 11539202179 [96797843712376831] z z) (t 12882255877 [1688503042310143] z z)) (t 23622320117 [96757023199231, 396316767024054271, 1585267068096217087, 25364273089539473407] (t 23081073313 [] z z) z)) (t 34355150881 [72047973380390911] (t 25764487183 [] (t 25761391237 [] z z) z) (t 68182084489 [2287811117604405247] (t 34355273761 [] z z) z))) (t 137421389857 [274842779713] (t 92341796821 [11819749993087] (t 68718821377 [35184036545023] (t 68710170691 [562873718300671] z z) (t 68718952447 [] z z)) (t 136364134561 [69818436895231, 17873519845179391] (t 100931731409 [25838523240703] z z) z)) (t 272729642881 [34909394288767, 142988879006793727] (t 137437872127 [1125891048464383] (t 137437511683 [1099500093463] z z) z) (t 274842255427 [140719234778623, 2251507756457983, 9222175770451902463] (t 272730423169 [9151314438555435007] z z) z))))
def table : Tree :=
  (t 2907811 [1598586002937479167, 6394344011749916671] (t 93487 [3289281393468637183] (t 7747 [15493, 63463423, 1064739572547583] (t 1051 [8609791, 147915100261449727, 591660401045798911] (t 215 [859, 13759, 3522559, 14090239, 59098749992959] rows61 rows547) (t 3061 [6121, 26293789786111] rows1951 rows5119)) (t 27533 [440527, 112775167, 461927088127] (t 15583 [1994623, 33464237686783] rows9343 rows19939) (t 54973 [28821684223] rows40639 rows70607))) (t 637921 [5351269203967, 22444849827279798271] (t 258641 [] (t 160183 [1281463, 5248876543] rows131071 rows189281) (t 374723 [23982271, 1534865407, 98231386111, 6286808711167, 1648049182780424191, 6592196731121696767] rows293781 rows507901)) (t 1195813 [153064063, 10031206498303] (t 783421 [6267367, 410738229247, 26287246671871] rows732401 rows1040257) (t 2029567 [64946143] rows1564481 rows2542921)))) (t 63926143 [8182546303] (t 12436729 [407526735871, 104326844383231] (t 6160337 [1577046271] (t 3995647 [549157542123536383] rows3135487 rows5591041) (t 9961453 [1275065983, 20401055743] rows7995391 rows11270773)) (t 28169857 [59076471947263, 945223551156223, 3871635665535893503] (t 20971355 [21474667519, 85898670079, 1374378721279, 21990059540479, 1441140542044897279] rows16233571 rows24412447) (t 45088639 [] rows33548287 rows49938431))) (t 510593689 [] (t 164101831 [328203661, 5251258591, 21005034367] (t 99494467 [] rows83820511 rows111707041) (t 255295627 [510591253] rows199621133 rows335148547)) (t 2661301891 [1362586568191, 1395288645828607, 22324618333257727] (t 1023408163 [] rows771226177 rows1604445943) (t 8588877823 [] rows4261412863 rows68706353251)))))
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
theorem table_ok : valid (fun m => fullRow 66 (Nat.mul 2 m)) table = true := by decide +kernel

theorem runOf_eq : SevenRows.runOf = FastSharp.runOf :=
  runOf_correct (useRow_eq_of _ table_ok emitRow_full_eq)

end
end SevenRows
end

section -- SixFast
namespace SharpCheck.SixFast
noncomputable section
abbrev config := cfgOf 9 6 66 tab_9_6_66
abbrev Branch := ProvedState config
def prove (st : TernaryCheck.State) (children : List Branch)
    (check : SevenRows.runOf 9 6 66 tab_9_6_66 (children.map Subtype.val)
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Branch := by
  apply proveBranch (by decide) st children
  rw [SevenRows.runOf_eq] at check
  rwa [← FastSharp.runOf_eq 9 6 66 tab_9_6_66]
end
end SharpCheck.SixFast
end

namespace SharpCheck.SixCertificate
noncomputable section
abbrev config := SixFast.config
abbrev Branch := SixFast.Branch
abbrev prove := SixFast.prove

def branch0 : Branch :=
  prove (46080, 32395, [31, 19, 11], 31, 2) [] (by decide +kernel)
def branch1 : Branch :=
  prove (8110080, 5706745, [127, 43, 19], 127, 2) [] (by decide +kernel)
def branch2 : Branch :=
  prove (1440, 1045, [19, 11], 19, 2) [branch0, branch1] (by decide +kernel)
def branch3 : Branch :=
  prove (5265948672, 3700366615, [743, 127, 23, 11, 5], 743, 4) [] (by decide +kernel)
def branch4 : Branch :=
  prove (10335301926912, 7260094397105, [1471, 991, 127, 11, 5], 1471, 3) [] (by decide +kernel)
def branch5 : Branch :=
  prove (17834012835840, 12531189445445, [2539, 991, 23, 11], 2539, 3) [] (by decide +kernel)
def branch6 : Branch :=
  prove (7021264896, 4935482255, [991, 127, 23, 11, 5], 991, 3) [branch4, branch5] (by decide +kernel)
def branch7 : Branch :=
  prove (55029460067834058107781120, 38649781366024447084690895, [126943, 8191, 1471, 1279, 127, 11], 126943, 3) [] (by decide +kernel)
def branch8 : Branch :=
  prove (433493982132547092480, 304465637065647157265, [8191, 3967, 1471, 1279, 127, 11], 8191, 3) [branch7] (by decide +kernel)
def branch9 : Branch :=
  prove (8993559420986710390395207807158546595840, 6316498265122123544626777875046123723135, [253951, 131071, 24571, 16381, 1471, 1279, 127, 11], 253951, 4) [] (by decide +kernel)
def branch10 : Branch :=
  prove (13335873454080, 9369990649745, [1471, 1279, 127, 31, 11], 1471, 3) [branch8, branch9] (by decide +kernel)
def branch11 : Branch :=
  prove (20003810181120, 14058170879665, [2207, 1279, 127, 31, 11], 2207, 4) [] (by decide +kernel)
def branch12 : Branch :=
  prove (91957225492316160, 64612926706033805, [3967, 2557, 127, 23, 11], 3967, 3) [] (by decide +kernel)
def branch13 : Branch :=
  prove (23174704005120, 16287604412915, [2557, 127, 31, 23, 11], 2557, 3) [branch12] (by decide +kernel)
def branch14 : Branch :=
  prove (9059696640, 6369810095, [1279, 127, 31, 23, 11], 1279, 3) [branch10, branch11, branch13] (by decide +kernel)
def branch15 : Branch :=
  prove (63004000546455552, 44261967692088355, [3967, 1523, 1471, 11, 5], 3967, 4) [] (by decide +kernel)
def branch16 : Branch :=
  prove (10418651136, 7326028655, [1471, 127, 31, 11, 5], 1471, 3) [branch15] (by decide +kernel)
def branch17 : Branch :=
  prove (10786701312, 7585004515, [1523, 31, 23, 11, 5], 1523, 4) [] (by decide +kernel)
def branch18 : Branch :=
  prove (12457082880, 8760356495, [1759, 127, 31, 23], 1759, 3) [] (by decide +kernel)
def branch19 : Branch :=
  prove (7077888, 4980305, [127, 31, 23, 11, 5], 127, 3) [branch3, branch6, branch14, branch16, branch17, branch18] (by decide +kernel)
def branch20 : Branch :=
  prove (11379167421530112, 7993147476961405, [3967, 733, 191, 11, 5], 3967, 4) [] (by decide +kernel)
def branch21 : Branch :=
  prove (3906994176, 2748853855, [367, 191, 31, 11, 5], 367, 4) [branch20] (by decide +kernel)
def branch22 : Branch :=
  prove (12718080, 8980235, [229, 31, 11], 229, 3) [] (by decide +kernel)
def branch23 : Branch :=
  prove (14598144, 10313545, [263, 31, 23, 5], 263, 4) [] (by decide +kernel)
def branch24 : Branch :=
  prove (5735467450368, 4040369017795, [733, 383, 31, 11, 5], 733, 4) [] (by decide +kernel)
def branch25 : Branch :=
  prove (20348928, 14391905, [367, 31, 11, 5], 367, 3) [branch24] (by decide +kernel)
def branch26 : Branch :=
  prove (55296, 39215, [31, 23, 11, 5], 31, 3) [branch19, branch21, branch22, branch23, branch25] (by decide +kernel)
def branch27 : Branch :=
  prove (5306826261429976301568, 3727166479053565815245, [262111, 3967, 127, 47, 43, 5], 262111, 3) [] (by decide +kernel)
def branch28 : Branch :=
  prove (20246407113867264, 14219801836067795, [8191, 3967, 127, 47, 43, 5], 8191, 3) [branch27] (by decide +kernel)
def branch29 : Branch :=
  prove (2760742600375133011968, 1938975963932640172045, [131071, 8191, 4127, 127, 47, 31, 5], 131071, 4) [] (by decide +kernel)
def branch30 : Branch :=
  prove (26124396275957760, 18349172069279315, [8191, 5119, 127, 47, 43, 31], 8191, 3) [] (by decide +kernel)
def branch31 : Branch :=
  prove (3189013217280, 2240162625965, [5119, 127, 47, 43, 31], 5119, 3) [branch30] (by decide +kernel)
def branch32 : Branch :=
  prove (5699887480489982464360764204074511291673667960832, 4003214701664330155964149305307162862595140488085, [1397761, 524287, 507901, 131071, 16381, 47, 5], 1397761, 3) [] (by decide +kernel)
def branch33 : Branch :=
  prove (4077866961964899936012543053877921485684736, 2864019458022029628787860947119831546734485, [524287, 507901, 131071, 16381, 5503, 127, 47, 5], 524287, 3) [branch32] (by decide +kernel)
def branch34 : Branch :=
  prove (8641798919036251120720292012670100277476215226368, 6069417999516662585050482830519854934037932879495, [1397761, 770047, 524287, 253951, 131071, 16381, 5], 1397761, 3) [] (by decide +kernel)
def branch35 : Branch :=
  prove (6182596836254134195034842850692822009380864, 4342243058374545136865660746379284394140295, [770047, 524287, 253951, 131071, 16381, 5503, 127, 5], 770047, 3) [branch34] (by decide +kernel)
def branch36 : Branch :=
  prove (8418839208696526072951900800109051832696832, 5912832373152511363330597334725238037440405, [1048573, 253951, 131071, 16381, 5503, 127, 47, 5], 1048573, 3) [] (by decide +kernel)
def branch37 : Branch :=
  prove (15313808519547107181241445646336, 10755430717538811688646990635655, [253951, 131071, 16381, 5503, 127, 47, 5], 253951, 3) [branch33, branch35, branch36] (by decide +kernel)
def branch38 : Branch :=
  prove (60301980372460572002746368, 42352385765517015836310905, [131071, 16381, 5503, 127, 47, 31, 5], 131071, 3) [branch37] (by decide +kernel)
def branch39 : Branch :=
  prove (66426400254038598846775296, 46653832762263531196787065, [144383, 16381, 5503, 127, 31, 5], 144383, 4) [] (by decide +kernel)
def branch40 : Branch :=
  prove (460067599277195526144, 323125525596943762055, [16381, 5503, 127, 47, 31, 5], 16381, 3) [branch38, branch39] (by decide +kernel)
def branch41 : Branch :=
  prove (506855086787622076416, 355988423200539898285, [18047, 8191, 5503, 127, 31, 5], 18047, 4) [] (by decide +kernel)
def branch42 : Branch :=
  prove (654687820434011848704, 459824133275768026205, [23311, 8191, 5503, 127, 5], 23311, 3) [] (by decide +kernel)
def branch43 : Branch :=
  prove (28083725996654592, 19725628813683155, [8191, 5503, 127, 47, 31, 5], 8191, 3) [branch40, branch41, branch42] (by decide +kernel)
def branch44 : Branch :=
  prove (3629993951232, 2549995628345, [5827, 127, 43, 5], 5827, 3) [] (by decide +kernel)
def branch45 : Branch :=
  prove (730814311182152761344, 513301771890431216605, [23311, 8191, 6143, 127, 43, 5], 23311, 4) [] (by decide +kernel)
def branch46 : Branch :=
  prove (31349275531149312, 22019723387689555, [8191, 6143, 127, 47, 43, 31, 5], 8191, 4) [branch45] (by decide +kernel)
def branch47 : Branch :=
  prove (4904353529856, 3445360491155, [7873, 47, 43, 5], 7873, 3) [] (by decide +kernel)
def branch48 : Branch :=
  prove (5102421147648, 3584522771885, [8191, 127, 47, 43, 31, 5], 8191, 3) [] (by decide +kernel)
def branch49 : Branch :=
  prove (622854144, 437617235, [127, 47, 43, 31, 5], 127, 3) [branch28, branch29, branch31, branch43, branch44, branch46, branch47, branch48] (by decide +kernel)
def branch50 : Branch :=
  prove (4866048, 3445805, [47, 43, 31, 5], 47, 3) [branch49] (by decide +kernel)
def branch51 : Branch :=
  prove (3089356554240, 2170352522855, [6143, 79, 61, 43], 6143, 3) [] (by decide +kernel)
def branch52 : Branch :=
  prove (9644882348559219501632103383040, 6774008331762583996656662591765, [131071, 8221, 8191, 1279, 127, 61], 131071, 3) [] (by decide +kernel)
def branch53 : Branch :=
  prove (10761066498603574426019421147365376, 7558328864068798030978250745300835, [15607, 8221, 8191, 6143, 127, 5], 15607, 4) [] (by decide +kernel)
def branch54 : Branch :=
  prove (1666055388908224512, 1170750263986540985, [4111, 1951, 127, 5], 4111, 3) [branch53] (by decide +kernel)
def branch55 : Branch :=
  prove (405169112088576, 284784788126135, [1951, 257, 127, 5], 1951, 3) [branch54] (by decide +kernel)
def branch56 : Branch :=
  prove (207566143488, 145968625385, [257, 127, 61, 5], 257, 3) [branch52, branch55] (by decide +kernel)
def branch57 : Branch :=
  prove (4561798655560363999783802634240, 3203924778675723970287991701185, [131071, 8191, 5503, 5119, 487, 383, 127], 131071, 3) [] (by decide +kernel)
def branch58 : Branch :=
  prove (829786341557403648, 582979982516817215, [5503, 487, 383, 127, 5], 5503, 3) [] (by decide +kernel)
def branch59 : Branch :=
  prove (150760599846912, 105938575779905, [487, 383, 127, 43, 5], 487, 3) [branch57, branch58] (by decide +kernel)
def branch60 : Branch :=
  prove (2792450007462406052595841137377280, 1961256931637517929007540062193815, [27487, 15607, 8191, 1531, 127], 27487, 3) [] (by decide +kernel)
def branch61 : Branch :=
  prove (337384439678161713958047537515997182552561079004692480, 236956422845076436014676820448289983228448856632617785, [524221, 131071, 24481, 859, 127, 61], 524221, 3) [] (by decide +kernel)
def branch62 : Branch :=
  prove (643590768182490841586288895765529074614497443840, 452016273375306284972705825307055580048202679085, [262111, 131071, 24481, 859, 127, 61], 262111, 3) [branch61] (by decide +kernel)
def branch63 : Branch :=
  prove (18733243373574968444030195398669762560, 13157161641961885726136678215075238285, [24481, 8191, 859, 127, 61], 24481, 3) [branch62] (by decide +kernel)
def branch64 : Branch :=
  prove (2756888172170491284942864455573141591162880, 1936274881865004178263777180134357856264845, [131071, 27487, 12241, 8191, 127, 61], 131071, 3) [] (by decide +kernel)
def branch65 : Branch :=
  prove (765184354773914240831230920622080, 537443798944564589932465104165485, [12241, 8191, 859, 127, 61], 12241, 3) [branch63, branch64] (by decide +kernel)
def branch66 : Branch :=
  prove (7629986383545382962462720, 5360178253635716266982435, [6121, 859, 127, 61], 6121, 3) [branch65] (by decide +kernel)
def branch67 : Branch :=
  prove (407028904734228480, 286083969664991135, [1531, 859, 127, 61], 1531, 3) [branch60, branch66] (by decide +kernel)
def branch68 : Branch :=
  prove (318821596397568, 224276533119265, [1031, 383, 127, 61, 5], 1031, 4) [] (by decide +kernel)
def branch69 : Branch :=
  prove (602646961748705280, 423736247879805355, [1523, 1279, 383, 61, 43], 1523, 4) [] (by decide +kernel)
def branch70 : Branch :=
  prove (3024942496121191284080640, 2124999838799792202111545, [2557, 1951, 1531, 127, 43], 2557, 3) [] (by decide +kernel)
def branch71 : Branch :=
  prove (47598354866201058064518587326377492480, 33429975306032508972964216123713232985, [262111, 6121, 1951, 1279, 127, 43], 262111, 3) [] (by decide +kernel)
def branch72 : Branch :=
  prove (181595481573529857711659852759040, 127541290926487285817704011368135, [8191, 6121, 1951, 1279, 127, 43], 8191, 3) [branch71] (by decide +kernel)
def branch73 : Branch :=
  prove (271373521169818422620378407895040, 190603460167394807190149530357385, [12241, 1951, 1279, 127, 43], 12241, 3) [] (by decide +kernel)
def branch74 : Branch :=
  prove (6508711297361625030328320, 4573278886552701012209555, [5503, 1951, 1531, 1279, 127], 5503, 3) [] (by decide +kernel)
def branch75 : Branch :=
  prove (7265538192403674452459520, 5105152135215926279847955, [6143, 1951, 1531, 1279, 127, 43], 6143, 4) [] (by decide +kernel)
def branch76 : Branch :=
  prove (1182542023503202222080, 831051951036289480685, [1951, 1531, 1279, 127, 43], 1951, 3) [branch70, branch72, branch73, branch74, branch75] (by decide +kernel)
def branch77 : Branch :=
  prove (133206637248142767046536405093470447861760, 93556346308919783997567518477563773925655, [40903, 16381, 3061, 127, 61, 43], 40903, 3) [] (by decide +kernel)
def branch78 : Branch :=
  prove (24266280862116532048374005760, 17046717120488362981795061435, [5113, 3061, 127, 61, 43], 5113, 3) [branch77] (by decide +kernel)
def branch79 : Branch :=
  prove (71322249748248958928117938351326143447040, 50092224569682278189074005639833183367845, [24481, 8191, 2557, 127, 61, 43], 24481, 3) [] (by decide +kernel)
def branch80 : Branch :=
  prove (2449202287594475909755848538592809661815237114361838305280, 1720158734549567662831852147913287187120976610081296084965, [524287, 391711, 131071, 31231, 8191, 2557, 127, 43], 524287, 3) [] (by decide +kernel)
def branch81 : Branch :=
  prove (11925809356681876112808095847869918846260346880, 8375942132022218259035490228226351920237978245, [131071, 31231, 12241, 8191, 2557, 127, 43], 131071, 3) [branch80] (by decide +kernel)
def branch82 : Branch :=
  prove (2913252583459233678952615732020510720, 2046167418393132559498141646167770245, [12241, 8191, 2557, 127, 61, 43], 12241, 3) [branch79, branch81] (by decide +kernel)
def branch83 : Branch :=
  prove (289223662957608051051621849509300779698955757813760, 203132299950048607056819092262738161420018293646995, [131071, 40903, 24571, 8191, 5503, 1531, 127, 61], 131071, 4) [] (by decide +kernel)
def branch84 : Branch :=
  prove (2195419965396148525970377133952860160, 1542035524456163481407485308938066065, [8191, 6143, 5503, 5113, 1531, 127, 61], 8191, 4) [branch83] (by decide +kernel)
def branch85 : Branch :=
  prove (1549663163996511928320, 1089184950691846336295, [2557, 1531, 127, 61, 43], 2557, 3) [branch78, branch82, branch84] (by decide +kernel)
def branch86 : Branch :=
  prove (1749768186784094626677375028335051172249816204697227483652797012314685440, 1228919200630312640654344771917861233323929664199451035588005414336593805, [1397761, 786271, 524287, 131071, 24481, 8191, 1279, 61], 1397761, 4) [] (by decide +kernel)
def branch87 : Branch :=
  prove (1251835567703296145321860966555859418305703120200168185751792517120, 879205529865486761080288240920916546765813085498487248956012805005, [786271, 524287, 131071, 24481, 8191, 5503, 1279, 127, 61], 786271, 4) [branch86] (by decide +kernel)
def branch88 : Branch :=
  prove (1669249950764348008030827101389287289136301209972663320091641774080, 1172369831992887946006332378186162519928849508695643691177958690285, [1048447, 524287, 131071, 24571, 24481, 5503, 1279, 127, 61], 1048447, 4) [] (by decide +kernel)
def branch89 : Branch :=
  prove (108520400143993774881864641977015428164221409637839875040178339840, 76217726862055447600379714442316995445304115612983375432158257115, [262111, 131071, 81853, 24481, 6143, 5503, 127, 61], 262111, 4) [] (by decide +kernel)
def branch90 : Branch :=
  prove (162773975847772862678377364342523690688026399561775205071863152640, 114322099173845188792270953700775210972761541673632682421627093465, [391711, 131071, 81853, 24571, 8191, 5503, 127, 61], 391711, 4) [] (by decide +kernel)
def branch91 : Branch :=
  prove (946341180441070712739688922966378139856404480, 664681049674323562519915292240288756028091315, [24571, 12241, 8191, 5503, 1279, 127, 61], 24571, 4) [branch90] (by decide +kernel)
def branch92 : Branch :=
  prove (38512989599587771151704742103466471587840, 27051444779387227321635883449606802980265, [12241, 8191, 6143, 5503, 1279, 127, 61], 12241, 4) [branch87, branch88, branch89, branch91] (by decide +kernel)
def branch93 : Branch :=
  prove (605810462860247040, 425962045636232435, [1531, 1279, 127, 61, 43], 1531, 3) [branch76, branch85, branch92] (by decide +kernel)
def branch94 : Branch :=
  prove (395437638942720, 278224719553385, [1279, 383, 127, 61, 43], 1279, 3) [branch69, branch93] (by decide +kernel)
def branch95 : Branch :=
  prove (1407964096733500145664, 989595091030702798345, [1951, 1531, 1523, 43, 5], 1951, 4) [] (by decide +kernel)
def branch96 : Branch :=
  prove (470817938866176, 331302773948245, [1523, 383, 61, 43, 5], 1523, 4) [branch95] (by decide +kernel)
def branch97 : Branch :=
  prove (36487004723328882451509411840, 25638394325031091228423180745, [5077, 3061, 1951, 43], 5077, 3) [] (by decide +kernel)
def branch98 : Branch :=
  prove (923860955861876736, 649766967190218515, [1951, 1531, 127, 43, 5], 1951, 3) [branch97] (by decide +kernel)
def branch99 : Branch :=
  prove (308935655424, 217533009815, [383, 127, 61, 43, 5], 383, 3) [branch59, branch67, branch68, branch94, branch96, branch98] (by decide +kernel)
def branch100 : Branch :=
  prove (6285312, 4472215, [61, 43, 5], 61, 2) [branch51, branch56, branch99] (by decide +kernel)
def branch101 : Branch :=
  prove (164018257920, 115484395015, [157, 127, 43, 31], 157, 2) [] (by decide +kernel)
def branch102 : Branch :=
  prove (76536317214720, 53809107952435, [383, 191, 127, 79, 43, 31], 383, 4) [] (by decide +kernel)
def branch103 : Branch :=
  prove (478587842417743720611840, 336254204346563947541845, [3061, 991, 257, 127, 79], 3061, 4) [] (by decide +kernel)
def branch104 : Branch :=
  prove (1281392640, 909325945, [157, 43, 31], 157, 2) [] (by decide +kernel)
def branch105 : Branch :=
  prove (412499312640, 290014094315, [751, 79, 61, 11], 751, 3) [] (by decide +kernel)
def branch106 : Branch :=
  prove (548536320, 386170565, [79, 61, 47, 11], 79, 3) [branch105] (by decide +kernel)
def branch107 : Branch :=
  prove (31932599138780900292034560, 22428942053540046502792435, [8191, 6007, 5119, 191, 127, 61, 11], 8191, 4) [] (by decide +kernel)
def branch108 : Branch :=
  prove (761332491368792064, 534917410354358515, [6007, 191, 127, 61, 11, 5], 6007, 4) [] (by decide +kernel)
def branch109 : Branch :=
  prove (126719788843008, 89049011212645, [751, 191, 127, 61, 11, 5], 751, 4) [branch107, branch108] (by decide +kernel)
def branch110 : Branch :=
  prove (18049453188235921045269317827952640, 12676830268692529124315703884616745, [131071, 15607, 8191, 2557, 191, 127, 47, 11], 131071, 4) [] (by decide +kernel)
def branch111 : Branch :=
  prove (215693257605120, 151656039069205, [1279, 191, 127, 61, 47, 11], 1279, 4) [branch110] (by decide +kernel)
def branch112 : Branch :=
  prove (247499587584, 174446442445, [281, 127, 61, 11, 5], 281, 4) [] (by decide +kernel)
def branch113 : Branch :=
  prove (1138368703734341695438848, 799753762744794875949415, [6007, 1531, 487, 127, 11, 5], 6007, 4) [] (by decide +kernel)
def branch114 : Branch :=
  prove (123678513910775808, 86960788588448995, [751, 487, 383, 127, 11, 5], 751, 4) [branch113] (by decide +kernel)
def branch115 : Branch :=
  prove (330624083470366804565954906673905664, 232230593679375098841115211529348355, [8263, 8191, 6121, 487, 127, 5], 8263, 4) [] (by decide +kernel)
def branch116 : Branch :=
  prove (210516619422597120, 148099665252498355, [1279, 487, 383, 127, 47, 11], 1279, 4) [] (by decide +kernel)
def branch117 : Branch :=
  prove (164466108923904, 115793327015245, [487, 383, 127, 47, 11, 5], 487, 4) [branch114, branch115, branch116] (by decide +kernel)
def branch118 : Branch :=
  prove (1192829944640622153964040177157953217203130870005760, 837775420534130019203420341199744555499227919893035, [16381, 15607, 12241, 2557, 751, 127, 11], 16381, 4) [] (by decide +kernel)
def branch119 : Branch :=
  prove (7598514752932976682888981381120, 5339389097866648564200637558855, [3061, 2557, 1951, 751, 127, 11], 3061, 4) [branch118] (by decide +kernel)
def branch120 : Branch :=
  prove (337020715008, 237768638635, [383, 127, 61, 47, 11, 5], 383, 4) [branch117, branch119] (by decide +kernel)
def branch121 : Branch :=
  prove (386169569280, 272533765955, [439, 127, 61, 47], 439, 3) [] (by decide +kernel)
def branch122 : Branch :=
  prove (877658112, 620805845, [127, 61, 47, 11, 5], 127, 3) [branch109, branch111, branch112, branch120, branch121] (by decide +kernel)
def branch123 : Branch :=
  prove (5244777462133989686520931100893768581120, 3683596493692542605315899492304517668285, [253951, 131071, 40063, 8263, 8191, 127], 253951, 3) [] (by decide +kernel)
def branch124 : Branch :=
  prove (3932884521314173656760320, 2762307634146264691193795, [8263, 8191, 313, 127, 31], 8263, 3) [branch123] (by decide +kernel)
def branch125 : Branch :=
  prove (1756384674485795259678720, 1233657837952003243689745, [8191, 2503, 1523, 47, 31, 11], 8191, 4) [] (by decide +kernel)
def branch126 : Branch :=
  prove (105513004962938880, 74158564770191935, [1877, 127, 47, 31, 11], 1877, 4) [] (by decide +kernel)
def branch127 : Branch :=
  prove (140684006617251840, 98891256057426965, [2503, 127, 47, 31, 11], 2503, 3) [] (by decide +kernel)
def branch128 : Branch :=
  prove (56183708712960, 39509091513155, [313, 127, 47, 31, 11], 313, 3) [branch124, branch125, branch126, branch127] (by decide +kernel)
def branch129 : Branch :=
  prove (205022480764879503360, 144030217781723767285, [3967, 751, 383, 157, 127, 11], 3967, 4) [] (by decide +kernel)
def branch130 : Branch :=
  prove (51668971966955520, 36307087920777355, [751, 383, 157, 127, 31, 11], 751, 4) [branch129] (by decide +kernel)
def branch131 : Branch :=
  prove (68708739317760, 48344990573605, [383, 157, 127, 47, 31, 11], 383, 4) [branch130] (by decide +kernel)
def branch132 : Branch :=
  prove (110592, 80135, [47, 31, 11, 5], 47, 3) [branch106, branch122, branch128, branch131] (by decide +kernel)
def branch133 : Branch :=
  prove (74144557301760, 52354630664545, [383, 131, 127, 79, 61], 383, 4) [] (by decide +kernel)
def branch134 : Branch :=
  prove (92036284802463000082268301557760, 64640792083024628330081606369095, [67231, 8191, 6143, 1951, 313, 127], 67231, 4) [] (by decide +kernel)
def branch135 : Branch :=
  prove (27198308653109084160, 19108194672420619865, [1951, 313, 191, 127, 11], 1951, 3) [branch134] (by decide +kernel)
def branch136 : Branch :=
  prove (24048790413063528032630860677120, 16890480020958210683689715759585, [20023, 8191, 4201, 127, 61], 20023, 3) [] (by decide +kernel)
def branch137 : Branch :=
  prove (576043549799043423255724183498260480, 404585427672181134847438452651328555, [20023, 16381, 6143, 191, 127, 61, 11], 20023, 4) [] (by decide +kernel)
def branch138 : Branch :=
  prove (26985390003909080144216633721173374402560, 18953025558686160989554387863000533549155, [31231, 24571, 20023, 8191, 191, 127, 11], 31231, 4) [] (by decide +kernel)
def branch139 : Branch :=
  prove (214361909090786035630080, 150592642030403746376335, [6143, 2503, 191, 127, 61, 11], 6143, 4) [branch137, branch138] (by decide +kernel)
def branch140 : Branch :=
  prove (34889633641078456320, 24514511155852799345, [2503, 191, 127, 61, 11], 2503, 3) [branch136, branch139] (by decide +kernel)
def branch141 : Branch :=
  prove (417438194327192932177674240, 293215017888909797501687515, [8191, 1951, 1531, 191, 157, 127, 11], 8191, 4) [] (by decide +kernel)
def branch142 : Branch :=
  prove (1201462306513256327099577183116376145920, 843841153489546371234891436803244239265, [24481, 8191, 191, 157, 127, 61, 11], 24481, 4) [] (by decide +kernel)
def branch143 : Branch :=
  prove (1356049605978853804036251806383126609920, 952419219479173881115611506487089644015, [27631, 12241, 8191, 191, 127, 61], 27631, 4) [] (by decide +kernel)
def branch144 : Branch :=
  prove (49075333163681738710055435957698560, 34469227298294447581180974502808065, [12241, 8191, 191, 157, 127, 61, 11], 12241, 4) [branch142, branch143] (by decide +kernel)
def branch145 : Branch :=
  prove (44374394142720, 31290899681855, [191, 157, 127, 61, 11], 191, 3) [branch135, branch140, branch141, branch144] (by decide +kernel)
def branch146 : Branch :=
  prove (19158644671119360, 13486050109479695, [313, 263, 127, 61], 313, 3) [] (by decide +kernel)
def branch147 : Branch :=
  prove (2350048477258082965872035255553317109616447227881726633084799229624320, 1650515482262616130165932622812109960405682008647584053947592192293065, [1994623, 524287, 160183, 131071, 48991, 16381, 127, 11], 1994623, 3) [] (by decide +kernel)
def branch148 : Branch :=
  prove (1178191216619314199504285146249777957959217991903098846241095680, 827482427638012862664239118275538766175704385564381867624905655, [524287, 160183, 131071, 48991, 16381, 15583, 127, 11], 524287, 3) [branch147] (by decide +kernel)
def branch149 : Branch :=
  prove (427361048071512247502981038080, 300213157314242116636328968595, [8191, 2503, 1531, 487, 127, 11], 8191, 3) [branch148] (by decide +kernel)
def branch150 : Branch :=
  prove (52168096688417022400266240, 36651588000762070154600045, [2503, 1531, 487, 127, 11], 2503, 3) [branch149] (by decide +kernel)
def branch151 : Branch :=
  prove (42238892776493225859263540806756661399663012633767292436480, 29665824018718135395060544818244379079640190331206580198065, [524287, 391711, 131071, 40063, 8191, 487, 127, 11], 524287, 3) [] (by decide +kernel)
def branch152 : Branch :=
  prove (205672265309099890942411989155030025587738542080, 144451334803472926115219335722367605524589006545, [131071, 40063, 12241, 8191, 487, 127, 11], 131071, 3) [branch151] (by decide +kernel)
def branch153 : Branch :=
  prove (1831098438400627725295678746010161009131520, 1286063415908936179218514987249106035758415, [46751, 12241, 8191, 313, 127, 11], 46751, 4) [] (by decide +kernel)
def branch154 : Branch :=
  prove (39166205475715000968850075847239925760, 27508789457101156749984278138416419665, [12241, 8191, 487, 313, 127, 11], 12241, 3) [branch152, branch153] (by decide +kernel)
def branch155 : Branch :=
  prove (63793415359398132024606720, 44822417447196442965733415, [3061, 487, 313, 127, 11], 3061, 3) [branch154] (by decide +kernel)
def branch156 : Branch :=
  prove (231116636160, 163826699905, [157, 127, 61, 11], 157, 2) [branch145, branch146, branch150, branch155] (by decide +kernel)
def branch157 : Branch :=
  prove (238339031040, 168986595965, [157, 131, 61], 157, 3) [] (by decide +kernel)
def branch158 : Branch :=
  prove (2304, 1705, [31, 11, 5], 31, 2) [branch50, branch100, branch101, branch102, branch103, branch104, branch132, branch133, branch156, branch157] (by decide +kernel)
def branch159 : Branch :=
  prove (217128960, 152877895, [61, 37, 23], 61, 2) [] (by decide +kernel)
def branch160 : Branch :=
  prove (17418436230112839082306437120, 12236340762763124814103386715, [6143, 6121, 991, 73, 23], 6143, 4) [] (by decide +kernel)
def branch161 : Branch :=
  prove (184124483243112784326033911316480, 129335227608274975041160231694285, [8191, 7927, 6121, 73, 23], 8191, 3) [] (by decide +kernel)
def branch162 : Branch :=
  prove (98718984437760, 69440069650955, [991, 383, 73, 23], 991, 3) [branch160, branch161] (by decide +kernel)
def branch163 : Branch :=
  prove (16692668053858137453877002240, 11729304643377803132035512635, [6121, 3967, 1471, 73], 6121, 3) [] (by decide +kernel)
def branch164 : Branch :=
  prove (259153920, 182952235, [73, 31, 23], 73, 2) [branch162, branch163] (by decide +kernel)
def branch165 : Branch :=
  prove (31672699453440, 22310947366205, [367, 191, 127, 37, 31], 367, 3) [] (by decide +kernel)
def branch166 : Branch :=
  prove (226387226667897782292971520, 159065343948003016389094795, [3061, 1471, 991, 191, 127, 37], 3061, 4) [] (by decide +kernel)
def branch167 : Branch :=
  prove (4711315928116101120, 3309191386991961665, [16381, 127, 61, 47, 23, 19], 16381, 3) [] (by decide +kernel)
def branch168 : Branch :=
  prove (5190442551009607680, 3645746716381413355, [18047, 8191, 127, 61, 23, 19], 18047, 4) [] (by decide +kernel)
def branch169 : Branch :=
  prove (8982042428697477120, 6309099335031191915, [31231, 8191, 127, 47, 23, 19], 31231, 3) [] (by decide +kernel)
def branch170 : Branch :=
  prove (10080640087432888320, 7080792827388758215, [35051, 8191, 61, 47, 19], 35051, 4) [] (by decide +kernel)
def branch171 : Branch :=
  prove (10160015206231572480, 7136548692281608555, [35327, 8191, 127, 61, 47, 19], 35327, 4) [] (by decide +kernel)
def branch172 : Branch :=
  prove (10666175384078254080, 7492093337975146955, [37087, 8191, 127, 47, 23], 37087, 3) [] (by decide +kernel)
def branch173 : Branch :=
  prove (287591010140160, 202014003234965, [8191, 127, 61, 47, 23, 19], 8191, 3) [branch167, branch168, branch169, branch170, branch171, branch172] (by decide +kernel)
def branch174 : Branch :=
  prove (41688760320, 29323632995, [151, 61, 47, 23], 151, 3) [] (by decide +kernel)
def branch175 : Branch :=
  prove (1342199316194191544657782778845326213120, 942681045776257212583668872002442275885, [16381, 12241, 733, 61, 47, 19], 16381, 4) [] (by decide +kernel)
def branch176 : Branch :=
  prove (6856768660848515841082722877440, 4816631582944026771779838775195, [8191, 6121, 751, 367, 61, 19], 8191, 4) [] (by decide +kernel)
def branch177 : Branch :=
  prove (22519796074587095040, 15822112991111697485, [751, 607, 487, 367], 751, 3) [] (by decide +kernel)
def branch178 : Branch :=
  prove (61365855191040, 43260903302405, [607, 367, 61, 47], 607, 3) [] (by decide +kernel)
def branch179 : Branch :=
  prove (100930682880, 71270021915, [367, 61, 47, 19], 367, 3) [branch175, branch176, branch177, branch178] (by decide +kernel)
def branch180 : Branch :=
  prove (64033935851520, 45146937233845, [607, 383, 61, 47, 23], 607, 4) [] (by decide +kernel)
def branch181 : Branch :=
  prove (105318973440, 74377161835, [383, 61, 47, 23, 19], 383, 4) [branch180] (by decide +kernel)
def branch182 : Branch :=
  prove (274268160, 194196245, [61, 47, 23, 19], 61, 3) [branch173, branch174, branch179, branch181] (by decide +kernel)
def branch183 : Branch :=
  prove (6081158295060480, 4279480904269105, [367, 191, 151, 127, 47, 31], 367, 4) [] (by decide +kernel)
def branch184 : Branch :=
  prove (603799494852587413363191119892971520, 424265941339835745613720011071478565, [4831, 3967, 3061, 751, 733, 127], 4831, 4) [] (by decide +kernel)
def branch185 : Branch :=
  prove (479328784859810238250323730951742597973037904021076049920, 336650322181565615043390278988372199316003296795660314865, [131071, 12241, 8191, 7933, 6007, 733, 151, 127], 131071, 4) [] (by decide +kernel)
def branch186 : Branch :=
  prove (5713920, 4131835, [61, 23, 19], 61, 2) [] (by decide +kernel)
def branch187 : Branch :=
  prove (92160, 67735, [31, 23, 19], 31, 2) [branch159, branch164, branch165, branch166, branch182, branch183, branch184, branch185, branch186] (by decide +kernel)
def branch188 : Branch :=
  prove (944024443695771296401981440, 663092397299326288408377665, [9343, 8191, 6143, 487, 127, 47], 9343, 3) [] (by decide +kernel)
def branch189 : Branch :=
  prove (1445417438878017570677792440320, 1015283149458708616686227262295, [8191, 6143, 6091, 751, 73, 61], 8191, 4) [] (by decide +kernel)
def branch190 : Branch :=
  prove (3093194845716480, 2175110045893255, [751, 127, 73, 61], 751, 2) [branch189] (by decide +kernel)
def branch191 : Branch :=
  prove (4113291018240, 2896285014505, [127, 73, 61, 47], 127, 2) [branch188, branch190] (by decide +kernel)
def branch192 : Branch :=
  prove (434257920, 312402655, [61, 47, 37], 61, 2) [branch191] (by decide +kernel)
def branch193 : Branch :=
  prove (145920, 108965, [37, 31], 37, 1) [branch192] (by decide +kernel)
def branch194 : Branch :=
  prove (6, 5, [5], 5, 1) [branch2, branch26, branch158, branch187, branch193] (by decide +kernel)
def branch195 : Branch :=
  prove (1, 1, [], 3, 0) [branch194] (by decide +kernel)

theorem root_refuted : Refuted (BalanceProfile.sharpCfg 9 6 66) (1, 1, [], 3, 0) := by
  have h : Refuted config (1, 1, [], 3, 0) := branch195.property
  unfold BalanceProfile.sharpCfg
  rw [tab_9_6_66_ok]
  exact h
end
end SharpCheck.SixCertificate

open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  have fin : BalanceProfile.Finite 9 6 (2^66) :=
    BalanceProfile.finite_of_sharp_frontier (by decide) SharpCheck.SixCertificate.root_refuted
  refine ⟨2^66, ?_⟩
  intro p hp h400 hp3 T hT E _ _
  by_contra! hB
  have E2 : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-9)*3^6*(∏ r ∈ T, r) := by
    simpa only [show 3*3 = 9 by decide, show (9:ℕ)^3 = 3^6 by decide] using E
  have c : BalanceProfile.Data 9 6 (2^66) T :=
    BalanceProfile.extract hp h400 hp3 (by omega) hB hT E2
  exact fin T c (BalanceProfile.gap (by decide) c)
