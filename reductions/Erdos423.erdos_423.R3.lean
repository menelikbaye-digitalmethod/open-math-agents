import FormalConjectures.ErdosProblems.«423»

-- Credit: @jangsa

/-!
# Erdős 423: two-scale correlations of omissions

For an odd prime p, the p consecutive integers centered at u sum to p*u.
If all these integers occur in the Hofstadter sequence, they form a block,
so p*u occurs too. Thus an omission at p*q*t forces an omission in each of
[q*t - p/2, q*t + p/2] and [p*t - q/2, p*t + q/2], once the endpoints are positive.

The finite sieve hypothesis is sequence-independent. Choose a finite set of
odd primes with large sum of reciprocals. On a period given by their product,
the divisibility indicators are independent by the Chinese remainder theorem.
Their sum has mean M and variance at most M, hence the fraction with fewer
than two such divisors is at most M/(M-1)^2. The divergence of the reciprocal
prime sum permits arbitrarily large M, and a bounded remainder of the period
has no effect on the density.

The remaining hypothesis concerns affine correlations of the omitted set at
two fixed dilations. It asks for control of simultaneous holes in two bounded
windows. No assertion about their separate marginal densities is assumed.
-/

namespace OMA.R_Erdos423_erdos_423_R3

open Erdos423 Finset Filter
open scoped Classical

/-- A periodic sieve for integers divisible by fewer than two chosen odd primes. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ∃ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 2 < p) ∧
  ∀ᶠ N : ℕ in atTop, (((Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m)).card : ℝ) ≤ ε * N

/-- For each pair of odd prime lengths, simultaneous holes near the two centers have density zero. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsHofstadterSeq a → ∀ p q : ℕ,
  p.Prime → q.Prime → 2 < p → 2 < q → p ≠ q →
  ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (((Icc 1 N).filter (fun t => (∃ u ∈ Icc (q * t - p / 2) (q * t + p / 2), u ∉ Set.range (fun i : ℕ => a (i + 1))) ∧
      (∃ v ∈ Icc (p * t - q / 2) (p * t + q / 2), v ∉ Set.range (fun i : ℕ => a (i + 1))))).card : ℝ)
      ≤ ε * N

open Asymptotics

private lemma block_mem {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : (∑ l ∈ Icc i j, a l) ∈ (Set.range fun i : ℕ => a (i + 1)) := by
  let x := ∑ l ∈ Icc i j, a l
  have hxj : a j < x := by
    have hsub : ({i, j} : Finset ℕ) ⊆ Icc i j := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_Icc.mpr ⟨le_rfl, hij.le⟩
      · rw [mem_singleton] at hk
        subst k
        exact mem_Icc.mpr ⟨hij.le, le_rfl⟩
    have h := sum_le_sum_of_subset (f := a) hsub
    rw [sum_pair hij.ne] at h
    have hpos := ha.le_apply i hi
    change a i + a j ≤ x at h
    omega
  have hex : ∃ n : ℕ, x ≤ a (n + 1) := ⟨x, by have := ha.le_apply (x + 1) (by omega); omega⟩
  let n := Nat.find hex
  have hn : x ≤ a (n + 1) := Nat.find_spec hex
  have hjn : j < n + 1 := (ha.lt_iff_lt (by omega) (by omega)).mp (hxj.trans_le hn)
  have hprev : a n < x := by
    have h : ¬ x ≤ a (n - 1 + 1) := Nat.find_min hex (show n - 1 < n by omega)
    rwa [show n - 1 + 1 = n by omega, not_le] at h
  by_contra hm
  have hlt : x < a (n + 1) := lt_of_le_of_ne hn (fun h => hm ⟨n, h.symm⟩)
  have hgreedy := (ha.2.2 (n + 1) (by omega)).2.2 x (by simpa using hprev) hlt
  exact hgreedy ⟨i, j, hi, by omega, by omega, rfl⟩

private lemma contiguous_values {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {i k : ℕ}
    (hi : 1 ≤ i) (h : ∀ x ∈ Icc (a i) (a i + k), x ∈ (Set.range fun i : ℕ => a (i + 1))) :
    ∀ r ≤ k, a (i + r) = a i + r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    obtain ⟨j, hj⟩ := h (a i + (r + 1)) (mem_Icc.mpr ⟨by omega, by omega⟩)
    change a (j + 1) = a i + (r + 1) at hj
    have hlt : i + r < j + 1 := (ha.lt_iff_lt (by omega) (by omega)).mp
      (by rw [ih (by omega), hj]; omega)
    have hle : j + 1 ≤ i + (r + 1) := by
      by_contra! hgt
      have h₀ := (ha.lt_iff_lt (by omega) (by omega)).mpr
        (show i + r < i + (r + 1) by omega)
      have h₁ := (ha.lt_iff_lt (by omega) (by omega)).mpr hgt
      rw [ih (by omega)] at h₀
      change a (i + (r + 1)) < a (j + 1) at h₁
      rw [hj] at h₁
      omega
    obtain heq : i + (r + 1) = j + 1 := by omega
    change a (i + (r + 1)) = _
    rw [heq]
    exact hj

private lemma hole_at_center {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {p c : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hc : p / 2 < c)
    (hm : p * c ∉ (Set.range fun i : ℕ => a (i + 1))) : ∃ u ∈ Icc (c - p / 2) (c + p / 2), u ∉ Set.range (fun i : ℕ => a (i + 1)) := by
  by_contra hnone
  push Not at hnone
  let d := p / 2
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
  have heq : p = 2 * d + 1 := by dsimp [d]; omega
  have hd : 0 < d := by dsimp [d]; omega
  obtain ⟨j, hj⟩ := hnone (c - d) (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  let i := j + 1
  change a i = c - d at hj
  have hpos : 1 ≤ i := by dsimp [i]; omega
  have hcc : ∀ r ≤ 2 * d, a (i + r) = c - d + r := by
    intro r hr
    rw [← hj]
    exact contiguous_values ha hpos (by rw [hj, show c - d + 2 * d = c + d by omega]; exact hnone) r hr
  let s := Icc i (i + 2 * d)
  have hmap (k : ℕ) (hk : k ∈ s) : i + (i + 2 * d - k) ∈ s := by
    change k ∈ Icc i (i + 2 * d) at hk
    exact mem_Icc.mpr ⟨by omega, by have := mem_Icc.mp hk; omega⟩
  have hreflect : ∑ k ∈ s, a (i + (i + 2 * d - k)) = ∑ k ∈ s, a k := by
    apply sum_bij (fun k _ => i + (i + 2 * d - k)) hmap
    · intro k hk l hl he
      have hk' := mem_Icc.mp hk
      have hl' := mem_Icc.mp hl
      omega
    · intro k hk
      have hk' := mem_Icc.mp hk
      exact ⟨_, hmap k hk, by omega⟩
    · simp
  have hpair (k : ℕ) (hk : k ∈ s) : a k + a (i + (i + 2 * d - k)) = 2 * c := by
    have hk' := mem_Icc.mp hk
    have hleft := hcc (k - i) (by omega)
    rw [show i + (k - i) = k by omega] at hleft
    rw [hleft, hcc _ (by omega)]
    omega
  have hcount : s.card = p := by dsimp [s]; rw [Nat.card_Icc, heq]; omega
  have hsum : ∑ k ∈ s, a k = p * c := by
    have h : (∑ k ∈ s, (a k + a (i + (i + 2 * d - k)))) = ∑ _k ∈ s, (2 * c) := sum_congr rfl hpair
    rw [sum_add_distrib, hreflect, sum_const, smul_eq_mul, hcount] at h
    nlinarith
  apply hm
  rw [← hsum]
  exact block_mem ha hpos (show i < i + 2 * d by omega)

private lemma count_at_term {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {n : ℕ} (hn : 1 ≤ n) :
    ((Icc 1 (a n)).filter (fun m => m ∉ (Set.range fun i : ℕ => a (i + 1)))).card = a n - n := by
  have hset : (Icc 1 (a n)).filter (fun m => m ∈ (Set.range fun i : ℕ => a (i + 1))) = (Icc 1 n).image a := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image, Set.mem_range]
    constructor
    · rintro ⟨⟨_, hmn⟩, j, rfl⟩
      refine ⟨j + 1, ⟨by omega, ?_⟩, rfl⟩
      by_contra! h
      have h' := (ha.lt_iff_lt hn (by omega)).mpr h
      omega
    · rintro ⟨j, ⟨hj, hjn⟩, rfl⟩
      refine ⟨⟨hj.trans (ha.le_apply j hj), ?_⟩, j - 1, ?_⟩
      · by_contra! h
        have h' := (ha.lt_iff_lt hn hj).mp h
        omega
      · rw [show j - 1 + 1 = j by omega]
  have hinj : Set.InjOn a (↑(Icc 1 n) : Set ℕ) := by
    intro i hi j hj h
    have hi' := (mem_Icc.mp (mem_coe.mp hi)).1
    have hj' := (mem_Icc.mp (mem_coe.mp hj)).1
    exact le_antisymm (by by_contra! hlt; exact ((ha.lt_iff_lt hj' hi').mpr hlt).ne h.symm)
      (by by_contra! hlt; exact ((ha.lt_iff_lt hi' hj').mpr hlt).ne h)
  have hp := card_filter_add_card_filter_not (s := Icc 1 (a n)) (fun m => m ∈ (Set.range fun i : ℕ => a (i + 1)))
  rw [hset, card_image_of_injOn hinj] at hp
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hp
  omega

private lemma omissions {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (hsieve : H1) (hcorr : H2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((Icc 1 N).filter (fun m => m ∉ (Set.range fun i : ℕ => a (i + 1)))).card : ℝ) ≤ ε * N := by
  obtain ⟨P, hP, hpoor⟩ := hsieve (ε / 3) (by positivity)
  let B := P.sup id
  let Q := P.offDiag
  let δ : ℝ := ε / 3 / (Q.card + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C (w : ℕ × ℕ) (N : ℕ) := (Icc 1 N).filter fun t =>
    (∃ u ∈ Icc (w.2 * t - w.1 / 2) (w.2 * t + w.1 / 2), u ∉ Set.range (fun i : ℕ => a (i + 1))) ∧
    (∃ v ∈ Icc (w.1 * t - w.2 / 2) (w.1 * t + w.2 / 2), v ∉ Set.range (fun i : ℕ => a (i + 1)))
  have hQ (w : ℕ × ℕ) (hw : w ∈ Q) : ∀ᶠ N : ℕ in atTop, ((C w N).card : ℝ) ≤ δ * N := by
    obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.mp hw
    exact hcorr a ha w.1 w.2 (hP _ h₁).1 (hP _ h₂).1 (hP _ h₁).2 (hP _ h₂).2 hne δ hδ
  have hall : ∀ᶠ N : ℕ in atTop, ∀ w ∈ Q, ((C w N).card : ℝ) ≤ δ * N := by
    simpa only [Filter.eventually_all_finset] using hQ
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (((B ^ 2 : ℕ) : ℝ) / (ε / 3))
  have hsmall (N : ℕ) (hN : K ≤ N) : (B ^ 2 : ℝ) ≤ ε / 3 * N := by
    have h := (div_lt_iff₀ (show 0 < ε / 3 by positivity)).mp hK
    push_cast at h
    calc (B ^ 2 : ℝ) ≤ K * (ε / 3) := h.le
      _ ≤ ε / 3 * N := by rw [mul_comm (ε / 3)]; gcongr
  filter_upwards [hpoor, hall, eventually_ge_atTop K] with N hNpoor hNQ hNK
  let U := Q.biUnion fun w => (C w N).image (fun t => w.1 * w.2 * t)
  have hcover : (Icc 1 N).filter (fun m => m ∉ (Set.range fun i : ℕ => a (i + 1))) ⊆
      (Icc 1 (B ^ 2) ∪ (Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m)) ∪ U := by
    intro m hm
    obtain ⟨hmN, hmA⟩ := mem_filter.mp hm
    have ⟨hm₁, hm₂⟩ := mem_Icc.mp hmN
    by_cases hsm : m ≤ B ^ 2
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hm₁, hsm⟩))
    by_cases hfp : ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hmN, hfp⟩))
    push Not at hfp
    obtain ⟨p, hp, q, hq, hpq, t, rfl⟩ := hfp
    have hpB : p ≤ B := le_sup (f := id) hp
    have hqB : q ≤ B := le_sup (f := id) hq
    have hpq1 : 1 ≤ p * q := Nat.mul_pos (hP _ hp).1.pos (hP _ hq).1.pos
    have ht₁ : 1 ≤ t := by by_contra! h; interval_cases t; simp at hm₁
    have ht₂ : t ≤ N := le_trans (by simpa using Nat.mul_le_mul_right t hpq1) hm₂
    have hcp : p / 2 < q * t := by
      by_contra! h
      have hbound := Nat.mul_le_mul hpB ((le_trans h (Nat.div_le_self p 2)).trans hpB)
      rw [← mul_assoc, ← pow_two] at hbound
      exact hsm hbound
    have hcq : q / 2 < p * t := by
      by_contra! h
      have hbound := Nat.mul_le_mul hqB ((le_trans h (Nat.div_le_self q 2)).trans hqB)
      rw [← mul_assoc, mul_comm q p, ← pow_two] at hbound
      exact hsm hbound
    have hpH := hole_at_center ha (hP _ hp).1 (hP _ hp).2 hcp (by simpa [mul_assoc] using hmA)
    have hqH := hole_at_center ha (hP _ hq).1 (hP _ hq).2 hcq (by simpa [mul_left_comm, mul_comm, mul_assoc] using hmA)
    refine mem_union_right _ (mem_biUnion.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hpq⟩, ?_⟩)
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht₁, ht₂⟩, hpH, hqH⟩, rfl⟩
  have hU : (U.card : ℝ) ≤ Q.card * (δ * N) := by
    have hbound : U.card ≤ ∑ w ∈ Q, (C w N).card := by
      exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    calc (U.card : ℝ) ≤ ∑ w ∈ Q, ((C w N).card : ℝ) := by exact_mod_cast hbound
      _ ≤ ∑ _w ∈ Q, δ * N := sum_le_sum hNQ
      _ = Q.card * (δ * N) := by rw [sum_const, nsmul_eq_mul]
  have hδQ : (Q.card : ℝ) * δ ≤ ε / 3 := by
    dsimp [δ]
    rw [mul_comm, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hcount := (card_le_card hcover).trans (card_union_le _ _)
  have hcount' : ((Icc 1 N).filter (fun m => m ∉ (Set.range fun i : ℕ => a (i + 1)))).card ≤
      B ^ 2 + ((Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m)).card + U.card := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      hcount.trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hcountR : (((Icc 1 N).filter (fun m => m ∉ (Set.range fun i : ℕ => a (i + 1)))).card : ℝ) ≤
      (B : ℝ) ^ 2 + ((Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m)).card + U.card := by exact_mod_cast hcount'
  have hU' : (U.card : ℝ) ≤ ε / 3 * N := hU.trans (by rw [← mul_assoc]; gcongr)
  linarith [hsmall N hNK]

theorem main : H1 → H2 → type_of% @Erdos423.erdos_423 := by
  intro hsieve hcorr a ha
  rw [isLittleO_iff]
  intro c hc
  let ε := min c 1 / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hε₂ : 2 * ε ≤ c := by dsimp [ε]; linarith [min_le_left c 1]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (omissions ha hsieve hcorr hε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hna : n ≤ a n := ha.le_apply n hn₁
  have hh := hN (a n) ((le_max_left _ _).trans (hn.trans hna))
  rw [count_at_term ha hn₁, Nat.cast_sub hna] at hh
  have hnaR : (n : ℝ) ≤ a n := by exact_mod_cast hna
  have hle : (a n : ℝ) ≤ 2 * n := by
    nlinarith [mul_le_mul_of_nonneg_right hε₁ (show (0 : ℝ) ≤ a n by positivity)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hnaR),
    abs_of_nonneg (Nat.cast_nonneg n)]
  calc (a n : ℝ) - n ≤ ε * a n := hh
    _ ≤ ε * (2 * n) := by gcongr
    _ ≤ c * n := by rw [← mul_assoc, mul_comm ε 2]; gcongr

end OMA.R_Erdos423_erdos_423_R3
