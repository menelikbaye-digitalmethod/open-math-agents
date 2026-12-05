import OMAStatements.S_oeis_a308617

/-!
# Prime separators for OEIS A308617

The least winning power divides every member of a triple. Earlier work on this
problem used that observation to enumerate possible witnesses. Here the kernel
checks every witness with least winning power at most 23. The remaining cases
ask for a prime strictly between three specified divisors of least common
multiples. They distinguish a repeated least power from a unique least power.
-/

namespace OMA.R_oeis_a308617_R2

open Nat Finset OMA.S_oeis_a308617

lemma winning_power {x p : ℕ} (hx : 1 < x) (h : a088387 x = p) :
    p ∈ x.primeFactors ∧ ∀ t ∈ x.primeFactors, t ^ x.factorization t ≤ p ^ x.factorization p := by
  rw [a088387, if_neg (by omega)] at h
  simp only [Nat.primeFactorsList_count_eq] at h
  obtain ⟨q, hq, hmax⟩ := x.primeFactors.exists_mem_eq_sup (Nat.nonempty_primeFactors.mpr hx)
    (fun t => t ^ x.factorization t)
  have hqpos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega : x ≠ 0)
    (Nat.dvd_of_mem_primeFactors hq)
  rw [hmax, (Nat.prime_of_mem_primeFactors hq).pow_minFac (by omega)] at h
  subst p
  exact ⟨hq, fun t ht => hmax ▸ Finset.le_sup (f := fun s => s ^ x.factorization s) ht⟩

lemma divides_common_multiple {x p d m : ℕ} (hx : 1 < x) (h : a088387 x = p)
    (hd : p ^ x.factorization p ≤ d) (hm : ∀ t ∈ Icc 1 d, t ∣ m) : x ∣ m := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd m x).2
  intro q j hq hdiv
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have mem := Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q hj).trans hdiv, (by omega : x ≠ 0)⟩
  have bound := Nat.pow_le_pow_right hq.pos ((hq.pow_dvd_iff_le_factorization (by omega)).1 hdiv)
  exact hm _ (mem_Icc.mpr ⟨Nat.pow_pos hq.pos, bound.trans (((winning_power hx h).2 q mem).trans hd)⟩)

lemma divisor_choices (fs : List ℕ) (hfs : ∀ f ∈ fs, 0 < f) {k : ℕ} (hk : k ∣ fs.prod) :
    k ∈ fs.foldr (fun f xs => ((List.range (f+1)).filter (fun i => decide (i ∣ f))).flatMap
      (fun i => xs.map (i * ·))) [1] := by
  induction fs generalizing k with
  | nil => simpa using Nat.dvd_one.mp hk
  | cons f fs ih =>
    obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (by simpa using hk : k ∣ f * fs.prod)
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr ?_, by simpa using hi⟩, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_of_dvd (hfs f (by simp)) hi)
    · exact List.mem_map.mpr ⟨j, ih (fun a ha => hfs a (by simp [ha])) hj, rfl⟩

lemma prime_bounds {q r x low high : ℕ} (hgap : consecutivePrimes q r)
    (hx : x ∈ Icc q r) (hl : low = 1 ∨ low.Prime) (hlx : low < x)
    (hxh : x < high) (hh : high.Prime) : Icc q r ⊆ Icc low high := by
  obtain ⟨hq, hr, hqr, hbetween⟩ := hgap
  obtain ⟨hqx, hxr⟩ := mem_Icc.mp hx
  have hlo : low ≤ q := by
    rcases hl with rfl | hl
    · exact hq.one_le
    · by_contra! h
      exact hbetween _ (mem_Ioo.mpr ⟨h, by omega⟩) hl
  have hhi : r ≤ high := by
    by_contra! h
    exact hbetween _ (mem_Ioo.mpr ⟨by omega, h⟩) hh
  exact Icc_subset_Icc hlo hhi

lemma count_within_bounds {q r p e m low high : ℕ} (hgap : consecutivePrimes q r)
    (hp : p.Prime) (hmin : ∀ y ∈ solutions q r p, e ≤ y.factorization p)
    (hm : ∀ t ∈ Icc 1 (p ^ e), t ∣ m) (bounds : Icc q r ⊆ Icc low high)
    (count : ((Icc low high).filter (fun y => p ^ e ∣ y ∧ (p ^ e * p ∣ y ∨ y ∣ m))).card ≤ 2 ∨
      ((Icc low high).filter (fun y => p ^ e ∣ y ∧ a088387 y = p)).card ≤ 2) :
    (solutions q r p).card ≤ 2 := by
  have info {y : ℕ} (hy : y ∈ solutions q r p) :
      y ∈ Icc low high ∧ 1 < y ∧ p ^ e ∣ y ∧ a088387 y = p := by
    obtain ⟨hmem, hlab⟩ := Finset.mem_filter.mp hy
    have hypos := hgap.1.one_lt.trans_le (Finset.mem_Icc.mp hmem).1
    exact ⟨bounds hmem, hypos, (hp.pow_dvd_iff_le_factorization (by omega)).2 (hmin y hy), hlab⟩
  rcases count with hs | hs
  · apply (Finset.card_le_card _).trans hs
    intro y hy
    obtain ⟨hmem, hypos, hdiv, hlab⟩ := info hy
    refine mem_filter.mpr ⟨hmem, hdiv, ?_⟩
    by_cases he : e < y.factorization p
    · left
      rw [← pow_succ]
      exact (hp.pow_dvd_iff_le_factorization (by omega)).2 he
    · right
      exact divides_common_multiple hypos hlab (Nat.pow_le_pow_right hp.pos (by omega)) hm
  · apply (Finset.card_le_card _).trans hs
    intro y hy
    obtain ⟨hmem, _, hdiv, hlab⟩ := info hy
    exact mem_filter.mpr ⟨hmem, hdiv, hlab⟩

/-- The divisibility conditions in the two hypotheses characterize hits of exactly this exponent. -/
theorem winning_iff_divisors {x p e : ℕ} (hx : 1 < x) (hp : p.Prime) :
    (a088387 x = p ∧ x.factorization p = e) ↔
    0 < e ∧ p ^ e ∣ x ∧ x ∣ (Icc 1 (p ^ e)).lcm id := by
  constructor
  · rintro ⟨hlabel, rfl⟩
    have hmem := (winning_power hx hlabel).1
    exact ⟨hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem),
      Nat.ordProj_dvd x p, divides_common_multiple hx hlabel le_rfl (fun _ hj => Finset.dvd_lcm hj)⟩
  rintro ⟨he, hd, hL⟩
  change x ∣ Nat.lcmUpto (p ^ e) at hL
  have hpos := pow_ne_zero e hp.ne_zero
  have exponents {s : ℕ} (hs : s.Prime) : x.factorization s ≤ Nat.log s (p ^ e) := by
    rw [← Nat.factorization_lcmUpto _ hs]
    exact (hs.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).mp ((Nat.ordProj_dvd x s).trans hL)
  have hupper := exponents hp
  rw [Nat.log_pow hp.one_lt] at hupper
  have heq := hupper.antisymm ((hp.pow_dvd_iff_le_factorization (by omega)).mp hd)
  have hm := hp.mem_primeFactors ((dvd_pow_self _ he.ne').trans hd) (by omega : x ≠ 0)
  have hmax : x.primeFactors.sup (fun s => s ^ x.factorization s) = p ^ e := by
    refine le_antisymm (Finset.sup_le ?_) ?_
    · intro s hs
      have hprime := Nat.prime_of_mem_primeFactors hs
      exact (Nat.le_log_iff_pow_le hprime.one_lt hpos).mp (exponents hprime)
    · exact heq ▸ Finset.le_sup (f := fun s => s ^ x.factorization s) hm
  exact ⟨by simp only [a088387, if_neg (by omega : ¬x ≤ 1), Nat.primeFactorsList_count_eq,
    hmax, hp.pow_minFac he.ne'], heq⟩

private lemma factorial_sieve {n b : ℕ} (hn : 2 ≤ n) (hs : n ≤ b*b)
    (hc : Nat.gcd n (Nat.factorialBinarySplitting b) = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro t ht hts htn
  have hsb : n.sqrt ≤ b := (Nat.sqrt_le_sqrt hs).trans_eq (Nat.sqrt_eq b)
  have htf := Nat.dvd_factorial (by omega : 0 < t) (hts.trans hsb)
  rw [Nat.factorial_eq_factorialBinarySplitting] at htf
  have h := Nat.dvd_gcd htn htf
  rw [hc] at h
  have := Nat.dvd_one.mp h
  omega

private lemma mem_slice {xs : List ℕ} {k : ℕ} (hn : xs.length ≤ 960) (hk : k ∈ xs) :
    ∃ i : Fin 60, k ∈ (xs.drop (16*i.val)).take 16 := by
  obtain ⟨j, hlen, hj⟩ := List.getElem_of_mem hk
  refine ⟨⟨j/16, by omega⟩, List.mem_iff_getElem.mpr ⟨j%16, ?_, ?_⟩⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop]
    simpa only [Nat.div_add_mod] using hj

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma small_minimum {q r p x : ℕ} (hgap : consecutivePrimes q r) (hp : p.Prime)
    (hx : x ∈ solutions q r p) (hmin : ∀ y ∈ solutions q r p, x.factorization p ≤ y.factorization p)
    (hd : p ^ x.factorization p ≤ 23) : (solutions q r p).card ≤ 2 := by
  -- Each prime other than the winner contributes at most its largest power below the bound.
  let factors (d b : ℕ) := ((List.range (d+1)).filter (fun s => decide (s.Prime ∧ s ≠ b))).map
    (fun s => s ^ Nat.log s d)
  let choices (fs : List ℕ) := fs.foldr (fun f xs =>
    ((List.range (f+1)).filter (fun i => decide (i ∣ f))).flatMap (fun i => xs.map (i * ·))) [1]
  let test (n : ℕ) : Bool :=
    if n ≤ 64 then decide n.Prime
    else if n ≤ 4096 then n.gcd (Nat.factorialBinarySplitting 64) == 1
    else if n ≤ 1048576 then n.gcd (Nat.factorialBinarySplitting 1024) == 1
    else if n ≤ 67108864 then n.gcd (Nat.factorialBinarySplitting 8192) == 1
    else decide (n ≤ 5476000000) && (n.gcd (Nat.factorialBinarySplitting 74000) == 1)
  have prime_of_test {n : ℕ} (h : test n = true) : n.Prime := by
    dsimp only [test] at h
    split at h
    · simpa using h
    split at h
    · exact factorial_sieve (by omega) (b := 64) (by omega) (beq_iff_eq.mp h)
    split at h
    · exact factorial_sieve (by omega) (b := 1024) (by omega) (beq_iff_eq.mp h)
    split at h
    · exact factorial_sieve (by omega) (b := 8192) (by omega) (beq_iff_eq.mp h)
    obtain ⟨hsize, hg⟩ := Bool.and_eq_true_iff.mp h
    exact factorial_sieve (by omega) (b := 74000) (of_decide_eq_true hsize) (beq_iff_eq.mp hg)
  let safe (b d m w : ℕ) : Prop :=
    let below := (List.range' 1 160).find? (fun t => test (w - t))
    let above := (List.range' 1 160).find? (fun t => test (w + t))
    let l := w - below.getD (w - 1)
    let h := w + above.getD 0
    (l = 1 ∨ test l = true) ∧ l < w ∧ w < h ∧ test h = true ∧
    (((Icc l h).filter (fun y => d ∣ y ∧ (d*b ∣ y ∨ y ∣ m))).card ≤ 2 ∨
     ((Icc l h).filter (fun y => d ∣ y ∧ a088387 y = b)).card ≤ 2)
  have cert : ∀ b : Fin 24, ∀ j : Fin 5, b.val.Prime → 0 < j.val → b.val ^ j.val ≤ 23 →
      let d := b.val ^ j.val
      let fs := factors d b.val
      (∀ f ∈ fs, 0 < f) ∧ (∀ t ∈ Icc 1 d, t ∣ d * fs.prod) ∧ (choices fs).length ≤ 960 := by
    dsimp only [choices, factors]
    decide +kernel
  have windows : ∀ block : Fin 60, ∀ b : Fin 24, ∀ j : Fin 5,
      b.val.Prime → 0 < j.val → b.val ^ j.val ≤ 23 →
      let d := b.val ^ j.val
      let fs := factors d b.val
      ∀ k ∈ ((choices fs).drop (16*block.val)).take 16, safe b.val d (d * fs.prod) (d*k) := by
    intro block
    fin_cases block <;> dsimp only [safe, test, choices, factors] <;> decide +kernel
  obtain ⟨hmem, hlabel⟩ := Finset.mem_filter.mp hx
  have hxpos := hgap.1.one_lt.trans_le (mem_Icc.mp hmem).1
  have hfp := (winning_power hxpos hlabel).1
  have he := hp.factorization_pos_of_dvd (by omega : x ≠ 0) (Nat.dvd_of_mem_primeFactors hfp)
  let e := x.factorization p
  let d := p ^ e
  let fs := factors d p
  have hpd : p ≤ d := by simpa [d] using (Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he))
  have he5 : e < 5 := by
    by_contra! h
    have hl := Nat.pow_le_pow_left hp.two_le 5
    have hh := Nat.pow_le_pow_right hp.pos h
    change p ^ e ≤ 23 at hd
    norm_num at hl
    omega
  obtain ⟨hf, hm, hlen⟩ := cert ⟨p, by change d ≤ 23 at hd; omega⟩ ⟨e, he5⟩ hp he hd
  change (∀ f ∈ fs, 0 < f) at hf
  change (∀ t ∈ Icc 1 d, t ∣ d * fs.prod) at hm
  change (choices fs).length ≤ 960 at hlen
  have hxm := divides_common_multiple hxpos hlabel (le_rfl : p ^ x.factorization p ≤ d) hm
  obtain ⟨k, hk⟩ : d ∣ x := Nat.ordProj_dvd x p
  have hkm : k ∣ fs.prod := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp (hk ▸ hxm)
  obtain ⟨i, hi⟩ := mem_slice hlen (divisor_choices fs hf hkm)
  have hs := windows i ⟨p, by change d ≤ 23 at hd; omega⟩ ⟨e, he5⟩ hp he hd
  change ∀ k ∈ ((choices fs).drop (16*i.val)).take 16, safe p d (d * fs.prod) (d*k) at hs
  have certx : safe p d (d * fs.prod) x := hk ▸ hs k hi
  obtain ⟨hl, hlx, hxh, hh, count⟩ := certx
  exact count_within_bounds hgap hp hmin hm (prime_bounds hgap hmem (hl.imp_right prime_of_test) hlx hxh (prime_of_test hh)) count

/-- A triple forces every winning power in its gap to exceed 23. -/
theorem small_power_exclusion {q r p : ℕ} (hgap : consecutivePrimes q r) (hp : p.Prime)
    (hthree : 2 < (solutions q r p).card) {w : ℕ} (hw : w ∈ solutions q r p) :
    23 < p ^ w.factorization p := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (solutions q r p) (fun n => n.factorization p)
    (Finset.card_pos.mp (by omega))
  by_contra! h
  exact (Nat.not_le_of_gt hthree) (small_minimum hgap hp hx hmin
    ((Nat.pow_le_pow_right hp.pos (hmin w hw)).trans h))

/-- The bound on the least winning power rules out triples in every gap of width at most 49. -/
theorem short_gap {q r p : ℕ} (hgap : consecutivePrimes q r) (hp : p.Prime)
    (hwidth : r - q ≤ 49) : (solutions q r p).card ≤ 2 := by
  by_contra! hthree
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (solutions q r p) (fun w => w.factorization p)
    (Finset.card_pos.mp (by omega))
  let d := p ^ x.factorization p
  have hd : 23 < d := small_power_exclusion hgap hp hthree hx
  have h24 : d ≠ 24 := by
    intro h
    change p ^ x.factorization p = 24 at h
    have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p ^ x.factorization p by rw [h]; decide)
    have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p ^ x.factorization p by rw [h]; decide)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  have coords {w : ℕ} (hw : w ∈ solutions q r p) : q ≤ w ∧ w ≤ r ∧ d ∣ w := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1
    have hn := hgap.1.one_lt.trans_le hl
    exact ⟨hl, hr, (hp.pow_dvd_iff_le_factorization (by omega)).2 (hmin w hw)⟩
  have separated {a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) (hne : a ≠ b) :
      a + d ≤ b ∨ b + d ≤ a := by
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (by simpa only [Nat.mul_succ] using (Nat.mul_le_mul_left d h))
    · exact Or.inr (by simpa only [Nat.mul_succ] using (Nat.mul_le_mul_left d h))
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hthree
  obtain ⟨al, ar, ad⟩ := coords ha
  obtain ⟨bl, br, bd⟩ := coords hb
  obtain ⟨cl, cr, cd⟩ := coords hc
  rcases separated ad bd hab with h₁ | h₁ <;> rcases separated ad cd hac with h₂ | h₂ <;>
    rcases separated bd cd hbc with h₃ | h₃ <;> omega

/-- Two witnesses use the same smallest winning power. -/
def H1 : Prop :=
  ∀ p e f : ℕ, p.Prime → 23 < p ^ e → e ≤ f →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ e ∣ y → y ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ z → z ∣ (Icc 1 (p ^ f)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

/-- The other two witnesses use strictly higher powers of the same prime. -/
def H2 : Prop :=
  ∀ p e f g : ℕ, p.Prime → 23 < p ^ e → e < f → e < g →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ y → y ∣ (Icc 1 (p ^ f)).lcm id →
      p ^ g ∣ z → z ∣ (Icc 1 (p ^ g)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308617.main := by
  intro repeated unique q r p hgap hp htwo
  by_contra hne
  have hthree : 2 < (solutions q r p).card := by omega
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (solutions q r p) (fun n => n.factorization p)
    (Finset.card_pos.mp (by omega))
  have large := small_power_exclusion hgap hp hthree hx
  have hits {w : ℕ} (hw : w ∈ solutions q r p) :
      p ^ w.factorization p ∣ w ∧ w ∣ (Icc 1 (p ^ w.factorization p)).lcm id := by
    obtain ⟨hint, hlabel⟩ := Finset.mem_filter.mp hw
    exact ((winning_iff_divisors (hgap.1.one_lt.trans_le (mem_Icc.mp hint).1) hp).mp ⟨hlabel, rfl⟩).2
  have excludes {a b c : ℕ} (ha : a ∈ solutions q r p) (hb : b ∈ solutions q r p)
      (hc : c ∈ solutions q r p) :
      ¬ ∃ t : ℕ, t.Prime ∧ min a (min b c) < t ∧ t < max a (max b c) := by
    obtain ⟨al, ar⟩ := mem_Icc.mp (Finset.mem_filter.mp ha).1
    obtain ⟨bl, br⟩ := mem_Icc.mp (Finset.mem_filter.mp hb).1
    obtain ⟨cl, cr⟩ := mem_Icc.mp (Finset.mem_filter.mp hc).1
    rintro ⟨t, ht, hlow, hhigh⟩
    exact hgap.2.2.2 t (mem_Ioo.mpr ⟨(le_min al (le_min bl cl)).trans_lt hlow,
      hhigh.trans_le (max_le ar (max_le br cr))⟩) ht
  have remaining : 1 < ((solutions q r p).erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp remaining
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨xd, xl⟩ := hits hx
  obtain ⟨yd, yl⟩ := hits hy
  obtain ⟨zd, zl⟩ := hits hz
  rcases (hmin y hy).eq_or_lt with he | he
  · rw [← he] at yd yl
    exact excludes hx hy hz (repeated p _ _ hp large (hmin z hz) x y z xd xl yd yl zd zl
      hyx.symm hzx.symm hyz)
  rcases (hmin z hz).eq_or_lt with hf | hf
  · rw [← hf] at zd zl
    exact excludes hx hz hy (repeated p _ _ hp large (hmin y hy) x z y xd xl zd zl yd yl
      hzx.symm hyx.symm hyz.symm)
  exact excludes hx hy hz (unique p _ _ _ hp large he hf x y z xd xl yd yl zd zl
    hyx.symm hzx.symm hyz)

end OMA.R_oeis_a308617_R2
