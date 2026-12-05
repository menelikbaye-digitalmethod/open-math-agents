import OMAStatements.S_mo_334123

/-!
# Two growth cases for weighted totative sums

Let S(n) be the sum of f on the positive integers through n. Grouping its terms
by their greatest common divisor with n identifies S with a multiplicative
Dirichlet convolution on indices coprime to a cutoff factorial M.

A nonzero limit of S(n)/n forces S(a) = a on those indices. A nonzero limit
of S(n) forces S(a) = 1 there. Comparing the sums at Ms−1 and Ms+1 gives a
shift relation for f in each case. The linear-growth case forces f = 1 by
factoring a square. The constant-limit case confines the support to primes
dividing M and then isolates a single term between equal partial sums.
For an eventually periodic f, affine formulas for partial sums over periods
let us compare the two coprime pairs just above and below multiples of M.

Original question by Alexander Kalmynin, https://mathoverflow.net/questions/334123.
The gcd-fiber argument is the weighted analogue of Mathlib's Nat.sum_totient.
-/

namespace OMA.R_mo_334123_R1

open Finset Filter
open scoped Topology
open OMA.S_mo_334123 (phiF)

private theorem partialSum_succ (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n + 1), f k) = (∑ k ∈ Icc 1 n, f k) + f (n + 1) :=
  sum_Icc_succ_top (by omega) f

private theorem sum_gcd_fiber (f : ℕ → ℂ)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {d t : ℕ} (hd : 0 < d) :
    (∑ k ∈ Icc 1 (d * t) with k.gcd (d * t) = d, f k) = f d * phiF f t := by
  classical
  rw [phiF, mul_sum]
  symm
  apply sum_bij (fun k _ => d * k)
  · intro k hk
    obtain ⟨⟨hkpos, hkt⟩, hcop⟩ := (mem_filter.mp hk).imp_left mem_Icc.mp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hkpos, Nat.mul_le_mul_left d hkt⟩,
      by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro b hb
    obtain ⟨⟨hbpos, hbt⟩, hgcd⟩ := (mem_filter.mp hb).imp_left mem_Icc.mp
    have hdb : d ∣ b := hgcd ▸ Nat.gcd_dvd_left b (d * t)
    obtain ⟨a, rfl⟩ := hdb
    rw [Nat.gcd_mul_left] at hgcd
    have ha : 0 < a := Nat.pos_of_mul_pos_left hbpos
    refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, Nat.le_of_mul_le_mul_left hbt hd⟩, ?_⟩, rfl⟩
    exact (Nat.mul_eq_left hd.ne').mp hgcd
  · intro a ha
    exact (hm _ _ hd (mem_Icc.mp (mem_filter.mp ha).1).1).symm

/-- Grouping the summands by their gcd with n gives a Dirichlet convolution. -/
theorem partialSum_divisors (f : ℕ → ℂ)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Icc 1 n, f k) = ∑ d ∈ n.divisors, f d * phiF f (n / d) := by
  rw [← sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k n) (t := n.divisors)
    (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn.ne'⟩) f]
  apply sum_congr rfl
  intro d hd
  have hdpos := Nat.pos_of_mem_divisors hd
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mem_divisors hd
  rw [Nat.mul_div_cancel_left t hdpos]
  exact sum_gcd_fiber f hm hdpos

private theorem arithmetic_mult (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) :
    ∃ F : ArithmeticFunction ℂ, F.IsMultiplicative ∧ ∀ n, 0 < n → F n = f n := by
  let F : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
  have hpos {n : ℕ} (hn : 0 < n) : F n = f n := if_neg hn.ne'
  refine ⟨F, ⟨(hpos Nat.one_pos).trans h1, ?_⟩, fun _ h => hpos h⟩
  intro m n hc
  rcases m.eq_zero_or_pos with rfl | hmpos
  · simp
  rcases n.eq_zero_or_pos with rfl | hnpos
  · simp
  simpa only [hpos hmpos, hpos hnpos, hpos (Nat.mul_pos hmpos hnpos)] using hm m n hmpos hnpos hc

/-- Away from the primes of the cutoff factorial, the usual partial sum agrees
with the Dirichlet convolution of the two multiplicative functions. -/
theorem partialSum_model (f G : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hG1 : G 1 = 1)
    (hG : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n)
    (N : ℕ) (htail : ∀ n ≥ N, phiF f n = G n) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ H : ArithmeticFunction ℂ, H.IsMultiplicative ∧
      ∀ n : ℕ, 0 < n → M.Coprime n → (∑ k ∈ Icc 1 n, f k) = H n := by
  obtain ⟨F, hF, hFpos⟩ := arithmetic_mult f h1 (fun m n a b _ => hm m n a b)
  obtain ⟨A, hA, hApos⟩ := arithmetic_mult G hG1 hG
  refine ⟨(N + 2).factorial, (by omega : 2 ≤ N + 2).trans (Nat.self_le_factorial _),
    F * A, hF.mul hA, ?_⟩
  intro n hn hc
  rw [partialSum_divisors f hm hn, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => F i * A j)]
  apply sum_congr rfl
  intro d hd
  have hdn := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hq := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
  rw [hFpos d hdpos, hApos _ hq]
  congr 1
  by_cases hlarge : N ≤ n / d
  · exact htail _ hlarge
  · have heq : n / d = 1 := Nat.eq_one_of_dvd_coprimes hc
        (Nat.dvd_factorial hq (by omega)) (Nat.div_dvd_of_dvd hdn)
    simp [heq, phiF, h1, hG1]

/-- The progression Mak+1 tends to infinity and stays coprime to both M and a. -/
theorem dilation_progression (S : ℕ → ℂ) {M : ℕ} (hM : 2 ≤ M)
    (H : ArithmeticFunction ℂ) (hmult : H.IsMultiplicative)
    (hmodel : ∀ n : ℕ, 0 < n → M.Coprime n → S n = H n)
    {a : ℕ} (ha : 0 < a) (hMa : M.Coprime a) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto (fun k => a * b k) atTop atTop ∧
      ∀ k, S (a * b k) = S a * S (b k) := by
  let b (k : ℕ) := M * a * k + 1
  have hb (k : ℕ) : 0 < b k := Nat.succ_pos _
  have hMb (k : ℕ) : M.Coprime (b k) := by simp [b, Nat.mul_assoc]
  have hab (k : ℕ) : a.Coprime (b k) := by
    simp [b, Nat.mul_comm M a, Nat.mul_assoc]
  have hbt : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => k) _ tendsto_id
    intro k
    dsimp [b]
    have : 1 ≤ M * a := Nat.mul_pos (by omega) ha
    nlinarith
  have habt : Tendsto (fun k => a * b k) atTop atTop := by
    apply tendsto_atTop_mono (f := b) _ hbt
    intro k
    nlinarith [hb k]
  refine ⟨b, hbt, habt, fun k => ?_⟩
  rw [hmodel a ha hMa, hmodel (b k) (hb k) (hMb k),
    hmodel (a * b k) (Nat.mul_pos ha (hb k)) (hMa.mul_right (hMb k)),
    hmult.map_mul_of_coprime (hab k)]

/-- A nonzero mean determines every partial sum at an index coprime to M. -/
private theorem partialSum_eq_index (S : ℕ → ℂ) {M : ℕ} (hM : 2 ≤ M)
    (H : ArithmeticFunction ℂ) (hmult : H.IsMultiplicative)
    (hmodel : ∀ n : ℕ, 0 < n → M.Coprime n → S n = H n)
    {c : ℂ} (hc : c ≠ 0) (hmean : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 c))
    {a : ℕ} (ha : 0 < a) (hMa : M.Coprime a) : S a = a := by
  obtain ⟨b, hbt, habt, hprod⟩ := dilation_progression S hM H hmult hmodel ha hMa
  have hscaled (k : ℕ) :
      S a / (a : ℂ) * (S (b k) / (b k : ℂ)) =
        S (a * b k) / (a * b k : ℕ) := by
    rw [hprod k, Nat.cast_mul]
    ring
  have hlim : Tendsto (fun k => S (a * b k) / (a * b k : ℕ)) atTop
      (𝓝 (S a / (a : ℂ) * c)) :=
    ((hmean.comp hbt).const_mul (S a / (a : ℂ))).congr
      (fun k => hscaled k)
  have h := tendsto_nhds_unique hlim (hmean.comp habt)
  have hdiv : S a / (a : ℂ) = 1 :=
    mul_right_cancel₀ hc (h.trans (one_mul c).symm)
  exact (div_eq_one_iff_eq (by exact_mod_cast ha.ne')).mp hdiv

private theorem partialSum_eq_one (S : ℕ → ℂ) {M : ℕ} (hM : 2 ≤ M)
    (H : ArithmeticFunction ℂ) (hmult : H.IsMultiplicative)
    (hmodel : ∀ n : ℕ, 0 < n → M.Coprime n → S n = H n)
    {c : ℂ} (hc : c ≠ 0) (hlim : Tendsto (S) atTop (𝓝 c))
    {a : ℕ} (ha : 0 < a) (hMa : M.Coprime a) : S a = 1 := by
  obtain ⟨b, hbt, habt, hprod⟩ := dilation_progression S hM H hmult hmodel ha hMa
  have h := ((hlim.comp hbt).const_mul (S a)).congr (fun k => (hprod k).symm)
  exact mul_right_cancel₀ hc ((tendsto_nhds_unique h (hlim.comp habt)).trans (one_mul c).symm)

private theorem coprime_before_multiple {x s : ℕ} (h : 0 < x * s) :
    x.Coprime (x * s - 1) := by
  have hh : (x * s - 1).Coprime (x * s) :=
    (Nat.coprime_self_sub_left h).mpr (by simp)
  exact hh.symm.coprime_dvd_left (Nat.dvd_mul_right _ _)

private theorem shifted_values (f : ℕ → ℂ)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {M : ℕ} (hM : 2 ≤ M) (g : ℕ → ℂ)
    (hs : ∀ a : ℕ, 0 < a → M.Coprime a → (∑ k ∈ Icc 1 a, f k) = g a)
    {s : ℕ} (hspos : 0 < s) :
    f (M * s + 1) = g (M * s + 1) - g (M * s - 1) - f M * f s := by
  have h2 : 2 ≤ M * s := by nlinarith
  have hminus := coprime_before_multiple (x := M) (s := s) (by omega)
  have hplus : M.Coprime (M * s + 1) := by simp
  have h := partialSum_succ f (M * s - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M * s)] at h
  have hp := hs (M * s + 1) (by omega) hplus
  rw [partialSum_succ, h, hs _ (by omega) hminus, hm M s (by omega) hspos] at hp
  linear_combination hp

/-- Comparing the two factorizations of (2Ms+1)² turns the shift relation
into a nonzero constant multiple of f(s) equal to one. -/
private theorem constant_of_shift (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {M : ℕ} (shift : ∀ s : ℕ, 0 < s → f (M * s + 1) = 2 - f M * f s) :
    ∀ n : ℕ, 0 < n → f n = 1 := by
  have identity (s : ℕ) (hs : 0 < s) :
      (f M * f 2 * (2 - f 2)) * f s = 1 := by
    let u := M * (2 * s) + 1
    have hu : 0 < u := Nat.succ_pos _
    have huv : u * u = M * (4 * s * (M * s + 1)) + 1 := by dsimp [u]; ring
    have h := hm u u hu hu
    rw [huv, shift _ (by positivity), hm (4 * s) (M * s + 1) (by positivity) (by positivity),
      hm 4 s (by decide) hs, show f 4 = f 2 * f 2 from hm 2 2 (by decide) (by decide),
      shift s hs] at h
    dsimp [u] at h
    rw [shift _ (by positivity), hm 2 s (by decide) hs] at h
    linear_combination h / 2
  have hone := identity 1 Nat.one_pos
  rw [h1, mul_one] at hone
  intro n hn
  simpa only [hone, one_mul] using identity n hn

/-- In the constant-sum case the shift relation forces f to vanish at M. -/
private theorem zero_of_shift (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {M : ℕ} (hM : 0 < M)
    (shift : ∀ s : ℕ, 0 < s → f (M * s + 1) = -f M * f s) : f M = 0 := by
  by_contra hne
  have hbase : f (M + 1) = -f M := by simpa [h1] using shift 1 Nat.one_pos
  have transfer (s : ℕ) (hs : 0 < s) : f ((M + 1) * s + 1) = -f M * f s := by
    have h := hm (M + 1) (M * s + 1) (by omega) (by positivity)
    rw [show (M + 1) * (M * s + 1) = M * ((M + 1) * s + 1) + 1 by ring,
      shift _ (by positivity), hbase, shift s hs] at h
    apply mul_left_cancel₀ hne
    linear_combination -h
  have h := shift (M + 1) (by omega)
  have h' := transfer M hM
  rw [Nat.mul_comm (M + 1) M] at h'
  rw [hbase] at h
  apply (mul_ne_zero hne hne)
  linear_combination (h' - h) / 2

private theorem value_pow (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {a : ℕ} (ha : 0 < a) (j : ℕ) : f (a ^ j) = f a ^ j := by
  induction j with
  | zero => simpa using h1
  | succ j ih => rw [pow_succ, hm _ _ (pow_pos ha _) ha, ih, pow_succ]

private theorem nonzero_of_dvd (f : ℕ → ℂ)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hf : f n ≠ 0) : f d ≠ 0 := by
  obtain ⟨t, rfl⟩ := hd
  rw [hm d t (Nat.pos_of_mul_pos_right hn) (Nat.pos_of_mul_pos_left hn)] at hf
  exact left_ne_zero_of_mul hf

/-- Every supported prime divides M if f vanishes at all positive shifts Ms+1. -/
private theorem zero_coprime (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {M : ℕ} (hM : 2 ≤ M) (hshift : ∀ s : ℕ, 0 < s → f (M * s + 1) = 0)
    {k : ℕ} (hk : 1 < k) (hc : k.Coprime M) : f k = 0 := by
  let j := M.totient
  have hj : 0 < j := Nat.totient_pos.mpr (by omega)
  have hkpow : 1 < k ^ j := Nat.one_lt_pow hj.ne' hk
  have hd := Nat.mod_add_div (k ^ j) M
  rw [Nat.pow_totient_mod_eq_one hM hc] at hd
  have ht : 0 < k ^ j / M := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, mul_zero] at hd
    omega
  have he : k ^ j = M * (k ^ j / M) + 1 := by omega
  have hz := hshift _ ht
  rw [← he, value_pow f h1 hm (by omega) j] at hz
  exact (eq_zero_of_pow_eq_zero hz)

/-- A multiplicative support with all its primes in M cannot have constant
block sums, unless its only positive member is 1. We construct a large
supported T isolated from every other supported integer within distance M. -/
private theorem isolated_support (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {M : ℕ} (hM : 2 ≤ M)
    (hz : ∀ k : ℕ, 1 < k → k.Coprime M → f k = 0)
    (hblocks : ∀ t : ℕ, (∑ k ∈ Icc 1 (M * t + 1), f k) = 1)
    {a : ℕ} (ha : 1 < a) : f a = 0 := by
  classical
  by_contra hfa
  let small := (Icc 1 M).filter (fun k => f k ≠ 0)
  let D := ∏ k ∈ small, k
  have hD : 0 < D ∧ f D ≠ 0 := by
    apply prod_induction (fun k : ℕ => k) (fun d => 0 < d ∧ f d ≠ 0)
    · intro u v hu hv
      exact ⟨Nat.mul_pos hu.1 hv.1, by rw [hm u v hu.1 hv.1]; exact mul_ne_zero hu.2 hv.2⟩
    · simp [h1]
    · intro k hk
      exact ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
  have dvdD {k : ℕ} (hpos : 0 < k) (hle : k ≤ M) (hk : f k ≠ 0) : k ∣ D :=
    dvd_prod_of_mem (fun i : ℕ => i) (s := small) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, hk⟩)
  let e := 2 * M + 4
  let T := D * D * a ^ e
  have hT : 2 * M + 4 < T :=
    (Nat.lt_pow_self (n := e) ha).trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hD.1 hD.1))
  have hTpos : 0 < T := by omega
  have hfT : f T ≠ 0 := by
    dsimp [T]
    rw [hm _ _ (Nat.mul_pos hD.1 hD.1) (pow_pos (by omega) e), hm D D hD.1 hD.1,
      value_pow f h1 hm (by omega) e]
    exact mul_ne_zero (mul_ne_zero hD.2 hD.2) (pow_ne_zero e hfa)
  let t := (T - 2) / M
  let L := M * t + 1
  have hends : L < T ∧ T ≤ L + M := by
    have hr := Nat.mod_lt (T - 2) (by omega : 0 < M)
    have he := Nat.mod_add_div (T - 2) M
    dsimp [L, t]
    omega
  have isolated (k : ℕ) (hk : k ∈ Ioc L (L + M)) (hne : k ≠ T) : f k = 0 := by
    obtain ⟨hLk, hkR⟩ := mem_Ioc.mp hk
    by_contra hfk
    have hkpos : 0 < k := by omega
    let d := T.gcd k
    have hdT : d ∣ T := Nat.gcd_dvd_left T k
    have hdk : d ∣ k := Nat.gcd_dvd_right T k
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left k hTpos
    have hdle : d ≤ M := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (Nat.le_of_dvd (by omega : 0 < T - k) (Nat.dvd_sub hdT hdk)).trans (by omega)
      · exact (Nat.le_of_dvd (by omega : 0 < k - T) (Nat.dvd_sub hdk hdT)).trans (by omega)
    have hdD := dvdD hdpos hdle (nonzero_of_dvd f hm hkpos hdk hfk)
    have hDT : D ∣ T / d := (Nat.dvd_div_iff_mul_dvd hdT).mpr
      ((mul_dvd_mul_right hdD D).trans (Nat.dvd_mul_right (D * D) (a ^ e)))
    have hcop : D.Coprime (k / d) :=
      (Nat.coprime_div_gcd_div_gcd hdpos).of_dvd_left hDT
    have hqpos := Nat.div_pos (Nat.le_of_dvd hkpos hdk) hdpos
    have hqk := Nat.div_dvd_of_dvd hdk
    have hqM : (k / d).Coprime M := by
      by_contra h
      obtain ⟨p, hp, hpq, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hpD := dvdD hp.pos (Nat.le_of_dvd (by omega) hpM)
        (nonzero_of_dvd f hm hkpos (hpq.trans hqk) hfk)
      exact (hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hpD)) hpq
    have heq : k / d = 1 := by
      by_contra h
      exact nonzero_of_dvd f hm hkpos hqk hfk (hz _ (by omega) hqM)
    have he := Nat.div_mul_cancel hdk
    rw [heq, one_mul] at he
    omega
  have hunion : Icc 1 (L + M) = Icc 1 L ∪ Ioc L (L + M) := by
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 L) (Ioc L (L + M)) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (not_lt_of_ge (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1
  have hsum : (∑ k ∈ Icc 1 (L + M), f k) = (∑ k ∈ Icc 1 L, f k) + f T := by
    rw [hunion, sum_union hdis, sum_eq_single_of_mem T (mem_Ioc.mpr hends) isolated]
  have hR : L + M = M * (t + 1) + 1 := by dsimp [L]; ring
  rw [hR, hblocks, show (∑ k ∈ Icc 1 L, f k) = 1 from hblocks t] at hsum
  exact hfT (by linear_combination -hsum)

/-- A period on a tail propagates to every positive argument by multiplying
the argument by a large power on which f is nonzero. -/
private theorem extend_period (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {a : ℕ} (ha : 1 < a) (hfa : f a ≠ 0) {q T : ℕ}
    (hper : ∀ n ≥ T, f (n + q) = f n) :
    ∀ j n : ℕ, 0 < n → f (q * j + n) = f n := by
  have iterate (j n : ℕ) (hn : T ≤ n) : f (n + q * j) = f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (by omega), ih]
  let K := a ^ (T + 1)
  have hK : T < K := (Nat.lt_succ_self T).trans (Nat.lt_pow_self ha)
  have hfK : f K ≠ 0 := by
    rw [show f K = f a ^ (T + 1) from value_pow f h1 hm (by omega) _]
    exact pow_ne_zero _ hfa
  intro j n hn
  have hle := (Nat.le_mul_of_pos_left K hn)
  have h := iterate (j * K) (n * K) (by omega)
  rw [show n * K + q * (j * K) = (q * j + n) * K by ring,
    hm _ K (by omega) (by omega), hm n K hn (by omega)] at h
  exact mul_right_cancel₀ hfK h

/-- For a positive period q take B = Mq. Periodicity makes the partial sums
affine on each residue class modulo B. The coprime pairs (B±1,2B±1)
give incompatible equations when f(q) = 0. -/
private theorem periodic_values (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    {M q : ℕ} (hM : 2 ≤ M) (hq : 0 < q)
    (H : ArithmeticFunction ℂ) (hmult : H.IsMultiplicative)
    (hmodel : ∀ n : ℕ, 0 < n → M.Coprime n → (∑ k ∈ Icc 1 n, f k) = H n)
    (hper : ∀ j n : ℕ, 0 < n → f (q * j + n) = f n) :
    ∀ n : ℕ, 0 < n → f n = 1 := by
  by_cases hfq : f q = 0
  swap
  · intro n hn
    have h := hper (n - 1) q hq
    rw [show q * (n - 1) + q = q * n by rw [← Nat.mul_succ, show (n - 1).succ = n by omega],
      hm _ _ hq hn] at h
    exact mul_left_cancel₀ hfq (h.trans (mul_one _).symm)
  exfalso
  let B := M * q
  have hB : 2 ≤ B := hM.trans (Nat.le_mul_of_pos_right M hq)
  have hMB : M ∣ B := Nat.dvd_mul_right M q
  let S (n : ℕ) := ∑ k ∈ Icc 1 n, f k
  let A := S B
  have hstep := partialSum_succ f
  change ∀ n, S (n + 1) = S n + f (n + 1) at hstep
  have hSB (t r : ℕ) : S (B * t + r) = S (B * t) + S r := by
    induction r with
    | zero => simp [S]
    | succ r ih =>
      rw [← Nat.add_assoc, hstep, hstep r, ih,
        show B * t + r + 1 = q * (M * t) + (r + 1) by dsimp [B]; ring,
        hper _ _ (by omega)]
      ring
  have hBt (t : ℕ) : S (B * t) = (t : ℂ) * A := by
    induction t with
    | zero => simp [S]
    | succ t ih => rw [Nat.mul_succ, hSB, ih, Nat.cast_succ]; dsimp [A]; ring
  have plus (t : ℕ) : S (B * t + 1) = (t : ℂ) * A + 1 := by
    rw [hSB, hBt, show S 1 = 1 by simp [S, h1]]
  have minus (t : ℕ) (ht : 0 < t) : S (B * t - 1) = (t : ℂ) * A := by
    have h := hstep (B * t - 1)
    rw [Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < B) ht), hBt] at h
    have hz : f (B * t) = 0 := by
      rw [show B * t = q * (M * t) by dsimp [B]; ring, hm _ _ hq (Nat.mul_pos (by omega) ht),
        hfq, zero_mul]
    simpa [hz] using h.symm
  have hprod (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hBx : B.Coprime x) (hBy : B.Coprime y)
      (hxy : x.Coprime y) : S (x * y) = S x * S y := by
    change (∑ k ∈ Icc 1 (x * y), f k) = (∑ k ∈ Icc 1 x, f k) * (∑ k ∈ Icc 1 y, f k)
    rw [hmodel _ (Nat.mul_pos hx hy) ((hBx.mul_right hBy).of_dvd_left hMB),
      hmodel _ hx (hBx.of_dvd_left hMB), hmodel _ hy (hBy.of_dvd_left hMB),
      hmult.map_mul_of_coprime hxy]
  have eplus := hprod (B * 1 + 1) (B * 2 + 1) (by omega) (by omega) (by simp) (by simp)
    (by rw [show B * 2 + 1 = (B * 1 + 1) * 2 - 1 by omega]
        exact coprime_before_multiple (by omega))
  rw [show (B * 1 + 1) * (B * 2 + 1) = B * (2 * B + 3) + 1 by ring,
    plus, plus, plus] at eplus
  have eminus := hprod (B * 1 - 1) (B * 2 - 1) (by omega) (by omega)
    (coprime_before_multiple (by omega)) (coprime_before_multiple (by omega))
    (by rw [show B * 2 - 1 = (B * 1 - 1) * 2 + 1 by omega]; simp)
  have hminusprod : (B * 1 - 1) * (B * 2 - 1) = B * (2 * B - 3) + 1 := by
    zify [show 1 ≤ B * 1 by omega, show 1 ≤ B * 2 by omega, show 3 ≤ 2 * B by omega]
    ring
  rw [hminusprod, plus, minus 1 (by decide), minus 2 (by decide)] at eminus
  push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * B)] at eplus eminus
  have ha : A = 1 / 3 := by linear_combination (eplus - eminus) / 3
  rw [ha] at eplus
  have hfalse : 3 * (B : ℂ) = 1 := by linear_combination 9 * eplus / 2
  have : 3 * B = 1 := by exact_mod_cast hfalse
  omega

/-- In the bounded case, prove eventual periodicity of f or convergence of its
partial sums to a nonzero limit. -/
def H1 : Prop := ∀ (f : ℕ → ℂ), f 1 = 1 →
  (∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) →
  (∃ G : ℕ → ℂ, G 1 = 1 ∧
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n) ∧
    ∃ N : ℕ, ∀ n ≥ N, phiF f n = G n) →
  (∃ B : ℝ, ∀ n : ℕ, ‖∑ k ∈ Icc 1 n, f k‖ ≤ B) →
  (∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ n ≥ T, f (n + q) = f n) ∨
  (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 n, f k) atTop (𝓝 c))

/-- In the unbounded case, prove eventual periodicity of f or convergence of its
Cesàro mean to a nonzero limit. -/
def H2 : Prop := ∀ (f : ℕ → ℂ), f 1 = 1 →
  (∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) →
  (∃ G : ℕ → ℂ, G 1 = 1 ∧
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n) ∧
    ∃ N : ℕ, ∀ n ≥ N, phiF f n = G n) →
  (∀ B : ℝ, ∃ n : ℕ, B < ‖∑ k ∈ Icc 1 n, f k‖) →
  (∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ n ≥ T, f (n + q) = f n) ∨
  (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, f k) / n) atTop (𝓝 c))

theorem main : H1 → H2 → type_of% @OMA.S_mo_334123.main := by
  intro hbounded hgrowth f h1 hm htail
  let S (n : ℕ) := ∑ k ∈ Icc 1 n, f k
  have hcases : (∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ n ≥ T, f (n + q) = f n) ∨
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto S atTop (𝓝 c)) ∨
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n : ℕ => S n / n) atTop (𝓝 c)) := by
    by_cases hb : ∃ B : ℝ, ∀ n, ‖S n‖ ≤ B
    · exact (hbounded f h1 hm htail hb).imp_right Or.inl
    · push Not at hb
      exact (hgrowth f h1 hm htail hb).imp_right Or.inr
  obtain ⟨G, hG1, hG, N, hN⟩ := htail
  obtain ⟨M, hM, H, hmult, hmodel⟩ := partialSum_model f G h1 hm hG1 hG N hN
  rcases hcases with ⟨q, hq, T, hper⟩ | ⟨c, hc, hlim⟩ | ⟨c, hc, hlim⟩
  · by_cases hsupport : ∃ a : ℕ, 1 < a ∧ f a ≠ 0
    · obtain ⟨a, ha, hfa⟩ := hsupport
      exact Or.inr (periodic_values f h1 hm hM hq H hmult hmodel
        (extend_period f h1 hm ha hfa hper))
    · left
      intro n hn
      split_ifs with he
      · simpa [he] using h1
      · exact Classical.byContradiction (fun h => hsupport ⟨n, by omega, h⟩)
  · left
    have hs := fun a ha hMa => partialSum_eq_one S hM H hmult hmodel hc hlim (a := a) ha hMa
    have shift (s : ℕ) (h : 0 < s) : f (M * s + 1) = -f M * f s := by
      simpa using shifted_values f hm hM (fun _ => 1) hs h
    have hzero := zero_of_shift f h1 hm (by omega : 0 < M) shift
    have hz (s : ℕ) (h : 0 < s) : f (M * s + 1) = 0 := by simp [shift s h, hzero]
    intro n hn
    split_ifs with he
    · simpa [he] using h1
    · exact isolated_support f h1 hm hM (fun _ hk hcop => zero_coprime f h1 hm hM hz hk hcop)
        (fun t => hs _ (by positivity) (by simp)) (by omega)
  · right
    apply constant_of_shift f h1 hm
    intro s h
    have h2 : 1 ≤ M * s := Nat.mul_pos (by omega) h
    have hs := shifted_values f hm hM (fun n => (n : ℂ)) (fun _ ha hMa =>
      partialSum_eq_index S hM H hmult hmodel hc hlim ha hMa) h
    rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_one] at hs
    linear_combination hs

end OMA.R_mo_334123_R1
