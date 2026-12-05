import FormalConjectures.ErdosProblems.«252»
import Mathlib.NumberTheory.LSeries.PrimesInAP

open ArithmeticFunction Finset
open scoped Nat ArithmeticFunction.sigma BigOperators

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_two := by
  have hσ (x L : ℕ) (hx : 0 < x) (hL : 0 < L) (hd : ∀ d, 2 ≤ d → d ≤ L → ¬ d ∣ x) :
      1 ≤ (σ 2 x : ℝ) / x ^ 2 ∧ (σ 2 x : ℝ) / x ^ 2 ≤ 1 + 1 / L := by
    have hrat : (σ 2 x : ℝ) / x ^ 2 = ∑ d ∈ x.divisors, (1 : ℝ) / d ^ 2 := by
      rw [sigma_eq_sum_div, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun d h => ?_
      have hD := Nat.dvd_of_mem_divisors h
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors h).ne'
      have hq0 : ((x / d : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hx hD) (Nat.pos_of_mem_divisors h)).ne'
      have hm : ((x / d : ℕ) : ℝ) * d = x := by exact_mod_cast Nat.div_mul_cancel hD
      rw [Nat.cast_pow, ← hm, mul_pow]; field_simp
    have htel (m : ℕ) (hLm : L ≤ m) :
        ∑ d ∈ Ico (L + 1) (m + 1), (1 : ℝ) / d ^ 2 ≤ 1 / L - 1 / m := by
      induction m, hLm using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        rw [show i + 1 + 1 = (i + 1).succ from rfl, sum_Ico_succ_top (by omega)]
        have hiR : (0 : ℝ) < i := by exact_mod_cast hL.trans_le hi
        have hstep : (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 1 / i - 1 / ((i : ℝ) + 1) := by
          rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) hiR]; nlinarith
        push_cast; linarith
    rw [hrat, ← sum_erase_add _ _ (Nat.one_mem_divisors.mpr hx.ne')]
    simp only [Nat.cast_one, one_pow, div_one]
    have hsub : x.divisors.erase 1 ⊆ Ico (L + 1) (max L x + 1) := fun d h => by
      obtain ⟨h1, h⟩ := mem_erase.mp h
      have := Nat.pos_of_mem_divisors h; have := Nat.divisor_le h
      have : L < d := by by_contra! hle; exact hd d (by omega) hle (Nat.dvd_of_mem_divisors h)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have h0 : 0 ≤ ∑ d ∈ x.divisors.erase 1, (1 : ℝ) / d ^ 2 := sum_nonneg fun _ _ => by positivity
    have hs := sum_le_sum_of_subset_of_nonneg hsub (f := fun d : ℕ => (1 : ℝ) / d ^ 2) fun _ _ _ => by positivity
    have ht := htel (max L x) (le_max_left _ _)
    have hm0 : (0 : ℝ) ≤ 1 / (max L x : ℕ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hσ2 (x : ℕ) (hx : 0 < x) : (σ 2 x : ℝ) ≤ 2 * x ^ 2 := by
    have h := (hσ x 1 hx one_pos (by omega)).2; norm_num at h
    exact (div_le_iff₀ (by positivity)).mp h
  have hg (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
      ((n - 1).factorial : ℝ) * σ 2 (n + j + 2) / (n + j + 2).factorial ≤ (4 / n) * (1 / 2 : ℝ) ^ j := by
    have hfac : (n : ℝ) * 2 ^ j * (n - 1).factorial ≤ (n + j).factorial := by
      have h1 := (Nat.mul_le_mul_left n.factorial (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) j)).trans
        Nat.factorial_mul_pow_le_factorial
      have hnf : n.factorial = n * (n - 1).factorial := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rfl
      rw [hnf, mul_right_comm] at h1; exact_mod_cast h1
    have hr : ((n - 1).factorial : ℝ) / (n + j).factorial ≤ 1 / (n * 2 ^ j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]; exact hfac
    have hnum : (σ 2 (n + j + 2) : ℝ) ≤ 2 * ((n : ℝ) + j + 2) ^ 2 := by
      exact_mod_cast hσ2 (n + j + 2) (by omega)
    have hrat : ((n : ℝ) + j + 2) / ((n : ℝ) + j + 1) ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j])
    calc _ ≤ ((n - 1).factorial : ℝ) * (2 * ((n : ℝ) + j + 2) ^ 2) / (n + j + 2).factorial := by gcongr
      _ = 2 * (((n : ℝ) + j + 2) / ((n : ℝ) + j + 1)) * (((n - 1).factorial : ℝ) / (n + j).factorial) := by
        rw [show n + j + 2 = (n + j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ (n + j)]
        push_cast; field_simp; ring
      _ ≤ 2 * 2 * (1 / (n * 2 ^ j)) := by gcongr
      _ = _ := by rw [div_pow]; ring
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let f (n : ℕ) : ℝ := (σ 2 n : ℝ) / n.factorial
  have hs : Summable f := (summable_nat_add_iff (k := 4)).mp <|
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => by simpa [f, show 2 + j + 2 = j + 4 by omega] using hg 2 le_rfl j)
      (hgeom.mul_left (4 / (2 : ℝ)))
  rintro ⟨q, hq⟩
  obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max (q.den + 1) 100)
    (q := 420) (a := 1) (by decide) (by simp)
  have hmod' : p % 420 = 1 := hmod
  have hp100 : 100 ≤ p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp100R : (100 : ℝ) ≤ p := by exact_mod_cast hp100
  let x := (p + 1) / 2
  have hdiv (d : ℕ) (h2 : 2 ≤ d) (h10 : d ≤ 10) (hd : d ∣ x) : False := by
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hr2 := hr.two_le; have hr10 := (Nat.le_of_dvd (by omega) hrd).trans h10
    have hr210 : r ∣ 210 := by interval_cases r <;> first | decide | exact absurd hr (by decide)
    have hrx : r ∣ 210 * (p / 420) + 1 := by simpa [show x = 210 * (p / 420) + 1 by omega] using hrd.trans hd
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right (hr210.trans (dvd_mul_right _ _))).mpr hrx)
  have hS2 : σ 2 2 = 5 := by rw [sigma_apply, Nat.prime_two.divisors]; norm_num
  have hSmul : σ 2 (p + 1) = 5 * σ 2 x := by
    rw [show p + 1 = 2 * x by omega,
      isMultiplicative_sigma.map_mul_of_coprime (Nat.odd_iff.mpr (by omega)).coprime_two_left, hS2]
  have hxR : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hpxR : (p : ℝ) + 1 = 2 * x := by exact_mod_cast (by omega : p + 1 = 2 * x)
  have hsig_eq : (σ 2 (p + 1) : ℝ) / (p * (p + 1)) = (5 / 4 : ℝ) * ((p + 1) / p) * ((σ 2 x : ℝ) / x ^ 2) := by
    rw [hSmul]; push_cast; rw [hpxR]; field_simp; ring
  have hrough := hσ x 10 (by omega) (by decide) hdiv
  have hpLo : (1 : ℝ) ≤ (p + 1) / p := (le_div_iff₀ hpR).mpr (by linarith)
  have hpHi : ((p : ℝ) + 1) / p ≤ 12 / 11 := (div_le_iff₀ hpR).mpr (by linarith)
  have hlow : (5 / 4 : ℝ) ≤ (σ 2 (p + 1) : ℝ) / (p * (p + 1)) := by
    rw [hsig_eq]; nlinarith [mul_le_mul_of_nonneg_left hpLo (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hhigh : (σ 2 (p + 1) : ℝ) / (p * (p + 1)) ≤ 3 / 2 := by
    rw [hsig_eq]
    calc _ ≤ (5 / 4 : ℝ) * (12 / 11) * (1 + 1 / 10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpHi (by norm_num)) hrough.2 (by positivity) (by norm_num)
      _ = 3 / 2 := by norm_num
  let F := (p - 1).factorial
  have hF : (0 : ℝ) < F := by exact_mod_cast Nat.factorial_pos (p - 1)
  have hqD : q.den ∣ F := Nat.dvd_factorial q.pos (by omega)
  let z : ℤ := q.num * ((F / q.den : ℕ) : ℤ)
  have hz : (z : ℝ) = F * ∑' n, f n := by
    have hq' : (q : ℝ) = ∑' n, f n := hq
    rw [← hq', Rat.cast_def]; dsimp only [z]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hqD (Nat.cast_ne_zero.mpr q.den_nz)]; ring
  let A : ℕ := ∑ j ∈ range p, σ 2 j * (F / j.factorial)
  have hA : (F : ℝ) * ∑ j ∈ range p, f j = A := by
    dsimp [A]; rw [mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjF : j.factorial ∣ F := Nat.factorial_dvd_factorial (by have := mem_range.mp hj; omega)
    rw [Nat.cast_mul, Nat.cast_div hjF (by positivity)]; dsimp [f]; ring
  have hpFact : p.factorial = p * F := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp [F, hk, Nat.factorial_succ]
  have hpTerm : (F : ℝ) * f p = p + 1 / p := by
    have hsp : σ 2 p = 1 + p ^ 2 := by simpa [sum_range_succ] using sigma_apply_prime_pow (k := 2) (i := 1) hp
    dsimp [f]; rw [hsp, hpFact]; push_cast; field_simp; ring
  have hp1Term : (F : ℝ) * f (p + 1) = (σ 2 (p + 1) : ℝ) / (p * (p + 1)) := by
    dsimp [f]; rw [Nat.factorial_succ, hpFact]; push_cast; field_simp
  let tail : ℝ := ∑' j : ℕ, (F : ℝ) * σ 2 (p + j + 2) / (p + j + 2).factorial
  have hscale : (F : ℝ) * ∑' j, f (j + (p + 2)) = tail := by
    rw [← tsum_mul_left]; refine tsum_congr fun j => ?_
    rw [show j + (p + 2) = p + j + 2 by omega]; simp only [f, mul_div_assoc]
  have hsplit : (z : ℝ) = A + p + 1 / p + (σ 2 (p + 1) : ℝ) / (p * (p + 1)) + tail := by
    rw [hz, ← hs.sum_add_tsum_nat_add (p + 2), sum_range_succ, sum_range_succ,
      mul_add, mul_add, mul_add, hA, hpTerm, hp1Term, hscale]; ring
  have htail0 : 0 ≤ tail := tsum_nonneg fun _ => by positivity
  have htail : tail ≤ 8 / p := by
    have ht := Summable.of_nonneg_of_le (fun _ => by positivity) (hg p (by omega)) (hgeom.mul_left (4 / (p : ℝ)))
    refine (ht.tsum_le_tsum (hg p (by omega)) (hgeom.mul_left (4 / (p : ℝ)))).trans_eq ?_
    rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hsum : 1 / (p : ℝ) + 8 / p ≤ 9 / 100 := by
    rw [← add_div]; exact (div_le_div_iff₀ hpR (by norm_num)).2 (by linarith)
  have hfrac : (0 : ℝ) < 1 / p := by positivity
  let b : ℤ := (A : ℤ) + p
  have hb1 : b + 1 < z := by exact_mod_cast (show (b : ℝ) + 1 < z by dsimp [b]; push_cast; linarith)
  have hb2 : z < b + 2 := by exact_mod_cast (show (z : ℝ) < b + 2 by dsimp [b]; push_cast; linarith)
  omega
