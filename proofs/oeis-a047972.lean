import OMAStatements.S_oeis_a047972

/-!
Convergence to one would force all sufficiently large primes into short
windows around the midpoints of adjacent squares. A Selberg upper-bound
sieve controls the number of primes in those windows, and Chebyshev's
lower bound contradicts the resulting count.
-/

section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace A047972Sieve

noncomputable def G (z : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, ((μ d : ℤ) : ℝ)^2 / (d.totient : ℝ)

theorem G_pos {z : ℕ} (hz : 1 ≤ z) : 0 < G z := by
  unfold G
  have h1 : 1 ∈ Icc 1 z := mem_Icc.mpr ⟨le_rfl, hz⟩
  have h1' : ((((μ 1 : ℤ) : ℝ)^2 / ((1 : ℕ).totient : ℝ))) = 1 := by simp
  have h := single_le_sum (f := fun d : ℕ => ((μ d : ℤ) : ℝ)^2 / (d.totient : ℝ))
    (fun d _ => by positivity) h1
  linarith

private theorem squarefree_times_square (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, Squarefree a ∧ 0 < b ∧ n = a * b ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n, 1, hs, by decide, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, m, hm⟩ := hs
    have hmpos : 0 < m := by
      by_contra! hz
      have hm0 : m = 0 := by omega
      simp [hm0] at hm
      omega
    have hmn : m < n := by
      have hp2 : 1 < p * p := by nlinarith [hp.two_le]
      rw [hm]
      nlinarith
    obtain ⟨a, b, ha, hb, hr⟩ := ih m hmn hmpos
    refine ⟨a, p * b, ha, Nat.mul_pos hp.pos hb, ?_⟩
    rw [hm, hr]
    ring

private theorem reciprocal_square_sum_range (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, 1 / (((i + 1 : ℕ) : ℝ) ^ 2) ≤ 2 - 1 / (k : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      norm_num
    have hk1 : 1 ≤ k := by omega
    have hp : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    have hterm : 1 / (((k + 1 : ℕ) : ℝ)^2) ≤ 1 / (k : ℝ) - 1 / (((k + 1 : ℕ) : ℝ)) := by
      push_cast
      have hp1 : 0 < (k : ℝ) + 1 := by positivity
      field_simp [hp, hp1]
      nlinarith
    rw [sum_range_succ]
    have hi := ih hk1
    change _ ≤ 2 - 1 / (((k + 1 : ℕ) : ℝ))
    linarith

private theorem sum_Icc_one_eq_shift {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ a ∈ Icc 1 n, f a = ∑ i ∈ range n, f (i + 1) := by
  have hx : Icc 1 n = Ico 1 (n + 1) := by ext a; simp
  rw [hx, sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

private theorem reciprocal_square_sum (z : ℕ) :
    ∑ b ∈ Icc 1 z, 1 / ((b : ℝ)^2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  rw [sum_Icc_one_eq_shift]
  exact (reciprocal_square_sum_range z hz).trans (sub_le_self _ (by positivity))

private theorem harmonic_le_squarefree_product (z : ℕ) :
    ∑ n ∈ Icc 1 z, 1 / (n : ℝ) ≤
      (∑ a ∈ (Icc 1 z).filter Squarefree, 1 / (a : ℝ)) *
        (∑ b ∈ Icc 1 z, 1 / ((b : ℝ) ^ 2)) := by
  classical
  let S := Icc 1 z
  let T := S.filter Squarefree
  have hx (n : {n // n ∈ S}) : ∃ a b : ℕ,
      Squarefree a ∧ 0 < b ∧ n.val = a * b ^ 2 :=
    squarefree_times_square n.val (mem_Icc.mp n.2).1
  choose a b ha hb heq using hx
  let F (n : {n // n ∈ S}) := (a n, b n)
  let W (r : ℕ × ℕ) : ℝ := 1 / (r.1 : ℝ) * (1 / ((r.2 : ℝ)^2))
  have hF : Function.Injective F := by
    intro u v h
    apply Subtype.ext
    rw [heq u, heq v, show a u = a v from congrArg Prod.fst h,
      show b u = b v from congrArg Prod.snd h]
  have hmap : S.attach.image F ⊆ T ×ˢ S := by
    intro r hr
    obtain ⟨n, _, rfl⟩ := mem_image.mp hr
    have ha0 : 0 < a n := Nat.pos_of_ne_zero (ha n).ne_zero
    have hnz := (mem_Icc.mp n.2).2
    have hpow : 0 < b n ^ 2 := pow_pos (hb n) _
    have hal : a n ≤ n.val := by
      rw [heq n]
      exact Nat.le_mul_of_pos_right _ hpow
    have hbl : b n ≤ n.val := by
      rw [heq n, pow_two]
      exact (Nat.le_mul_of_pos_right _ (hb n)).trans (Nat.le_mul_of_pos_left _ ha0)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0, hal.trans hnz⟩, ha n⟩,
      mem_Icc.mpr ⟨hb n, hbl.trans hnz⟩⟩
  have hsum : (∑ n ∈ S.attach, W (F n)) = ∑ n ∈ S, 1 / (n : ℝ) := by
    rw [← sum_attach S (fun n : ℕ => 1 / (n : ℝ))]
    apply sum_congr rfl
    intro n _
    have hn : (n.val : ℝ) = (a n : ℝ) * (b n : ℝ) ^ 2 := by exact_mod_cast heq n
    dsimp [W, F]
    rw [hn, one_div_mul_one_div]
  calc
    ∑ n ∈ S, 1 / (n : ℝ) = ∑ n ∈ S.attach, W (F n) := hsum.symm
    _ = ∑ r ∈ S.attach.image F, W r := (sum_image (hF.injOn)).symm
    _ ≤ ∑ r ∈ T ×ˢ S, W r := sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by dsimp [W]; positivity)
    _ = _ := by
      dsimp [T, S]
      rw [sum_product, sum_mul]
      simp only [W, ← mul_sum]

/-- The Selberg denominator is at least half the logarithm of the truncation point. -/
theorem log_le_two_G (z : ℕ) : Real.log ((z : ℝ) + 1) ≤ 2 * G z := by
  classical
  have hflat : (harmonic z : ℝ) = ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) := by
    rw [sum_Icc_one_eq_shift]
    simp [harmonic, Rat.cast_sum, one_div]
  have hsf : (∑ a ∈ (Icc 1 z).filter Squarefree, 1 / (a : ℝ)) ≤ G z := by
    rw [G, ← sum_filter_add_sum_filter_not (s := Icc 1 z) (p := Squarefree)]
    apply (sum_le_sum (fun a ha => ?_)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))
    have hSq := (mem_filter.mp ha).2
    have hAa : 0 < (a.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hSq.ne_zero)
    have hμ : (((μ a : ℤ) : ℝ)^2) = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hSq
    rw [hμ]
    exact div_le_div_of_nonneg_left zero_le_one hAa (by exact_mod_cast a.totient_le)
  calc
    Real.log ((z : ℝ) + 1) ≤ (harmonic z : ℝ) := by simpa using log_add_one_le_harmonic z
    _ = _ := hflat
    _ ≤ _ := harmonic_le_squarefree_product z
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul hsf (reciprocal_square_sum z) (sum_nonneg fun _ _ => by positivity)
        (sum_nonneg fun _ _ => by positivity)

end A047972Sieve

end

section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace A047972Sieve

private theorem real_moebius_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n at h
  rw [coe_mul_zeta_apply, one_apply] at h
  exact_mod_cast h

private theorem moebius_between {z l t : ℕ} (hl : 0 < l) (ht : t ∈ Icc 1 z) :
    ∑ d ∈ (Icc 1 z).filter (fun d => l ∣ d ∧ d ∣ t), ((μ (t / d) : ℤ) : ℝ) =
      if l = t then 1 else 0 := by
  classical
  have ht0 : 0 < t := (mem_Icc.mp ht).1
  by_cases hlt : l ∣ t
  · obtain ⟨m, hm⟩ := hlt
    have hm0 : 0 < m := by
      rw [hm] at ht0
      exact Nat.pos_of_mul_pos_left ht0
    have hset : (Icc 1 z).filter (fun d => l ∣ d ∧ d ∣ t) = m.divisors.image (fun a => l * a) := by
      ext d
      constructor
      · intro hd
        obtain ⟨_, hld, hdt⟩ := mem_filter.mp hd
        obtain ⟨a, rfl⟩ := hld
        rw [hm] at hdt
        exact mem_image.mpr ⟨a, Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hl hdt, hm0.ne'⟩, rfl⟩
      · rintro hd
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
        have ha0 : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 hm0
        have hdiv : l * a ∣ t := by rw [hm]; exact Nat.mul_dvd_mul_left l (Nat.mem_divisors.mp ha).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl ha0, (Nat.le_of_dvd ht0 hdiv).trans (mem_Icc.mp ht).2⟩,
          dvd_mul_right _ _, hdiv⟩
    rw [hset, sum_image (mul_right_injective₀ hl.ne').injOn]
    simp_rw [hm, Nat.mul_div_mul_left _ _ hl]
    rw [Nat.sum_div_divisors m (fun i => ((μ i : ℤ) : ℝ)), real_moebius_divisor_sum]
    have heq : l = l * m ↔ m = 1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hl (by simpa using h.symm)
      · rintro rfl
        simp
    simp [heq]
  · have hempty : (Icc 1 z).filter (fun d => l ∣ d ∧ d ∣ t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hlt ((mem_filter.mp hd).2.1.trans (mem_filter.mp hd).2.2)
    have hne : l ≠ t := fun e => hlt (e ▸ dvd_refl l)
    simp [hempty, hne]

private noncomputable def target (z d : ℕ) : ℝ :=
  ((μ d : ℤ) : ℝ) / ((d.totient : ℝ) * G z)

private noncomputable def coefficient (z d : ℕ) : ℝ :=
  ∑ t ∈ (Icc 1 z).filter (d ∣ ·), ((μ (t / d) : ℤ) : ℝ) * target z t

/-- Real Selberg weights, normalized by the value at 1. Only weights at indices up to `z`
are used below. -/
noncomputable def weight (z d : ℕ) : ℝ := (d : ℝ) * coefficient z d

private theorem coefficient_identity {z l : ℕ} (hl : l ∈ Icc 1 z) :
    ∑ d ∈ (Icc 1 z).filter (l ∣ ·), coefficient z d = target z l := by
  classical
  let S := Icc 1 z
  calc
    ∑ d ∈ S.filter (l ∣ ·), coefficient z d =
        ∑ d ∈ S, ∑ t ∈ S, if l ∣ d ∧ d ∣ t then ((μ (t / d) : ℤ) : ℝ) * target z t else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : l ∣ d <;> simp [S, coefficient, hd, sum_filter]
    _ = ∑ t ∈ S, ∑ d ∈ S, if l ∣ d ∧ d ∣ t then ((μ (t / d) : ℤ) : ℝ) * target z t else 0 :=
      sum_comm
    _ =
        ∑ t ∈ S, (if l = t then target z t else 0) := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter, ← sum_mul, moebius_between (mem_Icc.mp hl).1 ht]
      split_ifs <;> simp
    _ = target z l := by simp [S, hl]

private theorem real_abs_moebius_le_one (d : ℕ) : |((μ d : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast abs_moebius_le_one (n := d)

private theorem real_abs_moebius_eq_sq (d : ℕ) :
    |((μ d : ℤ) : ℝ)| = ((μ d : ℤ) : ℝ)^2 := by
  by_cases hd : Squarefree d
  · have h₁ : |((μ d : ℤ) : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hd
    have h₂ : ((μ d : ℤ) : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
    exact h₁.trans h₂.symm
  · simp [moebius_eq_zero_of_not_squarefree hd]

theorem weight_one {z : ℕ} (hz : 1 ≤ z) : weight z 1 = 1 := by
  unfold weight coefficient target
  rw [Nat.cast_one, one_mul]
  simp only [one_dvd, filter_true]
  simp only [Nat.div_one]
  simp_rw [← mul_div_assoc, ← pow_two, div_mul_eq_div_div]
  rw [← sum_div, ← G, div_self (G_pos hz).ne']

theorem abs_weight_le {z : ℕ} (hz : 1 ≤ z) (d : ℕ) : |weight z d| ≤ (d : ℝ) := by
  have hG := G_pos hz
  have hsum : ∑ t ∈ Icc 1 z, |target z t| = 1 := by
    unfold target
    simp_rw [abs_div, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hG.le),
      real_abs_moebius_eq_sq, div_mul_eq_div_div]
    rw [← sum_div, ← G, div_self hG.ne']
  have hc : |coefficient z d| ≤ 1 := by
    unfold coefficient
    calc
      _ ≤ ∑ t ∈ (Icc 1 z).filter (d ∣ ·), |((μ (t / d) : ℤ) : ℝ) * target z t| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ (Icc 1 z).filter (d ∣ ·), |target z t| := by
        apply sum_le_sum
        intro t _
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (real_abs_moebius_le_one (t / d)) (abs_nonneg (target z t))
      _ ≤ ∑ t ∈ Icc 1 z, |target z t| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ = 1 := hsum
  unfold weight
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

private theorem totient_dvd_sum {z d e : ℕ} (hd : d ∈ Icc 1 z) :
    ∑ u ∈ (Icc 1 z).filter (fun u => u ∣ d ∧ u ∣ e), (u.totient : ℝ) = (d.gcd e : ℝ) := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e hd0
  have hs : (Icc 1 z).filter (fun u => u ∣ d ∧ u ∣ e) = (d.gcd e).divisors := by
    ext u
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨⟨h₁, h₂⟩, hg.ne'⟩
    · rintro ⟨⟨h₁, h₂⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h₁ hd0, (Nat.le_of_dvd hd0 h₁).trans (mem_Icc.mp hd).2⟩, h₁, h₂⟩
  rw [hs, ← Nat.cast_sum, Nat.sum_totient]

/-- The quadratic form from the main term of the interval sieve equals `1 / G z`. -/
theorem weight_quadratic {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, weight z d * weight z e / (d.lcm e : ℝ)) = 1 / G z := by
  classical
  let S := Icc 1 z
  have hG := G_pos hz
  have hRewrite : (∑ d ∈ S, ∑ e ∈ S, weight z d * weight z e / (d.lcm e : ℝ)) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ u ∈ S,
        if u ∣ d ∧ u ∣ e then (u.totient : ℝ) * (coefficient z d * coefficient z e) else 0 := by
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have he0 : 0 < e := (mem_Icc.mp he).1
    have hlcm : d.lcm e ≠ 0 := Nat.lcm_ne_zero hd0.ne' he0.ne'
    have hgcd : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    rw [← sum_filter, ← sum_mul, totient_dvd_sum hd]
    unfold weight
    apply (div_eq_iff (by exact_mod_cast hlcm)).mpr
    calc
      ((d : ℝ) * coefficient z d) * ((e : ℝ) * coefficient z e) =
          ((d : ℝ) * e) * (coefficient z d * coefficient z e) := by ring
      _ = _ := by rw [← hgcd]; ring
  have hSwap : (∑ d ∈ S, ∑ e ∈ S, ∑ u ∈ S,
      if u ∣ d ∧ u ∣ e then (u.totient : ℝ) * (coefficient z d * coefficient z e) else 0) =
        ∑ u ∈ S, (u.totient : ℝ) * (∑ d ∈ S.filter (u ∣ ·), coefficient z d)^2 := by
    conv_lhs =>
      enter [2, d]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [sum_filter]
    let c (d : ℕ) := if u ∣ d then coefficient z d else 0
    change _ = (u.totient : ℝ) * (∑ d ∈ S, c d)^2
    rw [pow_two, sum_mul, mul_sum]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    by_cases hd : u ∣ d <;> by_cases he : u ∣ e <;> simp [c, hd, he]
  rw [hRewrite, hSwap]
  have hSimplify (u : ℕ) (hu : u ∈ S) :
      (u.totient : ℝ) * (∑ d ∈ S.filter (u ∣ ·), coefficient z d)^2 =
        (((μ u : ℤ) : ℝ)^2 / (u.totient : ℝ)) / (G z)^2 := by
    rw [coefficient_identity hu]
    unfold target
    have ht : (u.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (mem_Icc.mp hu).1).ne'
    field_simp [ht, hG.ne']
  rw [sum_congr rfl hSimplify, ← sum_div]
  change G z / (G z)^2 = 1 / G z
  field_simp [hG.ne']

end A047972Sieve

end

section

open Finset

namespace A047972Sieve

theorem card_Ioc_filter_dvd (u h : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Ioc u (u+h)).filter (d ∣ ·)).card = (u+h)/d - u/d := by
  have hmap : (Ioc u (u+h)).filter (d ∣ ·) =
      (Ioc (u/d) ((u+h)/d)).image (· * d) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hu, hv⟩, hn⟩
      exact ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hn hu, Nat.div_le_div_right hv⟩,
        Nat.div_mul_cancel hn⟩
    · rintro ⟨q, ⟨hu, hv⟩, rfl⟩
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hd).mp hu, Nat.mul_le_of_le_div d q (u+h) hv⟩,
        ⟨q, Nat.mul_comm q d⟩⟩
  rw [hmap, card_image_of_injective _ (mul_left_injective₀ hd.ne'), Nat.card_Ioc]

private theorem quotient_approx (n : ℕ) (d : ℕ) :
    (↑(n/d) : ℝ) ≤ (n : ℝ)/d ∧ (n : ℝ)/d < (↑(n/d) : ℝ)+1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- The multiple count in a half-open interval differs from its length divided by `d` by at most one. -/
theorem multiples_error (u h : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ioc u (u+h)).filter (d ∣ ·)).card : ℝ) - (h : ℝ)/d| ≤ 1 := by
  have hq := Nat.div_le_div_right (Nat.le_add_right u h) (c := d)
  obtain ⟨hlo₀, hhi₀⟩ := quotient_approx u d
  obtain ⟨hlo₁, hhi₁⟩ := quotient_approx (u+h) d
  rw [Nat.cast_add, add_div] at hlo₁ hhi₁
  rw [card_Ioc_filter_dvd u h hd, Nat.cast_sub hq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The extra primes discarded by passing to the half-open, sifted interval lie below `z` or at `u`. -/
theorem card_Icc_prime_le_Ioc_large_add (u h z : ℕ) :
    ((Icc u (u+h)).filter Nat.Prime).card ≤
      ((Ioc u (u+h)).filter (fun p => p.Prime ∧ z < p)).card + z + 1 := by
  let L := (Ioc u (u+h)).filter (fun p => p.Prime ∧ z < p)
  have hcover : (Icc u (u+h)).filter Nat.Prime ⊆ L ∪ (Icc 1 z ∪ {u}) := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hmem
    by_cases he : p = u
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr he))
    by_cases hz : z < p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hhi⟩, hprime, hz⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_Icc.mpr ⟨hprime.pos, by omega⟩))
  calc
    _ ≤ (L ∪ (Icc 1 z ∪ {u})).card := card_le_card hcover
    _ ≤ L.card + (Icc 1 z ∪ {u}).card := card_union_le _ _
    _ ≤ L.card + ((Icc 1 z).card + ({u} : Finset ℕ).card) :=
      Nat.add_le_add_left (card_union_le _ _) _
    _ = _ := by rw [Nat.card_Icc, card_singleton]; dsimp only [L]; omega

end A047972Sieve

end

section

open Finset

namespace A047972Sieve

private noncomputable def divisorWeight (z n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, if d ∣ n then weight z d else 0

private theorem divisorWeight_of_large_prime {z p : ℕ} (hz : 1 ≤ z)
    (hp : p.Prime) (hzp : z < p) : divisorWeight z p = 1 := by
  classical
  unfold divisorWeight
  have h (d : ℕ) (hd : d ∈ Icc 1 z) : (d ∣ p) ↔ d = 1 := by
    constructor
    · intro hdiv
      by_contra hd1
      have hp' := (hp.dvd_iff_eq hd1).mp hdiv
      exact (not_le_of_gt hzp) (hp' ▸ (mem_Icc.mp hd).2)
    · rintro rfl
      exact one_dvd _
  calc
    _ = ∑ d ∈ Icc 1 z, if d = 1 then weight z d else 0 := by
      apply sum_congr rfl
      intro d hd
      simp only [h d hd]
    _ = _ := by
      simp [Finset.sum_ite_eq', mem_Icc, hz, weight_one hz]

private theorem divisorWeight_square (z n : ℕ) : divisorWeight z n ^ 2 =
    ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
      if d.lcm e ∣ n then weight z d * weight z e else 0 := by
  classical
  unfold divisorWeight
  rw [pow_two, sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [Nat.lcm_dvd_iff]
  by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he]

private theorem sum_divisorWeight_sq (u h z : ℕ) :
    (∑ n ∈ Ioc u (u+h), divisorWeight z n ^ 2) =
      ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, weight z d * weight z e *
        (((Ioc u (u+h)).filter (d.lcm e ∣ ·)).card : ℝ) := by
  classical
  simp_rw [divisorWeight_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp [nsmul_eq_mul, mul_comm]

private theorem sieve_weighted_bound {z : ℕ} (hz : 1 ≤ z) (u h : ℕ) :
    (∑ n ∈ Ioc u (u+h), divisorWeight z n ^ 2) ≤ (h : ℝ) / G z + (z : ℝ)^4 := by
  classical
  let S := Icc 1 z
  let main (d e : ℕ) := weight z d * weight z e / (d.lcm e : ℝ)
  have hS : (S.card : ℝ) = (z : ℝ) := by simp [S, Nat.card_Icc]
  have hterm (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) :
      weight z d * weight z e * (((Ioc u (u+h)).filter (d.lcm e ∣ ·)).card : ℝ) ≤
        (h : ℝ) * main d e + (z : ℝ)^2 := by
    let w := weight z d * weight z e
    let q := (((Ioc u (u+h)).filter (d.lcm e ∣ ·)).card : ℝ)
    let v := (h : ℝ) / (d.lcm e : ℝ)
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hb : |q-v| ≤ 1 := multiples_error u h
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hd0) (Nat.ne_of_gt he0)))
    have hwd : |weight z d| ≤ (z : ℝ) :=
      (abs_weight_le hz d).trans (by exact_mod_cast (mem_Icc.mp hd).2)
    have hwe : |weight z e| ≤ (z : ℝ) :=
      (abs_weight_le hz e).trans (by exact_mod_cast (mem_Icc.mp he).2)
    have hw : |w| ≤ (z : ℝ)^2 := by
      unfold w
      rw [abs_mul, pow_two]
      exact mul_le_mul hwd hwe (abs_nonneg _) (by positivity)
    have hh : w * (q-v) ≤ (z : ℝ)^2 := calc
      _ ≤ |w * (q-v)| := le_abs_self _
      _ = |w| * |q-v| := abs_mul _ _
      _ ≤ (z : ℝ)^2 * 1 := mul_le_mul hw hb (abs_nonneg _) (sq_nonneg _)
      _ = _ := mul_one _
    have hmain : w * v = (h : ℝ) * main d e := by
      dsimp [w, v, main]
      ring
    change w * q ≤ (h : ℝ) * main d e + (z : ℝ)^2
    nlinarith only [hh, hmain]
  rw [sum_divisorWeight_sq]
  change ∑ d ∈ S, ∑ e ∈ S, _ ≤ _
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ((h : ℝ) * main d e + (z : ℝ)^2) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => hterm d hd e he
    _ = (h : ℝ) * (∑ d ∈ S, ∑ e ∈ S, main d e) + (z : ℝ)^4 := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hS]
      ring
    _ = _ := by
      rw [show (∑ d ∈ S, ∑ e ∈ S, main d e) = 1 / G z from weight_quadratic hz]
      rw [mul_one_div]

private theorem count_large_primes_le_weighted {z : ℕ} (hz : 1 ≤ z) (u h : ℕ) :
    (((Ioc u (u+h)).filter (fun p => p.Prime ∧ z < p)).card : ℝ) ≤
      ∑ n ∈ Ioc u (u+h), divisorWeight z n ^ 2 := by
  classical
  calc
    _ = ∑ n ∈ (Ioc u (u+h)).filter (fun p => p.Prime ∧ z < p), (1 : ℝ) := by simp
    _ = ∑ n ∈ (Ioc u (u+h)).filter (fun p => p.Prime ∧ z < p), divisorWeight z n ^ 2 := by
      apply sum_congr rfl
      intro n hn
      have hp := (mem_filter.mp hn).2
      rw [divisorWeight_of_large_prime hz hp.1 hp.2, one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The interval count has a logarithmic main term and a fourth-power truncation error.
The extra `z+1` accommodates the small primes and the left endpoint. -/
theorem interval_prime_upper {z : ℕ} (hz : 1 ≤ z) (u h : ℕ) :
    (((Icc u (u+h)).filter Nat.Prime).card : ℝ) ≤ (h : ℝ) / G z + (z : ℝ)^4 + z + 1 := by
  have hc := count_large_primes_le_weighted hz u h
  have hw := sieve_weighted_bound hz u h
  have hd : (((Icc u (u+h)).filter Nat.Prime).card : ℝ) ≤
      (((Ioc u (u+h)).filter (fun p => p.Prime ∧ z < p)).card : ℝ) + z + 1 := by
    exact_mod_cast card_Icc_prime_le_Ioc_large_add u h z
  linarith

end A047972Sieve

end

section

open Finset Real

namespace A047972Sieve

/-- Use sieve level `floor (exp (log h / 8))` to turn the preliminary bound into a uniform one. -/
theorem scaled_interval_prime_upper
    (hbound : ∀ u h z : ℕ, 1 ≤ z →
      (((Icc u (u+h)).filter Nat.Prime).card : ℝ) ≤ (h : ℝ) / G z + (z : ℝ)^4 + z + 1)
    (u h : ℕ) (hh : 2 ≤ h) :
    (((Icc u (u+h)).filter Nat.Prime).card : ℝ) ≤ 22 * (h : ℝ) / log (h : ℝ) := by
  have hh₁ : (1 : ℝ) < h := by exact_mod_cast (show 1 < h by omega)
  have hhpos : (0 : ℝ) < h := zero_lt_one.trans hh₁
  have hlog : 0 < log (h : ℝ) := log_pos hh₁
  let w := exp (log (h : ℝ) / 8)
  let z := ⌊w⌋₊
  have hw : 1 ≤ w := (one_le_exp_iff).2 (div_nonneg hlog.le (by norm_num))
  have hwpos : 0 < w := zero_lt_one.trans_le hw
  have hz : 1 ≤ z := Nat.le_floor (by simpa using hw)
  have hzw : (z : ℝ) ≤ w := Nat.floor_le hwpos.le
  have hwz : w < (z : ℝ)+1 := Nat.lt_floor_add_one _
  have hw8 : w^8 = (h : ℝ) := by
    unfold w
    rw [← exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (8 : ℝ) * (log (h : ℝ) / 8) = log (h : ℝ) by ring, exp_log hhpos]
  have hlogw : log w = log (h : ℝ) / 8 := log_exp _
  have hlogG : log (h : ℝ) ≤ 16*G z := by
    have h₁ := log_le_log hwpos hwz.le
    rw [hlogw] at h₁
    linarith [log_le_two_G z]
  have hG : 0 < G z := G_pos hz
  have hleading : ((h : ℝ)/G z) * log (h : ℝ) ≤ 16*(h : ℝ) := by
    calc
      _ ≤ ((h : ℝ)/G z)*(16*G z) := mul_le_mul_of_nonneg_left hlogG (by positivity)
      _ = _ := by field_simp [hG.ne']
  have hlog₄ : log (h : ℝ) ≤ 2*w^4 := by
    have ht := log_le_self (show 0 ≤ w^4 by positivity)
    rw [log_pow, hlogw] at ht
    norm_num at ht
    linarith
  have hz₄ : (z : ℝ)^4 ≤ w^4 := pow_le_pow_left₀ (by positivity) hzw 4
  have hw₄ : w ≤ w^4 := by
    simpa using (pow_le_pow_right₀ hw (show (1 : ℕ) ≤ 4 by omega))
  have h1₄ : 1 ≤ w^4 := hw.trans hw₄
  have hz_le₄ : (z : ℝ) ≤ w^4 := hzw.trans hw₄
  have herror : ((z : ℝ)^4+z+1) * log (h : ℝ) ≤ 6*(h : ℝ) := by
    calc
      _ ≤ (3*w^4)*(2*w^4) :=
        mul_le_mul (by linarith) hlog₄ hlog.le (by positivity)
      _ = 6*w^8 := by ring
      _ = _ := by rw [hw8]
  apply (le_div_iff₀ hlog).2
  calc
    _ ≤ ((h : ℝ)/G z + (z : ℝ)^4 + z + 1) * log (h : ℝ) :=
      mul_le_mul_of_nonneg_right (hbound u h z hz) hlog.le
    _ = ((h : ℝ)/G z)*log (h : ℝ) + ((z : ℝ)^4+z+1)*log (h : ℝ) := by ring
    _ ≤ (16*(h : ℝ)) + (6*(h : ℝ)) := add_le_add hleading herror
    _ = _ := by ring

end A047972Sieve

end

section

open Filter Finset Real Topology
open OMA.S_oeis_a047972

namespace A047972

/-- Primes in a closed natural interval of width `width`. -/
def intervalPrimes (start width : ℕ) : Finset ℕ :=
  (Icc start (start + width)).filter Nat.Prime

/-- A limit along prime indices bounds the distance ratio at every sufficiently large prime. -/
theorem eventual_ratio (hlim : Tendsto (fun n : ℕ =>
    (a n : ℝ) / √(primeAt n : ℝ)) atTop (𝓝 1)) {k : ℕ} (hk : 0 < k) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p →
      1 - 1 / (k : ℝ) < (distanceToSquare p : ℝ) / √(p : ℝ) := by
  have hnear : 1 - 1 / (k : ℝ) < 1 := sub_lt_self 1 (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hnear))
  refine ⟨Nat.nth Nat.Prime N, ?_⟩
  intro p hp hBp
  let i := Nat.count Nat.Prime p
  have hpi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hi : N ≤ i := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1 (hpi.symm ▸ hBp)
  have hpa : primeAt (i+1) = p := by
    change Nat.nth Nat.Prime (i+1-1) = p
    simpa using hpi
  have h := hN (i+1) (by omega)
  simpa only [Set.mem_Ioi, a, hpa] using h

/-- A large normalized distance places a prime near its square interval's midpoint. -/
theorem mem_midpoint_window {k T p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (hpR : p ≤ (k*T)^2)
    (hdist : 1 - 1/(k : ℝ) < (distanceToSquare p : ℝ) / √(p : ℝ)) :
    p ∈ intervalPrimes (p.sqrt^2 + p.sqrt - T) (2*T+1) := by
  let r := p.sqrt
  have hrp : r^2 ≤ p := Nat.sqrt_le' p
  have hpr : p ≤ (r+1)^2 := (Nat.lt_succ_sqrt' p).le
  have hrR : r ≤ k*T := by
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hpR
  have hreal : (r : ℝ) ≤ √(p : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hrp)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk.ne'
  have hroot : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hfrac : (r : ℝ) / k ≤ T := by
    apply (div_le_iff₀ hkR).2
    rw [mul_comm]
    exact_mod_cast hrR
  have hcoef : 0 ≤ 1 - 1/(k : ℝ) := sub_nonneg.2 ((div_le_iff₀ hkR).2 (by simpa using hkr))
  have hmul := mul_le_mul_of_nonneg_left hreal hcoef
  have hd := (lt_div_iff₀ hroot).1 hdist
  have hl : (r : ℝ) ≤ (T : ℝ) + distanceToSquare p := by
    have he : (1 - 1/(k : ℝ)) * r = r-r/k := by ring
    rw [he] at hmul
    linarith
  have hlNat : r ≤ T + distanceToSquare p := by exact_mod_cast hl
  have hd₁ : distanceToSquare p ≤ p-r^2 := min_le_left _ _
  have hd₂ : distanceToSquare p ≤ (r+1)^2-p := min_le_right _ _
  have hexpand : (r+1)^2 = r^2+2*r+1 := by ring
  rw [hexpand] at hpr hd₂
  have hlo : r^2 + r - T ≤ p := by omega
  have hhi : p ≤ r^2 + r - T + (2*T+1) := by omega
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hp⟩

/-- One window of width `2*T+1` for each integer square root up to `k*T`. -/
theorem upper_from_windows {K : ℝ}
    {h₀ : ℕ} (hsieve : ∀ u h : ℕ, h₀ ≤ h → 2 ≤ h →
      ((intervalPrimes u h).card : ℝ) ≤ K * h / log h)
    {k T B : ℕ} (hk : 0 < k) (hT : 0 < T) (hwidth : h₀ ≤ 2*T+1)
    (hnear : ∀ p : ℕ, p.Prime → B ≤ p →
      1 - 1/(k : ℝ) < (distanceToSquare p : ℝ) / √(p : ℝ)) :
    (Nat.primeCounting ((k*T)^2) : ℝ) ≤
      B + ((k*T : ℕ) + 1 : ℝ) * (K * (2*T+1 : ℕ) / log (2*T+1 : ℕ)) := by
  let W : ℕ → Finset ℕ := fun r => intervalPrimes (r^2+r-T) (2*T+1)
  let U := (range (k*T+1)).biUnion W
  have hcover : Nat.primesLE ((k*T)^2) ⊆ range B ∪ U := by
    intro p hp
    obtain ⟨hpR, hp⟩ := Nat.mem_primesLE.mp hp
    by_cases hB : p < B
    · exact mem_union_left _ (mem_range.mpr hB)
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨p.sqrt, mem_range.mpr ?_,
        mem_midpoint_window hk hp hpR (hnear p hp (Nat.le_of_not_gt hB))⟩
      have := Nat.sqrt_le_sqrt hpR
      rwa [Nat.sqrt_eq', ← Nat.lt_succ_iff] at this
  have hcard : (Nat.primeCounting ((k*T)^2) : ℝ) ≤ (B : ℝ) + U.card := by
    exact_mod_cast (calc
      Nat.primeCounting ((k*T)^2) = (Nat.primesLE ((k*T)^2)).card :=
        (Nat.primesLE_card_eq_primeCounting _).symm
      _ ≤ (range B ∪ U).card := card_le_card hcover
      _ ≤ B + U.card := by simpa only [card_range] using card_union_le (range B) U)
  have hU : (U.card : ℝ) ≤ ∑ r ∈ range (k*T+1), ((W r).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : U.card ≤ ∑ r ∈ range (k*T+1), (W r).card)
  have hs : (∑ r ∈ range (k*T+1), ((W r).card : ℝ)) ≤
      ((k*T : ℕ) + 1 : ℝ) * (K * (2*T+1 : ℕ) / log (2*T+1 : ℕ)) := by
    have h := sum_le_sum (s := range (k*T+1))
      (fun r _ => hsieve (r^2+r-T) (2*T+1) hwidth (by omega))
    simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h
  exact hcard.trans (add_le_add le_rfl (hU.trans hs))

end A047972

end

section

open Filter Real Topology
open OMA.S_oeis_a047972

namespace A047972

/-- A uniform prime bound on intervals forces a discrepancy from the alleged limit. -/
theorem disproof_from_interval_bound {K : ℝ} (hK : 0 < K)
    {h₀ : ℕ} (hsieve : ∀ u h : ℕ, h₀ ≤ h → 2 ≤ h →
      ((intervalPrimes u h).card : ℝ) ≤ K * h / log h) :
    ¬ (type_of% @OMA.S_oeis_a047972.main) := by
  rintro ⟨_, hlim⟩
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨k, hkbig⟩ := exists_nat_gt ((24*K+1) / log 2)
  have hkReal : (0 : ℝ) < k := (div_pos (by positivity) hlog2).trans hkbig
  have hk : 0 < k := by exact_mod_cast hkReal
  obtain ⟨B, hB⟩ := eventual_ratio hlim hk
  let T := k + 2*B + h₀ + 3
  let R := k*T
  let H := 2*T+1
  let L := log (R^2 : ℕ)
  have hwidth : h₀ ≤ 2*T+1 := by dsimp [T]; omega
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hTk : k ≤ T := by dsimp [T]; omega
  have hRt : T ≤ R := by
    simpa [R] using Nat.mul_le_mul_right T (show 1 ≤ k by omega)
  have hRT : R ≤ T^2 := by simpa [R, pow_two] using Nat.mul_le_mul_right T hTk
  have hR : 2 ≤ R := hT.trans hRt
  have hTH : T ≤ H := by dsimp [H]; omega
  have hHT : H ≤ 3*T := by dsimp [H]; omega
  have hTReal : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hRReal : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hRpos : (0 : ℝ) < R := zero_lt_one.trans hRReal
  have hlogH : 0 < log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hLform : L = 2 * log (R : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_pow, log_pow]
    norm_num
  have hL : 0 < L := by rw [hLform]; exact mul_pos two_pos (log_pos hRReal)
  have hLH : L ≤ 4 * log (H : ℝ) := by
    have h₁ := log_le_log hRpos (show (R : ℝ) ≤ (T : ℝ)^2 by exact_mod_cast hRT)
    have h₂ := log_le_log hTReal (show (T : ℝ) ≤ H by exact_mod_cast hTH)
    rw [log_pow] at h₁
    norm_num at h₁
    rw [hLform]
    linarith
  have hLR : L ≤ 2*R := by
    rw [hLform]
    exact mul_le_mul_of_nonneg_left (log_le_self hRpos.le) two_pos.le
  have herr : log ((R^2 : ℕ) + 1 : ℝ) ≤ 2*R := by
    calc
      _ ≤ log (((R : ℝ)+1)^2) := by
        apply log_le_log (by positivity)
        push_cast
        nlinarith [hRpos.le]
      _ = 2 * log ((R : ℝ)+1) := by rw [log_pow]; norm_num
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (show 0 < (R : ℝ)+1 by positivity)]
  have hu : (Nat.primeCounting (R^2) : ℝ) ≤
      (B : ℝ) + ((R : ℝ)+1) * (K * H / log H) :=
    upper_from_windows hsieve hk (by omega) hwidth hB
  have hwindow : ((R : ℝ)+1) * (K * H / log H) * L ≤ 24*K*R*T := by
    calc
      _ ≤ ((R : ℝ)+1) * (K * H / log H) * (4 * log H) :=
        mul_le_mul_of_nonneg_left hLH (by positivity)
      _ = 4*((R : ℝ)+1)*K*H := by field_simp [hlogH.ne']
      _ ≤ 4*(2*(R : ℝ))*K*H := by gcongr; linarith
      _ ≤ 4*(2*(R : ℝ))*K*(3*(T : ℝ)) := by
        gcongr
        exact_mod_cast hHT
      _ = _ := by ring
  have hlow : ((R : ℝ)^2)*log 2 - log ((R^2 : ℕ)+1 : ℝ) ≤
      (Nat.primeCounting (R^2) : ℝ) * L := by
    simpa only [Nat.cast_pow] using (div_le_iff₀ hL).1 (Chebyshev.pi_ge (R^2))
  have hbnd : ((R : ℝ)^2)*log 2 ≤ (2*(B : ℝ)+2)*R+24*K*R*T := by
    calc
      _ ≤ (Nat.primeCounting (R^2) : ℝ)*L+log ((R^2 : ℕ)+1 : ℝ) := by linarith
      _ ≤ ((B : ℝ)+((R : ℝ)+1)*(K*H/log H))*L+log ((R^2 : ℕ)+1 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hu hL.le) le_rfl
      _ = (B : ℝ)*L+((R : ℝ)+1)*(K*H/log H)*L+log ((R^2 : ℕ)+1 : ℝ) := by ring
      _ ≤ (B : ℝ)*(2*R)+24*K*R*T+2*R :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLR (Nat.cast_nonneg B)) hwindow) herr
      _ = _ := by ring
  have hc : (k : ℝ)*T*log 2 ≤ 2*(B : ℝ)+2+24*K*T := by
    apply le_of_mul_le_mul_left _ hRpos
    calc
      _ = ((R : ℝ)^2)*log 2 := by rw [show (R : ℝ) = (k : ℝ)*T by simp [R]]; ring
      _ ≤ _ := hbnd
      _ = _ := by ring
  have hlarge : 2*(B : ℝ)+2 < T := by exact_mod_cast (show 2*B+2 < T by dsimp [T]; omega)
  have hchosen : 24*K+1 < (k : ℝ)*log 2 := (div_lt_iff₀ hlog2).1 hkbig
  have hh := mul_lt_mul_of_pos_right hchosen hTReal
  nlinarith

end A047972

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a047972.main) := by
  apply A047972.disproof_from_interval_bound (K := 22) (h₀ := 2) (by norm_num)
  intro u h _ hh
  exact A047972Sieve.scaled_interval_prime_upper
    (fun u h _ hz => A047972Sieve.interval_prime_upper hz u h) u h hh
