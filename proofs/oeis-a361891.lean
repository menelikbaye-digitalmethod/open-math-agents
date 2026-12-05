import OMAStatements.S_oeis_a361891

namespace OMA.P_oeis_a361891

open Polynomial Finset OMA.S_oeis_a361891

noncomputable section

private def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + X ^ (n - k) * qBinom n k

private lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp [qBinom, qBinom_eq_zero_of_lt (by omega : n < k),
        qBinom_eq_zero_of_lt (by omega : n < k + 1)]

private lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), qBinom_self n]

private lemma eval_one_qBinom : ∀ n k : ℕ, (qBinom n k).eval 1 = (n.choose k : ℤ)
  | _, 0 => by simp [qBinom]
  | 0, _ + 1 => by simp [qBinom]
  | n + 1, k + 1 => by
      simp [qBinom, eval_one_qBinom n (k + 1), eval_one_qBinom n k, Nat.choose_succ_succ, add_comm]

private def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

private def qFact (n : ℕ) : ℤ[X] := ∏ i ∈ range n, qInt (i + 1)

private lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ h => by
    have := congr_arg (Polynomial.eval 1) h; simp [qInt] at this; omega

private lemma qFact_mul_qBinom :
    ∀ n k : ℕ, k ≤ n → qFact k * qFact (n - k) * qBinom n k = qFact n
  | n, 0, _ => by simp [qFact, qBinom]
  | 0, _ + 1, hk => by omega
  | n + 1, k + 1, hk => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [heq]; simp [qBinom_self, qFact]
      · have ih1 := qFact_mul_qBinom n (k + 1) (by omega)
        have ih2 := qFact_mul_qBinom n k (by omega)
        have hfk : qFact (k + 1) = qFact k * qInt (k + 1) := prod_range_succ _ k
        have hfnk : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          rw [show n - k = n - (k + 1) + 1 by omega]; exact prod_range_succ _ _
        have hfn1 : qFact (n + 1) = qFact n * qInt (n + 1) := prod_range_succ _ n
        have hadd : qInt (n - k) + X ^ (n - k) * qInt (k + 1) = qInt (n + 1) := by
          have hq : ∀ a b, qInt (a + b) = qInt a + X ^ a * qInt b := fun a b => by
            simp only [qInt, sum_range_add, Finset.mul_sum, pow_add]
          rw [← hq, show n - k + (k + 1) = n + 1 by omega]
        rw [show n + 1 - (k + 1) = n - k by omega, qBinom]
        linear_combination qInt (n - k) * ih1 + X ^ (n - k) * qInt (k + 1) * ih2
          + qFact (k + 1) * qBinom n (k + 1) * hfnk
          + X ^ (n - k) * qFact (n - k) * qBinom n k * hfk
          + qFact n * hadd - hfn1

private lemma qBinom_symm (n k : ℕ) (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  have h1 := qFact_mul_qBinom n (n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h1
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (n - k)))
    (by linear_combination h1 - qFact_mul_qBinom n k hk)

private lemma qFact_eq_prod_cyclotomic :
    ∀ N : ℕ, qFact N = ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d)
  | 0 => by simp [qFact]
  | N + 1 => by
      rw [qFact, prod_range_succ, ← qFact, qFact_eq_prod_cyclotomic N,
        show qInt (N + 1) = ∏ d ∈ (N + 1).divisors.erase 1, cyclotomic d ℤ from
          (prod_cyclotomic_eq_geom_sum (Nat.succ_pos N) ℤ).symm]
      have hsub : (N + 1).divisors.erase 1 = (Icc 2 (N + 1)).filter (· ∣ N + 1) := by
        ext d; simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Icc]
        exact ⟨fun ⟨h1, hd, _⟩ => ⟨⟨by have := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos N); omega,
          Nat.le_of_dvd (Nat.succ_pos N) hd⟩, hd⟩, fun ⟨⟨h2, _⟩, hd⟩ => ⟨by omega, hd, by omega⟩⟩
      have hext : ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d) =
          ∏ d ∈ Icc 2 (N + 1), cyclotomic d ℤ ^ (N / d) :=
        Finset.prod_subset (Icc_subset_Icc_right (Nat.le_succ N)) fun d hd hnot => by
          simp only [mem_Icc] at hd hnot
          rw [show d = N + 1 by omega, Nat.div_eq_of_lt (Nat.lt_succ_self N), pow_zero]
      rw [hsub, hext, Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [Nat.succ_div]
      split_ifs <;> simp [pow_succ]

private lemma qBinom_eq_prod_cyclotomic (n m : ℕ) (hm : m ≤ n) :
    qBinom n m = ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ := by
  have hext : ∀ k ≤ n, qFact k = ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (k / d) := fun k hk => by
    rw [qFact_eq_prod_cyclotomic k]
    exact Finset.prod_subset (Icc_subset_Icc_right hk) fun d hd hnot => by
      simp only [mem_Icc] at hd hnot
      rw [Nat.div_eq_of_lt (by omega : k < d), pow_zero]
  have h1 : qFact m * qFact (n - m) *
      ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ = qFact n := by
    rw [hext m hm, hext (n - m) (Nat.sub_le n m), qFact_eq_prod_cyclotomic n,
      Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
    have hdiv := Nat.add_div hd0 (a := m) (b := n - m)
    rw [Nat.add_sub_cancel' hm] at hdiv
    have hiff : d ≤ m % d + (n - m) % d ↔ n % d < m % d := by
      have h1 := Nat.div_add_mod m d; have h2 := Nat.div_add_mod (n - m) d
      have h3 := Nat.div_add_mod n d; have hmn := Nat.add_sub_cancel' hm
      have := Nat.mod_lt m hd0; have := Nat.mod_lt (n - m) hd0; have := Nat.mod_lt n hd0
      rw [hdiv, mul_add, mul_add] at h3
      split_ifs at h3 with h
      · exact iff_of_true h (by omega)
      · exact iff_of_false h (by omega)
    rw [hdiv, if_congr hiff rfl rfl]
    split_ifs <;> simp [pow_add, pow_succ]
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero m) (qFact_ne_zero (n - m)))
    ((qFact_mul_qBinom n m hm).trans h1.symm)

private lemma eval_qBinom_eq_zero_of_lt {ζ : ℂ} {d j : ℕ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (hj1 : 1 ≤ j) (hjd : j < d) :
    (qBinom d j).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  obtain ⟨Q, hQ⟩ : cyclotomic d ℤ ∣ qBinom d j := by
    rw [qBinom_eq_prod_cyclotomic d j (by omega)]
    exact Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, le_rfl⟩, by
      rw [Nat.mod_self, Nat.mod_eq_of_lt hjd]; omega⟩)
  have hroot : (cyclotomic d ℤ).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
    rw [← eval_map, map_cyclotomic_int]; exact hζ.isRoot_cyclotomic (by omega)
  rw [hQ, eval₂_mul, hroot, zero_mul]

private lemma qLucas {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) :
    ∀ n k : ℕ,
      (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ =
        ((n / d).choose (k / d) : ℂ) * (qBinom (n % d) (k % d)).eval₂ (Int.castRingHom ℂ) ζ
  | 0, 0 => by simp [qBinom]
  | 0, k + 1 => by
      simp only [qBinom, eval₂_zero, Nat.zero_div, Nat.zero_mod]
      by_cases h : (k + 1) / d = 0
      · have hlt : k + 1 < d := (Nat.div_eq_zero_iff.mp h).resolve_left (by omega)
        rw [Nat.mod_eq_of_lt hlt]; simp [qBinom]
      · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]; simp
  | n + 1, 0 => by simp [qBinom]
  | n + 1, k + 1 => by
      have hd0 : 0 < d := by omega
      have hζpow : ∀ a b : ℕ, ζ ^ (d * a + b) = ζ ^ b := fun a b => by
        rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      have hdm : ∀ x q r : ℕ, d * q + r = x → r < d →
          (r + 1 < d → (x + 1) / d = q ∧ (x + 1) % d = r + 1) ∧
          (r + 1 = d → (x + 1) / d = q + 1 ∧ (x + 1) % d = 0) := fun x q r hx _ => by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [show x + 1 = d * q + (r + 1) by omega, Nat.mul_add_div hd0, Nat.mul_add_mod,
            Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
          exact ⟨rfl, rfl⟩
        · rw [show x + 1 = d * (q + 1) + 0 by nlinarith, Nat.mul_add_div hd0, Nat.mul_add_mod]
          simp
      simp only [qBinom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
        qLucas hd hζ n (k + 1), qLucas hd hζ n k]
      set q := n / d; set r := n % d; set s := k / d; set t := k % d
      have hr : r < d := Nat.mod_lt n hd0
      have ht : t < d := Nat.mod_lt k hd0
      have hn : d * q + r = n := Nat.div_add_mod n d
      have hk : d * s + t = k := Nat.div_add_mod k d
      rcases lt_or_eq_of_le (show r + 1 ≤ d by omega) with hr1 | hr1 <;>
      rcases lt_or_eq_of_le (show t + 1 ≤ d by omega) with ht1 | ht1
      · obtain ⟨hn1, hn2⟩ := (hdm n q r hn hr).1 hr1
        obtain ⟨hk1, hk2⟩ := (hdm k s t hk ht).1 ht1
        rw [hn1, hn2, hk1, hk2]
        by_cases hqs : q < s
        · simp [Nat.choose_eq_zero_of_lt hqs]
        · by_cases hrt : r < t
          · simp [qBinom_eq_zero_of_lt hrt, qBinom_eq_zero_of_lt (by omega : r < t + 1),
              qBinom_eq_zero_of_lt (by omega : r + 1 < t + 1)]
          · have hsub : n - k = d * (q - s) + (r - t) := by
              have : d * (q - s) = d * q - d * s := Nat.mul_sub_left_distrib d q s
              have : d * s ≤ d * q := Nat.mul_le_mul_left d (by omega)
              omega
            rw [hsub, hζpow, qBinom]; simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]; ring
      · obtain ⟨hn1, hn2⟩ := (hdm n q r hn hr).1 hr1
        obtain ⟨hk1, hk2⟩ := (hdm k s t hk ht).2 ht1
        rw [hn1, hn2, hk1, hk2, qBinom_eq_zero_of_lt (by omega : r < t)]
        simp [qBinom]
      · obtain ⟨hn1, hn2⟩ := (hdm n q r hn hr).2 hr1
        obtain ⟨hk1, hk2⟩ := (hdm k s t hk ht).1 ht1
        rw [hn1, hn2, hk1, hk2]
        by_cases hqs : q < s
        · simp [qBinom, Nat.choose_eq_zero_of_lt hqs]
        · have hsub : n - k = d * (q - s) + (r - t) := by
            have : d * (q - s) = d * q - d * s := Nat.mul_sub_left_distrib d q s
            have : d * s ≤ d * q := Nat.mul_le_mul_left d (by omega)
            omega
          have hz : (qBinom (r + 1) (t + 1)).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
            rw [hr1]; exact eval_qBinom_eq_zero_of_lt hd hζ (by omega) ht1
          simp only [qBinom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X] at hz
          rw [hsub, hζpow]
          simp only [qBinom, eval₂_zero, mul_zero]
          linear_combination (q.choose s : ℂ) * hz
      · obtain ⟨hn1, hn2⟩ := (hdm n q r hn hr).2 hr1
        obtain ⟨hk1, hk2⟩ := (hdm k s t hk ht).2 ht1
        rw [hn1, hn2, hk1, hk2, show t = r by omega, qBinom_self r]
        by_cases hqs : q < s
        · simp [qBinom, Nat.choose_eq_zero_of_lt hqs,
            Nat.choose_eq_zero_of_lt (by omega : q < s + 1),
            Nat.choose_eq_zero_of_lt (by omega : q + 1 < s + 1)]
        · have hsub : n - k = d * (q - s) + 0 := by
            have : d * (q - s) = d * q - d * s := Nat.mul_sub_left_distrib d q s
            have : d * s ≤ d * q := Nat.mul_le_mul_left d (by omega)
            omega
          rw [hsub, hζpow, pow_zero]
          simp [qBinom, Nat.choose_succ_succ, add_comm]

private def qAntiSum (n m a b : ℕ) : ℤ[X] :=
  ∑ k ∈ range m, (qBinom n (k + 1) ^ a * qBinom n k ^ b - qBinom n (k + 1) ^ b * qBinom n k ^ a)

private lemma eval_qAntiSum_eq_zero {ζ : ℂ} {d n m a b : ℕ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (hmod : n % d < m % d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (qAntiSum n m a b).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  have hd0 : 0 < d := by omega
  have hnd1 : n % d + 1 < d := by have := Nat.mod_lt m hd0; omega
  let c : ℕ → ℂ := fun k => (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  let bb : ℕ → ℂ := fun r => (qBinom (n % d) r).eval₂ (Int.castRingHom ℂ) ζ
  let g : ℂ → ℂ → ℂ := fun x y => x ^ a * y ^ b - x ^ b * y ^ a
  have hEval : (qAntiSum n m a b).eval₂ (Int.castRingHom ℂ) ζ =
      ∑ k ∈ range m, g (c (k + 1)) (c k) := by
    simp only [qAntiSum, eval₂_finsetSum, eval₂_sub, eval₂_mul, eval₂_pow, c, g]
  rw [hEval]
  have hpal : ∑ r ∈ range (n % d), g (bb (r + 1)) (bb r) = 0 := by
    set s := n % d
    set T := ∑ r ∈ range s, g (bb (r + 1)) (bb r)
    have hrefl := Finset.sum_range_reflect (fun r => g (bb (r + 1)) (bb r)) s
    have hneg : T = -T := by
      change ∑ r ∈ range s, g (bb (r + 1)) (bb r) = -∑ r ∈ range s, g (bb (r + 1)) (bb r)
      conv_lhs => rw [← hrefl]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrs : r < s := mem_range.mp hr
      have h1 : bb (s - 1 - r + 1) = bb r := by
        rw [show s - 1 - r + 1 = n % d - r by omega]
        simp only [bb, qBinom_symm (n % d) r (by omega)]
      have h2 : bb (s - 1 - r) = bb (r + 1) := by
        rw [show s - 1 - r = n % d - (r + 1) by omega]
        simp only [bb, qBinom_symm (n % d) (r + 1) (by omega)]
      rw [h1, h2]; simp only [g]; ring
    have : (2 : ℂ) * T = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hblock : ∀ j L : ℕ, n % d ≤ L → L ≤ d →
      ∑ r ∈ range L, g (c (d * j + r + 1)) (c (d * j + r)) = 0 := by
    intro j L hL1 hL2
    rw [show L = n % d + (L - n % d) by omega, sum_range_add]
    have hhead : ∑ r ∈ range (n % d), g (c (d * j + r + 1)) (c (d * j + r)) = 0 := by
      have hterm : ∀ r ∈ range (n % d),
          g (c (d * j + r + 1)) (c (d * j + r)) =
            ((n / d).choose j : ℂ) ^ (a + b) * g (bb (r + 1)) (bb r) := fun r hr => by
        have hrlt : r < n % d := mem_range.mp hr
        have h1 : c (d * j + r + 1) = ((n / d).choose j : ℂ) * bb (r + 1) := by
          rw [show d * j + r + 1 = d * j + (r + 1) by omega]
          simpa [c, bb, Nat.mul_add_div hd0, Nat.mul_add_mod,
            Nat.div_eq_of_lt (by omega : r + 1 < d), Nat.mod_eq_of_lt (by omega : r + 1 < d)]
            using qLucas hd hζ n (d * j + (r + 1))
        have h2 : c (d * j + r) = ((n / d).choose j : ℂ) * bb r := by
          simpa [c, bb, Nat.mul_add_div hd0, Nat.mul_add_mod,
            Nat.div_eq_of_lt (by omega : r < d), Nat.mod_eq_of_lt (by omega : r < d)]
            using qLucas hd hζ n (d * j + r)
        rw [h1, h2]; simp only [g, mul_pow, pow_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hpal, mul_zero]
    have htail : ∑ x ∈ range (L - n % d),
        g (c (d * j + (n % d + x) + 1)) (c (d * j + (n % d + x))) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxlt : x < L - n % d := mem_range.mp hx
      rcases x with _ | x
      · have hc1 : c (d * j + (n % d + 0) + 1) = 0 := by
          rw [show d * j + (n % d + 0) + 1 = d * j + (n % d + 1) by omega,
            show c _ = _ from qLucas hd hζ n _, Nat.mul_add_mod, Nat.mod_eq_of_lt hnd1,
            qBinom_eq_zero_of_lt (Nat.lt_succ_self _), eval₂_zero, mul_zero]
        rw [hc1]; simp [g, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
      · have hc0 : c (d * j + (n % d + (x + 1))) = 0 := by
          rw [show c _ = _ from qLucas hd hζ n _, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : n % d + (x + 1) < d),
            qBinom_eq_zero_of_lt (by omega : n % d < n % d + (x + 1)), eval₂_zero, mul_zero]
        rw [hc0]; simp [g, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
    rw [hhead, htail, add_zero]
  have hfull : ∀ q : ℕ, ∑ k ∈ range (d * q), g (c (k + 1)) (c k) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, sum_range_add, ih, zero_add]
      simpa [add_assoc] using hblock q d (by omega) le_rfl
  rw [← Nat.div_add_mod m d, sum_range_add, hfull (m / d), zero_add]
  simpa [add_assoc] using hblock (m / d) (m % d) (by omega) (Nat.mod_lt m hd0).le

private lemma choose_dvd_antiSum (n m a b : ℕ) (hm : m ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (n.choose m : ℤ) ∣
      ∑ k ∈ range m,
        ((n.choose (k + 1) : ℤ) ^ a * (n.choose k : ℤ) ^ b -
          (n.choose (k + 1) : ℤ) ^ b * (n.choose k : ℤ) ^ a) := by
  have hmon : (qBinom n m).Monic := by
    rw [qBinom_eq_prod_cyclotomic n m hm]
    exact monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ
  have hrat : (qBinom n m).map (Int.castRingHom ℚ) ∣ (qAntiSum n m a b).map (Int.castRingHom ℚ) := by
    rw [qBinom_eq_prod_cyclotomic n m hm, Polynomial.map_prod]
    simp_rw [map_cyclotomic_int]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hne => cyclotomic.isCoprime_rat hne) fun d hd => ?_
    simp only [mem_filter, mem_Icc] at hd
    have hζ := Complex.isPrimitiveRoot_exp d (by omega)
    rw [cyclotomic_eq_minpoly_rat hζ (by omega)]
    apply minpoly.dvd ℚ
    rw [aeval_def, eval₂_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext; simp]
    exact eval_qAntiSum_eq_zero hd.1.1 hζ hd.2 ha hb
  have hpoly : qBinom n m ∣ qAntiSum n m a b := by
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hmon,
      modByMonic_eq_zero_iff_dvd (hmon.map _)]
    exact hrat
  obtain ⟨Q, hQ⟩ := hpoly
  refine ⟨Q.eval 1, ?_⟩
  have hev := congr_arg (Polynomial.eval 1) hQ
  simpa only [qAntiSum, eval_mul, eval_finsetSum, eval_sub, eval_pow, eval_one_qBinom] using hev

private lemma main_proof : ∀ n : ℕ, S 1 n ∣ S 7 n := by
  intro n
  set m := n / 2
  have hm : m ≤ n := Nat.div_le_self n 2
  let f : ℕ → ℤ := fun k => (n.choose k : ℤ)
  let g : ℕ → ℤ := fun k => if k = 0 then 0 else (n.choose (k - 1) : ℤ)
  have htel : ∀ r : ℕ, 1 ≤ r →
      (∑ k ∈ range (m + 1), (f k ^ r - g k ^ r)) = (n.choose m : ℤ) ^ r := fun r hr => by
    induction m with
    | zero => simp [f, g, zero_pow (by omega : r ≠ 0)]
    | succ k ih => rw [sum_range_succ, ih]; simp [f, g]
  have hS1 : S 1 n = (n.choose m : ℤ) := by
    simpa [S, f, g] using htel 1 le_rfl
  rw [hS1]
  have hS7 : S 7 n =
      (∑ k ∈ range (m + 1), (f k ^ 7 - g k ^ 7)) -
        7 * (∑ k ∈ range (m + 1), (f k ^ 6 * g k - f k * g k ^ 6)) +
        21 * (∑ k ∈ range (m + 1), (f k ^ 5 * g k ^ 2 - f k ^ 2 * g k ^ 5)) -
        35 * (∑ k ∈ range (m + 1), (f k ^ 4 * g k ^ 3 - f k ^ 3 * g k ^ 4)) := by
    change ∑ k ∈ range (m + 1), (f k - g k) ^ 7 = _
    have hexp : ∀ k, (f k - g k) ^ 7 = (f k ^ 7 - g k ^ 7) -
        7 * (f k ^ 6 * g k - f k * g k ^ 6) +
        21 * (f k ^ 5 * g k ^ 2 - f k ^ 2 * g k ^ 5) -
        35 * (f k ^ 4 * g k ^ 3 - f k ^ 3 * g k ^ 4) := fun k => by ring
    simp_rw [hexp]; simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  have hanti : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (n.choose m : ℤ) ∣ ∑ k ∈ range (m + 1), (f k ^ a * g k ^ b - f k ^ b * g k ^ a) := by
    intro a b ha hb
    rw [Finset.sum_range_succ']
    simpa [f, g, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)] using
      choose_dvd_antiSum n m a b hm ha hb
  rw [hS7, htel 7 (by omega)]
  exact dvd_sub
    (dvd_add
      (dvd_sub (dvd_pow_self _ (by omega))
        (dvd_mul_of_dvd_right (by simpa only [pow_one] using hanti 6 1 (by omega) le_rfl) 7))
      (dvd_mul_of_dvd_right (hanti 5 2 (by omega) (by omega)) 21))
    (dvd_mul_of_dvd_right (hanti 4 3 (by omega) (by omega)) 35)

end

end OMA.P_oeis_a361891

theorem OMA.solution : type_of% @OMA.S_oeis_a361891.main :=
  OMA.P_oeis_a361891.main_proof
