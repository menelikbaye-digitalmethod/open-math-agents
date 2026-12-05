import OMAStatements.S_mo_377453

-- Problem: gaps between values of x^2 + s y^2 at integer points (MathOverflow 377453)
-- Disproof. For a rational c = a/n the values n^2 (x^2 + c^2 y^2) = (n x)^2 + (a y)^2 are sums of
-- two squares, and sums of two squares have arbitrarily long gaps (Chinese remainder theorem with
-- primes r = 3 mod 4: make N + i divisible by r_i exactly once). The set of t that lie extremely
-- close to (and above) such a rational, with closeness tied to the location of a long gap, is open
-- and dense for each wanted gap length; by Baire some t in (1, 2) lies in all of them. Then
-- s = t^2 is irrational (it is too well approximated by rationals a^2/n^2) and the values of
-- x^2 + s y^2 miss intervals of every length.

namespace OMA.P377453

open OMA.S_mo_377453

theorem gapNat : ∀ G : ℕ, ∃ N M : ℕ, 0 < M ∧ ∀ k : ℕ, k ≡ N [MOD M] →
    ∀ i : ℕ, 1 ≤ i → i ≤ G → ¬ ∃ x y : ℕ, k + i = x ^ 2 + y ^ 2 := by
  intro G
  induction G with
  | zero => exact ⟨0, 1, one_pos, fun k _ i h1 h2 => by omega⟩
  | succ G ih =>
    obtain ⟨N, M, hM, h⟩ := ih
    obtain ⟨r, hrM, hr, hr3⟩ : ∃ r, M < r ∧ r.Prime ∧ r % 4 = 3 := by
      obtain ⟨p, hp, hpp, hmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq M (q := 4) (a := 3) (by norm_num) (by norm_num)
      exact ⟨p, hp, hpp, hmod⟩
    have hco : Nat.Coprime M (r ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hr).mpr (Nat.not_dvd_of_pos_of_lt hM hrM)).symm
    let c := Nat.chineseRemainder hco N (r + (r ^ 2 - 1) * (G + 1))
    refine ⟨c.1, M * r ^ 2, Nat.mul_pos hM (pow_pos hr.pos 2), ?_⟩
    intro k hk i h1 h2
    have hkM : k ≡ N [MOD M] := (hk.of_mul_right _).trans c.2.1
    have hkr : k ≡ r + (r ^ 2 - 1) * (G + 1) [MOD r ^ 2] := (hk.of_mul_left _).trans c.2.2
    rcases Nat.lt_or_ge i (G + 1) with hi | hi
    · exact h k hkM i h1 (by omega)
    · have hi' : i = G + 1 := by omega
      subst hi'
      rintro ⟨x, y, hxy⟩
      have hrlt : r < r ^ 2 := by nlinarith [hr.two_le]
      have hm : (k + (G + 1)) % r ^ 2 = r := by
        have h1 := hkr.add_right (G + 1)
        have e : r + (r ^ 2 - 1) * (G + 1) + (G + 1) = r + r ^ 2 * (G + 1) := by
          obtain ⟨q, hq⟩ : ∃ q, r ^ 2 = q + 1 := ⟨r ^ 2 - 1, by omega⟩
          rw [hq]
          simp only [Nat.add_sub_cancel]
          ring
        rw [e] at h1
        have h2 : (k + (G + 1)) % r ^ 2 = (r + r ^ 2 * (G + 1)) % r ^ 2 := h1
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      have hd1 : r ∣ k + (G + 1) := by
        have h3 := Nat.div_add_mod (k + (G + 1)) (r ^ 2)
        rw [hm] at h3
        rw [← h3]
        exact Dvd.dvd.add (Dvd.dvd.mul_right (dvd_pow_self r two_ne_zero) _) dvd_rfl
      have hd2 : ¬ r ^ 2 ∣ k + (G + 1) := by
        intro hd
        have h3 := Nat.mod_eq_zero_of_dvd hd
        rw [hm] at h3
        exact hr.ne_zero h3
      have hne : k + (G + 1) ≠ 0 := by omega
      have : Fact r.Prime := Fact.mk hr
      have hv1 : 1 ≤ padicValNat r (k + (G + 1)) :=
        (padicValNat_dvd_iff_le hne).mp (by simpa using hd1)
      have hv2 : ¬ 2 ≤ padicValNat r (k + (G + 1)) :=
        fun hh => hd2 ((padicValNat_dvd_iff_le hne).mpr hh)
      have hv : padicValNat r (k + (G + 1)) = 1 := by omega
      have hev := (Nat.eq_sq_add_sq_iff.mp ⟨x, y, hxy⟩) r
        (Nat.mem_primeFactors.mpr ⟨hr, hd1, hne⟩) hr3
      rw [hv] at hev
      exact absurd hev (by decide)

theorem gapInt (G : ℕ) : ∃ N : ℕ, ∀ m : ℤ, (N : ℤ) < m → m ≤ N + G →
    ∀ x y : ℤ, x ^ 2 + y ^ 2 ≠ m := by
  obtain ⟨N, M, _, h⟩ := gapNat G
  refine ⟨N, fun m h1 h2 x y hxy => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = N + i := ⟨(m - N).toNat, by omega⟩
  refine h N (Nat.ModEq.refl _) i (by omega) (by omega) ⟨x.natAbs, y.natAbs, ?_⟩
  have h3 : ((N + i : ℕ) : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs]
    exact hxy.symm
  exact_mod_cast h3

def Good (k : ℕ) (t : ℝ) : Prop :=
  ∃ (a : ℤ) (n N G : ℕ), 0 < n ∧ k * n ^ 2 + 2 ≤ G ∧
    (∀ m : ℤ, (N : ℤ) < m → m ≤ N + G → ∀ x y : ℤ, x ^ 2 + y ^ 2 ≠ m) ∧
    (a : ℝ) / n < t ∧ t < (a : ℝ) / n + 1 / (4 * ((N : ℝ) + G))

theorem good_open (k : ℕ) : IsOpen {t : ℝ | Good k t} := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨a, n, N, G, h1, h2, h3, h4, h5⟩
  exact ⟨Set.Ioo _ _, fun u hu => ⟨a, n, N, G, h1, h2, h3, hu.1, hu.2⟩, isOpen_Ioo, ⟨h4, h5⟩⟩

theorem good_dense (k : ℕ) : Dense {t : ℝ | Good k t} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  obtain ⟨N, hN⟩ := gapInt (k * q.den ^ 2 + 2)
  have hη : (0 : ℝ) < 1 / (4 * ((N : ℝ) + ((k * q.den ^ 2 + 2 : ℕ) : ℝ))) := by positivity
  have hm : 0 < min (1 / (4 * ((N : ℝ) + ((k * q.den ^ 2 + 2 : ℕ) : ℝ)))) (x + ε - q) :=
    lt_min hη (by linarith)
  have hml := min_le_left (1 / (4 * ((N : ℝ) + ((k * q.den ^ 2 + 2 : ℕ) : ℝ)))) (x + ε - q)
  have hmr := min_le_right (1 / (4 * ((N : ℝ) + ((k * q.den ^ 2 + 2 : ℕ) : ℝ)))) (x + ε - q)
  have hq : ((q.num : ℤ) : ℝ) / ((q.den : ℕ) : ℝ) = (q : ℝ) := (Rat.cast_def q).symm
  refine ⟨(q : ℝ) + min (1 / (4 * ((N : ℝ) + ((k * q.den ^ 2 + 2 : ℕ) : ℝ)))) (x + ε - q) / 2,
    hball ?_, q.num, q.den, N, k * q.den ^ 2 + 2, q.den_pos, le_rfl, hN, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [hq]; linarith
  · rw [hq]; linarith

theorem good_d {t : ℝ} (h1 : 1 < t) (h2 : t < 2) {a : ℤ} {n N G : ℕ} (hG : 2 ≤ G)
    (h4 : (a : ℝ) / n < t) (h5 : t < (a : ℝ) / n + 1 / (4 * ((N : ℝ) + G))) :
    0 < t ^ 2 - ((a : ℝ) / n) ^ 2 ∧ (t ^ 2 - ((a : ℝ) / n) ^ 2) * ((N : ℝ) + G) < 1 := by
  have hG' : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpos : (0 : ℝ) < (N : ℝ) + G := by linarith
  set c : ℝ := (a : ℝ) / n with hc
  set η : ℝ := 1 / (4 * ((N : ℝ) + G)) with hηd
  have hη : η * ((N : ℝ) + G) = 1 / 4 := by rw [hηd]; field_simp
  have hη0 : 0 < η := by rw [hηd]; positivity
  have hη1 : η ≤ 1 / 8 := by nlinarith
  have e : t ^ 2 - c ^ 2 = (t - c) * (t + c) := by ring
  have hc0 : 0 < c := by linarith
  refine ⟨by rw [e]; exact mul_pos (by linarith) (by linarith), ?_⟩
  have h6 : (t - c) * (t + c) < η * 4 := by
    apply mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  rw [e]
  nlinarith

end OMA.P377453

open OMA.S_mo_377453 OMA.P377453 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377453.main) := by
  intro H
  have hd : Dense (⋂ k, {t : ℝ | Good k t}) := dense_iInter_of_isOpen_nat good_open good_dense
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hd.inter_open_nonempty (Set.Ioo 1 2) isOpen_Ioo ⟨3 / 2, by norm_num⟩
  rw [Set.mem_iInter] at ht
  have hs1 : 1 < t ^ 2 := by nlinarith
  have hirr : Irrational (t ^ 2) := by
    rw [irrational_iff_ne_rational]
    intro P Q hQ hPQ
    obtain ⟨a, n, N, G, hn, hG, -, h4, h5⟩ := ht Q.natAbs
    obtain ⟨hd0, hd1⟩ := good_d ht1 ht2 (by omega) h4 h5
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
    have key : (t ^ 2 - ((a : ℝ) / n) ^ 2) * ((Q : ℝ) * (n : ℝ) ^ 2) =
        ((P * (n : ℤ) ^ 2 - Q * a ^ 2 : ℤ) : ℝ) := by
      push_cast
      rw [hPQ]
      field_simp
    have hb : |(Q : ℝ) * (n : ℝ) ^ 2| ≤ (N : ℝ) + G := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
      have h6 : ((Q.natAbs * n ^ 2 + 2 : ℕ) : ℝ) ≤ G := by exact_mod_cast hG
      push_cast at h6
      rw [Nat.cast_natAbs, Int.cast_abs] at h6
      have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have habs : |((P * (n : ℤ) ^ 2 - Q * a ^ 2 : ℤ) : ℝ)| < 1 := by
      rw [← key, abs_mul, abs_of_pos hd0]
      nlinarith [abs_nonneg ((Q : ℝ) * (n : ℝ) ^ 2)]
    have hz : (P * (n : ℤ) ^ 2 - Q * a ^ 2 : ℤ) = 0 := by
      have h7 : |(P * (n : ℤ) ^ 2 - Q * a ^ 2 : ℤ)| < 1 := by exact_mod_cast habs
      exact Int.abs_lt_one_iff.mp h7
    rw [hz] at key
    have h8 : (Q : ℝ) * (n : ℝ) ^ 2 ≠ 0 := by positivity
    have h9 := mul_ne_zero hd0.ne' h8
    exact h9 (by simpa using key)
  obtain ⟨C, hC⟩ := H (t ^ 2) (by positivity) hirr
  obtain ⟨a, n, N, G, hn, hG, hgap, h4, h5⟩ := ht ⌈C⌉₊
  obtain ⟨hd0, hd1⟩ := good_d ht1 ht2 (by omega) h4 h5
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCk : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hG' : ((⌈C⌉₊ : ℝ)) * (n : ℝ) ^ 2 + 2 ≤ G := by exact_mod_cast hG
  -- the values miss the interval ((N+1)/n^2, (N+G)/n^2)
  have hfree : ∀ x y : ℤ, ((N : ℝ) + 1) / (n : ℝ) ^ 2 < (x : ℝ) ^ 2 + t ^ 2 * (y : ℝ) ^ 2 →
      (x : ℝ) ^ 2 + t ^ 2 * (y : ℝ) ^ 2 < ((N : ℝ) + G) / (n : ℝ) ^ 2 → False := by
    intro x y hA hB
    rw [div_lt_iff₀ hn2] at hA
    rw [lt_div_iff₀ hn2] at hB
    have hm : (((n : ℤ) * x) ^ 2 + (a * y) ^ 2 : ℤ) =
        ((x : ℝ) ^ 2 + t ^ 2 * (y : ℝ) ^ 2) * (n : ℝ) ^ 2 -
          (t ^ 2 - ((a : ℝ) / n) ^ 2) * ((y : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
      push_cast
      field_simp
      ring
    have hy0 : (0 : ℝ) ≤ (y : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
    have hx0 : (0 : ℝ) ≤ (x : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
    have hy1 : (y : ℝ) ^ 2 * (n : ℝ) ^ 2 < (N : ℝ) + G := by nlinarith
    have hlo : (N : ℝ) < (((n : ℤ) * x) ^ 2 + (a * y) ^ 2 : ℤ) := by
      rw [hm]; nlinarith
    have hhi : ((((n : ℤ) * x) ^ 2 + (a * y) ^ 2 : ℤ) : ℝ) < (N : ℝ) + G := by
      rw [hm]; nlinarith
    have hlo' : (N : ℤ) < ((n : ℤ) * x) ^ 2 + (a * y) ^ 2 := by exact_mod_cast hlo
    have hhi' : ((n : ℤ) * x) ^ 2 + (a * y) ^ 2 < (N : ℤ) + G := by exact_mod_cast hhi
    exact hgap _ hlo' hhi'.le _ _ rfl
  have hfin : {w : ℝ | w ∈ W (t ^ 2) ∧ w ≤ ((N : ℝ) + 1) / (n : ℝ) ^ 2}.Finite := by
    refine (((Set.finite_Icc (-(⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉)) ⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉).prod
      (Set.finite_Icc (-(⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉)) ⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉)).image
      (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + t ^ 2 * (p.2 : ℝ) ^ 2)).subset ?_
    rintro w ⟨⟨x, y, rfl⟩, hw⟩
    have hce := Int.le_ceil (((N : ℝ) + 1) / (n : ℝ) ^ 2)
    have hx2 : ((x ^ 2 : ℤ) : ℝ) ≤ (⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉ : ℝ) := by
      push_cast; nlinarith [sq_nonneg (y : ℝ), sq_nonneg (t * y)]
    have hy2 : ((y ^ 2 : ℤ) : ℝ) ≤ (⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉ : ℝ) := by
      push_cast; nlinarith [sq_nonneg (y : ℝ), sq_nonneg (x : ℝ)]
    have hx3 : x ^ 2 ≤ ⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉ := by exact_mod_cast hx2
    have hy3 : y ^ 2 ≤ ⌈((N : ℝ) + 1) / (n : ℝ) ^ 2⌉ := by exact_mod_cast hy2
    have e1 := Int.le_self_sq x
    have e2 := Int.le_self_sq (-x)
    have e3 := Int.le_self_sq y
    have e4 := Int.le_self_sq (-y)
    rw [neg_sq] at e2 e4
    refine ⟨(x, y), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> simp only <;> linarith
  have hA0 : (0 : ℝ) ≤ ((N : ℝ) + 1) / (n : ℝ) ^ 2 := by positivity
  obtain ⟨w, ⟨hwW, hwA⟩, hmax⟩ := Set.exists_max_image _ id hfin
    ⟨0, ⟨0, 0, by simp⟩, hA0⟩
  obtain ⟨w', hw'W, hlt, hle⟩ := hC w hwW
  by_cases hcase : w' ≤ ((N : ℝ) + 1) / (n : ℝ) ^ 2
  · have := hmax w' ⟨hw'W, hcase⟩
    simp only [id] at this
    linarith
  · rw [not_le] at hcase
    obtain ⟨x, y, rfl⟩ := hw'W
    refine hfree x y hcase ?_
    have hAB : ((N : ℝ) + 1) / (n : ℝ) ^ 2 + C < ((N : ℝ) + G) / (n : ℝ) ^ 2 := by
      rw [lt_div_iff₀ hn2, add_mul, div_mul_cancel₀ _ hn2.ne']
      nlinarith
    linarith
