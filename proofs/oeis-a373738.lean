import OMAStatements.S_oeis_a373738
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorization.PrimePow

namespace OMA.A373738Disproof

open OMA.S_oeis_a373738

private lemma sum_range_cast (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (j : ℝ) = (M : ℝ) * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (j : ℝ) ^ 2 = (M : ℝ) * (M + 1) * (2 * M + 1) / 6 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_sub_ge (M : ℕ) (v : ℝ) (h1 : (M : ℝ) ≤ v) (h2 : v ≤ M + 1) :
    v ^ 2 / 2 + v / 2 ≤ ∑ j ∈ Finset.range (M + 1), (v - (j : ℝ)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast]
  push_cast
  have hprod : 0 ≤ (v - M) * (M + 1 - v) := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  nlinarith

private lemma sum_sub_sq_ge (M : ℕ) (v : ℝ) (hv : 1 ≤ v) (h1 : (M : ℝ) ≤ v) (h2 : v ≤ M + 1) :
    v ^ 3 / 3 + v ^ 2 / 2 ≤ ∑ j ∈ Finset.range (M + 1), (v - (j : ℝ)) ^ 2 := by
  have hexp : ∑ j ∈ Finset.range (M + 1), (v - (j : ℝ)) ^ 2 =
      (M + 1 : ℝ) * v ^ 2 - 2 * v * ((M : ℝ) * (M + 1) / 2) +
        (M : ℝ) * (M + 1) * (2 * M + 1) / 6 := by
    have hsq : ∀ j ∈ Finset.range (M + 1), (v - (j : ℝ)) ^ 2 = v ^ 2 - 2 * v * j + j ^ 2 := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_cast, sum_range_sq_cast]
    push_cast
    ring
  rw [hexp]
  have hident :
      ((M + 1 : ℝ) * v ^ 2 - 2 * v * ((M : ℝ) * (M + 1) / 2) +
        (M : ℝ) * (M + 1) * (2 * M + 1) / 6) - (v ^ 3 / 3 + v ^ 2 / 2) =
      (v - (v - M) * (1 - (v - M)) * (1 - 2 * (v - M))) / 6 := by
    ring
  have hg0 : 0 ≤ v - M := sub_nonneg.mpr h1
  have hg1 : 0 ≤ 1 - (v - M) := by linarith
  have hprod_nonneg : 0 ≤ (v - M) * (1 - (v - M)) := mul_nonneg hg0 hg1
  have hprod_le : (v - M) * (1 - (v - M)) * (1 - 2 * (v - M)) ≤ (v - M) * (1 - (v - M)) := by
    nlinarith
  have hprod_le_one : (v - M) * (1 - (v - M)) ≤ 1 := by
    nlinarith [sq_nonneg (v - M)]
  linarith

private lemma smoothCount_singleton {r m : ℕ} (hr : 1 < r) (hm : 0 < m) :
    smoothCount [r] m = Nat.log r m + 1 := by
  simp only [smoothCount]
  have hterm : ∀ j ∈ Finset.range (Nat.log r m + 1),
      (if m / r ^ j = 0 then 0 else 1) = 1 := by
    intro j hj
    have hjle : j ≤ Nat.log r m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : r ^ j ≤ m :=
      (Nat.pow_le_pow_right (by omega) hjle).trans (Nat.pow_log_le_self r (Nat.ne_of_gt hm))
    have hpos : 0 < m / r ^ j := Nat.div_pos hpow (Nat.pow_pos (by omega))
    simp [Nat.ne_of_gt hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma log_div_lt_succ_nat_log {b k D : ℕ} (hb : 1 < b) (hD : 0 < D) (hk : 0 < k) :
    (Real.log k - Real.log D) / Real.log b < (Nat.log b (k / D) + 1 : ℝ) := by
  have hlt : k / D < b ^ (Nat.log b (k / D) + 1) := Nat.lt_pow_succ_log_self hb (k / D)
  have hmul : k < b ^ (Nat.log b (k / D) + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp hlt
  have hmulR : (k : ℝ) < (b : ℝ) ^ (Nat.log b (k / D) + 1) * (D : ℝ) := by exact_mod_cast hmul
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hlogb : 0 < Real.log b := Real.log_pos hbR
  have hlog : Real.log k < Real.log ((b : ℝ) ^ (Nat.log b (k / D) + 1) * (D : ℝ)) :=
    Real.log_lt_log hkR hmulR
  rw [Real.log_mul (pow_pos (by linarith) _).ne' hDR.ne', Real.log_pow] at hlog
  push_cast at hlog
  rw [div_lt_iff₀ hlogb]
  linarith

private lemma nat_log_le_log_div {b k D : ℕ} (hb : 1 < b) (hD : 0 < D) (hdiv : 0 < k / D) :
    (Nat.log b (k / D) : ℝ) ≤ (Real.log k - Real.log D) / Real.log b := by
  have hle : b ^ (Nat.log b (k / D)) ≤ k / D := Nat.pow_log_le_self b (Nat.ne_of_gt hdiv)
  have hmul : b ^ (Nat.log b (k / D)) * D ≤ k := (Nat.le_div_iff_mul_le hD).mp hle
  have hmulR : (b : ℝ) ^ (Nat.log b (k / D)) * (D : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmul
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hlogb : 0 < Real.log b := Real.log_pos hbR
  have hpos : (0 : ℝ) < (b : ℝ) ^ (Nat.log b (k / D)) * (D : ℝ) :=
    mul_pos (pow_pos (by linarith) _) hDR
  have hlog : Real.log ((b : ℝ) ^ (Nat.log b (k / D)) * (D : ℝ)) ≤ Real.log k :=
    Real.log_le_log hpos hmulR
  rw [Real.log_mul (pow_pos (by linarith) _).ne' hDR.ne', Real.log_pow] at hlog
  rw [le_div_iff₀ hlogb]
  linarith

private lemma smoothCount_triple_ge {p q r k : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : p ≤ k) :
    let a := Real.log p
    let b := Real.log q
    let c := Real.log r
    let L := Real.log k
    L ^ 3 / (6 * a * b * c) + L ^ 2 / (4 * b * c) + L ^ 2 / (4 * a * c) + L / (4 * c) ≤
      (smoothCount [p, q, r] k : ℝ) := by
  intro a b c L
  have hkpos : 0 < k := by omega
  have ha : 0 < a := Real.log_pos (by exact_mod_cast hp)
  have hb : 0 < b := Real.log_pos (by exact_mod_cast hq)
  have hc : 0 < c := Real.log_pos (by exact_mod_cast hr)
  have hunfold : (smoothCount [p, q, r] k : ℝ) =
      ∑ j₁ ∈ Finset.range (Nat.log p k + 1),
        ∑ j₂ ∈ Finset.range (Nat.log q (k / p ^ j₁) + 1),
          (smoothCount [r] ((k / p ^ j₁) / q ^ j₂) : ℝ) := by
    simp only [smoothCount, Nat.cast_sum]
  rw [hunfold]
  have hinner : ∀ j₁ ∈ Finset.range (Nat.log p k + 1),
      (L - (j₁ : ℝ) * a) ^ 2 / (2 * b * c) + (L - (j₁ : ℝ) * a) / (2 * c) ≤
        ∑ j₂ ∈ Finset.range (Nat.log q (k / p ^ j₁) + 1),
          (smoothCount [r] ((k / p ^ j₁) / q ^ j₂) : ℝ) := by
    intro j₁ hj₁
    have hj₁le : j₁ ≤ Nat.log p k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hpow1 : p ^ j₁ ≤ k :=
      (Nat.pow_le_pow_right (by omega) hj₁le).trans (Nat.pow_log_le_self p (Nat.ne_of_gt hkpos))
    have hk₁pos : 0 < k / p ^ j₁ := Nat.div_pos hpow1 (Nat.pow_pos (by omega))
    have hD₁pos : 0 < p ^ j₁ := Nat.pow_pos (by omega)
    have hstep2 : ∀ j₂ ∈ Finset.range (Nat.log q (k / p ^ j₁) + 1),
        (L - (j₁ : ℝ) * a - (j₂ : ℝ) * b) / c ≤
          (smoothCount [r] ((k / p ^ j₁) / q ^ j₂) : ℝ) := by
      intro j₂ hj₂
      have hj₂le : j₂ ≤ Nat.log q (k / p ^ j₁) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
      have hpow2 : q ^ j₂ ≤ k / p ^ j₁ :=
        (Nat.pow_le_pow_right (by omega) hj₂le).trans
          (Nat.pow_log_le_self q (Nat.ne_of_gt hk₁pos))
      have hk₂pos : 0 < (k / p ^ j₁) / q ^ j₂ := Nat.div_pos hpow2 (Nat.pow_pos (by omega))
      rw [smoothCount_singleton hr hk₂pos, Nat.div_div_eq_div_mul]
      have hD₂pos : 0 < p ^ j₁ * q ^ j₂ := Nat.mul_pos hD₁pos (Nat.pow_pos (by omega))
      have hlt := log_div_lt_succ_nat_log hr hD₂pos hkpos
      have hlogD : Real.log ((p ^ j₁ * q ^ j₂ : ℕ) : ℝ) = (j₁ : ℝ) * a + (j₂ : ℝ) * b := by
        push_cast
        rw [Real.log_mul (pow_pos (by exact_mod_cast (by omega : 0 < p)) _).ne'
            (pow_pos (by exact_mod_cast (by omega : 0 < q)) _).ne',
          Real.log_pow, Real.log_pow]
      rw [hlogD] at hlt
      have hsub : (L - (j₁ : ℝ) * a - (j₂ : ℝ) * b) / c =
          (Real.log k - ((j₁ : ℝ) * a + (j₂ : ℝ) * b)) / Real.log r := by
        dsimp [L, c]
        ring
      push_cast
      linarith
    have hsum2 := Finset.sum_le_sum hstep2
    set u := (L - (j₁ : ℝ) * a) / b
    set M₂ := Nat.log q (k / p ^ j₁)
    have hlogD₁ : Real.log ((p ^ j₁ : ℕ) : ℝ) = (j₁ : ℝ) * a := by
      push_cast
      rw [Real.log_pow]
    have hu1 : (M₂ : ℝ) ≤ u := by
      have h := nat_log_le_log_div hq hD₁pos hk₁pos
      rwa [hlogD₁] at h
    have hu2 : u ≤ M₂ + 1 := by
      have h := log_div_lt_succ_nat_log hq hD₁pos hkpos
      rw [hlogD₁] at h
      exact le_of_lt h
    have hrew : ∑ j₂ ∈ Finset.range (M₂ + 1), (L - (j₁ : ℝ) * a - (j₂ : ℝ) * b) / c =
        (b / c) * ∑ j₂ ∈ Finset.range (M₂ + 1), (u - (j₂ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j₂ _
      dsimp [u]
      field_simp [hb.ne', hc.ne']
    have hge := sum_sub_ge M₂ u hu1 hu2
    have hmul : (b / c) * (u ^ 2 / 2 + u / 2) ≤
        (b / c) * ∑ j₂ ∈ Finset.range (M₂ + 1), (u - (j₂ : ℝ)) :=
      mul_le_mul_of_nonneg_left hge (div_nonneg hb.le hc.le)
    have halg : (b / c) * (u ^ 2 / 2 + u / 2) =
        (L - (j₁ : ℝ) * a) ^ 2 / (2 * b * c) + (L - (j₁ : ℝ) * a) / (2 * c) := by
      dsimp [u]
      field_simp [hb.ne', hc.ne']
    linarith
  have houter := Finset.sum_le_sum hinner
  set v := L / a
  set M₁ := Nat.log p k
  have hv_one : 1 ≤ v := by
    dsimp [v, L, a]
    rw [le_div_iff₀ ha, one_mul]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hk)
  have hv1 : (M₁ : ℝ) ≤ v := by
    have h := nat_log_le_log_div hp (by omega : 0 < 1) (by simpa using hkpos)
    simpa [v, L, a] using h
  have hv2 : v ≤ M₁ + 1 := by
    have h := log_div_lt_succ_nat_log hp (by omega : 0 < 1) hkpos
    have h' : L / a < (M₁ + 1 : ℝ) := by simpa [M₁, L, a] using h
    exact le_of_lt h'
  have hsum_split :
      ∑ j₁ ∈ Finset.range (M₁ + 1),
        ((L - (j₁ : ℝ) * a) ^ 2 / (2 * b * c) + (L - (j₁ : ℝ) * a) / (2 * c)) =
      (a ^ 2 / (2 * b * c)) * (∑ j₁ ∈ Finset.range (M₁ + 1), (v - (j₁ : ℝ)) ^ 2) +
        (a / (2 * c)) * (∑ j₁ ∈ Finset.range (M₁ + 1), (v - (j₁ : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j₁ _
      dsimp [v]
      field_simp [ha.ne', hb.ne', hc.ne']
    · refine Finset.sum_congr rfl ?_
      intro j₁ _
      dsimp [v]
      field_simp [ha.ne', hc.ne']
  have hge2 := sum_sub_sq_ge M₁ v hv_one hv1 hv2
  have hge1 := sum_sub_ge M₁ v hv1 hv2
  have hmul2 : (a ^ 2 / (2 * b * c)) * (v ^ 3 / 3 + v ^ 2 / 2) ≤
      (a ^ 2 / (2 * b * c)) * ∑ j₁ ∈ Finset.range (M₁ + 1), (v - (j₁ : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hge2 (by positivity)
  have hmul1 : (a / (2 * c)) * (v ^ 2 / 2 + v / 2) ≤
      (a / (2 * c)) * ∑ j₁ ∈ Finset.range (M₁ + 1), (v - (j₁ : ℝ)) :=
    mul_le_mul_of_nonneg_left hge1 (by positivity)
  have hfinal :
      (a ^ 2 / (2 * b * c)) * (v ^ 3 / 3 + v ^ 2 / 2) + (a / (2 * c)) * (v ^ 2 / 2 + v / 2) =
      L ^ 3 / (6 * a * b * c) + L ^ 2 / (4 * b * c) + L ^ 2 / (4 * a * c) + L / (4 * c) := by
    dsimp [v]
    field_simp [ha.ne', hb.ne', hc.ne']
    ring
  linarith

private lemma primeFactors_thirty_pow {n : ℕ} (hn : n ≠ 0) :
    (30 ^ n).primeFactors = ([5, 3, 2] : List ℕ).toFinset := by
  rw [Nat.primeFactors_pow 30 hn]
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    have h30 : (30 : ℕ) = 5 * (3 * 2) := rfl
    rw [h30, hp.dvd_mul, hp.dvd_mul] at hdvd
    rcases hdvd with h5 | h3 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2))
  · rintro (rfl | rfl | rfl) <;> decide

private lemma nat_le_thirty_pow (n : ℕ) : n ≤ 30 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 30 ^ m := Nat.one_le_pow m 30 (by omega)
    calc m + 1 ≤ 30 ^ m + 1 := Nat.add_le_add_right ih 1
      _ ≤ 30 ^ m + 29 * 30 ^ m := Nat.add_le_add_left (by omega) _
      _ = 30 ^ (m + 1) := by ring

end OMA.A373738Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373738.main) := by
  intro hmain
  have hnodup : ([5, 3, 2] : List ℕ).Nodup := by decide
  have hprimes : ∀ p ∈ ([5, 3, 2] : List ℕ), Nat.Prime p := by decide
  have hlen : 2 ≤ ([5, 3, 2] : List ℕ).length := by decide
  obtain ⟨N, hN⟩ := hmain [5, 3, 2] hnodup hprimes hlen
  set a : ℝ := Real.log 5
  set b : ℝ := Real.log 3
  set c : ℝ := Real.log 2
  set d : ℝ := Real.log 30
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hpos_coeff : 0 < a + b - 2 * c := by
    have h1 : a + b = Real.log 15 := by
      dsimp [a, b]
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2 : 2 * c = Real.log 4 := by
      dsimp [c]
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hlt : Real.log 4 < Real.log 15 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  set C₂ : ℝ := (a + b - 2 * c) / (12 * a * b * c)
  set C₁ : ℝ := (a * b - 2 * b * c - 2 * a * c) / (12 * a * b * c)
  have hC₂ : 0 < C₂ := div_pos hpos_coeff (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (N : ℝ) 1) (max (1 / d) ((1 - C₁) / (C₂ * d))))
  have hn_gt_N : (N : ℝ) < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
  have hn_gt_1 : (1 : ℝ) < n := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hn_gt_invd : 1 / d < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn_gt_C : (1 - C₁) / (C₂ * d) < n :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn_pos : n ≠ 0 := by
    intro h0
    rw [h0] at hn_gt_1
    norm_num at hn_gt_1
  have hN_le_n : N ≤ n := Nat.le_of_lt (by exact_mod_cast hn_gt_N)
  set k : ℕ := 30 ^ n
  have hN_le_k : N ≤ k := hN_le_n.trans (OMA.A373738Disproof.nat_le_thirty_pow n)
  have hpf : k.primeFactors = ([5, 3, 2] : List ℕ).toFinset :=
    OMA.A373738Disproof.primeFactors_thirty_pow hn_pos
  have heq := hN k hN_le_k hpf
  have hk_ge_5 : 5 ≤ k := by
    have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn_pos
    have h30 : 30 ≤ 30 ^ n := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 30) h1
    omega
  have hsc := OMA.A373738Disproof.smoothCount_triple_ge
    (by omega : 1 < 5) (by omega : 1 < 3) (by omega : 1 < 2) hk_ge_5
  dsimp only at hsc
  set L : ℝ := Real.log (k : ℕ)
  have hL_eq : L = (n : ℝ) * d := by
    dsimp [L, k, d]
    push_cast
    rw [Real.log_pow]
  have hL_ge_1 : 1 < L := by
    rw [hL_eq]
    exact (div_lt_iff₀ hd).mp hn_gt_invd
  have hlin_gt_1 : 1 < C₂ * L + C₁ := by
    rw [hL_eq]
    have h := (div_lt_iff₀ (mul_pos hC₂ hd)).mp hn_gt_C
    nlinarith
  have hquad_pos : 0 < C₂ * L ^ 2 + C₁ * L - 1 / 6 := by
    nlinarith
  have hvol : OMA.S_oeis_a373738.volume [5, 3, 2] k =
      (1 + L / a) * (1 + L / b) * (1 + L / c) / 6 := by
    simp only [OMA.S_oeis_a373738.volume, List.length_cons, List.length_nil]
    norm_num [Nat.factorial]
    dsimp [L, a, b, c]
    ring
  have hdiff :
      (L ^ 3 / (6 * a * b * c) + L ^ 2 / (4 * b * c) + L ^ 2 / (4 * a * c) + L / (4 * c)) -
        ((1 + L / a) * (1 + L / b) * (1 + L / c) / 6) =
      C₂ * L ^ 2 + C₁ * L - 1 / 6 := by
    dsimp [C₂, C₁]
    field_simp [ha.ne', hb.ne', hc.ne']
    ring
  have hlt : OMA.S_oeis_a373738.volume [5, 3, 2] k <
      (OMA.S_oeis_a373738.smoothCount [5, 3, 2] k : ℝ) := by
    rw [hvol]
    have hsc' : L ^ 3 / (6 * a * b * c) + L ^ 2 / (4 * b * c) + L ^ 2 / (4 * a * c) + L / (4 * c) ≤
        (OMA.S_oeis_a373738.smoothCount [5, 3, 2] k : ℝ) := by
      simpa [a, b, c, L] using hsc
    linarith
  have hfloor : (⌊OMA.S_oeis_a373738.volume [5, 3, 2] k⌋ : ℝ) ≤
      OMA.S_oeis_a373738.volume [5, 3, 2] k := Int.floor_le _
  have hcast : ((OMA.S_oeis_a373738.smoothCount [5, 3, 2] k : ℤ) : ℝ) =
      (⌊OMA.S_oeis_a373738.volume [5, 3, 2] k⌋ : ℝ) := by
    exact_mod_cast heq
  rw [Int.cast_natCast] at hcast
  linarith
