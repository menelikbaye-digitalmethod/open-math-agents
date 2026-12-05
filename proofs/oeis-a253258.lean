import OMAStatements.S_oeis_a253258

namespace OMA.A253258Proof

open OMA.S_oeis_a253258

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h2 : k % 2 = 0
    · have hk2 : 1 ≤ k / 2 := by omega
      rcases ih (k / 2) (by omega) hk2 with ⟨m, q, hq, hEq⟩
      exact ⟨m + 1, q, hq, by rw [pow_succ', mul_assoc, ← hEq]; omega⟩
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    let c := srsRowLen j
    c * (c + 1) ≤ 2 * j ∧ 2 * j < (c + 1) * (c + 2) := by
  dsimp only [srsRowLen]
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs_ge3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [this, hs2, hj]
  set c := (s - 1) / 2
  have h1 : 2 * c + 1 ≤ s := by omega
  have h2 : s ≤ 2 * c + 2 := by omega
  have hlow : (2 * c + 1) * (2 * c + 1) ≤ 8 * j + 1 := by
    calc (2 * c + 1) * (2 * c + 1) ≤ s * s := Nat.mul_le_mul h1 h1
      _ ≤ 8 * j + 1 := hs1
  have hhi : 8 * j + 1 < (2 * c + 3) * (2 * c + 3) := by
    have : s + 1 ≤ 2 * c + 3 := by omega
    calc 8 * j + 1 < (s + 1) * (s + 1) := hs2
      _ ≤ (2 * c + 3) * (2 * c + 3) := Nat.mul_le_mul this this
  constructor <;> nlinarith only [hlow, hhi]

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  rw [if_pos hi_odd]
  have hcop : Nat.Coprime i (2 ^ m) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hi_odd
  have hdvd : i ∣ j ↔ i ∣ q := by
    rw [hj]
    exact hcop.dvd_mul_left
  simp [hdvd]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  rw [if_neg (by omega : ¬ i % 2 = 1)]
  set B := 2 ^ (m + 1)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have hhalf_le : i / 2 ≤ j := by omega
  have hiff : i ∣ (j - i / 2) ↔ B ∣ i ∧ (i / B) ∣ q := by
    constructor
    · intro hdvd
      rcases hdvd with ⟨t, ht⟩
      have hj_eq : j = i * t + i / 2 := by omega
      have h2j : 2 * j = i * (2 * t + 1) := by
        have hi2 : 2 * (i / 2) = i := by omega
        calc 2 * j = 2 * (i * t + i / 2) := by rw [hj_eq]
          _ = 2 * (i * t) + 2 * (i / 2) := by ring
          _ = 2 * (i * t) + i := by rw [hi2]
          _ = i * (2 * t + 1) := by ring
      have h2j' : 2 * j = B * q := by
        rw [hj]; dsimp only [B]; rw [pow_succ', mul_assoc]
      have hEq : B * q = i * (2 * t + 1) := by linarith
      have hcopB : Nat.Coprime B (2 * t + 1) := by
        dsimp only [B]
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_two_left]
        exact ⟨t, by ring⟩
      have hBi : B ∣ i := by
        have h1 : B ∣ i * (2 * t + 1) := ⟨q, hEq.symm⟩
        exact hcopB.dvd_of_dvd_mul_right h1
      refine ⟨hBi, ?_⟩
      rcases hBi with ⟨r, hr⟩
      have hrq : q = r * (2 * t + 1) := by
        have : B * q = B * (r * (2 * t + 1)) := by
          rw [hEq, hr]; ring
        exact Nat.eq_of_mul_eq_mul_left hB_pos this
      rw [hr, Nat.mul_div_right r hB_pos]
      exact ⟨2 * t + 1, hrq⟩
    · rintro ⟨hBi, hrq⟩
      rcases hBi with ⟨r, hr⟩
      rw [hr, Nat.mul_div_right r hB_pos] at hrq
      rcases hrq with ⟨u, hu⟩
      have hu_odd : Odd u := by
        rcases hq with ⟨w, hw⟩
        by_contra hnu
        rw [Nat.not_odd_iff_even] at hnu
        rcases hnu with ⟨v, hv⟩
        have : (r * u) % 2 = 0 := by
          rw [hv, show r * (v + v) = 2 * (r * v) by ring, Nat.mul_mod_right]
        rw [← hu] at this
        omega
      rcases hu_odd with ⟨t, ht⟩
      have h2j : 2 * j = i * (2 * t + 1) := by
        calc 2 * j = 2 * (2 ^ m * q) := by rw [hj]
          _ = B * q := by dsimp only [B]; rw [pow_succ', mul_assoc]
          _ = B * (r * (2 * t + 1)) := by rw [hu, ht]
          _ = (B * r) * (2 * t + 1) := by ring
          _ = i * (2 * t + 1) := by rw [← hr]
      refine ⟨t, ?_⟩
      have hi2 : 2 * (i / 2) = i := by omega
      have h1 : 2 * (j - i / 2) = 2 * (i * t) := by
        have hsub : 2 * (j - i / 2) + i = 2 * j := by omega
        linarith only [hsub, h2j]
      omega
  simp [hiff]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2


/-- For any positive odd `q` and any `t : ℕ`, count divisors `d | q` in `(t/2, t]`. -/
private def dyadicCount (q t : ℕ) : ℕ :=
  (q.divisors.filter fun d => d ≤ t ∧ t < 2 * d).card

/-- Maximum of `dyadicCount q t` over `t ∈ [1, q]`. -/
private def maxDyadicCount (q : ℕ) : ℕ :=
  if h : (Finset.Icc 1 q).Nonempty then
    ((Finset.Icc 1 q).image (dyadicCount q)).max' (h.image _)
  else 0

private lemma maxDyadicCount_def (q : ℕ) (hq : 1 ≤ q) :
    maxDyadicCount q = ((Finset.Icc 1 q).image (dyadicCount q)).max'
      ((Finset.nonempty_Icc.mpr hq).image _) := by
  unfold maxDyadicCount
  rw [dif_pos (Finset.nonempty_Icc.mpr hq)]

private lemma dyadicCount_le_max {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    dyadicCount q t ≤ maxDyadicCount q := by
  rw [maxDyadicCount_def q hq]
  by_cases ht0 : t = 0
  · subst ht0
    unfold dyadicCount
    have : q.divisors.filter (fun d => d ≤ 0 ∧ 0 < 2 * d) = ∅ := by
      ext d; simp
    rw [this, Finset.card_empty]; exact Nat.zero_le _
  · by_cases htq : t ≤ q
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, htq⟩, rfl⟩)
    · have hsub : q.divisors.filter (fun d => d ≤ t ∧ t < 2 * d) ⊆
          q.divisors.filter (fun d => d ≤ q ∧ q < 2 * d) := by
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        have hdq : d ≤ q := Nat.le_of_dvd (by omega) hd.1.1
        exact ⟨hd.1, hdq, by omega⟩
      calc dyadicCount q t
          ≤ dyadicCount q q := Finset.card_le_card hsub
        _ ≤ _ :=
            Finset.le_max' _ _ (Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, rfl⟩)

/-- For odd `q >= 1`, `srsMaxWidth q = maxDyadicCount q` (symmetry `d ↦ q / d` removes the cutoff `c`). -/
private lemma srsMaxWidth_eq_maxDyadicCount {q : ℕ} (hq : Odd q) :
    srsMaxWidth q = (maxDyadicCount q : ℤ) := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
  have hq0 : q ≠ 0 := by omega
  have hspec := srsRowLen_spec hq1
  set c := srsRowLen q
  have hc1 : 1 ≤ c := by
    by_contra h0; have : c = 0 := by omega
    rw [this] at hspec; simp at hspec; omega
  have hc_le_2q : c ≤ 2 * q := by
    by_contra hgt
    have hge : 2 * q + 1 ≤ c := by omega
    nlinarith only [hge, hspec.1, hq1]
  have hq_eq : q = 2 ^ 0 * q := by simp
  have hleg_eq : ∀ t, t ≤ 2 * q → srsLegWidth q t = (dyadicCount q t : ℤ) := by
    intro t ht
    rw [srsLegWidth_eq_card_sub hq hq_eq ht]
    have hsub : q.divisors.filter (fun e => 2 * e ≤ t) ⊆ q.divisors.filter (· ≤ t) := by
      intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, by omega⟩
    have hsdiff : (q.divisors.filter (· ≤ t)) \ (q.divisors.filter (fun e => 2 * e ≤ t)) =
        q.divisors.filter (fun e => e ≤ t ∧ t < 2 * e) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨⟨hd, h1⟩, h2⟩ => ⟨hd, h1, h2 hd⟩, fun ⟨hd, h1, h2⟩ => ⟨⟨hd, h1⟩, fun _ => h2⟩⟩
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [hsdiff] at hcard
    have hle := Finset.card_le_card hsub
    unfold dyadicCount
    change ((q.divisors.filter (· ≤ t)).card : ℤ) - ((q.divisors.filter (fun e => 2 * e ≤ t)).card : ℤ) = _
    omega
  have hne : (Finset.Icc 1 c).Nonempty := Finset.nonempty_Icc.mpr hc1
  unfold srsMaxWidth
  rw [dif_pos hne]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have htc : t ≤ c := (Finset.mem_Icc.mp ht).2
    rw [hleg_eq t (le_trans htc hc_le_2q)]
    exact_mod_cast dyadicCount_le_max hq1 t
  · -- Show every dyadicCount q t (1 <= t <= q) is achieved at some t' ∈ [1, c]!
    have hmax_mem : maxDyadicCount q ∈ (Finset.Icc 1 q).image (dyadicCount q) := by
      rw [maxDyadicCount_def q hq1]
      exact Finset.max'_mem _ ((Finset.nonempty_Icc.mpr hq1).image _)
    rcases Finset.mem_image.mp hmax_mem with ⟨t, htI, hteq⟩
    rw [← hteq]
    set S := q.divisors.filter (fun d => d ≤ t ∧ t < 2 * d)
    by_cases hSne : S.Nonempty
    · set dmax := S.max' hSne
      set dmin := S.min' hSne
      have hdmax_mem : dmax ∈ S := Finset.max'_mem S hSne
      have hdmin_mem : dmin ∈ S := Finset.min'_mem S hSne
      simp only [S, Finset.mem_filter, Nat.mem_divisors] at hdmax_mem hdmin_mem
      have hdmax_lt : dmax < 2 * dmin := by omega
      -- Either dmax <= c or q / dmin <= c!
      have hodd_div : ∀ x, x ∣ q → x % 2 = 1 := by
        intro x hx
        rcases hx with ⟨u, hu⟩; rcases hq with ⟨w, hw⟩
        by_contra h; have h2 : x % 2 = 0 := by omega
        have : (x * u) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      have hsq_ge : ∀ x, x ∣ q → c < x → 2 * q ≤ x * x := by
        intro x hx hcx
        rcases hx with ⟨u, hu⟩
        have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos ⟨u, hu⟩ (by omega)
        have hmul : (c + 1) * (c + 2) ≤ x * (x + 1) := Nat.mul_le_mul (by omega) (by omega)
        have hlt2 : 2 * q < x * (x + 1) := lt_of_lt_of_le hspec.2 hmul
        have h2u : 2 * u ≤ x := by nlinarith only [hlt2, hu, hx1]
        nlinarith only [h2u, hu, hx1]
      by_cases hdmax_le : dmax ≤ c
      · -- Achieve at t' = dmax ∈ [1, c]!
        have hdmax1 : 1 ≤ dmax := Nat.pos_of_dvd_of_pos hdmax_mem.1.1 (by omega)
        have hS_sub : S ⊆ q.divisors.filter (fun d => d ≤ dmax ∧ dmax < 2 * d) := by
          intro d hd
          have hd_le : d ≤ dmax := Finset.le_max' S d hd
          have hd_ge : dmin ≤ d := Finset.min'_le S d hd
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, hd_le, by omega⟩
        have hle_c : (dyadicCount q t : ℤ) ≤ srsLegWidth q dmax := by
          rw [hleg_eq dmax (le_trans hdmax_le hc_le_2q)]
          exact_mod_cast Finset.card_le_card hS_sub
        exact le_trans hle_c (Finset.le_max' _ _ (Finset.mem_image.mpr
          ⟨dmax, Finset.mem_Icc.mpr ⟨hdmax1, hdmax_le⟩, rfl⟩))
      · -- Then e := q / dmin <= c, and d ↦ q / d maps S injectively into {e' | q : e' <= e < 2 * e'}!
        set e := q / dmin
        have hdmin_dvd : dmin ∣ q := hdmin_mem.1.1
        have hdmin_pos : 0 < dmin := Nat.pos_of_dvd_of_pos hdmin_dvd (by omega)
        have he_mul : dmin * e = q := Nat.mul_div_cancel' hdmin_dvd
        have he_dvd : e ∣ q := ⟨dmin, by rw [mul_comm, he_mul]⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
        have he_le_c : e ≤ c := by
          by_contra hgt
          have hsq1 := hsq_ge dmax hdmax_mem.1.1 (by omega)
          have hsq2 := hsq_ge e he_dvd (by omega)
          have hprod_lt : dmax * e < 2 * q := by
            calc dmax * e < (2 * dmin) * e := Nat.mul_lt_mul_of_pos_right hdmax_lt he1
              _ = 2 * (dmin * e) := by ring
              _ = 2 * q := by rw [he_mul]
          have hsq_lt : (dmax * e) * (dmax * e) < (2 * q) * (2 * q) :=
            Nat.mul_lt_mul'' hprod_lt hprod_lt
          have hsq_ge_p : (2 * q) * (2 * q) ≤ (dmax * e) * (dmax * e) := by
            calc (2 * q) * (2 * q) ≤ (dmax * dmax) * (e * e) := Nat.mul_le_mul hsq1 hsq2
              _ = (dmax * e) * (dmax * e) := by ring
          omega
        have hcard_le : S.card ≤ dyadicCount q e := by
          unfold dyadicCount
          refine Finset.card_le_card_of_injOn (fun d => q / d) ?_ ?_
          · intro d hd
            have hd_mem := Finset.mem_filter.mp hd
            have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd_mem.1).1
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
            have hd_mul : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
            have hd_le_max : d ≤ dmax := Finset.le_max' S d hd
            have hd_ge_min : dmin ≤ d := Finset.min'_le S d hd
            simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
            refine ⟨⟨⟨d, by rw [mul_comm, hd_mul]⟩, hq0⟩, ?_, ?_⟩
            · have : d * (q / d) ≤ d * e := by
                calc d * (q / d) = q := hd_mul
                  _ = dmin * e := he_mul.symm
                  _ ≤ d * e := Nat.mul_le_mul_right e hd_ge_min
              exact Nat.le_of_mul_le_mul_left this hd_pos
            · have : d * e < d * (2 * (q / d)) := by
                have h2q_eq : 2 * q = d * (2 * (q / d)) := by
                  calc 2 * q = 2 * (d * (q / d)) := by rw [hd_mul]
                    _ = d * (2 * (q / d)) := by ring
                calc d * e ≤ dmax * e := Nat.mul_le_mul_right e hd_le_max
                  _ < (2 * dmin) * e := Nat.mul_lt_mul_of_pos_right hdmax_lt he1
                  _ = 2 * (dmin * e) := by ring
                  _ = 2 * q := by rw [he_mul]
                  _ = d * (2 * (q / d)) := h2q_eq
              exact Nat.lt_of_mul_lt_mul_left this
          · intro d1 hd1 d2 hd2 hEq
            dsimp only at hEq
            have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
            have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1
            have hpos : 0 < q / d1 := Nat.pos_of_ne_zero fun h0 => by
              rw [h0, mul_zero] at h1; exact hq0 h1.symm
            have hmul_eq : d1 * (q / d1) = d2 * (q / d1) := by rw [h1, hEq, h2]
            exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq
        have hle_c : (dyadicCount q t : ℤ) ≤ srsLegWidth q e := by
          rw [hleg_eq e (le_trans he_le_c hc_le_2q)]
          exact_mod_cast hcard_le
        exact le_trans hle_c (Finset.le_max' _ _ (Finset.mem_image.mpr
          ⟨e, Finset.mem_Icc.mpr ⟨he1, he_le_c⟩, rfl⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have h0 : dyadicCount q t = 0 := by
        unfold dyadicCount; change S.card = 0; rw [hSne]; rfl
      rw [h0]
      have h1 : (0 : ℤ) ≤ srsLegWidth q 1 := by rw [hleg_eq 1 (by omega)]; positivity
      exact le_trans h1 (Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hc1⟩, rfl⟩))

private lemma divisors_three_five (a b : ℕ) :
    (3 ^ a * 5 ^ b).divisors =
      ((Finset.range (a + 1)) ×ˢ (Finset.range (b + 1))).image (fun p => 3 ^ p.1 * 5 ^ p.2) := by
  have hne0 : 3 ^ a * 5 ^ b ≠ 0 := by positivity
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
    set i := padicValNat 3 d
    have h3d : 3 ^ i ∣ d := pow_padicValNat_dvd
    rcases h3d with ⟨m, hm⟩
    have hm_dvd : m ∣ 3 ^ a * 5 ^ b := dvd_trans ⟨3 ^ i, by rw [mul_comm, ← hm]⟩ hd
    have h3_ndvd_m : ¬ 3 ∣ m := by
      intro h3m
      rcases h3m with ⟨u, hu⟩
      have hpow : 3 ^ (i + 1) ∣ d := ⟨u, by rw [hm, hu, pow_succ, mul_assoc]⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := (padicValNat_dvd_iff_le (by omega : d ≠ 0)).mp hpow
      omega
    have hcop_m : Nat.Coprime m (3 ^ a) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_m).symm).pow_right a
    have hm5 : m ∣ 5 ^ b := hcop_m.dvd_of_dvd_mul_left hm_dvd
    have h3i_dvd : 3 ^ i ∣ 3 ^ a := by
      have hcop3 : Nat.Coprime (3 ^ i) (5 ^ b) :=
        ((by decide : Nat.Coprime 3 5).pow_left i).pow_right b
      exact hcop3.dvd_of_dvd_mul_right (dvd_trans ⟨m, hm⟩ hd)
    have hi_le : i ≤ a := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 3)).mp h3i_dvd
    rcases (Nat.dvd_prime_pow Nat.prime_five).mp hm5 with ⟨j, hjb, rfl⟩
    exact ⟨i, j, ⟨by omega, by omega⟩, hm.symm⟩
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 5 (by omega)), hne0⟩

private lemma maxDyadicCount_three_pow (a : ℕ) : maxDyadicCount (3 ^ a) = 1 := by
  have hq1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
  apply le_antisymm
  · rw [maxDyadicCount_def _ hq1, Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    unfold dyadicCount
    rw [Finset.card_le_one]
    intro d1 hd1 d2 hd2
    simp only [Finset.mem_filter, Nat.divisors_prime_pow Nat.prime_three, Finset.mem_map,
      Finset.mem_range, Function.Embedding.coeFn_mk] at hd1 hd2
    rcases hd1.1 with ⟨i, _, rfl⟩
    rcases hd2.1 with ⟨j, _, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h3 : 3 * 3 ^ i ≤ 3 ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt
      omega
    · have h3 : 3 * 3 ^ j ≤ 3 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt
      omega
  · have h1 : 1 ≤ dyadicCount (3 ^ a) 1 := by
      unfold dyadicCount
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩, le_rfl, by omega⟩⟩
    exact le_trans h1 (dyadicCount_le_max hq1 1)

private lemma maxDyadicCount_step (a b : ℕ) :
    maxDyadicCount (3 ^ a * 5 ^ (b + 1)) ≤ maxDyadicCount (3 ^ a * 5 ^ b) + 1 := by
  have hq1 : 1 ≤ 3 ^ a * 5 ^ (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hq0 : 1 ≤ 3 ^ a * 5 ^ b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [maxDyadicCount_def _ hq1, Finset.max'_le_iff]
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
  set S_old := (3 ^ a * 5 ^ b).divisors.filter (fun d => d ≤ t ∧ t < 2 * d)
  set S_new := ((Finset.range (a + 1)).image (fun i => 3 ^ i * 5 ^ (b + 1))).filter
    (fun d => d ≤ t ∧ t < 2 * d)
  have hsub : (3 ^ a * 5 ^ (b + 1)).divisors.filter (fun d => d ≤ t ∧ t < 2 * d) ⊆ S_old ∪ S_new := by
    intro d hd
    simp only [Finset.mem_filter, divisors_three_five, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists] at hd
    rcases hd with ⟨⟨i, j, ⟨hi, hj⟩, rfl⟩, hdt, ht2d⟩
    by_cases hjb : j < b + 1
    · apply Finset.mem_union_left
      simp only [S_old, Finset.mem_filter, divisors_three_five, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, Prod.exists]
      exact ⟨⟨i, j, ⟨hi, hjb⟩, rfl⟩, hdt, ht2d⟩
    · have hj_eq : j = b + 1 := by omega
      subst hj_eq
      apply Finset.mem_union_right
      simp only [S_new, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      exact ⟨⟨i, hi, rfl⟩, hdt, ht2d⟩
  have hnew_le1 : S_new.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d1 hd1 d2 hd2
    simp only [S_new, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hd1 hd2
    rcases hd1.1 with ⟨i, _, rfl⟩
    rcases hd2.1 with ⟨j, _, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h3 : 3 * 3 ^ i ≤ 3 ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt
      have : 3 * (3 ^ i * 5 ^ (b + 1)) ≤ 3 ^ j * 5 ^ (b + 1) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h3
      omega
    · have h3 : 3 * 3 ^ j ≤ 3 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt
      have : 3 * (3 ^ j * 5 ^ (b + 1)) ≤ 3 ^ i * 5 ^ (b + 1) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h3
      omega
  have hcard : dyadicCount (3 ^ a * 5 ^ (b + 1)) t ≤ S_old.card + S_new.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le S_old S_new)
  have hold_le : S_old.card ≤ maxDyadicCount (3 ^ a * 5 ^ b) := dyadicCount_le_max hq0 t
  omega

private lemma maxDyadicCount_large (k : ℕ) (hk : 1 ≤ k) :
    k ≤ maxDyadicCount (3 ^ (6 * k) * 5 ^ (3 * k)) := by
  set q := 3 ^ (6 * k) * 5 ^ (3 * k)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- Card of q.divisors = (6*k + 1) * (3*k + 1)
  have hcard_q : q.divisors.card = (6 * k + 1) * (3 * k + 1) := by
    rw [divisors_three_five, Finset.card_image_of_injective]
    · simp
    · intro p1 p2 hEq
      dsimp only at hEq
      have hcop3 : Nat.Coprime (3 ^ p1.1) (5 ^ p2.2) :=
        ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
      have h3 : 3 ^ p1.1 = 3 ^ p2.1 := by
        apply Nat.dvd_antisymm
        · exact hcop3.dvd_of_dvd_mul_right ⟨5 ^ p1.2, hEq.symm⟩
        · have hcop3' : Nat.Coprime (3 ^ p2.1) (5 ^ p1.2) :=
            ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
          exact hcop3'.dvd_of_dvd_mul_right ⟨5 ^ p2.2, hEq⟩
      have h1 : p1.1 = p2.1 := Nat.pow_right_injective (by omega : 2 ≤ 3) h3
      have h5 : 5 ^ p1.2 = 5 ^ p2.2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ p1.1) (by rw [← h1] at hEq; exact hEq)
      have h2 : p1.2 = p2.2 := Nat.pow_right_injective (by omega : 2 ≤ 5) h5
      exact Prod.ext h1 h2
  -- q < 2^(18*k) since 3^2 * 5 = 45 < 64 = 2^6
  have hq_lt : q < 2 ^ (18 * k) := by
    have h45 : q = 45 ^ (3 * k) := by
      dsimp only [q]
      rw [show 6 * k = 2 * (3 * k) by omega, pow_mul, ← mul_pow]
      norm_num
    have h64 : 2 ^ (18 * k) = 64 ^ (3 * k) := by
      rw [show 18 * k = 6 * (3 * k) by omega, pow_mul]; norm_num
    rw [h45, h64]
    exact Nat.pow_lt_pow_left (by omega : 45 < 64) (by omega)
  -- Map each d ∈ q.divisors to Nat.log 2 d ∈ Finset.range (18 * k)
  have hmaps : ∀ d ∈ q.divisors, Nat.log 2 d ∈ Finset.range (18 * k) := by
    intro d hd
    rw [Finset.mem_range]
    have hd_le : d ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    exact Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hd_le hq_lt)
  have hmul_lt : (Finset.range (18 * k)).card * k < q.divisors.card := by
    rw [Finset.card_range, hcard_q]; nlinarith only [hk]
  rcases Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hmul_lt with ⟨r, _, hr_card⟩
  set t := 2 ^ (r + 1) - 1
  have hsub : q.divisors.filter (fun d => Nat.log 2 d = r) ⊆
      q.divisors.filter (fun d => d ≤ t ∧ t < 2 * d) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd.1).1 (by omega)
    have hlow : 2 ^ r ≤ d := by rw [← hd.2]; exact Nat.pow_log_le_self 2 (by omega)
    have hhi : d < 2 ^ (r + 1) := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) d
      rw [hd.2] at this; exact this
    have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    exact ⟨hd.1, by omega, by omega⟩
  have hle : k ≤ dyadicCount q t := le_trans (le_of_lt hr_card) (Finset.card_le_card hsub)
  exact le_trans hle (dyadicCount_le_max hq1 t)

private lemma discrete_ivt (f : ℕ → ℕ) (hstep : ∀ j, f (j + 1) ≤ f j + 1) :
    ∀ n k, f 0 ≤ k → k ≤ f n → ∃ j ≤ n, f j = k := by
  intro n
  induction n with
  | zero => intro k h1 h2; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
      intro k h0 hle
      by_cases hkn : k ≤ f n
      · rcases ih k h0 hkn with ⟨j, hjn, hj⟩
        exact ⟨j, by omega, hj⟩
      · have hs := hstep n
        exact ⟨n + 1, le_rfl, by omega⟩

theorem main_proof :
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, Odd n ∧ srsMaxWidth n = (k : ℤ) := by
  intro k hk
  set a := 6 * k
  set f : ℕ → ℕ := fun b => maxDyadicCount (3 ^ a * 5 ^ b)
  have hf0 : f 0 = 1 := by
    dsimp only [f]; simp [maxDyadicCount_three_pow]
  have hf_hi : k ≤ f (3 * k) := maxDyadicCount_large k hk
  rcases discrete_ivt f (fun b => maxDyadicCount_step a b) (3 * k) k (by omega) hf_hi with
    ⟨b, _, hfb⟩
  set n := 3 ^ a * 5 ^ b
  have hn_odd : Odd n := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
  refine ⟨n, hn_odd, ?_⟩
  rw [srsMaxWidth_eq_maxDyadicCount hn_odd]
  exact_mod_cast hfb

end OMA.A253258Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a253258.main :=
  OMA.A253258Proof.main_proof
