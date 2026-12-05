import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1

/-! A greedy covering of a finite interval by translates of a dense subset. -/

open Finset Filter
open scoped BigOperators Classical

private def hits (N : ℕ) (S : Finset ℕ) (t x : ℕ) : Prop :=
  ∃ y ∈ S, x + N = t + y

private theorem chooseShift {N : ℕ} (hN : 0 < N) (S U : Finset ℕ)
    (hS : S ⊆ range N) (hU : U ⊆ range N) :
    ∃ t : ℕ, U.card * S.card ≤ (2 * N) * (U.filter (hits N S t)).card := by
  let offset : ℕ × ℕ → ℕ := fun p => p.1 + N - p.2
  let fiber (t : ℕ) := (U ×ˢ S).filter fun p => offset p = t
  have hcard (t : ℕ) : (fiber t).card = (U.filter (hits N S t)).card := by
    have himage : (fiber t).image Prod.fst = U.filter (hits N S t) := by
      ext x
      simp only [fiber, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨z, y⟩, ⟨hp, ht⟩, rfl⟩
        rcases mem_product.mp hp with ⟨hz, hy⟩
        have hyN := mem_range.mp (hS hy)
        change z + N - y = t at ht
        exact ⟨hz, y, hy, by omega⟩
      · rintro ⟨hx, y, hy, ht⟩
        exact ⟨(x, y), ⟨mem_product.mpr ⟨hx, hy⟩, by
          change x + N - y = t
          omega⟩, rfl⟩
    have hinj : Set.InjOn Prod.fst (fiber t : Set (ℕ × ℕ)) := by
      rintro ⟨x, y⟩ hp ⟨z, w⟩ hq hxz
      change x = z at hxz
      subst z
      obtain ⟨hp, hpt⟩ := mem_filter.mp (show (x, y) ∈ fiber t from hp)
      obtain ⟨hq, hqt⟩ := mem_filter.mp (show (x, w) ∈ fiber t from hq)
      have hy := mem_range.mp (hS (mem_product.mp hp).2)
      have hw := mem_range.mp (hS (mem_product.mp hq).2)
      change x + N - y = t at hpt
      change x + N - w = t at hqt
      have : y = w := by omega
      subst w
      rfl
    rw [← himage, card_image_iff.mpr hinj]
  have hmaps (p : ℕ × ℕ) (hp : p ∈ U ×ˢ S) : offset p ∈ range (2 * N) := by
    have hx := mem_range.mp (hU (mem_product.mp hp).1)
    apply mem_range.mpr
    change p.1 + N - p.2 < 2 * N
    omega
  have hsum : U.card * S.card = ∑ t ∈ range (2 * N), (U.filter (hits N S t)).card := by
    rw [← card_product]
    calc
      (U ×ˢ S).card = ∑ t ∈ range (2 * N), (fiber t).card :=
        card_eq_sum_card_fiberwise hmaps
      _ = _ := sum_congr rfl fun t _ => hcard t
  obtain ⟨t, _, ht⟩ := exists_max_image (range (2 * N))
    (fun t => (U.filter (hits N S t)).card) ⟨0, mem_range.mpr (by omega)⟩
  refine ⟨t, hsum.le.trans ?_⟩
  calc
    (∑ a ∈ range (2 * N), (U.filter (hits N S a)).card) ≤
        ∑ _a ∈ range (2 * N), (U.filter (hits N S t)).card :=
      sum_le_sum fun a ha => ht a ha
    _ = _ := by simp

private theorem lossNonneg {q : ℕ} (hq : 0 < q) :
    0 ≤ (1 : ℝ) - 1 / (2 * (q : ℝ)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < 2 * (q : ℝ) := by linarith
  exact sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by linarith))

private theorem chooseShifts {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (S U : Finset ℕ) (hS : S ⊆ range N) (hU : U ⊆ range N)
    (hden : N ≤ q * S.card) (K : ℕ) :
    ∃ ts : Fin K → ℕ, ∃ R : Finset ℕ, R ⊆ U ∧
      (R.card : ℝ) ≤ (1 - 1 / (2 * (q : ℝ))) ^ K * U.card ∧
      ∀ x ∈ U, x ∉ R → ∃ i : Fin K, hits N S (ts i) x := by
  induction K with
  | zero =>
    exact ⟨Fin.elim0, U, Subset.rfl, by simp, fun x hx hn => (hn hx).elim⟩
  | succ K ih =>
    obtain ⟨ts, R, hR, hbound, hcovered⟩ := ih
    obtain ⟨t, ht⟩ := chooseShift hN S R hS (hR.trans hU)
    let A := R.filter (hits N S t)
    let B := R.filter fun x => ¬ hits N S t x
    have hmul : N * R.card ≤ N * (2 * q * A.card) := calc
      _ ≤ (q * S.card) * R.card := Nat.mul_le_mul_right _ hden
      _ = q * (R.card * S.card) := by ring
      _ ≤ q * (2 * N * A.card) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
    have hlarge : R.card ≤ 2 * q * A.card := Nat.le_of_mul_le_mul_left hmul hN
    have hlarge' : (R.card : ℝ) ≤ 2 * (q : ℝ) * A.card := by exact_mod_cast hlarge
    have hsplit : A.card + B.card = R.card :=
      card_filter_add_card_filter_not (s := R) (hits N S t)
    have hsplit' : (A.card : ℝ) + B.card = R.card := by exact_mod_cast hsplit
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hremoved : (R.card : ℝ) / (2 * (q : ℝ)) ≤ A.card :=
      (div_le_iff₀ (by positivity)).2 (by linarith only [hlarge'])
    have hnext : (B.card : ℝ) ≤ (1 - 1 / (2 * (q : ℝ))) * R.card := by
      rw [sub_mul, one_mul, one_div_mul_eq_div]
      linarith only [hsplit', hremoved]
    refine ⟨Fin.cases t ts, B, (filter_subset _ _).trans hR, ?_, ?_⟩
    · calc
        (B.card : ℝ) ≤ (1 - 1 / (2 * (q : ℝ))) * R.card := hnext
        _ ≤ (1 - 1 / (2 * (q : ℝ))) *
            ((1 - 1 / (2 * (q : ℝ))) ^ K * U.card) :=
          mul_le_mul_of_nonneg_left hbound (lossNonneg hq)
        _ = _ := by rw [pow_succ', mul_assoc]
    · intro x hx hxB
      by_cases hxR : x ∈ R
      · have hxHit : hits N S t x := by
          by_contra hn
          exact hxB (mem_filter.mpr ⟨hxR, hn⟩)
        exact ⟨0, by simpa using hxHit⟩
      · obtain ⟨i, hi⟩ := hcovered x hx hxR
        exact ⟨i.succ, by simpa using hi⟩

private theorem eventualGrowth (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, Real.log 4 * (m : ℝ) ^ D < (2 : ℝ) ^ m / 2 := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * Real.log 4) by
    positivity))] with m hm
  have hpow : 0 < (2 : ℝ) ^ m := by positivity
  change (m : ℝ) ^ D / (2 : ℝ) ^ m < 1 / (2 * Real.log 4) at hm
  have h := (div_lt_iff₀ hpow).1 hm
  have h' : (m : ℝ) ^ D * (2 * Real.log 4) < (2 : ℝ) ^ m := by
    calc
      _ < (1 / (2 * Real.log 4) * (2 : ℝ) ^ m) * (2 * Real.log 4) :=
        mul_lt_mul_of_pos_right h (by positivity)
      _ = _ := by field_simp
  linarith only [h']

private theorem lossBound (D m : ℕ)
    (hg : Real.log 4 * (m : ℝ) ^ D < (2 : ℝ) ^ m / 2) :
    (1 - 1 / (2 * ((2 ^ m : ℕ) : ℝ))) ^ (4 ^ m : ℕ) *
      ((4 ^ (m ^ D) : ℕ) : ℝ) < 1 := by
  let q : ℕ := 2 ^ m
  let K : ℕ := 4 ^ m
  let N : ℕ := 4 ^ (m ^ D)
  change (1 - 1 / (2 * (q : ℝ))) ^ K * (N : ℝ) < 1
  have hq : 0 < q := by dsimp [q]; positivity
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hK : (K : ℝ) / (2 * (q : ℝ)) = (2 : ℝ) ^ m / 2 := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (div_eq_iff (by positivity : (2 * (q : ℝ)) ≠ 0)).2
    simp only [K, q, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring
  have hlogN : Real.log (N : ℝ) = Real.log 4 * (m : ℝ) ^ D := by
    simp [N, Real.log_pow, mul_comm]
  calc
    (1 - 1 / (2 * (q : ℝ))) ^ K * (N : ℝ) ≤
        Real.exp (-(1 / (2 * (q : ℝ)))) ^ K * (N : ℝ) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (lossNonneg hq) (Real.one_sub_le_exp_neg _) _) hN.le
    _ = Real.exp (Real.log (N : ℝ) - (K : ℝ) / (2 * (q : ℝ))) := by
      rw [← Real.exp_nat_mul]
      nth_rw 1 [← Real.exp_log hN]
      rw [← Real.exp_add]
      congr 1
      ring
    _ < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp, hlogN, hK]
      exact sub_neg.mpr hg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1.H2 := by
  intro D
  filter_upwards [eventualGrowth D] with m hm
  let N : ℕ := 4 ^ (m ^ D)
  let q : ℕ := 2 ^ m
  let K : ℕ := 4 ^ m
  change ∀ S : Finset ℕ, S ⊆ range N → N ≤ q * S.card →
    ∃ c : ℕ → Fin K, ∃ t : Fin K → ℕ, ∀ x < N, ∃ y ∈ S, x + N = t (c x) + y
  intro S hS hden
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨ts, R, _, hR, hcovered⟩ :=
    chooseShifts hN hq S (range N) hS Subset.rfl hden K
  rw [card_range] at hR
  have hR1 : (R.card : ℝ) < 1 := hR.trans_lt (lossBound D m hm)
  have hR0 : R.card = 0 := by
    have : R.card < 1 := by exact_mod_cast hR1
    omega
  have hRempty : R = ∅ := card_eq_zero.mp hR0
  have hall (x : Fin N) : ∃ i : Fin K, ∃ y ∈ S, x.val + N = ts i + y := by
    exact hcovered x.val (mem_range.mpr x.isLt) (by simp [hRempty])
  choose i y hy he using hall
  refine ⟨fun x => if hx : x < N then i ⟨x, hx⟩ else ⟨0, hK⟩, ts, ?_⟩
  intro x hx
  exact ⟨y ⟨x, hx⟩, hy ⟨x, hx⟩, by simpa [hx] using he ⟨x, hx⟩⟩
