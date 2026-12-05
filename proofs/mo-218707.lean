import OMAStatements.S_mo_218707

namespace OMA.S_mo_218707

open Filter Topology

open Finset

private theorem quotient_bounds {n k : ℕ} (hk : k ∈ properQuotients n) :
    2 ≤ n / (k + 2) ∧ n / (k + 2) < n ∧ n / (k + 2) * (k + 2) = n := by
  have hr := mem_filter.mp hk
  exact ⟨hr.2.2, Nat.div_lt_self (by have := mem_range.mp hr.1; omega) (by omega),
    Nat.div_mul_cancel hr.2.1⟩

private noncomputable def coordinates (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    (p n - 1 - ∑ k ∈ (properQuotients n).attach,
      (↑(n / (k.val + 2)) : ℝ) * coordinates p (n / (k.val + 2)) ^ (k.val + 2)) / n
  else if n = 1 then 1 else 0
termination_by n
decreasing_by exact (quotient_bounds k.property).2.1

private theorem existsUnique_coordinates (p : ℕ → ℝ) : ∃! u, WittCoordinates p u := by
  have h : WittCoordinates p (coordinates p) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [coordinates.eq_def]; norm_num
    · rw [coordinates.eq_def]; norm_num
    · intro n hn
      rw [coordinates.eq_def p n, dif_pos hn]
      rw [sum_attach (properQuotients n)
        (fun k : ℕ => (↑(n / (k + 2)) : ℝ) * coordinates p (n / (k + 2)) ^ (k + 2))]
      field_simp
  refine ⟨coordinates p, h, ?_⟩
  intro v hv
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
      rw [hv.2.2 n hn, h.2.2 n hn]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [ih _ (quotient_bounds hk).2.1]
    · interval_cases n
      · exact hv.1.trans h.1.symm
      · exact hv.2.1.trans h.2.1.symm

private theorem geometric_finset {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s : Finset ℕ) :
    ∑ k ∈ s, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr']
  exact (summable_geometric_of_lt_one hr hr').sum_le_tsum s (fun k _ => pow_nonneg hr k)

private theorem normalized_rec {p u : ℕ → ℝ} (hu : WittCoordinates p u) {n : ℕ}
    (hn : 2 ≤ n) :
    u n = (p n - 1) / n -
      ∑ k ∈ properQuotients n, u (n / (k + 2)) ^ (k + 2) / ((k : ℝ) + 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    u n = (p n - 1 - ∑ k ∈ properQuotients n, (↑(n / (k + 2)) : ℝ) *
        u (n / (k + 2)) ^ (k + 2)) / n := by
          rw [eq_div_iff hn0, mul_comm, hu.2.2 n hn]
    _ = _ := by
      rw [sub_div, sum_div]
      congr 1
      apply sum_congr rfl
      intro k hk
      have hmul := congrArg (fun m : ℕ => (m : ℝ)) (quotient_bounds hk).2.2
      push_cast at hmul
      rw [← hmul]
      have hd : (↑(n / (k + 2)) : ℝ) ≠ 0 := by
        have := (quotient_bounds hk).1
        positivity
      have hk' : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp

private theorem abs_coordinate_bound {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    |u n| ≤ if n = 2 then 1 / 2 else 3 / 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp' := hp n hn
    have hmain : |p n - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos_of_le hp'.2)]
      linarith [hp'.1]
    by_cases hlarge : 6 ≤ n
    · have hpositive : 0 < (n : ℝ) := by positivity
      have hfirst : |(p n - 1) / (n : ℝ)| ≤ 1 / 6 := by
        rw [abs_div, abs_of_pos hpositive]
        apply (div_le_iff₀ hpositive).2
        have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast hlarge
        linarith
      let a : ℕ → ℝ := fun k => if k = 0 then 1 / 8 else (1 / 12) * (1 / 2) ^ k
      have hbound (k : ℕ) (hk : k ∈ properQuotients n) :
          |u (n / (k + 2)) ^ (k + 2) / ((k : ℝ) + 2)| ≤ a k := by
        have hb := quotient_bounds hk
        have huv := ih _ hb.2.1 hb.1
        have huv' : |u (n / (k + 2))| ≤ 1 / 2 := by
          split_ifs at huv <;> linarith
        rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < (k : ℝ) + 2)]
        refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) huv' _) (by positivity)).trans ?_
        by_cases hk0 : k = 0
        · subst k
          norm_num [a]
        · dsimp [a]
          rw [if_neg hk0, pow_add]
          have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).2
          have hcoef : (1 / 2 : ℝ) ^ 2 ≤ 1 / 12 * ((k : ℝ) + 2) := by linarith
          calc
            (1 / 2 : ℝ) ^ k * (1 / 2) ^ 2 ≤
                (1 / 2 : ℝ) ^ k * (1 / 12 * ((k : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hcoef (by positivity)
            _ = _ := by ring
      have ha_sum : ∑ k ∈ properQuotients n, a k ≤ 5 / 24 := by
        have hle : ∑ k ∈ properQuotients n, a k ≤
            ∑ k ∈ insert 0 (properQuotients n), a k :=
          sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (by intro k _ _; dsimp [a]; positivity)
        have hgeom := geometric_finset (r := 1 / 2) (by norm_num) (by norm_num)
          (insert 0 (properQuotients n))
        have hzero : (0 : ℕ) ∈ insert 0 (properQuotients n) := mem_insert_self _ _
        rw [← insert_erase hzero, sum_insert (notMem_erase _ _), pow_zero] at hgeom
        refine hle.trans ?_
        rw [← insert_erase hzero, sum_insert (notMem_erase _ _)]
        have hterm : ∑ k ∈ (insert 0 (properQuotients n)).erase 0, a k =
            (1 / 12 : ℝ) * ∑ k ∈ (insert 0 (properQuotients n)).erase 0, (1 / 2 : ℝ) ^ k := by
          rw [mul_sum]
          exact sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk))
        rw [hterm]
        norm_num [a] at *
        linarith
      rw [if_neg (by omega), normalized_rec hu hn]
      refine (abs_sub _ _).trans ?_
      have htail := (abs_sum_le_sum_abs
          (fun k => u (n / (k + 2)) ^ (k + 2) / ((k : ℝ) + 2)) (properQuotients n)).trans
          (sum_le_sum hbound)
      linarith [ha_sum]
    · interval_cases n
      · have h := normalized_rec hu (n := 2) (by decide)
        have hq : properQuotients 2 = ∅ := by decide
        simp [hq] at h
        rw [if_pos rfl, h, abs_div]
        norm_num
        linarith
      · have h := normalized_rec hu (n := 3) (by decide)
        have hq : properQuotients 3 = ∅ := by decide
        simp [hq] at h
        rw [if_neg (by decide), h, abs_div]
        norm_num
        linarith
      · have h := normalized_rec hu (n := 4) (by decide)
        have hq : properQuotients 4 = {0} := by decide
        simp [hq] at h
        have h₂ := ih 2 (by decide) (by decide)
        simp at h₂
        rw [if_neg (by decide), h]
        norm_num
        have hu2 : u 2 ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (u 2)]
        have hp4 : p 4 ∈ Set.Icc (0 : ℝ) 1 := hp'
        rw [abs_of_nonpos (by linarith [hp4.2, sq_nonneg (u 2)])]
        linarith [hp4.1]
      · have h := normalized_rec hu (n := 5) (by decide)
        have hq : properQuotients 5 = ∅ := by decide
        simp [hq] at h
        rw [if_neg (by decide), h, abs_div]
        norm_num
        linarith
private theorem exceptional_sum_le {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ properQuotients n) (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k ∈ s, n / (k + 2) = 2 → f k ≤ C) :
    ∑ k ∈ s.filter (fun k => n / (k + 2) = 2), f k ≤ C := by
  have hcard : (s.filter (fun k => n / (k + 2) = 2)).card ≤ 1 := by
    rw [card_le_one]
    intro k hk l hl
    obtain ⟨hk, hdk⟩ := mem_filter.mp hk
    obtain ⟨hl, hdl⟩ := mem_filter.mp hl
    have hkn := (quotient_bounds (hs hk)).2.2
    have hln := (quotient_bounds (hs hl)).2.2
    rw [hdk] at hkn
    rw [hdl] at hln
    omega
  calc
    _ ≤ ∑ _k ∈ s.filter (fun k => n / (k + 2) = 2), C := by
      apply sum_le_sum
      intro k hk
      exact hf k (mem_filter.mp hk).1 (mem_filter.mp hk).2
    _ = ((s.filter (fun k => n / (k + 2) = 2)).card : ℝ) * C := by simp
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
    _ = C := one_mul C

private theorem weighted_coordinate_bound {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * |u n| ≤ 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f : ℕ → ℝ := fun k => (↑(n / (k + 2)) : ℝ) * |u (n / (k + 2))| ^ (k + 2)
    have hsum : ∑ k ∈ properQuotients n, f k ≤ 1 / 2 + 12 / 5 := by
      rw [← sum_filter_add_sum_filter_not (properQuotients n)
        (fun k => n / (k + 2) = 2) f]
      apply add_le_add
      · refine exceptional_sum_le (subset_refl _) f (by norm_num) ?_
        intro k hk hd
        have h₂ : |u 2| ≤ 1 / 2 := by simpa using abs_coordinate_bound hu hp (n := 2) (by decide)
        dsimp [f]
        rw [hd]
        push_cast
        calc
          2 * |u 2| ^ (k + 2) ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := by
            gcongr
          _ ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
          _ = 1 / 2 := by norm_num
      · calc
          _ ≤ ∑ k ∈ (properQuotients n).filter (fun k => ¬ n / (k + 2) = 2),
              4 * (3 / 8 : ℝ) ^ (k + 1) := by
            apply sum_le_sum
            intro k hk
            obtain ⟨hk, hd⟩ := mem_filter.mp hk
            have hb := quotient_bounds hk
            have huw := ih _ hb.2.1 hb.1
            have hua := abs_coordinate_bound hu hp hb.1
            rw [if_neg hd] at hua
            dsimp [f]
            rw [pow_succ', ← mul_assoc]
            exact mul_le_mul huw (pow_le_pow_left₀ (abs_nonneg _) hua _) (by positivity) (by norm_num)
          _ = (4 * (3 / 8 : ℝ)) * ∑ k ∈ (properQuotients n).filter
              (fun k => ¬ n / (k + 2) = 2), (3 / 8 : ℝ) ^ k := by
            rw [mul_sum]
            apply sum_congr rfl
            intro k _
            rw [pow_succ]
            ring
          _ ≤ (4 * (3 / 8 : ℝ)) * (1 - 3 / 8)⁻¹ :=
            mul_le_mul_of_nonneg_left (geometric_finset (by norm_num) (by norm_num) _) (by norm_num)
          _ = 12 / 5 := by norm_num
    have hmain : |p n - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos_of_le (hp n hn).2)]
      linarith [(hp n hn).1]
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, hu.2.2 n hn]
    refine (abs_sub _ _).trans ?_
    have habs : |∑ k ∈ properQuotients n, (↑(n / (k + 2)) : ℝ) *
        u (n / (k + 2)) ^ (k + 2)| ≤ ∑ k ∈ properQuotients n, f k := by
      simpa only [f, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] using
        abs_sum_le_sum_abs (fun k => (↑(n / (k + 2)) : ℝ) * u (n / (k + 2)) ^ (k + 2))
          (properQuotients n)
    linarith

private theorem linear_geometric_finset (s : Finset ℕ) :
    ∑ k ∈ s, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k ≤ 6 := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have ha := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hb := (hasSum_geometric_of_norm_lt_one hr).mul_left (2 : ℝ)
  have hs : HasSum (fun k : ℕ => ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) 6 := by
    rw [show (6 : ℝ) = (1 / 2) / (1 - 1 / 2) ^ 2 + 2 * (1 - 1 / 2)⁻¹ by norm_num]
    exact (ha.add hb).congr (fun k => by ring)
  calc
    _ ≤ ∑' k : ℕ, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k :=
      hs.summable.sum_le_tsum s (fun k _ => by positivity)
    _ = 6 := hs.tsum_eq

private theorem coordinate_error {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    |u n + (1 - p n) / n| ≤ 96 / (n : ℝ) ^ 2 := by
  rw [normalized_rec hu hn]
  have heq : (p n - 1) / (n : ℝ) + (1 - p n) / n = 0 := by ring
  rw [sub_add_eq_add_sub, heq, zero_sub, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn0 : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ ∑ k ∈ properQuotients n, (16 / (n : ℝ) ^ 2) * (((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) := by
      apply sum_le_sum
      intro k hk
      have hb := quotient_bounds hk
      let d : ℕ := n / (k + 2)
      have hd : 0 < (d : ℝ) := by
        exact_mod_cast (show 0 < d from lt_of_lt_of_le (by decide : 0 < 2) hb.1)
      have hq : 0 < (k : ℝ) + 2 := by positivity
      have hn' : (d : ℝ) * ((k : ℝ) + 2) = n := by exact_mod_cast hb.2.2
      have h1 := weighted_coordinate_bound hu hp hb.1
      have h2 := abs_coordinate_bound hu hp hb.1
      have h2' : |u d| ≤ 1 / 2 := by
        change |u d| ≤ _ at h2
        split_ifs at h2 <;> linarith
      change |u d ^ (k + 2) / ((k : ℝ) + 2)| ≤ _
      rw [abs_div, abs_of_pos hq, abs_pow]
      rw [← hn']
      calc
        |u d| ^ (k + 2) / ((k : ℝ) + 2) =
            ((d : ℝ) * |u d|) ^ 2 * |u d| ^ k / ((d : ℝ) ^ 2 * ((k : ℝ) + 2)) := by
          rw [pow_add]
          field_simp
        _ ≤ 4 ^ 2 * (1 / 2 : ℝ) ^ k / ((d : ℝ) ^ 2 * ((k : ℝ) + 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
            (pow_le_pow_left₀ (abs_nonneg _) h2' _) (by positivity) (by norm_num)
        _ = _ := by
          field_simp
          <;> ring
    _ = (16 / (n : ℝ) ^ 2) * ∑ k ∈ properQuotients n, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k := by
      rw [mul_sum]
    _ ≤ (16 / (n : ℝ) ^ 2) * 6 :=
      mul_le_mul_of_nonneg_left (linear_geometric_finset _) (by positivity)
    _ = _ := by ring

private theorem odd_geometric_finset (s : Finset ℕ) (hs : ∀ k ∈ s, k % 2 = 1) :
    ∑ k ∈ s, 4 * (3 / 8 : ℝ) ^ (k + 1) ≤ 36 / 55 := by
  have hi : Set.InjOn (fun k : ℕ => k / 2) s := by
    intro x hx y hy he
    have hox := hs x hx
    have hoy := hs y hy
    dsimp at he
    omega
  let t := s.image (fun k : ℕ => k / 2)
  calc
    _ = ∑ j ∈ t, 4 * (3 / 8 : ℝ) ^ (2 * j + 2) := by
      dsimp [t]
      rw [sum_image hi]
      apply sum_congr rfl
      intro k hk
      have ho := hs k hk
      rw [show 2 * (k / 2) + 2 = k + 1 by omega]
    _ = (4 * (3 / 8 : ℝ) ^ 2) * ∑ j ∈ t, ((3 / 8 : ℝ) ^ 2) ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_add, pow_mul]
      ring
    _ ≤ (4 * (3 / 8 : ℝ) ^ 2) * (1 - (3 / 8 : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (geometric_finset (by norm_num) (by norm_num) _) (by norm_num)
    _ = _ := by norm_num

private theorem coordinates_negative {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {n : ℕ} (hn : 2 ≤ n) : u n < 0 := by
  have hp₁ (n : ℕ) (hn : 2 ≤ n) : p n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp n hn).1, (hp n hn).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have h₂ : |u 2| ≤ 1 / 2 := by simpa using abs_coordinate_bound hu hp₁ (n := 2) (by decide)
  have hy : - u 2 ^ 3 ≤ 1 / 8 := by
    calc
      _ ≤ |u 2 ^ 3| := neg_le_abs _
      _ = |u 2| ^ 3 := abs_pow _ _
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h₂ 3
      _ = _ := by norm_num
  suffices hh : (n : ℝ) * u n < 0 from
    neg_of_mul_neg_right hh (Nat.cast_nonneg n)
  rw [hu.2.2 n hn]
  by_cases hlarge : 7 ≤ n
  · have hsmall : p n ≤ (2 / 3 : ℝ) ^ 6 :=
      (hp n hn).2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    let f : ℕ → ℝ := fun k => -((↑(n / (k + 2)) : ℝ) * u (n / (k + 2)) ^ (k + 2))
    let s := (properQuotients n).filter (fun k => k % 2 = 1)
    have hs : s ⊆ properQuotients n := filter_subset _ _
    have hsodd (k) (hk : k ∈ s) : k % 2 = 1 := (mem_filter.mp hk).2
    have hsplit : ∑ k ∈ properQuotients n, f k ≤ ∑ k ∈ s, f k := by
      rw [← sum_filter_add_sum_filter_not (properQuotients n) (fun k => k % 2 = 1) f]
      suffices ∑ k ∈ (properQuotients n).filter (fun k => ¬ k % 2 = 1), f k ≤ 0 by
        linarith
      apply sum_nonpos
      intro k hk
      have he : Even (k + 2) := ⟨k / 2 + 1, by have := (mem_filter.mp hk).2; omega⟩
      dsimp [f]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (he.pow_nonneg _))
    have hodd : ∑ k ∈ s, f k ≤ 1 / 4 + 36 / 55 := by
      rw [← sum_filter_add_sum_filter_not s (fun k => n / (k + 2) = 2) f]
      apply add_le_add
      · refine exceptional_sum_le hs f (by norm_num) ?_
        intro k hk hd
        dsimp [f]
        rw [hd]
        push_cast
        have hk1 : k ≠ 0 := by have := hsodd k hk; omega
        calc
          -(2 * u 2 ^ (k + 2)) ≤ |2 * u 2 ^ (k + 2)| := neg_le_abs _
          _ = 2 * |u 2| ^ (k + 2) := by rw [abs_mul, abs_pow]; norm_num
          _ ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := by gcongr
          _ ≤ 2 * (1 / 2 : ℝ) ^ 3 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
          _ = 1 / 4 := by norm_num
      · refine (sum_le_sum (g := fun k => 4 * (3 / 8 : ℝ) ^ (k + 1)) ?_).trans
          (odd_geometric_finset _ fun k hk => hsodd k (mem_filter.mp hk).1)
        intro k hk
        obtain ⟨hk, hdk⟩ := mem_filter.mp hk
        have hquot := quotient_bounds (hs hk)
        have h₁ := weighted_coordinate_bound hu hp₁ hquot.1
        have h₂' := abs_coordinate_bound hu hp₁ hquot.1
        rw [if_neg hdk] at h₂'
        dsimp [f]
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, pow_succ', ← mul_assoc]
        exact mul_le_mul h₁ (pow_le_pow_left₀ (abs_nonneg _) h₂' _) (by positivity) (by norm_num)
    have hsum : - (∑ k ∈ properQuotients n, (↑(n / (k + 2)) : ℝ) *
        u (n / (k + 2)) ^ (k + 2)) ≤ 1 / 4 + 36 / 55 := by
      rw [← sum_neg_distrib]
      exact hsplit.trans hodd
    norm_num at hsmall
    linarith
  · have hpn := (hp n hn).2
    interval_cases n
    · have hq : properQuotients 2 = ∅ := by decide
      simp [hq]
      norm_num at hpn
      linarith
    · have hq : properQuotients 3 = ∅ := by decide
      simp [hq]
      norm_num at hpn
      linarith
    · have hq : properQuotients 4 = {0} := by decide
      simp [hq]
      norm_num at hpn
      linarith [sq_nonneg (u 2)]
    · have hq : properQuotients 5 = ∅ := by decide
      simp [hq]
      norm_num at hpn
      linarith
    · have hq : properQuotients 6 = {0, 1} := by decide
      norm_num [hq]
      norm_num at hpn
      linarith [sq_nonneg (u 3)]
private theorem re_lt_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) : z.re < 1 := by
  have hr := (Complex.re_le_norm z).trans hz
  by_contra! h
  have hRe : z.re = 1 := le_antisymm hr h
  have hn : ‖z‖ = 1 := le_antisymm hz (by simpa [hRe] using Complex.re_le_norm z)
  have hi := Complex.sq_norm z
  rw [hn, Complex.normSq_apply, hRe] at hi
  have hIm : z.im = 0 := by nlinarith
  apply hz₁
  exact Complex.ext (by simpa using hRe) (by simpa using hIm)

private theorem log_series_closed {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) :
    Tendsto (fun N => ∑ n ∈ range N, z ^ n / (n : ℂ)) atTop
      (𝓝 (-Complex.log (1 - z))) := by
  have hz0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hpow (N : ℕ) : ‖∑ n ∈ range N, z ^ (n + 1)‖ ≤ 2 / ‖1 - z‖ := by
    have hg : (∑ n ∈ range N, z ^ (n + 1)) * (1 - z) = z * (1 - z ^ N) := by
      simp_rw [pow_succ' z, ← mul_sum, mul_assoc, geom_sum_mul_neg]
    apply (le_div_iff₀ (norm_pos_iff.mpr hz0)).2
    rw [← norm_mul, hg, norm_mul]
    have hp : ‖z ^ N‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    calc
      _ ≤ 1 * (‖(1 : ℂ)‖ + ‖z ^ N‖) :=
        mul_le_mul hz (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 2 := by
        rw [norm_one, one_mul]
        linarith only [hp]
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha : Antitone a := by
    unfold a
    intro m n hmn
    apply inv_le_inv₀ (by positivity) (by positivity) |>.mpr
    gcongr
  have ha0 : Tendsto a atTop (𝓝 0) := by
    unfold a
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop
  have hc := ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded ha0 hpow
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  let f : ℕ → ℂ := fun n => z ^ n / (n : ℂ)
  have hf0 : f 0 = 0 := by simp [f]
  have hf : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 l) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [sum_range_succ', hf0, a, f, Complex.real_smul, div_eq_mul_inv, mul_comm] using hl
  have hab := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hf
  have hab' : Tendsto (fun r : ℝ => ∑' n, f n * ((r : ℂ)) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 l) := by
    exact Filter.tendsto_map'_iff.mp hab
  have hq : Tendsto (fun r : ℝ => 1 - z * (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 - z)) := by
    simpa using (show Continuous (fun r : ℝ => (1 : ℂ) - z * (r : ℂ)) by fun_prop)
      |>.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hslit : 1 - z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    simpa using sub_pos.mpr (re_lt_one hz hz₁)
  have hlim : Tendsto (fun r : ℝ => -Complex.log (1 - z * (r : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝 (-Complex.log (1 - z))) :=
    ((continuousAt_clog hslit).tendsto.comp hq).neg
  have hh : (fun r : ℝ => ∑' n, f n * ((r : ℂ)) ^ n) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun r : ℝ => -Complex.log (1 - z * (r : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
    have hlt : ‖z * (r : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h := abs_lt.mpr hr
      nlinarith [norm_nonneg z, abs_nonneg r, mul_le_mul_of_nonneg_right hz (abs_nonneg r)]
    rw [← (Complex.hasSum_taylorSeries_neg_log hlt).tsum_eq]
    apply tsum_congr
    intro n
    dsimp [f]
    rw [mul_pow]
    ring
  exact (tendsto_nhds_unique (hab'.congr' hh) hlim) ▸ hf
private def degree (v : ℕ × ℕ) : ℕ := (v.1 + 2) * (v.2 + 2)

private theorem mem_proper_of_degree {n : ℕ} (v : ℕ × ℕ) (hv : degree v = n) :
    v.2 ∈ properQuotients n := by
  have hdiv : n / (v.2 + 2) = v.1 + 2 := by
    rw [← hv, degree, Nat.mul_div_cancel _ (by omega : 0 < v.2 + 2)]
  have hle : v.2 + 2 ≤ n := by
    rw [← hv, degree]
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨?_, ?_⟩⟩
  · exact ⟨v.1 + 2, by rw [← hv, degree, Nat.mul_comm]⟩
  · omega

private def quotientFiber (n : ℕ) :
    {v : ℕ × ℕ // degree v = n} ≃ {k // k ∈ properQuotients n} where
  toFun v := ⟨v.val.2, mem_proper_of_degree v.val v.property⟩
  invFun k := ⟨(n / (k.val + 2) - 2, k.val), by
    unfold degree
    dsimp
    rw [Nat.sub_add_cancel (quotient_bounds k.property).1]
    exact (quotient_bounds k.property).2.2⟩
  left_inv v := by
    rcases v with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    apply Prod.ext
    · change n / (b + 2) - 2 = a
      rw [← hab, degree, Nat.mul_div_cancel _ (by omega : 0 < b + 2)]
      omega
    · rfl
  right_inv _ := rfl

private noncomputable def logPower (u : ℕ → ℝ) (z : ℂ) (v : ℕ × ℕ) : ℂ :=
  ((u (v.1 + 2) : ℂ) * z ^ (v.1 + 2)) ^ (v.2 + 2) / ((v.2 : ℂ) + 2)

private noncomputable def logTailAt (u : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ properQuotients n, ((u (n / (k + 2)) : ℂ) ^ (k + 2) / ((k : ℂ) + 2)) * z ^ n

private theorem logPower_fiber (u : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (∑' v : {v : ℕ × ℕ // degree v = n}, logPower u z v) = logTailAt u z n := by
  rw [← (quotientFiber n).symm.tsum_eq (fun v => logPower u z v), tsum_fintype]
  unfold logTailAt
  conv_rhs => rw [← sum_coe_sort]
  apply sum_congr rfl
  intro k _
  have hk := quotient_bounds k.property
  change ((u (n / (k.val + 2) - 2 + 2) : ℂ) * z ^ (n / (k.val + 2) - 2 + 2)) ^
    (k.val + 2) / ((k.val : ℂ) + 2) =
    ((u (n / (k.val + 2)) : ℂ) ^ (k.val + 2) / ((k.val : ℂ) + 2)) * z ^ n
  rw [Nat.sub_add_cancel hk.1, mul_pow, ← pow_mul, hk.2.2]
  ring

private theorem abs_le_half {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    |u n| ≤ 1 / 2 := by
  have h := abs_coordinate_bound hu hp hn
  split_ifs at h <;> linarith

private theorem norm_witt_argument (u : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(u n : ℂ) * z ^ n‖ ≤ |u n| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private theorem summable_logPower {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (logPower u z) := by
  have hbase := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have ha : Summable (fun n : ℕ => 16 / ((n : ℝ) + 2) ^ 2) := by
    simpa [Nat.cast_add, div_eq_mul_inv] using
      (((summable_nat_add_iff 2).mpr hbase).mul_left (16 : ℝ))
  have hb : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
  refine (ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded ?_
  rintro ⟨i, j⟩
  have hn : 2 ≤ i + 2 := by omega
  have harg := norm_witt_argument u (i + 2) hz
  have hhalf := harg.trans (abs_le_half hu hp hn)
  have h4 : ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ ≤ 4 / ((i : ℝ) + 2) := by
    refine harg.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    simpa [Nat.cast_add, mul_comm] using weighted_coordinate_bound hu hp hn
  have hd : 1 ≤ ‖((j : ℂ) + 2)‖ := by
    have hc : ((j : ℂ) + 2) = ((j : ℝ) + 2 : ℝ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  change ‖((u (i + 2) : ℂ) * z ^ (i + 2)) ^ (j + 2) / ((j : ℂ) + 2)‖ ≤
    (16 / ((i : ℝ) + 2) ^ 2) * (1 / 2 : ℝ) ^ j
  rw [norm_div, norm_pow, pow_add]
  calc
    _ ≤ ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ ^ j * ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ ^ 2 :=
      div_le_self (by positivity) hd
    _ ≤ (1 / 2 : ℝ) ^ j * (4 / ((i : ℝ) + 2)) ^ 2 := by
      gcongr
    _ = _ := by
      rw [div_pow (4 : ℝ) ((i : ℝ) + 2) 2, show (4 : ℝ) ^ 2 = 16 by norm_num]
      exact mul_comm _ _

private theorem logTail_sums {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (logTailAt u z) (∑' i : ℕ, ∑' j : ℕ, logPower u z (i, j)) := by
  have h := summable_logPower hu hp hz
  rw [← h.tsum_prod]
  exact (h.hasSum.tsum_fiberwise degree).congr_fun (fun n => (logPower_fiber u z n).symm)
private theorem after_two {f : ℕ → ℂ} {a : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 a)) :
    Tendsto (fun N => ∑ n ∈ range N, f (n + 2)) atTop (𝓝 (a - f 0 - f 1)) := by
  have h' := ((tendsto_add_atTop_iff_nat 2).mpr h).sub_const (f 0 + f 1)
  convert h' using 1
  · funext N
    rw [add_comm N 2, sum_range_add]
    norm_num [Finset.sum_range_succ]
    ring
  · congr 1
    ring

private noncomputable def ghostTerm (p : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (p n : ℂ) * z ^ n / (n : ℂ)

private theorem ghostTerm_summable {p : ℕ → ℝ} (h1 : p 1 = 1)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable (ghostTerm p z) := by
  apply (summable_nat_add_iff 1).mp
  refine (summable_geometric_of_lt_one (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)).of_norm_bounded ?_
  intro n
  have hp' : p (n + 1) ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ n) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [h1]
    · simpa using hp (n + 1) (by omega)
  have hnorm : 1 ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
    norm_cast
    omega
  have hpow : ‖z ^ (n + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  unfold ghostTerm
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp'.1]
  calc
    _ ≤ p (n + 1) * ‖z ^ (n + 1)‖ := div_le_self (mul_nonneg hp'.1 (norm_nonneg _)) hnorm
    _ ≤ p (n + 1) := mul_le_of_le_one_right hp'.1 hpow
    _ ≤ _ := hp'.2

private theorem logPower_row (u : ℕ → ℝ) (z : ℂ) (i : ℕ)
    (hv : ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ < 1) :
    Complex.log (1 - (u (i + 2) : ℂ) * z ^ (i + 2)) =
      -((u (i + 2) : ℂ) * z ^ (i + 2)) - ∑' j : ℕ, logPower u z (i, j) := by
  let w := (u (i + 2) : ℂ) * z ^ (i + 2)
  have h := Complex.hasSum_taylorSeries_neg_log (z := w) hv
  have hs := after_two h.tendsto_sum_nat
  have ht : Tendsto (fun N => ∑ j ∈ range N, logPower u z (i, j)) atTop
      (𝓝 (-Complex.log (1 - w) - w)) := by
    simpa [logPower, w, Nat.cast_add] using hs
  have hs' : Summable fun j : ℕ => logPower u z (i, j) := by
    simpa [logPower, w, Nat.cast_add] using (summable_nat_add_iff 2).mpr h.summable
  have he := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat ht
  change Complex.log (1 - w) = -w - ∑' j : ℕ, logPower u z (i, j)
  rw [he]
  ring

private theorem log_coefficient_add {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (z : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (u n : ℂ) * z ^ n + z ^ n / (n : ℂ) + logTailAt u z n = ghostTerm p z n := by
  have h : (u n : ℂ) = ((p n : ℂ) - 1) / (n : ℂ) -
        ∑ k ∈ properQuotients n, (u (n / (k + 2)) : ℂ) ^ (k + 2) / ((k : ℂ) + 2) := by
    exact_mod_cast normalized_rec hu hn
  rw [logTailAt, ← sum_mul, ghostTerm, h]
  ring

private theorem witt_on_disk {p u : ℕ → ℝ} (hu : WittCoordinates p u) (h1 : p 1 = 1)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) :
    Tendsto (wittPartial u z) atTop (𝓝 (Complex.exp (-(∑' n, ghostTerm p z n)))) := by
  have hp₁ (n : ℕ) (hn : 2 ≤ n) : p n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp n hn).1, (hp n hn).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  let R (i : ℕ) := ∑' j : ℕ, logPower u z (i, j)
  let G := ∑' n : ℕ, ghostTerm p z n
  have hR : Tendsto (fun N => ∑ i ∈ range N, R i) atTop (𝓝 (∑' i, R i)) :=
    (summable_logPower hu hp₁ hz).prod.hasSum.tendsto_sum_nat
  have hT : Tendsto (fun N => ∑ i ∈ range N, logTailAt u z (i + 2)) atTop (𝓝 (∑' i, R i)) := by
    have h₀ : properQuotients 0 = ∅ := by decide
    have h₁ : properQuotients 1 = ∅ := by decide
    simpa [logTailAt, h₀, h₁] using after_two (logTail_sums hu hp₁ hz).tendsto_sum_nat
  have hG : Tendsto (fun N => ∑ i ∈ range N, ghostTerm p z (i + 2)) atTop (𝓝 (G - z)) := by
    simpa [ghostTerm, h1, G] using after_two (ghostTerm_summable h1 hp hz).hasSum.tendsto_sum_nat
  have hH : Tendsto (fun N => ∑ i ∈ range N, z ^ (i + 2) / ((i + 2 : ℕ) : ℂ)) atTop
      (𝓝 (-Complex.log (1 - z) - z)) := by
    simpa using after_two (log_series_closed hz hz₁)
  have harg (i : ℕ) : ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ < 1 :=
    ((norm_witt_argument u (i + 2) hz).trans (abs_le_half hu hp₁ (by omega))).trans_lt
      (by norm_num)
  have hL : Tendsto (fun N => ∑ i ∈ range N, Complex.log (wittFactor u z (i + 1))) atTop
      (𝓝 (-Complex.log (1 - z) - G)) := by
    have hmain := ((hH.sub hG).add hT).sub hR
    convert hmain using 1
    · funext N
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change Complex.log (1 - (u (i + 2) : ℂ) * z ^ (i + 2)) = _
      rw [logPower_row u z i (harg i)]
      have hbal := log_coefficient_add hu z (n := i + 2) (by omega)
      dsimp [R]
      linear_combination -hbal
    · congr 1
      ring
  have hz0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hfac (i : ℕ) : wittFactor u z (i + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    simpa [← he] using harg i
  have hprod : Tendsto (fun N => ∏ i ∈ range N, wittFactor u z (i + 1)) atTop
      (𝓝 (Complex.exp (-Complex.log (1 - z) - G))) := by
    refine (Complex.continuous_exp.tendsto _ |>.comp hL).congr ?_
    intro N
    change Complex.exp (∑ i ∈ range N, Complex.log (wittFactor u z (i + 1))) = _
    rw [Complex.exp_sum]
    exact prod_congr rfl fun i _ => Complex.exp_log (hfac i)
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert hprod.const_mul (1 - z) using 1
  · funext N
    simp [wittPartial, prod_range_succ', wittFactor, hu.2.1, mul_comm]
  · congr 1
    change Complex.exp (-G) = (1 - z) * Complex.exp (-Complex.log (1 - z) + (-G))
    rw [Complex.exp_add, Complex.exp_neg (Complex.log (1 - z)), Complex.exp_log hz0, ← mul_assoc,
      mul_inv_cancel₀ hz0, one_mul]
private theorem witt_eventually_zero {u : ℕ → ℝ} {z : ℂ}
    (h : ∃ i : ℕ, wittFactor u z i = 0) : Tendsto (wittPartial u z) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with N hN
  exact (prod_eq_zero (mem_range.mpr hN) hi).symm

private theorem large_coordinate_lower {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {n : ℕ} (hn : 384 ≤ n) : 1 / (2 * (n : ℝ)) ≤ |u n| := by
  have hp₁ (n : ℕ) (hn : 2 ≤ n) : p n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp n hn).1, (hp n hn).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hpn := (hp n (by omega)).2.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 4 ≤ n - 1 by omega))
  have hquarter : p n ≤ 1 / 4 := hpn.trans (by norm_num)
  have hnR : (384 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hErr : 96 / (n : ℝ) ^ 2 ≤ (1 / 4) / n := by
    apply (div_le_div_iff₀ (by positivity) hn0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) hn0.le]
  have h := (abs_le.mp ((coordinate_error hu hp₁ (show 2 ≤ n by omega)).trans hErr)).2
  have hP : (3 / 4 : ℝ) / n ≤ (1 - p n) / n := by
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hidentity : (3 / 4 : ℝ) / n = (1 / 4) / n + 1 / (2 * (n : ℝ)) := by
    rw [div_mul_eq_div_div]
    ring
  linarith [neg_le_abs (u n)]

private theorem eventually_wittFactor_norm {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {z : ℂ} (hz : 1 < ‖z‖) : ∀ᶠ i in atTop, 2 ≤ ‖wittFactor u z i‖ := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) / ‖z‖ ^ n) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hz).const_mul 2
  have hva : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) / ‖z‖ ^ n < 1 / 3 :=
    ht.eventually_lt_const (by norm_num)
  have hvb : ∀ᶠ n : ℕ in atTop, 384 ≤ n := eventually_ge_atTop _
  have hh : ∀ᶠ n : ℕ in atTop, 3 ≤ ‖(u n : ℂ) * z ^ n‖ := by
    filter_upwards [hva, hvb] with n hn hnlarge
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hz0 : 0 < ‖z‖ := by linarith
    have hh := (div_lt_iff₀ (pow_pos hz0 _)).1 hn
    have hh' : 3 ≤ 1 / (2 * (n : ℝ)) * ‖z‖ ^ n := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact hh'.trans (mul_le_mul_of_nonneg_right (large_coordinate_lower hu hp hnlarge) (by positivity))
  have ht' : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    exact tendsto_add_atTop_nat 1
  filter_upwards [ht'.eventually hh] with i hi
  let w := (u (i + 1) : ℂ) * z ^ (i + 1)
  have hg : ‖w‖ ≤ ‖1 - w‖ + 1 := by
    have he := norm_sub_le (1 : ℂ) (1 - w)
    simpa [add_comm] using he
  change 3 ≤ ‖w‖ at hi
  change 2 ≤ ‖1 - w‖
  linarith

private theorem product_norm_to_top (f : ℕ → ℂ) (h0 : ∀ i, f i ≠ 0)
    (h : ∀ᶠ i in atTop, 2 ≤ ‖f i‖) :
    Tendsto (fun N => ‖∏ i ∈ range N, f i‖) atTop atTop := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  let c := ‖∏ i ∈ range K, f i‖
  have hc : 0 < c := by
    apply norm_pos_iff.mpr
    exact prod_ne_zero_iff.mpr (fun i _ => h0 i)
  have lower (n : ℕ) : c * (2 : ℝ) ^ n ≤ ‖∏ i ∈ range (K + n), f i‖ := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      have hnext := hK (K + n) (by omega)
      change c * (2 : ℝ) ^ (n + 1) ≤ ‖∏ i ∈ range (K + n + 1), f i‖
      rw [prod_range_succ, norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hnext (by norm_num) (norm_nonneg _)
  apply (tendsto_add_atTop_iff_nat K).mp
  apply tendsto_atTop_mono (f := fun n => c * (2 : ℝ) ^ n)
    (fun n => by simpa [Nat.add_comm n K] using lower n)
  exact Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private theorem finite_limit_excludes_top {v : ℕ → ℂ} {a : ℂ}
    (h : Tendsto v atTop (𝓝 a)) (ht : Tendsto (fun n => ‖v n‖) atTop atTop) : False := by
  have he := h.norm.eventually_lt_const (show ‖a‖ < ‖a‖ + 1 by linarith)
  have hg := ht.eventually_ge_atTop (‖a‖ + 1)
  have he' : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [he, hg] with n hn hm using (not_lt_of_ge hm hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he'
  exact hN N le_rfl

private theorem wittFactor_ne_zero_pos_real {u : ℕ → ℝ} (h1 : u 1 = 1)
    (hn : ∀ n : ℕ, 2 ≤ n → u n < 0) {x : ℝ} (hx : 1 < x) (i : ℕ) :
    wittFactor u x i ≠ 0 := by
  rcases i.eq_zero_or_pos with rfl | hi
  · simp [wittFactor, h1, sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hx) : (1 : ℂ) ≠ x)]
  · have hprod : u (i + 1) * x ^ (i + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hn _ (by omega)).le (by positivity)
    have hne : (1 : ℝ) ≠ u (i + 1) * x ^ (i + 1) := by linarith
    exact sub_ne_zero.mpr (by exact_mod_cast hne)

private theorem classify_witt {p u : ℕ → ℝ} {f : ℂ → ℂ} (hu : WittCoordinates p u)
    (h1 : p 1 = 1)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    (hf : ∀ z, ‖z‖ ≤ 1 → f z = Complex.exp (-(∑' n, ghostTerm p z n)))
    (hzeros : ∀ z, f z = 0 → ∃ x : ℝ, 1 < x ∧ z = x) : OrdinaryConvergence u f := by
  have hneg : ∀ n : ℕ, 2 ≤ n → u n < 0 := fun _ h => coordinates_negative hu hp h
  refine ⟨hneg, ?_⟩
  intro z
  have hout (h : 1 < ‖z‖) (h0 : ∀ i, wittFactor u z i ≠ 0) :
      Tendsto (fun N => ‖wittPartial u z N‖) atTop atTop :=
    product_norm_to_top _ h0 (eventually_wittFactor_norm hu hp h)
  refine ⟨⟨?_, ?_⟩, ⟨?_, witt_eventually_zero⟩, hout⟩
  · intro ht
    have hfac0 : ∀ i, wittFactor u z i ≠ 0 := by
      intro i hi
      have hz := tendsto_nhds_unique ht (witt_eventually_zero ⟨i, hi⟩)
      obtain ⟨x, hx, rfl⟩ := hzeros z hz
      exact wittFactor_ne_zero_pos_real hu.2.1 hneg hx i hi
    refine ⟨not_lt.mp (fun h => finite_limit_excludes_top ht (hout h hfac0)), ?_⟩
    intro he
    exact hfac0 0 (by simp [wittFactor, he, hu.2.1])
  · rintro ⟨hz, hz1⟩
    rw [hf z hz]
    exact witt_on_disk hu h1 hp hz hz1
  · intro ht
    by_contra! hfac
    by_cases hz : 1 < ‖z‖
    · exact finite_limit_excludes_top ht (hout hz hfac)
    have hz1 : z ≠ 1 := fun he => hfac 0 (by simp [wittFactor, he, hu.2.1])
    have hh := witt_on_disk hu h1 hp (not_lt.mp hz) hz1
    exact Complex.exp_ne_zero _ (tendsto_nhds_unique hh ht)
private theorem squareScale_pos : 0 < squareScale := by
  unfold squareScale
  positivity

private theorem reciprocalSquare_pos (j : ℕ) : 0 < reciprocalSquare j := by
  unfold reciprocalSquare
  exact inv_pos.mpr (mul_pos squareScale_pos (by positivity))

private theorem reciprocalSquare_le (j : ℕ) : reciprocalSquare j ≤ 2 / 3 := by
  have hscale : (3 / 2 : ℝ) ≤ squareScale := by
    unfold squareScale
    have h := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
      (show 0 ≤ Real.pi + 3 by positivity)
    nlinarith
  have hj : 1 ≤ ((j : ℝ) + 1) ^ 2 := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [sq_nonneg (j : ℝ)]
  rw [reciprocalSquare, ← one_div]
  apply (div_le_iff₀ (mul_pos squareScale_pos (by positivity))).mpr
  have hmul := mul_le_mul hscale hj (by norm_num : (0 : ℝ) ≤ 1) squareScale_pos.le
  nlinarith

private theorem reciprocalSquare_sum : HasSum reciprocalSquare 1 := by
  have hb : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) squareScale := by
    have h := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (g := squareScale) 1).2 (by simpa [squareScale] using hasSum_zeta_two)
    simpa [Nat.cast_add] using h
  have hmul : HasSum (fun j : ℕ => squareScale⁻¹ * (1 / ((j : ℝ) + 1) ^ 2)) 1 := by
    simpa only [inv_mul_cancel₀ squareScale_pos.ne'] using hb.mul_left squareScale⁻¹
  apply hmul.congr_fun
  intro j
  unfold reciprocalSquare
  rw [mul_inv_rev, div_eq_mul_inv, one_mul, mul_comm]

private theorem reciprocalSquare_power_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    reciprocalSquare j ^ n ≤ reciprocalSquare j * (2 / 3 : ℝ) ^ (n - 1) := by
  calc
    _ = reciprocalSquare j * reciprocalSquare j ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (reciprocalSquare_pos j).le (reciprocalSquare_le j) _) (reciprocalSquare_pos j).le

private theorem reciprocalSquare_power_sum {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun j : ℕ => reciprocalSquare j ^ n) :=
  (reciprocalSquare_sum.summable.mul_right ((2 / 3 : ℝ) ^ (n - 1))).of_norm_bounded
    (fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (reciprocalSquare_pos j).le _)]
      exact reciprocalSquare_power_le hn j)

private theorem squaresGhost_one : squaresGhost 1 = 1 := by
  simpa [squaresGhost] using reciprocalSquare_sum.tsum_eq

private theorem squaresGhost_bounds (n : ℕ) (hn : 2 ≤ n) :
    squaresGhost n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)) := by
  refine ⟨tsum_nonneg (fun j => pow_nonneg (reciprocalSquare_pos j).le _), ?_⟩
  unfold squaresGhost
  have h := (reciprocalSquare_power_sum (by omega : 1 ≤ n)).tsum_le_tsum
    (reciprocalSquare_power_le (by omega))
    (reciprocalSquare_sum.summable.mul_right ((2 / 3 : ℝ) ^ (n - 1)))
  simpa [tsum_mul_right, reciprocalSquare_sum.tsum_eq] using h

set_option maxHeartbeats 800000 in
private theorem sine_ghost {z : ℂ} (hz : ‖z‖ ≤ 1) :
    sineValue z = Complex.exp (-(∑' n, ghostTerm squaresGhost z n)) := by
  let a (j : ℕ) := (reciprocalSquare j : ℂ) * z
  let B (v : ℕ × ℕ) := a v.1 ^ (v.2 + 1) / ((v.2 + 1 : ℕ) : ℂ)
  have ha (j : ℕ) : ‖a j‖ ≤ reciprocalSquare j := by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (reciprocalSquare_pos j)]
    exact mul_le_of_le_one_right (reciprocalSquare_pos j).le hz
  have hbpos (n : ℕ) : 1 ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by norm_cast; omega
  have hb : Summable B := by
    have hg := summable_geometric_of_lt_one (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)
    refine (reciprocalSquare_sum.summable.mul_of_nonneg hg
      (fun j => (reciprocalSquare_pos j).le) (fun _ => by positivity)).of_norm_bounded ?_
    rintro ⟨j, n⟩
    change ‖a j ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ ≤ reciprocalSquare j * (2 / 3 : ℝ) ^ n
    rw [norm_div, norm_pow]
    calc
      _ ≤ ‖a j‖ ^ (n + 1) := div_le_self (by positivity) (hbpos n)
      _ ≤ reciprocalSquare j ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) (ha j) _
      _ ≤ _ := by simpa using reciprocalSquare_power_le (n := n + 1) (by omega) j
  have harg (j : ℕ) : ‖a j‖ < 1 :=
    ((ha j).trans (reciprocalSquare_le j)).trans_lt (by norm_num)
  have hr (j : ℕ) : (∑' n : ℕ, B (j, n)) = -Complex.log (1 - a j) := by
    simpa [B, Nat.cast_add] using (Complex.hasSum_taylorSeries_neg_log' (harg j)).tsum_eq
  have hc (n : ℕ) : (∑' j : ℕ, B (j, n)) = ghostTerm squaresGhost z (n + 1) := by
    calc
      _ = ∑' j : ℕ, ((reciprocalSquare j ^ (n + 1) : ℝ) : ℂ) *
          (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
        apply tsum_congr
        intro j
        simp only [B, a, mul_pow, Complex.ofReal_pow]
        ring
      _ = _ := by rw [tsum_mul_right, ← Complex.ofReal_tsum, ghostTerm, squaresGhost, mul_div_assoc]
  have hs : (∑' n : ℕ, ghostTerm squaresGhost z (n + 1)) = ∑' n : ℕ, ghostTerm squaresGhost z n := by
    simpa [ghostTerm] using (ghostTerm_summable squaresGhost_one squaresGhost_bounds hz).sum_add_tsum_nat_add 1
  have hlog_eq : (∑' j : ℕ, -Complex.log (1 - a j)) = ∑' n : ℕ, ghostTerm squaresGhost z n := by
    calc
      _ = ∑' j : ℕ, ∑' n : ℕ, B (j, n) := tsum_congr (fun j => (hr j).symm)
      _ = ∑' n : ℕ, ∑' j : ℕ, B (j, n) :=
        (Summable.tsum_comm (f := fun j n => B (j, n)) hb).symm
      _ = ∑' n : ℕ, ghostTerm squaresGhost z (n + 1) := tsum_congr hc
      _ = _ := hs
  have hlog_summable : Summable (fun j : ℕ => Complex.log (1 - a j)) := by
    exact ((hb.prod.congr hr).neg.congr fun j => neg_neg _)
  have hfac (j : ℕ) : 1 - a j ≠ 0 := by
    intro he
    have he' : a j = 1 := (sub_eq_zero.mp he).symm
    simpa [he'] using harg j
  rw [tsum_neg] at hlog_eq
  calc
    sineValue z = Complex.exp (∑' j : ℕ, Complex.log (1 - a j)) :=
      (Complex.cexp_tsum_eq_tprod hfac hlog_summable).symm
    _ = _ := congrArg Complex.exp (neg_eq_iff_eq_neg.mp hlog_eq)

private theorem sine_zero_positive (z : ℂ) (hz : sineValue z = 0) :
    ∃ x : ℝ, 1 < x ∧ z = x := by
  have hs : Summable (fun j : ℕ => -((reciprocalSquare j : ℂ) * z)) :=
    ((Complex.summable_ofReal.mpr reciprocalSquare_sum.summable).mul_right z).neg
  have hlog : Summable (fun j : ℕ => Complex.log (1 - (reciprocalSquare j : ℂ) * z)) := by
    simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hs
  have hzero : ∃ j : ℕ, 1 - (reciprocalSquare j : ℂ) * z = 0 := by
    by_contra! h
    unfold sineValue at hz
    rw [← Complex.cexp_tsum_eq_tprod h hlog] at hz
    exact Complex.exp_ne_zero _ hz
  obtain ⟨j, hj⟩ := hzero
  refine ⟨(reciprocalSquare j)⁻¹, ?_, ?_⟩
  · exact (one_lt_inv₀ (reciprocalSquare_pos j)).mpr ((reciprocalSquare_le j).trans_lt (by norm_num))
  · push_cast
    apply mul_left_cancel₀ (show (reciprocalSquare j : ℂ) ≠ 0 by exact_mod_cast (reciprocalSquare_pos j).ne')
    rw [mul_inv_cancel₀ (by exact_mod_cast (reciprocalSquare_pos j).ne')]
    exact (sub_eq_zero.mp hj).symm

private theorem expGhost_bounds (n : ℕ) (hn : 2 ≤ n) :
    expGhost n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)) := by
  simp [expGhost, show n ≠ 1 by omega, pow_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ))]

private theorem exp_ghost (z : ℂ) :
    Complex.exp (-z) = Complex.exp (-(∑' n, ghostTerm expGhost z n)) := by
  rw [tsum_eq_single 1]
  · simp [expGhost, ghostTerm]
  · intro n hn
    simp [expGhost, ghostTerm, hn]

theorem solution :
    (∃! u : ℕ → ℝ, WittCoordinates squaresGhost u) ∧
    (∀ u, WittCoordinates squaresGhost u → OrdinaryConvergence u sineValue) ∧
    (∃! u : ℕ → ℝ, WittCoordinates expGhost u) ∧
    (∀ u, WittCoordinates expGhost u → OrdinaryConvergence u (fun z => Complex.exp (-z))) := by
  refine ⟨existsUnique_coordinates _, ?_, existsUnique_coordinates _, ?_⟩
  · intro u hu
    exact classify_witt hu squaresGhost_one squaresGhost_bounds (fun _ => sine_ghost) sine_zero_positive
  · intro u hu
    exact classify_witt hu (by simp [expGhost]) expGhost_bounds
      (fun z _ => exp_ghost z) (fun z hz => (Complex.exp_ne_zero _ hz).elim)

end OMA.S_mo_218707

theorem OMA.solution : type_of% @OMA.S_mo_218707.main := by
  exact OMA.S_mo_218707.solution
