import OMAStatements.S_mo_115558

open OMA.S_mo_115558

private lemma length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: t => by
    have ih := length_filter_add_not p t
    cases h : p a <;> simp [h] <;> omega

private lemma exists_three_same_fiber :
    ∀ (k : ℕ) (S : List ℕ) (f : ℕ → Fin k),
      S.Nodup → 2 * k < S.length →
      ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ f x = f y ∧ f y = f z
  | 0, S, f, _, hlen => by
      cases S with
      | nil => simp at hlen
      | cons a _ => exact (f a).elim0
  | k + 1, S, f, hnodup, hlen => by
      let S_last := S.filter (fun n => decide (f n = Fin.last k))
      let S_rest := S.filter (fun n => !decide (f n = Fin.last k))
      have hpart : S_last.length + S_rest.length = S.length :=
        length_filter_add_not (fun n => decide (f n = Fin.last k)) S
      by_cases h3 : 3 ≤ S_last.length
      · match hS : S_last with
        | [] => simp at h3
        | [_] => simp at h3
        | [_, _] => simp at h3
        | x :: y :: z :: rest =>
          have hnd : S_last.Nodup := hnodup.filter _
          rw [hS] at hnd
          rw [List.nodup_cons] at hnd
          rcases hnd with ⟨hx_not, hnd2⟩
          rw [List.nodup_cons] at hnd2
          rcases hnd2 with ⟨hy_not, _⟩
          have hx_mem : x ∈ S_last := by rw [hS]; simp
          have hy_mem : y ∈ S_last := by rw [hS]; simp
          have hz_mem : z ∈ S_last := by rw [hS]; simp
          have hxS : x ∈ S := (List.mem_filter.mp hx_mem).1
          have hyS : y ∈ S := (List.mem_filter.mp hy_mem).1
          have hzS : z ∈ S := (List.mem_filter.mp hz_mem).1
          have hfx : f x = Fin.last k := by simpa using (List.mem_filter.mp hx_mem).2
          have hfy : f y = Fin.last k := by simpa using (List.mem_filter.mp hy_mem).2
          have hfz : f z = Fin.last k := by simpa using (List.mem_filter.mp hz_mem).2
          have hxy : x ≠ y := fun h => hx_not (by simp [h])
          have hxz : x ≠ z := fun h => hx_not (by simp [h])
          have hyz : y ≠ z := fun h => hy_not (by simp [h])
          exact ⟨x, y, z, hxS, hyS, hzS, hxy, hyz, hxz, hfx.trans hfy.symm, hfy.trans hfz.symm⟩
      · have hrest_len : 2 * k < S_rest.length := by omega
        have hk_pos : 0 < k := by
          cases hR : S_rest with
          | nil => simp [hR] at hrest_len
          | cons a _ =>
            have ha_mem : a ∈ S_rest := by rw [hR]; simp
            have hne : f a ≠ Fin.last k := by simpa using (List.mem_filter.mp ha_mem).2
            have hlt : (f a).val < k := by
              have h1 := (f a).isLt
              have h2 : (f a).val ≠ k := fun h => hne (Fin.ext h)
              omega
            omega
        let f' : ℕ → Fin k := fun n =>
          if h : (f n).val < k then ⟨(f n).val, h⟩ else ⟨0, hk_pos⟩
        have hrest_nd : S_rest.Nodup := hnodup.filter _
        rcases exists_three_same_fiber k S_rest f' hrest_nd hrest_len with
          ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, hfxy, hfyz⟩
        have hlt_of_mem : ∀ n ∈ S_rest, (f n).val < k := by
          intro n hn
          have hne : f n ≠ Fin.last k := by simpa using (List.mem_filter.mp hn).2
          have h1 := (f n).isLt
          have h2 : (f n).val ≠ k := fun h => hne (Fin.ext h)
          omega
        have hx_lt := hlt_of_mem x hx
        have hy_lt := hlt_of_mem y hy
        have hz_lt := hlt_of_mem z hz
        have hfx_eq_fy : f x = f y := by
          apply Fin.ext
          have := congrArg Fin.val hfxy
          simpa [f', hx_lt, hy_lt] using this
        have hfy_eq_fz : f y = f z := by
          apply Fin.ext
          have := congrArg Fin.val hfyz
          simpa [f', hy_lt, hz_lt] using this
        exact ⟨x, y, z, (List.mem_filter.mp hx).1, (List.mem_filter.mp hy).1,
          (List.mem_filter.mp hz).1, hxy, hyz, hxz, hfx_eq_fy, hfy_eq_fz⟩

private lemma slope_eq_of_two_points {c m q u v : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ v)
    (hequ : c / (c + u) = m * u + q)
    (heqv : c / (c + v) = m * v + q) :
    m = (-c) / ((c + u) * (c + v)) := by
  have hcu : 0 < c + u := add_pos_of_pos_of_nonneg hc hu
  have hcv : 0 < c + v := add_pos_of_pos_of_nonneg hc hv
  have hsub : m * (u - v) = c / (c + u) - c / (c + v) := by
    rw [hequ, heqv, add_sub_add_right_eq_sub, ← mul_sub]
  rw [div_sub_div _ _ (ne_of_gt hcu) (ne_of_gt hcv)] at hsub
  have hnum : c * (c + v) - (c + u) * c = (-c) * (u - v) := by
    rw [mul_comm (c + u) c, ← mul_sub, add_sub_add_left_eq_sub, ← neg_sub u v, mul_neg, neg_mul]
  rw [hnum, mul_div_right_comm] at hsub
  exact mul_right_cancel₀ (sub_ne_zero.mpr huv) hsub

private lemma affine_eq_ratio_at_most_two {c m q y₁ y₂ y₃ : ℝ}
    (hc : 0 < c) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hy₃ : 0 ≤ y₃)
    (h12 : y₁ ≠ y₂) (h23 : y₂ ≠ y₃) (h13 : y₁ ≠ y₃)
    (heq1 : c / (c + y₁) = m * y₁ + q)
    (heq2 : c / (c + y₂) = m * y₂ + q)
    (heq3 : c / (c + y₃) = m * y₃ + q) : False := by
  have hc1 : 0 < c + y₁ := add_pos_of_pos_of_nonneg hc hy₁
  have hc2 : 0 < c + y₂ := add_pos_of_pos_of_nonneg hc hy₂
  have hc3 : 0 < c + y₃ := add_pos_of_pos_of_nonneg hc hy₃
  have hm12 := slope_eq_of_two_points hc hy₁ hy₂ h12 heq1 heq2
  have hm23 := slope_eq_of_two_points hc hy₂ hy₃ h23 heq2 heq3
  have heq : (-c) / ((c + y₁) * (c + y₂)) = (-c) / ((c + y₂) * (c + y₃)) :=
    hm12.symm.trans hm23
  have hd12 : (c + y₁) * (c + y₂) ≠ 0 := mul_ne_zero (ne_of_gt hc1) (ne_of_gt hc2)
  have hd23 : (c + y₂) * (c + y₃) ≠ 0 := mul_ne_zero (ne_of_gt hc2) (ne_of_gt hc3)
  have hcross : (-c) * ((c + y₂) * (c + y₃)) = (-c) * ((c + y₁) * (c + y₂)) :=
    (div_eq_div_iff hd12 hd23).mp heq
  have hnc : (-c) ≠ 0 := neg_ne_zero.mpr (ne_of_gt hc)
  have hmul : (c + y₂) * (c + y₃) = (c + y₁) * (c + y₂) := mul_left_cancel₀ hnc hcross
  rw [mul_comm (c + y₁) (c + y₂)] at hmul
  have hadd : c + y₃ = c + y₁ := mul_left_cancel₀ (ne_of_gt hc2) hmul
  exact h13 (add_left_cancel hadd).symm

private lemma part1 (c : ℝ) (hc : 0 < c) :
    IsLeastMajorant c 1 (fun z => z.1 / c) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => 1 / c, fun _ => 0, fun _ => 0, fun z => ⟨?_, ?_⟩⟩
    · intro _
      have hval : 1 / c * z.1 + 0 * z.2 + 0 = z.1 / c := by
        rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
      exact le_of_eq hval
    · refine ⟨0, ?_⟩
      rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
  · intro z hz
    rcases hz with ⟨hx0, _, hy0⟩
    unfold ratio
    exact div_le_div_of_nonneg_left hx0 hc (le_add_of_nonneg_right hy0)
  · intro h hmax hmaj z hz
    rcases hmax with ⟨a, b, d, haff⟩
    have hformula : ∀ w : ℝ × ℝ, h w = a 0 * w.1 + b 0 * w.2 + d 0 := by
      intro w
      rcases (haff w).2 with ⟨i, hi⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      simpa [hi0] using hi
    have hD : 0 ≤ d 0 := by
      have h00 : InDomain c (0, 0) := ⟨le_rfl, le_of_lt hc, le_rfl⟩
      have hle := hmaj (0, 0) h00
      rw [hformula (0, 0)] at hle
      unfold ratio at hle
      simpa only [zero_div, mul_zero, zero_add] using hle
    have hAcD : 1 ≤ a 0 * c + d 0 := by
      have hc0 : InDomain c (c, 0) := ⟨le_of_lt hc, le_rfl, le_rfl⟩
      have hle := hmaj (c, 0) hc0
      rw [hformula (c, 0)] at hle
      unfold ratio at hle
      simpa only [add_zero, mul_zero, div_self (ne_of_gt hc)] using hle
    have hB : 0 ≤ b 0 := by
      by_contra hBneg
      have hBlt : b 0 < 0 := lt_of_not_ge hBneg
      have hnegB : 0 < -b 0 := neg_pos.mpr hBlt
      let y := (d 0 + 1) / (-b 0)
      have hy0 : 0 ≤ y := div_nonneg (add_nonneg hD zero_le_one) (le_of_lt hnegB)
      have h0y : InDomain c (0, y) := ⟨le_rfl, le_of_lt hc, hy0⟩
      have hle := hmaj (0, y) h0y
      rw [hformula (0, y)] at hle
      unfold ratio at hle
      simp only [zero_div, mul_zero, zero_add] at hle
      have hcalc : b 0 * y + d 0 = -1 := by
        have h1 : b 0 * y = -(d 0 + 1) := by
          have h2 : (-b 0) * y = d 0 + 1 := mul_div_cancel₀ (d 0 + 1) (ne_of_gt hnegB)
          rw [neg_mul] at h2
          exact neg_eq_iff_eq_neg.mp h2
        rw [h1, neg_add, add_comm (-d 0) (-1), add_assoc, neg_add_cancel, add_zero]
      rw [hcalc] at hle
      exact not_le.mpr (neg_lt_zero.mpr zero_lt_one) hle
    rcases hz with ⟨hx0, hxc, hy0⟩
    rw [hformula z]
    let t := z.1 / c
    have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hc)
    have ht1 : t ≤ 1 := (div_le_one hc).mpr hxc
    have h1 : 0 ≤ t * (a 0 * c + d 0 - 1) := mul_nonneg ht0 (sub_nonneg.mpr hAcD)
    have h2 : 0 ≤ (1 - t) * d 0 := mul_nonneg (sub_nonneg.mpr ht1) hD
    have h3 : 0 ≤ b 0 * z.2 := mul_nonneg hB hy0
    have hsum : 0 ≤ t * (a 0 * c + d 0 - 1) + (1 - t) * d 0 + b 0 * z.2 :=
      add_nonneg (add_nonneg h1 h2) h3
    have htc : t * (a 0 * c) = a 0 * z.1 := by
      dsimp [t]
      rw [mul_comm (a 0) c, ← mul_assoc, div_mul_cancel₀ z.1 (ne_of_gt hc), mul_comm]
    have hident : t * (a 0 * c + d 0 - 1) + (1 - t) * d 0 + b 0 * z.2 =
        a 0 * z.1 + b 0 * z.2 + d 0 - t := by
      rw [mul_sub, mul_add, htc, mul_one, sub_mul, one_mul,
        sub_add_sub_comm, add_right_comm (a 0 * z.1) (t * d 0) (d 0),
        add_sub_add_right_eq_sub, sub_add_eq_add_sub, add_right_comm (a 0 * z.1) (d 0) (b 0 * z.2)]
    rw [hident] at hsum
    exact sub_nonneg.mp hsum

private lemma part2 (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ g : ℝ × ℝ → ℝ, IsLeastMajorant c k g := by
  rintro ⟨g, hg_max, hg_maj, hg_least⟩
  have hg_ray : ∀ y₀ : ℝ, 0 ≤ y₀ → g (c, y₀) = c / (c + y₀) := by
    intro y₀ hy₀
    have hcy₀ : 0 < c + y₀ := add_pos_of_pos_of_nonneg hc hy₀
    have hcy₀_ne : c + y₀ ≠ 0 := ne_of_gt hcy₀
    let h : ℝ × ℝ → ℝ := fun z => max (1 - z.2 / (c + y₀)) (z.1 / (c + y₀))
    have hh_max : MaxOfAffine k h := by
      let a' : Fin k → ℝ := fun i => if i.val = 0 then 0 else 1 / (c + y₀)
      let b' : Fin k → ℝ := fun i => if i.val = 0 then -(1 / (c + y₀)) else 0
      let d' : Fin k → ℝ := fun i => if i.val = 0 then 1 else 0
      refine ⟨a', b', d', fun z => ⟨?_, ?_⟩⟩
      · intro i
        by_cases hi : i.val = 0
        · simp only [a', b', d', hi, ↓reduceIte, h]
          have hval : 0 * z.1 + -(1 / (c + y₀)) * z.2 + 1 = 1 - z.2 / (c + y₀) := by
            rw [zero_mul, zero_add, neg_mul, div_mul_eq_mul_div, one_mul, add_comm,
              ← sub_eq_add_neg]
          rw [hval]
          exact le_max_left _ _
        · simp only [a', b', d', hi, ↓reduceIte, h]
          have hval : 1 / (c + y₀) * z.1 + 0 * z.2 + 0 = z.1 / (c + y₀) := by
            rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
          rw [hval]
          exact le_max_right _ _
      · rcases le_total (1 - z.2 / (c + y₀)) (z.1 / (c + y₀)) with hle | hle
        · refine ⟨⟨1, by omega⟩, ?_⟩
          simp only [a', b', d', h, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, max_eq_right hle]
          rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [a', b', d', h, ↓reduceIte, max_eq_left hle]
          rw [zero_mul, zero_add, neg_mul, div_mul_eq_mul_div, one_mul,
            add_comm (-(z.2 / (c + y₀))) 1, ← sub_eq_add_neg]
    have hh_maj : ∀ z, InDomain c z → ratio c z ≤ h z := by
      intro z hz
      rcases hz with ⟨hx0, hxc, hy0⟩
      unfold ratio
      by_cases hle : z.2 ≤ y₀
      · have hcy : 0 < c + z.2 := add_pos_of_pos_of_nonneg hc hy0
        have hstep1 : z.1 / (c + z.2) ≤ c / (c + z.2) :=
          div_le_div_of_nonneg_right hxc (le_of_lt hcy)
        have hstep2 : c / (c + z.2) ≤ 1 - z.2 / (c + y₀) := by
          have hrhs : 1 - z.2 / (c + y₀) = (c + y₀ - z.2) / (c + y₀) := by
            rw [← div_self hcy₀_ne, ← sub_div]
          rw [hrhs, div_le_div_iff₀ hcy hcy₀]
          have hexp : (c + y₀ - z.2) * (c + z.2) = c * (c + y₀) + (y₀ - z.2) * z.2 := by
            rw [add_sub_assoc, add_mul, mul_add, mul_add, mul_comm (y₀ - z.2) c,
              ← add_assoc, add_assoc (c * c), ← mul_add, add_sub_cancel, ← mul_add]
          rw [hexp]
          exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) hy0)
        exact le_trans (le_trans hstep1 hstep2) (le_max_left _ _)
      · have hlt : y₀ < z.2 := lt_of_not_ge hle
        have hstep : z.1 / (c + z.2) ≤ z.1 / (c + y₀) :=
          div_le_div_of_nonneg_left hx0 hcy₀ (add_le_add le_rfl (le_of_lt hlt))
        exact le_trans hstep (le_max_right _ _)
    have hdom : InDomain c (c, y₀) := ⟨le_of_lt hc, le_rfl, hy₀⟩
    have hle1 : c / (c + y₀) ≤ g (c, y₀) := hg_maj (c, y₀) hdom
    have hle2 : g (c, y₀) ≤ h (c, y₀) := hg_least h hh_max hh_maj (c, y₀) hdom
    have hh_val : h (c, y₀) = c / (c + y₀) := by
      dsimp [h]
      have h1 : 1 - y₀ / (c + y₀) = c / (c + y₀) := by
        rw [← div_self hcy₀_ne, ← sub_div, add_sub_cancel_right]
      rw [h1, max_self]
    exact le_antisymm (hle2.trans (le_of_eq hh_val)) hle1
  rcases hg_max with ⟨a, b, d, haff⟩
  let idx : ℕ → Fin k := fun n => Classical.choose (haff (c, (n : ℝ))).2
  have hidx : ∀ n : ℕ, g (c, (n : ℝ)) = a (idx n) * c + b (idx n) * (n : ℝ) + d (idx n) :=
    fun n => Classical.choose_spec (haff (c, (n : ℝ))).2
  have hS_nd : (List.range (2 * k + 1)).Nodup := List.nodup_range
  have hS_len : 2 * k < (List.range (2 * k + 1)).length := by simp
  rcases exists_three_same_fiber k (List.range (2 * k + 1)) idx hS_nd hS_len with
    ⟨n₁, n₂, n₃, _, _, _, h12, h23, h13, hf12, hf23⟩
  let i := idx n₁
  have heq_of : ∀ n : ℕ, idx n = i →
      c / (c + (n : ℝ)) = b i * (n : ℝ) + (a i * c + d i) := by
    intro n hn
    have hr := hg_ray (n : ℝ) (Nat.cast_nonneg n)
    have hi := hidx n
    rw [hn] at hi
    rw [← hr, hi, add_right_comm, add_comm (a i * c + d i)]
  exact affine_eq_ratio_at_most_two hc
    (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂) (Nat.cast_nonneg n₃)
    (fun h => h12 (Nat.cast_injective h))
    (fun h => h23 (Nat.cast_injective h))
    (fun h => h13 (Nat.cast_injective h))
    (heq_of n₁ rfl) (heq_of n₂ hf12.symm) (heq_of n₃ (hf23.symm.trans hf12.symm))

theorem OMA.solution : type_of% @OMA.S_mo_115558.main := by
  intro c hc
  exact ⟨part1 c hc, part2 c hc⟩
