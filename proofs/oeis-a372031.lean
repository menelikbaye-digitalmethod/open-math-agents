import OMAStatements.S_oeis_a372031

namespace ProdProof

open OMA.S_oeis_a372031

def Fset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ ∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x ∧ a i ≠ x * a ((n + 1) / 2)}

theorem a_small (n : ℕ) (h : n ≤ 2) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_even (n : ℕ) (h : 3 ≤ n) (he : n % 2 = 0) : a n = a (n - 1) * a (n / 2) := by
  rw [a]
  rw [dif_neg (by omega), if_pos he]

theorem a_odd (n : ℕ) (h : 3 ≤ n) (ho : n % 2 = 1) : a n = sInf (Fset n) := by
  rw [a]
  rw [dif_neg (by omega), if_neg (by omega)]
  rfl

theorem basic : ∀ n, 1 ≤ n → 0 < a n ∧ (2 ≤ n → 2 ≤ a n) ∧
    (∀ i, 0 < i → i < n → a i ≠ a n) ∧
    (3 ≤ n → n % 2 = 1 → a n ∈ Fset n ∧ a n ≤ 2 * n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h | h
    · rw [a_small n (by omega)]
      refine ⟨hn, fun h2 => h2, ?_, fun h3 => by omega⟩
      intro i hi hin
      rw [a_small i (by omega)]
      omega
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · -- even
        have hp := ih (n - 1) (by omega) (by omega)
        have hs := ih (n / 2) (by omega) (by omega)
        obtain ⟨hp0, _, _, hp4⟩ := hp
        obtain ⟨hmem, _⟩ := hp4 (by omega) (by omega)
        have hs2 := hs.2.1 (by omega)
        have epar : (n - 1 + 1) / 2 = n / 2 := by
          have : n - 1 + 1 = n := by omega
          rw [this]
        rw [a_even n h he]
        refine ⟨Nat.mul_pos hp0 (by omega), fun _ => ?_, ?_, fun _ ho => by omega⟩
        · have : 1 * 2 ≤ a (n - 1) * a (n / 2) := Nat.mul_le_mul hp0 hs2
          omega
        · intro i hi hin
          rcases Nat.lt_or_ge i (n - 1) with h1 | h1
          · have := (hmem.2 ⟨i, h1⟩ hi).2
            rw [epar] at this
            exact this
          · have e : i = n - 1 := by omega
            rw [e]
            have : a (n - 1) * 2 ≤ a (n - 1) * a (n / 2) := Nat.mul_le_mul_left _ hs2
            omega
      · -- odd
        have hs2 := (ih ((n + 1) / 2) (by omega) (by omega)).2.1 (by omega)
        obtain ⟨s, hsdef⟩ : ∃ s, s = a ((n + 1) / 2) := ⟨_, rfl⟩
        rw [← hsdef] at hs2
        obtain ⟨U, hU⟩ : ∃ U, U = (Finset.Ico 1 n).image a := ⟨_, rfl⟩
        have hUcard : U.card ≤ n - 1 := by
          rw [hU]
          have := Finset.card_image_le (s := Finset.Ico 1 n) (f := a)
          simpa using this
        have hex : ∃ x, x ∈ Finset.Icc 1 (2 * n - 1) ∧ x ∉ U ∧ x * s ∉ U := by
          by_contra hcon
          push Not at hcon
          have hsub : Finset.Icc 1 (2 * n - 1) ⊆
              (Finset.Icc 1 (2 * n - 1)).filter (fun x => x ∈ U) ∪
              (Finset.Icc 1 (2 * n - 1)).filter (fun x => x * s ∈ U) := by
            intro x hx
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hxU : x ∈ U
            · exact Or.inl ⟨hx, hxU⟩
            · exact Or.inr ⟨hx, hcon x hx hxU⟩
          have c1 : ((Finset.Icc 1 (2 * n - 1)).filter (fun x => x ∈ U)).card ≤ U.card := by
            apply Finset.card_le_card
            intro x hx
            exact (Finset.mem_filter.1 hx).2
          have c2 : ((Finset.Icc 1 (2 * n - 1)).filter (fun x => x * s ∈ U)).card ≤ U.card := by
            apply Finset.card_le_card_of_injOn (fun x => x * s)
            · intro x hx
              exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
            · intro x _ y _ hxy
              have hxy' : x * s = y * s := hxy
              exact Nat.eq_of_mul_eq_mul_right (by omega) hxy'
          have c3 := Finset.card_le_card hsub
          have c4 := Finset.card_union_le
            ((Finset.Icc 1 (2 * n - 1)).filter (fun x => x ∈ U))
            ((Finset.Icc 1 (2 * n - 1)).filter (fun x => x * s ∈ U))
          have c5 : (Finset.Icc 1 (2 * n - 1)).card = 2 * n - 1 := by simp
          omega
        obtain ⟨x, hxC, hxU, hxsU⟩ := hex
        have hx1 := (Finset.mem_Icc.1 hxC).1
        have hx2 := (Finset.mem_Icc.1 hxC).2
        have hxmem : x ∈ Fset n := by
          refine ⟨by omega, fun i hi => ⟨?_, ?_⟩⟩
          · intro hax
            apply hxU
            rw [hU, Finset.mem_image]
            exact ⟨i, Finset.mem_Ico.2 ⟨hi, i.isLt⟩, hax⟩
          · intro hax
            apply hxsU
            rw [hU, Finset.mem_image]
            exact ⟨i, Finset.mem_Ico.2 ⟨hi, i.isLt⟩, by rw [hax, hsdef]⟩
        have hmem : a n ∈ Fset n := by
          rw [a_odd n h ho]
          exact Nat.sInf_mem ⟨x, hxmem⟩
        have hle : a n ≤ x := by
          rw [a_odd n h ho]
          exact Nat.sInf_le hxmem
        have hne1 := (hmem.2 ⟨1, by omega⟩ (by norm_num)).1
        have h1 : a 1 = 1 := a_small 1 (by norm_num)
        have hne1' : a 1 ≠ a n := hne1
        refine ⟨hmem.1, fun _ => ?_, fun i hi hin => (hmem.2 ⟨i, hin⟩ hi).1,
          fun _ _ => ⟨hmem, by omega⟩⟩
        have := hmem.1
        omega

theorem a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := (basic n hn).1

theorem a_two_le (n : ℕ) (hn : 2 ≤ n) : 2 ≤ a n := (basic n (by omega)).2.1 hn

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n :=
  (basic n (by omega)).2.2.1 i hi h

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

theorem a_free_le (n : ℕ) (h : 3 ≤ n) (ho : n % 2 = 1) : a n ≤ 2 * n - 1 :=
  ((basic n (by omega)).2.2.2 h ho).2

theorem a_free_min (n x : ℕ) (h : 3 ≤ n) (ho : n % 2 = 1) (hx : 0 < x)
    (hleg : ∀ i, 0 < i → i < n → a i ≠ x ∧ a i ≠ x * a ((n + 1) / 2)) : a n ≤ x := by
  rw [a_odd n h ho]
  exact Nat.sInf_le ⟨hx, fun i hi => hleg i hi i.isLt⟩

theorem free_eq (n v : ℕ) (h : 3 ≤ n) (ho : n % 2 = 1) (hv : 0 < v)
    (hleg : ∀ i, 0 < i → i < n → a i ≠ v ∧ a i ≠ v * a ((n + 1) / 2))
    (hsmall : ∀ x, 0 < x → x < v → ∃ i, 0 < i ∧ i < n ∧ a i = x) : a n = v := by
  have h1 := a_free_min n v h ho hv hleg
  by_contra hne
  obtain ⟨i, hi, hin, hai⟩ := hsmall (a n) (a_pos n (by omega)) (by omega)
  exact a_ne hi hin hai

theorem v1 : a 1 = 1 := a_small 1 (by norm_num)
theorem v2 : a 2 = 2 := a_small 2 (by norm_num)

theorem v3 : a 3 = 3 := by
  apply free_eq 3 3 (by norm_num) (by norm_num) (by norm_num)
  · intro i hi hin
    have e : (3 + 1) / 2 = 2 := by norm_num
    rw [e, v2]
    interval_cases i
    · rw [v1]; omega
    · rw [v2]; omega
  · intro x hx hxv
    interval_cases x
    · exact ⟨1, by norm_num, by norm_num, v1⟩
    · exact ⟨2, by norm_num, by norm_num, v2⟩

theorem v4 : a 4 = 6 := by
  rw [a_even 4 (by norm_num) (by norm_num)]
  have e1 : 4 - 1 = 3 := by norm_num
  have e2 : 4 / 2 = 2 := by norm_num
  rw [e1, e2, v3, v2]

theorem v5 : a 5 = 4 := by
  apply free_eq 5 4 (by norm_num) (by norm_num) (by norm_num)
  · intro i hi hin
    have e : (5 + 1) / 2 = 3 := by norm_num
    rw [e, v3]
    interval_cases i
    · rw [v1]; omega
    · rw [v2]; omega
    · rw [v3]; omega
    · rw [v4]; omega
  · intro x hx hxv
    interval_cases x
    · exact ⟨1, by norm_num, by norm_num, v1⟩
    · exact ⟨2, by norm_num, by norm_num, v2⟩
    · exact ⟨3, by norm_num, by norm_num, v3⟩

theorem v6 : a 6 = 12 := by
  rw [a_even 6 (by norm_num) (by norm_num)]
  have e1 : 6 - 1 = 5 := by norm_num
  have e2 : 6 / 2 = 3 := by norm_num
  rw [e1, e2, v5, v3]

theorem v7 : a 7 = 5 := by
  apply free_eq 7 5 (by norm_num) (by norm_num) (by norm_num)
  · intro i hi hin
    have e : (7 + 1) / 2 = 4 := by norm_num
    rw [e, v4]
    interval_cases i
    · rw [v1]; omega
    · rw [v2]; omega
    · rw [v3]; omega
    · rw [v4]; omega
    · rw [v5]; omega
    · rw [v6]; omega
  · intro x hx hxv
    interval_cases x
    · exact ⟨1, by norm_num, by norm_num, v1⟩
    · exact ⟨2, by norm_num, by norm_num, v2⟩
    · exact ⟨3, by norm_num, by norm_num, v3⟩
    · exact ⟨5, by norm_num, by norm_num, v5⟩

theorem v8 : a 8 = 30 := by
  rw [a_even 8 (by norm_num) (by norm_num)]
  have e1 : 8 - 1 = 7 := by norm_num
  have e2 : 8 / 2 = 4 := by norm_num
  rw [e1, e2, v7, v4]

theorem v9 : a 9 = 7 := by
  apply free_eq 9 7 (by norm_num) (by norm_num) (by norm_num)
  · intro i hi hin
    have e : (9 + 1) / 2 = 5 := by norm_num
    rw [e, v5]
    interval_cases i
    · rw [v1]; omega
    · rw [v2]; omega
    · rw [v3]; omega
    · rw [v4]; omega
    · rw [v5]; omega
    · rw [v6]; omega
    · rw [v7]; omega
    · rw [v8]; omega
  · intro x hx hxv
    interval_cases x
    · exact ⟨1, by norm_num, by norm_num, v1⟩
    · exact ⟨2, by norm_num, by norm_num, v2⟩
    · exact ⟨3, by norm_num, by norm_num, v3⟩
    · exact ⟨5, by norm_num, by norm_num, v5⟩
    · exact ⟨7, by norm_num, by norm_num, v7⟩
    · exact ⟨4, by norm_num, by norm_num, v4⟩

theorem v10 : a 10 = 28 := by
  rw [a_even 10 (by norm_num) (by norm_num)]
  have e1 : 10 - 1 = 9 := by norm_num
  have e2 : 10 / 2 = 5 := by norm_num
  rw [e1, e2, v9, v5]

theorem v11 : a 11 = 8 := by
  apply free_eq 11 8 (by norm_num) (by norm_num) (by norm_num)
  · intro i hi hin
    have e : (11 + 1) / 2 = 6 := by norm_num
    rw [e, v6]
    interval_cases i
    · rw [v1]; omega
    · rw [v2]; omega
    · rw [v3]; omega
    · rw [v4]; omega
    · rw [v5]; omega
    · rw [v6]; omega
    · rw [v7]; omega
    · rw [v8]; omega
    · rw [v9]; omega
    · rw [v10]; omega
  · intro x hx hxv
    interval_cases x
    · exact ⟨1, by norm_num, by norm_num, v1⟩
    · exact ⟨2, by norm_num, by norm_num, v2⟩
    · exact ⟨3, by norm_num, by norm_num, v3⟩
    · exact ⟨5, by norm_num, by norm_num, v5⟩
    · exact ⟨7, by norm_num, by norm_num, v7⟩
    · exact ⟨4, by norm_num, by norm_num, v4⟩
    · exact ⟨9, by norm_num, by norm_num, v9⟩

theorem small_occur (m : ℕ) (hm : 0 < m) (h8 : m ≤ 8) : ∃ n, 0 < n ∧ a n = m := by
  interval_cases m
  · exact ⟨1, by norm_num, v1⟩
  · exact ⟨2, by norm_num, v2⟩
  · exact ⟨3, by norm_num, v3⟩
  · exact ⟨5, by norm_num, v5⟩
  · exact ⟨7, by norm_num, v7⟩
  · exact ⟨4, by norm_num, v4⟩
  · exact ⟨9, by norm_num, v9⟩
  · exact ⟨11, by norm_num, v11⟩

/-- For a prime `p ≥ 3`, the first multiple of `p` in the sequence is `p` itself, at an odd index
`i ≤ 2p + 1`. -/
theorem first_mult (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ i, 3 ≤ i ∧ i ≤ 2 * p + 1 ∧ i % 2 = 1 ∧ a i = p ∧ ∀ j, 0 < j → j < i → ¬ p ∣ a j := by
  classical
  have hex : ∃ n, 0 < n ∧ p ∣ a n := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ t, 2 ≤ t → a (2 * t - 1) < p := by
      intro t ht
      have h1 := a_free_min (2 * t - 1) p (by omega) (by omega) hp.pos (by
        intro i hi _
        refine ⟨?_, ?_⟩
        · intro h
          exact hcon i hi (by rw [h])
        · intro h
          exact hcon i hi (by rw [h]; exact Dvd.intro _ rfl))
      have h2 : a (2 * t - 1) ≠ p := by
        intro h
        exact hcon (2 * t - 1) (by omega) (by rw [h])
      omega
    have hsub : (Finset.Icc 2 (p + 1)).image (fun t => a (2 * t - 1)) ⊆ Finset.Icc 1 (p - 1) := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
      have ht2 := (Finset.mem_Icc.1 ht).1
      have := hlt t ht2
      have := a_pos (2 * t - 1) (by omega)
      rw [Finset.mem_Icc]
      omega
    have hinj : Set.InjOn (fun t => a (2 * t - 1)) (Finset.Icc 2 (p + 1) : Set ℕ) := by
      intro t ht t' ht' htt
      have ht2 := (Finset.mem_Icc.1 (Finset.mem_coe.1 ht)).1
      have ht2' := (Finset.mem_Icc.1 (Finset.mem_coe.1 ht')).1
      have := a_inj (2 * t - 1) (2 * t' - 1) (by omega) (by omega) htt
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h1
    simp at h1
    omega
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (0 < m ∧ p ∣ a m) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = i at hspec hmin
  obtain ⟨hi0, hpi⟩ := hspec
  have hfirst : ∀ j, 0 < j → j < i → ¬ p ∣ a j := fun j hj hji hd => hmin j hji ⟨hj, hd⟩
  have hi3 : 3 ≤ i := by
    by_contra hc
    rw [a_small i (by omega)] at hpi
    have := Nat.le_of_dvd hi0 hpi
    omega
  have hodd : i % 2 = 1 := by
    by_contra hc
    rw [a_even i hi3 (by omega)] at hpi
    rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
    · exact hfirst (i - 1) (by omega) (by omega) h
    · exact hfirst (i / 2) (by omega) (by omega) h
  have hle : a i ≤ p := a_free_min i p hi3 hodd hp.pos (by
    intro j hj hji
    refine ⟨?_, ?_⟩
    · intro h
      exact hfirst j hj hji (by rw [h])
    · intro h
      exact hfirst j hj hji (by rw [h]; exact Dvd.intro _ rfl))
  have hge := Nat.le_of_dvd (a_pos i hi0) hpi
  refine ⟨i, hi3, ?_, hodd, by omega, hfirst⟩
  -- i ≤ 2p + 1
  by_contra hc
  -- then no multiple of p among indices 1..2p+1, pigeonhole again
  have hlt : ∀ t, 2 ≤ t → t ≤ p + 1 → a (2 * t - 1) < p := by
    intro t ht htp
    have hno : ∀ j, 0 < j → j ≤ 2 * t - 1 → ¬ p ∣ a j :=
      fun j hj hjt => hfirst j hj (by omega)
    have h1 := a_free_min (2 * t - 1) p (by omega) (by omega) hp.pos (by
      intro j hj hjt
      refine ⟨?_, ?_⟩
      · intro h
        exact hno j hj (by omega) (by rw [h])
      · intro h
        exact hno j hj (by omega) (by rw [h]; exact Dvd.intro _ rfl))
    have h2 : a (2 * t - 1) ≠ p := by
      intro h
      exact hno (2 * t - 1) (by omega) (le_refl _) (by rw [h])
    omega
  have hsub : (Finset.Icc 2 (p + 1)).image (fun t => a (2 * t - 1)) ⊆ Finset.Icc 1 (p - 1) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    have ht2 := Finset.mem_Icc.1 ht
    have := hlt t ht2.1 ht2.2
    have := a_pos (2 * t - 1) (by omega)
    rw [Finset.mem_Icc]
    omega
  have hinj : Set.InjOn (fun t => a (2 * t - 1)) (Finset.Icc 2 (p + 1) : Set ℕ) := by
    intro t ht t' ht' htt
    have ht2 := (Finset.mem_Icc.1 (Finset.mem_coe.1 ht)).1
    have ht2' := (Finset.mem_Icc.1 (Finset.mem_coe.1 ht')).1
    have := a_inj (2 * t - 1) (2 * t' - 1) (by omega) (by omega) htt
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at h1
  simp at h1
  omega

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  classical
  by_contra hcon
  have hmiss : ∃ m, 0 < m ∧ ∀ n, 0 < n → a n ≠ m := by
    refine ⟨m, hm, fun n hn h => hcon ⟨n, hn, h⟩⟩
  have hspec := Nat.find_spec hmiss
  have hminm : ∀ x, x < Nat.find hmiss → ¬ (0 < x ∧ ∀ n, 0 < n → a n ≠ x) :=
    fun x hx => Nat.find_min hmiss hx
  generalize Nat.find hmiss = m0 at hspec hminm
  obtain ⟨hm0pos, hm0miss⟩ := hspec
  have hbelow : ∀ x, 0 < x → x < m0 → ∃ n, 0 < n ∧ a n = x := by
    intro x hx hxm
    by_contra hc
    exact hminm x hxm ⟨hx, fun n hn h => hc ⟨n, hn, h⟩⟩
  have hm9 : 9 ≤ m0 := by
    by_contra hc
    obtain ⟨n, hn, h⟩ := small_occur m0 hm0pos (by omega)
    exact hm0miss n hn h
  have hL : ∀ k, k ≤ m0 → ∃ B, ∀ x, 0 < x → x < k → ∃ n, 0 < n ∧ n ≤ B ∧ a n = x := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, fun x _ hx => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, hB⟩ := ih (by omega)
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨0, fun x hx hxk => by omega⟩
      · obtain ⟨n, hn0, hn⟩ := hbelow k h0 (by omega)
        refine ⟨max B n, fun x hx hxk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hxk with h1 | h1
        · obtain ⟨n', hn'0, hn', hx'⟩ := hB x hx h1
          exact ⟨n', hn'0, le_trans hn' (le_max_left _ _), hx'⟩
        · subst h1
          exact ⟨n, hn0, le_max_right _ _, hn⟩
  obtain ⟨B, hB⟩ := hL m0 (le_refl _)
  have hlate : ∀ k, B < k → m0 < a k := by
    intro k hk
    have h1 := a_pos k (by omega)
    have h2 := hm0miss k (by omega)
    by_contra hc
    obtain ⟨n, hn0, hnB, hn⟩ := hB (a k) h1 (by omega)
    have := a_inj n k hn0 (by omega) hn
    omega
  obtain ⟨p, hpge, hpp⟩ :=
    Nat.exists_infinite_primes (m0 + 3 + ∑ t ∈ Finset.range (2 * B + 3), a t)
  obtain ⟨i, hi3, hile, hiodd, haip, hfirst⟩ := first_mult p hpp (by omega)
  have hiB : 2 * B + 2 < i := by
    by_contra hc
    have := le_sum (2 * B + 3) i (by omega)
    omega
  have epar : (2 * i - 1 + 1) / 2 = i := by omega
  have hleg : ∀ j, 0 < j → j < 2 * i - 1 →
      a j ≠ m0 ∧ a j ≠ m0 * a ((2 * i - 1 + 1) / 2) := by
    intro j hj hji
    refine ⟨hm0miss j hj, ?_⟩
    rw [epar, haip]
    intro h
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · exact hfirst j hj hlt (by rw [h]; exact Dvd.intro_left _ rfl)
    · rw [heq, haip] at h
      have : 9 * p ≤ m0 * p := Nat.mul_le_mul_right p hm9
      have := hpp.pos
      omega
    · rcases Nat.mod_two_eq_zero_or_one j with he | ho
      · -- forced product
        rw [a_even j (by omega) he] at h
        have hu := hlate (j - 1) (by omega)
        have hv := hlate (j / 2) (by omega)
        have hdvd : p ∣ a (j - 1) * a (j / 2) := by rw [h]; exact Dvd.intro_left _ rfl
        rcases (Nat.Prime.dvd_mul hpp).1 hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
        · rw [hc] at h
          have h2 : p * (c * a (j / 2)) = p * m0 := by rw [Nat.mul_comm p m0, ← h]; ring
          have h3 := Nat.eq_of_mul_eq_mul_left hpp.pos h2
          have hcpos : 0 < c := by
            rcases Nat.eq_zero_or_pos c with h0 | h0
            · rw [h0] at h3
              omega
            · exact h0
          have : 1 * a (j / 2) ≤ c * a (j / 2) := Nat.mul_le_mul_right _ hcpos
          omega
        · rw [hc] at h
          have h2 : p * (a (j - 1) * c) = p * m0 := by rw [Nat.mul_comm p m0, ← h]; ring
          have h3 := Nat.eq_of_mul_eq_mul_left hpp.pos h2
          have hcpos : 0 < c := by
            rcases Nat.eq_zero_or_pos c with h0 | h0
            · rw [h0] at h3
              omega
            · exact h0
          have : a (j - 1) * 1 ≤ a (j - 1) * c := Nat.mul_le_mul_left _ hcpos
          omega
      · -- free term: too small
        have h1 := a_free_le j (by omega) ho
        have h2 : 9 * p ≤ m0 * p := Nat.mul_le_mul_right p hm9
        omega
  have hfin := a_free_min (2 * i - 1) m0 (by omega) (by omega) hm0pos hleg
  have hne := hm0miss (2 * i - 1) (by omega)
  obtain ⟨n, hn0, hnB, hn⟩ := hB (a (2 * i - 1)) (a_pos _ (by omega)) (by omega)
  have := a_inj n (2 * i - 1) hn0 (by omega) hn
  omega

end ProdProof

theorem OMA.solution : type_of% @OMA.S_oeis_a372031.main :=
  ⟨ProdProof.surj, ProdProof.a_inj⟩
