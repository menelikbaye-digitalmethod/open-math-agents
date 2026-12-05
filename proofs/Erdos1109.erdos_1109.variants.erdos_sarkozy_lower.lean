import FormalConjectures.ErdosProblems.«1109»

open Finset
open scoped Pointwise

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @Erdos1109.erdos_1109.variants.erdos_sarkozy_lower := by
  have cnt (T q D c : ℕ) (hq : 0 < q) (hD : Nat.Coprime q D) :
      ((range T).filter fun t => q ∣ c + D * t).card ≤ T / q + 1 := by
    simpa using card_le_card_of_injOn (fun t => t / q)
      (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le)))
      fun t1 h1 t2 h2 heq => by
        have e1 := (Nat.modEq_zero_iff_dvd.2 (mem_filter.mp h1).2).trans
          (Nat.modEq_zero_iff_dvd.2 (mem_filter.mp h2).2).symm
        have e3 := Nat.ModEq.cancel_left_of_coprime hD (Nat.ModEq.add_left_cancel' c e1)
        change t1 / q = t2 / q at heq
        rw [← Nat.div_add_mod' t1 q, ← Nat.div_add_mod' t2 q, heq, e3]
  have sumsq (P L : ℕ) (hP : 1 ≤ P) (hL : P ≤ L) :
      ∑ n ∈ Ioc P L, (1 : ℚ) / (n * n) ≤ 1 / P - 1 / L := by
    induction L, hL using Nat.le_induction with
    | base => simp
    | succ L hPL ih =>
      rw [sum_Ioc_succ_top hPL]
      have hL1 : (1 : ℚ) ≤ L := by exact_mod_cast le_trans hP hPL
      have key : (1 : ℚ) / (((L + 1 : ℕ) : ℚ) * (L + 1 : ℕ)) ≤ 1 / L - 1 / (L + 1 : ℕ) := by
        push_cast; rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  have key (k : ℕ) (hk : 1 ≤ k) :
      ∃ A : Finset ℕ, A ⊆ Icc 1 (2 ^ (32 * k)) ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k := by
    let P := 2 * k; let R := primorial P; let Q := 4 * R ^ 2
    let T := 64 * k ^ 2 * Q; let L := 12 * k * Q
    have hR : 0 < R := primorial_pos P
    have hQ : 0 < Q := by positivity
    have small (p : ℕ) (hp : p.Prime) (hpP : p ≤ P) (m : ℕ) (h : p * p ∣ 2 + Q * m) : False := by
      have hpR : p ∣ R := dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
      have hQd : p * p ∣ Q := (by rw [sq]; exact Nat.mul_dvd_mul hpR hpR : p * p ∣ R ^ 2).trans (Dvd.intro_left 4 rfl)
      have h2 := (Nat.dvd_add_right (hQd.mul_right m)).1 (by rwa [add_comm] at h)
      have := Nat.le_of_dvd (by decide) h2; have := hp.two_le; nlinarith
    have big (p : ℕ) (hp : p.Prime) (hPp : P < p) : Nat.Coprime (p * p) (2 * Q) := by
      have hc : Nat.Coprime p (2 * Q) := hp.coprime_iff_not_dvd.2 fun hd => by
        rw [show 2 * Q = 2 ^ 3 * R ^ 2 by dsimp [Q]; ring] at hd
        rcases hp.dvd_mul.1 hd with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h); omega
        · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 (hp.dvd_of_dvd_pow h)
          obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
          have := (Nat.prime_dvd_prime_iff_eq hp hq2).1 hpq; have := mem_range.1 hq1; omega
      exact hc.mul hc
    let x (t : ℕ) := 1 + Q * t
    have hxx (t s : ℕ) : x t + x s = 2 + Q * (t + s) := by dsimp [x]; ring
    have hbound (t s : ℕ) (ht : t < T) (hs : s < T) : 2 + Q * (t + s) ≤ L * L := by
      have h0 : Q * (t + s) ≤ Q * (2 * T) := Nat.mul_le_mul_left _ (by omega)
      have h1 : 1 ≤ k ^ 2 * Q ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      dsimp [L, T] at h0 ⊢; nlinarith
    have sqf (t s : ℕ) (ht : t < T) (hs : s < T)
        (H : ∀ p ∈ (Ioc P L).filter Nat.Prime, ¬ p * p ∣ 2 + Q * (t + s)) : Squarefree (x t + x s) := by
      rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hdvd; rw [hxx] at hdvd
      by_cases hpP : p ≤ P
      · exact small p hp hpP _ hdvd
      · exact H p (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, Nat.mul_self_le_mul_self_iff.1
          ((Nat.le_of_dvd (by omega) hdvd).trans (hbound t s ht hs))⟩, hp⟩) hdvd
    let G (S : Finset ℕ) := ∀ t ∈ S, ∀ s ∈ S, Squarefree (x t + x s)
    have hPL : P ≤ L := by dsimp [P, L]; nlinarith
    have step (S : Finset ℕ) (hST : S ⊆ range T) (hSk : S.card < k) (hGS : G S) :
        ∃ t ∈ range T, t ∉ S ∧ G (insert t S) := by
      let Pr := (Ioc P L).filter Nat.Prime
      let B := S ∪ Pr.biUnion fun p =>
        (S.biUnion fun s => (range T).filter fun t => p * p ∣ (2 + Q * s) + Q * t) ∪
        (range T).filter fun t => p * p ∣ 2 + (2 * Q) * t
      have hcp (p : ℕ) (hp : p ∈ Pr) (c D : ℕ) (hD : Nat.Coprime (p * p) D) :
          ((range T).filter fun t => p * p ∣ c + D * t).card ≤ T / (p * p) + 1 :=
        cnt T (p * p) D c (by have := (mem_filter.1 hp).2.pos; positivity) hD
      have hcardB : B.card ≤ S.card + (S.card + 1) * ∑ p ∈ Pr, (T / (p * p) + 1) := by
        rw [mul_sum]
        refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun p hp => ?_)) _)
        have hcop := big p (mem_filter.1 hp).2 (mem_Ioc.1 (mem_filter.1 hp).1).1
        refine (card_union_le _ _).trans ?_
        have h1 : (S.biUnion fun s => (range T).filter fun t => p * p ∣ (2 + Q * s) + Q * t).card ≤
            S.card * (T / (p * p) + 1) := card_biUnion_le.trans <| by
          simpa only [nsmul_eq_mul, Nat.cast_id] using S.sum_le_card_nsmul _ _ fun s _ =>
            hcp p hp (2 + Q * s) Q hcop.coprime_mul_left_right
        have h2 := hcp p hp 2 (2 * Q) hcop; nlinarith
      have hsumQ : ((∑ p ∈ Pr, (T / (p * p) + 1) : ℕ) : ℚ) ≤ (T : ℚ) / P + L := by
        refine (Nat.cast_le.2 (sum_le_sum_of_subset (filter_subset _ _))).trans ?_
        push_cast; rw [sum_add_distrib]
        have e3 : ∑ n ∈ Ioc P L, ((T / (n * n) : ℕ) : ℚ) ≤ T * ∑ n ∈ Ioc P L, (1 : ℚ) / (n * n) := by
          rw [mul_sum]; refine sum_le_sum fun n _ => ?_
          simpa only [mul_one_div, Nat.cast_mul] using Nat.cast_div_le (α := ℚ) (m := T) (n := n * n)
        have e4 := sumsq P L (by omega) hPL
        have e5 : (T : ℚ) * (1 / P - 1 / L) ≤ T / P := by
          rw [mul_sub, mul_one_div, mul_one_div]; linarith [show (0 : ℚ) ≤ T / L by positivity]
        have : ((L - P : ℕ) : ℚ) ≤ L := by exact_mod_cast Nat.sub_le L P
        simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        nlinarith [mul_le_mul_of_nonneg_left e4 (show (0 : ℚ) ≤ T by positivity)]
      have hBlt : B.card < T := by
        have hb : (B.card : ℚ) ≤ S.card + (S.card + 1) * ((T : ℚ) / P + L) :=
          ((Nat.cast_le (α := ℚ)).2 hcardB).trans (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]; gcongr)
        have hS : (S.card : ℚ) + 1 ≤ k := by exact_mod_cast hSk
        have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
        have h3 : ((S.card : ℚ) + 1) * ((T : ℚ) / P) ≤ T / 2 :=
          (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by dsimp [P]; push_cast; field_simp)
        have h4 : ((S.card : ℚ) + 1) * L ≤ k * L := mul_le_mul_of_nonneg_right hS (by positivity)
        have hQq : (1 : ℚ) ≤ Q := by exact_mod_cast hQ
        have h5 : (B.card : ℚ) < T := by
          rw [mul_add] at hb; dsimp [L, T] at h3 h4 hb ⊢; push_cast at h3 h4 hb ⊢; nlinarith
        exact_mod_cast h5
      obtain ⟨t, htT, htB⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := range T) (by simpa using hBlt)
      refine ⟨t, htT, fun h => htB (mem_union_left _ h), ?_⟩
      have hts (s : ℕ) (hs : s ∈ S) : Squarefree (x t + x s) :=
        sqf t s (mem_range.1 htT) (mem_range.1 (hST hs)) fun p hp hdvd => htB <|
          mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_union_left _
            (mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨htT, by convert hdvd using 1; ring⟩⟩)⟩)
      have htt : Squarefree (x t + x t) :=
        sqf t t (mem_range.1 htT) (mem_range.1 htT) fun p hp hdvd => htB <|
          mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_union_right _
            (mem_filter.2 ⟨htT, by convert hdvd using 1; ring⟩)⟩)
      intro a ha b hb
      rcases mem_insert.1 ha with rfl | h1 <;> rcases mem_insert.1 hb with rfl | h2
      · exact htt
      · exact hts b h2
      · rw [add_comm]; exact hts a h1
      · exact hGS a h1 b h2
    have build (i : ℕ) (hi : i ≤ k) : ∃ S : Finset ℕ, S ⊆ range T ∧ S.card = i ∧ G S := by
      induction i with
      | zero => exact ⟨∅, by simp, rfl, by simp [G]⟩
      | succ i ih =>
        obtain ⟨S, hST, hSc, hGS⟩ := ih (by omega)
        obtain ⟨t, htT, htS, hG'⟩ := step S hST (by omega) hGS
        exact ⟨insert t S, insert_subset htT hST, by rw [card_insert_of_notMem htS, hSc], hG'⟩
    obtain ⟨S, hST, hSc, hGS⟩ := build k le_rfl
    have hRb : R ≤ 2 ^ (4 * k) := by
      rw [show 4 * k = 2 * (2 * k) by ring, pow_mul]; simpa [P] using primorial_le_four_pow P
    have hk2 : k ^ 2 ≤ 2 ^ (2 * k) := by
      simpa only [← pow_mul, Nat.mul_comm k 2] using Nat.pow_le_pow_left k.lt_two_pow_self.le 2
    have hQb : Q ≤ 2 ^ (8 * k + 2) := calc
      Q ≤ 4 * (2 ^ (4 * k)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRb 2)
      _ = 2 ^ (8 * k + 2) := by rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
    refine ⟨S.image x, fun y hy => ?_, fun n hn => ?_, by
      rw [card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hQ (by dsimp [x] at h; omega), hSc]⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
      have htT := mem_range.1 (hST ht)
      have h1 : x t ≤ 1 + Q * T := by dsimp [x]; nlinarith
      have h2 : Q * T ≤ 2 ^ (18 * k + 10) := calc
        Q * T = 64 * k ^ 2 * Q * Q := by dsimp [T]; ring
        _ ≤ 64 * 2 ^ (2 * k) * 2 ^ (8 * k + 2) * 2 ^ (8 * k + 2) := by gcongr
        _ = 2 ^ (18 * k + 10) := by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, ← pow_add, ← pow_add]; ring_nf
      have : 2 ^ (18 * k + 11) ≤ 2 ^ (32 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ (18 * k + 11) = 2 * 2 ^ (18 * k + 10) := by ring
      have : 1 ≤ 2 ^ (18 * k + 10) := Nat.one_le_two_pow
      exact mem_Icc.2 ⟨by dsimp [x]; omega, by omega⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hn
      obtain ⟨t, ht, rfl⟩ := mem_image.1 ha; obtain ⟨s, hs, rfl⟩ := mem_image.1 hb
      exact hGS t ht s hs
  apply Asymptotics.IsBigO.of_bound 64
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 32)] with N hN
  let m := Nat.log 2 N
  have hN0 : N ≠ 0 := by positivity
  have hm : 32 ≤ m := Nat.le_log_of_pow_le (by decide) hN
  obtain ⟨A, hA, hsq, hc⟩ := key (m / 32) (by omega)
  have hk : m / 32 ≤ Erdos1109.f N := le_csSup
    ⟨N, by rintro c ⟨B, hB, -, rfl⟩; simpa using card_le_card hB⟩
    ⟨A, hA.trans (Icc_subset_Icc le_rfl ((Nat.pow_le_pow_right (by decide) (by omega)).trans
      (Nat.pow_log_le_self 2 hN0))), hsq, hc⟩
  have hlog : Real.log N ≤ (m + 1) * Real.log 2 := by
    have hR : (N : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) N).le
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) hR
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hm1 : (m : ℝ) + 1 ≤ 64 * (m / 32 : ℕ) := by exact_mod_cast (by omega : m + 1 ≤ 64 * (m / 32))
  have hkR : ((m / 32 : ℕ) : ℝ) ≤ Erdos1109.f N := by exact_mod_cast hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0)),
    abs_of_nonneg (by positivity)]
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num), show (0 : ℝ) ≤ m + 1 by positivity]
