import OMAStatements.S_oeis_a067611

-- Problem: A067611: Numbers of the form 6xy +- x +- y, where x, y are positive integers.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For m >= 1: m = 6xy +- x +- y (x, y >= 1) iff 6m - 1 or 6m + 1 is composite, since
(6x+1)(6y+1) = 6(6xy+x+y) + 1, (6x-1)(6y-1) = 6(6xy-x-y) + 1, (6x-1)(6y+1) = 6(6xy+x-y) - 1,
(6x+1)(6y-1) = 6(6xy-x+y) - 1, and every factor of a number prime to 6 is == +-1 (mod 6). The
twin prime pairs (p, p+2) with p <= 6N are (3, 5) and the pairs (6m-1, 6m+1) with 1 <= m <= N,
that is, the m <= N that are not terms. If N = a(j), exactly j terms are <= N, so
A071538(6N) = 1 + (N - j). This holds for every j >= 1, in particular for j = u(k). -/

namespace OMA.P_oeis_a067611

open OMA.S_oeis_a067611

theorem not_term_zero : ¬ IsTerm 0 := by
  rintro ⟨x, y, hx, hy, h | h | h | h⟩ <;> push_cast at h <;> nlinarith

theorem term_infinite : (setOf IsTerm).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  refine ⟨7 * N + 8, ?_, by omega⟩
  show IsTerm (7 * N + 8)
  refine ⟨N + 1, 1, by omega, le_refl 1, Or.inl ?_⟩
  push_cast
  ring

/-- A nontrivial factorization of a number == 1 or 5 (mod 6). -/
theorem factor_mod6 {n : ℕ} (h2 : 2 ≤ n) (hn : ¬ n.Prime) :
    ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ d * e = n := by
  obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 h2 hn
  obtain ⟨e, rfl⟩ := hd
  refine ⟨d, e, hd2, ?_, rfl⟩
  by_contra he
  interval_cases e <;> omega

theorem term_iff (m : ℕ) (hm : 1 ≤ m) :
    IsTerm m ↔ ¬ ((6 * m - 1).Prime ∧ (6 * m + 1).Prime) := by
  constructor
  · rintro ⟨x, y, hx, hy, h | h | h | h⟩ ⟨hp1, hp2⟩
    · have e : 6 * m + 1 = (6 * x + 1) * (6 * y + 1) := by
        zify; linear_combination 6 * h
      rw [e] at hp2
      exact Nat.not_prime_mul (by omega) (by omega) hp2
    · have e : 6 * m = (6 * (x - 1) + 5) * (6 * y + 1) + 1 := by
        zify [hx]; linear_combination 6 * h
      have e' : 6 * m - 1 = (6 * (x - 1) + 5) * (6 * y + 1) := by omega
      rw [e'] at hp1
      exact Nat.not_prime_mul (by omega) (by omega) hp1
    · have e : 6 * m = (6 * x + 1) * (6 * (y - 1) + 5) + 1 := by
        zify [hy]; linear_combination 6 * h
      have e' : 6 * m - 1 = (6 * x + 1) * (6 * (y - 1) + 5) := by omega
      rw [e'] at hp1
      exact Nat.not_prime_mul (by omega) (by omega) hp1
    · have e : 6 * m + 1 = (6 * (x - 1) + 5) * (6 * (y - 1) + 5) := by
        zify [hx, hy]; linear_combination 6 * h
      rw [e] at hp2
      exact Nat.not_prime_mul (by omega) (by omega) hp2
  · intro h
    by_cases h1 : (6 * m + 1).Prime
    · have h0 : ¬ (6 * m - 1).Prime := fun h0 => h ⟨h0, h1⟩
      obtain ⟨d, e, hd, he, hde⟩ := factor_mod6 (by omega) h0
      have hmod : (d % 6) * (e % 6) % 6 = 5 := by
        rw [← Nat.mul_mod, hde]; omega
      have hcases : (d % 6 = 1 ∧ e % 6 = 5) ∨ (d % 6 = 5 ∧ e % 6 = 1) := by
        have hr : d % 6 < 6 := Nat.mod_lt _ (by norm_num)
        have hs : e % 6 < 6 := Nat.mod_lt _ (by norm_num)
        generalize d % 6 = r at hmod hr ⊢
        generalize e % 6 = s at hmod hs ⊢
        interval_cases r <;> interval_cases s <;> omega
      rcases hcases with ⟨hd1, he5⟩ | ⟨hd5, he1⟩
      · -- d = 6x + 1, e = 6Y - 1: m = 6xY - x + Y
        refine ⟨d / 6, e / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have hd' : d = 6 * (d / 6) + 1 := by omega
        have he' : e = 6 * (e / 6) + 5 := by omega
        have hz : ((d * e : ℕ) : ℤ) = ((6 * m - 1 : ℕ) : ℤ) := by rw [hde]
        rw [hd', he'] at hz
        push_cast [Nat.cast_sub (show 1 ≤ 6 * m by omega)] at hz ⊢
        linarith
      · -- d = 6X - 1, e = 6y + 1: m = 6Xy + X - y
        refine ⟨d / 6 + 1, e / 6, by omega, by omega, Or.inr (Or.inl ?_)⟩
        have hd' : d = 6 * (d / 6) + 5 := by omega
        have he' : e = 6 * (e / 6) + 1 := by omega
        have hz : ((d * e : ℕ) : ℤ) = ((6 * m - 1 : ℕ) : ℤ) := by rw [hde]
        rw [hd', he'] at hz
        push_cast [Nat.cast_sub (show 1 ≤ 6 * m by omega)] at hz ⊢
        linarith
    · obtain ⟨d, e, hd, he, hde⟩ := factor_mod6 (by omega) h1
      have hmod : (d % 6) * (e % 6) % 6 = 1 := by
        rw [← Nat.mul_mod, hde]; omega
      have hcases : (d % 6 = 1 ∧ e % 6 = 1) ∨ (d % 6 = 5 ∧ e % 6 = 5) := by
        have hr : d % 6 < 6 := Nat.mod_lt _ (by norm_num)
        have hs : e % 6 < 6 := Nat.mod_lt _ (by norm_num)
        generalize d % 6 = r at hmod hr ⊢
        generalize e % 6 = s at hmod hs ⊢
        interval_cases r <;> interval_cases s <;> omega
      rcases hcases with ⟨hd1, he1⟩ | ⟨hd5, he5⟩
      · refine ⟨d / 6, e / 6, by omega, by omega, Or.inl ?_⟩
        have hd' : d = 6 * (d / 6) + 1 := by omega
        have he' : e = 6 * (e / 6) + 1 := by omega
        have hz : ((d * e : ℕ) : ℤ) = ((6 * m + 1 : ℕ) : ℤ) := by rw [hde]
        rw [hd', he'] at hz
        push_cast at hz ⊢
        linarith
      · refine ⟨d / 6 + 1, e / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have hd' : d = 6 * (d / 6) + 5 := by omega
        have he' : e = 6 * (e / 6) + 5 := by omega
        have hz : ((d * e : ℕ) : ℤ) = ((6 * m + 1 : ℕ) : ℤ) := by rw [hde]
        rw [hd', he'] at hz
        push_cast at hz ⊢
        linarith

/-- A prime p >= 5 with p + 2 prime is == 5 (mod 6). -/
theorem twin_mod6 {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (h5 : 5 ≤ p) : p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3' : (p + 2) % 3 ≠ 0 := fun h => by
    rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  rcases (by omega : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5)
    with h | h | h | h | h | h <;> omega

theorem twin_eq (N : ℕ) (hN : 1 ≤ N) :
    twinCount (6 * N) =
      ((Finset.Icc 1 N).filter (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)).card + 1 := by
  classical
  unfold twinCount
  have hset : (Finset.range (6 * N + 1)).filter (fun p => p.Prime ∧ (p + 2).Prime) =
      insert 3 (((Finset.Icc 1 N).filter
        (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)).image (fun m => 6 * m - 1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hpN, hp, hp2⟩
      by_cases h3 : p = 3
      · exact Or.inl h3
      · right
        have h5 : 5 ≤ p := by
          have := hp.two_le
          by_contra hlt
          interval_cases p
          · exact absurd hp2 (by norm_num)
          · exact h3 rfl
          · exact absurd hp (by norm_num)
        have hm := twin_mod6 hp hp2 h5
        refine ⟨(p + 1) / 6, ⟨⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
        · rw [show 6 * ((p + 1) / 6) - 1 = p by omega]; exact hp
        · rw [show 6 * ((p + 1) / 6) + 1 = p + 2 by omega]; exact hp2
    · rintro (rfl | ⟨m, ⟨⟨hm1, hmN⟩, hq1, hq2⟩, rfl⟩)
      · exact ⟨by omega, by norm_num, by norm_num⟩
      · refine ⟨by omega, hq1, ?_⟩
        rw [show 6 * m - 1 + 2 = 6 * m + 1 by omega]
        exact hq2
  have hinj : Set.InjOn (fun m => 6 * m - 1)
      (((Finset.Icc 1 N).filter (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hx hy
    simp only at hxy
    omega
  have hnot : 3 ∉ ((Finset.Icc 1 N).filter
      (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)).image (fun m => 6 * m - 1) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]
    intro m hm1 h
    obtain ⟨⟨h1, _⟩, _⟩ := hm1
    omega
  rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]

end OMA.P_oeis_a067611

open OMA.S_oeis_a067611 OMA.P_oeis_a067611 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067611.main := by
  classical
  intro k hk
  set j := k * (k + 1) / 4 with hj
  have hj1 : 1 ≤ j := by
    rw [hj]
    have : 2 * 3 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
    omega
  set N := a j with hN
  have hNterm : IsTerm N := Nat.nth_mem_of_infinite term_infinite (j - 1)
  have hcount : Nat.count IsTerm N = j - 1 := Nat.count_nth_of_infinite term_infinite (j - 1)
  have hcount1 : Nat.count IsTerm (N + 1) = j := by
    rw [Nat.count_succ, if_pos hNterm, hcount]
    omega
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at hNterm; exact absurd hNterm not_term_zero
    · exact h0
  -- terms in [1, N]
  have hterms : ((Finset.Icc 1 N).filter IsTerm).card = j := by
    rw [← hcount1, Nat.count_eq_card_filter_range]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hmN⟩, hm⟩; exact ⟨by omega, hm⟩
    · rintro ⟨hmN, hm⟩
      refine ⟨⟨?_, by omega⟩, hm⟩
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hm; exact absurd hm not_term_zero
      · exact h0
  have hnon : ((Finset.Icc 1 N).filter (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)) =
      (Finset.Icc 1 N).filter (fun m => ¬ IsTerm m) := by
    apply Finset.filter_congr
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [term_iff m hm.1, not_not]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := IsTerm)
  rw [hterms, Nat.card_Icc] at hsplit
  rw [twin_eq N hN1, hnon]
  have hle : j ≤ N := by omega
  push_cast
  omega
