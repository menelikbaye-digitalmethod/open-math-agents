import FormalConjectures.ErdosProblems.«288»

-- Reduction Erdos288.erdos_288.R6 of Erdős Problem 288
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Shorthand used in these comments only: Hsum a b is the block sum of 1/x over a ≤ x ≤ b; a
-- solution is 1 ≤ a ≤ b < c ≤ d with Hsum a b + Hsum c d equal to a natural number N; L = d - c + 1.
--
-- Settled inside this file, with no hypothesis:
--   * target_of_bounded: overlapping or nested intervals, the reversed order, and the passage
--     from a uniform bound on b to finiteness of the target set;
--   * Erdos288.short_lower_bounded: every solution with b - a ≤ d - c has b ≤ 3 * 2^21;
--   * wide_top_bounded: every solution with c < d, d - c < b - a and b < 2a has b ≤ 3 * 2^14 + 2;
--   * single_top_bounded: every solution with c = d and b < 2a has b ≤ 16;
--   * Erdos288.upper_len_K_bounded: for each fixed K, every solution with b ≤ K * L is bounded.
-- Left as hypotheses:
--   * H1: the upper block is a single integer c, and 2a ≤ b;
--   * H2: c < d, 2a ≤ b, and the upper block is short, K * L < b, for one constant K of your choice.
-- The lemmas below are the kernel-checked lemmas erdos_288_of_long, upper_len_K_bounded and
-- wide_top_bounded with their helpers. Their auxiliary definitions (the block sum, the solution
-- predicate, p-integrality, the prime count) are written out in full, because a reduction file
-- may contain no definition besides the hypotheses.
-- Sylvester–Schur part: P. Erdős, A theorem of Sylvester and Schur, J. London Math. Soc. 9 (1934),
-- 282–288, from the merged asset sw-7tq @ senamakel.

open scoped BigOperators

theorem den_eq_of_add_eq_int (q r : ℚ) (n : ℤ) (h : q + r = n) : q.den = r.den := by
  have hq : q = (n : ℚ) - r := by linarith
  rw [hq, sub_eq_add_neg, add_comm, Rat.add_intCast_den, Rat.den_neg_eq_den]

theorem den_eq_of_sol : ∀ a b c d N : ℕ,
    (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
    (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹).den = (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den := by
  intro a b c d N h
  exact den_eq_of_add_eq_int _ _ N (by exact_mod_cast h.2.2.2.2)

lemma padicValNat_den_of_val {p : ℕ} [hp : Fact p.Prime] (q : ℚ) (k : ℕ)
    (hq : padicValRat p q = -(k : ℤ)) : padicValNat p q.den = k := by
  have hdef : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hdef] at hq
  have hnum : padicValInt p q.num = 0 := by
    by_contra hne
    have h1 : 0 < padicValInt p q.num := Nat.pos_of_ne_zero hne
    have hden : 0 < padicValNat p q.den := by omega
    have hd1 : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat (p := p) (n := q.num.natAbs) h1
    have hd2 : p ∣ q.den := dvd_of_one_le_padicValNat hden
    have hcop := q.reduced
    have : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
    rw [hcop] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  rw [hnum] at hq
  omega

lemma two_adic_decomp (y : ℕ) (hy : y ≠ 0) :
    ∃ m, y = 2 ^ padicValNat 2 y * m ∧ ¬ 2 ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 y ∣ y)
  refine ⟨m, hm, ?_⟩
  rintro ⟨r, rfl⟩
  apply pow_succ_padicValNat_not_dvd (p := 2) hy
  exact ⟨r, by conv_lhs => rw [hm]
               ring⟩

lemma two_adic_max_unique (c d y z : ℕ) (hc : 1 ≤ c) (hy : y ∈ Finset.Icc c d)
    (hz : z ∈ Finset.Icc c d) (hyz : padicValNat 2 y = padicValNat 2 z)
    (hmax : ∀ w ∈ Finset.Icc c d, padicValNat 2 w ≤ padicValNat 2 y) : y = z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Finset.mem_Icc] at hy hz
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  obtain ⟨m, hm, hmo⟩ := two_adic_decomp y hy0
  obtain ⟨n, hn, hno⟩ := two_adic_decomp z hz0
  set k := padicValNat 2 y with hk
  rw [← hyz] at hn
  have hpos : 0 < 2 ^ k := by positivity
  have key : ∀ m n : ℕ, ¬ 2 ∣ m → ¬ 2 ∣ n → m < n → c ≤ 2 ^ k * m → 2 ^ k * n ≤ d → False := by
    intro m n hmo hno hlt h1 h2
    have he : 2 ∣ m + 1 := by omega
    obtain ⟨r, hr⟩ := he
    set w := 2 ^ k * (m + 1) with hw
    have hwmem : w ∈ Finset.Icc c d := by
      rw [Finset.mem_Icc]
      constructor
      · have : 2 ^ k * m ≤ 2 ^ k * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have : 2 ^ k * (m + 1) ≤ 2 ^ k * n := Nat.mul_le_mul_left _ (by omega)
        omega
    have hw0 : w ≠ 0 := by positivity
    have hdvd : 2 ^ (k + 1) ∣ w := ⟨r, by rw [hw, hr, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hw0).mp hdvd
    have := hmax w hwmem
    omega
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n hmo hno h (hm ▸ hy.1) (hn ▸ hz.2)).elim
    · exact h
    · exact (key n m hno hmo h (hn ▸ hz.1) (hm ▸ hy.2)).elim
  rw [hm, hn, hmn]

theorem two_adic_den_interval : ∀ c d : ℕ, 1 ≤ c → c ≤ d → ∃ y ∈ Finset.Icc c d,
    padicValNat 2 (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den = padicValNat 2 y ∧
      ∀ z ∈ Finset.Icc c d, padicValNat 2 z ≤ padicValNat 2 y := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (padicValNat 2) hne
  refine ⟨y, hy, ?_, hmax⟩
  set k := padicValNat 2 y with hk
  have hy1 : 1 ≤ y := le_trans hc (Finset.mem_Icc.mp hy).1
  set T := (Finset.Icc c d).erase y with hT
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹)
      = ((y : ℕ) : ℚ)⁻¹ + ∑ x ∈ T, ((x : ℚ))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hy]
  let F : ℕ → ℚ := fun i => ((max i 1 : ℕ) : ℚ)⁻¹
  have hFT : ∑ x ∈ T, ((x : ℚ))⁻¹ = ∑ x ∈ T, F x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : 1 ≤ x := le_trans hc (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)).1
    simp only [F, max_eq_left hx1]
  have hFy : F y = ((y : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hy1]
  have hvy : padicValRat 2 (((y : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat]
  have hFpos : ∀ i, 0 < F i := by
    intro i
    have : 1 ≤ max i 1 := le_max_right _ _
    simp only [F]; positivity
  have hypos : (0 : ℚ) < ((y : ℕ) : ℚ)⁻¹ := by
    have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy1
    positivity
  have hv : padicValRat 2 (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = -(k : ℤ) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hsplit, hTe, Finset.sum_empty, add_zero, hvy]
    have hlt : padicValRat 2 (F y) < padicValRat 2 (∑ i ∈ T, F i) := by
      apply padicValRat.lt_sum_of_lt hTne _ hFpos
      intro i hi
      have hiI := Finset.mem_erase.mp hi
      have hi1 : 1 ≤ i := le_trans hc (Finset.mem_Icc.mp hiI.2).1
      have hFi : F i = ((i : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hi1]
      rw [hFy, hFi, hvy, padicValRat.inv, padicValRat.of_nat]
      have hle := hmax i hiI.2
      have hneq : padicValNat 2 i ≠ k := by
        intro heq
        exact hiI.1 (two_adic_max_unique c d y i hc hy hiI.2 heq.symm hmax).symm
      have : padicValNat 2 i < k := lt_of_le_of_ne hle hneq
      omega
    have hTpos : 0 < ∑ i ∈ T, F i := Finset.sum_pos (fun i _ => hFpos i) hTne
    rw [hsplit, hFT, ← hvy]
    apply padicValRat.add_eq_of_lt (by positivity) hypos.ne' hTpos.ne'
    rw [← hFy]; exact hlt
  exact padicValNat_den_of_val _ k hv

lemma inv_den_le_of_pos (q : ℚ) (hq : 0 < q) : ((q.den : ℚ))⁻¹ ≤ q := by
  have hnum : (1 : ℤ) ≤ q.num := Rat.num_pos.mpr hq
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [inv_eq_one_div]
  conv_rhs => rw [← Rat.num_div_den q]
  apply div_le_div_of_nonneg_right _ hden.le
  exact_mod_cast hnum

lemma H_le (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) ≤ ((d - c + 1 : ℕ) : ℚ) / c := by
  have hcpos : (0 : ℚ) < c := by exact_mod_cast hc
  calc ∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹ ≤ ∑ _x ∈ Finset.Icc c d, ((c : ℚ))⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_Icc] at hx
        apply inv_anti₀ hcpos
        exact_mod_cast hx.1
    _ = ((d - c + 1 : ℕ) : ℚ) / c := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]
        congr 2
        omega

lemma H_pos' (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    0 < (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) := by
  apply Finset.sum_pos
  · intro x hx
    rw [Finset.mem_Icc] at hx
    have : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
    exact inv_pos.mpr this
  · exact ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩

theorem upper_le_L_den : ∀ a b c d N : ℕ,
    (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
    c ≤ (d - c + 1) * (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹).den := by
  intro a b c d N hS
  rw [den_eq_of_sol a b c d N hS]
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hc : 1 ≤ c := by omega
  have hpos := H_pos' c d hc hcd
  have h1 := inv_den_le_of_pos _ hpos
  have h2 := H_le c d hc hcd
  have hcpos : (0 : ℚ) < c := by exact_mod_cast hc
  have hDpos : (0 : ℚ) < (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den := by
    exact_mod_cast (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den_pos
  have h3 : ((∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den : ℚ)⁻¹ ≤ ((d - c + 1 : ℕ) : ℚ) / c :=
    h1.trans h2
  rw [inv_le_iff_one_le_mul₀ hDpos, div_mul_eq_mul_div, le_div_iff₀ hcpos, one_mul] at h3
  have : (c : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) * (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den := by
    linarith
  exact_mod_cast this

theorem two_pow_log_dvd_den : ∀ c d : ℕ, 1 ≤ c → c ≤ d →
    2 ^ (Nat.log 2 (d - c + 1)) ∣ (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := Nat.log 2 (d - c + 1) with hk
  have hpk : 2 ^ k ≤ d - c + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpos : 0 < 2 ^ k := by positivity
  set m := 2 ^ k * (d / 2 ^ k) with hm
  have hm1 : m ≤ d := Nat.mul_div_le d (2 ^ k)
  have hm2 : d < m + 2 ^ k := by
    have := Nat.lt_mul_div_succ d hpos
    rw [hm]; nlinarith
  have hmem : m ∈ Finset.Icc c d := Finset.mem_Icc.mpr ⟨by omega, hm1⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨y, hy, hv, hmax⟩ := two_adic_den_interval c d hc hcd
  have h1 : k ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm0).mp ⟨d / 2 ^ k, rfl⟩
  have h2 := hmax m hmem
  have hD0 : (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den ≠ 0 :=
    (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den_nz
  exact (padicValNat_dvd_iff_le hD0).mpr (by omega)

theorem block_len_lt_two_den : ∀ a b c d N : ℕ,
    (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
    d - c + 1 < 2 * (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹).den := by
  intro a b c d N hS
  rw [den_eq_of_sol a b c d N hS]
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hdvd := two_pow_log_dvd_den c d (by omega) hcd
  have hle := Nat.le_of_dvd (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹).den_pos hdvd
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d - c + 1)
  rw [pow_succ] at hlt
  omega

theorem upper_lt_den_sq : ∀ a b c d N : ℕ,
    (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
    d < 4 * (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹).den ^ 2 := by
  intro a b c d N hS
  have h1 := upper_le_L_den a b c d N hS
  have h2 := block_len_lt_two_den a b c d N hS
  have hcd := hS.2.2.2.1
  set D := (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹).den
  set L := d - c + 1 with hL
  have hdL : d + 1 = c + L := by omega
  have hD : 1 ≤ D := (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹).den_pos
  have h3 : c ≤ L * D := h1
  nlinarith

lemma pnat_Icc_sum_eq_H (u v : ℕ+) :
    (∑ x ∈ Set.Icc u v, ((x : ℚ))⁻¹) = ∑ x ∈ Finset.Icc (u : ℕ) (v : ℕ), ((x : ℚ))⁻¹ := by
  rw [Set.toFinset_Icc]
  rw [← PNat.map_subtype_embedding_Icc]
  exact (Finset.sum_map (Finset.Icc u v) (Function.Embedding.subtype _)
    (fun x : ℕ => ((x : ℚ))⁻¹)).symm

lemma S_of_sep (I : Fin 2 → ℕ+ × ℕ+)
    (hI : (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
      (∑ j, ∑ x ∈ Set.Icc (I j).1 (I j).2, (x⁻¹ : ℚ)) = n) ∧ (I 0).2 < (I 1).1) :
    ∃ N : ℕ, (1 ≤ ((I 0).1 : ℕ) ∧ ((I 0).1 : ℕ) ≤ ((I 0).2 : ℕ) ∧
      ((I 0).2 : ℕ) < ((I 1).1 : ℕ) ∧ ((I 1).1 : ℕ) ≤ ((I 1).2 : ℕ) ∧
      (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℚ))⁻¹)
        + (∑ x ∈ Finset.Icc ((I 1).1 : ℕ) ((I 1).2 : ℕ), ((x : ℚ))⁻¹) = (N : ℚ)) := by
  obtain ⟨hj, hsep⟩ := hI
  obtain ⟨h0, n, hn⟩ := hj 0
  obtain ⟨h1, -⟩ := hj 1
  refine ⟨(n : ℕ), (I 0).1.pos, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h0
  · exact_mod_cast hsep
  · exact_mod_cast h1
  · rw [Fin.sum_univ_two, pnat_Icc_sum_eq_H, pnat_Icc_sum_eq_H] at hn
    rw [hn]

theorem sep_finite_of_bounded :
    (∃ B, ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
      b ≤ B) →
    Set.Finite {I : Fin 2 → ℕ+ × ℕ+ | (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n:ℕ+,
      (∑ j, ∑ x ∈ Set.Icc (I j).1 (I j).2, (x⁻¹:ℚ)) = n) ∧ (I 0).2 < (I 1).1} := by
  rintro ⟨B, hB⟩
  set M : ℕ := (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).sup
    (fun p => (∑ x ∈ Finset.Icc p.1 p.2, ((x : ℚ))⁻¹).den) with hM
  set K : ℕ := B + 4 * M ^ 2 + 1 with hK
  have hKpos : 0 < K := by omega
  let k : ℕ+ := ⟨K, hKpos⟩
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 2 => Set.Iic (k, k))
    (fun _ => Set.finite_Iic _))
  intro I hI
  obtain ⟨N, hS⟩ := S_of_sep I hI
  have hb := hB _ _ _ _ _ hS
  have hab := hS.2.1
  have hbc := hS.2.2.1
  have hcd := hS.2.2.2.1
  have hd := upper_lt_den_sq _ _ _ _ _ hS
  have hDM : (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℚ))⁻¹).den ≤ M := by
    have hmem : (((I 0).1 : ℕ), ((I 0).2 : ℕ)) ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1) := by
      simp only [Finset.mem_product, Finset.mem_range]; omega
    exact Finset.le_sup (f := fun p : ℕ × ℕ => (∑ x ∈ Finset.Icc p.1 p.2, ((x : ℚ))⁻¹).den) hmem
  have hDM2 : 4 * (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℚ))⁻¹).den ^ 2
      ≤ 4 * M ^ 2 := by
    have := Nat.pow_le_pow_left hDM 2
    omega
  have hle : ∀ x : ℕ+, (x : ℕ) ≤ K → x ≤ k := fun x hx => by
    rw [← PNat.coe_le_coe]; exact hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  intro j
  fin_cases j
  · exact ⟨hle _ (by simp; omega), hle _ (by simp; omega)⟩
  · exact ⟨hle _ (by simp; omega), hle _ (by simp; omega)⟩

section inlinedPart

open Nat Finset

namespace SylvesterSchurOMA

lemma factorization_choose_eq_zero_of_third {p N k : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (h3 : N < 3 * p) (hsq : N < p ^ 2) (h2k : 2 * k ≤ N) :
    (N.choose k).factorization p = 0 := by
  have hkN : k ≤ N := by omega
  have hlog : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  rw [Nat.factorization_choose hp hkN hlog]
  have hk1 : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (N - k) % p = N - k - p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have : i = 1 := by omega
  subst this
  simp only [pow_one, hk1, hk2]
  omega

lemma choose_le_pow_primeCounting {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have hC : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
        apply Nat.pow_le_pow_right hN
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

lemma counting_bound {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N ^ k ≤ 2 ^ k * k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have h1 : (N + 1 - k) ^ k ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ 2 * (N + 1 - k) := by omega
  calc N ^ k ≤ (2 * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * N.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_pow_primeCounting hN (by omega) H))
    _ = 2 ^ k * k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by ring

lemma pc_mono {a b : ℕ} (h : a ≤ b) :
    ((Finset.range (a + 1)).filter Nat.Prime).card
      ≤ ((Finset.range (b + 1)).filter Nat.Prime).card := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

lemma choose_le_upper {N k : ℕ} (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card
      * 4 ^ (min k (N / 3)) := by
  have hN : 0 < N ∨ N = 0 := by omega
  rcases hN with hN | hN
  swap
  · subst hN
    have : k = 0 := by omega
    subst this
    show 1 ≤ 0 ^ ((Finset.range (Nat.sqrt 0 + 1)).filter Nat.Prime).card * 4 ^ (min 0 (0 / 3))
    decide
  set f := (N.choose k).factorization with hf
  set m := min k (N / 3) with hm
  rw [← Nat.prod_pow_factorization_choose N k (by omega),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (· ≤ Nat.sqrt N)]
  apply Nat.mul_le_mul
  · calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), (if p.Prime then N else 1) := by
          apply Finset.prod_le_prod'
          intro p _
          split_ifs with hp
          · exact Nat.pow_factorization_choose_le hN
          · simp [hf, Nat.factorization_eq_zero_of_not_prime _ hp]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime, N :=
          (Finset.prod_filter _ _).symm
      _ = N ^ (((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime).card :=
          Finset.prod_const _
      _ ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hN
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
  · calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N),
            (if p.Prime ∧ p ≤ m then p else 1) := by
          apply Finset.prod_le_prod'
          intro p hpS
          simp only [Finset.mem_filter, Finset.mem_range] at hpS
          have hp1 : 1 ≤ p := by have := hpS.2; omega
          have hsq : N < p ^ 2 := by
            have := Nat.sqrt_lt'.1 (show Nat.sqrt N < p by omega)
            exact this
          have hle1 : f p ≤ 1 := Nat.factorization_choose_le_one hsq
          rcases Nat.eq_zero_or_pos (f p) with h0 | hpos
          · rw [h0, pow_zero]; split_ifs
            · exact hp1
            · exact le_refl 1
          · have hne : (N.choose k).factorization p ≠ 0 := by rw [← hf]; omega
            have hp : p.Prime := by
              by_contra hnp
              exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
            have hdvd : p ∣ N.choose k := Nat.dvd_of_factorization_pos hne
            have hpk := H p hp hdvd
            have h3 : 3 * p ≤ N := by
              by_contra hlt
              have := factorization_choose_eq_zero_of_third hp hpk (by omega) hsq h2k
              rw [← hf] at this
              omega
            have hpm : p ≤ m := by
              rw [hm]; apply le_min hpk; omega
            have : f p = 1 := by omega
            rw [this, pow_one, if_pos ⟨hp, hpm⟩]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N)).filter
            (fun p => p.Prime ∧ p ≤ m), p := (Finset.prod_filter _ _).symm
      _ ≤ ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.2.1⟩
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_lt.le
      _ = primorial m := rfl
      _ ≤ 4 ^ m := primorial_le_four_pow m

lemma lower_bound {N k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ N) :
    4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * N.choose k := by
  have key : (2 * k).descFactorial k * N ^ k ≤ N.descFactorial k * (2 * k) ^ k := by
    have e1 : N ^ k = ∏ _i ∈ Finset.range k, N := by simp
    have e2 : (2 * k) ^ k = ∏ _i ∈ Finset.range k, (2 * k) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, e1, e2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, ha⟩ : ∃ a, 2 * k = a + i := ⟨2 * k - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = b + i := ⟨N - i, by omega⟩
    have hab : a ≤ b := by omega
    rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at key
  have key' := Nat.le_of_mul_le_mul_left key (Nat.factorial_pos k)
  have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  rw [Nat.centralBinom_eq_two_mul_choose] at h4
  calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k).choose k * N ^ k := Nat.mul_le_mul_right _ h4
    _ = 2 * k * ((2 * k).choose k * N ^ k) := by ring
    _ ≤ 2 * k * (N.choose k * (2 * k) ^ k) := Nat.mul_le_mul_left _ key'
    _ = 2 * k * (2 * k) ^ k * N.choose k := by ring

lemma pc_eq_count (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card = Nat.count Nat.Prime (x + 1) := by
  rw [Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) :
    3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k →
        3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

lemma not_large_region {N k : ℕ} (hk : 34 ≤ k) (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : N ^ 2 < (2 * k) ^ 3 := by
  by_contra hge'
  have hge := not_lt.1 hge'
  have hN : 0 < N := by omega
  have hc := counting_bound h2k hN H
  have h3 := three_pc_lt hk
  generalize ((Finset.range (k + 1)).filter Nat.Prime).card = pck at hc h3
  have hpk : pck ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - pck) * N ^ pck ≤ (2 * k) ^ k * N ^ pck := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ pck := hc
      _ ≤ 2 ^ k * k ^ k * N ^ pck := by gcongr
  have h2 : N ^ (k - pck) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - pck) ≤ (N ^ 2) ^ (k - pck) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - pck) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - pck)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
  have h7 := (Nat.pow_le_pow_iff_right (show 1 < 2 * k by omega)).1 h6
  omega

lemma poly1 : ∀ j ≥ 14, 48 * (j + 3) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 3) ^ 2 ≤ 2 * (j + 3) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly2 : ∀ j ≥ 14, 32 * (j + 4) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly3 : ∀ j ≥ 14, 128 * (j + 8) ^ 2 ≤ 4 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 8) ^ 2 ≤ 2 * (j + 8) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly4 : ∀ j ≥ 14, 8 * (3 * j + 6) ^ 4 ≤ 50625 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h16 : 16 * (3 * (j + 1) + 6) ≤ 17 * (3 * j + 6) := by omega
    have h4 := Nat.pow_le_pow_left h16 4
    rw [mul_pow, mul_pow] at h4
    norm_num at h4
    rw [e]
    generalize (3 * (j + 1) + 6) ^ 4 = y at h4 ⊢
    generalize (3 * j + 6) ^ 4 = x at h4 ih
    generalize 2 ^ j = P at ih ⊢
    omega

lemma five_pow (k : ℕ) : 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ k = 4 * q + t := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hq : (4 * q + t) / 4 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (4 ^ 4) ^ q ≤ (5 ^ 4) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((4 ^ 4) ^ q * 4 ^ t) = (2 ^ q * (4 ^ 4) ^ q) * 4 ^ t := by ring
    _ ≤ (5 ^ 4) ^ q * 5 ^ t := Nat.mul_le_mul h1 h2

lemma three_pow (k : ℕ) : 2 ^ (k / 2) * 2 ^ k ≤ 3 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 2 ∧ k = 2 * q + t := ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
  have hq : (2 * q + t) / 2 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (2 ^ 2) ^ q ≤ (3 ^ 2) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((2 ^ 2) ^ q * 2 ^ t) = (2 ^ q * (2 ^ 2) ^ q) * 2 ^ t := by ring
    _ ≤ (3 ^ 2) ^ q * 3 ^ t := Nat.mul_le_mul h1 h2

lemma aux_lin (j : ℕ) : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := by nlinarith

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

lemma middle_region {N k : ℕ} (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : False := by
  have hk' : 16384 ≤ k := by norm_num at hk; exact hk
  have hk0 : 0 < k := by omega
  have hN0 : 0 < N := by omega
  set j := Nat.log 2 k with hjdef
  have hj14 : 14 ≤ j := Nat.le_log_of_pow_le (by norm_num) hk
  have hjk : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set r := Nat.sqrt N with hrdef
  have hr2 : r ^ 2 ≤ N := Nat.sqrt_le' N
  have hr30 : 30 ≤ r := Nat.le_sqrt'.2 (by omega)
  set s := ((Finset.range (r + 1)).filter Nat.Prime).card with hsdef
  have hs : s ≤ 18 + r / 3 := by have := pc_wheel hr30; omega
  set L := Nat.log 2 N + 1 with hLdef
  have hNL : N < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) N
  have hLb : ∀ e, N < 2 ^ e → L ≤ e := fun e he => by
    have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) he
    omega
  have hup : 2 * k * N ^ s < 2 ^ (L * (s + 1)) := by
    have h1 : 2 * k < 2 ^ L := by omega
    have h2 : N ^ s ≤ (2 ^ L) ^ s := Nat.pow_le_pow_left hNL.le s
    calc 2 * k * N ^ s < 2 ^ L * (2 ^ L) ^ s :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hLs : L * (s + 1) ≤ 19 * L + L * r / 3 := by
    calc L * (s + 1) ≤ L * (19 + r / 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 19 * L + L * (r / 3) := by ring
      _ ≤ 19 * L + L * r / 3 := by
          have := Nat.mul_div_le_mul_div_assoc L r 3
          omega
  have fin : ∀ E, 2 ^ E ≤ 2 * k * N ^ s → L * (s + 1) ≤ E → False := fun E h1 h2 => by
    have h3 := lt_of_le_of_lt h1 hup
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hstar : 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) :=
    le_trans (lower_bound hk0 h2k) (Nat.mul_le_mul_left _ (choose_le_upper h2k H))
  have hb : N ^ k ≤ 2 * k * (2 * k) ^ k * N ^ s := by
    have hm4 : 4 ^ (min k (N / 3)) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have h1 : N ^ k * 4 ^ k ≤ (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by
      calc N ^ k * 4 ^ k = 4 ^ k * N ^ k := by ring
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) := hstar
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ k) := by gcongr
        _ = (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hkk : 0 < k ^ k := by positivity
  rcases lt_or_ge N (3 * k) with hN3 | hN3
  · have hL3 : L ≤ j + 3 := hLb _ (by
      have : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega)
    have hLr : 4 * (L * r) ≤ k := by
      have : (4 * (L * r)) ^ 2 ≤ k ^ 2 := by
        calc (4 * (L * r)) ^ 2 = 16 * L ^ 2 * r ^ 2 := by ring
          _ ≤ 16 * (j + 3) ^ 2 * (3 * k) := by gcongr; omega
          _ = 48 * (j + 3) ^ 2 * k := by ring
          _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly1 j hj14)
          _ ≤ k * k := Nat.mul_le_mul_right _ hjk
          _ = k ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
    have hL456 : 456 * L ≤ k := by have := poly1 j hj14; nlinarith
    rcases le_or_gt (2 * N) (5 * k) with h5 | h5
    · have hm : min k (N / 3) = N / 3 := min_eq_right (by omega)
      rw [hm] at hstar
      have h1 : 4 ^ k * N ^ k ≤ (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by
        calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (N / 3)) := hstar
          _ ≤ 2 * k * N ^ k * (N ^ s * 4 ^ (N / 3)) := by gcongr
          _ = (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by ring
      have h2 : 4 ^ k ≤ 2 * k * N ^ s * 4 ^ (N / 3) :=
        Nat.le_of_mul_le_mul_right h1 (by positivity)
      have h3 : 4 ^ (k - N / 3) * 4 ^ (N / 3) ≤ (2 * k * N ^ s) * 4 ^ (N / 3) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact h2
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have h5' : 2 ^ (2 * (k - N / 3)) ≤ 2 * k * N ^ s := by
        rw [pow_mul]; norm_num; exact h4
      apply fin _ h5'
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · have h1 : 5 ^ k * k ^ k ≤ (2 * k * 4 ^ k * N ^ s) * k ^ k := by
        calc 5 ^ k * k ^ k = (5 * k) ^ k := (mul_pow _ _ _).symm
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = (2 * k * 4 ^ k * N ^ s) * k ^ k := by rw [mul_pow, four_pow_eq]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 : 2 ^ (k / 4) * 4 ^ k ≤ (2 * k * N ^ s) * 4 ^ k := by
        calc 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := five_pow k
          _ ≤ 2 * k * 4 ^ k * N ^ s := h2
          _ = (2 * k * N ^ s) * 4 ^ k := by ring
      apply fin _ (Nat.le_of_mul_le_mul_right h3 (by positivity))
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
  · rcases lt_or_ge N (8 * k) with h8 | h8
    · have hL4 : L ≤ j + 4 := hLb _ (by
        have : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : 2 * (L * r) ≤ k := by
        have : (2 * (L * r)) ^ 2 ≤ k ^ 2 := by
          calc (2 * (L * r)) ^ 2 = 4 * L ^ 2 * r ^ 2 := by ring
            _ ≤ 4 * (j + 4) ^ 2 * (8 * k) := by gcongr; omega
            _ = 32 * (j + 4) ^ 2 * k := by ring
            _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly2 j hj14)
            _ ≤ k * k := Nat.mul_le_mul_right _ hjk
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL114 : 114 * L ≤ k := by have := poly2 j hj14; nlinarith
      have h1 : 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by
        calc 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ 3 ^ k * 2 ^ k * k ^ k := by
              gcongr; exact three_pow k
          _ = (6 * k) ^ k := by rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    rcases lt_or_ge N (128 * k) with h128 | h128
    · have hL8 : L ≤ j + 8 := hLb _ (by
        have : 2 ^ (j + 8) = 256 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : L * r ≤ 2 * k := by
        have : (L * r) ^ 2 ≤ (2 * k) ^ 2 := by
          calc (L * r) ^ 2 = L ^ 2 * r ^ 2 := by ring
            _ ≤ (j + 8) ^ 2 * (128 * k) := by gcongr; omega
            _ = 128 * (j + 8) ^ 2 * k := by ring
            _ ≤ 4 * 2 ^ j * k := Nat.mul_le_mul_right _ (poly3 j hj14)
            _ ≤ 4 * k * k := by gcongr
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL19 : 19 * L ≤ k := by have := poly3 j hj14; nlinarith
      have h1 : 4 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 4 ^ k * 2 ^ k * k ^ k = (8 * k) ^ k := by
              rw [mul_pow, show (8 : ℕ) = 4 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (2 * k) ≤ 2 * k * N ^ s := by rw [pow_mul]; norm_num; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · have hL6 : L ≤ 3 * j + 6 := hLb _ (by
        have e1 : (2 * k) ^ 3 < (2 ^ (j + 2)) ^ 3 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
          omega
        have e2 : (2 ^ (j + 2)) ^ 3 = 2 ^ (3 * j + 6) := by rw [← pow_mul]; ring_nf
        have e3 : N ≤ N ^ 2 := by nlinarith
        omega)
      have hLr : L * r ≤ 15 * k := by
        have : (L * r) ^ 4 ≤ (15 * k) ^ 4 := by
          calc (L * r) ^ 4 = L ^ 4 * (r ^ 2) ^ 2 := by ring
            _ ≤ (3 * j + 6) ^ 4 * N ^ 2 := by gcongr
            _ ≤ (3 * j + 6) ^ 4 * (2 * k) ^ 3 := by gcongr
            _ = 8 * (3 * j + 6) ^ 4 * k ^ 3 := by ring
            _ ≤ 50625 * 2 ^ j * k ^ 3 := Nat.mul_le_mul_right _ (poly4 j hj14)
            _ ≤ 50625 * k * k ^ 3 := by gcongr
            _ = (15 * k) ^ 4 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL38 : 38 * L ≤ k := by
        have h1 := poly1 j hj14
        have h2 : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := aux_lin j
        omega
      have h1 : 64 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 64 ^ k * 2 ^ k * k ^ k = (128 * k) ^ k := by
              rw [mul_pow, show (128 : ℕ) = 64 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left h128 k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (6 * k) ≤ 2 * k * N ^ s := by
        have e : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [e, ← pow_mul] at h3; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega

theorem sylvester_large (k N : ℕ) (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  by_contra hcon
  have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := fun p hp hd => by
    by_contra h
    exact hcon ⟨p, hp, by omega, hd⟩
  have hk34 : 34 ≤ k := le_trans (by norm_num) hk
  have hsm := not_large_region hk34 h2k H
  exact middle_region hk h2k hsm H

end SylvesterSchurOMA

end inlinedPart

namespace Erdos288NL2

lemma small_prime (N : ℕ) (h2 : 2 ≤ N) (hN : N < 65789) :
    ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p := by
  by_cases h3 : N < 3
  · exact ⟨2, by norm_num, by omega, by omega⟩
  by_cases h5 : N < 5
  · exact ⟨3, by norm_num, by omega, by omega⟩
  by_cases h7 : N < 7
  · exact ⟨5, by norm_num, by omega, by omega⟩
  by_cases h11 : N < 11
  · exact ⟨7, by norm_num, by omega, by omega⟩
  by_cases h17 : N < 17
  · exact ⟨11, by norm_num, by omega, by omega⟩
  by_cases h23 : N < 23
  · exact ⟨17, by norm_num, by omega, by omega⟩
  by_cases h31 : N < 31
  · exact ⟨23, by norm_num, by omega, by omega⟩
  by_cases h47 : N < 47
  · exact ⟨31, by norm_num, by omega, by omega⟩
  by_cases h71 : N < 71
  · exact ⟨47, by norm_num, by omega, by omega⟩
  by_cases h107 : N < 107
  · exact ⟨71, by norm_num, by omega, by omega⟩
  by_cases h157 : N < 157
  · exact ⟨107, by norm_num, by omega, by omega⟩
  by_cases h233 : N < 233
  · exact ⟨157, by norm_num, by omega, by omega⟩
  by_cases h349 : N < 349
  · exact ⟨233, by norm_num, by omega, by omega⟩
  by_cases h523 : N < 523
  · exact ⟨349, by norm_num, by omega, by omega⟩
  by_cases h773 : N < 773
  · exact ⟨523, by norm_num, by omega, by omega⟩
  by_cases h1153 : N < 1153
  · exact ⟨773, by norm_num, by omega, by omega⟩
  by_cases h1723 : N < 1723
  · exact ⟨1153, by norm_num, by omega, by omega⟩
  by_cases h2579 : N < 2579
  · exact ⟨1723, by norm_num, by omega, by omega⟩
  by_cases h3863 : N < 3863
  · exact ⟨2579, by norm_num, by omega, by omega⟩
  by_cases h5791 : N < 5791
  · exact ⟨3863, by norm_num, by omega, by omega⟩
  by_cases h8681 : N < 8681
  · exact ⟨5791, by norm_num, by omega, by omega⟩
  by_cases h13009 : N < 13009
  · exact ⟨8681, by norm_num, by omega, by omega⟩
  by_cases h19507 : N < 19507
  · exact ⟨13009, by norm_num, by omega, by omega⟩
  by_cases h29251 : N < 29251
  · exact ⟨19507, by norm_num, by omega, by omega⟩
  by_cases h43867 : N < 43867
  · exact ⟨29251, by norm_num, by omega, by omega⟩
  exact ⟨43867, by norm_num, by omega, by omega⟩

theorem syl_light (k N : ℕ) (hk : 1 ≤ k) (h2k : 2 * k ≤ N) (h3k : N < 3 * k) :
    ∃ p, p.Prime ∧ k < p ∧ ∃ x ∈ Finset.Icc (N - k + 1) N, p ∣ x := by
  rcases lt_or_ge k 16384 with hks | hkl
  · obtain ⟨p, hp, hpN, hlt⟩ := small_prime N (by omega) (by omega)
    exact ⟨p, hp, by omega, p, Finset.mem_Icc.mpr ⟨by omega, hpN⟩, dvd_refl p⟩
  · by_contra hcon
    have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := by
      intro p hp hd
      by_contra hpk
      apply hcon
      refine ⟨p, hp, by omega, ?_⟩
      have hdvd : p ∣ N.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_right hd _
      rw [Nat.descFactorial_eq_prod_range] at hdvd
      obtain ⟨i, hi, hpi⟩ := ((hp.prime).dvd_finsetProd_iff (fun i => N - i)).mp hdvd
      rw [Finset.mem_range] at hi
      exact ⟨N - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpi⟩
    have hsm : N ^ 2 < (2 * k) ^ 3 := by
      have h1 : N ^ 2 < (3 * k) ^ 2 := Nat.pow_lt_pow_left h3k (by norm_num)
      have h2 : (3 * k) ^ 2 ≤ (2 * k) ^ 3 := by nlinarith
      omega
    exact SylvesterSchurOMA.middle_region (by norm_num; omega) h2k hsm H

section engine

variable {p : ℕ} [hp : Fact p.Prime]

theorem lt_padicValRat_sum {F : ℕ → ℚ} {c : ℤ} :
    ∀ s : Finset ℕ, (∀ i ∈ s, 0 < F i) → (∀ i ∈ s, c < padicValRat p (F i)) →
      s.Nonempty → c < padicValRat p (∑ i ∈ s, F i) := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro _ _ hne; exact (hne.ne_empty rfl).elim
  | cons a S ha ih =>
    intro hpos h hne
    rw [Finset.cons_eq_insert] at hpos h ⊢
    rw [Finset.sum_insert ha]
    have hposS : ∀ i ∈ S, 0 < F i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have ha_pos : 0 < F a := hpos a (Finset.mem_insert_self a S)
    have ha_val : c < padicValRat p (F a) := h a (Finset.mem_insert_self a S)
    rcases S.eq_empty_or_nonempty with he | hS
    · rw [he, Finset.sum_empty, add_zero]; exact ha_val
    · have hSval : c < padicValRat p (∑ i ∈ S, F i) :=
        ih hposS (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS
      have hSpos : 0 < ∑ i ∈ S, F i := Finset.sum_pos hposS hS
      have hne0 : F a + ∑ i ∈ S, F i ≠ 0 := (add_pos ha_pos hSpos).ne'
      exact lt_of_lt_of_le (lt_min ha_val hSval) (padicValRat.min_le_padicValRat_add hne0)

theorem padicValRat_sum_of_unique_min {F : ℕ → ℚ} {s : Finset ℕ} {j : ℕ}
    (hj : j ∈ s) (hpos : ∀ i ∈ s, 0 < F i)
    (hmin : ∀ i ∈ s, i ≠ j → padicValRat p (F j) < padicValRat p (F i)) :
    padicValRat p (∑ i ∈ s, F i) = padicValRat p (F j) := by
  have hFj : F j ≠ 0 := (hpos j hj).ne'
  rw [← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase j s)]
  rcases (s.erase j).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, add_zero]
  · have hpos' : ∀ i ∈ s.erase j, 0 < F i := fun i hi => hpos i (Finset.mem_of_mem_erase hi)
    have hlt : padicValRat p (F j) < padicValRat p (∑ i ∈ s.erase j, F i) :=
      lt_padicValRat_sum (s.erase j) hpos'
        (fun i hi => hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) hne
    have hsum_pos : 0 < ∑ i ∈ s.erase j, F i := Finset.sum_pos hpos' hne
    exact padicValRat.add_eq_of_lt (add_pos_of_pos_of_nonneg (hpos j hj) hsum_pos.le).ne'
      hFj hsum_pos.ne' hlt

end engine

theorem eq_of_dvd_of_mem_Icc {lo hi D u v : ℕ} (hu : u ∈ Finset.Icc lo hi)
    (hv : v ∈ Finset.Icc lo hi) (_hD : 0 < D) (hshort : hi - lo < D)
    (hdu : D ∣ u) (hdv : D ∣ v) : u = v := by
  rw [Finset.mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have hsub : D ∣ v - u := Nat.dvd_sub hdv hdu
    have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega
  · have hsub : D ∣ u - v := Nat.dvd_sub hdu hdv
    have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega

lemma H_eq_window (a b u e : ℕ) (hu : u ≤ a) (he : b ≤ e) :
    (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹)
      = ∑ y ∈ Finset.Icc u e, (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc hu he)]

theorem overlap_contra (a b c d N p x : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d) (hint : max a c ≤ min b d)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (hx : x ∈ Finset.Icc (min a c) (max b d)) (hpx : p ∣ x)
    (huniq : ∀ y ∈ Finset.Icc (min a c) (max b d), y ≠ x → ¬ p ∣ y) : False := by
  set u := min a c with hu
  set e := max b d with he
  let F : ℕ → ℚ := fun y => (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) +
    (if y ∈ Finset.Icc c d then ((y : ℚ))⁻¹ else 0)
  have hsplit : (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹)
      = ∑ y ∈ Finset.Icc u e, F y := by
    rw [H_eq_window a b u e (by omega) (by omega), H_eq_window c d u e (by omega) (by omega),
      ← Finset.sum_add_distrib]
  have hF : ∀ y ∈ Finset.Icc u e, 0 < F y ∧ padicValRat p (F y) = -(padicValNat p y : ℤ) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hy0 : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
    have hinv : 0 < ((y : ℚ))⁻¹ := inv_pos.mpr hy0
    have hv : padicValRat p (((y : ℚ))⁻¹) = -(padicValNat p y : ℤ) := by
      rw [padicValRat.inv, padicValRat.of_nat]
    have h2 : padicValRat p (2 : ℚ) = 0 := by
      have : ((2 : ℕ) : ℚ) = (2 : ℚ) := by norm_num
      rw [← this, padicValRat.of_nat]
      have : ¬ p ∣ 2 := by
        intro h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      simp [padicValNat.eq_zero_of_not_dvd this]
    by_cases h1 : y ∈ Finset.Icc a b <;> by_cases h2' : y ∈ Finset.Icc c d
    · have : F y = 2 * ((y : ℚ))⁻¹ := by simp only [F, if_pos h1, if_pos h2']; ring
      rw [this, padicValRat.mul (by norm_num) hinv.ne', h2, hv, zero_add]
      exact ⟨by positivity, rfl⟩
    · have : F y = ((y : ℚ))⁻¹ := by simp only [F, if_pos h1, if_neg h2']; ring
      rw [this, hv]; exact ⟨hinv, rfl⟩
    · have : F y = ((y : ℚ))⁻¹ := by simp only [F, if_neg h1, if_pos h2']; ring
      rw [this, hv]; exact ⟨hinv, rfl⟩
    · exfalso
      simp only [Finset.mem_Icc, not_and_or, not_le] at h1 h2'
      omega
  have hx0 : x ≠ 0 := by rw [Finset.mem_Icc] at hx; omega
  have hvx : 1 ≤ padicValNat p x := one_le_padicValNat_of_dvd hx0 hpx
  have hval : padicValRat p (∑ y ∈ Finset.Icc u e, F y) = padicValRat p (F x) := by
    apply padicValRat_sum_of_unique_min hx (fun y hy => (hF y hy).1)
    intro y hy hyx
    rw [(hF x hx).2, (hF y hy).2, padicValNat.eq_zero_of_not_dvd (huniq y hy hyx)]
    simp only [Nat.cast_zero, neg_zero]
    omega
  rw [← hsplit, hsum, (hF x hx).2, padicValRat.of_nat] at hval
  omega

theorem overlap_le3 (a b c d N : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d)
    (hint : max a c ≤ min b d) (hN : 1 ≤ N)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) :
    max b d ≤ 3 := by
  by_contra hcon
  push_neg at hcon
  set u := min a c with hu
  set e := max b d with he
  rcases le_or_gt u (e / 2 + 1) with hA | hB
  · obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (e / 2) (by omega)
    haveI := Fact.mk hq
    refine overlap_contra a b c d N q q (by omega) ha hab hc hcd hint hsum
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (dvd_refl q) ?_
    intro y hy hyq hqy
    rw [Finset.mem_Icc] at hy
    obtain ⟨k, rfl⟩ := hqy
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · omega
      · exact hyq (by ring)
    · have : q * 2 ≤ q * k := Nat.mul_le_mul_left _ hk
      omega
  · set L := e - u + 1 with hL
    have h1 := H_le a b ha hab
    have h2 := H_le c d hc hcd
    rw [le_div_iff₀ (by exact_mod_cast ha)] at h1
    rw [le_div_iff₀ (by exact_mod_cast hc)] at h2
    have hp1 := (H_pos' a b ha hab).le
    have hp2 := (H_pos' c d hc hcd).le
    have hua : (u : ℚ) ≤ a := by exact_mod_cast (show u ≤ a by omega)
    have huc : (u : ℚ) ≤ c := by exact_mod_cast (show u ≤ c by omega)
    have hx1 : ((b - a + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast (show b - a + 1 ≤ L by omega)
    have hx2 : ((d - c + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast (show d - c + 1 ≤ L by omega)
    have hm1 := mul_le_mul_of_nonneg_left hua hp1
    have hm2 := mul_le_mul_of_nonneg_left huc hp2
    have hNq : (1 : ℚ) ≤ N := by exact_mod_cast hN
    have hu0 : (0 : ℚ) ≤ u := by positivity
    have hsz : (u : ℚ) ≤ 2 * L := by nlinarith
    have hsz' : u ≤ 2 * L := by exact_mod_cast hsz
    obtain ⟨p, hp, hLp, x, hx, hpx⟩ := syl_light L e (by omega) (by omega) (by omega)
    haveI := Fact.mk hp
    have hxI : x ∈ Finset.Icc u e := by
      rw [Finset.mem_Icc] at hx ⊢; omega
    refine overlap_contra a b c d N p x (by omega) ha hab hc hcd hint hsum hxI hpx ?_
    intro y hy hyx hpy
    exact hyx (eq_of_dvd_of_mem_Icc hy hxI hp.pos (by omega) hpy hpx)

end Erdos288NL2

open Erdos288NL2 in
theorem target_of_bounded :
    (∃ B, ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
      b ≤ B) → type_of% @Erdos288.erdos_288 := by
  intro hB
  have hsep := sep_finite_of_bounded hB
  show Set.Finite {I : Fin 2 → ℕ+ × ℕ+ | ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n}
  let sw : (Fin 2 → ℕ+ × ℕ+) → (Fin 2 → ℕ+ × ℕ+) := fun I => I ∘ Equiv.swap 0 1
  have hsw0 : ∀ I, sw I 0 = I 1 := fun I => by simp [sw]
  have hsw1 : ∀ I, sw I 1 = I 0 := fun I => by simp [sw]
  have hswsw : ∀ I, sw (sw I) = I := fun I => by
    funext j; fin_cases j <;> simp [sw]
  have hbox := Set.Finite.pi (t := fun _ : Fin 2 => Set.Iic ((3 : ℕ+), (3 : ℕ+)))
    (fun _ => Set.finite_Iic _)
  refine ((hsep.union (hsep.image sw)).union hbox).subset ?_
  intro I hI
  rcases lt_or_ge (I 0).2 (I 1).1 with h01 | h01
  · exact Or.inl (Or.inl ⟨hI, h01⟩)
  rcases lt_or_ge (I 1).2 (I 0).1 with h10 | h10
  · refine Or.inl (Or.inr ⟨sw I, ⟨fun j => ?_, ?_⟩, hswsw I⟩)
    · obtain ⟨n, hn⟩ := (hI 0).2
      refine ⟨?_, n, ?_⟩
      · fin_cases j
        · simpa [hsw0] using (hI 1).1
        · simpa [hsw1] using (hI 0).1
      · rw [Fin.sum_univ_two, hsw0, hsw1, add_comm, ← Fin.sum_univ_two (f := fun j =>
          ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ))]
        exact hn
    · rw [hsw0, hsw1]; exact h10
  · right
    obtain ⟨h0, n, hn⟩ := hI 0
    have h1 := (hI 1).1
    rw [Fin.sum_univ_two, pnat_Icc_sum_eq_H, pnat_Icc_sum_eq_H] at hn
    have h0' : ((I 0).1 : ℕ) ≤ ((I 0).2 : ℕ) := by exact_mod_cast h0
    have h1' : ((I 1).1 : ℕ) ≤ ((I 1).2 : ℕ) := by exact_mod_cast h1
    have h01' : ((I 1).1 : ℕ) ≤ ((I 0).2 : ℕ) := by exact_mod_cast h01
    have h10' : ((I 0).1 : ℕ) ≤ ((I 1).2 : ℕ) := by exact_mod_cast h10
    have hle := overlap_le3 ((I 0).1 : ℕ) ((I 0).2 : ℕ) ((I 1).1 : ℕ) ((I 1).2 : ℕ) (n : ℕ)
      (I 0).1.pos h0' (I 1).1.pos h1' (by omega) n.pos hn
    have hle3 : ∀ x : ℕ+, (x : ℕ) ≤ 3 → x ≤ 3 := fun x hx => by
      rw [← PNat.coe_le_coe]; exact hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
    intro j
    fin_cases j
    · exact ⟨hle3 _ (by simp; omega), hle3 _ (by simp; omega)⟩
    · exact ⟨hle3 _ (by simp; omega), hle3 _ (by simp; omega)⟩

namespace Erdos288

lemma H_pos_nl2 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

lemma H_le_card_div_nl2 (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have ha0 : (0:ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ := by
    intro x hx
    have hx1 : a ≤ x := (Finset.mem_Icc.mp hx).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast hx1)
  calc (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹)
      ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ := Finset.sum_le_sum hterm
    _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
          rw [Nat.card_Icc, div_eq_mul_inv]

theorem short_lower_len_third :
    ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
      b - a ≤ d - c → b ≤ 3 * (d - c + 1) := by
  intro a b c d N hS hlen
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  by_contra hcon
  have hbN : 3 * (d - c + 1) < b := Nat.lt_of_not_le hcon
  have hc1 : 1 ≤ c := by omega
  have hLpos : 0 < d - c + 1 := by omega
  have hell : b - a + 1 ≤ d - c + 1 := by omega
  have hb : 3 * (d - c + 1) + 1 ≤ b := by omega
  clear hbN
  have ha2 : 2 * (d - c + 1) + 2 ≤ a := by
    have hs : b - (b - a) = a := Nat.sub_sub_self hab
    have h1 : 3 * (d - c + 1) + 1 - (b - a) ≤ b - (b - a) :=
      Nat.sub_le_sub_right hb (b - a)
    omega
  have hc2 : 3 * (d - c + 1) + 2 ≤ c := by omega
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc1
  have hstart : (b - a + 1 : ℕ) = b + 1 - a := by omega
  have hend : (d - c + 1 : ℕ) = d + 1 - c := by omega
  have hUpper : (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) ≤ (1 : ℚ) / 2 := by
    have hle := H_le_card_div_nl2 a b ha
    have hstep : ((b + 1 - a : ℕ) : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) := by
      have : b + 1 - a = b - a + 1 := by omega
      rw [this]
      exact_mod_cast hell
    have hdiv : ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) :=
      div_le_div_of_nonneg_right hstep (le_of_lt ha0)
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) ≤ (1 : ℚ) / 2 := by
      rw [div_le_iff₀ ha0]
      have ha2' : 2 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (a : ℚ) := by exact_mod_cast ha2
      linarith
    linarith
  have hUpper2 : (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) ≤ (1 : ℚ) / 3 := by
    have hle := H_le_card_div_nl2 c d hc1
    have hstep : ((d + 1 - c : ℕ) : ℚ) = ((d - c + 1 : ℕ) : ℚ) := by
      have : d + 1 - c = d - c + 1 := by omega
      rw [this]
    rw [hstep] at hle
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (c : ℚ) ≤ (1 : ℚ) / 3 := by
      rw [div_le_iff₀ hc0]
      have hc2' : 3 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (c : ℚ) := by exact_mod_cast hc2
      linarith
    linarith
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    rw [← hsum]
    have hp1 := H_pos_nl2 a b ha hab
    have hp2 := H_pos_nl2 c d hc1 hcd
    linarith
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hne : N ≠ 0 := by
      intro h0
      rw [h0] at hNpos
      norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hNsmall : (N : ℚ) ≤ 5 / 6 := by
    rw [← hsum]
    linarith
  linarith

namespace NL5

open Finset

lemma PI_add {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q + r).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd q r)) with h1 | h1
  exacts [hq h1, hr h1]

lemma PI_neg {p : ℕ} {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (-q).den := by
  rwa [Rat.neg_den]

lemma PI_sub {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q - r).den := by
  rw [sub_eq_add_neg]; exact PI_add hp hq (PI_neg hr)

lemma PI_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ ((n : ℚ)).den := by
  rw [Rat.den_natCast]; exact hp.not_dvd_one

lemma PI_inv {p : ℕ} (hp : p.Prime) {z : ℕ} (hz : ¬ p ∣ z) : ¬ p ∣ ((z : ℚ)⁻¹).den := by
  rw [Rat.inv_natCast_den]
  split_ifs
  · exact hp.not_dvd_one
  · exact hz

lemma PI_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ z ∈ s, ¬ p ∣ z) :
    ¬ p ∣ (∑ z ∈ s, (z : ℚ)⁻¹).den := by
  induction s using Finset.induction_on with
  | empty => simpa using PI_nat hp 0
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    exact PI_add hp (PI_inv hp (hs z (mem_insert_self z s)))
      (ih fun w hw => hs w (mem_insert_of_mem hw))

lemma H_split {lo hi y : ℕ} (hy : y ∈ Icc lo hi) :
    (∑ x ∈ Icc lo hi, ((x : ℚ))⁻¹) = (y : ℚ)⁻¹ + ∑ z ∈ (Icc lo hi).erase y, (z : ℚ)⁻¹ :=
  (Finset.add_sum_erase _ _ hy).symm

theorem matching {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (hp : p.Prime)
    (hy : y ∈ Icc c d) (hpy : p ∣ y) (huy : ∀ z ∈ Icc c d, p ∣ z → z = y)
    (hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂) :
    ∃ x ∈ Icc a b, p ∣ x ∧ p ^ 2 ∣ x + y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hy0 : 0 < y := by rw [mem_Icc] at hy; omega
  have hR : ¬ p ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den := by
    apply PI_sum hp
    intro z hz hpz
    exact (Finset.ne_of_mem_erase hz) (huy z (Finset.mem_of_mem_erase hz) hpz)
  rw [H_split hy] at hsum
  by_cases hx : ∃ x ∈ Icc a b, p ∣ x
  · obtain ⟨x, hx, hpx⟩ := hx
    refine ⟨x, hx, hpx, ?_⟩
    have hx0 : 0 < x := by rw [mem_Icc] at hx; omega
    have hA : ¬ p ∣ (∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹).den := by
      apply PI_sum hp
      intro z hz hpz
      exact (Finset.ne_of_mem_erase hz) (hux z (Finset.mem_of_mem_erase hz) x hx hpz hpx)
    rw [H_split hx] at hsum
    set q : ℚ := (x : ℚ)⁻¹ + (y : ℚ)⁻¹ with hq
    have hqPI : ¬ p ∣ q.den := by
      have : q = (N : ℚ) - ∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by rw [hq]; linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hqxy : q * ((x : ℚ) * y) = (x : ℚ) + y := by
      rw [hq]; field_simp; ring
    have hint : (q.num : ℤ) * ((x * y : ℕ) : ℤ) = ((x + y : ℕ) : ℤ) * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have h2 : ((q.num : ℤ) : ℚ) * ((x * y : ℕ) : ℚ) = ((x + y : ℕ) : ℚ) * (q.den : ℚ) := by
        rw [h1]; push_cast; rw [mul_right_comm, hqxy]
      exact_mod_cast h2
    have hpxy : p ^ 2 ∣ x * y := by rw [pow_two]; exact Nat.mul_dvd_mul hpx hpy
    have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ (((x + y) * q.den : ℕ) : ℤ) := by
      rw [Nat.cast_mul, ← hint]
      exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpxy) _
    have hN : p ^ 2 ∣ (x + y) * q.den := Int.natCast_dvd_natCast.mp hZ
    have hcop : Nat.Coprime (p ^ 2) q.den :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hqPI)
    exact hcop.dvd_of_dvd_mul_right hN
  · push Not at hx
    have hA : ¬ p ∣ (∑ x ∈ Icc a b, ((x : ℚ))⁻¹).den := PI_sum hp _ hx
    have hinv : ¬ p ∣ ((y : ℚ)⁻¹).den := by
      have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Icc a b, ((x : ℚ))⁻¹)
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    exfalso
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hy0.ne']
    exact hpy

lemma uniq_of_short {lo hi p u v : ℕ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hshort : hi - lo < p) (hdu : p ∣ u) (hdv : p ∣ v) : u = v := by
  rw [mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdv hdu) (by omega)
    omega
  · have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdu hdv) (by omega)
    omega

lemma upper_start {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) :
    d - c + 1 < c := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  have hpy : p ∈ Icc c d := mem_Icc.mpr ⟨by omega, by omega⟩
  have huy : ∀ z ∈ Icc c d, p ∣ z → z = p := by
    intro z hz hpz
    rw [mem_Icc] at hz
    obtain ⟨m, rfl⟩ := hpz
    rcases m with _ | _ | m
    · omega
    · simp
    · have h2 : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
      omega
  have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ _ hp1 _
    rw [mem_Icc] at hx₁
    have := Nat.le_of_dvd (by omega) hp1
    omega
  obtain ⟨x, hx, hpx, -⟩ := matching hS' hp hpy dvd_rfl huy hux
  rw [mem_Icc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

lemma prime_dvd_block {d L q : ℕ} (hq : q.Prime) (hLd : L ≤ d) (h : q ∣ d.descFactorial L) :
    ∃ y ∈ Icc (d + 1 - L) d, q ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  rw [mem_range] at hi
  exact ⟨d - i, mem_Icc.mpr ⟨by omega, by omega⟩, hqi⟩

lemma sq_dvd_term {d L q y : ℕ} (hq : q.Prime) (hLd : L ≤ d) (hy : y ∈ Icc (d + 1 - L) d)
    (huy : ∀ z ∈ Icc (d + 1 - L) d, q ∣ z → z = y) (h : q ^ 2 ∣ d.descFactorial L) :
    q ^ 2 ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  have hy' := mem_Icc.mp hy
  have hi0 : d - y ∈ range L := by rw [mem_range]; omega
  rw [← Finset.mul_prod_erase _ _ hi0] at h
  have hdy : d - (d - y) = y := by omega
  rw [hdy] at h
  refine (Nat.Coprime.pow_left 2 ?_).dvd_of_dvd_mul_right h
  apply Nat.Coprime.prod_right
  intro i hi
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hqi
  have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hne := Finset.ne_of_mem_erase hi
  have := huy (d - i) (mem_Icc.mpr ⟨by omega, by omega⟩) hqi
  omega

lemma choose_le {d L B : ℕ} (hd : 0 < d) (hLd : L ≤ d)
    (hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L → q ≤ B ∧ ¬ q ^ 2 ∣ d.choose L) :
    d.choose L ≤ d ^ ((range (L + 1)).filter Nat.Prime).card * 4 ^ B := by
  set C := d.choose L with hCdef
  have hC : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hfac : C = ∏ q ∈ C.primeFactors, q ^ C.factorization q :=
    (Nat.prod_factorization_pow_eq_self hC).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (· ≤ L)]
  apply Nat.mul_le_mul
  · calc ∏ q ∈ C.primeFactors with q ≤ L, q ^ C.factorization q
        ≤ ∏ _q ∈ C.primeFactors.filter (· ≤ L), d :=
          Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le hd
      _ = d ^ (C.primeFactors.filter (· ≤ L)).card := Finset.prod_const _
      _ ≤ d ^ ((range (L + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq.1⟩
  · calc ∏ q ∈ C.primeFactors with ¬ q ≤ L, q ^ C.factorization q
        ≤ ∏ q ∈ C.primeFactors with ¬ q ≤ L, q := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqp := Nat.prime_of_mem_primeFactors hq.1
          have hqd := Nat.dvd_of_mem_primeFactors hq.1
          have hle1 : C.factorization q ≤ 1 := by
            by_contra hcon
            have h2 : 2 ≤ C.factorization q := by omega
            exact (hrough q hqp (by omega) hqd).2
              ((hqp.pow_dvd_iff_le_factorization hC).mpr h2)
          calc q ^ C.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hqp.pos hle1
            _ = q := pow_one q
      _ ≤ ∏ q ∈ (range (B + 1)).filter Nat.Prime, q := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            have hqp := Nat.prime_of_mem_primeFactors hq.1
            have hqd := Nat.dvd_of_mem_primeFactors hq.1
            exact ⟨Finset.mem_range.mpr (by
              have := (hrough q hqp (by omega) hqd).1; omega), hqp⟩
          · intro q hq _
            exact (Finset.mem_filter.mp hq).2.one_lt.le
      _ = primorial B := rfl
      _ ≤ 4 ^ B := primorial_le_four_pow B

theorem upper_len_small
    (hSS : ∀ k N : ℕ, 2 ^ 14 ≤ k → 2 * k ≤ N → ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k)
    (hpc : ∀ k : ℕ, 34 ≤ k → 3 * ((range (k + 1)).filter Nat.Prime).card < k)
    {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (hlen : b - a ≤ d - c) : d - c + 1 < 2 ^ 21 := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hcL := upper_start hS'
  have hb3 := short_lower_len_third a b c d N hS' hlen
  set L := d - c + 1 with hLdef
  by_contra hL
  push Not at hL
  have hLd : L ≤ d := by omega
  have hc' : d + 1 - L = c := by omega
  have hd0 : 0 < d := by omega
  have huniq_up : ∀ q y, L < q → y ∈ Icc c d → q ∣ y → ∀ z ∈ Icc c d, q ∣ z → z = y :=
    fun q y hq hy hqy z hz hqz => uniq_of_short hz hy (by omega) hqz hqy
  have huniq_low : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ :=
    fun q hq x₁ h1 x₂ h2 hq1 hq2 => uniq_of_short h1 h2 (by omega) hq1 hq2
  have hmatch : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      ∃ y ∈ Icc c d, q ∣ y ∧ ∃ x ∈ Icc a b, q ∣ x ∧ q ^ 2 ∣ x + y := by
    intro q hq hqL hqC
    have hqD : q ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hqC _
    obtain ⟨y, hy, hqy⟩ := prime_dvd_block hq hLd hqD
    rw [hc'] at hy
    obtain ⟨x, hx, hqx, hsq⟩ :=
      matching hS' hq hy hqy (huniq_up q y hqL hy hqy) (huniq_low q hqL)
    exact ⟨y, hy, hqy, x, hx, hqx, hsq⟩
  obtain ⟨p, hp, hpL, hpC⟩ := hSS L d (le_trans (by norm_num) hL) (by omega)
  obtain ⟨y, hy, -, x, hx, -, hsq⟩ := hmatch p hp hpL hpC
  have hxy : p ^ 2 ≤ x + y := Nat.le_of_dvd (by rw [mem_Icc] at hy; omega) hsq
  have hp2 : (L + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpL _
  rw [mem_Icc] at hx hy
  have hsqL : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
  have hc2 : L ^ 2 ≤ 2 * c := by
    have : x + y + 2 ≤ 2 * c + L := by omega
    linarith
  have hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      q ≤ 3 * L ∧ ¬ q ^ 2 ∣ d.choose L := by
    intro q hq hqL hqC
    obtain ⟨y', hy', hqy', x', hx', hqx', hsq'⟩ := hmatch q hq hqL hqC
    have hx'' := mem_Icc.mp hx'
    have hqx : q ≤ x' := Nat.le_of_dvd (by omega) hqx'
    refine ⟨by omega, ?_⟩
    intro hq2
    have hq2D : q ^ 2 ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hq2 _
    have hy'' : y' ∈ Icc (d + 1 - L) d := by rw [hc']; exact hy'
    have hq2y : q ^ 2 ∣ y' :=
      sq_dvd_term hq hLd hy'' (by rw [hc']; exact huniq_up q y' hqL hy' hqy') hq2D
    have hq2x : q ^ 2 ∣ x' := (Nat.dvd_add_left hq2y).mp hsq'
    have h1 := Nat.le_of_dvd (by omega) hq2x
    have h2 : (L + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqL _
    have h3 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    have h4 : x' ≤ 3 * L := by omega
    linarith
  have hC := choose_le hd0 hLd hrough
  set s := ((range (L + 1)).filter Nat.Prime).card with hs
  have hs3 : 3 * s < L := hpc L (by omega)
  have hlow : c ^ L ≤ L ^ L * d.choose L := by
    have h1 := Nat.pow_sub_le_descFactorial d L
    rw [hc', Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow L))
  have hmain : c ^ L ≤ L ^ L * (d ^ s * 4 ^ (3 * L)) :=
    hlow.trans (Nat.mul_le_mul_left _ hC)
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = 4 := ⟨4, rfl⟩
  rw [← hF] at hmain
  have hcube : (c ^ 3) ^ L ≤ (L ^ 3 * d * F ^ 9) ^ L := by
    calc (c ^ 3) ^ L = (c ^ L) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (L ^ L * (d ^ s * F ^ (3 * L))) ^ 3 := Nat.pow_le_pow_left hmain 3
      _ = (L ^ 3) ^ L * d ^ (3 * s) * (F ^ 9) ^ L := by ring_nf
      _ ≤ (L ^ 3) ^ L * d ^ L * (F ^ 9) ^ L := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right hd0 hs3.le
      _ = (L ^ 3 * d * F ^ 9) ^ L := by rw [mul_pow, mul_pow]
  have hc3 : c ^ 3 ≤ L ^ 3 * d * 4 ^ 9 := by
    have := (Nat.pow_le_pow_iff_left (by omega)).mp hcube
    rw [hF] at this; exact this
  have hd2 : d < 2 * c := by omega
  have hL3 : 0 < L ^ 3 := by positivity
  have e1 : c * c ^ 2 < c * (L ^ 3 * 2 ^ 19) := by
    have : L ^ 3 * d * 4 ^ 9 < L ^ 3 * (2 * c) * 4 ^ 9 := by
      have := Nat.mul_lt_mul_of_pos_left hd2 hL3
      omega
    calc c * c ^ 2 = c ^ 3 := by ring
      _ < L ^ 3 * (2 * c) * 4 ^ 9 := lt_of_le_of_lt hc3 this
      _ = c * (L ^ 3 * 2 ^ 19) := by ring
  have e2 : c ^ 2 < L ^ 3 * 2 ^ 19 := Nat.lt_of_mul_lt_mul_left e1
  have e3 : L ^ 3 * L < L ^ 3 * 2 ^ 21 := by
    calc L ^ 3 * L = (L ^ 2) ^ 2 := by ring
      _ ≤ (2 * c) ^ 2 := Nat.pow_le_pow_left hc2 2
      _ = 4 * c ^ 2 := by ring
      _ < 4 * (L ^ 3 * 2 ^ 19) := by omega
      _ = L ^ 3 * 2 ^ 21 := by ring
  have := Nat.lt_of_mul_lt_mul_left e3
  omega

end NL5

theorem short_lower_bounded :
    ∃ B, ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
      b - a ≤ d - c → b ≤ B := by
  refine ⟨3 * 2 ^ 21, ?_⟩
  intro a b c d N hS hlen
  have h1 := short_lower_len_third a b c d N hS hlen
  have h2 := NL5.upper_len_small
    (fun k M hk h2k => SylvesterSchurOMA.sylvester_large k M hk h2k)
    (fun k hk => SylvesterSchurOMA.three_pc_lt hk) hS hlen
  omega

end Erdos288

theorem erdos_288_of_long :
    (∃ B, ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
      d - c < b - a → b ≤ B) →
      type_of% @Erdos288.erdos_288 := by
  rintro ⟨B₁, hB₁⟩
  obtain ⟨B₂, hB₂⟩ := Erdos288.short_lower_bounded
  apply target_of_bounded
  refine ⟨max B₁ B₂, fun a b c d N hS => ?_⟩
  by_cases h : d - c < b - a
  · exact le_trans (hB₁ a b c d N hS h) (le_max_left _ _)
  · exact le_trans (hB₂ a b c d N hS (Nat.le_of_not_lt h)) (le_max_right _ _)

namespace Erdos288

namespace NLK

open Finset

lemma partner_PI {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (hp : p.Prime)
    (hy : y ∈ Icc c d) (huy : ∀ z ∈ Icc c d, p ∣ z → z = y) :
    ¬ p ∣ (∑ x ∈ (Icc a b).filter (fun x => p ∣ x), (x : ℚ)⁻¹ + (y : ℚ)⁻¹).den := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hR : ¬ p ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den := by
    apply NL5.PI_sum hp
    intro z hz hpz
    exact (Finset.ne_of_mem_erase hz) (huy z (Finset.mem_of_mem_erase hz) hpz)
  have hA : ¬ p ∣ (∑ x ∈ (Icc a b).filter (fun x => ¬ p ∣ x), (x : ℚ)⁻¹).den := by
    apply NL5.PI_sum hp
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  rw [NL5.H_split hy] at hsum
  have hsplit : (∑ x ∈ Icc a b, ((x : ℚ))⁻¹)
      = ∑ x ∈ (Icc a b).filter (fun x => p ∣ x), (x : ℚ)⁻¹
      + ∑ x ∈ (Icc a b).filter (fun x => ¬ p ∣ x), (x : ℚ)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit] at hsum
  have : (∑ x ∈ (Icc a b).filter (fun x => p ∣ x), (x : ℚ)⁻¹ + (y : ℚ)⁻¹)
      = (N : ℚ) - ∑ x ∈ (Icc a b).filter (fun x => ¬ p ∣ x), (x : ℚ)⁻¹
        - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
  rw [this]
  exact NL5.PI_sub hp (NL5.PI_sub hp (NL5.PI_nat hp N) hA) hR

lemma core_dvd {p D t : ℕ} (hp : p.Prime) (X : Finset ℕ) (ht : 0 < t)
    (hX : ∀ x ∈ X, p ∣ x ∧ 0 < x / p ∧ x / p ∣ D)
    (hPI : ¬ p ∣ (∑ x ∈ X, (x : ℚ)⁻¹ + ((p * t : ℕ) : ℚ)⁻¹).den) :
    p ∣ (∑ x ∈ X, D / (x / p)) * t + D := by
  set r : ℚ := ∑ x ∈ X, (x : ℚ)⁻¹ + ((p * t : ℕ) : ℚ)⁻¹ with hr
  set A : ℕ := ∑ x ∈ X, D / (x / p) with hA
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hterm : ∀ x ∈ X, (x : ℚ)⁻¹ * ((p : ℚ) * D * t) = ((D / (x / p) : ℕ) : ℚ) * t := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hX x hx
    obtain ⟨m, rfl⟩ := h1
    have hm : (p * m) / p = m := Nat.mul_div_cancel_left m hp.pos
    rw [hm] at h2 h3 ⊢
    rw [Nat.cast_div h3 (by exact_mod_cast h2.ne')]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast
    field_simp
  have hAq : (A : ℚ) * t = ∑ x ∈ X, (x : ℚ)⁻¹ * ((p : ℚ) * D * t) := by
    rw [Finset.sum_congr rfl hterm, hA, Nat.cast_sum, Finset.sum_mul]
  have hkey : r * ((p : ℚ) * D * t) = ((A * t + D : ℕ) : ℚ) := by
    rw [hr, add_mul, Finset.sum_mul, ← hAq]
    push_cast
    field_simp
  have hint : (r.num : ℤ) * ((p * D * t : ℕ) : ℤ) = ((A * t + D : ℕ) : ℤ) * (r.den : ℤ) := by
    have h1 : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
    have h2 : ((r.num : ℤ) : ℚ) * ((p * D * t : ℕ) : ℚ)
        = ((A * t + D : ℕ) : ℚ) * (r.den : ℚ) := by
      rw [h1, ← hkey]; push_cast; ring
    exact_mod_cast h2
  have hZ : (p : ℤ) ∣ (((A * t + D) * r.den : ℕ) : ℤ) := by
    rw [Nat.cast_mul, ← hint, Nat.cast_mul, Nat.cast_mul]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _) _
  have hN := Int.natCast_dvd_natCast.mp hZ
  rcases (Nat.Prime.dvd_mul hp).mp hN with h | h
  · exact h
  · exact absurd h hPI

lemma partner {K a b c d N q y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (hq : q.Prime) (hKq : K < q)
    (hbK : b < K * q) (hy : y ∈ Icc c d) (hqy : q ∣ y)
    (huy : ∀ z ∈ Icc c d, q ∣ z → z = y) :
    (∃ x ∈ Icc a b, q ∣ x) ∧ ¬ q ^ 2 ∣ y ∧ q * q ≤ (K + 1) * K.factorial * y := by
  have hPI0 := partner_PI hS hq hy huy
  obtain ⟨t, rfl⟩ := hqy
  have ha := hS.1
  have hyc := mem_Icc.mp hy
  have hbc := hS.2.2.1
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hyc; omega
    · exact h
  set X := (Icc a b).filter (fun x => q ∣ x) with hXdef
  have hX : ∀ x ∈ X, q ∣ x ∧ 0 < x / q ∧ x / q ≤ K := by
    intro x hx
    rw [hXdef, mem_filter, mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    obtain ⟨m, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left m hq.pos]
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have hmK : m ≤ K := by
      by_contra h
      push Not at h
      have : K * q < q * m := by nlinarith
      omega
    exact ⟨dvd_mul_right _ _, hm0, hmK⟩
  have hdvd := core_dvd (D := K.factorial) hq X ht
    (fun x hx => ⟨(hX x hx).1, (hX x hx).2.1, Nat.dvd_factorial (hX x hx).2.1 (hX x hx).2.2⟩)
    hPI0
  have hqK : ¬ q ∣ K.factorial := by
    rw [hq.dvd_factorial]; omega
  set A := ∑ x ∈ X, K.factorial / (x / q) with hA
  have hcard : X.card ≤ K := by
    have hsub : X ⊆ (Icc 1 K).image (fun m => q * m) := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := hX x hx
      rw [mem_image]
      exact ⟨x / q, mem_Icc.mpr ⟨h2, h3⟩, Nat.mul_div_cancel' h1⟩
    calc X.card ≤ ((Icc 1 K).image (fun m => q * m)).card := card_le_card hsub
      _ ≤ (Icc 1 K).card := card_image_le
      _ = K := by simp
  have hAle : A ≤ K * K.factorial := by
    calc A ≤ X.card • K.factorial := by
          rw [hA]; exact Finset.sum_le_card_nsmul _ _ _ (fun x _ => Nat.div_le_self _ _)
      _ = X.card * K.factorial := by rw [smul_eq_mul]
      _ ≤ K * K.factorial := Nat.mul_le_mul_right _ hcard
  refine ⟨?_, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hXe : X = ∅ := by
      rw [hXdef, Finset.filter_eq_empty_iff]
      intro x hx
      exact hno x hx
    have hA0 : A = 0 := by rw [hA, hXe, Finset.sum_empty]
    rw [hA0, zero_mul, zero_add] at hdvd
    exact hqK hdvd
  · intro h2
    have hqt : q ∣ t := by
      rw [pow_two] at h2
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h2
    have : q ∣ A * t := Dvd.dvd.mul_left hqt _
    exact hqK ((Nat.dvd_add_right this).mp hdvd)
  · have hle : q ≤ A * t + K.factorial := Nat.le_of_dvd (by positivity) hdvd
    have h2 : A * t + K.factorial ≤ (K + 1) * K.factorial * t := by
      have : A * t ≤ K * K.factorial * t := Nat.mul_le_mul_right _ hAle
      have h1 : K.factorial ≤ K.factorial * t := Nat.le_mul_of_pos_right _ ht
      nlinarith
    calc q * q ≤ q * ((K + 1) * K.factorial * t) := Nat.mul_le_mul_left _ (hle.trans h2)
      _ = (K + 1) * K.factorial * (q * t) := by ring

theorem L_bound {K a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (hbK : b ≤ K * (d - c + 1))
    (hL14 : 2 ^ 14 ≤ d - c + 1) (hKL : K < d - c + 1) :
    d - c + 1 < 8 * ((K + 1) * K.factorial) ^ 2 * 64 ^ K := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hcL := NL5.upper_start hS'
  set L := d - c + 1 with hLdef
  set E := (K + 1) * K.factorial with hE
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; omega
    · exact h
  have hLd : L ≤ d := by omega
  have hc' : d + 1 - L = c := by omega
  have hd0 : 0 < d := by omega
  have huniq_up : ∀ q y, L < q → y ∈ Icc c d → q ∣ y → ∀ z ∈ Icc c d, q ∣ z → z = y :=
    fun q y hq hy hqy z hz hqz => NL5.uniq_of_short hz hy (by omega) hqz hqy
  have hpart : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      ∃ y ∈ Icc c d, q ∣ y ∧ (∀ z ∈ Icc c d, q ∣ z → z = y) ∧
        (∃ x ∈ Icc a b, q ∣ x) ∧ ¬ q ^ 2 ∣ y ∧ q * q ≤ E * y := by
    intro q hq hqL hqC
    have hqD : q ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hqC _
    obtain ⟨y, hy, hqy⟩ := NL5.prime_dvd_block hq hLd hqD
    rw [hc'] at hy
    have hu := huniq_up q y hqL hy hqy
    have hbq : b < K * q := by
      have : K * L < K * q := Nat.mul_lt_mul_of_pos_left hqL hK0
      omega
    obtain ⟨h1, h2, h3⟩ := partner hS' hq (by omega) hbq hy hqy hu
    exact ⟨y, hy, hqy, hu, h1, h2, h3⟩
  obtain ⟨p, hp, hpL, hpC⟩ := SylvesterSchurOMA.sylvester_large L d hL14 (by omega)
  obtain ⟨y, hy, -, -, -, -, hpy⟩ := hpart p hp hpL hpC
  have hyd : y ≤ d := (mem_Icc.mp hy).2
  have hd2 : d < 2 * c := by omega
  have hc2 : L ^ 2 ≤ 2 * E * c := by
    have h1 : L * L ≤ p * p := Nat.mul_le_mul hpL.le hpL.le
    have h2 : E * y ≤ E * d := Nat.mul_le_mul_left _ hyd
    have h3 : E * d ≤ E * (2 * c) := Nat.mul_le_mul_left _ hd2.le
    calc L ^ 2 = L * L := by ring
      _ ≤ p * p := h1
      _ ≤ E * y := hpy
      _ ≤ E * (2 * c) := h2.trans h3
      _ = 2 * E * c := by ring
  have hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      q ≤ K * L ∧ ¬ q ^ 2 ∣ d.choose L := by
    intro q hq hqL hqC
    obtain ⟨y', hy', hqy', hu', ⟨x', hx', hqx'⟩, hnsq, -⟩ := hpart q hq hqL hqC
    have hx'' := mem_Icc.mp hx'
    have hqx : q ≤ x' := Nat.le_of_dvd (by omega) hqx'
    refine ⟨by omega, ?_⟩
    intro hq2
    have hq2D : q ^ 2 ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hq2 _
    have hy'' : y' ∈ Icc (d + 1 - L) d := by rw [hc']; exact hy'
    exact hnsq (NL5.sq_dvd_term hq hLd hy'' (by rw [hc']; exact hu') hq2D)
  have hC := NL5.choose_le hd0 hLd hrough
  set s := ((range (L + 1)).filter Nat.Prime).card with hs
  have hs3 : 3 * s < L := SylvesterSchurOMA.three_pc_lt (k := L) (by omega)
  have hlow : c ^ L ≤ L ^ L * d.choose L := by
    have h1 := Nat.pow_sub_le_descFactorial d L
    rw [hc', Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow L))
  have hmain : c ^ L ≤ L ^ L * (d ^ s * 4 ^ (K * L)) :=
    hlow.trans (Nat.mul_le_mul_left _ hC)
  have hcube : (c ^ 3) ^ L ≤ (L ^ 3 * d * 64 ^ K) ^ L := by
    calc (c ^ 3) ^ L = (c ^ L) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (L ^ L * (d ^ s * 4 ^ (K * L))) ^ 3 := Nat.pow_le_pow_left hmain 3
      _ = (L ^ 3) ^ L * d ^ (3 * s) * (64 ^ K) ^ L := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            show (64 : ℕ) = 4 ^ 3 by norm_num, ← pow_mul]
          ring_nf
      _ ≤ (L ^ 3) ^ L * d ^ L * (64 ^ K) ^ L := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right hd0 hs3.le
      _ = (L ^ 3 * d * 64 ^ K) ^ L := by rw [mul_pow, mul_pow]
  have hc3 : c ^ 3 ≤ L ^ 3 * d * 64 ^ K := (Nat.pow_le_pow_iff_left (by omega)).mp hcube
  have hL3 : 0 < L ^ 3 * 64 ^ K := by positivity
  have e1 : c * c ^ 2 < c * (2 * (L ^ 3 * 64 ^ K)) := by
    have : L ^ 3 * d * 64 ^ K < (L ^ 3 * 64 ^ K) * (2 * c) := by
      have := Nat.mul_lt_mul_of_pos_left hd2 hL3
      calc L ^ 3 * d * 64 ^ K = (L ^ 3 * 64 ^ K) * d := by ring
        _ < _ := this
    calc c * c ^ 2 = c ^ 3 := by ring
      _ < (L ^ 3 * 64 ^ K) * (2 * c) := lt_of_le_of_lt hc3 this
      _ = c * (2 * (L ^ 3 * 64 ^ K)) := by ring
  have e2 : c ^ 2 < 2 * (L ^ 3 * 64 ^ K) := Nat.lt_of_mul_lt_mul_left e1
  have e3 : L ^ 3 * L < L ^ 3 * (8 * E ^ 2 * 64 ^ K) := by
    have hE0 : 0 < E ^ 2 := by positivity
    calc L ^ 3 * L = (L ^ 2) ^ 2 := by ring
      _ ≤ (2 * E * c) ^ 2 := Nat.pow_le_pow_left hc2 2
      _ = 4 * E ^ 2 * c ^ 2 := by ring
      _ < 4 * E ^ 2 * (2 * (L ^ 3 * 64 ^ K)) := Nat.mul_lt_mul_of_pos_left e2 (by positivity)
      _ = L ^ 3 * (8 * E ^ 2 * 64 ^ K) := by ring
  exact Nat.lt_of_mul_lt_mul_left e3

end NLK

theorem upper_len_K_bounded :
    ∀ K, ∃ B, ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ)) →
      b ≤ K * (d - c + 1) → b ≤ B := by
  intro K
  refine ⟨K * (2 ^ 14 + K + 8 * ((K + 1) * K.factorial) ^ 2 * 64 ^ K), ?_⟩
  intro a b c d N hS hb
  have hL : d - c + 1 ≤ 2 ^ 14 + K + 8 * ((K + 1) * K.factorial) ^ 2 * 64 ^ K := by
    by_cases h1 : 2 ^ 14 ≤ d - c + 1
    · by_cases h2 : K < d - c + 1
      · have := NLK.L_bound hS hb h1 h2
        omega
      · omega
    · omega
  exact hb.trans (Nat.mul_le_mul_left K hL)

namespace NL4W

open Finset NL5

lemma H_pos (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

lemma Ico_sum_le (lo hi : ℕ) (hlo : 1 ≤ lo) :
    ∑ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ((hi - lo : ℕ) : ℚ) / (lo : ℚ) := by
  have hlo0 : (0:ℚ) < (lo : ℚ) := by exact_mod_cast hlo
  have hterm : ∀ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ((lo : ℚ))⁻¹ := by
    intro x hx
    have hx1 : lo ≤ x := (mem_Ico.mp hx).1
    exact inv_anti₀ hlo0 (by exact_mod_cast hx1)
  calc ∑ x ∈ Ico lo hi, ((x : ℚ))⁻¹ ≤ ∑ _x ∈ Ico lo hi, ((lo : ℚ))⁻¹ := sum_le_sum hterm
    _ = ((hi - lo : ℕ) : ℚ) / (lo : ℚ) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, div_eq_mul_inv]

lemma H_le_card_div (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have e : Icc a b = Ico a (b + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e]; exact Ico_sum_le a (b + 1) ha

lemma lower_le (a b : ℕ) (ha : 8 ≤ a) (hb : b < 2 * a) :
    (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) ≤ 11 / 12 := by
  set m := a / 2 with hm
  have hm4 : 4 ≤ m := by omega
  have hma : 2 * m ≤ a := by omega
  have hma' : a ≤ 2 * m + 1 := by omega
  have ha0 : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hA : (2 * m : ℚ) ≤ a := by exact_mod_cast hma
  have hA' : (a : ℚ) ≤ 2 * m + 1 := by exact_mod_cast hma'
  have hM : (4 : ℚ) ≤ m := by exact_mod_cast hm4
  have e : Icc a b = Ico a (b + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e]
  rcases le_or_gt (b + 1) (a + m) with h | h
  · refine (Ico_sum_le a (b + 1) (by omega)).trans ?_
    rw [div_le_iff₀ ha0]
    have : ((b + 1 - a : ℕ) : ℚ) ≤ m := by exact_mod_cast (show b + 1 - a ≤ m by omega)
    linarith
  · rw [← Finset.sum_Ico_consecutive _ (show a ≤ a + m by omega) h.le]
    have h1 := Ico_sum_le a (a + m) (by omega)
    have h2 := Ico_sum_le (a + m) (b + 1) (by omega)
    have e1 : ((a + m - a : ℕ) : ℚ) = m := by rw [Nat.add_sub_cancel_left]
    have e2 : ((b + 1 - (a + m) : ℕ) : ℚ) ≤ (a : ℚ) - m := by
      have : b + 1 - (a + m) ≤ a - m := by omega
      have h3 : ((b + 1 - (a + m) : ℕ) : ℚ) ≤ ((a - m : ℕ) : ℚ) := by exact_mod_cast this
      have h4 : ((a - m : ℕ) : ℚ) = (a : ℚ) - m := Nat.cast_sub (by omega)
      rw [h4] at h3
      exact h3
    rw [e1] at h1
    have ham0 : (0:ℚ) < (a + m : ℕ) := by exact_mod_cast (show 0 < a + m by omega)
    have h2' : ((b + 1 - (a + m) : ℕ) : ℚ) / ((a + m : ℕ) : ℚ)
        ≤ ((a : ℚ) - m) / ((a + m : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right e2 ham0.le
    have key : (m : ℚ) / a + ((a : ℚ) - m) / ((a + m : ℕ) : ℚ) ≤ 11 / 12 := by
      push_cast
      have hpos : (0:ℚ) < a + m := by linarith
      rw [div_add_div _ _ ha0.ne' hpos.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

end NL4W

end Erdos288

open Erdos288 Erdos288.NL5 Erdos288.NL4W Finset in
theorem wide_top_bounded :
    ∃ B, ∀ a b c d N : ℕ,
      (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
        (∑ t ∈ Icc a b, ((t : ℚ))⁻¹) + (∑ t ∈ Icc c d, ((t : ℚ))⁻¹) = (N : ℚ)) →
      c < d → d-c < b-a → b < 2*a → b ≤ B := by
  refine ⟨3 * 2 ^ 14 + 2, ?_⟩
  intro a b c d N hS hcd hlen hb2
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd', hsum⟩ := hS
  set x := b - a with hx
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0:ℚ) < c := by exact_mod_cast hc1
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hNpos : (0 : ℚ) < (N : ℚ) := by
      rw [← hsum]
      have := H_pos a b ha hab
      have := H_pos c d hc1 hcd'
      linarith
    have hne : N ≠ 0 := by
      intro h0; rw [h0] at hNpos; norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hHcd : (∑ t ∈ Icc c d, ((t : ℚ))⁻¹) ≤ (x : ℚ) / c := by
    refine (H_le_card_div c d hc1).trans (div_le_div_of_nonneg_right ?_ hc0.le)
    exact_mod_cast (show d + 1 - c ≤ x by omega)
  by_contra hB
  push Not at hB
  rcases le_or_gt (3 * x + 3) b with hnear | hdeep
  · have hHab := H_le_card_div a b ha
    have ha0 : (0:ℚ) < a := by exact_mod_cast ha
    have h1 : (∑ t ∈ Icc a b, ((t : ℚ))⁻¹) < 1 / 2 := by
      refine lt_of_le_of_lt hHab ?_
      rw [div_lt_iff₀ ha0]
      have e : ((b + 1 - a : ℕ) : ℚ) = (x : ℚ) + 1 := by
        rw [show b + 1 - a = x + 1 by omega]; push_cast; ring
      have : (2 * x + 3 : ℚ) ≤ a := by exact_mod_cast (show 2 * x + 3 ≤ a by omega)
      linarith
    have h2 : (∑ t ∈ Icc c d, ((t : ℚ))⁻¹) < 1 / 3 := by
      refine lt_of_le_of_lt hHcd ?_
      rw [div_lt_iff₀ hc0]
      have : (3 * x + 4 : ℚ) ≤ c := by exact_mod_cast (show 3 * x + 4 ≤ c by omega)
      linarith
    linarith
  · have hx14 : 2 ^ 14 ≤ x := by omega
    obtain ⟨p, hp, hpx, hpC⟩ := SylvesterSchurOMA.sylvester_large x b hx14 (by omega)
    have hpD : p ∣ b.descFactorial x := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hpC _
    obtain ⟨y, hy, hpy⟩ := prime_dvd_block hp (by omega) hpD
    have hy' : y ∈ Icc a b := by rw [mem_Icc] at hy ⊢; omega
    have hy0 : 0 < y := by rw [mem_Icc] at hy'; omega
    have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 hq1 hq2 => uniq_of_short h1 h2 (by omega) hq1 hq2
    have hz : ∃ z ∈ Icc c d, p ∣ z := by
      by_contra hno
      push Not at hno
      have hR : ¬ p ∣ (∑ z ∈ (Icc a b).erase y, (z : ℚ)⁻¹).den :=
        PI_sum hp _ (fun z hz hpz =>
          (ne_of_mem_erase hz) (hux z (mem_of_mem_erase hz) y hy' hpz hpy))
      have hU : ¬ p ∣ (∑ t ∈ Icc c d, ((t : ℚ))⁻¹).den := PI_sum hp _ hno
      rw [H_split hy'] at hsum
      have hinv : ¬ p ∣ ((y : ℚ)⁻¹).den := by
        have : (y : ℚ)⁻¹ = (N : ℚ) - ∑ z ∈ (Icc a b).erase y, (z : ℚ)⁻¹
            - (∑ t ∈ Icc c d, ((t : ℚ))⁻¹) := by
          linarith
        rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hR) hU
      apply hinv
      rw [Rat.inv_natCast_den, if_neg hy0.ne']
      exact hpy
    obtain ⟨z, hzm, hpz⟩ := hz
    have huy : ∀ w ∈ Icc c d, p ∣ w → w = z :=
      fun w hw hpw => uniq_of_short hw hzm (by omega) hpw hpz
    obtain ⟨x', hx', -, hsq⟩ := matching hS' hp hzm hpz huy hux
    rw [mem_Icc] at hx' hzm
    have hle : p ^ 2 ≤ x' + z := Nat.le_of_dvd (by omega) hsq
    have hp2 : (x + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpx _
    have hsum2 : x' + z ≤ c + 4 * x + 1 := by omega
    have hc12 : 12 * x < c := by nlinarith
    have hHab : (∑ t ∈ Icc a b, ((t : ℚ))⁻¹) ≤ 11 / 12 := lower_le a b (by omega) hb2
    have h2 : (∑ t ∈ Icc c d, ((t : ℚ))⁻¹) < 1 / 12 := by
      refine lt_of_le_of_lt hHcd ?_
      rw [div_lt_iff₀ hc0]
      have : (12 * x : ℚ) < c := by exact_mod_cast hc12
      linarith
    linarith

theorem single_top_bounded : ∀ a b c N : ℕ, 1 ≤ a → a ≤ b → b < c →
    (∑ t ∈ Finset.Icc a b, ((t : ℚ))⁻¹) + ((c : ℚ))⁻¹ = (N : ℚ) → b < 2 * a → b ≤ 16 := by
  intro a b c N ha hab hbc hsum hb2
  by_contra hB
  have hpos := Erdos288.NL4W.H_pos a b ha hab
  have hlow := Erdos288.NL4W.lower_le a b (by omega) hb2
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
  have hcinv : (0 : ℚ) < ((c : ℚ))⁻¹ := inv_pos.mpr hc0
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hNpos : (0 : ℚ) < (N : ℚ) := by rw [← hsum]; linarith
    have hne : N ≠ 0 := by
      intro h0; rw [h0] at hNpos; norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hc17 : (17 : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show 17 ≤ c by omega)
  have hle : ((c : ℚ))⁻¹ ≤ ((17 : ℚ))⁻¹ := inv_anti₀ (by norm_num) hc17
  have h17 : ((17 : ℚ))⁻¹ < 1 / 12 := by norm_num
  linarith

namespace OMA.R_Erdos288_erdos_288_R6

def H1 : Prop :=
  ∃ B : ℕ, ∀ a b c N : ℕ, 1 ≤ a → 2 * a ≤ b → b < c →
    (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + ((c : ℚ))⁻¹ = (N : ℚ) → b ≤ B

def H2 : Prop :=
  ∃ K B : ℕ, ∀ a b c d N : ℕ, 1 ≤ a → 2 * a ≤ b → b < c → c < d → K * (d - c + 1) < b →
    (∑ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹) = (N : ℚ) → b ≤ B

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288 := by
  rintro ⟨B1, h1⟩ ⟨K, B2, h2⟩
  obtain ⟨B0, h0⟩ := wide_top_bounded
  obtain ⟨BK, hK⟩ := Erdos288.upper_len_K_bounded K
  apply erdos_288_of_long
  refine ⟨B0 + BK + B1 + B2 + 16, ?_⟩
  intro a b c d N hS hlen
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  rcases Nat.lt_or_ge c d with hlt | hge
  · rcases Nat.lt_or_ge b (2 * a) with hb | hb
    · have := h0 a b c d N ⟨ha, hab, hbc, hcd, hsum⟩ hlt hlen hb
      omega
    · rcases Nat.lt_or_ge (K * (d - c + 1)) b with hs | hs
      · have := h2 a b c d N ha hb hbc hlt hs hsum
        omega
      · have := hK a b c d N ⟨ha, hab, hbc, hcd, hsum⟩ hs
        omega
  · have hdc : d = c := by omega
    subst hdc
    rw [Finset.Icc_self, Finset.sum_singleton] at hsum
    rcases Nat.lt_or_ge b (2 * a) with hb | hb
    · have := single_top_bounded a b d N ha hab hbc hsum hb
      omega
    · have := h1 a b d N ha hb hbc hsum
      omega

end OMA.R_Erdos288_erdos_288_R6
