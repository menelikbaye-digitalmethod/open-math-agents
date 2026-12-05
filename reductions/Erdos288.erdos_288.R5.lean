import FormalConjectures.ErdosProblems.«288»

-- Reduction Erdos288.erdos_288.R5 of Erdős Problem 288
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
Assembly of kernel-checked lemmas, building on our open PR #125503 (R4).
Credits: the lemmas were proved by @MBimrose's agent team; the ultrametric engine
(Kürschák infrastructure) is due to the sw-i9h.5.1 keystone288 team / @ppleskov; the
prime-exclusion idea comes from the merged k_intervals.R1 (Naitik Gupta, PR #2237).
Prior work: the classification of the intersecting (overlapping) case and the informal claim
`L = o(b)` for the upper-block length are due to Nayak's unrefereed note (3 May 2026,
erdosproblems forum; Thms 3.2, 4.1, 7.1); the singleton classification for `b < 2a` is in
dcanter64/erdos-288 (S1); the singleton case is also treated in Rafik's preprint (Feb 2026).
The shorthands `H a b` (the harmonic block sum over `[a,b]`)
and `S a b c d N` (a separated solution `[a,b] < [c,d]` with sum `N`) are unfolded in place,
because the reduction format allows no auxiliary declarations of that kind.  Write
`L = d - c + 1` for the length of the upper block.

Proved unconditionally below:
* the overlapping case (both blocks meet): every endpoint is at most `3` (`overlap_le3`);
* swap symmetry and the fibre bound `d < 4 * den(H a b)^2`, so a bound on `b` over all
  separated solutions suffices (`target_of_bounded`);
* the short-lower separated case `b - a ≤ d - c`: `b ≤ 3 * 2^21` (`short_lower_bounded`);
* every separated solution with `b ≤ 2 * L + 1`: `b ≤ 3 * 2^21` (`upper_long_bounded`);
* new relative to R4; gap-free formalization of a claim stated informally by Nayak:
  for EVERY fixed `K`, every separated solution with `b ≤ K * L` has bounded `b`
  (`KL.upper_len_K_bounded`, built from `PLB.partner_lower_bound`, `choose_le_matched` and
  the new `KL.c_ge_sq_K`);
* the singleton-upper case `c = d` with `b < 2a`: `b ≤ 9` (`singleton_top_bounded`);
* the wide case `c < d`, `d - c < b - a` with `b < 2a`: `b ≤ 3 * 2^14 + 2` (`wide_top_bounded`);
* `d - c + 1 < c` for every separated solution, and `c = den(H a b)` when `c = d`;
* the prime partner law (`half_prime_partner`): if `2a ≤ b` and `2 * L + 1 < b`, every prime
  `p` with `p ≤ b < 2p` has a multiple `y` in the upper block with `p^2 ∣ p + y`.

So the whole problem is reduced to solutions with `2a ≤ b` and an upper block of length
`L = o(b)`.  Remaining hypotheses (two disjoint sub-cases, each carrying the proved
structural facts as extra assumptions):
* `H1`: singleton upper block `c = d` (the half `2a ≤ b` of the one-term case);
* `H2`: upper block with at least two terms, `c < d`, and only for SOME constant `K` the
  sublinear range `K * L < b`.
-/

open scoped BigOperators

/-PART A: fibre bound and `sep_finite_of_bounded` -/

theorem den_eq_of_add_eq_int (q r : ℚ) (n : ℤ) (h : q + r = n) : q.den = r.den := by
  have hq : q = (n : ℚ) - r := by linarith
  rw [hq, sub_eq_add_neg, add_comm, Rat.add_intCast_den, Rat.den_neg_eq_den]

theorem den_eq_of_sol : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c d N h
  exact den_eq_of_add_eq_int _ _ N (by exact_mod_cast h.2.2.2.2)

/-- If `v_p(q) = -k` (k ≥ 0) then `v_p(den q) = k`. -/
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

/-- Write `y = 2^(v₂ y) * m` with `m` odd. -/
lemma two_adic_decomp (y : ℕ) (hy : y ≠ 0) :
    ∃ m, y = 2 ^ padicValNat 2 y * m ∧ ¬ 2 ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 y ∣ y)
  refine ⟨m, hm, ?_⟩
  rintro ⟨r, rfl⟩
  apply pow_succ_padicValNat_not_dvd (p := 2) hy
  exact ⟨r, by conv_lhs => rw [hm]
               ring⟩

/-- In an interval of positive integers, the element of maximal 2-adic valuation is unique. -/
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

/-- The 2-adic valuation of `den H(c,d)` is the maximal 2-adic valuation in `[c,d]`. -/
theorem two_adic_den_interval : ∀ c d : ℕ, 1 ≤ c → c ≤ d → ∃ y ∈ Finset.Icc c d,
    padicValNat 2 (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den = padicValNat 2 y ∧
      ∀ z ∈ Finset.Icc c d, padicValNat 2 z ≤ padicValNat 2 y := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (padicValNat 2) hne
  refine ⟨y, hy, ?_, hmax⟩
  set k := padicValNat 2 y with hk
  have hy1 : 1 ≤ y := le_trans hc (Finset.mem_Icc.mp hy).1
  set T := (Finset.Icc c d).erase y with hT
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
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
  have hv : padicValRat 2 (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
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

/-- A positive rational is at least `1/den`. -/
lemma inv_den_le_of_pos (q : ℚ) (hq : 0 < q) : ((q.den : ℚ))⁻¹ ≤ q := by
  have hnum : (1 : ℤ) ≤ q.num := Rat.num_pos.mpr hq
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [inv_eq_one_div]
  conv_rhs => rw [← Rat.num_div_den q]
  apply div_le_div_of_nonneg_right _ hden.le
  exact_mod_cast hnum

/-- Upper bound: `H c d ≤ (d - c + 1) / c`. -/
lemma H_le (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ ((d - c + 1 : ℕ) : ℚ) / c := by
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
    0 < (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) := by
  apply Finset.sum_pos
  · intro x hx
    rw [Finset.mem_Icc] at hx
    have : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
    exact inv_pos.mpr this
  · exact ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩

theorem upper_le_L_den : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    c ≤ (d - c + 1) * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c d N hS
  rw [den_eq_of_sol a b c d N hS]
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hc : 1 ≤ c := by omega
  have hpos := H_pos' c d hc hcd
  have h1 := inv_den_le_of_pos _ hpos
  have h2 := H_le c d hc hcd
  have hcpos : (0 : ℚ) < c := by exact_mod_cast hc
  have hDpos : (0 : ℚ) < (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
    exact_mod_cast (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den_pos
  have h3 : ((∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den : ℚ)⁻¹ ≤ ((d - c + 1 : ℕ) : ℚ) / c :=
    h1.trans h2
  rw [inv_le_iff_one_le_mul₀ hDpos, div_mul_eq_mul_div, le_div_iff₀ hcpos, one_mul] at h3
  have : (c : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) * (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
    linarith
  exact_mod_cast this

/-- An interval `[c,d]` of positive integers contains a multiple of `2^⌊log₂(d-c+1)⌋`,
hence `2^⌊log₂(d-c+1)⌋ ∣ den H(c,d)`. -/
theorem two_pow_log_dvd_den : ∀ c d : ℕ, 1 ≤ c → c ≤ d →
    2 ^ (Nat.log 2 (d - c + 1)) ∣ (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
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
  have hD0 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den ≠ 0 :=
    (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den_nz
  exact (padicValNat_dvd_iff_le hD0).mpr (by omega)

theorem block_len_lt_two_den : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    d - c + 1 < 2 * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c d N hS
  rw [den_eq_of_sol a b c d N hS]
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hdvd := two_pow_log_dvd_den c d (by omega) hcd
  have hle := Nat.le_of_dvd (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den_pos hdvd
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d - c + 1)
  rw [pow_succ] at hlt
  omega

theorem upper_lt_den_sq : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    d < 4 * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den ^ 2 := by
  intro a b c d N hS
  have h1 := upper_le_L_den a b c d N hS
  have h2 := block_len_lt_two_den a b c d N hS
  have hcd := hS.2.2.2.1
  set D := (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den
  set L := d - c + 1 with hL
  have hdL : d + 1 = c + L := by omega
  have hD : 1 ≤ D := (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den_pos
  have h3 : c ≤ L * D := h1
  nlinarith

/-- The `ℕ+`-indexed interval sum equals `H` on the underlying naturals. -/
lemma pnat_Icc_sum_eq_H (u v : ℕ+) :
    (∑ x ∈ Set.Icc u v, ((x : ℚ))⁻¹) = (∑ x ∈ Finset.Icc (u : ℕ) (v : ℕ), ((x : ℕ) : ℚ)⁻¹) := by
  rw [Set.toFinset_Icc]
  rw [← PNat.map_subtype_embedding_Icc]
  exact (Finset.sum_map (Finset.Icc u v) (Function.Embedding.subtype _)
    (fun x : ℕ => ((x : ℚ))⁻¹)).symm

/-- Every separated solution gives an `S` tuple. -/
lemma S_of_sep (I : Fin 2 → ℕ+ × ℕ+)
    (hI : (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
      (∑ j, ∑ x ∈ Set.Icc (I j).1 (I j).2, (x⁻¹ : ℚ)) = n) ∧ (I 0).2 < (I 1).1) :
    ∃ N : ℕ, (1 ≤ ((I 0).1 : ℕ) ∧ ((I 0).1 : ℕ) ≤ ((I 0).2 : ℕ) ∧ ((I 0).2 : ℕ) < ((I 1).1 : ℕ) ∧
      ((I 1).1 : ℕ) ≤ ((I 1).2 : ℕ) ∧
      (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℕ) : ℚ)⁻¹) +
        (∑ x ∈ Finset.Icc ((I 1).1 : ℕ) ((I 1).2 : ℕ), ((x : ℕ) : ℚ)⁻¹) = ((N : ℕ) : ℚ)) := by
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
    (∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ B) →
    Set.Finite {I : Fin 2 → ℕ+ × ℕ+ | (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n:ℕ+,
      (∑ j, ∑ x ∈ Set.Icc (I j).1 (I j).2, (x⁻¹:ℚ)) = n) ∧ (I 0).2 < (I 1).1} := by
  rintro ⟨B, hB⟩
  -- uniform bound on the denominators `den H(a,b)` for `a, b ≤ B`
  set M : ℕ := (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).sup
    (fun p => (∑ x ∈ Finset.Icc p.1 p.2, ((x : ℕ) : ℚ)⁻¹).den) with hM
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
  have hDM : (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℕ) : ℚ)⁻¹).den ≤ M := by
    have hmem : (((I 0).1 : ℕ), ((I 0).2 : ℕ)) ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1) := by
      simp only [Finset.mem_product, Finset.mem_range]; omega
    exact Finset.le_sup (f := fun p : ℕ × ℕ => (∑ x ∈ Finset.Icc p.1 p.2, ((x : ℕ) : ℚ)⁻¹).den) hmem
  have hDM2 : 4 * (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℕ) : ℚ)⁻¹).den ^ 2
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

/-PART B: Sylvester–Schur, analytic part

VERBATIM EXCERPT (with the prime-counting function `pc k` unfolded in place) of the merged
asset `Erdos683.erdos_683.variant.sylvester_schur` (credit sw-7tq, senamakel; P. Erdős,
A theorem of Sylvester and Schur, J. London Math. Soc. 9 (1934), 282–288).
-/

section inlinedPart

open Nat Finset

namespace SylvesterSchurOMA

/-- A prime `p` with `p ≤ k`, `N < 3p`, `N < p²` and `2k ≤ N` does not divide `N.choose k`. -/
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

/-- Under the hypothesis that every prime factor of `N.choose k` is at most `k`,
`N.choose k ≤ N ^ π(k)`. -/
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

/-- Counting bound: `N ^ k ≤ 2 ^ k * k! * N ^ π(k)` when no prime above `k` divides `N.choose k`. -/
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

/-- Upper bound when no prime above `k` divides `N.choose k`. -/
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
  · -- small primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), p ^ f p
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
  · -- large primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ f p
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

/-- Lower bound: `4^k N^k ≤ 2k (2k)^k * N.choose k` for `2k ≤ N`. -/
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
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) : 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k → 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
      decide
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
  set pk := ((Finset.range (k + 1)).filter Nat.Prime).card with hpkdef
  have hpk : pk ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - pk) * N ^ pk ≤ (2 * k) ^ k * N ^ pk := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ pk := hc
      _ ≤ 2 ^ k * k ^ k * N ^ pk := by gcongr
  have h2 : N ^ (k - pk) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - pk) ≤ (N ^ 2) ^ (k - pk) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - pk) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - pk)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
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

/-- `2^(k/4) * 4^k ≤ 5^k`. -/
lemma five_pow (k : ℕ) : 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ k = 4 * q + t := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hq : (4 * q + t) / 4 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (4 ^ 4) ^ q ≤ (5 ^ 4) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((4 ^ 4) ^ q * 4 ^ t) = (2 ^ q * (4 ^ 4) ^ q) * 4 ^ t := by ring
    _ ≤ (5 ^ 4) ^ q * 5 ^ t := Nat.mul_le_mul h1 h2

/-- `2^(k/2) * 2^k ≤ 3^k`. -/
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
  · -- `N < 3k`
    have hL3 : L ≤ j + 3 := hLb _ (by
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
    · -- `2N ≤ 5k`
      have hm : min k (N / 3) = N / 3 := min_eq_right (by omega)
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
    · -- `5k < 2N < 6k`
      have h1 : 5 ^ k * k ^ k ≤ (2 * k * 4 ^ k * N ^ s) * k ^ k := by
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
  · -- `N ≥ 3k`
    rcases lt_or_ge N (8 * k) with h8 | h8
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

/-- **Sylvester–Schur for `k ≥ 2^14`** (wrapper around the asset's two analytic regions). -/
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

/-PART C: Sylvester–Schur in the range `2k ≤ N < 3k`, overlap bound, `target_of_bounded` -/

namespace Erdos288NL2

/-- For `2 ≤ N < 65789` there is a prime `p ≤ N` with `2N < 3p` (a 27-prime chain
`2, 3, 5, 7, 11, 17, …, 43867, 65789`, each entry at most `3/2` (plus `1/2`) times the previous,
unrolled into an explicit case split). -/
lemma small_prime (N : ℕ) (h2 : 2 ≤ N) (hN : N < 65789) :
    ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p := by
  have key : ∀ p q : ℕ, p.Prime → 2 * q ≤ 3 * p + 1 → p ≤ N → N < q →
      ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p :=
    fun p q hp hpq h1 h2 => ⟨p, hp, h1, by omega⟩
  rcases lt_or_ge N 3 with h | g1
  · exact key 2 3 (by norm_num) (by norm_num) h2 h
  rcases lt_or_ge N 5 with h | g2
  · exact key 3 5 (by norm_num) (by norm_num) g1 h
  rcases lt_or_ge N 7 with h | g3
  · exact key 5 7 (by norm_num) (by norm_num) g2 h
  rcases lt_or_ge N 11 with h | g4
  · exact key 7 11 (by norm_num) (by norm_num) g3 h
  rcases lt_or_ge N 17 with h | g5
  · exact key 11 17 (by norm_num) (by norm_num) g4 h
  rcases lt_or_ge N 23 with h | g6
  · exact key 17 23 (by norm_num) (by norm_num) g5 h
  rcases lt_or_ge N 31 with h | g7
  · exact key 23 31 (by norm_num) (by norm_num) g6 h
  rcases lt_or_ge N 47 with h | g8
  · exact key 31 47 (by norm_num) (by norm_num) g7 h
  rcases lt_or_ge N 71 with h | g9
  · exact key 47 71 (by norm_num) (by norm_num) g8 h
  rcases lt_or_ge N 107 with h | g10
  · exact key 71 107 (by norm_num) (by norm_num) g9 h
  rcases lt_or_ge N 157 with h | g11
  · exact key 107 157 (by norm_num) (by norm_num) g10 h
  rcases lt_or_ge N 233 with h | g12
  · exact key 157 233 (by norm_num) (by norm_num) g11 h
  rcases lt_or_ge N 349 with h | g13
  · exact key 233 349 (by norm_num) (by norm_num) g12 h
  rcases lt_or_ge N 523 with h | g14
  · exact key 349 523 (by norm_num) (by norm_num) g13 h
  rcases lt_or_ge N 773 with h | g15
  · exact key 523 773 (by norm_num) (by norm_num) g14 h
  rcases lt_or_ge N 1153 with h | g16
  · exact key 773 1153 (by norm_num) (by norm_num) g15 h
  rcases lt_or_ge N 1723 with h | g17
  · exact key 1153 1723 (by norm_num) (by norm_num) g16 h
  rcases lt_or_ge N 2579 with h | g18
  · exact key 1723 2579 (by norm_num) (by norm_num) g17 h
  rcases lt_or_ge N 3863 with h | g19
  · exact key 2579 3863 (by norm_num) (by norm_num) g18 h
  rcases lt_or_ge N 5791 with h | g20
  · exact key 3863 5791 (by norm_num) (by norm_num) g19 h
  rcases lt_or_ge N 8681 with h | g21
  · exact key 5791 8681 (by norm_num) (by norm_num) g20 h
  rcases lt_or_ge N 13009 with h | g22
  · exact key 8681 13009 (by norm_num) (by norm_num) g21 h
  rcases lt_or_ge N 19507 with h | g23
  · exact key 13009 19507 (by norm_num) (by norm_num) g22 h
  rcases lt_or_ge N 29251 with h | g24
  · exact key 19507 29251 (by norm_num) (by norm_num) g23 h
  rcases lt_or_ge N 43867 with h | g25
  · exact key 29251 43867 (by norm_num) (by norm_num) g24 h
  · exact key 43867 65789 (by norm_num) (by norm_num) g25 hN

/-- **Sylvester–Schur for `2k ≤ N < 3k`**: some element of `[N-k+1, N]` has a prime factor
exceeding `k`. -/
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

/-Ultrametric engine (Kürschák infrastructure; credit sw-i9h.5.1 keystone288 team / @ppleskov) -/

section engine

variable {p : ℕ} [hp : Fact p.Prime]

/-- A finite sum of positive rationals whose `p`-adic valuations all exceed `c` has
`p`-adic valuation exceeding `c`. -/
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

/-- The ultrametric lemma with a unique minimum: if one term has strictly smaller
`p`-adic valuation than all the others, the sum has the valuation of that term. -/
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

/-- In a block `[lo,hi]` of length `< D`, `D > 0`, at most one element is divisible by `D`. -/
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

/-The overlapping case is bounded, unconditionally -/

/-- `H a b` as a sum over a larger window `[u,e] ⊇ [a,b]`. -/
lemma H_eq_window (a b u e : ℕ) (hu : u ≤ a) (he : b ≤ e) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = ∑ y ∈ Finset.Icc u e, (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc hu he)]
  try rfl

/-- If an odd prime divides exactly one element of the union `[u,e]` of two intersecting
blocks, their reciprocal sums cannot add up to a natural number.  The prime-exclusion idea is
credited to the merged k_intervals.R1 (Naitik Gupta, PR #2237). -/
theorem overlap_contra (a b c d N p x : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d) (hint : max a c ≤ min b d)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (N : ℚ))
    (hx : x ∈ Finset.Icc (min a c) (max b d)) (hpx : p ∣ x)
    (huniq : ∀ y ∈ Finset.Icc (min a c) (max b d), y ≠ x → ¬ p ∣ y) : False := by
  set u := min a c with hu
  set e := max b d with he
  let F : ℕ → ℚ := fun y => (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) +
    (if y ∈ Finset.Icc c d then ((y : ℚ))⁻¹ else 0)
  have hsplit : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ∑ y ∈ Finset.Icc u e, F y := by
    rw [H_eq_window a b u e (by omega) (by omega), H_eq_window c d u e (by omega) (by omega),
      ← Finset.sum_add_distrib]
  -- each term is `μ / y` with `μ ∈ {1, 2}`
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

/-- **Overlapping blocks are tiny.**  If two intersecting blocks `[a,b]`, `[c,d]` of positive
integers have reciprocal sums adding up to a positive integer, then `max b d ≤ 3`. -/
theorem overlap_le3 (a b c d N : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d)
    (hint : max a c ≤ min b d) (hN : 1 ≤ N)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (N : ℚ)) :
    max b d ≤ 3 := by
  by_contra hcon
  push_neg at hcon
  set u := min a c with hu
  set e := max b d with he
  rcases le_or_gt u (e / 2 + 1) with hA | hB
  · -- Bertrand: a prime `q ∈ (e/2, e]` lies in `[u, e]` and is its only multiple there
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (e / 2) (by omega)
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
  · -- short case: the size bound gives `u ≤ 2L`, then Sylvester–Schur on `[u, e]`
    set L := e - u + 1 with hL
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

/-`target_of_bounded` -/

open Erdos288NL2 in
theorem target_of_bounded :
    (∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ B) → type_of% @Erdos288.erdos_288 := by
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

/-PART D: short-lower case, matching lemma, and the cases `b ≤ 2L+1` -/

namespace Erdos288

lemma H_pos_nl2 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

/-- `H a b ≤ (b + 1 - a) / a` for `a ≥ 1`: each term is at most `1/a`. -/
lemma H_le_card_div (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have ha0 : (0:ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ := by
    intro x hx
    have hx1 : a ≤ x := (Finset.mem_Icc.mp hx).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast hx1)
  calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
          rw [Nat.card_Icc, div_eq_mul_inv]

/-- `short_lower_len_third`: `S a b c d N → b - a ≤ d - c → b ≤ 3 * (d - c + 1)`. -/
theorem short_lower_len_third :
    ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b - a ≤ d - c → b ≤ 3 * (d - c + 1) := by
  intro a b c d N hS hlen
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  by_contra hcon
  have hbN : 3 * (d - c + 1) < b := Nat.lt_of_not_le hcon
  have hc1 : 1 ≤ c := by omega
  have hLpos : 0 < d - c + 1 := by omega
  -- the lower block has length at most `L`
  have hell : b - a + 1 ≤ d - c + 1 := by omega
  -- numeric consequences of the assumed `3*L < b`
  have hb : 3 * (d - c + 1) + 1 ≤ b := by omega
  clear hbN
  have ha2 : 2 * (d - c + 1) + 2 ≤ a := by
    have hs : b - (b - a) = a := Nat.sub_sub_self hab
    have h1 : 3 * (d - c + 1) + 1 - (b - a) ≤ b - (b - a) :=
      Nat.sub_le_sub_right hb (b - a)
    omega
  have hc2 : 3 * (d - c + 1) + 2 ≤ c := by omega
  -- rational bounds
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc1
  have hstart : (b - a + 1 : ℕ) = b + 1 - a := by omega
  have hend : (d - c + 1 : ℕ) = d + 1 - c := by omega
  have hUpper : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 2 := by
    have hle := H_le_card_div a b ha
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
  have hUpper2 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 3 := by
    have hle := H_le_card_div c d hc1
    have hstep : ((d + 1 - c : ℕ) : ℚ) = ((d - c + 1 : ℕ) : ℚ) := by
      have : d + 1 - c = d - c + 1 := by omega
      rw [this]
    rw [hstep] at hle
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (c : ℚ) ≤ (1 : ℚ) / 3 := by
      rw [div_le_iff₀ hc0]
      have hc2' : 3 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (c : ℚ) := by exact_mod_cast hc2
      linarith
    linarith
  -- `N` is a positive integer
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

/-`p`-integrality via the reduced denominator (`¬ p ∣ q.den`) -/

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

lemma PI_inv {p : ℕ} (hp : p.Prime) {z : ℕ} (hz : ¬ p ∣ z) : ¬ p ∣ (((z : ℚ)⁻¹)).den := by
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
    (∑ x ∈ Finset.Icc lo hi, ((x : ℕ) : ℚ)⁻¹)
      = (y : ℚ)⁻¹ + ∑ z ∈ (Icc lo hi).erase y, (z : ℚ)⁻¹ := by
  exact (Finset.add_sum_erase _ _ hy).symm

/-- **Matching lemma.** If `y` is the only multiple of the prime `p` in the upper block and
`p` has at most one multiple in the lower block, then the lower block contains a multiple
`x` of `p` and `p² ∣ x + y`. -/
theorem matching {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hp : p.Prime)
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
    have hA : ¬ p ∣ (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hx
    have hinv : ¬ p ∣ (((y : ℚ)⁻¹)).den := by
      have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    exfalso
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hy0.ne']
    exact hpy

/-- Two multiples of `p` in a block of length `< p` coincide. -/
lemma uniq_of_short {lo hi p u v : ℕ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hshort : hi - lo < p) (hdu : p ∣ u) (hdv : p ∣ v) : u = v := by
  rw [mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdv hdu) (by omega)
    omega
  · have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdu hdv) (by omega)
    omega

/-- **Bertrand step.** In any solution the upper block is shorter than its start: `d-c+1 < c`. -/
lemma upper_start {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) : d - c + 1 < c := by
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

/-- If `y` is the only multiple of `q` among `d+1-L, …, d` and `q² ∣ d(d-1)…(d-L+1)`,
then `q² ∣ y`. -/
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

/-- **Size bound.** If every prime `q > L` dividing `C = d.choose L` satisfies `q ≤ B` and
`q² ∤ C`, then `C ≤ d^π(L) · 4^B`. -/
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

/-- **Main estimate (generalised).** Assume `b ≤ 3L` and that every `q > L` has at most one
multiple in the lower block.  Then the upper block has length `L < 2^21`. -/
theorem upper_len_small_gen
    (hSS : ∀ k N : ℕ, 2 ^ 14 ≤ k → 2 * k ≤ N → ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k)
    (hpc : ∀ k : ℕ, 34 ≤ k → 3 * ((range (k + 1)).filter Nat.Prime).card < k)
    {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hb3 : b ≤ 3 * (d - c + 1))
    (hlowU : ∀ q, d - c + 1 < q →
      ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂) :
    d - c + 1 < 2 ^ 21 := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hcL := upper_start hS'
  set L := d - c + 1 with hLdef
  by_contra hL
  push Not at hL
  have hLd : L ≤ d := by omega
  have hc' : d + 1 - L = c := by omega
  have hd0 : 0 < d := by omega
  have huniq_up : ∀ q y, L < q → y ∈ Icc c d → q ∣ y → ∀ z ∈ Icc c d, q ∣ z → z = y :=
    fun q y hq hy hqy z hz hqz => uniq_of_short hz hy (by omega) hqz hqy
  have huniq_low : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ :=
    hlowU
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
  -- Sylvester–Schur: a prime `p > L` divides `C(d, L)`; matching forces `c ≳ L²/2`
  obtain ⟨p, hp, hpL, hpC⟩ := hSS L d (le_trans (by norm_num) hL) (by omega)
  obtain ⟨y, hy, -, x, hx, -, hsq⟩ := hmatch p hp hpL hpC
  have hxy : p ^ 2 ≤ x + y := Nat.le_of_dvd (by rw [mem_Icc] at hy; omega) hsq
  have hp2 : (L + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpL _
  rw [mem_Icc] at hx hy
  have hsqL : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
  have hc2 : L ^ 2 ≤ 2 * c := by
    have : x + y + 2 ≤ 2 * c + L := by omega
    linarith
  -- the `L`-rough part of `C(d, L)` is squarefree with primes `≤ 3L`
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

/-- If `1 ≤ a` and `b < 2q`, then `q` has at most one multiple in `[a,b]` (namely `q`). -/
lemma uniq_of_half {a b q : ℕ} (ha : 1 ≤ a) (hq : b < 2 * q) :
    ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ := by
  have key : ∀ x ∈ Icc a b, q ∣ x → x = q := by
    intro x hx hqx
    rw [mem_Icc] at hx
    obtain ⟨m, rfl⟩ := hqx
    rcases m with _ | _ | m
    · omega
    · simp
    · have h2 : 2 * q ≤ q * (m + 1 + 1) := by nlinarith
      omega
  intro x₁ h1 x₂ h2 hq1 hq2
  rw [key x₁ h1 hq1, key x₂ h2 hq2]

/-- **Prime partner law.** A prime `p` of the lower block with `b < 2p`, longer than the upper
block, has a multiple `y` in the upper block, and `p² ∣ p + y`. -/
theorem half_prime_partner {a b c d N p : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hp : p.Prime)
    (hap : a ≤ p) (hpb : p ≤ b) (hb2 : b < 2 * p) (hL : d - c < p) :
    ∃ y ∈ Icc c d, p ^ 2 ∣ p + y := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hpm : p ∈ Icc a b := mem_Icc.mpr ⟨hap, hpb⟩
  have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ :=
    uniq_of_half ha hb2
  have hz : ∃ z ∈ Icc c d, p ∣ z := by
    by_contra hno
    push Not at hno
    have hR : ¬ p ∣ (∑ z ∈ (Icc a b).erase p, (z : ℚ)⁻¹).den :=
      PI_sum hp _ (fun z hz hpz =>
        (ne_of_mem_erase hz) (hux z (mem_of_mem_erase hz) p hpm hpz dvd_rfl))
    have hU : ¬ p ∣ (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hno
    rw [H_split hpm] at hsum
    have hinv : ¬ p ∣ ((p : ℚ)⁻¹).den := by
      have : (p : ℚ)⁻¹ = (N : ℚ) - ∑ z ∈ (Icc a b).erase p, (z : ℚ)⁻¹
          - (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hR) hU
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hp.ne_zero]
  obtain ⟨z, hzm, hpz⟩ := hz
  have huy : ∀ w ∈ Icc c d, p ∣ w → w = z :=
    fun w hw hpw => uniq_of_short hw hzm (by omega) hpw hpz
  obtain ⟨x', hx', hpx', hsq⟩ := matching hS' hp hzm hpz huy hux
  have hxp : x' = p := hux x' hx' p hpm hpx' dvd_rfl
  rw [hxp] at hsq
  exact ⟨z, hzm, hsq⟩

end NL5

/-- **`short_lower_bounded`**, with `B = 3 * 2^21`. -/
theorem short_lower_bounded :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b - a ≤ d - c → b ≤ B := by
  refine ⟨3 * 2 ^ 21, ?_⟩
  intro a b c d N hS hlen
  have h1 := short_lower_len_third a b c d N hS hlen
  have h2 := NL5.upper_len_small_gen
    (fun k M hk h2k => SylvesterSchurOMA.sylvester_large k M hk h2k)
    (fun k hk => SylvesterSchurOMA.three_pc_lt hk) hS h1
    (fun q hq x₁ hx₁ x₂ hx₂ hq1 hq2 => NL5.uniq_of_short hx₁ hx₂ (by omega) hq1 hq2)
  omega

/-- **`upper_long_bounded`**: every solution with `b ≤ 2 L + 1` (`L = d - c + 1`) has
`b < 3 · 2^21`.  No condition on `c < d`, on the lower length or on `2a ≤ b`. -/
theorem upper_long_bounded :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ 2 * (d - c + 1) + 1 → b ≤ B := by
  refine ⟨3 * 2 ^ 21, ?_⟩
  intro a b c d N hS h3
  have ha : 1 ≤ a := hS.1
  have hL := NL5.upper_len_small_gen
    (fun k M hk h2k => SylvesterSchurOMA.sylvester_large k M hk h2k)
    (fun k hk => SylvesterSchurOMA.three_pc_lt hk) hS (by omega)
    (fun q hq => NL5.uniq_of_half ha (by omega))
  omega

/-`singleton_top_bounded` (singleton upper block, `b < 2a`): `b ≤ 9` -/

/-- Convexity-type bound: `1/(a+i) ≤ 1/a - i/(2a²)` for `i ≤ a`, summed. -/
lemma sum_range_inv_le (a : ℕ) (ha : 1 ≤ a) :
    ∀ m : ℕ, m ≤ a + 1 →
      ∑ i ∈ Finset.range m, ((a + i : ℕ) : ℚ)⁻¹
        ≤ (m : ℚ) / a - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
    have hkq : (k : ℚ) ≤ a := by exact_mod_cast (by omega : k ≤ a)
    have hk0 : (0 : ℚ) ≤ k := by positivity
    have hterm : ((a + k : ℕ) : ℚ)⁻¹ ≤ 1 / a - (k : ℚ) / (2 * (a : ℚ) ^ 2) := by
      push_cast
      have hpos : (0 : ℚ) < a + k := by linarith
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      have : (1 / (a : ℚ) - k / (2 * a ^ 2)) * (a + k)
          = 1 + (k : ℚ) * (a - k) / (2 * a ^ 2) := by
        field_simp; ring
      rw [this]
      have : (0 : ℚ) ≤ k * (a - k) / (2 * a ^ 2) := by
        apply div_nonneg
        · nlinarith
        · positivity
      linarith
    have heq : ((k + 1 : ℕ) : ℚ) / a - ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1)
        / (4 * (a : ℚ) ^ 2)
        = ((k : ℚ) / a - (k : ℚ) * ((k : ℚ) - 1) / (4 * (a : ℚ) ^ 2))
          + (1 / a - (k : ℚ) / (2 * (a : ℚ) ^ 2)) := by
      push_cast
      field_simp; ring
    rw [heq]
    linarith

lemma H_eq_sum_range (a b : ℕ) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = ∑ i ∈ Finset.range (b + 1 - a), ((a + i : ℕ) : ℚ)⁻¹ := by
  have : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]

theorem singleton_top_bounded :
    ∃ B, ∀ a b c N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ c ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b < 2 * a → b ≤ B := by
  refine ⟨9, ?_⟩
  intro a b c N h hb
  obtain ⟨ha, hab, hbc, -, hsum⟩ := h
  by_contra hcon
  have ha6 : 6 ≤ a := by omega
  have hHc : (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹) = (c : ℚ)⁻¹ := by simp
  rw [hHc] at hsum
  set m := b + 1 - a with hm
  have hma : m ≤ a := by omega
  have hbound := sum_range_inv_le a ha m (by omega)
  rw [← H_eq_sum_range a b] at hbound
  have haq : (6 : ℚ) ≤ a := by exact_mod_cast ha6
  have hmq : (m : ℚ) ≤ a := by exact_mod_cast hma
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hcq : (a : ℚ) < c := by exact_mod_cast (by omega : a < c)
  have hcinv : (c : ℚ)⁻¹ < 1 / a := by
    rw [inv_eq_one_div]; apply one_div_lt_one_div_of_lt <;> linarith
  -- upper bound < 1
  have hlt1 : (m : ℚ) / a - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) + 1 / a < 1 := by
    have hapos : (0 : ℚ) < a := by linarith
    have : (m : ℚ) / a - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) + 1 / a
        = (4 * a * m - m * (m - 1) + 4 * a) / (4 * a ^ 2) := by
      field_simp
    rw [this, div_lt_one (by positivity)]
    nlinarith
  have hHpos : 0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
    apply Finset.sum_pos
    · intro x hx
      have : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
      have : (0 : ℚ) < x := by exact_mod_cast this
      positivity
    · exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hcpos : (0 : ℚ) < (c : ℚ)⁻¹ := inv_pos.mpr (by linarith)
  have hNlt : (N : ℚ) < 1 := by linarith
  have hNpos : (0 : ℚ) < N := by linarith
  have h1 : N < 1 := by exact_mod_cast hNlt
  have h2 : 0 < N := by exact_mod_cast hNpos
  omega

/-`singleton_den`: in the singleton case `c = den H(a,b)` -/

theorem singleton_den : ∀ a b c N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ c ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → c = (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c N h
  obtain ⟨ha, hab, hbc, -, hsum⟩ := h
  have hc : c ≠ 0 := by omega
  have hHc : (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹) = (c : ℚ)⁻¹ := by simp
  have hEq : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) = ((N : ℤ) : ℚ) + (-(c : ℚ)⁻¹) := by
    rw [hHc] at hsum; push_cast; linarith
  rw [hEq, Rat.intCast_add_den, Rat.neg_den, Rat.inv_natCast_den, if_neg hc]

/-`wide_top_bounded`: `c < d`, long lower block, `b < 2a` -/

namespace NL4W

open Finset NL5

/-- Each term of `∑_{lo ≤ x < hi} 1/x` is at most `1/lo`. -/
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

/-- For `b < 2a` and `a ≥ 8`, the lower block sums to at most `11/12`. -/
lemma lower_le (a b : ℕ) (ha : 8 ≤ a) (hb : b < 2 * a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ 11 / 12 := by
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

open NL5 NL4W Finset in
/-- **`wide_top_bounded`**, with `B = 3 * 2^14 + 2`. -/
theorem wide_top_bounded :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → c < d → d - c < b - a → b < 2 * a → b ≤ B := by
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
      have := H_pos_nl2 a b ha hab
      have := H_pos_nl2 c d hc1 hcd'
      linarith
    have hne : N ≠ 0 := by
      intro h0; rw [h0] at hNpos; norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hHcd : (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) ≤ (x : ℚ) / c := by
    refine (H_le_card_div c d hc1).trans (div_le_div_of_nonneg_right ?_ hc0.le)
    exact_mod_cast (show d + 1 - c ≤ x by omega)
  by_contra hB
  push Not at hB
  rcases le_or_gt (3 * x + 3) b with hnear | hdeep
  · -- near: both blocks are too light
    have hHab := H_le_card_div a b ha
    have ha0 : (0:ℚ) < a := by exact_mod_cast ha
    have h1 : (∑ i ∈ Finset.Icc a b, ((i : ℕ) : ℚ)⁻¹) < 1 / 2 := by
      refine lt_of_le_of_lt hHab ?_
      rw [div_lt_iff₀ ha0]
      have e : ((b + 1 - a : ℕ) : ℚ) = (x : ℚ) + 1 := by
        rw [show b + 1 - a = x + 1 by omega]; push_cast; ring
      have : (2 * x + 3 : ℚ) ≤ a := by exact_mod_cast (show 2 * x + 3 ≤ a by omega)
      linarith
    have h2 : (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) < 1 / 3 := by
      refine lt_of_le_of_lt hHcd ?_
      rw [div_lt_iff₀ hc0]
      have : (3 * x + 4 : ℚ) ≤ c := by exact_mod_cast (show 3 * x + 4 ≤ c by omega)
      linarith
    linarith
  · -- deep: Sylvester–Schur prime `p > x` in the lower block
    have hx14 : 2 ^ 14 ≤ x := by omega
    obtain ⟨p, hp, hpx, hpC⟩ := SylvesterSchurOMA.sylvester_large x b hx14 (by omega)
    have hpD : p ∣ b.descFactorial x := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hpC _
    obtain ⟨y, hy, hpy⟩ := prime_dvd_block hp (by omega) hpD
    have hy' : y ∈ Icc a b := by rw [mem_Icc] at hy ⊢; omega
    have hy0 : 0 < y := by rw [mem_Icc] at hy'; omega
    have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 hq1 hq2 => uniq_of_short h1 h2 (by omega) hq1 hq2
    -- the upper block must contain a multiple of `p`
    have hz : ∃ z ∈ Icc c d, p ∣ z := by
      by_contra hno
      push Not at hno
      have hR : ¬ p ∣ (∑ z ∈ (Icc a b).erase y, (z : ℚ)⁻¹).den :=
        PI_sum hp _ (fun z hz hpz =>
          (ne_of_mem_erase hz) (hux z (mem_of_mem_erase hz) y hy' hpz hpy))
      have hU : ¬ p ∣ (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hno
      rw [H_split hy'] at hsum
      have hinv : ¬ p ∣ ((y : ℚ)⁻¹).den := by
        have : (y : ℚ)⁻¹ = (N : ℚ) - ∑ z ∈ (Icc a b).erase y, (z : ℚ)⁻¹
            - (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) := by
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
    have hHab : (∑ i ∈ Finset.Icc a b, ((i : ℕ) : ℚ)⁻¹) ≤ 11 / 12 :=
      lower_le a b (by omega) hb2
    have h2 : (∑ i ∈ Finset.Icc c d, ((i : ℕ) : ℚ)⁻¹) < 1 / 12 := by
      refine lt_of_le_of_lt hHcd ?_
      rw [div_lt_iff₀ hc0]
      have : (12 * x : ℚ) < c := by exact_mod_cast hc12
      linarith
    linarith

/-PART E: partner lower bound, matched binomial bound, and the
cases `b ≤ K * L` for every fixed `K` -/

/-`partner_lower_bound`, definitions unfolded -/
namespace PLB

lemma sum_inv_coprime (q : ℕ) (hq : q.Prime) (T : Finset ℕ)
    (hT : ∀ x ∈ T, 0 < x ∧ ¬ q ∣ x) :
    ∃ n : ℤ, ∃ s : ℕ, 0 < s ∧ ¬ q ∣ s ∧ ∑ x ∈ T, ((x : ℚ))⁻¹ = (n : ℚ) / s := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 1, by norm_num, hq.not_dvd_one, by simp⟩
  | insert y T hy ih =>
    obtain ⟨n, s, hs, hqs, hsum⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    obtain ⟨hy0, hqy⟩ := hT y (Finset.mem_insert_self y T)
    refine ⟨n * y + s, s * y, Nat.mul_pos hs hy0, ?_, ?_⟩
    · intro h
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact hqs h
      · exact hqy h
    · rw [Finset.sum_insert hy, hsum]
      have : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
      have : (y : ℚ) ≠ 0 := by exact_mod_cast hy0.ne'
      push_cast
      field_simp
      ring

lemma H_split (q a b : ℕ) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) =
      ∑ x ∈ (Finset.Icc a b).filter (fun x => ¬ q ∣ x), ((x : ℚ))⁻¹ +
      ∑ x ∈ (Finset.Icc a b).filter (fun x => q ∣ x), ((x : ℚ))⁻¹ := by
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma coprime_part (q a b : ℕ) (hq : q.Prime) (ha : 1 ≤ a) :
    ∃ n : ℤ, ∃ s : ℕ, 0 < s ∧ ¬ q ∣ s ∧
      ∑ x ∈ (Finset.Icc a b).filter (fun x => ¬ q ∣ x), ((x : ℚ))⁻¹ = (n : ℚ) / s := by
  apply sum_inv_coprime q hq
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx
  exact ⟨by omega, hx.2⟩

lemma lcm_pos (K : ℕ) : 0 < (Finset.Icc 1 K).lcm id := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  simp at h

/-- The `q`-multiples of the lower block contribute `A / (Λ q)` with `0 < A ≤ K Λ`. -/
lemma lower_part (K a b q : ℕ) (hq : q.Prime) (ha : 1 ≤ a) (hb : b < K * q)
    (hx : ∃ x, a ≤ x ∧ x ≤ b ∧ q ∣ x) :
    ∃ A : ℕ, 0 < A ∧ A ≤ K * (Finset.Icc 1 K).lcm id ∧
      ∑ x ∈ (Finset.Icc a b).filter (fun x => q ∣ x), ((x : ℚ))⁻¹ =
        (A : ℚ) / ((Finset.Icc 1 K).lcm id * q) := by
  set Λ := (Finset.Icc 1 K).lcm id with hΛ
  have hΛpos : 0 < Λ := lcm_pos K
  have hq0 : 0 < q := hq.pos
  set F := (Finset.Icc a b).filter (fun x => q ∣ x) with hF
  have hmem : ∀ x ∈ F, 1 ≤ x / q ∧ x / q ≤ K ∧ x / q ∣ Λ ∧ q * (x / q) = x := by
    intro x hxF
    simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hxF
    obtain ⟨⟨hax, hxb⟩, hqx⟩ := hxF
    have hx' : q * (x / q) = x := Nat.mul_div_cancel' hqx
    have h1 : 1 ≤ x / q := by
      rcases Nat.eq_zero_or_pos (x / q) with h | h
      · rw [h] at hx'; omega
      · exact h
    have h2 : x / q < K := by
      rw [Nat.div_lt_iff_lt_mul hq0]; omega
    refine ⟨h1, h2.le, ?_, hx'⟩
    apply Finset.dvd_lcm (s := Finset.Icc 1 K) (f := id)
    simp only [Finset.mem_Icc]; omega
  refine ⟨∑ x ∈ F, Λ / (x / q), ?_, ?_, ?_⟩
  · obtain ⟨x, hax, hxb, hqx⟩ := hx
    have hxF : x ∈ F := by simp [hF, hax, hxb, hqx]
    apply Finset.sum_pos' (fun i _ => Nat.zero_le _)
    refine ⟨x, hxF, ?_⟩
    obtain ⟨h1, -, h3, -⟩ := hmem x hxF
    exact Nat.div_pos (Nat.le_of_dvd hΛpos h3) (by omega)
  · have hcard : F.card ≤ K := by
      calc F.card ≤ (Finset.Icc 1 K).card := by
            apply Finset.card_le_card_of_injOn (fun x => x / q)
            · intro x hxF
              obtain ⟨h1, h2, -, -⟩ := hmem x hxF
              simp only [Finset.coe_Icc, Set.mem_Icc]; omega
            · intro x hxF y hyF hxy
              obtain ⟨-, -, -, h4⟩ := hmem x hxF
              obtain ⟨-, -, -, h4'⟩ := hmem y hyF
              simp only at hxy
              rw [← h4, ← h4', hxy]
        _ = K := by simp
    calc ∑ x ∈ F, Λ / (x / q) ≤ ∑ _x ∈ F, Λ :=
          Finset.sum_le_sum (fun x _ => Nat.div_le_self _ _)
      _ = F.card * Λ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * Λ := Nat.mul_le_mul_right _ hcard
  · push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hxF
    obtain ⟨h1, -, h3, h4⟩ := hmem x hxF
    rw [Nat.cast_div h3 (by exact_mod_cast (show x / q ≠ 0 by omega))]
    have hx : (x : ℚ) = q * ((x / q : ℕ) : ℚ) := by exact_mod_cast h4.symm
    rw [hx]
    have : ((x / q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show x / q ≠ 0 by omega)
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have : (Λ : ℚ) ≠ 0 := by exact_mod_cast hΛpos.ne'
    field_simp

/-- The upper block (of length `< q`) contains at most one multiple of `q`. -/
lemma upper_part (q c d : ℕ) (hdc : d - c < q) :
    (Finset.Icc c d).filter (fun x => q ∣ x) = ∅ ∨
      ∃ y, c ≤ y ∧ y ≤ d ∧ q ∣ y ∧ (Finset.Icc c d).filter (fun x => q ∣ x) = {y} := by
  rcases Finset.eq_empty_or_nonempty ((Finset.Icc c d).filter (fun x => q ∣ x)) with h | h
  · exact Or.inl h
  · right
    obtain ⟨y, hy⟩ := h
    have hy' := hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy'
    refine ⟨y, hy'.1.1, hy'.1.2, hy'.2, ?_⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, ?_⟩
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    rcases le_total y z with hyz | hyz
    · have : q ∣ z - y := Nat.dvd_sub hz.2 hy'.2
      rcases Nat.eq_zero_or_pos (z - y) with h0 | h0
      · omega
      · have := Nat.le_of_dvd h0 this; omega
    · have : q ∣ y - z := Nat.dvd_sub hy'.2 hz.2
      rcases Nat.eq_zero_or_pos (y - z) with h0 | h0
      · omega
      · have := Nat.le_of_dvd h0 this; omega

/-- **`partner_lower_bound`**.  `Λ = lcm(1..K)`.  If a prime `q > K Λ` with
`b < K q` and `d - c < q` divides an element of the lower block, the upper block contains a
multiple `y` of `q` with `q (q - Λ) ≤ K Λ y`. -/
theorem partner_lower_bound :
    ∀ K a b c d N q, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → q.Prime → K * (Finset.Icc 1 K).lcm id < q → b < K * q →
      d - c < q → (∃ x, a ≤ x ∧ x ≤ b ∧ q ∣ x) →
      ∃ y, c ≤ y ∧ y ≤ d ∧ q ∣ y ∧
        q * (q - (Finset.Icc 1 K).lcm id) ≤ K * (Finset.Icc 1 K).lcm id * y := by
  intro K a b c d N q hS hq hKq hb hdc hx
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  set Λ := (Finset.Icc 1 K).lcm id with hΛ
  have hΛpos : 0 < Λ := lcm_pos K
  have hq0 : 0 < q := hq.pos
  obtain ⟨n1, s1, hs1, hqs1, h1⟩ := coprime_part q a b hq ha
  obtain ⟨n2, s2, hs2, hqs2, h2⟩ := coprime_part q c d hq (by omega)
  obtain ⟨A, hA0, hAK, hA⟩ := lower_part K a b q hq ha hb hx
  rw [← hΛ] at hA hAK
  rw [H_split q a b, H_split q c d, h1, h2, hA] at hsum
  have hqs : ¬ q ∣ s1 * s2 := fun h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hqs1 h
    · exact hqs2 h
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hs1Q : (s1 : ℚ) ≠ 0 := by exact_mod_cast hs1.ne'
  have hs2Q : (s2 : ℚ) ≠ 0 := by exact_mod_cast hs2.ne'
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hΛQ : (Λ : ℚ) ≠ 0 := by exact_mod_cast hΛpos.ne'
  rcases upper_part q c d hdc with hU | ⟨y, hcy, hyd, hqy, hU⟩
  · exfalso
    rw [hU, Finset.sum_empty] at hsum
    have hZ : (n1 * s2 + n2 * s1 : ℤ) * Λ * q + A * (s1 * s2) = N * (s1 * s2) * Λ * q := by
      have : ((n1 * s2 + n2 * s1 : ℤ) * Λ * q + A * (s1 * s2) : ℤ) =
          ((N * (s1 * s2) * Λ * q : ℤ) : ℚ) := by
        push_cast
        rw [← hsum]
        field_simp
        ring
      exact_mod_cast this
    have hdvd : (q : ℤ) ∣ ((A * (s1 * s2) : ℕ) : ℤ) := by
      refine ⟨N * (s1 * s2) * Λ - (n1 * s2 + n2 * s1) * Λ, ?_⟩
      push_cast; linarith
    rw [Int.natCast_dvd_natCast] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · have := Nat.le_of_dvd hA0 h
      have : A < q := lt_of_le_of_lt hAK hKq
      omega
    · exact hqs h
  · refine ⟨y, hcy, hyd, hqy, ?_⟩
    obtain ⟨t, rfl⟩ := hqy
    rw [hU, Finset.sum_singleton] at hsum
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; omega
      · exact h
    have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hZ : (n1 * s2 + n2 * s1 : ℤ) * Λ * q * t + (s1 * s2) * (A * t + Λ) =
        N * (s1 * s2) * Λ * q * t := by
      have : (((n1 * s2 + n2 * s1 : ℤ) * Λ * q * t + (s1 * s2) * (A * t + Λ) : ℤ) : ℚ) =
          ((N * (s1 * s2) * Λ * q * t : ℤ) : ℚ) := by
        push_cast
        rw [← hsum]
        push_cast
        field_simp
        ring
      exact_mod_cast this
    have hdvd : (q : ℤ) ∣ (((s1 * s2) * (A * t + Λ) : ℕ) : ℤ) := by
      refine ⟨N * (s1 * s2) * Λ * t - (n1 * s2 + n2 * s1) * Λ * t, ?_⟩
      push_cast; linarith
    rw [Int.natCast_dvd_natCast] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · exact absurd h hqs
    · have hle := Nat.le_of_dvd (by positivity) h
      have h3 : q - Λ ≤ A * t := by omega
      calc q * (q - Λ) ≤ q * (A * t) := Nat.mul_le_mul_left _ h3
        _ ≤ q * (K * Λ * t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hAK)
        _ = K * Λ * (q * t) := by ring

end PLB

/-`choose_le_matched`, definitions unfolded -/
namespace NL3M

open Finset NL5

lemma PI_mul {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q * r).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.mul_den_dvd q r)) with h1 | h1
  exacts [hq h1, hr h1]

lemma PI_sum_gen {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℚ}
    (hs : ∀ z ∈ s, ¬ p ∣ (f z).den) : ¬ p ∣ (∑ z ∈ s, f z).den := by
  induction s using Finset.induction_on with
  | empty => simpa using PI_nat hp 0
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    exact PI_add hp (hs z (mem_insert_self z s)) (ih fun w hw => hs w (mem_insert_of_mem hw))

/-- `p / x` is `p`-integral when `p² ∤ x`. -/
lemma PI_p_div {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (hx2 : ¬ p ^ 2 ∣ x) :
    ¬ p ∣ ((p : ℚ) * (x : ℚ)⁻¹).den := by
  by_cases hpx : p ∣ x
  · obtain ⟨x', rfl⟩ := hpx
    have hx'0 : x' ≠ 0 := by rintro rfl; simp at hx
    have hpx' : ¬ p ∣ x' := by
      rintro ⟨t, rfl⟩; exact hx2 ⟨t, by ring⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : (p : ℚ) * ((p * x' : ℕ) : ℚ)⁻¹ = (x' : ℚ)⁻¹ := by
      push_cast; field_simp
    rw [this]; exact PI_inv hp hpx'
  · exact PI_mul hp (PI_nat hp p) (PI_inv hp hpx)

/-- `p / y` is not `p`-integral when `p² ∣ y`. -/
lemma not_PI_p_div {p y : ℕ} (hp : p.Prime) (hy : 0 < y) (hy2 : p ^ 2 ∣ y) :
    ¬ ¬ p ∣ ((p : ℚ) * (y : ℚ)⁻¹).den := by
  obtain ⟨t, rfl⟩ := hy2
  have ht : t ≠ 0 := by rintro rfl; simp at hy
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (p : ℚ) * ((p ^ 2 * t : ℕ) : ℚ)⁻¹ = ((p * t : ℕ) : ℚ)⁻¹ := by
    push_cast; field_simp
  rw [this]
  rw [Rat.inv_natCast_den, if_neg (Nat.mul_ne_zero hp.ne_zero ht)]
  exact fun h => h (dvd_mul_right p t)

/-- Core matching facts for a prime `p > L` dividing an upper-block element. -/
lemma matched_facts {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hp : p.Prime)
    (hpL : d - c < p) (hb : b < p ^ 2)
    (hy : y ∈ Icc c d) (hpy : p ∣ y) :
    p ≤ b ∧ ¬ p ^ 2 ∣ y := by
  have huy : ∀ z ∈ Icc c d, p ∣ z → z = y := fun z hz hpz => uniq_of_short hz hy hpL hpz hpy
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hy0 : 0 < y := by rw [mem_Icc] at hy; omega
  have hR : ¬ p ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den := by
    apply PI_sum hp
    intro z hz hpz
    exact (Finset.ne_of_mem_erase hz) (huy z (Finset.mem_of_mem_erase hz) hpz)
  rw [H_split hy] at hsum
  constructor
  · by_contra hcon
    have hx : ∀ x ∈ Icc a b, ¬ p ∣ x := by
      intro x hx hpx
      exact hcon (le_trans (Nat.le_of_dvd (by rw [mem_Icc] at hx; omega) hpx)
        (mem_Icc.mp hx).2)
    have hA : ¬ p ∣ (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hx
    have hinv : ¬ p ∣ ((y : ℚ)⁻¹).den := by
      have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hy0.ne']
    exact hpy
  · intro hy2
    have hA : ¬ p ∣ ((p : ℚ) * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)).den := by
      rw [Finset.mul_sum]
      apply PI_sum_gen hp
      intro x hx
      rw [mem_Icc] at hx
      refine PI_p_div hp (by omega) ?_
      intro h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hR' : ¬ p ∣ ((p : ℚ) * ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den :=
      PI_mul hp (PI_nat hp p) hR
    have : (p : ℚ) * (y : ℚ)⁻¹ = ((p * N : ℕ) : ℚ)
        - (p : ℚ) * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
        - (p : ℚ) * ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by
      push_cast; rw [← hsum]; ring
    apply not_PI_p_div hp hy0 hy2
    rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp _) hA) hR'

/-- A prime `p > L` occurring in `choose d L` occurs to the first power only, and `p ≤ b`. -/
lemma large_prime_facts {a b c d N p : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hb : b < (d - c + 1) ^ 2)
    (hp : p.Prime) (hpL : d - c + 1 < p) (hpC : p ∣ d.choose (d - c + 1)) :
    p ≤ b ∧ (d.choose (d - c + 1)).factorization p ≤ 1 := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  set L := d - c + 1 with hL
  have hLd : L ≤ d := by omega
  have hb2 : b < p ^ 2 := lt_of_lt_of_le hb (Nat.pow_le_pow_left hpL.le 2)
  have hdesc : d.descFactorial L = L.factorial * d.choose L :=
    Nat.descFactorial_eq_factorial_mul_choose d L
  have hpD : p ∣ d.descFactorial L := hdesc ▸ dvd_mul_of_dvd_right hpC _
  obtain ⟨y, hy, hpy⟩ := prime_dvd_block hp hLd hpD
  have hc' : d + 1 - L = c := by omega
  rw [hc'] at hy
  obtain ⟨hpb, hy2⟩ := matched_facts hS' hp (by omega) hb2 hy hpy
  refine ⟨hpb, ?_⟩
  have hC0 : d.choose L ≠ 0 := (Nat.choose_pos hLd).ne'
  have hD0 : d.descFactorial L ≠ 0 := by
    rw [hdesc]; exact Nat.mul_ne_zero (Nat.factorial_ne_zero L) hC0
  have h1 : (d.choose L).factorization p ≤ (d.descFactorial L).factorization p :=
    (Nat.factorization_le_iff_dvd hC0 hD0).mpr (hdesc ▸ dvd_mul_left _ _) p
  refine le_trans h1 ?_
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by rw [mem_range] at hi; omega)]
  rw [mem_Icc] at hy
  have hi0 : d - y ∈ range L := by rw [mem_range]; omega
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem (d - y) hi0]
  · have hdy : d - (d - y) = y := by omega
    rw [hdy]
    by_contra hcon
    push Not at hcon
    exact hy2 ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hcon)
  · intro i hi hne
    rw [mem_range] at hi
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpi
    have := uniq_of_short (lo := c) (hi := d) (mem_Icc.mpr ⟨by omega, by omega⟩)
      (mem_Icc.mpr hy) (by omega) hpi hpy
    omega

end NL3M

open Finset NL3M in
/-- **`choose_le_matched`** (`L := d - c + 1`):
`choose d L ≤ d^π(L) · 4^b` whenever `b < L²`. -/
theorem choose_le_matched : ∀ a b c d N, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b < (d - c + 1) ^ 2 →
    Nat.choose d (d - c + 1) ≤ d ^ (Nat.primeCounting (d - c + 1)) * 4 ^ b := by
  intro a b c d N hS hb
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS'
  set L := d - c + 1 with hL
  have hLd : L ≤ d := by omega
  have hd : 0 < d := by omega
  set C := d.choose L with hCdef
  have hC0 : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hCeq : C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hC0]
    rw [Finsupp.prod, Nat.support_factorization]
  rw [hCeq, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (fun p => p ≤ L)]
  apply Nat.mul_le_mul
  · refine le_trans (Finset.prod_le_pow_card _ _ d
      (fun p _ => Nat.pow_factorization_choose_le hd)) ?_
    apply Nat.pow_le_pow_right hd
    have hsub : C.primeFactors.filter (fun p => p ≤ L) ⊆
        (Finset.range (L + 1)).filter Nat.Prime := by
      intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp.1⟩
    refine le_trans (Finset.card_le_card hsub) (le_of_eq ?_)
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  · have hfacts : ∀ p ∈ C.primeFactors.filter (fun p => ¬ p ≤ L),
        p ≤ b ∧ C.factorization p = 1 := by
      intro p hp
      rw [mem_filter] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp.1
      have hpC := Nat.dvd_of_mem_primeFactors hp.1
      obtain ⟨h1, h2⟩ := large_prime_facts hS hb hpp (by omega) hpC
      have h3 : 0 < C.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hpp hC0).mp hpC
      have h2' : C.factorization p ≤ 1 := h2
      exact ⟨h1, by omega⟩
    rw [Finset.prod_congr rfl (fun p hp => by rw [(hfacts p hp).2, pow_one])]
    refine le_trans ?_ (primorial_le_four_pow b)
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      have := (hfacts p hp).1
      rw [mem_filter] at hp ⊢
      exact ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp.1⟩
    · intro p hp _
      rw [mem_filter] at hp
      exact hp.2.one_lt.le

/-New in R5: `c_ge_sq_K` and `upper_len_K_bounded` -/
namespace KL

open Finset NL5

/-- If a prime `q` divides the unique `q`-multiple `y` of a short upper block, the lower
block contains a multiple of `q` (otherwise `1/y` would be `q`-integral). -/
lemma lower_has_multiple {a b c d N q y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hq : q.Prime) (hdc : d - c < q)
    (hy : y ∈ Icc c d) (hqy : q ∣ y) : ∃ x, a ≤ x ∧ x ≤ b ∧ q ∣ x := by
  by_contra hno
  push Not at hno
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hy0 : 0 < y := by rw [mem_Icc] at hy; omega
  have hA : ¬ q ∣ (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den :=
    PI_sum hq _ (fun x hx => by rw [mem_Icc] at hx; exact hno x hx.1 hx.2)
  have hR : ¬ q ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den :=
    PI_sum hq _ (fun z hz hqz =>
      (ne_of_mem_erase hz) (uniq_of_short (mem_of_mem_erase hz) hy hdc hqz hqy))
  rw [H_split hy] at hsum
  have hinv : ¬ q ∣ ((y : ℚ)⁻¹).den := by
    have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
        - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
    rw [this]; exact PI_sub hq (PI_sub hq (PI_nat hq N) hA) hR
  apply hinv
  rw [Rat.inv_natCast_den, if_neg hy0.ne']
  exact hqy

/-- **`c_ge_sq_K`**.  With `L = d - c + 1` and `Λ = lcm(1..K)`: if `b ≤ K L`
and `L ≥ 4 K Λ + 2^14`, then `L² ≤ 4 K Λ · c`.  A Sylvester–Schur prime `q > L` divides the
upper block; it has a lower partner, and `partner_lower_bound` puts its upper multiple at
height `≳ q² / (K Λ)`. -/
theorem c_ge_sq_K
    (hSyl : ∀ k M : ℕ, 2 ^ 14 ≤ k → 2 * k ≤ M → ∃ p, p.Prime ∧ k < p ∧ p ∣ M.choose k)
    (K : ℕ) (hK : 1 ≤ K) {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ))
    (hb : b ≤ K * (d - c + 1))
    (hL : 4 * (K * (Finset.Icc 1 K).lcm id) + 2 ^ 14 ≤ d - c + 1) :
    (d - c + 1) ^ 2 ≤ 4 * (K * (Finset.Icc 1 K).lcm id) * c := by
  have hS' := hS
  have hcL := upper_start hS
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hΛpos : 0 < (Finset.Icc 1 K).lcm id := PLB.lcm_pos K
  have hKΛ : (Finset.Icc 1 K).lcm id ≤ K * (Finset.Icc 1 K).lcm id :=
    Nat.le_mul_of_pos_left _ hK
  obtain ⟨q, hq, hLq, hqC⟩ := hSyl (d - c + 1) d (by omega) (by omega)
  have hqD : q ∣ d.descFactorial (d - c + 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hqC _
  obtain ⟨y0, hy0, hqy0⟩ := prime_dvd_block hq (by omega) hqD
  have hc' : d + 1 - (d - c + 1) = c := by omega
  rw [hc'] at hy0
  have hdc : d - c < q := by omega
  have hx := lower_has_multiple hS' hq hdc hy0 hqy0
  have hbK : b < K * q := lt_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_left hLq hK)
  obtain ⟨y, hcy, hyd, -, hineq⟩ :=
    PLB.partner_lower_bound K a b c d N q hS' hq (by omega) hbK hdc hx
  generalize (Finset.Icc 1 K).lcm id = Λ at *
  generalize hP : K * Λ = P at *
  have h1 : q * q ≤ 2 * (q * (q - Λ)) := by
    calc q * q ≤ q * (2 * (q - Λ)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (q * (q - Λ)) := by ring
  have h4 : P * y ≤ P * (2 * c) := Nat.mul_le_mul_left _ (by omega)
  have h5 : (d - c + 1) * (d - c + 1) ≤ q * q := Nat.mul_le_mul hLq.le hLq.le
  calc (d - c + 1) ^ 2 = (d - c + 1) * (d - c + 1) := sq _
    _ ≤ q * q := h5
    _ ≤ 2 * (q * (q - Λ)) := h1
    _ ≤ 2 * (P * y) := Nat.mul_le_mul_left _ hineq
    _ ≤ 2 * (P * (2 * c)) := Nat.mul_le_mul_left _ h4
    _ = 4 * P * c := by ring

/-- **`upper_len_K_bounded`**.  For every fixed `K`, solutions with
`b ≤ K (d - c + 1)` have bounded `b`.  With `L = d - c + 1` large, `choose_le_matched` and
`π(L) < L/3` give `c^(L - π(L)) ≤ (2 · 4^K · L)^L`, while `c_ge_sq_K` gives `L² ≤ C c`; together `L ≤ (C · 2 · 4^K)^3`. -/
theorem upper_len_K_bounded
    (hSyl : ∀ k M : ℕ, 2 ^ 14 ≤ k → 2 * k ≤ M → ∃ p, p.Prime ∧ k < p ∧ p ∣ M.choose k)
    (h3pc : ∀ k : ℕ, 34 ≤ k → 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k)
    (K : ℕ) :
    ∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ K * (d - c + 1) → b ≤ B := by
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · refine ⟨0, fun a b c d N _ hb => ?_⟩
    subst hK0; simpa using hb
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * (K * (Finset.Icc 1 K).lcm id) + 2 ^ 14 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * 4 ^ K := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (C * M) ^ 3 := ⟨_, rfl⟩
  refine ⟨K * (Q + C + K + 34), ?_⟩
  intro a b c d N hS hb
  by_contra hcon
  push Not at hcon
  have hS' := hS
  have hcL := upper_start hS
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  obtain ⟨L, hL⟩ : ∃ L, L = d - c + 1 := ⟨_, rfl⟩
  rw [← hL] at hb hcL
  have hLT : Q + C + K + 34 ≤ L := by
    by_contra h
    push Not at h
    have : K * L ≤ K * (Q + C + K + 34) := Nat.mul_le_mul_left _ h.le
    omega
  have hKL : K * L < L * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hbL2 : b < (d - c + 1) ^ 2 := by rw [← hL, sq]; omega
  have hNL3 := choose_le_matched a b c d N hS' hbL2
  have hNL4 := c_ge_sq_K hSyl K hK hS' (by rw [← hL]; exact hb) (by rw [← hL]; omega)
  rw [← hL] at hNL3 hNL4
  have hNL4' : L ^ 2 ≤ C * c := le_trans hNL4 (Nat.mul_le_mul_right _ (by omega))
  have hpc : Nat.primeCounting L = ((Finset.range (L + 1)).filter Nat.Prime).card := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hP3 : 3 * Nat.primeCounting L < L := by rw [hpc]; exact h3pc L (by omega)
  generalize Nat.primeCounting L = P at hNL3 hP3
  have hdL : d.descFactorial L = L.factorial * d.choose L := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hcd1 : d + 1 - L = c := by omega
  have hdesc1 : c ^ L ≤ d.descFactorial L := by
    have := Nat.pow_sub_le_descFactorial d L
    rwa [hcd1] at this
  have h1 : c ^ L ≤ L ^ L * (d ^ P * 4 ^ b) := by
    calc c ^ L ≤ d.descFactorial L := hdesc1
      _ = L.factorial * d.choose L := hdL
      _ ≤ L ^ L * (d ^ P * 4 ^ b) := Nat.mul_le_mul (Nat.factorial_le_pow L) hNL3
  have hd2 : d ≤ 2 * c := by omega
  have h4b : 4 ^ b ≤ 4 ^ (K * L) := Nat.pow_le_pow_right (by norm_num) hb
  have hdP : d ^ P ≤ (2 * c) ^ P := Nat.pow_le_pow_left hd2 P
  have h2 : c ^ L ≤ L ^ L * ((2 * c) ^ P * 4 ^ (K * L)) :=
    le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul hdP h4b))
  have hsplit : c ^ L = c ^ (L - P) * c ^ P := by
    rw [← pow_add]; congr 1; omega
  have hc0 : 0 < c := by omega
  have h3 : c ^ (L - P) ≤ L ^ L * (2 ^ P * 4 ^ (K * L)) := by
    have hcP : 0 < c ^ P := by positivity
    rw [hsplit, mul_pow] at h2
    have e : L ^ L * (2 ^ P * c ^ P * 4 ^ (K * L)) = (L ^ L * (2 ^ P * 4 ^ (K * L))) * c ^ P := by
      ring
    rw [e] at h2
    exact Nat.le_of_mul_le_mul_right h2 hcP
  have h2P : 2 ^ P ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : c ^ (L - P) ≤ (L * M) ^ L := by
    calc c ^ (L - P) ≤ L ^ L * (2 ^ P * 4 ^ (K * L)) := h3
      _ ≤ L ^ L * (2 ^ L * 4 ^ (K * L)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2P)
      _ = (L * M) ^ L := by rw [hM, pow_mul, mul_pow, mul_pow]
  have hC1 : 1 ≤ C := by omega
  have h6 : (L ^ 2) ^ (L - P) ≤ C ^ L * (L * M) ^ L := by
    calc (L ^ 2) ^ (L - P) ≤ (C * c) ^ (L - P) := Nat.pow_le_pow_left hNL4' _
      _ = C ^ (L - P) * c ^ (L - P) := mul_pow _ _ _
      _ ≤ C ^ L * (L * M) ^ L :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hC1 (by omega)) h4
  have h7 : (L ^ 2) ^ (L - P) = L ^ L * L ^ (L - 2 * P) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h8 : C ^ L * (L * M) ^ L = L ^ L * (C * M) ^ L := by
    rw [mul_pow, mul_pow]; ring
  have h9 : L ^ (L - 2 * P) ≤ (C * M) ^ L := by
    rw [h7, h8] at h6
    have hL0 : 0 < L := by omega
    exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hL0)
  have h10 : L ^ L ≤ ((C * M) ^ 3) ^ L := by
    calc L ^ L ≤ L ^ (3 * (L - 2 * P)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (L ^ (L - 2 * P)) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ ((C * M) ^ L) ^ 3 := Nat.pow_le_pow_left h9 3
      _ = ((C * M) ^ 3) ^ L := by rw [← pow_mul, ← pow_mul, Nat.mul_comm L 3]
  have h11 : L ≤ (C * M) ^ 3 := (Nat.pow_le_pow_iff_left (by omega)).mp h10
  rw [← hQ] at h11
  omega

end KL

end Erdos288

/-The reduction -/

namespace OMA.R_Erdos288_erdos_288_R5

/-- **H1 (residual stratum, singleton upper block).**
For `2a ≤ b < c` with `H(a,b) + 1/c ∈ ℕ`, `b` is bounded.  Two facts proved in this file are
available as assumptions: `c = den H(a,b)`, and `p² ∣ p + c` for every prime `p` with
`p ≤ b < 2p`.  This is the `2a ≤ b` half of the one-term case; the half `b < 2a` is proved
above (`b ≤ 9`). -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a b c N : ℕ, 1 ≤ a → 2 * a ≤ b → b < c →
    c = (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den →
    (∀ p : ℕ, p.Prime → p ≤ b → b < 2 * p → p ^ 2 ∣ p + c) →
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((N : ℕ) : ℚ) → b ≤ B

/-- **H2 (residual stratum, upper block of at least two terms, sublinear length).**
For SOME constant `K` (the prover may choose it as large as wanted): separated blocks
`[a,b] < [c,d]` with `c < d`, `2a ≤ b`, `K (d-c+1) < b`, `2(d-c+1)+1 < b` and integral sum
have bounded `b`.  Two facts proved in this file are available as assumptions:
`d - c + 1 < c`, and every prime `p` with `p ≤ b < 2p` has a partner `y` in `[c,d]` with
`p² ∣ p + y`.  For every fixed `K` the complementary range `b ≤ K (d-c+1)` is proved above
(`KL.upper_len_K_bounded`), so only upper blocks of length `o(b)` remain. -/
def H2 : Prop :=
  ∃ K B : ℕ, ∀ a b c d N : ℕ, 1 ≤ a → 2 * a ≤ b → b < c → c < d →
    K * (d - c + 1) < b → 2 * (d - c + 1) + 1 < b → d - c + 1 < c →
    (∀ p : ℕ, p.Prime → p ≤ b → b < 2 * p → ∃ y ∈ Finset.Icc c d, p ^ 2 ∣ p + y) →
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ) → b ≤ B

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288 := by
  rintro ⟨B1, hB1⟩ ⟨K, B2, hB2⟩
  obtain ⟨B3, hB3⟩ := Erdos288.short_lower_bounded
  obtain ⟨B4, hB4⟩ := Erdos288.wide_top_bounded
  obtain ⟨B5, hB5⟩ := Erdos288.upper_long_bounded
  obtain ⟨B6, hB6⟩ := Erdos288.singleton_top_bounded
  obtain ⟨B7, hB7⟩ := Erdos288.KL.upper_len_K_bounded
    (fun k M hk h2k => SylvesterSchurOMA.sylvester_large k M hk h2k)
    (fun k hk => SylvesterSchurOMA.three_pc_lt hk) K
  apply target_of_bounded
  refine ⟨B1 + B2 + B3 + B4 + B5 + B6 + B7, fun a b c d N hS => ?_⟩
  -- solutions with `b ≤ 2L+1`: proved
  rcases Nat.lt_or_ge (2 * (d - c + 1) + 1) b with hres | hres
  swap
  · have := hB5 a b c d N hS hres
    omega
  -- solutions with `b ≤ K L`: proved
  rcases Nat.lt_or_ge (K * (d - c + 1)) b with hresK | hresK
  swap
  · have := hB7 a b c d N hS hresK
    omega
  -- short lower block: proved
  rcases Nat.lt_or_ge (d - c) (b - a) with hlong | hshort
  swap
  · have := hB3 a b c d N hS hshort
    omega
  have hcL := Erdos288.NL5.upper_start hS
  have hS0 := hS
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  rcases Nat.lt_or_ge b (2 * a) with h2 | h2
  · -- `b < 2a`: proved in both sub-cases
    rcases Nat.lt_or_ge c d with hcd' | hcd'
    · have := hB4 a b c d N hS0 hcd' hlong h2
      omega
    · have hdc : d = c := by omega
      subst hdc
      have := hB6 a b d N hS0 h2
      omega
  · -- residual stratum `2a ≤ b`, `2L+1 < b`, `K L < b`
    have hpart : ∀ p : ℕ, p.Prime → p ≤ b → b < 2 * p →
        ∃ y ∈ Finset.Icc c d, p ^ 2 ∣ p + y := fun p hp hpb hb2 =>
      Erdos288.NL5.half_prime_partner hS0 hp (by omega) hpb hb2 (by omega)
    rcases Nat.lt_or_ge c d with hcd' | hcd'
    · have := hB2 a b c d N ha h2 hbc hcd' hresK hres hcL hpart hsum
      omega
    · have hdc : d = c := by omega
      subst hdc
      have hden := Erdos288.singleton_den a b d N hS0
      have hcc : (∑ x ∈ Finset.Icc d d, ((x : ℕ) : ℚ)⁻¹) = ((d : ℕ) : ℚ)⁻¹ := by simp
      rw [hcc] at hsum
      have hpart' : ∀ p : ℕ, p.Prime → p ≤ b → b < 2 * p → p ^ 2 ∣ p + d := by
        intro p hp hpb hb2
        obtain ⟨y, hy, hsq⟩ := hpart p hp hpb hb2
        have hyd : y = d := by
          rw [Finset.mem_Icc] at hy
          omega
        rw [hyd] at hsq
        exact hsq
      have := hB1 a b d N ha h2 hbc hden hpart' hsum
      omega

end OMA.R_Erdos288_erdos_288_R5
