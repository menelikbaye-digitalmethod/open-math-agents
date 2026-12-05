import OMAStatements.S_oeis_a357777

/-!
# Proof of OEIS A357777: permutation of the positive integers

Let `b k = (terms k).headD 0 = a (k + 2)` and `s k = (terms k).sum`.
1. Induction shows `1 < b k`, `Nat.Coprime (b k) (s k)`, and `b` is well-defined and injective
   (since any prime `p | b k` does not divide `s k`, so large powers `p ^ e` are admissible).
2. Prime precedes its powers: if `b j = p ^ e` with `p` prime and `2 ≤ e`, then `p` already
   appeared before `j`, because `p | b (j - 1)` makes `p` admissible at step `j - 1`.
3. At least one prime divides infinitely many `b k`: if every prime divided only finitely many
   terms, then all late terms would be odd with all prime factors `> B₂` (the bound on even terms).
   At every late step `k` with `s k` odd, `2 * p` forces `b (k + 1) = p` (prime), and then
   `p ^ 2` unused forces `b (k + 2) ≤ p ^ 2`, forcing the next odd-sum step's prime `q = b (k + 3)`
   to satisfy `q < p` — an impossible infinite descent.
4. Once a prime `p` divides infinitely many `b k`, every power `p ^ e` appears. Then for any prime
   `q ≠ p` and `f ≥ 1`, if `m = p * q ^ f` were omitted, a late occurrence `b (k + 1) = p ^ e`
   forces `q | s (k + 1) = s k + p ^ e`, hence `q ∤ s k`, while `p ∤ s k` and `p | b k`, making
   `m` admissible at step `k` — contradiction. Thus every prime divides infinitely many terms, so
   every prime power appears.
5. Strong induction on `m.primeFactors.card`: if `m` with `r ≥ 2` prime factors were omitted,
   pick `p₁ ∈ m.primeFactors` and let `M = ∏ q ∈ m.primeFactors.erase p₁, q`. Every power `M ^ e`
   has `r - 1` prime factors and hence appears. At a late occurrence `b (k + 1) = M ^ e`,
   coprimality with `s (k + 1)` forces `p₁ | s (k + 1) = s k + M ^ e`, hence `p₁ ∤ s k`; meanwhile
   every other prime factor of `m` divides `b (k + 1)` and hence does not divide `s k`, and some
   such prime divides `b k`. Thus `m` is admissible at step `k`, contradicting `m < b (k + 1)`.
-/

namespace OMA.A357777Proof

open OMA.S_oeis_a357777

private noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

private noncomputable def s (k : ℕ) : ℕ := (terms k).sum

private lemma terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private lemma s_succ (k : ℕ) : s (k + 1) = b (k + 1) + s k := rfl

private lemma gcd_gt_one_of_prime_dvd {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hy0 : 0 < y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hy0) (Nat.dvd_gcd hx hy))

private lemma b_step_aux {k : ℕ} (hgt : 1 < b k) (hcop : Nat.gcd (b k) (s k) = 1) :
    (1 < b (k + 1) ∧ Nat.gcd (b (k + 1)) (s (k + 1)) = 1 ∧
      b (k + 1) ∉ terms k ∧ 1 < Nat.gcd (b (k + 1)) (b k) ∧ Nat.gcd (b (k + 1)) (s k) = 1) ∧
    ∀ y, 0 < y → y ∉ terms k → 1 < Nat.gcd y (b k) → Nat.gcd y (s k) = 1 → b (k + 1) ≤ y := by
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (show b k ≠ 1 by omega)
  have hps : ¬ p ∣ s k := by
    intro hdiv
    have hpd := Nat.dvd_gcd hpb hdiv
    rw [hcop] at hpd
    exact hp.not_dvd_one hpd
  have hcop_pow : ∀ e : ℕ, Nat.gcd (p ^ e) (s k) = 1 := fun e =>
    ((hp.coprime_iff_not_dvd.mpr hps).pow_left e).gcd_eq_one
  let e := s k + 1
  have hlarge : s k < p ^ e :=
    (show s k < e by omega).trans (Nat.lt_pow_self hp.one_lt)
  let S := {y : ℕ | 0 < y ∧ y ∉ terms k ∧ 1 < Nat.gcd y (b k) ∧ Nat.gcd y (s k) = 1}
  have hS : S.Nonempty := by
    refine ⟨p ^ e, Nat.pow_pos hp.pos, ?_, ?_, hcop_pow e⟩
    · intro hm
      exact (not_le_of_gt hlarge) (List.le_sum_of_mem hm)
    · exact gcd_gt_one_of_prime_dvd hp (dvd_pow_self p (by dsimp [e]; omega)) hpb (by omega)
  have hmin : IsLeast S (b (k + 1)) := isLeast_csInf hS
  have hy := hmin.1
  have hgt' : 1 < b (k + 1) := hy.2.2.1.trans_le (Nat.gcd_le_left _ hy.1)
  have hcop' : Nat.gcd (b (k + 1)) (s (k + 1)) = 1 := by
    rw [s_succ, Nat.gcd_self_add_right]
    exact hy.2.2.2
  exact ⟨⟨hgt', hcop', hy.2.1, hy.2.2.1, hy.2.2.2⟩,
    fun y hy0 hyf hyg hyc => hmin.2 ⟨hy0, hyf, hyg, hyc⟩⟩

private lemma b_inv (k : ℕ) : 1 < b k ∧ Nat.gcd (b k) (s k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := (b_step_aux ih.1 ih.2).1
    exact ⟨h.1, h.2.1⟩

private lemma b_gt (k : ℕ) : 1 < b k := (b_inv k).1

private lemma b_coprime_s (k : ℕ) : Nat.gcd (b k) (s k) = 1 := (b_inv k).2

private lemma b_step (k : ℕ) :
    (b (k + 1) ∉ terms k ∧ 1 < Nat.gcd (b (k + 1)) (b k) ∧ Nat.gcd (b (k + 1)) (s k) = 1) ∧
    ∀ y, 0 < y → y ∉ terms k → 1 < Nat.gcd y (b k) → Nat.gcd y (s k) = 1 → b (k + 1) ≤ y := by
  have h := b_step_aux (b_gt k) (b_coprime_s k)
  exact ⟨⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩, h.2⟩

private lemma not_dvd_s_of_dvd_b {k p : ℕ} (hp : p.Prime) (hpb : p ∣ b k) : ¬ p ∣ s k := by
  intro hps
  have hpd := Nat.dvd_gcd hpb hps
  rw [b_coprime_s k] at hpd
  exact hp.not_dvd_one hpd

private lemma mem_terms {k y : ℕ} :
    y ∈ terms k ↔ y = 1 ∨ ∃ i ≤ k, b i = y := by
  induction k with
  | zero => simp [terms, b, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private lemma b_inj : Function.Injective b := by
  intro i j h
  have excl : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij hij'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (b_step k).1.1 (mem_terms.mpr (Or.inr ⟨i, by omega, hij'⟩))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (excl i j hij h).elim
  · exact hij
  · exact (excl j i hij h.symm).elim

private lemma eventually_gt (C : ℕ) : ∃ K : ℕ, ∀ k ≥ K, C < b k := by
  have hfin : {k : ℕ | b k ≤ C}.Finite := (Set.finite_le_nat C).preimage b_inj.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun k hk => ?_⟩
  by_contra hle
  push Not at hle
  have := hM hle
  omega

private lemma prime_precedes_pow {p e j : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hj : b j = p ^ e) :
    ∃ i < j, b i = p := by
  cases j with
  | zero =>
    have hb0 : b 0 = 2 := rfl
    rw [hb0] at hj
    have h4 : 4 ≤ p ^ e :=
      (by decide : 4 ≤ 2 ^ 2).trans
        ((Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos he))
    omega
  | succ k =>
    have hgcd := (b_step k).1.2.1
    rw [hj] at hgcd
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (p ^ e) (b k) ≠ 1 by omega)
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqd.trans (Nat.gcd_dvd_left _ _)))
    subst q
    have hpb : p ∣ b k := hqd.trans (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ terms k := by
      by_contra hnot
      have hle := (b_step k).2 p hp.pos hnot
        (gcd_gt_one_of_prime_dvd hp dvd_rfl hpb (by have := b_gt k; omega))
        ((hp.coprime_iff_not_dvd.mpr (not_dvd_s_of_dvd_b hp hpb)).gcd_eq_one)
      rw [hj] at hle
      have hlt : p < p ^ e := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    rcases mem_terms.mp hp_mem with h1 | ⟨i, hi, hbi⟩
    · exact absurd h1 hp.ne_one
    · exact ⟨i, by omega, hbi⟩

private lemma recurrent_prime :
    ∃ p : ℕ, p.Prime ∧ ∀ K : ℕ, ∃ k ≥ K, p ∣ b k := by
  by_contra hall
  push Not at hall
  obtain ⟨N₂, hN₂⟩ := hall 2 Nat.prime_two
  let B₂ := s N₂
  have heven_le : ∀ i : ℕ, 2 ∣ b i → b i ≤ B₂ := by
    intro i hi
    have hilt : i < N₂ := by
      by_contra hge
      push Not at hge
      exact hN₂ i hge hi
    exact List.le_sum_of_mem (mem_terms.mpr (Or.inr ⟨i, hilt.le, rfl⟩))
  have heven_unused : ∀ (k x : ℕ), 2 ∣ x → B₂ < x → x ∉ terms k := by
    intro k x hx2 hxB hmem
    rcases mem_terms.mp hmem with rfl | ⟨i, _, rfl⟩
    · exact (by decide : ¬ 2 ∣ 1) hx2
    · exact (not_le_of_gt hxB) (heven_le i hx2)
  have havoid_le : ∀ L : ℕ, ∃ K ≥ N₂, ∀ p ≤ L, p.Prime → ∀ k ≥ K, ¬ p ∣ b k := by
    intro L
    induction L with
    | zero => exact ⟨N₂, le_rfl, fun p hp hpr => by have := hpr.two_le; omega⟩
    | succ L ih =>
      obtain ⟨K₁, hK₁, h1⟩ := ih
      by_cases hpr : (L + 1).Prime
      · obtain ⟨K₂, h2⟩ := hall (L + 1) hpr
        refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun p hp hpp k hk => ?_⟩
        by_cases heq : p = L + 1
        · subst p; exact h2 k ((le_max_right _ _).trans hk)
        · exact h1 p (by omega) hpp k ((le_max_left _ _).trans hk)
      · refine ⟨K₁, hK₁, fun p hp hpp k hk => h1 p ?_ hpp k hk⟩
        have : p ≠ L + 1 := fun h => hpr (h ▸ hpp)
        omega
  obtain ⟨K, hKN₂, hK⟩ := havoid_le B₂
  -- At any step `k ≥ K` with `s k` odd, `b (k + 1)` must be prime.
  have hodd_step : ∀ k ≥ K, ¬ 2 ∣ s k → (b (k + 1)).Prime := by
    intro k hk hsk_odd
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd
      (show Nat.gcd (b (k + 1)) (b k) ≠ 1 by have := (b_step k).1.2.1; omega)
    have hpb1 : p ∣ b (k + 1) := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ b k := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp_gt : B₂ < p := by
      by_contra hle
      push Not at hle
      exact hK p hle hp k hk hpb
    have h2p_unused : 2 * p ∉ terms k :=
      heven_unused k (2 * p) (dvd_mul_right 2 p) (by omega)
    have h2p_gcd : 1 < Nat.gcd (2 * p) (b k) :=
      gcd_gt_one_of_prime_dvd hp (dvd_mul_left p 2) hpb (by have := b_gt k; omega)
    have h2p_cop : Nat.gcd (2 * p) (s k) = 1 :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hsk_odd).mul_left
        (hp.coprime_iff_not_dvd.mpr (not_dvd_s_of_dvd_b hp hpb))).gcd_eq_one
    have hle : b (k + 1) ≤ 2 * p := (b_step k).2 (2 * p) (by omega) h2p_unused h2p_gcd h2p_cop
    obtain ⟨c, hc⟩ := hpb1
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have := b_gt (k + 1)
      rw [hc, hc0, mul_zero] at this
      omega
    have hc_le : c ≤ 2 := by
      have : p * c ≤ p * 2 := by rw [← hc, mul_comm]; exact hle
      exact Nat.le_of_mul_le_mul_left this hp.pos
    have hc_ne2 : c ≠ 2 := by
      intro hc2
      have h2div : 2 ∣ b (k + 1) := ⟨p, by rw [hc, hc2, mul_comm]⟩
      exact hN₂ (k + 1) (by omega) h2div
    have hc1 : c = 1 := by omega
    rw [hc, hc1, mul_one]
    exact hp
  -- Pick `k₀ ≥ K` with `s k₀` odd.
  obtain ⟨k₀, hk₀K, hk₀_odd⟩ : ∃ k₀ ≥ K, ¬ 2 ∣ s k₀ := by
    by_cases h2 : 2 ∣ s K
    · refine ⟨K + 1, by omega, ?_⟩
      rw [s_succ]
      intro h2'
      have hb_even : 2 ∣ b (K + 1) := (Nat.dvd_add_left h2).mp h2'
      exact hN₂ (K + 1) (by omega) hb_even
    · exact ⟨K, le_rfl, h2⟩
  have hodd_even : ∀ t : ℕ, ¬ 2 ∣ s (k₀ + 2 * t) := by
    intro t
    induction t with
    | zero => simpa using hk₀_odd
    | succ t ih =>
      have h1 : ¬ 2 ∣ b (k₀ + 2 * t + 1) := hN₂ _ (by omega)
      have h2 : ¬ 2 ∣ b (k₀ + 2 * t + 2) := hN₂ _ (by omega)
      have hsum : s (k₀ + 2 * (t + 1)) = b (k₀ + 2 * t + 2) + (b (k₀ + 2 * t + 1) + s (k₀ + 2 * t)) := by
        rw [show k₀ + 2 * (t + 1) = (k₀ + 2 * t + 1) + 1 by omega, s_succ, s_succ]
      rw [hsum]
      omega
  -- Strict descent on `t ↦ b (k₀ + 2 * t + 1)`.
  have hdesc : ∀ t : ℕ, b (k₀ + 2 * (t + 1) + 1) < b (k₀ + 2 * t + 1) := by
    intro t
    let m := k₀ + 2 * t
    have hm_odd : ¬ 2 ∣ s m := hodd_even t
    have hm2_odd : ¬ 2 ∣ s (m + 2) := by
      simpa [m, show k₀ + 2 * (t + 1) = m + 2 by omega] using hodd_even (t + 1)
    let p := b (m + 1)
    let q := b (m + 3)
    have hp : p.Prime := hodd_step m (by omega) hm_odd
    have hq : q.Prime := hodd_step (m + 2) (by omega) hm2_odd
    have hp2_unused : p ^ 2 ∉ terms (m + 1) := by
      intro hmem
      rcases mem_terms.mp hmem with h1 | ⟨j, hj, hbj⟩
      · have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
        omega
      · have hne_j : j ≠ m + 1 := by
          intro hEq
          subst hEq
          have : p < p ^ 2 := by nlinarith [hp.two_le]
          change p = p ^ 2 at hbj
          omega
        obtain ⟨i, hij, hbi⟩ := prime_precedes_pow hp le_rfl hbj
        exact (b_step m).1.1 (mem_terms.mpr (Or.inr ⟨i, by omega, hbi⟩))
    have hbm2_le : b (m + 2) ≤ p ^ 2 := by
      refine (b_step (m + 1)).2 (p ^ 2) (Nat.pow_pos hp.pos) hp2_unused ?_ ?_
      · exact gcd_gt_one_of_prime_dvd hp (dvd_pow_self p (by decide)) dvd_rfl hp.pos
      · exact ((hp.coprime_iff_not_dvd.mpr (not_dvd_s_of_dvd_b hp dvd_rfl)).pow_left 2).gcd_eq_one
    have hpm2 : p ∣ b (m + 2) := by
      have hg : 1 < Nat.gcd (b (m + 2)) p := (b_step (m + 1)).1.2.1
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (b (m + 2)) p ≠ 1 by omega)
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hrd.trans (Nat.gcd_dvd_right _ _))
      subst r
      exact hrd.trans (Nat.gcd_dvd_left _ _)
    have hqm2 : q ∣ b (m + 2) := by
      have hg : 1 < Nat.gcd q (b (m + 2)) := (b_step (m + 2)).1.2.1
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd q (b (m + 2)) ≠ 1 by omega)
      have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hrd.trans (Nat.gcd_dvd_left _ _))
      subst r
      exact hrd.trans (Nat.gcd_dvd_right _ _)
    have hqp_ne : q ≠ p := fun h => by
      have := b_inj h
      omega
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp_ne.symm
    have hpq_dvd : p * q ∣ b (m + 2) := hcop_pq.mul_dvd_of_dvd_of_dvd hpm2 hqm2
    have hpq_le : p * q ≤ p ^ 2 :=
      (Nat.le_of_dvd (by have := b_gt (m + 2); omega) hpq_dvd).trans hbm2_le
    have hq_le : q ≤ p := by
      rw [sq] at hpq_le
      exact Nat.le_of_mul_le_mul_left hpq_le hp.pos
    have : q < p := lt_of_le_of_ne hq_le hqp_ne
    simpa [p, q, m, show k₀ + 2 * (t + 1) + 1 = m + 3 by omega] using this
  have hle_init : ∀ t : ℕ, b (k₀ + 2 * t + 1) + t ≤ b (k₀ + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hdesc t
      omega
  have := hle_init (b (k₀ + 1) + 1)
  omega

private lemma prime_pow_appears_of_recurrent {p : ℕ} (hp : p.Prime)
    (hrec : ∀ K : ℕ, ∃ k ≥ K, p ∣ b k) (e : ℕ) (he : 1 ≤ e) :
    ∃ k, b k = p ^ e := by
  by_contra hmiss
  push Not at hmiss
  obtain ⟨K, hK⟩ := eventually_gt (p ^ e)
  obtain ⟨k, hkK, hpk⟩ := hrec K
  have hunused : p ^ e ∉ terms k := by
    intro hmem
    rcases mem_terms.mp hmem with h1 | ⟨i, _, hi⟩
    · have : 2 ≤ p ^ e :=
        hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos he)
      omega
    · exact hmiss i hi
  have hle := (b_step k).2 (p ^ e) (Nat.pow_pos hp.pos) hunused
    (gcd_gt_one_of_prime_dvd hp (dvd_pow_self p (by omega)) hpk (by have := b_gt k; omega))
    (((hp.coprime_iff_not_dvd.mpr (not_dvd_s_of_dvd_b hp hpk)).pow_left e).gcd_eq_one)
  have hgt := hK (k + 1) (by omega)
  omega

private lemma coprime_of_primeFactors_not_dvd {m x : ℕ} (hm : 0 < m)
    (h : ∀ q ∈ m.primeFactors, ¬ q ∣ x) : Nat.gcd m x = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  exact h q (Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.gcd_dvd_left _ _), hm.ne'⟩)
    (hqd.trans (Nat.gcd_dvd_right _ _))

/-- Core induction step: if `m` has `p₁ ∈ m.primeFactors`, `M` is an integer `> 1` with
`M.primeFactors = m.primeFactors.erase p₁`, and every power `M ^ e` (`e ≥ 1`) appears in `b`,
then `m` appears in `b`. -/
private lemma appears_of_cofactor_powers {m p₁ M : ℕ} (hm : 1 < m)
    (hp₁_mem : p₁ ∈ m.primeFactors)
    (hM_gt : 1 < M)
    (hM_pf : M.primeFactors = m.primeFactors.erase p₁)
    (hM_pows : ∀ e ≥ 1, ∃ j, b j = M ^ e) :
    ∃ k, b k = m := by
  by_contra hmiss
  push Not at hmiss
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
  have hm0 : 0 < m := by omega
  obtain ⟨K, hK⟩ := eventually_gt m
  let e := s K + 1
  have he : 1 ≤ e := by dsimp [e]; omega
  obtain ⟨j, hj⟩ := hM_pows e he
  have hMe_large : s K < M ^ e :=
    (show s K < e by dsimp [e]; omega).trans (Nat.lt_pow_self hM_gt)
  have hjK : K < j := by
    by_contra hle
    push Not at hle
    have hmem : b j ∈ terms K := mem_terms.mpr (Or.inr ⟨j, hle, rfl⟩)
    have := List.le_sum_of_mem hmem
    rw [hj] at this
    change M ^ e ≤ s K at this
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hkK : K ≤ k := by omega
  have hMe_pf : (M ^ e).primeFactors = m.primeFactors.erase p₁ := by
    rw [Nat.primeFactors_pow _ (by omega), hM_pf]
  have hM_nonempty : (m.primeFactors.erase p₁).Nonempty := by
    rw [← hM_pf]
    exact Nat.nonempty_primeFactors.mpr hM_gt
  have hm_unused : ∀ t, m ∉ terms t := by
    intro t hmem
    rcases mem_terms.mp hmem with h1 | ⟨i, _, hi⟩
    · omega
    · exact hmiss i hi
  -- Step 1 & 2: Every prime in `m.primeFactors.erase p₁` divides `b (k + 1)` and hence neither `s k` nor `s (k + 1)`.
  have hother_not_sk : ∀ q ∈ m.primeFactors.erase p₁, ¬ q ∣ s k := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hq_div : q ∣ b (k + 1) := by
      rw [hj]
      exact Nat.dvd_of_mem_primeFactors (hMe_pf.symm ▸ hq)
    intro hqsk
    have hqd := Nat.dvd_gcd hq_div hqsk
    rw [(b_step k).1.2.2] at hqd
    exact hqp.not_dvd_one hqd
  have hother_not_sk1 : ∀ q ∈ m.primeFactors.erase p₁, ¬ q ∣ s (k + 1) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hq_div : q ∣ b (k + 1) := by
      rw [hj]
      exact Nat.dvd_of_mem_primeFactors (hMe_pf.symm ▸ hq)
    exact not_dvd_s_of_dvd_b hqp hq_div
  -- Step 3: Since `m` is not chosen at step `k + 1`, `p₁ ∣ s (k + 1)`.
  have hp₁_sk1 : p₁ ∣ s (k + 1) := by
    obtain ⟨q₀, hq₀⟩ := hM_nonempty
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq₀)
    have hgcd_k1 : 1 < Nat.gcd m (b (k + 1)) :=
      gcd_gt_one_of_prime_dvd hq₀_pr
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq₀))
        (by rw [hj]; exact Nat.dvd_of_mem_primeFactors (hMe_pf.symm ▸ hq₀))
        (by have := b_gt (k + 1); omega)
    have hnot_cop : Nat.gcd m (s (k + 1)) ≠ 1 := by
      intro hcop
      have hle := (b_step (k + 1)).2 m hm0 (hm_unused (k + 1)) hgcd_k1 hcop
      have hgt := hK (k + 1 + 1) (by omega)
      omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hnot_cop
    have hqm : q ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.gcd_dvd_left _ _), hm0.ne'⟩
    have hqs : q ∣ s (k + 1) := hqd.trans (Nat.gcd_dvd_right _ _)
    by_cases hqp : q = p₁
    · exact hqp ▸ hqs
    · exact False.elim (hother_not_sk1 q (Finset.mem_erase.mpr ⟨hqp, hqm⟩) hqs)
  -- Step 4: Since `s (k + 1) = M ^ e + s k` and `p₁ ∤ M ^ e`, we have `p₁ ∤ s k`.
  have hp₁_not_sk : ¬ p₁ ∣ s k := by
    intro hdiv
    have hdiv_b : p₁ ∣ b (k + 1) := by
      have h := hp₁_sk1
      rw [s_succ] at h
      exact (Nat.dvd_add_left hdiv).mp h
    rw [hj] at hdiv_b
    have hp₁_in : p₁ ∈ (M ^ e).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₁, hdiv_b, (Nat.pow_pos (by omega : 0 < M)).ne'⟩
    rw [hMe_pf] at hp₁_in
    exact (Finset.mem_erase.mp hp₁_in).1 rfl
  -- Step 5: `Nat.gcd m (s k) = 1`.
  have hcop_sk : Nat.gcd m (s k) = 1 := by
    refine coprime_of_primeFactors_not_dvd hm0 fun q hq => ?_
    by_cases hqp : q = p₁
    · exact hqp ▸ hp₁_not_sk
    · exact hother_not_sk q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  -- Step 6: `1 < Nat.gcd m (b k)`.
  have hgcd_bk : 1 < Nat.gcd m (b k) := by
    have hg := (b_step k).1.2.1
    rw [hj] at hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (M ^ e) (b k) ≠ 1 by omega)
    have hq_Me : q ∈ (M ^ e).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.gcd_dvd_left _ _),
        (Nat.pow_pos (by omega : 0 < M)).ne'⟩
    rw [hMe_pf] at hq_Me
    exact gcd_gt_one_of_prime_dvd hq
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq_Me))
      (hqd.trans (Nat.gcd_dvd_right _ _))
      (by have := b_gt k; omega)
  -- Step 7: `m` is admissible at step `k`, contradicting `m < b (k + 1)`.
  have hle := (b_step k).2 m hm0 (hm_unused k) hgcd_bk hcop_sk
  have hgt := hK (k + 1) (by omega)
  omega

private lemma every_prime_pow_appears {q f : ℕ} (hq : q.Prime) (hf : 1 ≤ f) :
    ∃ k, b k = q ^ f := by
  obtain ⟨p, hp, hrec⟩ := recurrent_prime
  by_cases hqp : q = p
  · subst q
    exact prime_pow_appears_of_recurrent hp hrec f hf
  · have hrec_q : ∀ K : ℕ, ∃ k ≥ K, q ∣ b k := by
      intro K
      let g := s K + 1
      have hpf : (p * q ^ g).primeFactors = {p, q} := by
        rw [Nat.primeFactors_mul hp.ne_zero (Nat.pow_pos hq.pos).ne',
          Nat.primeFactors_pow _ (by dsimp [g]; omega), hp.primeFactors, hq.primeFactors]
        ext x; simp
      have hM_pf : p.primeFactors = (p * q ^ g).primeFactors.erase q := by
        rw [hpf, hp.primeFactors]
        ext x
        simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro rfl; exact ⟨Ne.symm hqp, Or.inl rfl⟩
        · rintro ⟨hne, rfl | rfl⟩
          · rfl
          · exact False.elim (hne rfl)
      have hgt1 : 1 < p * q ^ g :=
        lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p (Nat.pow_pos hq.pos))
      have hq_mem : q ∈ (p * q ^ g).primeFactors := by rw [hpf]; simp
      obtain ⟨k, hk⟩ := appears_of_cofactor_powers hgt1 hq_mem hp.one_lt hM_pf
        (prime_pow_appears_of_recurrent hp hrec)
      have hlarge : s K < p * q ^ g := by
        have h1 : s K < g := by dsimp [g]; omega
        have h2 : g < q ^ g := Nat.lt_pow_self hq.one_lt
        have h3 : q ^ g ≤ p * q ^ g := Nat.le_mul_of_pos_left _ hp.pos
        omega
      have hkK : K ≤ k := by
        by_contra hlt
        push Not at hlt
        have hmem : b k ∈ terms K := mem_terms.mpr (Or.inr ⟨k, by omega, rfl⟩)
        have := List.le_sum_of_mem hmem
        rw [hk] at this
        change p * q ^ g ≤ s K at this
        omega
      exact ⟨k, hkK, by rw [hk]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by dsimp [g]; omega)) p⟩
    exact prime_pow_appears_of_recurrent hq hrec_q f hf

private lemma b_surj_by_card :
    ∀ r : ℕ, ∀ m : ℕ, 1 < m → m.primeFactors.card ≤ r → ∃ k, b k = m := by
  intro r
  induction r with
  | zero =>
    intro m hm hcard
    have hne := Nat.nonempty_primeFactors.mpr hm
    have := Finset.card_pos.mpr hne
    omega
  | succ r ih =>
    intro m hm hcard
    by_cases hle : m.primeFactors.card ≤ r
    · exact ih m hm hle
    · have hEq : m.primeFactors.card = r + 1 := by omega
      cases r with
      | zero =>
        -- `m.primeFactors.card = 1`, so `m` is a prime power.
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hEq
        have hq_mem : q ∈ m.primeFactors := by rw [hq_eq]; simp
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hm_pow : m = q ^ m.factorization q := by
          have hprod := Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
          rw [Finsupp.prod, Nat.support_factorization, hq_eq, Finset.prod_singleton] at hprod
          exact hprod.symm
        have hf : 1 ≤ m.factorization q :=
          (hq.dvd_iff_one_le_factorization (show m ≠ 0 by omega)).mp
            (Nat.dvd_of_mem_primeFactors hq_mem)
        rw [hm_pow]
        exact every_prime_pow_appears hq hf
      | succ r' =>
        -- `m.primeFactors.card = r' + 2 ≥ 2`.
        have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
        obtain ⟨p₁, hp₁_mem⟩ := hne
        let P := m.primeFactors.erase p₁
        have hP_card : P.card = r' + 1 := by
          dsimp [P]; rw [Finset.card_erase_of_mem hp₁_mem, hEq]; omega
        have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
        let M := ∏ q ∈ P, q
        have hM_pf : M.primeFactors = P := by
          have hall_pr : ∀ q ∈ P, q.Prime := fun q hq =>
            Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
          have hprod_ne : M ≠ 0 := by
            dsimp [M]
            exact Finset.prod_ne_zero_iff.mpr fun q hq => (hall_pr q hq).ne_zero
          ext q
          constructor
          · intro hq
            obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
            obtain ⟨x, hxP, hqx⟩ := hq_pr.prime.dvd_finsetProd_iff _ |>.mp hq_dvd
            have hx_pr := hall_pr x hxP
            have : q = x := (Nat.prime_dvd_prime_iff_eq hq_pr hx_pr).mp hqx
            exact this ▸ hxP
          · intro hq
            exact Nat.mem_primeFactors.mpr ⟨hall_pr q hq, Finset.dvd_prod_of_mem _ hq, hprod_ne⟩
        have hM_gt : 1 < M := by
          obtain ⟨q₀, hq₀⟩ := hP_ne
          have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq₀)
          have hM_pos : 0 < M := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne_zero)
          exact hq₀_pr.one_lt.trans_le (Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem _ hq₀))
        refine appears_of_cofactor_powers hm hp₁_mem hM_gt hM_pf fun e he => ?_
        have hMe_gt : 1 < M ^ e :=
          hM_gt.trans_le (by simpa using Nat.pow_le_pow_right (by omega : 0 < M) he)
        have hMe_card : (M ^ e).primeFactors.card ≤ r' + 1 := by
          rw [Nat.primeFactors_pow _ (by omega), hM_pf, hP_card]
        exact ih (M ^ e) hMe_gt hMe_card

private lemma b_surj {m : ℕ} (hm : 1 < m) : ∃ k, b k = m :=
  b_surj_by_card m.primeFactors.card m hm le_rfl

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private lemma b_read (k d : ℕ) : (terms (k + d)).reverse.getD (k + 1) 0 = b k := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
    rw [show k + 2 - 1 - (k + 1) = 0 by omega]
    exact List.headD_eq_getD.symm
  | succ d ih =>
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp [terms_length]

private lemma a_one : a 1 = 1 := by
  simp [a, terms, List.reverse_cons]

private lemma a_add_two (k : ℕ) : a (k + 2) = b k := by
  simpa [a, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using b_read k 2

end OMA.A357777Proof

open OMA.S_oeis_a357777 OMA.A357777Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a357777.main := by
  have cases_index : ∀ n : ℕ, 1 ≤ n → n = 1 ∨ ∃ k, n = k + 2 := by
    intro n hn
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ a n
    rcases cases_index n hn with rfl | ⟨k, rfl⟩
    · rw [a_one]
    · rw [a_add_two]; exact (b_gt k).le
  · intro n hn j hj h
    rcases cases_index n hn with rfl | ⟨k, rfl⟩ <;>
      rcases cases_index j hj with rfl | ⟨l, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at h
      have := b_gt l
      omega
    · rw [a_add_two, a_one] at h
      have := b_gt k
      omega
    · rw [a_add_two, a_add_two] at h
      rw [b_inj h]
  · intro m hm
    by_cases h : m = 1
    · exact ⟨1, (show 1 ≤ (1 : ℕ) from le_rfl), a_one.trans h.symm⟩
    · obtain ⟨k, hk⟩ := b_surj (show 1 < m by change 1 ≤ m at hm; omega)
      exact ⟨k + 2, show 1 ≤ k + 2 by omega, (a_add_two k).trans hk⟩
