import OMAReductions.R_OeisA80326_conjecture_R1

/-!
The denominator of the Möbius-weighted sum divides the primorial. In
particular, it is enough to show that every prime up to the index survives.
-/

namespace OMA.R_OeisA80326_conjecture_R1_H2_R1

open OeisA80326

private theorem sum_den_dvd {α : Type} (s : Finset α) (f : α → ℚ) (b : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ b) : (∑ i ∈ s, f i).den ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd
        (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem term_den_dvd {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (term k).den ∣ primorial n := by
  unfold term
  dsimp only
  split
  · simp
  · split
    · simp
    · rename_i h0
      have hs := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp h0
      rw [one_div, Rat.inv_natCast_den_of_pos hk]
      exact hs.dvd_primorial.trans (primorial_dvd_primorial hn)

private theorem den_dvd_primorial (n : ℕ) : a n ∣ primorial n := by
  unfold a
  refine sum_den_dvd _ _ _ ?_
  intro k hk
  obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hk
  exact term_den_dvd h1 hn

private theorem prime_not_dvd_other_term {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hne : k ≠ p) (hsmall : k < 6 * p) : ¬ p ∣ (term k).den := by
  by_cases h1 : ArithmeticFunction.moebius k = 1
  · simp [term, h1, hp.not_dvd_one]
  by_cases h0 : ArithmeticFunction.moebius k = 0
  · simp [term, h0, hp.not_dvd_one]
  intro hd
  rw [term, if_neg h1, if_neg h0, one_div, Rat.inv_natCast_den_of_pos hk] at hd
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp h0
  obtain ⟨j, rfl⟩ := hd
  rw [Nat.mul_comm 6 p] at hsmall
  have hj : j < 6 := Nat.lt_of_mul_lt_mul_left hsmall
  have hj0 : j ≠ 0 := by intro h; simp [h] at hk
  have hj1 : j ≠ 1 := by intro h; simp [h] at hne
  have hj2 : 2 ≤ j := by omega
  by_cases hjp : j.Prime
  · apply h1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul hsq), ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hjp]
    norm_num
  · have hj4 : j = 4 := by interval_cases j <;> first | rfl | norm_num at hjp
    subst j
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two) ⟨p, by ring⟩

private theorem prime_not_dvd_sum_den {α : Type} (s : Finset α) (f : α → ℚ) {p : ℕ}
    (hp : p.Prime) (h : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      intro hd
      rcases hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd _ _)) with head | tail
      · exact h i (Finset.mem_insert_self _ _) head
      · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) tail

private theorem large_prime_survives {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hlarge : n < 6 * p) : p ∣ a n := by
  classical
  let s := (Finset.Icc 1 n).erase p
  let rest : ℚ := ∑ i ∈ s, term i
  have p_mem : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp.pos, hpn⟩
  have sum_eq : (∑ i ∈ Finset.Icc 1 n, term i) = term p + rest := by
    change _ = term p + ∑ i ∈ (Finset.Icc 1 n).erase p, term i
    rw [← Finset.sum_insert (Finset.notMem_erase p _), Finset.insert_erase p_mem]
  have restDen : ¬ p ∣ rest.den := by
    refine prime_not_dvd_sum_den s term hp ?_
    intro k hk
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
    have ⟨hpos, hle⟩ := Finset.mem_Icc.mp hmem
    exact prime_not_dvd_other_term hp hpos hne (hle.trans_lt hlarge)
  have termDen : (term p).den = p := by
    simp [term, ArithmeticFunction.moebius_apply_prime hp, one_div, Rat.inv_natCast_den_of_pos hp.pos]
  have hpTerm : p ∣ ((term p + rest) - rest).den := by rw [add_sub_cancel_right, termDen]
  have hpProd := hpTerm.trans (Rat.sub_den_dvd (term p + rest) rest)
  unfold a
  rw [sum_eq]
  exact (hp.dvd_mul.mp hpProd).resolve_right restDen


private theorem prime_dvd_den_of_small_num {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hq : 0 < q) (hsmall : q.num.natAbs < p) : p ∣ (q / (p : ℚ)).den := by
  let r := q / (p : ℚ)
  have hd : (q.den : ℤ) * (p : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast q.den_nz) (by exact_mod_cast hp.ne_zero)
  have hrepr : r = Rat.divInt q.num ((q.den : ℤ) * (p : ℤ)) := by
    unfold r
    rw [Rat.div_def']
    simp
  obtain ⟨c, hcnum, hcden⟩ := Rat.num_den_mk hd hrepr
  have hprod : p ∣ c.natAbs * r.den := by
    have heq : q.den * p = c.natAbs * r.den := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcden
    rw [← heq]
    exact dvd_mul_left p q.den
  rcases hp.dvd_mul.mp hprod with hc | hr
  · have hqnum : p ∣ q.num.natAbs := by
      rw [hcnum, Int.natAbs_mul]
      exact dvd_mul_of_dvd_left hc _
    have hpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
    exact (not_le_of_gt hsmall (Nat.le_of_dvd hpos hqnum)).elim
  · exact hr

/-- The reciprocal terms that are divisible by a large prime cannot cancel
when the complementary factors' reduced numerator is smaller than that prime. -/
private theorem large_prime_survives_below_bound {p n T : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hquot : n / p ≤ T) (hsize : T * primorial T < p) : p ∣ a n := by
  classical
  let s := (Finset.Icc 1 n).filter
    (fun k => p ∣ k ∧ ArithmeticFunction.moebius k ≠ 0 ∧ ArithmeticFunction.moebius k ≠ 1)
  let t := (Finset.Icc 1 n) \ s
  let u (k : ℕ) : ℚ := 1 / ((k / p : ℕ) : ℚ)
  let q := ∑ k ∈ s, u k
  let r := ∑ k ∈ s, term k
  let rest : ℚ := ∑ k ∈ t, term k
  have hs : s ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hp_s : p ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpn⟩, dvd_rfl, by
      simp [ArithmeticFunction.moebius_apply_prime hp]⟩
  have complement {k : ℕ} (hk : k ∈ s) :
      0 < k / p ∧ k / p ≤ T ∧ Squarefree (k / p) := by
    obtain ⟨hkn, hpdiv, hmu0, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hkn
    refine ⟨Nat.div_pos (Nat.le_of_dvd hpos hpdiv) hp.pos, (Nat.div_le_div_right hle).trans hquot, ?_⟩
    have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu0
    exact hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpdiv)
  have q_pos : 0 < q := by
    refine Finset.sum_pos (fun k hk => ?_) ⟨p, hp_s⟩
    exact div_pos zero_lt_one (by exact_mod_cast (complement hk).1)
  have card_bound : s.card ≤ T := by
    have bound := Finset.card_le_card_of_injOn (fun k : ℕ => k / p)
      (s := s) (t := Finset.Icc 1 T)
      (fun k hk => Finset.mem_Icc.mpr ⟨(complement hk).1, (complement hk).2.1⟩)
      (fun i hi j hj eq => by
        have hi' := Nat.div_mul_cancel (Finset.mem_filter.mp hi).2.1
        have hj' := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2.1
        exact hi'.symm.trans (congrArg (· * p) eq |>.trans hj'))
    simpa using bound
  have q_le : q ≤ (T : ℚ) := calc
    q ≤ ∑ k ∈ s, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := (complement hk).1
      exact (div_le_iff₀ (by exact_mod_cast h)).mpr (by
        simpa using (show (1 : ℚ) ≤ ((k / p : ℕ) : ℚ) by exact_mod_cast h))
    _ = (s.card : ℚ) := by simp
    _ ≤ (T : ℚ) := by exact_mod_cast card_bound
  have q_den_dvd : q.den ∣ primorial T := by
    apply sum_den_dvd
    intro k hk
    obtain ⟨hpos, hle, hsq⟩ := complement hk
    change (1 / ((k / p : ℕ) : ℚ)).den ∣ primorial T
    rw [one_div, Rat.inv_natCast_den_of_pos hpos]
    exact hsq.dvd_primorial.trans (primorial_dvd_primorial hle)
  have num_bound : q.num.natAbs ≤ T * primorial T := by
    have hbound : (q.num : ℚ) ≤ (T : ℚ) * (q.den : ℚ) := by
      apply (div_le_iff₀ (by positivity : 0 < (q.den : ℚ))).mp
      rwa [Rat.num_div_den]
    have hnum : q.num ≤ (T : ℤ) * (q.den : ℤ) := by exact_mod_cast hbound
    have heq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr q_pos).le
    rw [← heq] at hnum
    have hsmall : q.num.natAbs ≤ T * q.den := by exact_mod_cast hnum
    exact hsmall.trans (Nat.mul_le_mul_left T (Nat.le_of_dvd (primorial_pos T) q_den_dvd))
  have h_r : r = q / (p : ℚ) := by
    change (∑ k ∈ s, term k) = (∑ k ∈ s, u k) / (p : ℚ)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨_, hd, hmu0, hmu1⟩ := Finset.mem_filter.mp hk
    change term k = (1 / ((k / p : ℕ) : ℚ)) / (p : ℚ)
    rw [term, if_neg hmu1, if_neg hmu0, div_div, ← Nat.cast_mul,
      Nat.div_mul_cancel hd]
  have h_r_den : p ∣ r.den := by
    rw [h_r]
    exact prime_dvd_den_of_small_num hp q_pos (num_bound.trans_lt hsize)
  have restDen : ¬ p ∣ rest.den := by
    refine prime_not_dvd_sum_den t term hp ?_
    intro k hk
    obtain ⟨hkn, hnot⟩ := Finset.mem_sdiff.mp hk
    by_cases hmu1 : ArithmeticFunction.moebius k = 1
    · simp [term, hmu1, hp.not_dvd_one]
    by_cases hmu0 : ArithmeticFunction.moebius k = 0
    · simp [term, hmu0, hp.not_dvd_one]
    intro hd
    have hpos := (Finset.mem_Icc.mp hkn).1
    rw [term, if_neg hmu1, if_neg hmu0, one_div, Rat.inv_natCast_den_of_pos hpos] at hd
    exact hnot (Finset.mem_filter.mpr ⟨hkn, hd, hmu0, hmu1⟩)
  have hsum : (∑ k ∈ Finset.Icc 1 n, term k) = r + rest := by
    have eq := Finset.sum_sdiff (f := term) hs
    exact eq.symm.trans (add_comm _ _)
  have h_dvd := (show p ∣ ((r + rest) - rest).den by simpa using h_r_den).trans
    (Rat.sub_den_dvd (r + rest) rest)
  unfold a
  rw [hsum]
  exact (hp.dvd_mul.mp h_dvd).resolve_right restDen

/-- For an index beyond this explicit bound, only primes at most n/(T+1)
can obstruct the denominator from attaining the primorial. -/
private theorem survives_above_quotient {p n T : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hbulk : (T + 1) * (T * primorial T) ≤ n)
    (hlarge : n / (T + 1) < p) : p ∣ a n := by
  have hnlt : n < p * (T + 1) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < T + 1)).mp hlarge
  have hquot' : n / p < T + 1 :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [Nat.mul_comm] using hnlt)
  have hsize : T * primorial T < p := by
    by_contra! h
    have bad := Nat.mul_le_mul_left (T + 1) h
    rw [Nat.mul_comm (T + 1) p] at bad
    exact (not_lt_of_ge (bad.trans hbulk)) hnlt
  exact large_prime_survives_below_bound hp hpn (by omega) hsize

private theorem full_denominator_iff_small_primes {n T : ℕ}
    (hbulk : (T + 1) * (T * primorial T) ≤ n) :
    a n = primorial n ↔ ∀ p : ℕ, p.Prime → p ≤ n / (T + 1) → p ∣ a n := by
  constructor
  · intro eq p hp hle
    rw [eq]
    exact hp.dvd_primorial_iff.mpr (hle.trans (Nat.div_le_self _ _))
  · intro small
    apply Nat.dvd_antisymm (den_dvd_primorial n)
    unfold primorial
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hm
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hm
    have hpn : p ≤ n := by simpa using (Finset.mem_range.mp hmem)
    by_cases h : p ≤ n / (T + 1)
    · exact small p hp h
    · exact survives_above_quotient hp hpn hbulk (lt_of_not_ge h)

private theorem consecutive_product_le_four_pow (T : ℕ) : (T + 1) * T ≤ 4 ^ T := by
  induction T with
  | zero => decide
  | succ T ih =>
      cases T with
      | zero => decide
      | succ T =>
          have hstep : (T + 1 + 1 + 1) ≤ 4 * (T + 1) := by omega
          calc
            ((T + 1) + 1 + 1) * (T + 1 + 1) ≤
                (4 * (T + 1)) * (T + 1 + 1) := Nat.mul_le_mul_right _ hstep
            _ = 4 * ((T + 1 + 1) * (T + 1)) := by ring
            _ ≤ 4 * 4 ^ (T + 1) := Nat.mul_le_mul_left _ ih
            _ = 4 ^ (T + 1 + 1) := by rw [pow_succ]; ring

/-- At a positive index n, only primes up to n/(1 + floor(log_16 n))
need to be checked. -/
private theorem full_denominator_by_log {n : ℕ} (hn : 0 < n) :
    a n = primorial n ↔
      ∀ p : ℕ, p.Prime → p ≤ n / (Nat.log 16 n + 1) → p ∣ a n := by
  let T := Nat.log 16 n
  have hbulk : (T + 1) * (T * primorial T) ≤ n := calc
    (T + 1) * (T * primorial T) = ((T + 1) * T) * primorial T := by ring
    _ ≤ 4 ^ T * 4 ^ T := Nat.mul_le_mul (consecutive_product_le_four_pow T) (primorial_le_four_pow T)
    _ = 16 ^ T := by rw [← mul_pow]; norm_num
    _ ≤ n := Nat.pow_log_le_self 16 hn.ne'
  exact full_denominator_iff_small_primes hbulk


private theorem small_prime_criterion {n : ℕ} (hn : 0 < n) :
    a n = primorial n ↔
      ∀ p : ℕ, p.Prime →
        p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n := by
  constructor
  · intro eq p hp hle
    rw [eq]
    exact hp.dvd_primorial_iff.mpr
      ((le_min_iff.mp hle).1.trans (Nat.div_le_self _ _))
  · intro small
    apply (full_denominator_by_log hn).mpr
    intro p hp hlog
    by_cases h : p ≤ n / 6
    · exact small p hp (le_min h hlog)
    · have hlarge : n < p * 6 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < (6 : ℕ))).mp (lt_of_not_ge h)
      exact large_prime_survives hp (hlog.trans (Nat.div_le_self _ _))
        (by simpa [Nat.mul_comm] using hlarge)

/-- A certificate above 5000 needs to check only primes up to the stated cutoff. -/
def H1 : Prop :=
  ∃ n : ℕ, 5000 < n ∧ n ≤ 5500 ∧
    ∀ p : ℕ, p.Prime → p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n

/-- The unbounded search can ignore all primes above the stated cutoff. -/
def H2 : Prop :=
  ∀ M : ℕ, 5000 < M → ∃ n : ℕ, M < n ∧
    ∀ p : ℕ, p.Prime → p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n

theorem main : H1 → H2 → OMA.R_OeisA80326_conjecture_R1.H2 := by
  intro hfinite htail M hM
  by_cases small : M ≤ 5000
  · obtain ⟨n, hn, _, hprimes⟩ := hfinite
    exact ⟨n, small.trans_lt hn, (small_prime_criterion (by omega)).mpr hprimes⟩
  · obtain ⟨n, hn, hprimes⟩ := htail M (lt_of_not_ge small)
    exact ⟨n, hn, (small_prime_criterion (by omega)).mpr hprimes⟩

end OMA.R_OeisA80326_conjecture_R1_H2_R1