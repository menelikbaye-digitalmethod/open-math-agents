import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
/- References:
Left to Solve contributors, prime product valuation lemmas, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H3.R1.H1.lean
Baenregod, seed and dyadic root defect for Erdős 1052, 2026.
https://github.com/lefttosolve2/open-math-agents/pull/98521
-/

private def dyExp (p : ℕ) : ℕ :=
  if p = 2 then 1 else p.log2 + 1

private def dyRatio (p : ℕ) : ℚ :=
  (2 : ℚ) ^ dyExp p / (p : ℚ)

private theorem dyNat_ge {p : ℕ} (hp : 0 < p) : p ≤ 2 ^ dyExp p := by
  by_cases h : p = 2
  · subst p
    norm_num [dyExp]
  · rw [dyExp, if_neg h]
    exact ((Nat.log2_lt hp.ne').mp (Nat.lt_succ_self _)).le

private theorem dyRatio_ge {p : ℕ} (hp : 0 < p) : 1 ≤ dyRatio p := by
  have h : (p : ℚ) ≤ (2 : ℚ) ^ dyExp p := by exact_mod_cast dyNat_ge hp
  rw [dyRatio, le_div_iff₀ (by positivity : (0 : ℚ) < p), one_mul]
  exact h

private theorem dyRatio_le {p : ℕ} (hp : 2 ≤ p) : dyRatio p ≤ (p : ℚ) := by
  by_cases h : p = 2
  · subst p
    norm_num [dyRatio, dyExp]
  · have hlog : 2 ^ p.log2 ≤ p := by
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hn : 2 ^ dyExp p ≤ p * p := by
      rw [dyExp, if_neg h, pow_succ]
      exact Nat.mul_le_mul hlog hp
    rw [dyRatio, div_le_iff₀ (by positivity : (0 : ℚ) < p)]
    exact_mod_cast hn

private theorem extended_factorization {n : ℕ} (hn : n ≠ 0) {U : Finset ℕ}
    (hU : n.primeFactors ⊆ U) : (∏ r ∈ U, r ^ n.factorization r) = n := by
  calc
    _ = ∏ r ∈ n.primeFactors, r ^ n.factorization r := by
      symm
      apply Finset.prod_subset hU
      intro r _ hr
      have hz : n.factorization r = 0 := by
        by_cases hrp : r.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd
            (fun hd => hr (Nat.mem_primeFactors.mpr ⟨hrp, hd, hn⟩))
        · exact Nat.factorization_eq_zero_of_not_prime n hrp
      rw [hz, pow_zero]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/- Rounding up the prime factors of p + 1 gives a power of two above p. -/
private theorem local_dyRatio {p : ℕ} (hp : 3 ≤ p) {U : Finset ℕ}
    (hU : (p + 1).primeFactors ⊆ U) (hUp : ∀ r ∈ U, 0 < r) :
    dyRatio p ≤ (((p + 1 : ℕ) : ℚ) / (p : ℚ)) *
      ∏ r ∈ U, dyRatio r ^ (p + 1).factorization r := by
  let e := ∑ r ∈ U, dyExp r * (p + 1).factorization r
  have hf := extended_factorization (Nat.succ_ne_zero p) hU
  have he : p + 1 ≤ 2 ^ e := by
    calc
      p + 1 = ∏ r ∈ U, r ^ (p + 1).factorization r := hf.symm
      _ ≤ ∏ r ∈ U, (2 ^ dyExp r) ^ (p + 1).factorization r :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r hr =>
          Nat.pow_le_pow_left (dyNat_ge (hUp r hr)) _
      _ = 2 ^ e := by simp only [e, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hp2 : p ≠ 2 := by omega
  have hexp : dyExp p ≤ e := by
    rw [dyExp, if_neg hp2]
    exact (Nat.log2_lt (by omega : p ≠ 0)).mpr (by omega)
  have hprod : (∏ r ∈ U, dyRatio r ^ (p + 1).factorization r) =
      (2 : ℚ) ^ e / ((p + 1 : ℕ) : ℚ) := by
    simp only [dyRatio, div_pow, Finset.prod_div_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hf
    push_cast at hcast
    simp only [Nat.cast_add, Nat.cast_one, e, hcast]
  rw [hprod, dyRatio]
  have hcancel : (((p + 1 : ℕ) : ℚ) / (p : ℚ)) *
      ((2 : ℚ) ^ e / ((p + 1 : ℕ) : ℚ)) = (2 : ℚ) ^ e / (p : ℚ) := by
    field_simp
  rw [hcancel]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp) (by positivity)

private theorem sum_defect_le_product (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    1 + (∑ p ∈ T, (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ))) ≤
      ∏ p ∈ T, dyRatio p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hp3 := hT p (Finset.mem_insert_self _ _)
    have hp2 : p ≠ 2 := by omega
    have hn : p ≤ 2 ^ (p.log2 + 1) := by simpa [dyExp, hp2] using dyNat_ge (show 0 < p by omega)
    have hpos : (0 : ℚ) < p := by positivity
    have he : dyRatio p = 1 + (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ)) := by
      rw [dyRatio, dyExp, if_neg hp2, Nat.cast_sub hn]
      push_cast
      field_simp
      ring
    rw [Finset.sum_insert hp, Finset.prod_insert hp, he]
    have hi := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    have hs : 0 ≤ ∑ q ∈ T, (((2 ^ (q.log2 + 1) - q : ℕ) : ℚ) / (q : ℚ)) :=
      Finset.sum_nonneg fun q _ => by positivity
    have hd : 0 ≤ (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ)) := by positivity
    nlinarith [mul_nonneg hd hs, mul_le_mul_of_nonneg_left hi (show
      0 ≤ 1 + (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ)) by positivity)]

private theorem prime_product_valuation {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  have hz (p : ℕ) (hp : p ∈ S) (hne : r ≠ p) : p.factorization r = 0 := by
    rw [← pow_one p, (hS p hp).factorization_pow, Finsupp.single_eq_of_ne hne]
  by_cases hr : r ∈ S
  · rw [if_pos hr, ← Finset.add_sum_erase S (fun p => p.factorization r) hr,
      Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm),
      add_zero]
    exact (hS r hr).factorization_self
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun p hp => hz p hp (fun h => hr (h ▸ hp))

private theorem balance_valuation {u c m r : ℕ} {S : Finset ℕ}
    (hu : u ≠ 0) (hc : c ≠ 0) (hr : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (p + 1)) = 2 ^ m * c * ∏ p ∈ S, p) :
    u.factorization r + (∑ p ∈ S, (p + 1).factorization r) =
      c.factorization r + (if r ∈ S then 1 else 0) := by
  have hS0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hP0 : (∏ p ∈ S, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have h2 : (2 : ℕ) ^ m ≠ 0 := (Nat.two_pow_pos _).ne'
  have h := congrArg (fun n : ℕ => n.factorization r) hbal
  change (u * ∏ p ∈ S, (p + 1)).factorization r =
    (2 ^ m * c * ∏ p ∈ S, p).factorization r at h
  rw [Nat.factorization_mul hu hP0, Nat.factorization_mul (mul_ne_zero h2 hc) hS0,
    Nat.factorization_mul h2 hc] at h
  simpa only [Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p : ∀ p ∈ S, p + 1 ≠ 0),
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add,
    prime_product_valuation hS] using h

private theorem root_product_bound {c m u : ℕ} {S T : Finset ℕ}
    (hc : 0 < c) (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hS3 : ∀ p ∈ S, 3 ≤ p) (hSc : ∀ p ∈ S, ¬ p ∣ c)
    (hTS : T ⊆ S) (hTu : ∀ p ∈ T, p ∣ u)
    (hbal : u * (∏ p ∈ S, (p + 1)) = 2 ^ m * c * ∏ p ∈ S, p)
    (hab : (∏ p ∈ S, (((p + 1 : ℕ) : ℚ) / (p : ℚ))) ≤ 2) :
    (∏ p ∈ T, dyRatio p) ≤ 2 * (c : ℚ) := by
  classical
  let U := insert 2 (c.primeFactors ∪ S)
  let v := fun r : ℕ => ∑ p ∈ S, (p + 1).factorization r
  have hU2 (r) (hr : r ∈ U) : 2 ≤ r := by
    rcases Finset.mem_insert.mp hr with h | h
    · omega
    rcases Finset.mem_union.mp h with h | h
    · exact (Nat.mem_primeFactors.mp h).1.two_le
    · exact (hS r h).two_le
  have hcover (p) (hp : p ∈ S) : (p + 1).primeFactors ⊆ U := by
    intro r hr
    by_contra hn
    have hr2 : r ≠ 2 := fun he => hn (he ▸ Finset.mem_insert_self _ _)
    have hrc : r ∉ c.primeFactors := fun h => hn (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    have hrs : r ∉ S := fun h => hn (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hz := Nat.factorization_eq_zero_of_not_dvd
      (fun hd : r ∣ c => hrc (Nat.mem_primeFactors.mpr ⟨hrp, hd, hc.ne'⟩))
    have hv := balance_valuation hu.ne' hc.ne' hr2 hS hbal
    rw [hz, if_neg hrs, add_zero] at hv
    have hpos := hrp.factorization_pos_of_dvd (Nat.succ_ne_zero p) hrd
    have hle := Finset.single_le_sum
      (f := fun q => (q + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    change u.factorization r + v r = 0 at hv
    change (p + 1).factorization r ≤ v r at hle
    have hv0 : v r = 0 := by omega
    exact (Nat.not_lt_of_ge (hv0 ▸ hle)) hpos
  have hlocal :
      (∏ p ∈ S, dyRatio p) ≤
        (∏ p ∈ S, (((p + 1 : ℕ) : ℚ) / (p : ℚ))) * ∏ r ∈ U, dyRatio r ^ v r := by
    calc
      _ ≤ ∏ p ∈ S, ((((p + 1 : ℕ) : ℚ) / (p : ℚ)) *
          ∏ r ∈ U, dyRatio r ^ (p + 1).factorization r) :=
        Finset.prod_le_prod (fun p hp => (by
          have h := dyRatio_ge (show 0 < p from (hS p hp).pos)
          linarith)) (fun p hp => local_dyRatio (hS3 p hp) (hcover p hp)
            (fun r hr => lt_of_lt_of_le (by decide) (hU2 r hr)))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_comm (s := S) (t := U)]
        simp only [v, Finset.prod_pow_eq_pow_sum]
  /- Roots consume their valuation in u. All remaining exponents are paid by
     the other primes in S or by the factorization of c. -/
  have hpoint (r) (hr : r ∈ U) :
      dyRatio r ^ v r ≤ (if r ∈ S \ T then dyRatio r else 1) *
        (r : ℚ) ^ c.factorization r := by
    by_cases hr2 : r = 2
    · subst r
      have hNS : 2 ∉ S := fun h => by have := hS3 2 h; omega
      have hN : 2 ∉ S \ T := fun h => hNS (Finset.mem_sdiff.mp h).1
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ c.factorization 2 := one_le_pow₀ (by norm_num)
      simpa [dyRatio, dyExp, hN] using h1
    have hv := balance_valuation hu.ne' hc.ne' hr2 hS hbal
    change u.factorization r + v r = _ at hv
    by_cases hrs : r ∈ S
    · have hz := Nat.factorization_eq_zero_of_not_dvd (hSc r hrs)
      rw [hz, if_pos hrs, zero_add] at hv
      by_cases hrt : r ∈ T
      · have hpos := (hS r hrs).factorization_pos_of_dvd hu.ne' (hTu r hrt)
        have hv0 : v r = 0 := by omega
        have hn : r ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 hrt
        simp [hz, hn, hv0]
      · have hst := Finset.mem_sdiff.mpr ⟨hrs, hrt⟩
        rw [if_pos hst, hz, pow_zero, mul_one]
        have hv1 : v r ≤ 1 := by omega
        simpa only [pow_one] using pow_le_pow_right₀ (dyRatio_ge (hS r hrs).pos) hv1
    · rw [if_neg hrs, add_zero] at hv
      have hn : r ∉ S \ T := fun h => hrs (Finset.mem_sdiff.mp h).1
      rw [if_neg hn, one_mul]
      have hrpos : 0 < r := lt_of_lt_of_le (by decide) (hU2 r hr)
      have hbase : 1 ≤ dyRatio r := dyRatio_ge hrpos
      exact (pow_le_pow_right₀ hbase (show v r ≤ c.factorization r by omega)).trans
        (pow_le_pow_left₀ (by linarith) (dyRatio_le (hU2 r hr)) _)
  have hsub : S \ T ⊆ U := fun _ hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)
  have hcsub : c.primeFactors ⊆ U := fun _ hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hcp : (∏ r ∈ U, (r : ℚ) ^ c.factorization r) = (c : ℚ) := by
    exact_mod_cast extended_factorization hc.ne' hcsub
  have hvbound : (∏ r ∈ U, dyRatio r ^ v r) ≤ (∏ r ∈ S \ T, dyRatio r) * (c : ℚ) := by
    calc
      _ ≤ ∏ r ∈ U, (if r ∈ S \ T then dyRatio r else 1) *
          (r : ℚ) ^ c.factorization r :=
        Finset.prod_le_prod (fun r hr => by
          have h := dyRatio_ge (show 0 < r from lt_of_lt_of_le (by decide) (hU2 r hr))
          exact pow_nonneg (by linarith) _) hpoint
      _ = _ := by
        rw [Finset.prod_mul_distrib, hcp, ← Finset.prod_filter]
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hleft := Finset.prod_sdiff (f := dyRatio) hTS
  rw [← hleft] at hlocal
  have hpos : 0 < ∏ r ∈ S \ T, dyRatio r :=
    Finset.prod_pos fun r hr => lt_of_lt_of_le (by norm_num) (dyRatio_ge
      (hS r (Finset.mem_sdiff.mp hr).1).pos)
  have hb := hlocal.trans (mul_le_mul hab hvbound
    (Finset.prod_nonneg fun r hr => pow_nonneg
      (le_trans (by norm_num) (dyRatio_ge (show 0 < r from lt_of_lt_of_le (by decide) (hU2 r hr)))) _) (by norm_num))
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (2 : ℚ) * ((∏ r ∈ S \ T, dyRatio r) * (c : ℚ)) := hb
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro c hc _
  refine ⟨2 * c, ?_⟩
  intro a S
  dsimp only
  intro ha _ _ _ hinc hpr hbal
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let T := S.filter (fun p => p ∣ (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1))
  have hc0 : 0 < c := by obtain ⟨k, hk⟩ := hc; omega
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hu0 : 0 < u := Finset.prod_pos fun _ _ => by positivity
  have hbu : b ≤ u := by
    calc
      b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
        Nat.prod_primeFactors_pow_factorization hb0.ne'
      _ ≤ u := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have hS (p) (hp : p ∈ S) : p.Prime := (hpr p hp).1
  have hS3 (p) (hp : p ∈ S) : 3 ≤ p := (Finset.mem_Icc.mp (hinc hp)).1
  have hSc (p) (hp : p ∈ S) : ¬ p ∣ c := fun hd =>
    (hpr p hp).2 (hd.trans (dvd_mul_left c (2 ^ a)))
  have hseed : 2 ^ a + 1 ∣ u := by
    have hfb : b.factorization 2 = a := by
      dsimp only [b]
      rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc0.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
    have hmem : 2 ∈ b.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, (dvd_pow_self 2 (by omega : a ≠ 0)).trans (dvd_mul_right _ _), hb0.ne'⟩
    simpa only [hfb, add_comm] using
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) hmem)
  have hdiv : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
    let x : ℕ := 2 ^ (2 ^ a.factorization 2)
    have he : x ^ (ordCompl[2] a) = 2 ^ a := by
      dsimp only [x]
      rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
    have ho : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp
      (fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0) (even_iff_two_dvd.mp h))
    simpa only [one_pow, he] using ho.nat_add_dvd_pow_add_pow x 1
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hTu (p) (hp : p ∈ T) : p ∣ u := by
    have hd := (Nat.dvd_div_iff_mul_dvd hdiv).mp (Finset.mem_filter.mp hp).2
    exact (dvd_mul_left _ _).trans (hd.trans hseed)
  have hbal' : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p := by
    simpa only [u, b, Nat.add_comm 1] using hbal
  have huQ : (0 : ℚ) < u := by exact_mod_cast hu0
  have hbuQ : (b : ℚ) ≤ u := by exact_mod_cast hbu
  have hbalQ : (u : ℚ) * (∏ p ∈ S, ((p + 1 : ℕ) : ℚ)) =
      (2 * (b : ℚ)) * ∏ p ∈ S, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℚ)) hbal'
  have hab : (∏ p ∈ S, (((p + 1 : ℕ) : ℚ) / (p : ℚ))) ≤ 2 := by
    rw [Finset.prod_div_distrib]
    have hprod : 0 < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos fun p hp => by
      exact_mod_cast (hS p hp).pos
    apply (div_le_iff₀ hprod).mpr
    apply le_of_mul_le_mul_left _ huQ
    calc
      _ = (2 * (b : ℚ)) * ∏ p ∈ S, (p : ℚ) := hbalQ
      _ ≤ (2 * (u : ℚ)) * ∏ p ∈ S, (p : ℚ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbuQ (by norm_num)) hprod.le
      _ = _ := by ring
  have hbal'' : u * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
    rw [hbal', pow_succ]
    dsimp only [b]
    ring
  have hs := sum_defect_le_product T (fun p hp => hS3 p (hTS hp))
  have ht := root_product_bound hc0 hu0 hS hS3 hSc hTS hTu hbal'' hab
  change (∑ p ∈ T, (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ))) ≤
    ((2 * c : ℕ) : ℚ)
  push_cast
  linarith
