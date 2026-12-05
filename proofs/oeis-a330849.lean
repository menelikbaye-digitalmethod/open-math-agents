import OMAStatements.S_oeis_a330849

open scoped BigOperators

namespace OMA.S_oeis_a330849

private lemma power_gt_one {N p : ℕ} (hp : p ∈ N.primeFactors) :
    1 < p ^ N.factorization p := by
  obtain ⟨hprime, hd, hN⟩ := Nat.mem_primeFactors.mp hp
  have he := (hprime.dvd_iff_one_le_factorization hN).mp hd
  have h := Nat.pow_le_pow_right hprime.pos he
  rw [pow_one] at h
  exact hprime.one_lt.trans_le h

/-- A complete list of the small CRT representatives determines the basis. -/
private lemma basis_eq_image {N : ℕ} (hN : N ≠ 0) (e : ℕ → ℕ)
    (he : ∀ p ∈ N.primeFactors, e p < N ∧ e p ≡ 1 [MOD p ^ N.factorization p] ∧
      N / p ^ N.factorization p ∣ e p) :
    spectralBasis N = N.primeFactors.image e := by
  ext x
  simp only [spectralBasis, Finset.mem_biUnion, Finset.mem_image, idempotentsAt,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, hp, hx, hx1, hx0⟩
    obtain ⟨helt, he1, he0⟩ := he p hp
    have hq := power_gt_one hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hc := (Nat.coprime_ordCompl hp' hN).pow_left (N.factorization p)
    have hm1 : x ≡ e p [MOD p ^ N.factorization p] := by
      unfold Nat.ModEq at he1 ⊢
      rw [hx1, he1, Nat.mod_eq_of_lt hq]
    have hm0 : x ≡ e p [MOD (N / p ^ N.factorization p)] := by
      unfold Nat.ModEq
      rw [hx0, Nat.dvd_iff_mod_eq_zero.mp he0]
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm1, hm0⟩
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd N p)] at hm
    exact ⟨p, hp, (hm.eq_of_lt_of_lt hx helt).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hlt, h1, h0⟩ := he p hp
    refine ⟨p, hp, hlt, ?_, Nat.dvd_iff_mod_eq_zero.mp h0⟩
    unfold Nat.ModEq at h1
    exact h1.trans (Nat.mod_eq_of_lt (power_gt_one hp))

private lemma basis_inj {N : ℕ} (e : ℕ → ℕ)
    (he : ∀ p ∈ N.primeFactors, e p ≡ 1 [MOD p ^ N.factorization p] ∧
      N / p ^ N.factorization p ∣ e p) :
    Set.InjOn e ↑N.primeFactors := by
  intro p hp q hq heq
  by_contra hne
  obtain ⟨hp', hpN, hN⟩ := Nat.mem_primeFactors.mp (Finset.mem_coe.mp hp)
  have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hq)
  have hpq : p ∣ N / q ^ N.factorization q :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hpN (by
      intro h
      exact hne ((hp'.dvd_iff_eq hq'.ne_one).mp h))
  have hpd : p ∣ e p := heq ▸ hpq.trans (he q hq).2
  exact hp'.not_dvd_one (((he p hp).1.dvd_iff (Nat.dvd_ordProj_of_dvd hN hp' hpN)).mp hpd)

/-- The same representatives describe every divisor that retains the prime support
if they still lie below that divisor. -/
private lemma basis_of_divisor {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hd : M ∣ N)
    (hs : M.primeFactors = N.primeFactors) (e : ℕ → ℕ)
    (he : ∀ p ∈ N.primeFactors, e p < M ∧ e p ≡ 1 [MOD p ^ N.factorization p] ∧
      N / p ^ N.factorization p ∣ e p) : spectralBasis M = N.primeFactors.image e := by
  rw [← hs]
  apply basis_eq_image hM
  intro p hp
  obtain ⟨hl, hm, hz⟩ := he p (hs ▸ hp)
  exact ⟨hl, hm.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hN hd p),
    (Nat.ordCompl_dvd_ordCompl_of_dvd hd p).trans hz⟩

/-- Pick a numerator in a short interval avoiding multiples of p. -/
private lemma small_fraction {p q r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hq : 2 * r * (r + 1) ≤ q) :
    ∃ t : ℕ, ¬ p ∣ t ∧ r * t < q ∧ q ≤ (r + 1) * t := by
  let b := (q - 1) / r
  have hq0 : 0 < q := (by positivity : 0 < 2 * r * (r + 1)).trans_le hq
  have hb0 : r * b < q := by
    have h := Nat.div_mul_le_self (q - 1) r
    rw [Nat.mul_comm]
    dsimp [b]
    omega
  have hb1 : q ≤ r * (b + 1) := by
    have h : q - 1 < (b + 1) * r := (Nat.div_lt_iff_lt_mul hr).mp (by dsimp [b]; omega)
    calc q ≤ (b + 1) * r := by omega
      _ = r * (b + 1) := Nat.mul_comm _ _
  have hb2 : 2 * r + 1 ≤ b := by
    rw [show b = (q - 1) / r from rfl, Nat.le_div_iff_mul_le hr]
    have hs : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    nlinarith
  by_cases hpb : p ∣ b
  · refine ⟨b - 1, ?_, ?_, ?_⟩
    · intro h
      have := Nat.dvd_sub hpb h
      rw [show b - (b - 1) = 1 by omega] at this
      exact hp.not_dvd_one this
    · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt hb0
    · have he : b - 1 + 1 = b := by omega
      have hl : r * (b + 1) ≤ (r + 1) * (b - 1) := by nlinarith
      exact hb1.trans hl
  · exact ⟨b, hpb, hb0, hb1.trans (by nlinarith)⟩

private lemma product_exponent {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (E p : ℕ) :
    (∏ q ∈ s, q ^ E).factorization p = if p ∈ s then E else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  by_cases hp : p ∈ s
  · rw [if_pos hp, Finset.sum_eq_single_of_mem p hp]
    · simp [(hs p hp).factorization_pow]
    · intro q hq hne
      simp [(hs q hq).factorization_pow, Ne.symm hne]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q hq
    have hne : q ≠ p := fun h => hp (h ▸ hq)
    simp [(hs q hq).factorization_pow, Ne.symm hne]

/-- With `r = n + 1` prime powers in `L`, choose cofactors whose fractions
of `L` lie in `[1/(r+1), 1/r)`. Dirichlet supplies a prime that makes their
sum congruent to `1` modulo `L`. The remaining idempotent fills the gap to
`N + 1`, and all representatives fit below `N / n`. -/
private theorem construct_chain (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
    k ∣ N ∧ 2 ≤ (N / k).primeFactors.card ∧ spectralBasis (N / k) = spectralBasis N ∧
      (spectralBasis (N / k)).sum id = k * (N / k) + 1 := by
  let r := n + 1
  let B := Nat.nth Nat.Prime n
  let s := (Finset.range (B + 1)).filter Nat.Prime
  let E := 2 * r * (r + 1)
  let L := ∏ p ∈ s, p ^ E
  have hr : 0 < r := by dsimp [r]; omega
  have hE : n < E := by
    dsimp [E, r]
    nlinarith
  have hE0 : 0 < E := by omega
  have hBn : n < B := by have := Nat.add_two_le_nth_prime n; omega
  have hsPrime : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hsBound : ∀ p ∈ s, p ≤ B := fun p hp =>
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hCard : s.card = r := by
    dsimp [s, r, B]
    rw [← Nat.count_eq_card_filter_range, Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have hL : 0 < L := Finset.prod_pos fun p hp => pow_pos (hsPrime p hp).pos _
  have hLexp (p : ℕ) : L.factorization p = if p ∈ s then E else 0 :=
    product_exponent hsPrime E p
  have hq_dvd (p : ℕ) (hp : p ∈ s) : p ^ E ∣ L :=
    Finset.dvd_prod_of_mem (· ^ E) hp
  have hco_pos (p : ℕ) (hp : p ∈ s) : 0 < L / p ^ E :=
    Nat.div_pos (Nat.le_of_dvd hL (hq_dvd p hp)) (pow_pos (hsPrime p hp).pos _)
  have hq_large (p : ℕ) (hp : p ∈ s) : E ≤ p ^ E := (Nat.lt_pow_self (hsPrime p hp).one_lt).le
  have ht_exists (p : ℕ) : ∃ t : ℕ, p ∈ s → ¬ p ∣ t ∧ r * t < p ^ E ∧ p ^ E ≤ (r + 1) * t := by
    by_cases hp : p ∈ s
    · obtain ⟨t, ht⟩ := small_fraction (hsPrime p hp) hr (hq_large p hp)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using ht_exists
  let a (p : ℕ) := L / p ^ E * t p
  let A := ∑ p ∈ s, a p
  have ha_lo (p : ℕ) (hp : p ∈ s) : L ≤ (r + 1) * a p := by
    calc
      L = (L / p ^ E) * p ^ E := (Nat.div_mul_cancel (hq_dvd p hp)).symm
      _ ≤ (L / p ^ E) * ((r + 1) * t p) := Nat.mul_le_mul_left _ (ht p hp).2.2
      _ = (r + 1) * a p := by dsimp [a]; ring
  have ha_hi (p : ℕ) (hp : p ∈ s) : r * a p < L := by
    calc
      r * a p = (L / p ^ E) * (r * t p) := by dsimp [a]; ring
      _ < (L / p ^ E) * p ^ E := Nat.mul_lt_mul_of_pos_left (ht p hp).2.1 (hco_pos p hp)
      _ = L := Nat.div_mul_cancel (hq_dvd p hp)
  have hAlower : r * L ≤ (r + 1) * A := by
    dsimp [A]
    rw [Finset.mul_sum]
    simpa [hCard, Nat.mul_comm] using Finset.sum_le_sum (fun p hp => ha_lo p hp)
  have hAupper : A < L := by
    have h : r * A < r * L := by
      dsimp [A]
      rw [Finset.mul_sum]
      simpa [hCard, Nat.mul_comm] using Finset.sum_lt_sum_of_nonempty hs (fun p hp => ha_hi p hp)
    exact Nat.lt_of_mul_lt_mul_left h
  have ha_coprime (p : ℕ) (hp : p ∈ s) : ¬ p ∣ a p := by
    rw [show a p = (L / p ^ E) * t p by rfl]
    apply (hsPrime p hp).not_dvd_mul
    · have hx := Nat.not_dvd_ordCompl (hsPrime p hp) hL.ne'
      rwa [hLexp p, if_pos hp] at hx
    · exact (ht p hp).1
  have ha_cross (p q : ℕ) (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) : p ^ E ∣ a q := by
    have hnd : ¬ q ∣ p ^ E := by
      intro hd
      exact hpq (((hsPrime p hp).dvd_iff_eq (hsPrime q hq).ne_one).mp ((hsPrime q hq).dvd_of_dvd_pow hd))
    have hx := Nat.dvd_ordCompl_of_dvd_not_dvd (hq_dvd p hp) hnd
    rw [hLexp q, if_pos hq] at hx
    exact hx.trans (Nat.dvd_mul_right _ _)
  have hAmod (p : ℕ) (hp : p ∈ s) : A ≡ a p [MOD p ^ E] := by
    have hsum : p ^ E ∣ ∑ q ∈ s.erase p, a q := by
      apply Finset.dvd_sum
      intro q hq
      exact ha_cross p q hp (Finset.mem_of_mem_erase hq) (Ne.symm (Finset.ne_of_mem_erase hq))
    have hm := (Nat.modEq_zero_iff_dvd.mpr hsum).add (Nat.ModEq.refl (a p))
    simpa only [zero_add, Finset.sum_erase_add s a hp, A] using hm
  have hAC : A.Coprime L := by
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hsPrime p hp).coprime_iff_not_dvd.mpr
    intro h
    have hpPow : p ∣ p ^ E := dvd_pow_self p hE0.ne'
    exact ha_coprime p hp (((hAmod p hp).dvd_iff hpPow).mp h)
  let u := ((A : ZMod L)⁻¹).val
  have hu : u * A ≡ 1 [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ L).mp
    rw [Nat.cast_mul, Nat.cast_one]
    exact ZMod.val_inv_mul hAC
  obtain ⟨P, hPgt, hPrime, hPu⟩ := Nat.forall_exists_prime_gt_and_modEq B hL.ne'
    (Nat.coprime_of_mul_modEq_one A hu)
  have hPnot : P ∉ s := fun hp => (not_le_of_gt hPgt) (hsBound P hp)
  have hPA : P * A ≡ 1 [MOD L] := (hPu.mul_right A).trans hu
  let N := P * L
  let ep := P * (L - A) + 1
  let e (p : ℕ) := if p = P then ep else P * a p
  have hN : 0 < N := Nat.mul_pos hPrime.pos hL
  have hNexp (p : ℕ) : N.factorization p =
      (if p = P then 1 else 0) + (if p ∈ s then E else 0) := by
    rw [show N = P * L by rfl, Nat.factorization_mul hPrime.ne_zero hL.ne',
      Finsupp.add_apply, hPrime.factorization, hLexp]
    simp [Finsupp.single_apply, eq_comm]
  have hNsupport : N.primeFactors = insert P s := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hNexp, Finset.mem_insert]
    by_cases h : p = P <;> by_cases hs' : p ∈ s <;> simp [h, hs', hE0.ne']
  have hsum : ep + P * A = N + 1 := by
    dsimp [ep, N]
    rw [add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hAupper.le]
  have hPdiv : L ∣ ep := by
    have hz : N ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left L P)
    have hx : ep + P * A ≡ 0 + 1 [MOD L] := by rw [hsum]; exact hz.add (Nat.ModEq.refl 1)
    exact Nat.modEq_zero_iff_dvd.mp (hPA.add_right_cancel hx)
  have heValid (p : ℕ) (hp : p ∈ N.primeFactors) :
      e p ≡ 1 [MOD p ^ N.factorization p] ∧ N / p ^ N.factorization p ∣ e p := by
    rw [hNsupport, Finset.mem_insert] at hp
    rcases hp with hp | hp
    · subst p
      rw [hNexp, if_pos rfl, if_neg hPnot, add_zero, pow_one, show e P = ep by simp [e]]
      constructor
      · have hz : P * (L - A) ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)
        simpa only [zero_add, ep] using hz.add (Nat.ModEq.refl 1)
      · simpa [N, Nat.mul_div_cancel_left _ hPrime.pos] using hPdiv
    · have hpne : p ≠ P := fun hh => hPnot (hh ▸ hp)
      rw [hNexp, if_neg hpne, if_pos hp, zero_add, show e p = P * a p by simp [e, hpne]]
      constructor
      · exact ((hAmod p hp).mul_left P).symm.trans (hPA.of_dvd (hq_dvd p hp))
      · rw [show N = P * L by rfl, Nat.mul_div_assoc P (hq_dvd p hp), show a p = L / p ^ E * t p by rfl, ← mul_assoc]
        exact Nat.dvd_mul_right _ _
  have heSmall (p : ℕ) (hp : p ∈ N.primeFactors) : n * e p < N := by
    rw [hNsupport, Finset.mem_insert] at hp
    rcases hp with hp | hp
    · subst p
      rw [show e P = ep by simp [e]]
      have hlarge : n < P * (L - A) := by
        have hd : 0 < L - A := Nat.sub_pos_of_lt hAupper
        exact (hBn.trans hPgt).trans_le (Nat.le_mul_of_pos_right _ hd)
      have hbound : (r + 1) * (L - A) ≤ L := by
        rw [Nat.mul_sub_left_distrib, add_mul, one_mul]
        omega
      have hblock : (r + 1) * (P * (L - A)) ≤ N := by
        rw [show (r + 1) * (P * (L - A)) = P * ((r + 1) * (L - A)) by ring]
        exact Nat.mul_le_mul_left _ hbound
      calc
        n * ep < (r + 1) * (P * (L - A)) := by dsimp [ep, r]; nlinarith
        _ ≤ N := hblock
    · have hpne : p ≠ P := fun hh => hPnot (hh ▸ hp)
      rw [show e p = P * a p by simp [e, hpne]]
      calc
        n * (P * a p) ≤ r * (P * a p) := Nat.mul_le_mul_right _ (by dsimp [r]; omega)
        _ = P * (r * a p) := by ring
        _ < N := Nat.mul_lt_mul_of_pos_left (ha_hi p hp) hPrime.pos
  have hIndex : ∑ p ∈ N.primeFactors, e p = N + 1 := by
    rw [hNsupport, Finset.sum_insert hPnot, show e P = ep by simp [e], ← hsum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    simp [e, show p ≠ P from fun hh => hPnot (hh ▸ hp)]
  have hPrimeSupports (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : k.primeFactors ⊆ s := by
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd hk hd).trans_lt (hkn.trans_lt (hBn.trans (Nat.lt_succ_self _)))), hp'⟩
  have hDivide (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : k ∣ L := by
    apply (Nat.factorization_le_iff_dvd hk.ne' hL.ne').mp
    intro p
    have he := Nat.factorization_lt p hk.ne'
    rw [hLexp]
    by_cases hp : p ∈ s
    · rw [if_pos hp]; omega
    · rw [if_neg hp]
      have hpf : p ∉ k.primeFactors := fun hh => hp (hPrimeSupports k hk hkn hh)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hpf
      simp [hpf]
  have hBasisN : spectralBasis N = N.primeFactors.image e := by
    apply basis_eq_image hN.ne'
    intro p hp
    refine ⟨?_, heValid p hp⟩
    exact (Nat.le_mul_of_pos_left _ hn).trans_lt (heSmall p hp)
  refine ⟨N, fun k hk hkn => ?_⟩
  have hdL := hDivide k hk hkn
  have hdN : k ∣ N := hdL.trans (Nat.dvd_mul_left L P)
  have hMsub : N / k ∣ N := Nat.div_dvd_of_dvd hdN
  have hMmul : k * (N / k) = N := Nat.mul_div_cancel' hdN
  have hM : 0 < N / k := Nat.div_pos (Nat.le_of_dvd hN hdN) hk
  have hMsupport : (N / k).primeFactors = N.primeFactors := by
    apply Finset.Subset.antisymm (Nat.primeFactors_mono hMsub hN.ne')
    intro p hp
    have hexp : k.factorization p < N.factorization p := by
      rw [hNsupport, Finset.mem_insert] at hp
      rw [hNexp]
      rcases hp with hp | hs'
      · subst p
        rw [if_pos rfl, if_neg hPnot]
        have hPnd : ¬ P ∣ k := fun hd => (not_le_of_gt ((hkn.trans_lt hBn).trans hPgt)) (Nat.le_of_dvd hk hd)
        simp [Nat.factorization_eq_zero_of_not_dvd hPnd]
      · rw [if_pos hs']
        have h := Nat.factorization_lt p (Nat.ne_of_gt hk)
        omega
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div hdN, Finsupp.tsub_apply]
    omega
  have hbasis : spectralBasis (N / k) = N.primeFactors.image e := by
    apply basis_of_divisor hN.ne' hM.ne' hMsub hMsupport
    intro p hp
    refine ⟨?_, heValid p hp⟩
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [hMmul]
    exact (Nat.mul_le_mul_right _ hkn).trans_lt (heSmall p hp)
  refine ⟨hdN, ?_, hbasis.trans hBasisN.symm, ?_⟩
  · rw [hMsupport, hNsupport, Finset.card_insert_of_notMem hPnot, hCard]
    dsimp [r]
    omega
  · rw [hbasis, Finset.sum_image (basis_inj e heValid), hMmul]
    exact hIndex

end OMA.S_oeis_a330849

theorem OMA.solution : type_of% @OMA.S_oeis_a330849.main :=
  OMA.S_oeis_a330849.construct_chain
