import OMAStatements.S_oeis_a316348

/-!
# Proof of OEIS A316348 terms lying in A121707

We prove that for every n ≥ 2, the least k > 1 satisfying gcd(k, m^k - m) = 1
for all 2 ≤ m ≤ n satisfies a(n) > 1 and a(n)^3 ∣ ∑_{k=1}^{a(n)-1} k^{a(n)}.

The proof has two parts:
1. Using Dirichlet's theorem on primes in arithmetic progressions, we construct
   a semiprime p * q in the defining set of a(n), showing it is nonempty and
   hence 1 < a(n) and gcd(a(n), 2^{a(n)} - 2) = 1.
2. For any N > 1 with gcd(N, 2^N - 2) = 1, we show for every prime power
   q = p^e ∥ N that q ∣ ∑_{r < q} r^{N - 1} and hence q^3 ∣ ∑_{k < N} k^N
   via a binomial expansion modulo q^3 and pairing r with q - r.
-/

namespace OMA.P_oeis_a316348

private lemma exists_mem_S (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 < k ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n → Nat.gcd k (m ^ k - m) = 1 := by
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (n ^ 2) 3) (by decide : (3 : ℕ) ≠ 0)
      (by decide : Nat.Coprime 2 3)
  have hp_gt_n2 : n ^ 2 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_gt_3 : 3 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hp_ge_5 : 5 ≤ p := by
    have hmod : p % 3 = 2 := hp_mod
    omega
  have hcop3 : Nat.Coprime 3 (p - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
    have hmod : p % 3 = 2 := hp_mod
    omega
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max p (n ^ (p - 1))) (by omega : p - 1 ≠ 0) hcop3
  have hq_gt_p : p < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq_gt_np : n ^ (p - 1) < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  refine ⟨p * q, by nlinarith, fun m hm2 hmn => ?_⟩
  change Nat.Coprime (p * q) (m ^ (p * q) - m)
  apply Nat.Coprime.mul_left
  · rw [hp_prime.coprime_iff_not_dvd]
    intro hdvd
    have : Fact p.Prime := ⟨hp_prime⟩
    have hm_le : m ≤ m ^ (p * q) :=
      Nat.le_self_pow (Nat.mul_ne_zero hp_prime.ne_zero hq_prime.ne_zero) m
    have h0 : ((m ^ (p * q) - m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hm_le, Nat.cast_pow, sub_eq_zero] at h0
    have hm_lt_p : m < p := by nlinarith
    have hm_ne : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hpm
      exact absurd (Nat.le_of_dvd (by omega) hpm) (by omega)
    have hq_eq : q = 3 + (p - 1) * (q / (p - 1)) := by
      have h1 : q % (p - 1) = 3 % (p - 1) := hq_mod
      have h2 : 3 % (p - 1) = 3 := Nat.mod_eq_of_lt (by omega)
      have h3 := Nat.div_add_mod q (p - 1)
      omega
    have hpow : (m : ZMod p) ^ (p * q) = (m : ZMod p) ^ 3 := by
      rw [pow_mul, ZMod.pow_card, hq_eq, pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hm_ne, one_pow, mul_one]
    rw [hpow] at h0
    have hfac : (m : ZMod p) * ((m : ZMod p) ^ 2 - 1) = 0 := by
      linear_combination h0
    have hm2_eq : (m : ZMod p) ^ 2 - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hm_ne
    have hsub : ((m ^ 2 - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ m ^ 2), Nat.cast_pow, Nat.cast_one]
      exact hm2_eq
    have hp_dvd : p ∣ m ^ 2 - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
    have hle : p ≤ m ^ 2 - 1 := Nat.le_of_dvd (by omega) hp_dvd
    have hm2_le : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
    omega
  · rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    have : Fact q.Prime := ⟨hq_prime⟩
    have hm_le : m ≤ m ^ (p * q) :=
      Nat.le_self_pow (Nat.mul_ne_zero hp_prime.ne_zero hq_prime.ne_zero) m
    have h0 : ((m ^ (p * q) - m : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hm_le, Nat.cast_pow, sub_eq_zero] at h0
    have hm_lt_q : m < q := by nlinarith
    have hm_ne : (m : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hqm
      exact absurd (Nat.le_of_dvd (by omega) hqm) (by omega)
    have hpow : (m : ZMod q) ^ (p * q) = (m : ZMod q) * (m : ZMod q) ^ (p - 1) := by
      rw [mul_comm, pow_mul, ZMod.pow_card]
      conv_lhs => rw [show p = 1 + (p - 1) by omega]
      rw [pow_add, pow_one]
    rw [hpow] at h0
    have hfac : (m : ZMod q) * ((m : ZMod q) ^ (p - 1) - 1) = 0 := by
      linear_combination h0
    have hm_pow_eq : (m : ZMod q) ^ (p - 1) - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hm_ne
    have h1_le : 1 ≤ m ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hsub : ((m ^ (p - 1) - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one]
      exact hm_pow_eq
    have hq_dvd : q ∣ m ^ (p - 1) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hpos : 0 < m ^ (p - 1) - 1 := by
      have : 2 ^ 1 ≤ m ^ (p - 1) := by
        calc 2 ^ 1 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ m ^ (p - 1) := Nat.pow_le_pow_left hm2 (p - 1)
      omega
    have hle : q ≤ m ^ (p - 1) - 1 := Nat.le_of_dvd hpos hq_dvd
    have hpow_le : m ^ (p - 1) ≤ n ^ (p - 1) := Nat.pow_le_pow_left hmn (p - 1)
    omega

private lemma sum_pow_sub_one_dvd {N q : ℕ} (hq : 0 < q) (hcop2 : Nat.Coprime 2 q)
    (hcop : Nat.Coprime (2 ^ (N - 1) - 1) q) :
    q ∣ ∑ r ∈ Finset.range q, r ^ (N - 1) := by
  have : NeZero q := ⟨by omega⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hsum_eq :
      ∑ r ∈ Finset.range q, (r : ZMod q) ^ (N - 1) = ∑ x : ZMod q, x ^ (N - 1) := by
    refine Finset.sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro r1 hr1 r2 hr2 h
      rw [Finset.mem_range] at hr1 hr2
      have hval := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hr1, ZMod.val_natCast_of_lt hr2] at hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  rw [hsum_eq]
  set S : ZMod q := ∑ x : ZMod q, x ^ (N - 1)
  set u2 : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop2
  have h2S : (2 : ZMod q) ^ (N - 1) * S = S := by
    calc (2 : ZMod q) ^ (N - 1) * S
        = ∑ x : ZMod q, (2 : ZMod q) ^ (N - 1) * x ^ (N - 1) := by
          rw [Finset.mul_sum]
      _ = ∑ x : ZMod q, ((u2 : ZMod q) * x) ^ (N - 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
      _ = ∑ x : ZMod q, (MulAction.toPerm u2 x) ^ (N - 1) := by
          refine Finset.sum_congr rfl fun x _ => rfl
      _ = S := Equiv.sum_comp (MulAction.toPerm u2) (fun x : ZMod q => x ^ (N - 1))
  have hmul : (((2 ^ (N - 1) - 1 : ℕ) : ZMod q)) * S = 0 := by
    have h1 : 1 ≤ 2 ^ (N - 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linear_combination h2S
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime (2 ^ (N - 1) - 1) hcop
  have hu : (u : ZMod q) * S = 0 := by
    simpa [u, ZMod.coe_unitOfCoprime] using hmul
  have := congrArg (fun z => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * z) hu
  simpa [← mul_assoc] using this

private lemma add_mul_q_pow_mod_q3 {N q : ℕ} (hN1 : 1 < N) (hodd : Odd N) (hqN : q ∣ N)
    (a b : ZMod (q ^ 3)) :
    (a * (q : ZMod (q ^ 3)) + b) ^ N =
      b ^ N + (N : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) * a * b ^ (N - 1) := by
  rw [add_pow]
  have hterm0 :
      (a * (q : ZMod (q ^ 3))) ^ 0 * b ^ (N - 0) * (N.choose 0 : ZMod (q ^ 3)) = b ^ N := by
    simp
  have hterm1 :
      (a * (q : ZMod (q ^ 3))) ^ 1 * b ^ (N - 1) * (N.choose 1 : ZMod (q ^ 3)) =
        (N : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) * a * b ^ (N - 1) := by
    simp [Nat.choose_one_right]
    ring
  have hzero : ∀ j, 2 ≤ j →
      (a * (q : ZMod (q ^ 3))) ^ j * b ^ (N - j) * (N.choose j : ZMod (q ^ 3)) = 0 := by
    intro j hj
    rw [mul_pow]
    have hq_choose : (q : ZMod (q ^ 3)) ^ j * (N.choose j : ZMod (q ^ 3)) = 0 := by
      by_cases hj3 : 3 ≤ j
      · have : (q : ZMod (q ^ 3)) ^ j = (q : ZMod (q ^ 3)) ^ 3 * (q : ZMod (q ^ 3)) ^ (j - 3) := by
          rw [← pow_add, show 3 + (j - 3) = j by omega]
        rw [this, show (q : ZMod (q ^ 3)) ^ 3 = ((q ^ 3 : ℕ) : ZMod (q ^ 3)) by push_cast; rfl,
          ZMod.natCast_self, zero_mul, zero_mul]
      · have hj2 : j = 2 := by omega
        subst hj2
        rw [show (q : ZMod (q ^ 3)) ^ 2 * (N.choose 2 : ZMod (q ^ 3)) =
            ((q ^ 2 * N.choose 2 : ℕ) : ZMod (q ^ 3)) by push_cast; rfl]
        rw [ZMod.natCast_eq_zero_iff]
        have hch2 : N.choose 2 = N * (N - 1) / 2 := Nat.choose_two_right N
        obtain ⟨k, hk⟩ := hodd
        have hN_sub : N - 1 = 2 * k := by omega
        have hch2' : N.choose 2 = N * k := by
          rw [hch2, hN_sub, ← mul_assoc, mul_comm N 2, mul_assoc]
          exact Nat.mul_div_cancel_left (N * k) (by omega)
        rw [hch2']
        obtain ⟨m, hm⟩ := hqN
        refine ⟨m * k, ?_⟩
        rw [hm]
        ring
    calc a ^ j * (q : ZMod (q ^ 3)) ^ j * b ^ (N - j) * (N.choose j : ZMod (q ^ 3))
        = a ^ j * b ^ (N - j) * ((q : ZMod (q ^ 3)) ^ j * (N.choose j : ZMod (q ^ 3))) := by ring
      _ = 0 := by rw [hq_choose, mul_zero]
  rw [show N + 1 = (N - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest :
      ∑ x ∈ Finset.range (N - 1),
        (a * (q : ZMod (q ^ 3))) ^ (x + 1 + 1) * b ^ (N - (x + 1 + 1)) *
          (N.choose (x + 1 + 1) : ZMod (q ^ 3)) = 0 :=
    Finset.sum_eq_zero fun x _ => hzero (x + 1 + 1) (by omega)
  rw [hrest, zero_add, hterm1, hterm0]
  ring

private lemma q_cube_dvd_sum_pow {N q : ℕ} (hN1 : 1 < N) (hodd : Odd N) (hq : 0 < q)
    (hqN : q ∣ N) (hcop2 : Nat.Coprime 2 q) (hcop : Nat.Coprime (2 ^ (N - 1) - 1) q) :
    q ^ 3 ∣ ∑ k ∈ Finset.range N, k ^ N := by
  have : NeZero (q ^ 3) := ⟨by positivity⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hS_dvd : q ∣ ∑ r ∈ Finset.range q, r ^ (N - 1) :=
    sum_pow_sub_one_dvd hq hcop2 hcop
  have hNqS :
      (N : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) *
        ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ (N - 1) = 0 := by
    have hcast :
        (N : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) *
          ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ (N - 1) =
        ((N * q * ∑ r ∈ Finset.range q, r ^ (N - 1) : ℕ) : ZMod (q ^ 3)) := by
      push_cast
      rfl
    rw [hcast, ZMod.natCast_eq_zero_iff]
    obtain ⟨m1, hm1⟩ := hqN
    obtain ⟨m2, hm2⟩ := hS_dvd
    refine ⟨m1 * m2, ?_⟩
    rw [hm2, hm1]
    ring
  have hsum_q : ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ N = 0 := by
    have hcop2_q3 : Nat.Coprime 2 (q ^ 3) := hcop2.pow_right 3
    set u2 : (ZMod (q ^ 3))ˣ := ZMod.unitOfCoprime 2 hcop2_q3
    suffices h2 : (2 : ZMod (q ^ 3)) * ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ N = 0 by
      have hu : (u2 : ZMod (q ^ 3)) * ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ N = 0 := by
        simpa [u2, ZMod.coe_unitOfCoprime] using h2
      have := congrArg (fun z => ((u2⁻¹ : (ZMod (q ^ 3))ˣ) : ZMod (q ^ 3)) * z) hu
      simpa [← mul_assoc] using this
    have hrange_Ico :
        ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ N =
          ∑ r ∈ Finset.Ico 1 q, (r : ZMod (q ^ 3)) ^ N := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hq]
      simp [zero_pow (by omega : N ≠ 0)]
    have hrange_Ico_sub :
        ∑ r ∈ Finset.range q, (r : ZMod (q ^ 3)) ^ (N - 1) =
          ∑ r ∈ Finset.Ico 1 q, (r : ZMod (q ^ 3)) ^ (N - 1) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hq]
      simp [zero_pow (by omega : N - 1 ≠ 0)]
    rw [hrange_Ico, two_mul]
    have hrefl :
        ∑ r ∈ Finset.Ico 1 q, (r : ZMod (q ^ 3)) ^ N =
          ∑ r ∈ Finset.Ico 1 q, ((q - r : ℕ) : ZMod (q ^ 3)) ^ N := by
      refine Finset.sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr ⊢
        omega
      · intro r1 hr1 r2 hr2 h
        rw [Finset.mem_Ico] at hr1 hr2
        omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        exact ⟨q - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Nat.sub_sub_self (by omega)]
    conv_lhs => arg 1; rw [hrefl]
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ r ∈ Finset.Ico 1 q,
        ((q - r : ℕ) : ZMod (q ^ 3)) ^ N + (r : ZMod (q ^ 3)) ^ N =
          (N : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) * (r : ZMod (q ^ 3)) ^ (N - 1) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hcast : ((q - r : ℕ) : ZMod (q ^ 3)) =
          1 * (q : ZMod (q ^ 3)) + (-(r : ZMod (q ^ 3))) := by
        rw [Nat.cast_sub (by omega : r ≤ q)]
        ring
      rw [hcast, add_mul_q_pow_mod_q3 hN1 hodd hqN]
      have hneg1 : (-(r : ZMod (q ^ 3))) ^ N = -(r : ZMod (q ^ 3)) ^ N := hodd.neg_pow _
      have heven : Even (N - 1) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
      have hneg2 : (-(r : ZMod (q ^ 3))) ^ (N - 1) = (r : ZMod (q ^ 3)) ^ (N - 1) :=
        heven.neg_pow _
      rw [hneg1, hneg2]
      ring
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ← hrange_Ico_sub]
    exact hNqS
  obtain ⟨M, hM⟩ := hqN
  have hN_eq : N = M * q := by linarith
  have hbij :
      ∑ k ∈ Finset.range (M * q), (k : ZMod (q ^ 3)) ^ N =
        ∑ a ∈ Finset.range M, ∑ r ∈ Finset.range q,
          (((q * a + r : ℕ) : ZMod (q ^ 3)) ^ N) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (k / q, k % q)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt k hq⟩
    · intro k1 _ k2 _ h
      have h1 : k1 / q = k2 / q := congrArg Prod.fst h
      have h2 : k1 % q = k2 % q := congrArg Prod.snd h
      have e1 := Nat.div_add_mod k1 q
      have e2 := Nat.div_add_mod k2 q
      rw [← e1, ← e2, h1, h2]
    · intro ⟨a, r⟩ har
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at har
      refine ⟨q * a + r, Finset.mem_range.mpr ?_, ?_⟩
      · nlinarith
      · ext
        · dsimp
          rw [Nat.mul_add_div hq, Nat.div_eq_of_lt har.2, add_zero]
        · dsimp
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt har.2]
    · intro k _
      congr 2
      exact (Nat.div_add_mod k q).symm
  conv_lhs => arg 1; rw [hN_eq]
  rw [hbij]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hinner : ∀ r ∈ Finset.range q,
      (((q * a + r : ℕ) : ZMod (q ^ 3)) ^ N) =
        (r : ZMod (q ^ 3)) ^ N +
          (a : ZMod (q ^ 3)) * ((N : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) *
            (r : ZMod (q ^ 3)) ^ (N - 1)) := by
    intro r _
    have hcast : ((q * a + r : ℕ) : ZMod (q ^ 3)) =
        (a : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) + (r : ZMod (q ^ 3)) := by
      push_cast
      ring
    rw [hcast, add_mul_q_pow_mod_q3 hN1 hodd ⟨M, hM⟩]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, hsum_q, zero_add,
    ← Finset.mul_sum, ← Finset.mul_sum, hNqS, mul_zero]

private lemma inA121707_of_gcd_eq_one {N : ℕ} (hN1 : 1 < N) (hgcd : Nat.gcd N (2 ^ N - 2) = 1) :
    OMA.S_oeis_a316348.InA121707 N := by
  refine ⟨hN1, ?_⟩
  have hsum_eq : ∑ k ∈ Finset.Ico 1 N, k ^ N = ∑ k ∈ Finset.range N, k ^ N := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp [zero_pow (by omega : N ≠ 0)]
  rw [hsum_eq]
  have h2_eq : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  have hodd : Odd N := by
    rw [Nat.odd_iff]
    by_contra h
    have h2N : 2 ∣ N := Nat.dvd_of_mod_eq_zero (by omega)
    have h2pow : 2 ∣ 2 ^ N - 2 := ⟨2 ^ (N - 1) - 1, h2_eq⟩
    have h2gcd : 2 ∣ Nat.gcd N (2 ^ N - 2) := Nat.dvd_gcd h2N h2pow
    rw [hgcd] at h2gcd
    omega
  set S : ℕ := ∑ k ∈ Finset.range N, k ^ N
  by_cases hS : S = 0
  · rw [hS]
    exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (by positivity) hS]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ N.primeFactors
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hq_pos : 0 < p ^ N.factorization p := Nat.pow_pos hp_prime.pos
    have hq_dvd : p ^ N.factorization p ∣ N := Nat.ordProj_dvd N p
    have hp_ne2 : p ≠ 2 := by
      intro h
      subst h
      obtain ⟨k, hk⟩ := hodd
      omega
    have hcop2 : Nat.Coprime 2 (p ^ N.factorization p) := by
      apply Nat.Coprime.pow_right
      rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
      intro h2p
      exact hp_ne2 ((hp_prime.dvd_iff_eq (by decide)).mp h2p)
    have hcop_pow : Nat.Coprime (2 ^ (N - 1) - 1) (p ^ N.factorization p) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
      intro hp_sub
      have hp_2N : p ∣ 2 ^ N - 2 := by
        rw [h2_eq]
        exact dvd_mul_of_dvd_right hp_sub 2
      have hp_gcd : p ∣ Nat.gcd N (2 ^ N - 2) := Nat.dvd_gcd hp_dvd hp_2N
      rw [hgcd] at hp_gcd
      exact hp_prime.not_dvd_one hp_gcd
    have hdvd : (p ^ N.factorization p) ^ 3 ∣ S :=
      q_cube_dvd_sum_pow hN1 hodd hq_pos hq_dvd hcop2 hcop_pow
    rw [← pow_mul, mul_comm] at hdvd
    exact (hp_prime.pow_dvd_iff_le_factorization hS).mp hdvd
  · have hzero : N.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [hzero, mul_zero]
    exact Nat.zero_le _

end OMA.P_oeis_a316348

theorem OMA.solution : type_of% @OMA.S_oeis_a316348.main := by
  intro n hn
  set S : Set ℕ := {k : ℕ | 1 < k ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n → Nat.gcd k (m ^ k - m) = 1}
  have hne : S.Nonempty := OMA.P_oeis_a316348.exists_mem_S n hn
  have hmem : OMA.S_oeis_a316348.a n ∈ S := Nat.sInf_mem hne
  exact OMA.P_oeis_a316348.inA121707_of_gcd_eq_one hmem.1 (hmem.2 2 le_rfl hn)
