import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2

/-!
Next-successor exclusions and exact product/2-adic balance in the three sole-257
support families of Erdős Problem 1052.

The independent #104574 studies a descendant component under the extra condition
that 241 divides the binary exponent divided by eight. This proof imposes no such condition.
The earlier alternative #102055 splits on the infinitude of primes. Here the three
strengthened support families use actual successor and valuation constraints.

Mathematical sources and prior branch credits:
- Unitary divisor sum multiplicativity for unitary perfect numbers (Subbarao–Warren; Wall).
- Sole-257 unitary balance bridge specialization (`unitary_balance_257`): Sol.
- Fixed seed support classification on the 13-absent sole-257 branch: @RobVanProd (#48459)
  building on @wtho704 (desk note 223286).

From `Erdos1052.IsUnitaryPerfect n` and the sole-257 hypothesis we prove the exact
multiplicative unitary balance, exact 2-adic valuation conservation across outside primes,
the minimum outside-prime bounds (5057, 4841, 3529), saturated/absent prime exclusions,
forced external successor lower bounds for every unmatched seed prime (including
223 → r ≥ 229243 and 607 → r ≥ 19423 in A1/A2), and the exclusions of the pairs
(7933, 8191) in A1, (8191, 8221) in A2, and the triple (7927, 8221, 14263) in B, reducing
the target to three separate uniform-bound propositions H1, H2, H3 for A1, A2, and B.
-/

private lemma not_prime_of_mul {d k n : ℕ} (hd : 1 < d) (hk : 1 < k) (h : d * k = n) :
    ¬n.Prime := by
  rintro hn
  rcases (Nat.dvd_prime hn).mp ⟨k, h.symm⟩ with rfl | rfl
  · omega
  · have h2 : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk
    omega

private lemma one_le_two_pow : ∀ m : ℕ, 1 ≤ 2 ^ m
  | 0 => by omega
  | m + 1 => by
    have ih := one_le_two_pow m
    have h : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma pow_pos_of_pos {b : ℕ} (hb : 0 < b) (m : ℕ) : 0 < b ^ m :=
  pow_pos hb m

private lemma two_pow_ge {a k : ℕ} (h : a ≤ k) : 2 ^ a ≤ 2 ^ k := by
  have hk : k = a + (k - a) := by omega
  rw [hk, pow_add]
  have hd := one_le_two_pow (k - a)
  calc
    2 ^ a = 2 ^ a * 1 := (mul_one _).symm
    _ ≤ 2 ^ a * 2 ^ (k - a) := Nat.mul_le_mul_left _ hd

private lemma exists_two_pow_mul_odd : ∀ m : ℕ, m ≠ 0 → ∃ k u, m = 2 ^ k * u ∧ u % 2 = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h2 : m % 2 = 1
    · exact ⟨0, m, by simp, h2⟩
    · obtain ⟨k, u, hku, hu⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k + 1, u, ?_, hu⟩
      have hstep : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by ring
      omega

private lemma prime_odd_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 := by
  by_contra h
  have h2p : 2 ∣ p := by omega
  rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
  · omega
  · exact hp2 h2.symm

private lemma decomp_succ_quotient {r q m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hm : r + 1 = q * m) :
    ∃ k u, m = 2 ^ k * u ∧ 1 ≤ k ∧ u % 2 = 1 := by
  have hr_odd : r % 2 = 1 := prime_odd_of_ne_two hr hr2
  have hq_odd : q % 2 = 1 := prime_odd_of_ne_two hq hq2
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨k, u, hmu, hu_odd⟩ := exists_two_pow_mul_odd m hm0
  refine ⟨k, u, hmu, ?_, hu_odd⟩
  by_contra hk0
  have hkz : k = 0 := by omega
  have hmu0 : m = u := by simpa [hkz] using hmu
  have hmod : (r + 1) % 2 = 1 := by rw [hm, hmu0, Nat.mul_mod, hq_odd, hu_odd]
  omega

private lemma odd_factor_ne_two {s u : ℕ} (hsu : s ∣ u) (hu : u % 2 = 1) : s ≠ 2 := by
  intro hs
  have h2u : 2 ∣ u := hs ▸ hsu
  have hmod := Nat.mod_eq_zero_of_dvd h2u
  omega

private lemma odd_of_mul_odd {a b u : ℕ} (hu : u % 2 = 1) (hab : u = a * b) : b % 2 = 1 := by
  by_contra hb
  have h2b : 2 ∣ b := by omega
  obtain ⟨c, hc⟩ := h2b
  have h2u : 2 ∣ u := ⟨a * c, by rw [hab, hc]; ring⟩
  have hmod := Nat.mod_eq_zero_of_dvd h2u
  omega

private lemma cancel_mul_left {c x y : ℕ} (h : c * x = c * y) (hc : 0 < c) : x = y := by
  by_contra hne
  by_cases hlt : x < y
  · have hle : c * (x + 1) ≤ c * y := Nat.mul_le_mul_left c (by omega)
    have hexp : c * (x + 1) = c * x + c := by ring
    omega
  · have hgt : y < x := by omega
    have hle : c * (y + 1) ≤ c * x := Nat.mul_le_mul_left c (by omega)
    have hexp : c * (y + 1) = c * y + c := by ring
    omega

private lemma lb_of_abundancy_one {cL cR M r : ℕ}
    (hc : cL ≤ 2 * cR)
    (hM : (2 * cR - cL) * (M - 1) ≤ cL)
    (hlt : cL * (r + 1) < 2 * cR * r) : M ≤ r := by
  by_contra h
  have hr : r ≤ M - 1 := by omega
  have hmul : (2 * cR - cL) * r ≤ (2 * cR - cL) * (M - 1) := Nat.mul_le_mul_left _ hr
  have hsub : (2 * cR - cL) * r + cL * r = 2 * cR * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hc]
  have hexp : cL * (r + 1) = cL * r + cL := by ring
  omega

private lemma prod_pos_of_pos {S : Finset ℕ} {f : ℕ → ℕ} :
    (∀ x ∈ S, 0 < f x) → 0 < S.prod f := by
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp
  · intro a s ha ih hpos
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hpos a (Finset.mem_insert_self a s))
      (ih fun x hx => hpos x (Finset.mem_insert_of_mem hx))

private lemma prod_id_le_prod_succ (S : Finset ℕ) :
    S.prod (fun r => r) ≤ S.prod (fun r => r + 1) := by
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (by omega) ih

private lemma prime_dvd_finset_prod {p : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hp : p.Prime) : p ∣ S.prod f → ∃ x ∈ S, p ∣ f x := by
  refine Finset.induction_on S ?_ ?_
  · intro h
    rw [Finset.prod_empty] at h
    have := Nat.le_of_dvd (by omega : 0 < 1) h
    have := hp.one_lt
    omega
  · intro a s ha ih h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨x, hxs, hfx⟩ := ih hs
      exact ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

private lemma factorization_two_self : (2 : ℕ).factorization 2 = 1 := by
  have h0 : (2 : ℕ) ≠ 0 := by omega
  have hlo : 1 ≤ (2 : ℕ).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization h0).mp dvd_rfl
  have hhi : ¬ 2 ≤ (2 : ℕ).factorization 2 := by
    intro h
    have hdvd : 2 ^ 2 ∣ 2 := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mpr h
    have hle : 2 ^ 2 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  omega

private lemma factorization_two_pow : ∀ k : ℕ, ((2 : ℕ) ^ k).factorization 2 = k
  | 0 => Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  | k + 1 => by
    have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have hk0 : (2 : ℕ) ^ k ≠ 0 := by have := one_le_two_pow k; omega
    rw [hpow, Nat.factorization_mul (by omega) hk0, Finsupp.add_apply,
      factorization_two_self, factorization_two_pow k]
    omega

private lemma padicValNat_two_of_eq {m k u : ℕ} (hu : u % 2 = 1) (hm : m = 2 ^ k * u) :
    padicValNat 2 m = k := by
  rw [← Nat.factorization_def m Nat.prime_two, hm]
  have hk0 : (2 : ℕ) ^ k ≠ 0 := by have := one_le_two_pow k; omega
  have hu0 : u ≠ 0 := by omega
  have hndvd : ¬2 ∣ u := by
    intro h2u
    have hmod := Nat.mod_eq_zero_of_dvd h2u
    omega
  rw [Nat.factorization_mul hk0 hu0, Finsupp.add_apply,
    factorization_two_pow k, Nat.factorization_eq_zero_of_not_dvd hndvd]
  omega

private lemma factorization_prod_apply {S : Finset ℕ} {g : ℕ → ℕ} (p : ℕ) :
    (∀ x ∈ S, g x ≠ 0) → (S.prod g).factorization p = S.sum (fun x => (g x).factorization p) := by
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp
  · intro x s hx ih hgs
    have hx0 : g x ≠ 0 := hgs x (Finset.mem_insert_self x s)
    have hs_ne : ∀ y ∈ s, g y ≠ 0 := fun y hy => hgs y (Finset.mem_insert_of_mem hy)
    have hs0 : s.prod g ≠ 0 := by
      have hpos : 0 < s.prod g := prod_pos_of_pos fun y hy => Nat.pos_of_ne_zero (hs_ne y hy)
      omega
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Nat.factorization_mul hx0 hs0,
      Finsupp.add_apply, ih hs_ne]

private lemma pow_257_mod_four : ∀ k : ℕ, 257 ^ k % 4 = 1
  | 0 => by norm_num
  | k + 1 => by
    have h : 257 ^ (k + 1) = 257 * 257 ^ k := by ring
    rw [h, Nat.mul_mod, pow_257_mod_four k]

private lemma odd_pow_add_one_dvd (z : ℕ) : ∀ m : ℕ, z + 1 ∣ z ^ (2 * m + 1) + 1
  | 0 => by simp
  | m + 1 => by
    have ih := odd_pow_add_one_dvd z m
    have hn : z + 1 ∣ z * (z ^ (2 * m + 1) + 1) := by
      obtain ⟨t, ht⟩ := ih
      exact ⟨z * t, by rw [ht]; ring⟩
    have hsum : z + 1 ∣ (z ^ (2 * (m + 1) + 1) + 1) + z * (z ^ (2 * m + 1) + 1) := by
      refine ⟨z ^ (2 * m + 2) + 1, ?_⟩
      let w := z ^ (2 * m)
      have h1 : z ^ (2 * (m + 1) + 1) = w * z ^ 3 := by
        dsimp [w]
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, pow_add]
      have h2 : z ^ (2 * m + 1) = w * z := by
        dsimp [w]
        rw [pow_add, pow_one]
      have h3 : z ^ (2 * m + 2) = w * z ^ 2 := by
        dsimp [w]
        rw [pow_add]
      rw [h1, h2, h3]
      ring
    exact (Nat.dvd_add_left hn).mp hsum

private lemma not_dvd_even_pow_add_one_of_mod_four {q k : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (hk : k % 2 = 0) (x : ℕ) :
    ¬q ∣ x ^ k + 1 := by
  intro hdiv
  have hk2 : k = k / 2 * 2 := by omega
  let y := x ^ (k / 2)
  have hy2 : x ^ k = y ^ 2 :=
    (congrArg (fun n : ℕ => x ^ n) hk2).trans (pow_mul x (k / 2) 2)
  rw [hy2] at hdiv
  have hqy : ¬q ∣ y := by
    intro hy
    obtain ⟨c, hc⟩ := hy
    have hysq : q ∣ y ^ 2 := ⟨q * c ^ 2, by rw [hc]; ring⟩
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hysq).mp hdiv
    have := Nat.le_of_dvd (by omega : 0 < 1) hq1
    omega
  have hcop : y.Coprime q := (hq.coprime_iff_not_dvd.mpr hqy).symm
  have hflt : y ^ (q - 1) ≡ 1 [MOD q] := by
    simpa [Nat.totient_prime hq] using Nat.ModEq.pow_totient hcop
  have hq_eq : q - 1 = 2 * (2 * (q / 4) + 1) := by omega
  have hpow_eq : y ^ (q - 1) = (y ^ 2) ^ (2 * (q / 4) + 1) :=
    (congrArg (fun n : ℕ => y ^ n) hq_eq).trans (pow_mul y 2 (2 * (q / 4) + 1))
  have hdvd_pow : y ^ 2 + 1 ∣ y ^ (q - 1) + 1 :=
    Eq.mp (congrArg (fun n : ℕ => y ^ 2 + 1 ∣ n + 1) hpow_eq.symm)
      (odd_pow_add_one_dvd (y ^ 2) (q / 4))
  have hq_pow : q ∣ y ^ (q - 1) + 1 := dvd_trans hdiv hdvd_pow
  have hmod0 : (y ^ (q - 1) + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hq_pow
  have hmod1 : y ^ (q - 1) % q = 1 % q := hflt
  rw [Nat.add_mod, hmod1, ← Nat.add_mod] at hmod0
  have hq2 : q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod0
  have := Nat.le_of_dvd (by omega : 0 < 2) hq2
  omega

section SolBridge

open OMA.R_Erdos1052_erdos_1052_R1

/-- Split the unitary-perfect product at 2 and one specified odd prime (credit: Sol). -/
private lemma unitary_balance_one_odd_repeated {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq2 : q ≠ 2)
    (h2 : 2 ∣ n) (hqdvd : q ∣ n)
    (hsq : ∀ r, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ n) :
    ∃ P : Finset ℕ,
      (∀ r, r ∈ P ↔ r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ n) ∧
      (2 ^ padicValNat 2 n + 1) * (q ^ n.factorization q + 1) *
          P.prod (fun r => r + 1) = 2 * n ∧
      (2 ^ padicValNat 2 n + 1) * (q ^ n.factorization q + 1) *
          P.prod (fun r => r + 1) =
        2 ^ (padicValNat 2 n + 1) * q ^ n.factorization q * P.prod (fun r => r) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hqmem : q ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hn0⟩⟩
  let P := (n.primeFactors.erase 2).erase q
  have hmem (r : ℕ) : r ∈ P ↔ r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ n := by
    simp only [P, Finset.mem_erase, Nat.mem_primeFactors]
    tauto
  have hfac (r : ℕ) (hr : r ∈ P) : n.factorization r = 1 := by
    obtain ⟨hrp, hr2, hrq, hrdvd⟩ := (hmem r).mp hr
    have hlo := (hrp.dvd_iff_one_le_factorization hn0).mp hrdvd
    have hhi : ¬ 2 ≤ n.factorization r :=
      fun h => hsq r hrp hr2 hrq ((hrp.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have hsplit (f : ℕ → ℕ) :
      n.primeFactors.prod f = f 2 * (f q * P.prod f) := by
    calc
      n.primeFactors.prod f = f 2 * (n.primeFactors.erase 2).prod f :=
        (Finset.mul_prod_erase _ _ h2mem).symm
      _ = f 2 * (f q * P.prod f) := by
        rw [Finset.mul_prod_erase _ _ hqmem]
  have hleft : P.prod (fun r => 1 + r ^ n.factorization r) =
      P.prod (fun r => r + 1) := by
    apply Finset.prod_congr rfl
    intro r hr
    simp [hfac r hr, Nat.add_comm]
  have hright : P.prod (fun r => r ^ n.factorization r) = P.prod (fun r => r) := by
    apply Finset.prod_congr rfl
    intro r hr
    simp [hfac r hr]
  have hbalance := prod_eq_two_mul hn
  rw [hsplit, hleft] at hbalance
  have hdecomp := prod_primeFactors_pow_self hn0
  rw [hsplit, hright] at hdecomp
  rw [Nat.factorization_def _ Nat.prime_two] at hbalance
  rw [Nat.factorization_def _ Nat.prime_two] at hdecomp
  have hprod2n :
      (2 ^ padicValNat 2 n + 1) * (q ^ n.factorization q + 1) *
          P.prod (fun r => r + 1) = 2 * n := by
    convert hbalance using 1
    ac_rfl
  have h2n_eq :
      2 * n =
        2 ^ (padicValNat 2 n + 1) * q ^ n.factorization q * P.prod (fun r => r) := by
    rw [pow_succ]
    convert congrArg (fun m : ℕ => 2 * m) hdecomp.symm using 1
    ac_rfl
  exact ⟨P, hmem, hprod2n, hprod2n.trans h2n_eq⟩

/-- Unitary product balance specialization for sole repeated odd prime 257 (credit: Sol). -/
private lemma unitary_balance_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hval : padicValNat 2 n % 16 = 8) :
    ∃ P : Finset ℕ,
      (∀ r, r ∈ P ↔ r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ∣ n) ∧
      (2 ^ padicValNat 2 n + 1) * (257 ^ n.factorization 257 + 1) *
          P.prod (fun r => r + 1) = 2 * n ∧
      (2 ^ padicValNat 2 n + 1) * (257 ^ n.factorization 257 + 1) *
          P.prod (fun r => r + 1) =
        2 ^ (padicValNat 2 n + 1) * 257 ^ n.factorization 257 * P.prod (fun r => r) := by
  obtain ⟨hp, hp2, hp_sq_dvd⟩ := (hsole 257).mpr rfl
  have h2val : 1 ≤ n.factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    omega
  have h2 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr h2val
  have hdvd : 257 ∣ n :=
    (show 257 ∣ 257 ^ 2 by decide).trans hp_sq_dvd
  exact unitary_balance_one_odd_repeated hn hp hp2 h2 hdvd
    (fun r hr hr2 hr257 hd => hr257 ((hsole r).mp ⟨hr, hr2, hd⟩))

end SolBridge

private lemma sole_257_balance {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 1024 = 0)
    (hm : padicValNat 2 n % 16 = 8) :
    let e := n.factorization 257
    let a := padicValNat 2 n
    let Ω := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 257
    n ≠ 0 ∧ e % 2 = 0 ∧ a % 2 = 0 ∧
      (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) = 2 * n ∧
      (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) =
        2 ^ (a + 1) * 257 ^ e * Ω.prod (fun p => p) ∧
      Ω.sum (fun p => padicValNat 2 (p + 1)) = a ∧
      (∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 257 → ¬s ^ 2 ∣ Ω.prod (fun p => p + 1)) := by
  intro e a Ω
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha8 : 8 ≤ a := by omega
  obtain ⟨P, hmemP, hprodP, hbalP⟩ := unitary_balance_257 hn hS hm
  have hPΩ : P = Ω := by
    ext r
    simp only [Ω, Finset.mem_filter, Nat.mem_primeFactors]
    rw [hmemP r]
    constructor
    · rintro ⟨hrp, hr2, hr257, hrdvd⟩
      exact ⟨⟨hrp, hrdvd, hn0⟩, hr2, hr257⟩
    · rintro ⟨⟨hrp, hrdvd, _⟩, hr2, hr257⟩
      exact ⟨hrp, hr2, hr257, hrdvd⟩
  rw [hPΩ] at hprodP hbalP
  have hprod_id : (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) = 2 * n := hprodP
  have hbal : (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) =
      2 ^ (a + 1) * 257 ^ e * Ω.prod (fun p => p) := hbalP
  have hv2 : Ω.sum (fun p => padicValNat 2 (p + 1)) = a := by
    have hL10 : 2 ^ a + 1 ≠ 0 := by have := one_le_two_pow a; omega
    have hL20 : 257 ^ e + 1 ≠ 0 := by have := pow_pos_of_pos (by omega : 0 < 257) e; omega
    have hL30 : Ω.prod (fun p => p + 1) ≠ 0 := by
      have := prod_pos_of_pos (S := Ω) (f := fun p => p + 1) fun _ _ => by omega
      omega
    have hR10 : (2 : ℕ) ^ (a + 1) ≠ 0 := by have := one_le_two_pow (a + 1); omega
    have hR20 : (257 : ℕ) ^ e ≠ 0 := by have := pow_pos_of_pos (by omega : 0 < 257) e; omega
    have hR30 : Ω.prod (fun p => p) ≠ 0 := by
      have := prod_pos_of_pos (S := Ω) (f := fun p => p) fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
      omega
    have hf_eq := congrArg (fun m => m.factorization 2) hbal
    rw [Nat.factorization_mul (Nat.mul_ne_zero hL10 hL20) hL30, Finsupp.add_apply,
      Nat.factorization_mul hL10 hL20, Finsupp.add_apply,
      Nat.factorization_mul (Nat.mul_ne_zero hR10 hR20) hR30, Finsupp.add_apply,
      Nat.factorization_mul hR10 hR20, Finsupp.add_apply] at hf_eq
    have hvL1 : (2 ^ a + 1).factorization 2 = 0 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      have ha1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
        have hsplit : a = 1 + (a - 1) := by omega
        calc
          2 ^ a = 2 ^ (1 + (a - 1)) := congrArg (fun j : ℕ => (2 : ℕ) ^ j) hsplit
          _ = 2 ^ 1 * 2 ^ (a - 1) := pow_add 2 1 (a - 1)
          _ = 2 * 2 ^ (a - 1) := by rw [pow_one]
      exact padicValNat_two_of_eq (u := 2 ^ a + 1) (by omega) (by simp)
    have hvL2 : (257 ^ e + 1).factorization 2 = 1 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      have hmod4 := pow_257_mod_four e
      exact padicValNat_two_of_eq (u := (257 ^ e + 1) / 2) (by omega)
        (by simp only [pow_one]; omega)
    have hvL3 : (Ω.prod (fun p => p + 1)).factorization 2 =
        Ω.sum (fun p => padicValNat 2 (p + 1)) := by
      rw [factorization_prod_apply 2 fun _ _ => by omega]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact Nat.factorization_def (p + 1) Nat.prime_two
    have hvR1 : ((2 : ℕ) ^ (a + 1)).factorization 2 = a + 1 := factorization_two_pow (a + 1)
    have hvR2 : ((257 : ℕ) ^ e).factorization 2 = 0 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      have hmod4 := pow_257_mod_four e
      exact padicValNat_two_of_eq (u := 257 ^ e) (by omega) (by simp)
    have hvR3 : (Ω.prod (fun p => p)).factorization 2 = 0 := by
      rw [factorization_prod_apply 2 fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.ne_zero]
      have hzero : ∀ p ∈ Ω, p.factorization 2 = 0 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp2, _⟩
        have hp_pr := (Nat.mem_primeFactors.mp hp_pf).1
        rw [Nat.factorization_def _ Nat.prime_two]
        exact padicValNat_two_of_eq (u := p) (prime_odd_of_ne_two hp_pr hp2) (by simp)
      rw [Finset.sum_congr rfl hzero]
      simp
    rw [hvL1, hvL2, hvL3, hvR1, hvR2, hvR3] at hf_eq
    omega
  have hnsq : ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 257 → ¬s ^ 2 ∣ Ω.prod (fun p => p + 1) := by
    intro s hs hs2 hs257 hsq
    have hΩ2n : Ω.prod (fun p => p + 1) ∣ 2 * n :=
      ⟨(2 ^ a + 1) * (257 ^ e + 1), by rw [← hprod_id]; ring⟩
    have hs2n : s ^ 2 ∣ 2 * n := dvd_trans hsq hΩ2n
    have hs_ndvd2 : ¬s ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by omega : 0 < 2) h
      have := hs.one_lt
      omega
    have hcop : (s ^ 2).Coprime 2 := (hs.coprime_iff_not_dvd.mpr hs_ndvd2).pow_left 2
    have hsn : s ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hs2n
    exact hs257 ((hS s).mp ⟨hs, hs2, hsn⟩)
  exact ⟨hn0, by omega, by omega, hprod_id, hbal, hv2, hnsq⟩

private lemma abundancy_subset_lt {a e cL cR : ℕ} {R S : Finset ℕ}
    (hcL : 0 < cL)
    (hbal : cL * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      cR * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r))
    (hS : S ⊆ R) :
    cL * S.prod (fun r => r + 1) < 2 * cR * S.prod (fun r => r) := by
  let K := 2 ^ a * 257 ^ e
  let D := 2 ^ a + 257 ^ e + 1
  have hP2 : 0 < 2 ^ a := one_le_two_pow a
  have hP257 : 0 < 257 ^ e := pow_pos_of_pos (by omega) e
  have hK : 0 < K := Nat.mul_pos hP2 hP257
  have hD : 0 < D := by dsimp [D]; omega
  have hRsucc_pos : 0 < R.prod (fun r => r + 1) := prod_pos_of_pos fun _ _ => by omega
  have hXpos : 0 < cL * R.prod (fun r => r + 1) := Nat.mul_pos hcL hRsucc_pos
  have hDX : 0 < D * (cL * R.prod (fun r => r + 1)) := Nat.mul_pos hD hXpos
  have hrewL : cL * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      K * (cL * R.prod (fun r => r + 1)) + D * (cL * R.prod (fun r => r + 1)) := by
    dsimp [K, D]; ring
  have hrewR : cR * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) =
      K * (2 * cR * R.prod (fun r => r)) := by
    dsimp [K]; ring
  have hKlt : K * (cL * R.prod (fun r => r + 1)) < K * (2 * cR * R.prod (fun r => r)) := by
    omega
  have hRlt : cL * R.prod (fun r => r + 1) < 2 * cR * R.prod (fun r => r) := by
    by_contra hle
    have hge : 2 * cR * R.prod (fun r => r) ≤ cL * R.prod (fun r => r + 1) := by omega
    have := Nat.mul_le_mul_left K hge
    omega
  let U := (R \ S).prod (fun r => r)
  let V := (R \ S).prod (fun r => r + 1)
  have hUV : U ≤ V := prod_id_le_prod_succ (R \ S)
  have hR1 : V * S.prod (fun r => r + 1) = R.prod (fun r => r + 1) := Finset.prod_sdiff hS
  have hR2 : U * S.prod (fun r => r) = R.prod (fun r => r) := Finset.prod_sdiff hS
  have hUlt : U * (cL * S.prod (fun r => r + 1)) < U * (2 * cR * S.prod (fun r => r)) := by
    calc
      U * (cL * S.prod (fun r => r + 1)) ≤ V * (cL * S.prod (fun r => r + 1)) :=
        Nat.mul_le_mul_right _ hUV
      _ = cL * (V * S.prod (fun r => r + 1)) := by ring
      _ = cL * R.prod (fun r => r + 1) := by rw [hR1]
      _ < 2 * cR * R.prod (fun r => r) := hRlt
      _ = 2 * cR * (U * S.prod (fun r => r)) := by rw [← hR2]
      _ = U * (2 * cR * S.prod (fun r => r)) := by ring
  by_contra hle
  have hge : 2 * cR * S.prod (fun r => r) ≤ cL * S.prod (fun r => r + 1) := by omega
  have := Nat.mul_le_mul_left U hge
  omega

private lemma saturated_not_dvd (w : ℕ) {s r : ℕ} {Ω D₀ R : Finset ℕ}
    (hnsq : ¬s ^ 2 ∣ Ω.prod (fun p => p + 1))
    (hwD : w ∈ D₀) (hDΩ : D₀ ⊆ Ω) (hR : R = Ω \ D₀)
    (hsw : s ∣ w + 1) (hrR : r ∈ R) : ¬s ∣ r + 1 := by
  intro hsr
  have hr_sdiff : r ∈ Ω \ D₀ := hR ▸ hrR
  have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp hr_sdiff).1
  have hrnD : r ∉ D₀ := (Finset.mem_sdiff.mp hr_sdiff).2
  have hwr : w ≠ r := fun h => hrnD (h ▸ hwD)
  have hsub : ({w, r} : Finset ℕ) ⊆ Ω := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hDΩ hwD
    · rw [Finset.mem_singleton.mp hx]; exact hrΩ
  have hprod_dvd : (w + 1) * (r + 1) ∣ Ω.prod (fun p => p + 1) := by
    refine ⟨(Ω \ {w, r}).prod (fun p => p + 1), ?_⟩
    have hsdiff := Finset.prod_sdiff (f := fun p => p + 1) hsub
    have hpair : ({w, r} : Finset ℕ).prod (fun p => p + 1) = (w + 1) * (r + 1) := by
      rw [Finset.prod_insert (by simp [hwr]), Finset.prod_singleton]
    rw [hpair] at hsdiff
    exact hsdiff.symm.trans (mul_comm _ _)
  obtain ⟨c1, hc1⟩ := hsw
  obtain ⟨c2, hc2⟩ := hsr
  have hsq : s ^ 2 ∣ (w + 1) * (r + 1) := ⟨c1 * c2, by rw [hc1, hc2]; ring⟩
  exact hnsq (dvd_trans hsq hprod_dvd)

private lemma exists_outside_succ {n a e q : ℕ} {Ω D₀ R : Finset ℕ}
    (hq_prime : q.Prime) (hq4 : q % 4 = 3) (hqn : q ∣ n)
    (ha_even : a % 2 = 0) (he_even : e % 2 = 0)
    (hprod2n : (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) = 2 * n)
    (hsplit : R.prod (fun r => r + 1) * D₀.prod (fun p => p + 1) = Ω.prod (fun p => p + 1))
    (hnotD0 : ¬q ∣ D₀.prod (fun p => p + 1)) :
    ∃ r ∈ R, q ∣ r + 1 := by
  have hq2n : q ∣ (2 ^ a + 1) * (257 ^ e + 1) *
      (R.prod (fun r => r + 1) * D₀.prod (fun p => p + 1)) := by
    rw [hsplit, hprod2n]
    obtain ⟨c, rfl⟩ := hqn
    exact ⟨2 * c, by ring⟩
  have hnot1 : ¬q ∣ 2 ^ a + 1 := not_dvd_even_pow_add_one_of_mod_four hq_prime hq4 ha_even 2
  have hnot2 : ¬q ∣ 257 ^ e + 1 := not_dvd_even_pow_add_one_of_mod_four hq_prime hq4 he_even 257
  have hqRD : q ∣ R.prod (fun r => r + 1) * D₀.prod (fun p => p + 1) := by
    rcases hq_prime.dvd_mul.mp hq2n with h12 | hRD
    · rcases hq_prime.dvd_mul.mp h12 with h1 | h2
      · exact absurd h1 hnot1
      · exact absurd h2 hnot2
    · exact hRD
  have hqR : q ∣ R.prod (fun r => r + 1) :=
    (hq_prime.dvd_mul.mp hqRD).resolve_right hnotD0
  exact prime_dvd_finset_prod hq_prime hqR

private lemma prime_factor_of_quotient {n q r m s M₀ : ℕ} {Ω D₀ R : Finset ℕ}
    (hn0 : n ≠ 0)
    (hΩdef : Ω = n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 257)
    (hΩdvd : Ω.prod (fun p => p + 1) ∣ 2 * n)
    (hnsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → ¬p ^ 2 ∣ Ω.prod (fun p => p + 1))
    (hR : R = Ω \ D₀)
    (hmin : ∀ r' ∈ R, M₀ ≤ r')
    (hrR : r ∈ R)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
    (hm : r + 1 = q * m)
    (hs : s.Prime) (hs2 : s ≠ 2) (hsm : s ∣ m) :
    s = 257 ∨ (s ∈ D₀ ∧ s ≠ q ∧ s ∣ r + 1) ∨ M₀ ≤ s := by
  have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR ▸ hrR)).1
  have hr_dvd_Ω : r + 1 ∣ Ω.prod (fun p => p + 1) :=
    Finset.dvd_prod_of_mem (fun p => p + 1) hrΩ
  have hsr : s ∣ r + 1 := by
    obtain ⟨c, hc⟩ := hsm
    exact ⟨q * c, by rw [hm, hc]; ring⟩
  have hs2n : s ∣ 2 * n := dvd_trans hsr (dvd_trans hr_dvd_Ω hΩdvd)
  have hsn : s ∣ n := (hs.dvd_mul.mp hs2n).resolve_left fun hs_two => by
    have := Nat.le_of_dvd (by omega : 0 < 2) hs_two
    have := hs.one_lt
    omega
  by_cases hs257 : s = 257
  · exact Or.inl hs257
  · have hsΩ : s ∈ Ω := by
      rw [hΩdef, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hs, hsn, hn0⟩, hs2, hs257⟩
    by_cases hsD : s ∈ D₀
    · refine Or.inr (Or.inl ⟨hsD, ?_, hsr⟩)
      rintro rfl
      obtain ⟨c, hc⟩ := hsm
      have hsq : s ^ 2 ∣ r + 1 := ⟨c, by rw [hm, hc]; ring⟩
      exact hnsq s hq hq2 hq257 (dvd_trans hsq hr_dvd_Ω)
    · have hsR : s ∈ R := by
        rw [hR, Finset.mem_sdiff]
        exact ⟨hsΩ, hsD⟩
      exact Or.inr (Or.inr (hmin s hsR))

private lemma succ_4111_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hm : r + 1 = 4111 * m)
    (hodd_min : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → 19 ≤ s) :
    r = 8221 ∨ 32887 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk3 : 3 ≤ k
    · have hpow := two_pow_ge hk3
      exact Or.inr (by omega)
    · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact Or.inl (by omega)
      · exfalso
        have hr_eq : r = 16443 := by omega
        rw [hr_eq] at hr
        exact not_prime_of_mul (d := 3) (k := 5481) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have hs19 : 19 ≤ s := hodd_min s hs_pr hs2 hsm
    have hsu_le : s ≤ u := Nat.le_of_dvd (by omega) hsu
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    have hm38 : 38 ≤ m := by
      rw [hmu]
      exact Nat.mul_le_mul hk2 (by omega : 19 ≤ u)
    exact Or.inr (by omega)

private lemma succ_223_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_min : 4841 ≤ r)
    (hno31sq : ¬31 ^ 2 ∣ r + 1) (hm : r + 1 = 223 * m)
    (hcls : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → s = 31 ∨ s = 257 ∨ 607 ≤ s) :
    229243 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk11 : 11 ≤ k
    · have := two_pow_ge hk11; omega
    · rcases (by omega :
          k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · exfalso
        rw [show r = 7135 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 1427) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 14271 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 4757) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 28543 by omega] at hr
        exact not_prime_of_mul (d := 17) (k := 1679) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 57087 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 19029) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 114175 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 22835) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 228351 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 76117) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    rcases hcls s hs_pr hs2 hsm with hs31 | hs257 | hs607
    · rw [hs31] at hsu
      obtain ⟨u', hu'⟩ := hsu
      by_cases hu'1 : u' = 1
      · subst hu'1
        by_cases hk6 : 6 ≤ k
        · have hm_ge : 2 ^ 6 * (31 * 1) ≤ m := by
            rw [hmu, hu']
            exact Nat.mul_le_mul_right _ (two_pow_ge hk6)
          omega
        · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
            rfl | rfl | rfl | rfl | rfl
          · exfalso
            rw [show r = 13825 by omega] at hr
            exact not_prime_of_mul (d := 5) (k := 2765) (by omega) (by omega) (by norm_num) hr
          · exfalso
            rw [show r = 27651 by omega] at hr
            exact not_prime_of_mul (d := 3) (k := 9217) (by omega) (by omega) (by norm_num) hr
          · exfalso
            rw [show r = 55303 by omega] at hr
            exact not_prime_of_mul (d := 29) (k := 1907) (by omega) (by omega) (by norm_num) hr
          · exfalso
            rw [show r = 110607 by omega] at hr
            exact not_prime_of_mul (d := 3) (k := 36869) (by omega) (by omega) (by norm_num) hr
          · exfalso
            rw [show r = 221215 by omega] at hr
            exact not_prime_of_mul (d := 5) (k := 44243) (by omega) (by omega) (by norm_num) hr
      · have hu'_odd : u' % 2 = 1 := odd_of_mul_odd hu_odd hu'
        have hu'_pos : 0 < u' := by omega
        let s' := u'.minFac
        have hs'_pr : s'.Prime := Nat.minFac_prime hu'1
        have hs'u' : s' ∣ u' := Nat.minFac_dvd u'
        have hs'2 : s' ≠ 2 := odd_factor_ne_two hs'u' hu'_odd
        have hs'm : s' ∣ m := by
          obtain ⟨t, ht⟩ := hs'u'
          exact ⟨2 ^ k * 31 * t, by rw [hmu, hu', ht]; ring⟩
        have := Nat.le_of_dvd hu'_pos hs'u'
        have hs'257 : 257 ≤ s' := by
          rcases hcls s' hs'_pr hs'2 hs'm with hs'31 | hs'257 | hs'607
          · exfalso
            rw [hs'31] at hs'u'
            obtain ⟨t, ht⟩ := hs'u'
            exact hno31sq ⟨223 * 2 ^ k * t, by rw [hm, hmu, hu', ht]; ring⟩
          · omega
          · omega
        have hm_big : 2 * (31 * 257) ≤ m := by
          rw [hmu, hu']
          exact Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 31 (by omega : 257 ≤ u'))
        omega
    · rw [hs257] at hsu
      obtain ⟨u', hu'⟩ := hsu
      by_cases hu'1 : u' = 1
      · subst hu'1
        by_cases hk_ge2 : 2 ≤ k
        · have hm_ge : 2 ^ 2 * (257 * 1) ≤ m := by
            rw [hmu, hu']
            exact Nat.mul_le_mul_right _ (two_pow_ge hk_ge2)
          omega
        · have hk_eq1 : k = 1 := by omega
          subst hk_eq1
          exfalso
          rw [show r = 114621 by omega] at hr
          exact not_prime_of_mul (d := 3) (k := 38207) (by omega) (by omega) (by norm_num) hr
      · have hu'_odd : u' % 2 = 1 := odd_of_mul_odd hu_odd hu'
        have hu'_pos : 0 < u' := by omega
        let s' := u'.minFac
        have hs'_pr : s'.Prime := Nat.minFac_prime hu'1
        have hs'u' : s' ∣ u' := Nat.minFac_dvd u'
        have hs'2 : s' ≠ 2 := odd_factor_ne_two hs'u' hu'_odd
        have hs'm : s' ∣ m := by
          obtain ⟨t, ht⟩ := hs'u'
          exact ⟨2 ^ k * 257 * t, by rw [hmu, hu', ht]; ring⟩
        have := Nat.le_of_dvd hu'_pos hs'u'
        have hs'31 : 31 ≤ s' := by
          rcases hcls s' hs'_pr hs'2 hs'm with hs'31 | hs'257 | hs'607 <;> omega
        have hm_big : 2 * (257 * 31) ≤ m := by
          rw [hmu, hu']
          exact Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 257 (by omega : 31 ≤ u'))
        omega
    · have := Nat.le_of_dvd (by omega : 0 < u) hsu
      have hm1214 : 2 * 607 ≤ m := by
        rw [hmu]
        exact Nat.mul_le_mul hk2 (by omega : 607 ≤ u)
      omega

private lemma succ_607_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_min : 4841 ≤ r) (hm : r + 1 = 607 * m)
    (hodd_min : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → 31 ≤ s) :
    19423 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk5 : 5 ≤ k
    · have := two_pow_ge hk5; omega
    · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exfalso
        rw [show r = 4855 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 971) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 9711 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 3237) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have := hodd_min s hs_pr hs2 hsm
    have := Nat.le_of_dvd (by omega : 0 < u) hsu
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    have hm62 : 2 * 31 ≤ m := by rw [hmu]; exact Nat.mul_le_mul hk2 (by omega : 31 ≤ u)
    omega

private lemma succ_3967_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hm : r + 1 = 3967 * m)
    (hodd_min : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → 223 ≤ s) :
    r = 7933 ∨ 126943 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk5 : 5 ≤ k
    · have := two_pow_ge hk5; exact Or.inr (by omega)
    · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
      · exact Or.inl (by omega)
      · exfalso
        rw [show r = 15867 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 5289) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 31735 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 6347) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 63471 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 21157) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have := hodd_min s hs_pr hs2 hsm
    have := Nat.le_of_dvd (by omega : 0 < u) hsu
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    have hm446 : 2 * 223 ≤ m := by rw [hmu]; exact Nat.mul_le_mul hk2 (by omega : 223 ≤ u)
    exact Or.inr (by omega)

private lemma succ_31_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_min : 4841 ≤ r) (hm : r + 1 = 31 * m)
    (hcls : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → s = 223 ∨ s = 257 ∨ 607 ≤ s) :
    37633 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk11 : 11 ≤ k
    · have := two_pow_ge hk11; omega
    · rcases (by omega :
          k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exfalso
        rw [show r = 7935 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 1587) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 15871 by omega] at hr
        exact not_prime_of_mul (d := 59) (k := 269) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 31743 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 10581) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    rcases hcls s hs_pr hs2 hsm with hs223 | hs257 | hs607
    · rw [hs223] at hsu
      obtain ⟨u', hu'⟩ := hsu
      by_cases hu'1 : u' = 1
      · subst hu'1
        by_cases hk3 : 3 ≤ k
        · have hm_ge : 2 ^ 3 * (223 * 1) ≤ m := by
            rw [hmu, hu']
            exact Nat.mul_le_mul_right _ (two_pow_ge hk3)
          omega
        · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
          · exfalso
            rw [show r = 13825 by omega] at hr
            exact not_prime_of_mul (d := 5) (k := 2765) (by omega) (by omega) (by norm_num) hr
          · exfalso
            rw [show r = 27651 by omega] at hr
            exact not_prime_of_mul (d := 3) (k := 9217) (by omega) (by omega) (by norm_num) hr
      · have hu'_odd : u' % 2 = 1 := odd_of_mul_odd hu_odd hu'
        have hu'_pos : 0 < u' := by omega
        let s' := u'.minFac
        have hs'_pr : s'.Prime := Nat.minFac_prime hu'1
        have hs'u' : s' ∣ u' := Nat.minFac_dvd u'
        have hs'2 : s' ≠ 2 := odd_factor_ne_two hs'u' hu'_odd
        have hs'm : s' ∣ m := by
          obtain ⟨t, ht⟩ := hs'u'
          exact ⟨2 ^ k * 223 * t, by rw [hmu, hu', ht]; ring⟩
        have := Nat.le_of_dvd hu'_pos hs'u'
        have hs'223 : 223 ≤ s' := by
          rcases hcls s' hs'_pr hs'2 hs'm with hs'223 | hs'257 | hs'607 <;> omega
        have hm_big : 2 * (223 * 223) ≤ m := by
          rw [hmu, hu']
          exact Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 223 (by omega : 223 ≤ u'))
        omega
    · rw [hs257] at hsu
      obtain ⟨u', hu'⟩ := hsu
      by_cases hu'1 : u' = 1
      · subst hu'1
        by_cases hk3 : 3 ≤ k
        · have hm_ge : 2 ^ 3 * (257 * 1) ≤ m := by
            rw [hmu, hu']
            exact Nat.mul_le_mul_right _ (two_pow_ge hk3)
          omega
        · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
          · exfalso
            rw [show r = 15933 by omega] at hr
            exact not_prime_of_mul (d := 3) (k := 5311) (by omega) (by omega) (by norm_num) hr
          · exfalso
            rw [show r = 31867 by omega] at hr
            exact not_prime_of_mul (d := 11) (k := 2897) (by omega) (by omega) (by norm_num) hr
      · have hu'_odd : u' % 2 = 1 := odd_of_mul_odd hu_odd hu'
        have hu'_pos : 0 < u' := by omega
        let s' := u'.minFac
        have hs'_pr : s'.Prime := Nat.minFac_prime hu'1
        have hs'u' : s' ∣ u' := Nat.minFac_dvd u'
        have hs'2 : s' ≠ 2 := odd_factor_ne_two hs'u' hu'_odd
        have hs'm : s' ∣ m := by
          obtain ⟨t, ht⟩ := hs'u'
          exact ⟨2 ^ k * 257 * t, by rw [hmu, hu', ht]; ring⟩
        have := Nat.le_of_dvd hu'_pos hs'u'
        have hs'223 : 223 ≤ s' := by
          rcases hcls s' hs'_pr hs'2 hs'm with hs'223 | hs'257 | hs'607 <;> omega
        have hm_big : 2 * (257 * 223) ≤ m := by
          rw [hmu, hu']
          exact Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 257 (by omega : 223 ≤ u'))
        omega
    · have := Nat.le_of_dvd (by omega : 0 < u) hsu
      have hm1214 : 2 * 607 ≤ m := by
        rw [hmu]
        exact Nat.mul_le_mul hk2 (by omega : 607 ≤ u)
      omega

private lemma succ_19_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_min : 3529 ≤ r) (hm : r + 1 = 19 * m)
    (hcls : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → s = 257 ∨ 991 ≤ s) :
    19531 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk11 : 11 ≤ k
    · have := two_pow_ge hk11; omega
    · rcases (by omega :
          k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exfalso
        rw [show r = 4863 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 1621) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 9727 by omega] at hr
        exact not_prime_of_mul (d := 71) (k := 137) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 19455 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 3891) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    rcases hcls s hs_pr hs2 hsm with hs257 | hs991
    · rw [hs257] at hsu
      obtain ⟨u', hu'⟩ := hsu
      by_cases hu'1 : u' = 1
      · subst hu'1
        by_cases hk_ge2 : 2 ≤ k
        · have hm_ge : 2 ^ 2 * (257 * 1) ≤ m := by
            rw [hmu, hu']
            exact Nat.mul_le_mul_right _ (two_pow_ge hk_ge2)
          omega
        · have hk_eq1 : k = 1 := by omega
          subst hk_eq1
          exfalso
          rw [show r = 9765 by omega] at hr
          exact not_prime_of_mul (d := 5) (k := 1953) (by omega) (by omega) (by norm_num) hr
      · have hu'_odd : u' % 2 = 1 := odd_of_mul_odd hu_odd hu'
        have hu'_pos : 0 < u' := by omega
        let s' := u'.minFac
        have hs'_pr : s'.Prime := Nat.minFac_prime hu'1
        have hs'u' : s' ∣ u' := Nat.minFac_dvd u'
        have hs'2 : s' ≠ 2 := odd_factor_ne_two hs'u' hu'_odd
        have hs'm : s' ∣ m := by
          obtain ⟨t, ht⟩ := hs'u'
          exact ⟨2 ^ k * 257 * t, by rw [hmu, hu', ht]; ring⟩
        have := Nat.le_of_dvd hu'_pos hs'u'
        have hs'257 : 257 ≤ s' := by
          rcases hcls s' hs'_pr hs'2 hs'm with hs'257 | hs'991 <;> omega
        have hm_big : 2 * (257 * 257) ≤ m := by
          rw [hmu, hu']
          exact Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 257 (by omega : 257 ≤ u'))
        omega
    · have := Nat.le_of_dvd (by omega : 0 < u) hsu
      have hm1982 : 2 * 991 ≤ m := by
        rw [hmu]
        exact Nat.mul_le_mul hk2 (by omega : 991 ≤ u)
      omega

private lemma succ_991_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_min : 3529 ≤ r) (hm : r + 1 = 991 * m)
    (hodd_min : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → 19 ≤ s) :
    7927 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk3 : 3 ≤ k
    · have := two_pow_ge hk3; omega
    · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · omega
      · exfalso
        rw [show r = 3963 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 1321) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have := hodd_min s hs_pr hs2 hsm
    have := Nat.le_of_dvd (by omega : 0 < u) hsu
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    have hm38 : 2 * 19 ≤ m := by rw [hmu]; exact Nat.mul_le_mul hk2 (by omega : 19 ≤ u)
    omega

private lemma succ_1783_bound {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hm : r + 1 = 1783 * m)
    (hodd_min : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ m → 19 ≤ s) :
    14263 ≤ r := by
  obtain ⟨k, u, hmu, hk1, hu_odd⟩ :=
    decomp_succ_quotient hr hr2 (by norm_num) (by omega) hm
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hk3 : 3 ≤ k
    · have := two_pow_ge hk3; omega
    · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exfalso
        rw [show r = 3565 by omega] at hr
        exact not_prime_of_mul (d := 5) (k := 713) (by omega) (by omega) (by norm_num) hr
      · exfalso
        rw [show r = 7131 by omega] at hr
        exact not_prime_of_mul (d := 3) (k := 2377) (by omega) (by omega) (by norm_num) hr
  · let s := u.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hu1
    have hsu : s ∣ u := Nat.minFac_dvd u
    have hs2 : s ≠ 2 := odd_factor_ne_two hsu hu_odd
    have hsm : s ∣ m := by obtain ⟨t, ht⟩ := hsu; exact ⟨2 ^ k * t, by rw [hmu, ht]; ring⟩
    have := hodd_min s hs_pr hs2 hsm
    have := Nat.le_of_dvd (by omega : 0 < u) hsu
    have hk2 : 2 ≤ 2 ^ k := two_pow_ge hk1
    have hm38 : 2 * 19 ≤ m := by rw [hmu]; exact Nat.mul_le_mul hk2 (by omega : 19 ≤ u)
    omega

private lemma d0_A1_eval :
    let D₀ : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}
    D₀.prod (fun p => p + 1) = (3 * 5 * 7 * 19 * 31) * 2 ^ 30 ∧
    D₀.prod (fun p => p) = (3 * 5 * 7 * 19 * 31) * 536977087 ∧
    (D₀.sum fun p => padicValNat 2 (p + 1)) = 30 := by
  intro D₀
  have hv4 : padicValNat 2 4 = 2 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv6 : padicValNat 2 6 = 1 := padicValNat_two_of_eq (u := 3) (by norm_num) (by norm_num)
  have hv8 : padicValNat 2 8 = 3 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv20 : padicValNat 2 20 = 2 := padicValNat_two_of_eq (u := 5) (by norm_num) (by norm_num)
  have hv32 : padicValNat 2 32 = 5 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv224 : padicValNat 2 224 = 5 := padicValNat_two_of_eq (u := 7) (by norm_num) (by norm_num)
  have hv608 : padicValNat 2 608 = 5 := padicValNat_two_of_eq (u := 19) (by norm_num) (by norm_num)
  have hv3968 : padicValNat 2 3968 = 7 := padicValNat_two_of_eq (u := 31) (by norm_num) (by norm_num)
  have h3 : (3 : ℕ) ∉ ({5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) := by simp
  have h5 : (5 : ℕ) ∉ ({7, 19, 31, 223, 607, 3967} : Finset ℕ) := by simp
  have h7 : (7 : ℕ) ∉ ({19, 31, 223, 607, 3967} : Finset ℕ) := by simp
  have h19 : (19 : ℕ) ∉ ({31, 223, 607, 3967} : Finset ℕ) := by simp
  have h31 : (31 : ℕ) ∉ ({223, 607, 3967} : Finset ℕ) := by simp
  have h223 : (223 : ℕ) ∉ ({607, 3967} : Finset ℕ) := by simp
  have h607 : (607 : ℕ) ∉ ({3967} : Finset ℕ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · dsimp [D₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_insert h7,
      Finset.prod_insert h19, Finset.prod_insert h31, Finset.prod_insert h223,
      Finset.prod_insert h607, Finset.prod_singleton]
    norm_num
  · dsimp [D₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_insert h7,
      Finset.prod_insert h19, Finset.prod_insert h31, Finset.prod_insert h223,
      Finset.prod_insert h607, Finset.prod_singleton]
    norm_num
  · dsimp [D₀]
    rw [Finset.sum_insert h3, Finset.sum_insert h5, Finset.sum_insert h7,
      Finset.sum_insert h19, Finset.sum_insert h31, Finset.sum_insert h223,
      Finset.sum_insert h607, Finset.sum_singleton]
    norm_num [hv4, hv6, hv8, hv20, hv32, hv224, hv608, hv3968]

private lemma d0_A2_eval :
    let D₀ : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 4111}
    D₀.prod (fun p => p + 1) = (3 * 5 * 7 * 19) * (2 ^ 27 * 257) ∧
    D₀.prod (fun p => p) = (3 * 5 * 7 * 19) * 17250541201 ∧
    (D₀.sum fun p => padicValNat 2 (p + 1)) = 27 := by
  intro D₀
  have hv4 : padicValNat 2 4 = 2 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv6 : padicValNat 2 6 = 1 := padicValNat_two_of_eq (u := 3) (by norm_num) (by norm_num)
  have hv8 : padicValNat 2 8 = 3 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv20 : padicValNat 2 20 = 2 := padicValNat_two_of_eq (u := 5) (by norm_num) (by norm_num)
  have hv32 : padicValNat 2 32 = 5 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv224 : padicValNat 2 224 = 5 := padicValNat_two_of_eq (u := 7) (by norm_num) (by norm_num)
  have hv608 : padicValNat 2 608 = 5 := padicValNat_two_of_eq (u := 19) (by norm_num) (by norm_num)
  have hv4112 : padicValNat 2 4112 = 4 := padicValNat_two_of_eq (u := 257) (by norm_num) (by norm_num)
  have h3 : (3 : ℕ) ∉ ({5, 7, 19, 31, 223, 607, 4111} : Finset ℕ) := by simp
  have h5 : (5 : ℕ) ∉ ({7, 19, 31, 223, 607, 4111} : Finset ℕ) := by simp
  have h7 : (7 : ℕ) ∉ ({19, 31, 223, 607, 4111} : Finset ℕ) := by simp
  have h19 : (19 : ℕ) ∉ ({31, 223, 607, 4111} : Finset ℕ) := by simp
  have h31 : (31 : ℕ) ∉ ({223, 607, 4111} : Finset ℕ) := by simp
  have h223 : (223 : ℕ) ∉ ({607, 4111} : Finset ℕ) := by simp
  have h607 : (607 : ℕ) ∉ ({4111} : Finset ℕ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · dsimp [D₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_insert h7,
      Finset.prod_insert h19, Finset.prod_insert h31, Finset.prod_insert h223,
      Finset.prod_insert h607, Finset.prod_singleton]
    norm_num
  · dsimp [D₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_insert h7,
      Finset.prod_insert h19, Finset.prod_insert h31, Finset.prod_insert h223,
      Finset.prod_insert h607, Finset.prod_singleton]
    norm_num
  · dsimp [D₀]
    rw [Finset.sum_insert h3, Finset.sum_insert h5, Finset.sum_insert h7,
      Finset.sum_insert h19, Finset.sum_insert h31, Finset.sum_insert h223,
      Finset.sum_insert h607, Finset.sum_singleton]
    norm_num [hv4, hv6, hv8, hv20, hv32, hv224, hv608, hv4112]

private lemma d0_B_eval :
    let D₀ : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 4111}
    D₀.prod (fun p => p + 1) = (3 * 5 * 7 * 31 * 223) * (2 ^ 30 * 257) ∧
    D₀.prod (fun p => p) = (3 * 5 * 7 * 31 * 223) * 138014931877 ∧
    (D₀.sum fun p => padicValNat 2 (p + 1)) = 30 := by
  intro D₀
  have hv4 : padicValNat 2 4 = 2 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv6 : padicValNat 2 6 = 1 := padicValNat_two_of_eq (u := 3) (by norm_num) (by norm_num)
  have hv8 : padicValNat 2 8 = 3 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv20 : padicValNat 2 20 = 2 := padicValNat_two_of_eq (u := 5) (by norm_num) (by norm_num)
  have hv32 : padicValNat 2 32 = 5 := padicValNat_two_of_eq (u := 1) (by norm_num) (by norm_num)
  have hv224 : padicValNat 2 224 = 5 := padicValNat_two_of_eq (u := 7) (by norm_num) (by norm_num)
  have hv992 : padicValNat 2 992 = 5 := padicValNat_two_of_eq (u := 31) (by norm_num) (by norm_num)
  have hv1784 : padicValNat 2 1784 = 3 := padicValNat_two_of_eq (u := 223) (by norm_num) (by norm_num)
  have hv4112 : padicValNat 2 4112 = 4 := padicValNat_two_of_eq (u := 257) (by norm_num) (by norm_num)
  have h3 : (3 : ℕ) ∉ ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) := by simp
  have h5 : (5 : ℕ) ∉ ({7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) := by simp
  have h7 : (7 : ℕ) ∉ ({19, 31, 223, 991, 1783, 4111} : Finset ℕ) := by simp
  have h19 : (19 : ℕ) ∉ ({31, 223, 991, 1783, 4111} : Finset ℕ) := by simp
  have h31 : (31 : ℕ) ∉ ({223, 991, 1783, 4111} : Finset ℕ) := by simp
  have h223 : (223 : ℕ) ∉ ({991, 1783, 4111} : Finset ℕ) := by simp
  have h991 : (991 : ℕ) ∉ ({1783, 4111} : Finset ℕ) := by simp
  have h1783 : (1783 : ℕ) ∉ ({4111} : Finset ℕ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · dsimp [D₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_insert h7,
      Finset.prod_insert h19, Finset.prod_insert h31, Finset.prod_insert h223,
      Finset.prod_insert h991, Finset.prod_insert h1783, Finset.prod_singleton]
    norm_num
  · dsimp [D₀]
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_insert h7,
      Finset.prod_insert h19, Finset.prod_insert h31, Finset.prod_insert h223,
      Finset.prod_insert h991, Finset.prod_insert h1783, Finset.prod_singleton]
    norm_num
  · dsimp [D₀]
    rw [Finset.sum_insert h3, Finset.sum_insert h5, Finset.sum_insert h7,
      Finset.sum_insert h19, Finset.sum_insert h31, Finset.sum_insert h223,
      Finset.sum_insert h991, Finset.sum_insert h1783, Finset.sum_singleton]
    norm_num [hv4, hv6, hv8, hv20, hv32, hv224, hv992, hv1784, hv4112]

private lemma branch_A1_facts {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 1024 = 0)
    (hm : padicValNat 2 n % 16 = 8)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬13 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n)
    (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) :
    let e := n.factorization 257
    let a := padicValNat 2 n
    let R := n.primeFactors.filter fun r =>
      r ∉ ({2, 3, 5, 7, 19, 31, 223, 257, 607, 3967} : Finset ℕ)
    2 ^ 30 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      536977087 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) ∧
    (R.sum fun r => padicValNat 2 (r + 1)) + 30 = a ∧
    (∀ r ∈ R, 5057 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 19, 31} : Finset ℕ), ¬s ∣ r + 1) ∧
    (∃ r ∈ R, 223 ∣ r + 1 ∧ 229243 ≤ r) ∧
    (∃ r ∈ R, 607 ∣ r + 1 ∧ 19423 ≤ r) ∧
    (∃ r ∈ R, 3967 ∣ r + 1 ∧ (r = 7933 ∨ 126943 ≤ r)) ∧
    ¬(7933 ∣ n ∧ 8191 ∣ n) := by
  intro e a R
  obtain ⟨hn0, he_even, ha_even, hprod2n, hbalΩ, hv2Ω, hnsq⟩ :=
    sole_257_balance hn hS he hm
  let Ω := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 257
  let D₀ : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}
  obtain ⟨hD0_succ, hD0_id, hD0_v2⟩ := d0_A1_eval
  have hΩdvd : Ω.prod (fun p => p + 1) ∣ 2 * n :=
    ⟨(2 ^ a + 1) * (257 ^ e + 1), by rw [← hprod2n]; ring⟩
  have hmemΩ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p ∈ Ω := by
    intro p hp hp2 hp257 hpn
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpn, hn0⟩, hp2, hp257⟩
  have hD0_sub : D₀ ⊆ Ω := by
    intro p hp
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmemΩ 3 (by norm_num) (by norm_num) (by norm_num) h3
    · exact hmemΩ 5 (by norm_num) (by norm_num) (by norm_num) h5
    · exact hmemΩ 7 (by norm_num) (by norm_num) (by norm_num) h7
    · exact hmemΩ 19 (by norm_num) (by norm_num) (by norm_num) h19
    · exact hmemΩ 31 (by norm_num) (by norm_num) (by norm_num) h31
    · exact hmemΩ 223 (by norm_num) (by norm_num) (by norm_num) h223
    · exact hmemΩ 607 (by norm_num) (by norm_num) (by norm_num) h607
    · exact hmemΩ 3967 (by norm_num) (by norm_num) (by norm_num) h3967
  have hR_eq : R = Ω \ D₀ := by
    ext r
    simp only [R, Ω, D₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hr, n2, n3, n5, n7, n19, n31, n223, n257, n607, n3967⟩
      exact ⟨⟨hr, n2, n257⟩, n3, n5, n7, n19, n31, n223, n607, n3967⟩
    · rintro ⟨⟨hr, n2, n257⟩, n3, n5, n7, n19, n31, n223, n607, n3967⟩
      exact ⟨hr, n2, n3, n5, n7, n19, n31, n223, n257, n607, n3967⟩
  have hsplit_succ : R.prod (fun r => r + 1) * D₀.prod (fun p => p + 1) =
      Ω.prod (fun p => p + 1) := by
    rw [hR_eq]; exact Finset.prod_sdiff hD0_sub
  have hsplit_id : R.prod (fun r => r) * D₀.prod (fun p => p) = Ω.prod (fun p => p) := by
    rw [hR_eq]; exact Finset.prod_sdiff hD0_sub
  have hbal : 2 ^ 30 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      536977087 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) := by
    have hmul : (3 * 5 * 7 * 19 * 31) *
        (2 ^ 30 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1)) =
        (3 * 5 * 7 * 19 * 31) *
        (536977087 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r)) := by
      calc
        (3 * 5 * 7 * 19 * 31) *
            (2 ^ 30 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1)) =
            (2 ^ a + 1) * (257 ^ e + 1) *
            (R.prod (fun r => r + 1) * ((3 * 5 * 7 * 19 * 31) * 2 ^ 30)) := by ring
        _ = (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) := by
          rw [← hD0_succ, hsplit_succ]
        _ = 2 ^ (a + 1) * 257 ^ e * Ω.prod (fun p => p) := hbalΩ
        _ = 2 ^ (a + 1) * 257 ^ e *
            (R.prod (fun r => r) * ((3 * 5 * 7 * 19 * 31) * 536977087)) := by
          rw [← hsplit_id, hD0_id]
        _ = (3 * 5 * 7 * 19 * 31) *
            (536977087 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r)) := by ring
    exact cancel_mul_left hmul (by norm_num)
  have hv2 : (R.sum fun r => padicValNat 2 (r + 1)) + 30 = a := by
    have hsplit_v2 : (R.sum fun r => padicValNat 2 (r + 1)) +
        (D₀.sum fun p => padicValNat 2 (p + 1)) = Ω.sum fun p => padicValNat 2 (p + 1) := by
      rw [hR_eq]; exact Finset.sum_sdiff hD0_sub
    rw [← hD0_v2, hsplit_v2]
    exact hv2Ω
  have hR_pr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 := by
    intro r hr
    have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hr)).1
    rcases Finset.mem_filter.mp hrΩ with ⟨hr_pf, hr2, hr257⟩
    exact ⟨(Nat.mem_primeFactors.mp hr_pf).1, hr2, hr257⟩
  have hmin5057 : ∀ r ∈ R, 5057 ≤ r := by
    intro r hr
    have hsub : ({r} : Finset ℕ) ⊆ R := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact hr
    have hlt := abundancy_subset_lt (by norm_num) hbal hsub
    simp only [Finset.prod_singleton] at hlt
    exact lb_of_abundancy_one (by norm_num) (by norm_num) hlt
  have hsat : ∀ r ∈ R, ∀ s ∈ ({3, 5, 7, 13, 19, 31} : Finset ℕ), ¬s ∣ r + 1 := by
    intro r hr s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact saturated_not_dvd 5 (hnsq 3 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨2, by norm_num⟩ hr
    · exact saturated_not_dvd 19 (hnsq 5 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨4, by norm_num⟩ hr
    · exact saturated_not_dvd 223 (hnsq 7 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨32, by norm_num⟩ hr
    · intro h13r
      have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hr)).1
      have h13_2n : 13 ∣ 2 * n :=
        dvd_trans h13r (dvd_trans (Finset.dvd_prod_of_mem (fun p => p + 1) hrΩ) hΩdvd)
      exact h13 (((by norm_num : Nat.Prime 13).dvd_mul.mp h13_2n).resolve_left
        fun h => by have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    · exact saturated_not_dvd 607 (hnsq 19 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨32, by norm_num⟩ hr
    · exact saturated_not_dvd 3967 (hnsq 31 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨128, by norm_num⟩ hr
  have hmin_sat : ∀ r ∈ R, 5057 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 19, 31} : Finset ℕ), ¬s ∣ r + 1 :=
    fun r hr => ⟨hmin5057 r hr, hsat r hr⟩
  have hodd_cls : ∀ {q r m s : ℕ}, r ∈ R → q.Prime → q ≠ 2 → q ≠ 257 → r + 1 = q * m →
      s.Prime → s ≠ 2 → s ∣ m →
      (s ∈ ({223, 257, 607, 3967} : Finset ℕ) ∧ s ≠ q) ∨ 5057 ≤ s := by
    intro q r m s hrR hq hq2 hq257 hqm hs hs2 hsm
    rcases prime_factor_of_quotient hn0 rfl hΩdvd hnsq hR_eq hmin5057 hrR hq hq2 hq257 hqm
        hs hs2 hsm with rfl | ⟨hsD, hsq, hsr⟩ | h5057
    · exact Or.inl ⟨by simp, hq257.symm⟩
    · simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hsD
      rcases hsD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hsr (hsat r hrR 3 (by simp))
      · exact absurd hsr (hsat r hrR 5 (by simp))
      · exact absurd hsr (hsat r hrR 7 (by simp))
      · exact absurd hsr (hsat r hrR 19 (by simp))
      · exact absurd hsr (hsat r hrR 31 (by simp))
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
    · exact Or.inr h5057
  have hs223 : ∃ r ∈ R, 223 ∣ r + 1 ∧ 229243 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 223) (by norm_num) (by norm_num) h223
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hrR)).1
    have hno31sq : ¬31 ^ 2 ∣ r + 1 := fun hsq =>
      hnsq 31 (by norm_num) (by norm_num) (by norm_num)
        (dvd_trans hsq (Finset.dvd_prod_of_mem (fun p => p + 1) hrΩ))
    refine ⟨r, hrR, ⟨c, hc⟩, succ_223_bound hr_pr hr2
      (Nat.le_trans (by norm_num) (hmin5057 r hrR)) hno31sq hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, hs_ne⟩ | h5057
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl
      · exact absurd rfl hs_ne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by norm_num))
      · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inr (Or.inr (Nat.le_trans (by norm_num) h5057))
  have hs607 : ∃ r ∈ R, 607 ∣ r + 1 ∧ 19423 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 607) (by norm_num) (by norm_num) h607
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_607_bound hr_pr hr2
      (Nat.le_trans (by norm_num) (hmin5057 r hrR)) hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h5057
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h5057
  have hs3967 : ∃ r ∈ R, 3967 ∣ r + 1 ∧ (r = 7933 ∨ 126943 ≤ r) := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 3967) (by norm_num) (by norm_num) h3967
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_3967_bound hr_pr hr2 hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h5057
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h5057
  have hexcl : ¬(7933 ∣ n ∧ 8191 ∣ n) := by
    rintro ⟨h7933, h8191⟩
    have hm7933 : 7933 ∈ R := by
      simp only [R, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨by norm_num, h7933, hn0⟩, by norm_num⟩
    have hm8191 : 8191 ∈ R := by
      simp only [R, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨by norm_num, h8191, hn0⟩, by norm_num⟩
    have hsub : ({7933, 8191} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm7933
      · rw [Finset.mem_singleton.mp hx]; exact hm8191
    have hlt := abundancy_subset_lt (by norm_num) hbal hsub
    have hne : (7933 : ℕ) ∉ ({8191} : Finset ℕ) := by simp
    rw [Finset.prod_insert hne, Finset.prod_singleton,
      Finset.prod_insert hne, Finset.prod_singleton] at hlt
    norm_num at hlt
  exact ⟨hbal, hv2, hmin_sat, hs223, hs607, hs3967, hexcl⟩

private lemma branch_A2_facts {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 1024 = 0)
    (hm : padicValNat 2 n % 16 = 8)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬13 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n)
    (h607 : 607 ∣ n) (h4111 : 4111 ∣ n) :
    let e := n.factorization 257
    let a := padicValNat 2 n
    let R := n.primeFactors.filter fun r =>
      r ∉ ({2, 3, 5, 7, 19, 31, 223, 257, 607, 4111} : Finset ℕ)
    2 ^ 27 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      17250541201 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) ∧
    (R.sum fun r => padicValNat 2 (r + 1)) + 27 = a ∧
    (∀ r ∈ R, 4841 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 19} : Finset ℕ), ¬s ∣ r + 1) ∧
    (∃ r ∈ R, 31 ∣ r + 1 ∧ 37633 ≤ r) ∧
    (∃ r ∈ R, 223 ∣ r + 1 ∧ 229243 ≤ r) ∧
    (∃ r ∈ R, 607 ∣ r + 1 ∧ 19423 ≤ r) ∧
    (∃ r ∈ R, 4111 ∣ r + 1 ∧ (r = 8221 ∨ 32887 ≤ r)) ∧
    ¬(8191 ∣ n ∧ 8221 ∣ n) := by
  intro e a R
  obtain ⟨hn0, he_even, ha_even, hprod2n, hbalΩ, hv2Ω, hnsq⟩ :=
    sole_257_balance hn hS he hm
  let Ω := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 257
  let D₀ : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 4111}
  obtain ⟨hD0_succ, hD0_id, hD0_v2⟩ := d0_A2_eval
  have hΩdvd : Ω.prod (fun p => p + 1) ∣ 2 * n :=
    ⟨(2 ^ a + 1) * (257 ^ e + 1), by rw [← hprod2n]; ring⟩
  have hmemΩ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p ∈ Ω := by
    intro p hp hp2 hp257 hpn
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpn, hn0⟩, hp2, hp257⟩
  have hD0_sub : D₀ ⊆ Ω := by
    intro p hp
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmemΩ 3 (by norm_num) (by norm_num) (by norm_num) h3
    · exact hmemΩ 5 (by norm_num) (by norm_num) (by norm_num) h5
    · exact hmemΩ 7 (by norm_num) (by norm_num) (by norm_num) h7
    · exact hmemΩ 19 (by norm_num) (by norm_num) (by norm_num) h19
    · exact hmemΩ 31 (by norm_num) (by norm_num) (by norm_num) h31
    · exact hmemΩ 223 (by norm_num) (by norm_num) (by norm_num) h223
    · exact hmemΩ 607 (by norm_num) (by norm_num) (by norm_num) h607
    · exact hmemΩ 4111 (by norm_num) (by norm_num) (by norm_num) h4111
  have hR_eq : R = Ω \ D₀ := by
    ext r
    simp only [R, Ω, D₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hr, n2, n3, n5, n7, n19, n31, n223, n257, n607, n4111⟩
      exact ⟨⟨hr, n2, n257⟩, n3, n5, n7, n19, n31, n223, n607, n4111⟩
    · rintro ⟨⟨hr, n2, n257⟩, n3, n5, n7, n19, n31, n223, n607, n4111⟩
      exact ⟨hr, n2, n3, n5, n7, n19, n31, n223, n257, n607, n4111⟩
  have hsplit_succ : R.prod (fun r => r + 1) * D₀.prod (fun p => p + 1) =
      Ω.prod (fun p => p + 1) := by
    rw [hR_eq]; exact Finset.prod_sdiff hD0_sub
  have hsplit_id : R.prod (fun r => r) * D₀.prod (fun p => p) = Ω.prod (fun p => p) := by
    rw [hR_eq]; exact Finset.prod_sdiff hD0_sub
  have hbal : 2 ^ 27 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      17250541201 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) := by
    have hmul : (3 * 5 * 7 * 19) *
        (2 ^ 27 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1)) =
        (3 * 5 * 7 * 19) *
        (17250541201 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r)) := by
      calc
        (3 * 5 * 7 * 19) *
            (2 ^ 27 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1)) =
            (2 ^ a + 1) * (257 ^ e + 1) *
            (R.prod (fun r => r + 1) * ((3 * 5 * 7 * 19) * (2 ^ 27 * 257))) := by ring
        _ = (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) := by
          rw [← hD0_succ, hsplit_succ]
        _ = 2 ^ (a + 1) * 257 ^ e * Ω.prod (fun p => p) := hbalΩ
        _ = 2 ^ (a + 1) * 257 ^ e *
            (R.prod (fun r => r) * ((3 * 5 * 7 * 19) * 17250541201)) := by
          rw [← hsplit_id, hD0_id]
        _ = (3 * 5 * 7 * 19) *
            (17250541201 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r)) := by ring
    exact cancel_mul_left hmul (by norm_num)
  have hv2 : (R.sum fun r => padicValNat 2 (r + 1)) + 27 = a := by
    have hsplit_v2 : (R.sum fun r => padicValNat 2 (r + 1)) +
        (D₀.sum fun p => padicValNat 2 (p + 1)) = Ω.sum fun p => padicValNat 2 (p + 1) := by
      rw [hR_eq]; exact Finset.sum_sdiff hD0_sub
    rw [← hD0_v2, hsplit_v2]
    exact hv2Ω
  have hR_pr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 := by
    intro r hr
    have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hr)).1
    rcases Finset.mem_filter.mp hrΩ with ⟨hr_pf, hr2, hr257⟩
    exact ⟨(Nat.mem_primeFactors.mp hr_pf).1, hr2, hr257⟩
  have hmin4841 : ∀ r ∈ R, 4841 ≤ r := by
    intro r hr
    have hsub : ({r} : Finset ℕ) ⊆ R := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact hr
    have hlt := abundancy_subset_lt (by norm_num) hbal hsub
    simp only [Finset.prod_singleton] at hlt
    exact lb_of_abundancy_one (by norm_num) (by norm_num) hlt
  have hsat : ∀ r ∈ R, ∀ s ∈ ({3, 5, 7, 13, 19} : Finset ℕ), ¬s ∣ r + 1 := by
    intro r hr s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact saturated_not_dvd 5 (hnsq 3 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨2, by norm_num⟩ hr
    · exact saturated_not_dvd 19 (hnsq 5 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨4, by norm_num⟩ hr
    · exact saturated_not_dvd 223 (hnsq 7 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨32, by norm_num⟩ hr
    · intro h13r
      have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hr)).1
      have h13_2n : 13 ∣ 2 * n :=
        dvd_trans h13r (dvd_trans (Finset.dvd_prod_of_mem (fun p => p + 1) hrΩ) hΩdvd)
      exact h13 (((by norm_num : Nat.Prime 13).dvd_mul.mp h13_2n).resolve_left
        fun h => by have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    · exact saturated_not_dvd 607 (hnsq 19 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨32, by norm_num⟩ hr
  have hmin_sat : ∀ r ∈ R, 4841 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 19} : Finset ℕ), ¬s ∣ r + 1 :=
    fun r hr => ⟨hmin4841 r hr, hsat r hr⟩
  have hodd_cls : ∀ {q r m s : ℕ}, r ∈ R → q.Prime → q ≠ 2 → q ≠ 257 → r + 1 = q * m →
      s.Prime → s ≠ 2 → s ∣ m →
      (s ∈ ({31, 223, 257, 607, 4111} : Finset ℕ) ∧ s ≠ q) ∨ 4841 ≤ s := by
    intro q r m s hrR hq hq2 hq257 hqm hs hs2 hsm
    rcases prime_factor_of_quotient hn0 rfl hΩdvd hnsq hR_eq hmin4841 hrR hq hq2 hq257 hqm
        hs hs2 hsm with rfl | ⟨hsD, hsq, hsr⟩ | h4841
    · exact Or.inl ⟨by simp, hq257.symm⟩
    · simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hsD
      rcases hsD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hsr (hsat r hrR 3 (by simp))
      · exact absurd hsr (hsat r hrR 5 (by simp))
      · exact absurd hsr (hsat r hrR 7 (by simp))
      · exact absurd hsr (hsat r hrR 19 (by simp))
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
    · exact Or.inr h4841
  have hs31 : ∃ r ∈ R, 31 ∣ r + 1 ∧ 37633 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 31) (by norm_num) (by norm_num) h31
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_31_bound hr_pr hr2 (hmin4841 r hrR) hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, hs_ne⟩ | h4841
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hs_ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by norm_num))
      · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inr (Or.inr (Nat.le_trans (by norm_num) h4841))
  have hs223 : ∃ r ∈ R, 223 ∣ r + 1 ∧ 229243 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 223) (by norm_num) (by norm_num) h223
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hrR)).1
    have hno31sq : ¬31 ^ 2 ∣ r + 1 := fun hsq =>
      hnsq 31 (by norm_num) (by norm_num) (by norm_num)
        (dvd_trans hsq (Finset.dvd_prod_of_mem (fun p => p + 1) hrΩ))
    refine ⟨r, hrR, ⟨c, hc⟩,
      succ_223_bound hr_pr hr2 (hmin4841 r hrR) hno31sq hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, hs_ne⟩ | h4841
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hs_ne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by norm_num))
      · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inr (Or.inr (Nat.le_trans (by norm_num) h4841))
  have hs607 : ∃ r ∈ R, 607 ∣ r + 1 ∧ 19423 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 607) (by norm_num) (by norm_num) h607
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_607_bound hr_pr hr2 (hmin4841 r hrR) hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h4841
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h4841
  have hs4111 : ∃ r ∈ R, 4111 ∣ r + 1 ∧ (r = 8221 ∨ 32887 ≤ r) := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 4111) (by norm_num) (by norm_num) h4111
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_4111_bound hr_pr hr2 hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h4841
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h4841
  have hexcl : ¬(8191 ∣ n ∧ 8221 ∣ n) := by
    rintro ⟨h8191, h8221⟩
    have hm8191 : 8191 ∈ R := by
      simp only [R, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨by norm_num, h8191, hn0⟩, by norm_num⟩
    have hm8221 : 8221 ∈ R := by
      simp only [R, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨by norm_num, h8221, hn0⟩, by norm_num⟩
    have hsub : ({8191, 8221} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm8191
      · rw [Finset.mem_singleton.mp hx]; exact hm8221
    have hlt := abundancy_subset_lt (by norm_num) hbal hsub
    have hne : (8191 : ℕ) ∉ ({8221} : Finset ℕ) := by simp
    rw [Finset.prod_insert hne, Finset.prod_singleton,
      Finset.prod_insert hne, Finset.prod_singleton] at hlt
    norm_num at hlt
  exact ⟨hbal, hv2, hmin_sat, hs31, hs223, hs607, hs4111, hexcl⟩

private lemma branch_B_facts {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 1024 = 0)
    (hm : padicValNat 2 n % 16 = 8)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬13 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n)
    (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (h4111 : 4111 ∣ n) :
    let e := n.factorization 257
    let a := padicValNat 2 n
    let R := n.primeFactors.filter fun r =>
      r ∉ ({2, 3, 5, 7, 19, 31, 223, 257, 991, 1783, 4111} : Finset ℕ)
    2 ^ 30 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      138014931877 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) ∧
    (R.sum fun r => padicValNat 2 (r + 1)) + 30 = a ∧
    (∀ r ∈ R, 3529 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 31, 223} : Finset ℕ), ¬s ∣ r + 1) ∧
    (∃ r ∈ R, 19 ∣ r + 1 ∧ 19531 ≤ r) ∧
    (∃ r ∈ R, 991 ∣ r + 1 ∧ 7927 ≤ r) ∧
    (∃ r ∈ R, 1783 ∣ r + 1 ∧ 14263 ≤ r) ∧
    (∃ r ∈ R, 4111 ∣ r + 1 ∧ (r = 8221 ∨ 32887 ≤ r)) ∧
    ¬(7927 ∣ n ∧ 8221 ∣ n ∧ 14263 ∣ n) := by
  intro e a R
  obtain ⟨hn0, he_even, ha_even, hprod2n, hbalΩ, hv2Ω, hnsq⟩ :=
    sole_257_balance hn hS he hm
  let Ω := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 257
  let D₀ : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 4111}
  obtain ⟨hD0_succ, hD0_id, hD0_v2⟩ := d0_B_eval
  have hΩdvd : Ω.prod (fun p => p + 1) ∣ 2 * n :=
    ⟨(2 ^ a + 1) * (257 ^ e + 1), by rw [← hprod2n]; ring⟩
  have hmemΩ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p ∈ Ω := by
    intro p hp hp2 hp257 hpn
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpn, hn0⟩, hp2, hp257⟩
  have hD0_sub : D₀ ⊆ Ω := by
    intro p hp
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmemΩ 3 (by norm_num) (by norm_num) (by norm_num) h3
    · exact hmemΩ 5 (by norm_num) (by norm_num) (by norm_num) h5
    · exact hmemΩ 7 (by norm_num) (by norm_num) (by norm_num) h7
    · exact hmemΩ 19 (by norm_num) (by norm_num) (by norm_num) h19
    · exact hmemΩ 31 (by norm_num) (by norm_num) (by norm_num) h31
    · exact hmemΩ 223 (by norm_num) (by norm_num) (by norm_num) h223
    · exact hmemΩ 991 (by norm_num) (by norm_num) (by norm_num) h991
    · exact hmemΩ 1783 (by norm_num) (by norm_num) (by norm_num) h1783
    · exact hmemΩ 4111 (by norm_num) (by norm_num) (by norm_num) h4111
  have hR_eq : R = Ω \ D₀ := by
    ext r
    simp only [R, Ω, D₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hr, n2, n3, n5, n7, n19, n31, n223, n257, n991, n1783, n4111⟩
      exact ⟨⟨hr, n2, n257⟩, n3, n5, n7, n19, n31, n223, n991, n1783, n4111⟩
    · rintro ⟨⟨hr, n2, n257⟩, n3, n5, n7, n19, n31, n223, n991, n1783, n4111⟩
      exact ⟨hr, n2, n3, n5, n7, n19, n31, n223, n257, n991, n1783, n4111⟩
  have hsplit_succ : R.prod (fun r => r + 1) * D₀.prod (fun p => p + 1) =
      Ω.prod (fun p => p + 1) := by
    rw [hR_eq]; exact Finset.prod_sdiff hD0_sub
  have hsplit_id : R.prod (fun r => r) * D₀.prod (fun p => p) = Ω.prod (fun p => p) := by
    rw [hR_eq]; exact Finset.prod_sdiff hD0_sub
  have hbal : 2 ^ 30 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      138014931877 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) := by
    have hmul : (3 * 5 * 7 * 31 * 223) *
        (2 ^ 30 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1)) =
        (3 * 5 * 7 * 31 * 223) *
        (138014931877 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r)) := by
      calc
        (3 * 5 * 7 * 31 * 223) *
            (2 ^ 30 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1)) =
            (2 ^ a + 1) * (257 ^ e + 1) *
            (R.prod (fun r => r + 1) * ((3 * 5 * 7 * 31 * 223) * (2 ^ 30 * 257))) := by ring
        _ = (2 ^ a + 1) * (257 ^ e + 1) * Ω.prod (fun p => p + 1) := by
          rw [← hD0_succ, hsplit_succ]
        _ = 2 ^ (a + 1) * 257 ^ e * Ω.prod (fun p => p) := hbalΩ
        _ = 2 ^ (a + 1) * 257 ^ e *
            (R.prod (fun r => r) * ((3 * 5 * 7 * 31 * 223) * 138014931877)) := by
          rw [← hsplit_id, hD0_id]
        _ = (3 * 5 * 7 * 31 * 223) *
            (138014931877 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r)) := by ring
    exact cancel_mul_left hmul (by norm_num)
  have hv2 : (R.sum fun r => padicValNat 2 (r + 1)) + 30 = a := by
    have hsplit_v2 : (R.sum fun r => padicValNat 2 (r + 1)) +
        (D₀.sum fun p => padicValNat 2 (p + 1)) = Ω.sum fun p => padicValNat 2 (p + 1) := by
      rw [hR_eq]; exact Finset.sum_sdiff hD0_sub
    rw [← hD0_v2, hsplit_v2]
    exact hv2Ω
  have hR_pr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 := by
    intro r hr
    have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hr)).1
    rcases Finset.mem_filter.mp hrΩ with ⟨hr_pf, hr2, hr257⟩
    exact ⟨(Nat.mem_primeFactors.mp hr_pf).1, hr2, hr257⟩
  have hmin3529 : ∀ r ∈ R, 3529 ≤ r := by
    intro r hr
    have hsub : ({r} : Finset ℕ) ⊆ R := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact hr
    have hlt := abundancy_subset_lt (by norm_num) hbal hsub
    simp only [Finset.prod_singleton] at hlt
    exact lb_of_abundancy_one (by norm_num) (by norm_num) hlt
  have hsat : ∀ r ∈ R, ∀ s ∈ ({3, 5, 7, 13, 31, 223} : Finset ℕ), ¬s ∣ r + 1 := by
    intro r hr s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact saturated_not_dvd 5 (hnsq 3 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨2, by norm_num⟩ hr
    · exact saturated_not_dvd 19 (hnsq 5 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨4, by norm_num⟩ hr
    · exact saturated_not_dvd 223 (hnsq 7 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨32, by norm_num⟩ hr
    · intro h13r
      have hrΩ : r ∈ Ω := (Finset.mem_sdiff.mp (hR_eq ▸ hr)).1
      have h13_2n : 13 ∣ 2 * n :=
        dvd_trans h13r (dvd_trans (Finset.dvd_prod_of_mem (fun p => p + 1) hrΩ) hΩdvd)
      exact h13 (((by norm_num : Nat.Prime 13).dvd_mul.mp h13_2n).resolve_left
        fun h => by have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    · exact saturated_not_dvd 991 (hnsq 31 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨32, by norm_num⟩ hr
    · exact saturated_not_dvd 1783 (hnsq 223 (by norm_num) (by norm_num) (by norm_num))
        (by simp [D₀]) hD0_sub hR_eq ⟨8, by norm_num⟩ hr
  have hmin_sat : ∀ r ∈ R, 3529 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 31, 223} : Finset ℕ), ¬s ∣ r + 1 :=
    fun r hr => ⟨hmin3529 r hr, hsat r hr⟩
  have hodd_cls : ∀ {q r m s : ℕ}, r ∈ R → q.Prime → q ≠ 2 → q ≠ 257 → r + 1 = q * m →
      s.Prime → s ≠ 2 → s ∣ m →
      (s ∈ ({19, 257, 991, 1783, 4111} : Finset ℕ) ∧ s ≠ q) ∨ 3529 ≤ s := by
    intro q r m s hrR hq hq2 hq257 hqm hs hs2 hsm
    rcases prime_factor_of_quotient hn0 rfl hΩdvd hnsq hR_eq hmin3529 hrR hq hq2 hq257 hqm
        hs hs2 hsm with rfl | ⟨hsD, hsq, hsr⟩ | h3529
    · exact Or.inl ⟨by simp, hq257.symm⟩
    · simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hsD
      rcases hsD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hsr (hsat r hrR 3 (by simp))
      · exact absurd hsr (hsat r hrR 5 (by simp))
      · exact absurd hsr (hsat r hrR 7 (by simp))
      · exact Or.inl ⟨by simp, hsq⟩
      · exact absurd hsr (hsat r hrR 31 (by simp))
      · exact absurd hsr (hsat r hrR 223 (by simp))
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
      · exact Or.inl ⟨by simp, hsq⟩
    · exact Or.inr h3529
  have hs19 : ∃ r ∈ R, 19 ∣ r + 1 ∧ 19531 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 19) (by norm_num) (by norm_num) h19
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_19_bound hr_pr hr2 (hmin3529 r hrR) hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, hs_ne⟩ | h3529
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hs_ne
      · exact Or.inl rfl
      · exact Or.inr (by norm_num)
      · exact Or.inr (by norm_num)
      · exact Or.inr (by norm_num)
    · exact Or.inr (Nat.le_trans (by norm_num) h3529)
  have hs991 : ∃ r ∈ R, 991 ∣ r + 1 ∧ 7927 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 991) (by norm_num) (by norm_num) h991
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_991_bound hr_pr hr2 (hmin3529 r hrR) hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h3529
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h3529
  have hs1783 : ∃ r ∈ R, 1783 ∣ r + 1 ∧ 14263 ≤ r := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 1783) (by norm_num) (by norm_num) h1783
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_1783_bound hr_pr hr2 hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h3529
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h3529
  have hs4111 : ∃ r ∈ R, 4111 ∣ r + 1 ∧ (r = 8221 ∨ 32887 ≤ r) := by
    obtain ⟨r, hrR, c, hc⟩ := exists_outside_succ (q := 4111) (by norm_num) (by norm_num) h4111
      ha_even he_even hprod2n hsplit_succ
      (fun h => by rw [hD0_succ] at h; have := Nat.mod_eq_zero_of_dvd h; norm_num at this)
    obtain ⟨hr_pr, hr2, _⟩ := hR_pr r hrR
    refine ⟨r, hrR, ⟨c, hc⟩, succ_4111_bound hr_pr hr2 hc fun s hs hs2 hsc => ?_⟩
    rcases hodd_cls hrR (by norm_num) (by norm_num) (by norm_num) hc hs hs2 hsc with
      ⟨hs_mem, _⟩ | h3529
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact Nat.le_trans (by norm_num) h3529
  have hexcl : ¬(7927 ∣ n ∧ 8221 ∣ n ∧ 14263 ∣ n) := by
    rintro ⟨_, _, h14263⟩
    have h17n : 17 ∣ n := dvd_trans ⟨839, by norm_num⟩ h14263
    have hm17 : 17 ∈ R := by
      simp only [R, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨by norm_num, h17n, hn0⟩, by norm_num⟩
    have hge : 3529 ≤ 17 := hmin3529 17 hm17
    norm_num at hge
  exact ⟨hbal, hv2, hmin_sat, hs19, hs991, hs1783, hs4111, hexcl⟩

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R3

/-- Uniform 2-adic exponent bound on the strengthened (607, 3967) sole-257 family (A1). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    let e := n.factorization 257
    let a := padicValNat 2 n
    let R := n.primeFactors.filter fun r =>
      r ∉ ({2, 3, 5, 7, 19, 31, 223, 257, 607, 3967} : Finset ℕ)
    e % 1024 = 0 → a % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    607 ∣ n → 3967 ∣ n →
    2 ^ 30 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      536977087 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) →
    (R.sum fun r => padicValNat 2 (r + 1)) + 30 = a →
    (∀ r ∈ R, 5057 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 19, 31} : Finset ℕ), ¬s ∣ r + 1) →
    (∃ r ∈ R, 223 ∣ r + 1 ∧ 229243 ≤ r) →
    (∃ r ∈ R, 607 ∣ r + 1 ∧ 19423 ≤ r) →
    (∃ r ∈ R, 3967 ∣ r + 1 ∧ (r = 7933 ∨ 126943 ≤ r)) →
    ¬(7933 ∣ n ∧ 8191 ∣ n) →
    a ≤ A

/-- Uniform 2-adic exponent bound on the strengthened (607, 4111) sole-257 family (A2). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    let e := n.factorization 257
    let a := padicValNat 2 n
    let R := n.primeFactors.filter fun r =>
      r ∉ ({2, 3, 5, 7, 19, 31, 223, 257, 607, 4111} : Finset ℕ)
    e % 1024 = 0 → a % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    607 ∣ n → 4111 ∣ n →
    2 ^ 27 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      17250541201 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) →
    (R.sum fun r => padicValNat 2 (r + 1)) + 27 = a →
    (∀ r ∈ R, 4841 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 19} : Finset ℕ), ¬s ∣ r + 1) →
    (∃ r ∈ R, 31 ∣ r + 1 ∧ 37633 ≤ r) →
    (∃ r ∈ R, 223 ∣ r + 1 ∧ 229243 ≤ r) →
    (∃ r ∈ R, 607 ∣ r + 1 ∧ 19423 ≤ r) →
    (∃ r ∈ R, 4111 ∣ r + 1 ∧ (r = 8221 ∨ 32887 ≤ r)) →
    ¬(8191 ∣ n ∧ 8221 ∣ n) →
    a ≤ A

/-- Uniform 2-adic exponent bound on the strengthened (991, 1783, 4111) sole-257 family (B). -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    let e := n.factorization 257
    let a := padicValNat 2 n
    let R := n.primeFactors.filter fun r =>
      r ∉ ({2, 3, 5, 7, 19, 31, 223, 257, 991, 1783, 4111} : Finset ℕ)
    e % 1024 = 0 → a % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    991 ∣ n → 1783 ∣ n → 4111 ∣ n →
    2 ^ 30 * 257 * (2 ^ a + 1) * (257 ^ e + 1) * R.prod (fun r => r + 1) =
      138014931877 * 2 ^ (a + 1) * 257 ^ e * R.prod (fun r => r) →
    (R.sum fun r => padicValNat 2 (r + 1)) + 30 = a →
    (∀ r ∈ R, 3529 ≤ r ∧ ∀ s ∈ ({3, 5, 7, 13, 31, 223} : Finset ℕ), ¬s ∣ r + 1) →
    (∃ r ∈ R, 19 ∣ r + 1 ∧ 19531 ≤ r) →
    (∃ r ∈ R, 991 ∣ r + 1 ∧ 7927 ≤ r) →
    (∃ r ∈ R, 1783 ∣ r + 1 ∧ 14263 ≤ r) →
    (∃ r ∈ R, 4111 ∣ r + 1 ∧ (r = 8221 ∨ 32887 ≤ r)) →
    ¬(7927 ∣ n ∧ 8221 ∣ n ∧ 14263 ∣ n) →
    a ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 hcases
  rcases hcases with ⟨h607, h3967 | h4111⟩ | ⟨h991, h1783, h4111⟩
  · obtain ⟨hbal, hv2, hmin, hs223, hs607, hs3967, hexcl⟩ :=
      branch_A1_facts hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h607 h3967
    exact (hA₁ n hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h607 h3967
      hbal hv2 hmin hs223 hs607 hs3967 hexcl).trans (le_max_left _ _)
  · obtain ⟨hbal, hv2, hmin, hs31, hs223, hs607, hs4111, hexcl⟩ :=
      branch_A2_facts hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h607 h4111
    exact (hA₂ n hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h607 h4111
      hbal hv2 hmin hs31 hs223 hs607 hs4111 hexcl).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨hbal, hv2, hmin, hs19, hs991, hs1783, hs4111, hexcl⟩ :=
      branch_B_facts hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h991 h1783 h4111
    exact (hA₃ n hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h991 h1783 h4111
      hbal hv2 hmin hs19 hs991 hs1783 hs4111 hexcl).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R3
