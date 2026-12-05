import OMAStatements.S_oeis_a037057

/-!
# Disproof of OEIS A037057 Conjecture

M. F. Hasler conjectured (OEIS A037057) that for every `n > 1`, the smallest prime
containing exactly `n` base-10 digits `2` has the form
`⌊10^(n+1) / 9⌋ * 20 + b - (2 - c) * 10^k` with `1 ≤ b ≤ 9`, `1 ≤ k ≤ n + 1`, and `c ∈ {0, 1}`.

We refute this conjecture at `n = 1792`:
1. We certify via Pocklington's criterion (base `3`, `F = 10^1794`) that
   `p₀ = (50 * 10^1792 + ⌊10^1792 / 9⌋ * 2) * 10^1794 + 1`
   is prime and has digit count `1792` of digit `2`, establishing the existence of
   the least such prime `p` (`IsLeastPrimeWithDigits 2 1792 p`).
2. We show that all `18 * 1793 = 32274` candidate numbers of Hasler's form at `n = 1792`
   are composite: `10 * 1793` by divisibility by `2`, `3`, or `5`; `6395` by explicit
   proper divisors; and `777` by base-2 Fermat compositeness witnesses.
-/

private def powNatAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, a, e, acc =>
    if e = 0 then acc
    else powNatAux fuel (a * a) (e / 2) (if e % 2 = 1 then acc * a else acc)

private def powNat (a e : ℕ) : ℕ :=
  powNatAux (e.log2 + 1) a e 1

private lemma powNatAux_eq : ∀ fuel a e acc, e < 2 ^ fuel → powNatAux fuel a e acc = acc * a ^ e
  | 0, a, e, acc, he => by
    have : e = 0 := by omega
    subst this; simp [powNatAux]
  | fuel + 1, a, e, acc, he => by
    unfold powNatAux
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powNatAux_eq fuel (a * a) (e / 2) (acc * a) hlt]
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq]
      rw [pow_add, pow_one, pow_mul, sq]; ring
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powNatAux_eq fuel (a * a) (e / 2) acc hlt]
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq]
      rw [pow_mul, sq]

private lemma powNat_eq (a e : ℕ) : powNat a e = a ^ e := by
  unfold powNat
  have he : e < 2 ^ (e.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
  rw [powNatAux_eq _ a e 1 he, one_mul]

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel ((b * b) % m) (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else powModAux m (e.log2 + 1) (a % m) e 1

private lemma powModAux_eq (m : ℕ) (hm : m ≠ 0) :
    ∀ fuel b e acc, e < 2 ^ fuel → acc < m →
      powModAux m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he, hacc => by
    have : e = 0 := by omega
    subst this; simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, b, e, acc, he, hacc => by
    unfold powModAux
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    split_ifs with h0 h1
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powModAux_eq m hm fuel _ _ _ hlt (Nat.mod_lt _ hmpos)]
      have heq : e = 2 * (e / 2) + 1 := by omega
      have hmod : (acc * b % m) * (b * b % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
        have h1' : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
        have h2' : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
        refine (h1'.mul h2').trans ?_
        conv_rhs => rw [heq, pow_add, pow_one, pow_mul, sq]
        rw [mul_assoc, mul_comm b ((b * b) ^ (e / 2)), ← mul_assoc]
      exact hmod
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powModAux_eq m hm fuel _ _ _ hlt hacc]
      have heq : e = 2 * (e / 2) := by omega
      have hmod : acc * (b * b % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
        have h2' : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
        refine (Nat.ModEq.refl acc |>.mul h2').trans ?_
        conv_rhs => rw [heq, pow_mul, sq]
      exact hmod

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) : powMod a e m = a ^ e % m := by
  unfold powMod
  have hm0 : m ≠ 0 := by omega
  rw [if_neg hm0]
  have he : e < 2 ^ (e.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
  rw [powModAux_eq m hm0 _ _ _ _ he hm, one_mul]
  exact (Nat.mod_modEq a m).pow e

private def step8 (m r b : ℕ) : ℕ :=
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  (r <<< b) % m

private lemma step8_lt (m r b : ℕ) (hm : 0 < m) : step8 m r b < m := by
  unfold step8; exact Nat.mod_lt _ hm

private lemma step8_modEq (m r x b : ℕ) (h : r ≡ x [MOD m]) :
    step8 m r b ≡ x ^ 256 * 2 ^ b [MOD m] := by
  unfold step8
  have sq_mod : ∀ a u : ℕ, a ≡ u [MOD m] → (a * a) % m ≡ u ^ 2 [MOD m] := fun a u hu => by
    have : (a * a) % m ≡ a * a [MOD m] := Nat.mod_modEq _ _
    exact this.trans (by simpa [sq] using hu.mul hu)
  have h1 := sq_mod _ _ h
  have h2 := sq_mod _ _ h1
  have h3 := sq_mod _ _ h2
  have h4 := sq_mod _ _ h3
  have h5 := sq_mod _ _ h4
  have h6 := sq_mod _ _ h5
  have h7 := sq_mod _ _ h6
  have h8 := sq_mod _ _ h7
  have hpow : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 256 := by ring
  rw [hpow] at h8
  change (_ <<< b) % m ≡ x ^ 256 * 2 ^ b [MOD m]
  rw [Nat.shiftLeft_eq]
  exact (Nat.mod_modEq _ _).trans (h8.mul_right (2 ^ b))

private def pow2Mod8 (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e < 256 then (1 <<< e) % m
    else step8 m (pow2Mod8 m fuel (e >>> 8)) (e &&& 255)

private lemma pow2Mod8_eq (m : ℕ) (hm : 1 < m) :
    ∀ fuel e, e < 256 ^ fuel → pow2Mod8 m fuel e = 2 ^ e % m
  | 0, e, he => by
    have : e = 0 := by simp at he; omega
    subst this; simp [pow2Mod8]
  | fuel + 1, e, he => by
    unfold pow2Mod8
    split_ifs with hlt
    · simp [Nat.shiftLeft_eq]
    · have hdiv : e >>> 8 < 256 ^ fuel := by
        rw [Nat.shiftRight_eq_div_pow]
        have : 256 ^ (fuel + 1) = 256 * 256 ^ fuel := by ring
        omega
      have ih : pow2Mod8 m fuel (e >>> 8) ≡ 2 ^ (e >>> 8) [MOD m] := by
        rw [pow2Mod8_eq m hm fuel (e >>> 8) hdiv]
        exact Nat.mod_modEq _ m
      have hmod := step8_modEq m _ (2 ^ (e >>> 8)) (e &&& 255) ih
      have heq : (2 ^ (e >>> 8)) ^ 256 * 2 ^ (e &&& 255) = 2 ^ e := by
        rw [← pow_mul, ← pow_add, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod e 8]
        congr 1
        norm_num
        omega
      rw [heq] at hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (step8_lt m _ _ (by omega))] at hmod
      exact hmod

private def pow3Small (b : ℕ) : ℕ :=
  match b with
  | 0 => 1 | 1 => 3 | 2 => 9 | 3 => 27 | 4 => 81 | 5 => 243 | 6 => 729 | 7 => 2187
  | 8 => 6561 | 9 => 19683 | 10 => 59049 | 11 => 177147 | 12 => 531441 | 13 => 1594323
  | 14 => 4782969 | _ => 14348907

private lemma pow3Small_eq : ∀ b, b < 16 → pow3Small b = 3 ^ b := by
  decide

private def step3_4 (m r b : ℕ) : ℕ :=
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  let r := (r * r) % m
  (r * pow3Small b) % m

private lemma step3_4_lt (m r b : ℕ) (hm : 0 < m) : step3_4 m r b < m := by
  unfold step3_4; exact Nat.mod_lt _ hm

private lemma step3_4_modEq (m r x b : ℕ) (hb : b < 16) (h : r ≡ x [MOD m]) :
    step3_4 m r b ≡ x ^ 16 * 3 ^ b [MOD m] := by
  unfold step3_4
  have sq_mod : ∀ a u : ℕ, a ≡ u [MOD m] → (a * a) % m ≡ u ^ 2 [MOD m] := fun a u hu => by
    have : (a * a) % m ≡ a * a [MOD m] := Nat.mod_modEq _ _
    exact this.trans (by simpa [sq] using hu.mul hu)
  have h1 := sq_mod _ _ h
  have h2 := sq_mod _ _ h1
  have h3 := sq_mod _ _ h2
  have h4 := sq_mod _ _ h3
  have hpow : (((x ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 16 := by ring
  rw [hpow] at h4
  rw [pow3Small_eq b hb]
  change (_ * _) % m ≡ x ^ 16 * 3 ^ b [MOD m]
  exact (Nat.mod_modEq _ _).trans (h4.mul_right (3 ^ b))

private def pow3Mod4 (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e < 16 then pow3Small e % m
    else step3_4 m (pow3Mod4 m fuel (e >>> 4)) (e &&& 15)

private lemma pow3Mod4_eq (m : ℕ) (hm : 1 < m) :
    ∀ fuel e, e < 16 ^ fuel → pow3Mod4 m fuel e = 3 ^ e % m
  | 0, e, he => by
    have : e = 0 := by simp at he; omega
    subst this; simp [pow3Mod4]
  | fuel + 1, e, he => by
    unfold pow3Mod4
    split_ifs with hlt
    · rw [pow3Small_eq e hlt]
    · have hdiv : e >>> 4 < 16 ^ fuel := by
        rw [Nat.shiftRight_eq_div_pow]
        have : 16 ^ (fuel + 1) = 16 * 16 ^ fuel := by ring
        omega
      have ih : pow3Mod4 m fuel (e >>> 4) ≡ 3 ^ (e >>> 4) [MOD m] := by
        rw [pow3Mod4_eq m hm fuel (e >>> 4) hdiv]
        exact Nat.mod_modEq _ m
      have hb : e &&& 15 < 16 := by
        rw [Nat.and_two_pow_sub_one_eq_mod e 4]
        norm_num
        exact Nat.mod_lt e (by decide)
      have hmod := step3_4_modEq m _ (3 ^ (e >>> 4)) (e &&& 15) hb ih
      have heq : (3 ^ (e >>> 4)) ^ 16 * 3 ^ (e &&& 15) = 3 ^ e := by
        rw [← pow_mul, ← pow_add, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod e 4]
        congr 1
        norm_num
        omega
      rw [heq] at hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (step3_4_lt m _ _ (by omega))] at hmod
      exact hmod

private lemma pocklington_ten (p A M g : ℕ)
    (hp1 : 1 < p)
    (hp_sub : p - 1 = A * 10 ^ M)
    (hF2 : p < (10 ^ M) ^ 2)
    (hM : 0 < M)
    (hfermat : g ^ (p - 1) % p = 1)
    (hg2 : Nat.Coprime (g ^ ((p - 1) / 2) % p - 1) p ∧ 1 ≤ g ^ ((p - 1) / 2) % p)
    (hg5 : Nat.Coprime (g ^ ((p - 1) / 5) % p - 1) p ∧ 1 ≤ g ^ ((p - 1) / 5) % p) :
    Nat.Prime p := by
  by_contra hnp
  set q := p.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hqsq : q * q ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have : Fact q.Prime := ⟨hq⟩
  have hcast : ((g : ZMod q)) ^ (p - 1) = 1 := by
    have h1 : g ^ (p - 1) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, hfermat, Nat.mod_eq_of_lt hp1]
    have h2 : g ^ (p - 1) ≡ 1 [MOD q] := h1.of_dvd hqp
    have h3 : ((g ^ (p - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    simpa using h3
  have hgq_ne : (g : ZMod q) ≠ 0 := by
    intro h0
    have hpos : p - 1 ≠ 0 := by omega
    rw [h0, zero_pow hpos] at hcast
    exact zero_ne_one hcast
  have hord_dvd_p : orderOf (g : ZMod q) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hcast
  have hord_dvd_q : orderOf (g : ZMod q) ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hgq_ne)
  have hr_dvd : ∀ r ∈ ({2, 5} : Finset ℕ),
      Nat.Coprime (g ^ ((p - 1) / r) % p - 1) p ∧ 1 ≤ g ^ ((p - 1) / r) % p →
      r ^ M ∣ orderOf (g : ZMod q) := by
    intro r hr hcop
    have hrp : Nat.Prime r := by fin_cases hr <;> decide
    have hrM : r ^ M ∣ p - 1 := by
      rw [hp_sub]
      apply dvd_mul_of_dvd_right
      have : r ∣ 10 := by fin_cases hr <;> decide
      exact pow_dvd_pow_of_dvd this M
    have hnotdvd : ¬ orderOf (g : ZMod q) ∣ (p - 1) / r := by
      intro hd
      have heq1 : ((g : ZMod q)) ^ ((p - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      have hmodq : g ^ ((p - 1) / r) ≡ 1 [MOD q] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa using heq1
      have hmodq2 : g ^ ((p - 1) / r) % p ≡ 1 [MOD q] :=
        ((Nat.mod_modEq _ p).of_dvd hqp).trans hmodq
      have hqdvd : q ∣ g ^ ((p - 1) / r) % p - 1 :=
        (Nat.modEq_iff_dvd' hcop.2).mp hmodq2.symm
      have hq1 : q ∣ 1 := by
        rw [← hcop.1.gcd_eq_one]
        exact Nat.dvd_gcd hqdvd hqp
      exact hq.not_dvd_one hq1
    have hpm1_ne : p - 1 ≠ 0 := by omega
    have hord_ne : orderOf (g : ZMod q) ≠ 0 :=
      ne_of_gt (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.pos_of_ne_zero hpm1_ne, hcast⟩))
    have hle : M ≤ (p - 1).factorization r := (hrp.pow_dvd_iff_le_factorization hpm1_ne).mp hrM
    have hfac_le : (p - 1).factorization r ≤ (orderOf (g : ZMod q)).factorization r := by
      by_contra hlt
      push Not at hlt
      apply hnotdvd
      have hr1 : r ∣ p - 1 := dvd_trans (dvd_pow_self r (by omega)) hrM
      have hdiv_ne : (p - 1) / r ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hpm1_ne) hr1) hrp.pos
        omega
      rw [← Nat.factorization_le_iff_dvd hord_ne hdiv_ne]
      intro l
      rw [Nat.factorization_div hr1]
      simp only [Finsupp.tsub_apply]
      by_cases hlr : l = r
      · subst hlr; rw [hrp.factorization_self]; omega
      · have hle_all := (Nat.factorization_le_iff_dvd hord_ne hpm1_ne).mpr hord_dvd_p l
        have hr_zero : r.factorization l = 0 := by
          rw [Nat.Prime.factorization hrp, Finsupp.single_apply, if_neg (Ne.symm hlr)]
        omega
    exact (hrp.pow_dvd_iff_le_factorization hord_ne).mpr (le_trans hle hfac_le)
  have h2M : 2 ^ M ∣ orderOf (g : ZMod q) := hr_dvd 2 (by simp) hg2
  have h5M : 5 ^ M ∣ orderOf (g : ZMod q) := hr_dvd 5 (by simp) hg5
  have h10M : 10 ^ M ∣ orderOf (g : ZMod q) := by
    have : 10 ^ M = 2 ^ M * 5 ^ M := by norm_num [← mul_pow]
    rw [this]
    exact (Nat.Coprime.pow M M (by decide)).mul_dvd_of_dvd_of_dvd h2M h5M
  have h10M_q : 10 ^ M ∣ q - 1 := dvd_trans h10M hord_dvd_q
  have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
  have h10M_lt : 10 ^ M < q := by
    have := Nat.le_of_dvd hq_sub_pos h10M_q
    omega
  have hsq_lt : (10 ^ M) ^ 2 < q * q := by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt h10M_lt h10M_lt
  omega

private lemma nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  have hmod : 10 ^ n ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow n
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow n 10 (by omega))).mp hmod.symm

private lemma ten_pow_div9_mul9 (n : ℕ) : (10 ^ n / 9) * 9 = 10 ^ n - 1 := by
  have h9 := nine_dvd_ten_pow_sub_one n
  have h10 : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
  omega

private lemma ten_pow_div9_mod3 (n : ℕ) : (10 ^ n / 9) % 3 = n % 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hdiv : 10 ^ (n + 1) / 9 = (10 ^ n / 9) * 10 + 1 := by
      have := ten_pow_div9_mul9 n
      have h10 : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
      omega
    rw [hdiv]
    omega

private lemma digits_ten_rep2 (a : ℕ) : ∀ n : ℕ,
    Nat.digits 10 (a * 10 ^ n + (10 ^ n / 9) * 2) = List.replicate n 2 ++ Nat.digits 10 a
  | 0 => by simp
  | n + 1 => by
    have hdiv : 10 ^ (n + 1) / 9 = (10 ^ n / 9) * 10 + 1 := by
      have := ten_pow_div9_mul9 n
      have h10 : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
      omega
    have hval : a * 10 ^ (n + 1) + (10 ^ (n + 1) / 9) * 2 =
        2 + 10 * (a * 10 ^ n + (10 ^ n / 9) * 2) := by
      rw [hdiv]; ring
    rw [hval, Nat.digits_add 10 (by decide) 2 _ (by decide) (Or.inl (by decide))]
    rw [digits_ten_rep2 a n]
    simp [List.replicate_succ]

private lemma countDigit_p0 (a N M : ℕ) (ha : (Nat.digits 10 a).count 2 = 0) (hN : 0 < N) (hM : 0 < M) :
    (Nat.digits 10 ((a * 10 ^ N + (10 ^ N / 9) * 2) * 10 ^ M + 1)).count 2 = N := by
  set k := a * 10 ^ N + (10 ^ N / 9) * 2
  have hk_pos : 0 < k := by
    have : 10 ^ N ≥ 10 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hN)
    have : 10 ^ N / 9 ≥ 1 := by omega
    omega
  have hzeros : ∀ m : ℕ, Nat.digits 10 (k * 10 ^ m) = List.replicate m 0 ++ Nat.digits 10 k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : k * 10 ^ (m + 1) = 0 + 10 * (k * 10 ^ m) := by ring
      rw [this, Nat.digits_add 10 (by decide) 0 _ (by decide) (Or.inr (by positivity))]
      rw [ih]; simp [List.replicate_succ]
  have hM1 : k * 10 ^ M + 1 = 1 + 10 * (k * 10 ^ (M - 1)) := by
    cases M with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  rw [hM1, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
  rw [hzeros (M - 1)]
  simp only [List.count_cons, beq_iff_eq, List.count_append, List.count_replicate]
  have h12 : ¬ (1 = 2) := by decide
  have h02 : ¬ (0 = 2) := by decide
  simp only [h12, ↓reduceIte, h02, zero_add]
  change (Nat.digits 10 (a * 10 ^ N + 10 ^ N / 9 * 2)).count 2 = N
  rw [digits_ten_rep2 a N]
  simp [List.count_append, ha]

private lemma pow10_lt_pow256 (m k : ℕ) (hm : 0 < m) (h : 10 * m ≤ 8 * k) : 10 ^ (3 * m) < 256 ^ k := by
  have h10_3 : 10 ^ 3 < 2 ^ 10 := by decide
  calc 10 ^ (3 * m) = (10 ^ 3) ^ m := pow_mul 10 3 m
    _ < (2 ^ 10) ^ m := pow_lt_pow_left₀ h10_3 (by positivity) (by omega)
    _ = 2 ^ (10 * m) := by rw [← pow_mul]
    _ ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) h
    _ = 256 ^ k := by rw [pow_mul, show (2 ^ 8 : ℕ) = 256 by decide]

private lemma pow10_lt_pow16 (m k : ℕ) (hm : 0 < m) (h : 10 * m ≤ 4 * k) : 10 ^ (3 * m) < 16 ^ k := by
  have h10_3 : 10 ^ 3 < 2 ^ 10 := by decide
  calc 10 ^ (3 * m) = (10 ^ 3) ^ m := pow_mul 10 3 m
    _ < (2 ^ 10) ^ m := pow_lt_pow_left₀ h10_3 (by positivity) (by omega)
    _ = 2 ^ (10 * m) := by rw [← pow_mul]
    _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) h
    _ = 16 ^ k := by rw [pow_mul, show (2 ^ 4 : ℕ) = 16 by decide]

private def p0Coeff (N : ℕ) : ℕ := 50 * powNat 10 N + (powNat 10 N / 9) * 2

private lemma p0Coeff_eq (N : ℕ) : p0Coeff N = 50 * 10 ^ N + (10 ^ N / 9) * 2 := by
  simp [p0Coeff, powNat_eq]

private def p0Val : ℕ := p0Coeff 1792 * powNat 10 1794 + 1

private lemma p0Val_eq (N M : ℕ) (hN : N = 1792) (hM : M = 1794) :
    p0Val = (50 * 10 ^ N + (10 ^ N / 9) * 2) * 10 ^ M + 1 := by
  unfold p0Val p0Coeff
  rw [powNat_eq, powNat_eq, ← hN, ← hM]

private def checkP0 : Bool :=
  let x := pow3Mod4 p0Val 3000 ((p0Val - 1) / 10)
  let r5 := (x * x) % p0Val
  let r2 := ((((r5 * r5) % p0Val) * x) % p0Val)
  let r1 := (r2 * r2) % p0Val
  r1 == 1 && r2 >= 1 && Nat.gcd (r2 - 1) p0Val == 1 && r5 >= 1 && Nat.gcd (r5 - 1) p0Val == 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma checkP0_ok : checkP0 = true := by decide

private lemma p0_prime_gen (N M m fuel : ℕ) (hN : N = 1792) (hM : M = 1794)
    (hm : 0 < m) (h2M : 2 * M ≤ 3 * m) (hmf : 10 * m ≤ 4 * fuel)
    (hchk : let x := pow3Mod4 p0Val fuel ((p0Val - 1) / 10)
            let r5 := (x * x) % p0Val
            let r2 := ((((r5 * r5) % p0Val) * x) % p0Val)
            let r1 := (r2 * r2) % p0Val
            r1 == 1 && r2 >= 1 && Nat.gcd (r2 - 1) p0Val == 1 && r5 >= 1 && Nat.gcd (r5 - 1) p0Val == 1) :
    Nat.Prime p0Val := by
  have hp0 := p0Val_eq N M hN hM
  set A := 50 * 10 ^ N + (10 ^ N / 9) * 2
  have h10N : 1 ≤ 10 ^ N := Nat.one_le_pow N 10 (by omega)
  have h10M : 1 ≤ 10 ^ M := Nat.one_le_pow M 10 (by omega)
  have hA_pos : 1 ≤ A := by
    have : 50 * 10 ^ N ≥ 50 := by omega
    omega
  have hA_lt : A < 10 ^ M := by
    have hdiv : 10 ^ N / 9 ≤ 10 ^ N := Nat.div_le_self _ _
    have hM_eq : 10 ^ M = 100 * 10 ^ N := by
      have : M = N + 2 := by omega
      rw [this, pow_succ', pow_succ']; ring
    omega
  have hp1 : 1 < p0Val := by
    have : 0 < A * 10 ^ M := Nat.mul_pos (by omega) (by omega)
    omega
  have hsub : p0Val - 1 = A * 10 ^ M := by rw [hp0]; omega
  have hF2 : p0Val < (10 ^ M) ^ 2 := by
    have h1 : A + 1 ≤ 10 ^ M := hA_lt
    have h2 : A * 10 ^ M ≤ (10 ^ M - 1) * 10 ^ M := Nat.mul_le_mul_right (10 ^ M) (by omega)
    have h3 : (10 ^ M - 1) * 10 ^ M + 10 ^ M = (10 ^ M) ^ 2 := by
      rw [Nat.sub_mul, one_mul, sq]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left (10 ^ M) h10M)
    omega
  have hlt16 : (p0Val - 1) / 10 < 16 ^ fuel := by
    have h1 : (p0Val - 1) / 10 < (10 ^ M) ^ 2 := by omega
    have h2 : (10 ^ M) ^ 2 = 10 ^ (2 * M) := by rw [← pow_mul]; ring_nf
    have h3 : 10 ^ (2 * M) ≤ 10 ^ (3 * m) := Nat.pow_le_pow_right (by decide) h2M
    have h4 : 10 ^ (3 * m) < 16 ^ fuel := pow10_lt_pow16 m fuel hm hmf
    omega
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hr1, hr2ge⟩, hg2⟩, hr5ge⟩, hg5⟩
  set x := pow3Mod4 p0Val fuel ((p0Val - 1) / 10)
  have hx : x = 3 ^ ((p0Val - 1) / 10) % p0Val := pow3Mod4_eq p0Val hp1 fuel _ hlt16
  have hdiv10 : 10 ∣ p0Val - 1 := by
    rw [hsub]
    apply dvd_mul_of_dvd_right
    have : M = (M - 1) + 1 := by omega
    rw [this, pow_succ']
    exact dvd_mul_right 10 _
  set q := (p0Val - 1) / 10
  have h10q : p0Val - 1 = 10 * q := by omega
  have hq2 : (p0Val - 1) / 2 = 5 * q := by omega
  have hq5 : (p0Val - 1) / 5 = 2 * q := by omega
  have hmod_x : x ≡ 3 ^ q [MOD p0Val] := by rw [hx]; exact Nat.mod_modEq _ _
  have hr5_mod : (x * x) % p0Val ≡ 3 ^ (2 * q) [MOD p0Val] := by
    refine (Nat.mod_modEq _ _).trans ?_
    simpa [two_mul, pow_add] using hmod_x.mul hmod_x
  have hr2_mod : ((((x * x) % p0Val) * ((x * x) % p0Val) % p0Val) * x) % p0Val ≡ 3 ^ (5 * q) [MOD p0Val] := by
    refine (Nat.mod_modEq _ _).trans ?_
    have hsq : ((x * x) % p0Val) * ((x * x) % p0Val) % p0Val ≡ 3 ^ (2 * q) * 3 ^ (2 * q) [MOD p0Val] :=
      (Nat.mod_modEq _ _).trans (hr5_mod.mul hr5_mod)
    have h5 : 3 ^ (2 * q) * 3 ^ (2 * q) * 3 ^ q = 3 ^ (5 * q) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [← h5]
    exact hsq.mul hmod_x
  have hr1_mod : ((((((x * x) % p0Val) * ((x * x) % p0Val) % p0Val) * x) % p0Val) *
      (((((x * x) % p0Val) * ((x * x) % p0Val) % p0Val) * x) % p0Val)) % p0Val ≡ 3 ^ (10 * q) [MOD p0Val] := by
    refine (Nat.mod_modEq _ _).trans ?_
    have h10 : 3 ^ (5 * q) * 3 ^ (5 * q) = 3 ^ (10 * q) := by rw [← pow_add]; ring_nf
    rw [← h10]
    exact hr2_mod.mul hr2_mod
  have hr5_eq : (x * x) % p0Val = 3 ^ ((p0Val - 1) / 5) % p0Val := by
    rw [hq5, ← Nat.mod_mod (x * x) p0Val]
    exact hr5_mod
  have hr2_eq : ((((x * x) % p0Val) * ((x * x) % p0Val) % p0Val) * x) % p0Val =
      3 ^ ((p0Val - 1) / 2) % p0Val := by
    rw [hq2, ← Nat.mod_mod (((x * x) % p0Val * ((x * x) % p0Val) % p0Val) * x) p0Val]
    exact hr2_mod
  have hfermat : 3 ^ (p0Val - 1) % p0Val = 1 := by
    rw [h10q]
    have heq : ((((((x * x) % p0Val) * ((x * x) % p0Val) % p0Val) * x) % p0Val) *
        (((((x * x) % p0Val) * ((x * x) % p0Val) % p0Val) * x) % p0Val)) % p0Val =
        3 ^ (10 * q) % p0Val := by
      rw [← Nat.mod_mod (_ * _) p0Val]
      exact hr1_mod
    rw [← heq, hr1]
  refine pocklington_ten p0Val A M 3 hp1 hsub hF2 (by omega) hfermat ?_ ?_
  · rw [← hr2_eq]
    exact ⟨Nat.coprime_iff_gcd_eq_one.mpr hg2, hr2ge⟩
  · rw [← hr5_eq]
    exact ⟨Nat.coprime_iff_gcd_eq_one.mpr hg5, hr5ge⟩

private lemma p0_prime : Nat.Prime p0Val :=
  p0_prime_gen 1792 1794 1196 3000 rfl rfl (by decide) (by decide) (by decide) checkP0_ok

private lemma exists_least_prime_1792 :
    ∃ p : ℕ, OMA.S_oeis_a037057.IsLeastPrimeWithDigits 2 1792 p := by
  have hex : ∃ q : ℕ, Nat.Prime q ∧ OMA.S_oeis_a037057.countDigit 2 q = 1792 := by
    refine ⟨p0Val, p0_prime, ?_⟩
    rw [p0Val_eq 1792 1794 rfl rfl]
    exact countDigit_p0 50 1792 1794 (by decide) (by decide) (by decide)
  classical
  refine ⟨Nat.find hex, ?_⟩
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, ?_⟩
  intro q hq hqp hqc
  exact Nat.find_min hex hq ⟨hqp, hqc⟩

private def baseOf (N : ℕ) : ℕ := (powNat 10 (N + 1) / 9) * 20

private lemma baseOf_eq (N : ℕ) : baseOf N = (10 ^ (N + 1) / 9) * 20 := by
  simp [baseOf, powNat_eq]

private def candVal (N b d k : ℕ) : ℕ := baseOf N + b - d * powNat 10 k

private lemma candVal_eq (N b d k : ℕ) : candVal N b d k = (10 ^ (N + 1) / 9) * 20 + b - d * 10 ^ k := by
  simp [candVal, baseOf_eq, powNat_eq]

private lemma candVal_bounds (N b d k : ℕ) (_hb : 1 ≤ b) (hb9 : b ≤ 9) (_hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (_hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) :
    10 ^ N ≤ candVal N b d k ∧
    candVal N b d k < 10 ^ (N + 2) ∧
    d * 10 ^ k + 10 ^ N ≤ (10 ^ (N + 1) / 9) * 20 + b := by
  rw [candVal_eq]
  have h9 := ten_pow_div9_mul9 (N + 1)
  have hpowk : 10 ^ k ≤ 10 ^ (N + 1) := Nat.pow_le_pow_right (by decide) hk2
  have h10_1 : 10 ^ (N + 1) = 10 * 10 ^ N := by rw [pow_succ']
  have h10_2 : 10 ^ (N + 2) = 10 * 10 ^ (N + 1) := by rw [pow_succ']
  have hpowN : 1 ≤ 10 ^ N := Nat.one_le_pow N 10 (by omega)
  have h1 : d * 10 ^ k ≤ 2 * 10 ^ (N + 1) := Nat.mul_le_mul hd2 hpowk
  have h9mul : 9 * ((10 ^ (N + 1) / 9) * 20) = 20 * (10 ^ (N + 1) - 1) := by
    calc 9 * ((10 ^ (N + 1) / 9) * 20) = 20 * ((10 ^ (N + 1) / 9) * 9) := by ring
      _ = 20 * (10 ^ (N + 1) - 1) := by rw [h9]
  have hdiv_lb : d * 10 ^ k + 10 ^ N ≤ (10 ^ (N + 1) / 9) * 20 + b := by omega
  have hupper : (10 ^ (N + 1) / 9) * 20 + b < 10 ^ (N + 2) := by omega
  exact ⟨by omega, by omega, hdiv_lb⟩

private lemma not_prime_of_factor (N b d k w : ℕ) (hN : 30 ≤ N)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1)
    (hw1 : 1 < w) (hw3 : w % 3 ≠ 0) (hw_ub : w < powNat 10 30)
    (hcong : (20 * powMod 10 (N + 1) w + 9 * b) % w = (20 + 9 * d * powMod 10 k w) % w) :
    ¬ Nat.Prime (candVal N b d k) := by
  intro hp
  have hbounds := candVal_bounds N b d k hb1 hb9 hd1 hd2 hk1 hk2
  have hw_lt : w < candVal N b d k := by
    rw [powNat_eq] at hw_ub
    have h10_30 : 10 ^ 30 ≤ 10 ^ N := Nat.pow_le_pow_right (by decide) hN
    omega
  have h9 := ten_pow_div9_mul9 (N + 1)
  have h10_N1 : 1 ≤ 10 ^ (N + 1) := Nat.one_le_pow (N + 1) 10 (by omega)
  have hle : d * 10 ^ k ≤ (10 ^ (N + 1) / 9) * 20 + b := by omega
  have hrel : 9 * candVal N b d k + (20 + 9 * d * 10 ^ k) = 20 * 10 ^ (N + 1) + 9 * b := by
    rw [candVal_eq, Nat.mul_sub_left_distrib, Nat.mul_add]
    have h9m : 9 * ((10 ^ (N + 1) / 9) * 20) = 20 * (10 ^ (N + 1) - 1) := by
      calc 9 * ((10 ^ (N + 1) / 9) * 20) = 20 * ((10 ^ (N + 1) / 9) * 9) := by ring
        _ = 20 * (10 ^ (N + 1) - 1) := by rw [h9]
    have hmul_le : 9 * (d * 10 ^ k) ≤ 9 * ((10 ^ (N + 1) / 9) * 20 + b) := Nat.mul_le_mul_left 9 hle
    have h9d : 9 * (d * 10 ^ k) = 9 * d * 10 ^ k := by ring
    omega
  rw [powMod_eq 10 (N + 1) w hw1, powMod_eq 10 k w hw1] at hcong
  have hmod_lhs : 20 * (10 ^ (N + 1) % w) + 9 * b ≡ 20 * 10 ^ (N + 1) + 9 * b [MOD w] :=
    ((Nat.mod_modEq _ _).mul_left 20).add_right (9 * b)
  have hmod_rhs : 20 + 9 * d * (10 ^ k % w) ≡ 20 + 9 * d * 10 ^ k [MOD w] :=
    (((Nat.mod_modEq _ _).mul_left (9 * d))).add_left 20
  have hmod_eq : 20 * 10 ^ (N + 1) + 9 * b ≡ 20 + 9 * d * 10 ^ k [MOD w] :=
    hmod_lhs.symm.trans (hcong.trans hmod_rhs)
  have hdvd9 : w ∣ 9 * candVal N b d k := by
    have h2 : (20 + 9 * d * 10 ^ k) + 9 * candVal N b d k ≡ (20 + 9 * d * 10 ^ k) + 0 [MOD w] := by
      rw [add_zero, add_comm (20 + 9 * d * 10 ^ k), hrel]
      exact hmod_eq
    have h3 : 9 * candVal N b d k ≡ 0 [MOD w] := Nat.ModEq.add_left_cancel' _ h2
    exact Nat.dvd_of_mod_eq_zero h3
  have hcop9 : Nat.Coprime w 9 := by
    have hcop3 : Nat.Coprime w 3 := by
      have : Nat.Prime 3 := by decide
      exact (this.coprime_iff_not_dvd.mpr (by omega)).symm
    have : (9 : ℕ) = 3 ^ 2 := by decide
    rw [this]
    exact hcop3.pow_right 2
  have hdvd : w ∣ candVal N b d k := hcop9.dvd_of_dvd_mul_left hdvd9
  rcases hp.eq_one_or_self_of_dvd w hdvd with rfl | rfl <;> omega

private lemma not_prime_of_fermat2 (N m fuel b d k : ℕ) (hN : 1 ≤ N)
    (hN2 : N + 2 ≤ 3 * m) (hm : 0 < m) (hmf : 10 * m ≤ 8 * fuel)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1)
    (hfermat : pow2Mod8 (candVal N b d k) fuel (candVal N b d k - 1) ≠ 1) :
    ¬ Nat.Prime (candVal N b d k) := by
  intro hp
  have hbounds := candVal_bounds N b d k hb1 hb9 hd1 hd2 hk1 hk2
  have h10_1 : 10 ≤ 10 ^ N := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hN)
  have hgt1 : 1 < candVal N b d k := by omega
  have hlt256 : candVal N b d k - 1 < 256 ^ fuel := by
    have h1 : 10 ^ (N + 2) ≤ 10 ^ (3 * m) := Nat.pow_le_pow_right (by decide) hN2
    have h2 : 10 ^ (3 * m) < 256 ^ fuel := pow10_lt_pow256 m fuel hm hmf
    omega
  rw [pow2Mod8_eq _ hgt1 fuel _ hlt256] at hfermat
  have : Fact (Nat.Prime (candVal N b d k)) := ⟨hp⟩
  have hne0 : (2 : ZMod (candVal N b d k)) ≠ 0 := by
    intro h0
    have hdvd : candVal N b d k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h0
    have : candVal N b d k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hz : ((2 : ZMod (candVal N b d k))) ^ (candVal N b d k - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hne0
  have hmod : 2 ^ (candVal N b d k - 1) ≡ 1 [MOD candVal N b d k] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hz
  rw [Nat.ModEq, Nat.mod_eq_of_lt hgt1] at hmod
  exact hfermat hmod

private def checkFermatItem (N fuel b d k : ℕ) : Bool :=
  pow2Mod8 (candVal N b d k) fuel (candVal N b d k - 1) != 1

private def checkPairAux (N b d : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | k, w :: ws, fk =>
    if w == 0 then
      match fk with
      | [] => false
      | k' :: fk' => k == k' && checkPairAux N b d (k + 1) ws fk'
    else
      let ok := (1 < w) && (w % 3 != 0) && (w < powNat 10 30) &&
        (((20 * powMod 10 (N + 1) w + 9 * b) % w) == ((20 + 9 * d * powMod 10 k w) % w))
      ok && checkPairAux N b d (k + 1) ws fk

private lemma checkPairAux_sound (N m fuel b d : ℕ) (hN : 30 ≤ N)
    (hN2 : N + 2 ≤ 3 * m) (hm : 0 < m) (hmf : 10 * m ≤ 8 * fuel)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    ∀ (k : ℕ) (ws fk : List ℕ),
      1 ≤ k → k + ws.length = N + 2 →
      checkPairAux N b d k ws fk = true →
      (∀ x ∈ fk, checkFermatItem N fuel b d x = true) →
      ∀ j, k ≤ j → j ≤ N + 1 → ¬ Nat.Prime (candVal N b d j)
  | k, [], _, hk1, hlen, _, _, j, hkj, hjN1 => by simp at hlen; omega
  | k, w :: ws, fk, hk1, hlen, hchk, hfk, j, hkj, hjN1 => by
    unfold checkPairAux at hchk
    have hkN1 : k ≤ N + 1 := by simp at hlen; omega
    by_cases hw0 : w == 0
    · rw [if_pos hw0] at hchk
      cases fk with
      | nil => simp at hchk
      | cons k' fk' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨rfl, hrest⟩
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · have hitem : checkFermatItem N fuel b d k = true := hfk k (by simp)
          unfold checkFermatItem at hitem
          simp only [bne_iff_ne, ne_eq] at hitem
          exact not_prime_of_fermat2 N m fuel b d k (by omega) hN2 hm hmf hb1 hb9 hd1 hd2 hk1 hkN1 hitem
        · apply checkPairAux_sound N m fuel b d hN hN2 hm hmf hb1 hb9 hd1 hd2 (k + 1) ws fk' (by omega)
            (by simp at hlen; omega) hrest (fun x hx => hfk x (by simp [hx])) j (by omega) hjN1
    · rw [if_neg hw0] at hchk
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hw1, hw3⟩, hwub⟩, hcong⟩, hrest⟩
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact not_prime_of_factor N b d k w hN hb1 hb9 hd1 hd2 hk1 hkN1 hw1 hw3 hwub hcong
      · apply checkPairAux_sound N m fuel b d hN hN2 hm hmf hb1 hb9 hd1 hd2 (k + 1) ws fk (by omega)
          (by simp at hlen; omega) hrest hfk j (by omega) hjN1

private def ws_1_1 : List ℕ :=
  [
    11, 29573, 7, 17, 11, 0, 11, 2917, 7, 1175857, 11, 72973, 11, 287233, 7, 0,
    11, 227, 11, 17, 7, 83, 11, 0, 11, 67, 7, 0, 11, 463, 11, 14401,
    7, 55511, 11, 17, 11, 19763, 7, 0, 11, 50626861, 11, 21649, 7, 367, 11, 7717547,
    11, 787, 7, 17, 11, 5527, 11, 2521, 7, 257, 11, 193, 11, 3673, 7, 460091,
    11, 21649, 11, 17, 7, 25939, 11, 229, 11, 0, 7, 160481, 11, 419, 11, 6849673,
    7, 25013, 11, 17, 11, 3469447, 7, 163, 11, 38693, 11, 67, 7, 2027, 11, 31183,
    11, 2556193, 7, 17, 11, 199, 11, 83, 7, 643, 11, 0, 11, 21649, 7, 109,
    11, 0, 11, 17, 7, 2003, 11, 151, 11, 0, 7, 1699, 11, 1303129, 11, 5937361,
    7, 185429, 11, 17, 11, 309823, 7, 3119, 11, 43457, 11, 0, 7, 773, 11, 126917237,
    11, 748963, 7, 17, 11, 0, 11, 0, 7, 21649, 11, 307, 11, 67, 7, 1321,
    11, 4787, 11, 17, 7, 0, 11, 56166163, 11, 0, 7, 16421, 11, 2017, 11, 21649,
    7, 134110441, 11, 17, 11, 197, 7, 463, 11, 83, 11, 147910901, 7, 95231, 11, 269,
    11, 0, 7, 17, 11, 21649, 11, 2190821341, 7, 2963, 11, 6101, 11, 25621, 7, 653,
    11, 2725643, 11, 17, 7, 3779, 11, 1439, 11, 0, 7, 109, 11, 1867013, 11, 67,
    7, 137399, 11, 17, 11, 409, 7, 0, 11, 937, 11, 467, 7, 0, 11, 0,
    11, 5647, 7, 17, 11, 7951, 11, 3530099, 7, 163, 11, 193, 11, 3607, 7, 379,
    11, 947, 11, 17, 7, 1193, 11, 8863, 11, 0, 7, 83, 11, 151, 11, 6343,
    7, 283, 11, 17, 11, 593, 7, 197, 11, 1759, 11, 12284357, 7, 1093, 11, 0,
    11, 67, 7, 17, 11, 0, 11, 491, 7, 681787, 11, 199, 11, 2182937, 7, 226409,
    11, 173827, 11, 17, 7, 0, 11, 5843, 11, 257, 7, 1103857397, 11, 0, 11, 643,
    7, 0, 11, 17, 11, 7789, 7, 109, 11, 21649, 11, 5419, 7, 0, 11, 0,
    11, 463, 7, 17, 11, 0, 11, 577, 7, 118831, 11, 0, 11, 83, 7, 21649,
    11, 382303, 11, 17, 7, 1801, 11, 0, 11, 431, 7, 5867, 11, 0, 11, 255137,
    7, 1920407, 11, 17, 11, 21649, 7, 0, 11, 197, 11, 1321, 7, 310043, 11, 0,
    11, 0, 7, 17, 11, 36529, 11, 36251, 7, 1339001, 11, 2609, 11, 1427, 7, 1277,
    11, 2647, 11, 17, 7, 0, 11, 2687029, 11, 0, 7, 163, 11, 195599, 11, 0,
    7, 21649, 11, 17, 11, 67, 7, 0, 11, 0, 11, 522113, 7, 3041, 11, 83,
    11, 409, 7, 17, 11, 0, 11, 21649, 7, 279919, 11, 193, 11, 2347, 7, 212845747,
    11, 316759, 11, 17, 7, 563, 11, 1579, 11, 0, 7, 269, 11, 307, 11, 1301,
    7, 4211, 11, 17, 11, 227, 7, 919, 11, 456643163, 11, 197, 7, 5827, 11, 867623,
    11, 721417943, 7, 17, 11, 286789, 11, 67, 7, 1321, 11, 463, 11, 43399, 7, 419,
    11, 199, 11, 17, 7, 328204117, 11, 0, 11, 17401, 7, 9437, 11, 2399, 11, 159499,
    7, 83, 11, 17, 11, 0, 7, 0, 11, 15586789171, 11, 0, 7, 22013, 11, 229,
    11, 0, 7, 17, 11, 643, 11, 0, 7, 7669, 11, 191143, 11, 37541237, 7, 109,
    11, 0, 11, 17, 7, 677, 11, 3019, 11, 67, 7, 283, 11, 12899, 11, 4349,
    7, 16223, 11, 17, 11, 0, 7, 3408323, 11, 151, 11, 21649, 7, 163, 11, 29387,
    11, 0, 7, 17, 11, 811, 11, 0, 7, 2652667, 11, 1429, 11, 19867, 7, 4719301267,
    11, 21649, 11, 17, 7, 0, 11, 1321, 11, 45191, 7, 18553, 11, 24967, 11, 14369,
    7, 65413, 11, 17, 11, 0, 7, 21649, 11, 0, 11, 67, 7, 0, 11, 8379461,
    11, 25411, 7, 17, 11, 7699, 11, 1741, 7, 379, 11, 193, 11, 409, 7, 22391,
    11, 0, 11, 17, 7, 463, 11, 2693, 11, 60013, 7, 109, 11, 12473, 11, 0,
    7, 3887861, 11, 17, 11, 4243, 7, 8039981, 11, 887, 11, 85439, 7, 213329, 11, 197,
    11, 2699, 7, 17, 11, 83, 11, 344453, 7, 21649, 11, 2039, 11, 67, 7, 0,
    11, 1699, 11, 17, 7, 120391, 11, 199, 11, 0, 7, 0, 11, 467, 11, 21649,
    7, 0, 11, 17, 11, 1321, 7, 192887, 11, 10787951, 11, 0, 7, 89327321, 11, 151,
    11, 0, 7, 17, 11, 21649, 11, 269, 7, 0, 11, 177907, 11, 1070940791, 7, 163,
    11, 0, 11, 17, 7, 0, 11, 39979, 11, 1871, 7, 643, 11, 0, 11, 67,
    7, 0, 11, 17, 11, 479, 7, 83, 11, 1973, 11, 1033, 7, 33712571, 11, 307,
    11, 197, 7, 17, 11, 13163, 11, 0, 7, 367, 11, 10531, 11, 1571, 7, 1967345399,
    11, 491, 11, 17, 7, 4091, 11, 431, 11, 94777723, 7, 957041, 11, 1151, 11, 463,
    7, 0, 11, 17, 11, 0, 7, 0, 11, 3041, 11, 709, 7, 21649, 11, 41687,
    11, 67, 7, 17, 11, 7669, 11, 8663, 7, 257, 11, 193, 11, 823709, 7, 1093,
    11, 284494753, 11, 17, 7, 283, 11, 5704225993, 11, 83, 7, 0, 11, 2179, 11, 1619159,
    7, 0, 11, 17, 11, 35622407, 7, 20947, 11, 21649, 11, 653, 7, 6661, 11, 0,
    11, 0, 7, 17, 11, 151, 11, 0, 7, 24443, 11, 1979, 11, 596117, 7, 21649,
    11, 391302061, 11, 17, 7, 1907, 11, 677, 11, 50587, 7, 9941922383, 11, 199, 11, 2797,
    7, 163, 11, 17, 11, 1087, 7, 0, 11, 23279203, 11, 1031, 7, 0, 11, 3502205041,
    11, 419, 7, 17, 11, 240491, 11, 577, 7, 227, 11, 83, 11, 43385191, 7, 2525779,
    11, 1321, 11, 17, 7, 0, 11, 6203, 11, 2197759, 7, 93761, 11, 11777, 11, 63287603,
    7, 21649, 11, 17, 11, 67, 7, 33769, 11, 463, 11, 0, 7, 0, 11, 22975181,
    11, 643, 7, 17, 11, 197, 11, 1069, 7, 0, 11, 0, 11, 1553, 7, 109,
    11, 46183, 11, 17, 7, 0, 11, 229, 11, 128393869, 7, 7024877, 11, 21649, 11, 7001,
    7, 190829, 11, 17, 11, 0, 7, 63647, 11, 6211, 11, 0, 7, 83, 11, 647,
    11, 0, 7, 17, 11, 12829, 11, 67, 7, 4691, 11, 151, 11, 140106191, 7, 0,
    11, 5781661, 11, 17, 7, 0, 11, 389, 11, 21649, 7, 0, 11, 1277, 11, 1049,
    7, 90901, 11, 17, 11, 409, 7, 1103, 11, 5693, 11, 13127, 7, 0, 11, 21649,
    11, 212587, 7, 17, 11, 0, 11, 197, 7, 1110953, 11, 68099, 11, 30130687, 7, 0,
    11, 307, 11, 17, 7, 21649, 11, 3369408473, 11, 67, 7, 109, 11, 23627, 11, 83,
    7, 1171789, 11, 17, 11, 6385942001, 7, 10079, 11, 2887, 11, 21649, 7, 4919, 11, 6427,
    11, 7669, 7, 17, 11, 28027, 11, 19734859, 7, 1031, 11, 0, 11, 3824503, 7, 283,
    11, 12553, 11, 17, 7, 1291, 11, 0, 11, 0, 7, 6239595191, 11, 57259, 11, 5743,
    7, 0, 11, 17, 11, 1116659, 7, 367, 11, 0, 11, 67, 7, 1321, 11, 0,
    11, 6689, 7, 17, 11, 184196618899, 11, 2231940509, 7, 197, 11, 0, 11, 1051, 7, 467,
    11, 83, 11, 17, 7, 1463663053, 11, 643, 11, 0, 7, 2267, 11, 0, 11, 28470451,
    7, 653, 11, 17, 11, 3041, 7, 109, 11, 0, 11, 0, 7, 61681, 11, 2687,
    11, 30241, 7, 17, 11, 1273597271, 11, 695171, 7, 21649, 11, 193, 11, 67, 7, 11047,
    11, 0, 11, 17, 7, 163, 11, 121753097, 11, 677, 7, 0, 11, 1381, 11, 4423,
    7, 3290059571, 11, 17, 11, 0, 7, 56236727, 11, 3023, 11, 784039, 7, 9279643, 11, 67577,
    11, 409, 7, 17, 11, 2389, 11, 1699, 7, 1801, 11, 197, 11, 463, 7, 269,
    11, 965305643, 11, 17, 7, 919817, 11, 3114299, 11, 0, 7, 491, 11, 1433, 11, 67,
    7, 784573, 11, 17, 11, 110237, 7, 1583, 11, 199, 11, 25073, 7, 619, 11, 0,
    11, 21649, 7, 17, 11, 0, 11, 43532497, 7, 2221636603, 11, 66083, 11, 1787, 7, 4373,
    11, 0, 11, 17, 7, 1733, 11, 151, 11, 0, 7, 6581, 11, 19477, 11, 0,
    7, 0, 11, 17, 11, 83, 7, 2351, 11, 257, 11, 0, 7, 18121, 11, 27431,
    11, 67, 7, 17, 11, 114015299, 11, 1373, 7, 435161, 11, 24709, 11, 197, 7, 0,
    11, 1181415343, 11, 17, 7, 520717, 11, 587999, 11, 1321, 7, 2272616173, 11, 227, 11, 12941,
    7, 1093, 11, 17, 11, 1431851, 7, 163, 11, 21649, 11, 186619, 7, 379, 11, 811,
    11, 10253, 7, 17, 11, 86263, 11, 0, 7, 283, 11, 193, 11, 0, 7, 109,
    11, 2897, 11, 17, 7, 7369, 11, 83, 11, 0, 7, 389, 11, 0, 11, 6101,
    7, 12097, 11, 17, 11, 21649, 7, 405659, 11, 40847, 11, 1873, 7, 443, 11, 229,
    11, 436157, 7, 17, 11, 119771, 11, 0, 7, 0, 11, 21649, 11, 409, 7, 197,
    11, 1819739, 11, 17, 7, 593, 11, 14563, 11, 2917, 7, 20107, 11, 151, 11, 40123,
    7, 21649, 11, 17, 11, 67, 7, 1321, 11, 1585075111, 11, 6762016273, 7, 971, 11, 199,
    11, 4542750209, 7, 17, 11, 678367, 11, 577, 7, 83, 11, 0, 11, 0, 7, 0,
    11, 14369, 11, 17, 7, 367, 11, 653, 11, 0, 7, 109, 11, 21649, 11, 709,
    7, 21569, 11, 17, 11, 1031, 7, 0, 11, 30983, 11, 269, 7, 4651, 11, 0,
    11, 1861, 7, 17, 11, 436727, 11, 67, 7, 163, 11, 27038573, 11, 0, 7, 887,
    11, 197, 11, 17, 7, 7727, 11, 45181, 11, 8693, 7, 677, 11, 56444519, 11, 1361,
    7, 463, 11, 17, 11, 42727, 7, 2789, 11, 563, 11, 83, 7, 0, 11, 827,
    11, 1438554463, 7, 17, 11, 1321, 11, 11779, 7, 257, 11, 193, 11, 356270333, 7, 227,
    11, 167759, 11, 17, 7, 21649, 11, 27919, 11, 67, 7, 93913, 11, 6637, 11, 11317,
    7, 189901, 11, 17, 11, 787, 7, 109, 11, 0, 11, 21649, 7, 72613, 11, 2311849,
    11, 467, 7, 17, 11, 66601, 11, 1555553, 7, 320237, 11, 1091, 11, 13356571, 7, 60089,
    11, 21649, 11, 17, 7, 647, 11, 381559, 11, 409, 7, 94907, 11, 83, 11, 6537439,
    7, 5783, 11, 17, 11, 0, 7, 5573, 11, 3331, 11, 67, 7, 194101, 11, 86369,
    11, 0, 7, 17, 11, 199, 11, 0, 7, 4457, 11, 0, 11, 3449, 7, 24272231,
    11, 21531179, 11, 17, 7, 2631247, 11, 0, 11, 26161, 7, 163, 11, 31159, 11, 1091866931,
    7, 479, 11, 17, 11, 46559, 7, 643376957, 11, 1493, 11, 463, 7, 183497, 11, 5953,
    11, 32719, 7, 17, 11, 6709, 11, 8861, 7, 2731, 11, 80537, 11, 67, 7, 83,
    11, 0, 11, 17, 7, 197, 11, 0, 11, 0, 7, 0, 11, 0, 11, 21649,
    7, 449699, 11, 17, 11, 491, 7, 379, 11, 151, 11, 7333441, 7, 0, 11, 0,
    11, 0, 7, 17, 11, 21649, 11, 0, 7, 17027, 11, 193, 11, 10691, 7, 0,
    11
  ]

private def fk_1_1_0 : List ℕ :=
  [
    6, 16, 24, 28, 40, 74, 108, 114, 122, 140, 150, 152, 166, 170, 194,
    218, 232, 238, 240, 266, 288, 294, 310, 318, 322, 334, 336, 342, 348, 360
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_1_1_0 : fk_1_1_0.all (checkFermatItem 1792 800 1 1) = true := by decide

private def fk_1_1_1 : List ℕ :=
  [
    366, 376, 384, 386, 406, 410, 416, 424, 426, 438, 458, 504, 518, 520, 524,
    530, 536, 546, 566, 578, 584, 598, 614, 618, 622, 642, 656, 688, 698, 700
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_1_1_1 : fk_1_1_1.all (checkFermatItem 1792 800 1 1) = true := by decide

private def fk_1_1_2 : List ℕ :=
  [
    706, 716, 722, 730, 738, 742, 750, 754, 776, 802, 806, 808, 844, 850, 864,
    866, 872, 904, 910, 934, 956, 958, 970, 972, 982, 998, 1004, 1010, 1024, 1030
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_1_1_2 : fk_1_1_2.all (checkFermatItem 1792 800 1 1) = true := by decide

private def fk_1_1_3 : List ℕ :=
  [
    1036, 1054, 1062, 1072, 1116, 1128, 1130, 1138, 1146, 1152, 1164, 1178, 1182, 1194, 1196,
    1218, 1228, 1238, 1274, 1296, 1302, 1314, 1322, 1328, 1330, 1340, 1360, 1400, 1406, 1418
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_1_1_3 : fk_1_1_3.all (checkFermatItem 1792 800 1 1) = true := by decide

private def fk_1_1_4 : List ℕ :=
  [
    1422, 1448, 1450, 1500, 1502, 1504, 1514, 1528, 1536, 1550, 1582, 1626, 1670, 1682, 1688,
    1692, 1704, 1746, 1752, 1754, 1756, 1758, 1774, 1776, 1778, 1784, 1792
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_1_1_4 : fk_1_1_4.all (checkFermatItem 1792 800 1 1) = true := by decide

private def fk_1_1 : List ℕ :=
  fk_1_1_0 ++ fk_1_1_1 ++ fk_1_1_2 ++ fk_1_1_3 ++ fk_1_1_4

private lemma fermat_1_1_all : ∀ x ∈ fk_1_1, checkFermatItem 1792 800 1 1 x = true := by
  have h : fk_1_1.all (checkFermatItem 1792 800 1 1) = true := by
    simp only [fk_1_1, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨fermat_1_1_0, fermat_1_1_1⟩, fermat_1_1_2⟩, fermat_1_1_3⟩, fermat_1_1_4⟩
  exact fun x hx => List.all_eq_true.mp h x hx

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma chk_1_1_ok : checkPairAux 1792 1 1 1 ws_1_1 fk_1_1 = true := by decide

set_option maxRecDepth 200000 in
private lemma pair_1_1_not_prime (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 1793) :
    ¬ Nat.Prime (candVal 1792 1 1 k) :=
  checkPairAux_sound 1792 598 800 1 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 1 ws_1_1 fk_1_1
    (by decide) (by decide) chk_1_1_ok fermat_1_1_all k hk1 hk2

private def ws_7_1 : List ℕ :=
  [
    17, 73, 83, 61, 7, 1153, 151, 1033, 427782559, 73, 7, 673, 113, 41983, 71, 501851631529,
    7, 73, 46691, 131, 661, 2797, 7, 0, 29, 73, 1151167, 0, 7, 0, 1924903, 76213,
    17, 73, 7, 421, 22567, 109, 461, 6674233, 7, 73, 4073314963, 83, 20627, 671973353, 7, 1769189,
    17, 71, 1297, 563, 7, 0, 1973, 227, 24989, 73, 7, 487, 97, 769, 47, 61,
    7, 73, 2999, 103043, 26723, 181, 7, 1327, 491, 73, 397, 1889, 7, 9001, 163, 0,
    17, 73, 7, 0, 71, 101113, 205633, 0, 7, 73, 89, 4391, 18526129, 1151, 7, 6257,
    17, 73, 419, 1349339, 7, 2053, 443, 233, 167, 73, 7, 1667, 29, 1049, 369469, 881,
    7, 73, 0, 48367699, 39371, 114935663, 7, 71, 0, 73, 16381, 61, 7, 83, 229, 34351,
    17, 73, 7, 0, 701, 0, 89, 0, 7, 73, 0, 347, 587, 971, 7, 882529,
    17, 73, 0, 3079, 7, 131, 269, 2269, 15443, 73, 7, 193, 97, 4703, 355307, 163,
    7, 73, 2887, 3917, 29, 0, 7, 197837, 227, 73, 503, 0, 7, 397, 0, 421,
    17, 73, 7, 10072157, 86724437, 585459353, 149, 61, 7, 73, 12248647, 1219706063, 359, 71, 7, 3203,
    17, 73, 593, 2657, 7, 263, 293, 82549, 47, 73, 7, 20183, 787, 0, 2749, 83,
    7, 73, 46261, 1987, 606360413, 1193, 7, 7069, 5471, 73, 4933, 179743, 7, 2819, 59, 0,
    17, 73, 7, 739, 0, 331, 1283, 151, 7, 73, 170327, 673, 113, 1373, 7, 15787,
    17, 73, 0, 61, 7, 0, 47, 0, 29, 73, 7, 0, 97, 109, 0, 322983137,
    7, 73, 441449, 71, 257, 0, 7, 569, 0, 73, 89, 0, 7, 248424199, 167, 637584737,
    17, 73, 7, 383, 29, 1171, 883, 131, 7, 73, 10151, 2789, 0, 55823, 7, 3437743,
    17, 73, 1093, 411557, 7, 3497830183, 71, 1699, 0, 73, 7, 0, 0, 179, 20717, 61,
    7, 73, 151, 4421, 15619, 2543, 7, 1889, 347, 73, 0, 421, 7, 203347147, 192991, 106119257,
    17, 73, 7, 443, 55957093, 155773, 481039943, 0, 7, 71, 83, 5179, 29, 409, 7, 233,
    17, 73, 47, 331, 7, 0, 19937, 0, 293, 73, 7, 193, 97, 389, 12503, 3821,
    7, 73, 89, 22807, 1609, 731243, 7, 223, 29, 73, 145692073, 61, 7, 56531, 0, 359,
    17, 73, 7, 83, 663541, 45361, 991, 79193, 7, 73, 0, 476591, 27767, 151, 7, 479,
    17, 73, 523, 0, 7, 0, 80989, 116147159, 0, 73, 7, 1789, 59, 1601, 89, 71,
    7, 73, 163, 2195653, 1629557, 0, 7, 20327, 8679194107, 73, 4173469, 0, 7, 1901, 0, 0,
    17, 73, 7, 0, 716819, 839, 4516783, 61, 7, 73, 26267, 433, 7057033, 181, 7, 0,
    17, 73, 71, 4943, 7, 1361, 46759151, 1319, 81555021347, 73, 7, 2053, 29, 769, 51229, 7013,
    7, 73, 0, 2491837, 3041, 83, 7, 421, 151, 73, 1312739, 263, 7, 3321233, 947, 146099,
    17, 73, 7, 2881048991, 0, 71, 397, 0, 7, 73, 861083, 0, 47, 2579, 7, 179,
    17, 73, 0, 61, 7, 347, 89, 541, 39821, 73, 7, 109547, 2154209, 2897, 83, 719,
    7, 73, 461, 66797, 29, 0, 7, 4036117, 71, 73, 0, 227, 7, 631273, 0, 51691,
    17, 73, 7, 13535981, 257, 1559, 0, 3717127, 7, 73, 47, 0, 4091, 41286061, 7, 367,
    17, 73, 89, 151, 7, 7753153, 1777, 83, 967, 73, 7, 71, 97, 304021, 1987, 61,
    7, 73, 359, 569, 0, 14087, 7, 881, 2719, 73, 0, 0, 7, 373, 0, 331,
    17, 73, 7, 1093, 163, 691, 15959, 233, 7, 73, 59, 709, 113, 2473, 7, 2057303,
    17, 73, 857, 2898230173, 7, 223, 229, 248161, 29, 73, 7, 0, 441075839, 1511, 0, 0,
    7, 73, 0, 421, 41179, 787, 7, 690103, 0, 73, 167, 61, 7, 51844517, 151, 2249969,
    17, 71, 7, 53327, 29, 563, 47, 599, 7, 73, 89, 5441, 227, 166457, 7, 0,
    17, 73, 149, 8681047, 7, 25771, 101051, 3529, 0, 73, 7, 3137, 97, 769, 11093, 0,
    7, 73, 8231, 0, 71, 163, 7, 523, 56807, 73, 0, 11013703, 7, 4751, 73459, 0,
    17, 73, 7, 5849, 47, 22050979, 89, 61, 7, 73, 2729, 2087, 29, 131, 7, 908743751,
    17, 73, 24281, 2843, 7, 0, 0, 71, 661, 73, 7, 673, 113, 109, 59, 63647,
    7, 73, 12967, 0, 6389, 1571, 7, 3037, 29, 73, 0, 83, 7, 217500583, 56610730739, 132240481,
    17, 73, 7, 0, 2538300703, 0, 299261, 333433, 7, 73, 71, 8087, 4397, 5468472071, 7, 739,
    17, 73, 0, 61, 7, 359, 163, 564979, 330661, 73, 7, 193, 97, 227, 9322549, 421,
    7, 73, 133187, 2339, 83, 409, 7, 373, 59, 73, 0, 4691, 7, 71, 89, 30474467,
    17, 73, 7, 0, 151, 4556939, 1609, 36293, 7, 73, 1543, 5471, 1527033883, 443, 7, 397,
    17, 73, 6329, 30347, 7, 3089, 149, 59219, 0, 73, 7, 331, 29, 83, 293, 61,
    7, 73, 593, 1021, 2953, 181, 7, 6761, 1358029, 73, 89, 691, 7, 1601, 47, 131,
    17, 73, 7, 223, 0, 120661, 79507303181, 163, 7, 73, 229, 1531, 0, 178566173, 7, 647,
    17, 73, 1999, 71, 7, 6569, 83, 1206458017, 932941, 73, 7, 11777, 97, 769, 0, 151,
    7, 73, 5431, 179, 29, 1229, 7, 1949, 839, 73, 1549, 61, 7, 0, 227, 0,
    17, 73, 7, 2213, 1861, 32245723, 71, 1907, 7, 73, 967, 433, 59, 479, 7, 83,
    17, 73, 397, 10993, 7, 991, 4157, 1283, 1318609, 73, 7, 421, 0, 0, 2066833, 2174071093,
    7, 73, 89, 237467, 5638159, 0, 7, 0, 163, 71, 47, 20909389, 7, 367, 563, 0,
    17, 73, 7, 5737, 661, 109, 0, 61, 7, 73, 151, 509, 113, 952229, 7, 0,
    17, 73, 599, 1109, 7, 149269, 59, 6791, 29, 73, 7, 193, 71, 0, 89, 753023,
    7, 73, 123863, 16417, 4569133, 17093, 7, 947, 47, 73, 247649, 1358891, 7, 0, 597349, 356723777,
    17, 73, 7, 2470467919, 29, 0, 31247, 0, 7, 73, 269, 1043047, 37379, 3463, 7, 71,
    17, 73, 0, 61, 7, 397, 12517493, 267713, 7823, 73, 7, 1279, 0, 0, 590669, 417822131,
    7, 73, 8627, 167177, 149621011, 151, 7, 263, 54080437, 73, 83, 28871, 7, 7639, 787, 881,
    17, 73, 7, 11689, 2221, 1601, 34511129, 331, 7, 73, 2882856467, 0, 29, 370537, 7, 29989,
    17, 73, 1590727, 0, 7, 179, 89, 421, 743, 73, 7, 587, 97, 769, 13541249, 61,
    7, 73, 344917, 83, 47, 71, 7, 233, 29, 73, 59, 0, 7, 144307, 229, 383,
    17, 73, 7, 29401, 2879, 52489, 0, 3593, 7, 73, 163, 117977, 491, 1163, 7, 0,
    17, 73, 89, 131, 7, 14085581, 4457, 160343, 71, 73, 7, 0, 83, 170441, 149, 0,
    7, 73, 47, 0, 0, 379, 7, 842003, 1663, 73, 8101, 61, 7, 994417, 32443, 0,
    17, 73, 7, 0, 59, 386723, 26981, 112573, 7, 73, 1319, 71, 167, 0, 7, 25633,
    17, 73, 41887, 653, 7, 83, 2707, 971, 0, 73, 7, 193, 29, 109, 246011, 4903,
    7, 73, 2749, 165089, 0, 389, 7, 2053, 0, 73, 15382109, 151, 7, 4441, 71, 2063,
    17, 73, 7, 167329, 141509, 83761, 0, 61, 7, 73, 89, 91787989, 21402419, 181, 7, 2591717,
    17, 73, 1024711, 421, 7, 1049, 12457, 1429, 883, 73, 7, 397, 2309, 619, 47, 246979,
    7, 71, 0, 2917, 29, 1901, 7, 563, 50716483, 73, 0, 3709, 7, 0, 15083, 17236333,
    17, 73, 7, 0, 0, 131, 89, 83, 7, 73, 2237, 270421, 17911, 1601, 7, 23593,
    17, 73, 9001, 61, 7, 0, 151, 443, 59, 73, 7, 659, 47, 599, 0, 2711,
    7, 73, 149, 331, 293, 0, 7, 0, 43579, 73, 0, 19531, 7, 0, 114863473, 0,
    17, 73, 7, 0, 0, 3659, 0, 71, 7, 73, 0, 1151, 113, 263, 7, 223,
    17, 73, 32183, 6991, 7, 604073, 0, 691, 29, 73, 7, 367, 26959, 0, 359, 61,
    7, 73, 59, 38273, 1276829, 5119, 7, 17887381, 0, 73, 71, 2351, 7, 0, 89, 709,
    17, 73, 7, 80207, 29, 813634589, 7829, 5623, 7, 73, 13649, 433, 0, 163, 7, 421,
    17, 73, 227, 190299847, 7, 373, 0, 0, 47, 73, 7, 193, 97, 71, 5471, 1258543379,
    7, 73, 83, 0, 2386291, 7039, 7, 131, 0, 73, 89, 61, 7, 0, 499, 6800213767,
    17, 73, 7, 53857, 0, 109, 3211038343, 95358013, 7, 73, 1748359, 479, 29, 789298639, 7, 21157,
    17, 73, 1297, 2963, 7, 824401, 47, 6783611, 419, 73, 7, 83, 113, 0, 0, 7719877381,
    7, 73, 35281, 19387, 991, 1374851, 7, 2027, 29, 73, 264889, 3103151, 7, 1889, 163, 0,
    17, 73, 7, 71, 74909557, 1579, 59, 61, 7, 73, 347929, 0, 2801, 2207, 7, 29443,
    17, 73, 0, 0, 7, 1327, 727, 569, 0, 73, 7, 0, 97, 769, 0, 75929699,
    7, 73, 89, 227, 761, 0, 7, 509, 55373, 73, 461, 2797, 7, 383, 0, 0,
    17, 73, 7, 1699, 443, 0, 523, 151, 7, 73, 857, 421, 0, 83, 7, 331,
    17, 73, 47, 61, 7, 0, 1501429, 1171, 0, 71, 7, 109490657, 29, 0, 89, 163,
    7, 73, 17407209769, 0, 397, 647, 7, 1577701, 6705733, 73, 0, 0, 7, 223, 0, 827,
    17, 73, 7, 1439, 0, 1759, 83, 4799, 7, 73, 11689, 0, 71, 691, 7, 373,
    17, 73, 269, 1889, 7, 6581, 229, 233, 0, 73, 7, 193, 97, 0, 967, 61,
    7, 73, 151, 263, 29, 181, 7, 2983831, 293, 73, 149, 0, 7, 487, 6203143, 71,
    17, 73, 7, 347, 227, 10457, 856666309, 417062153, 7, 73, 0, 202799, 701, 704532421, 7, 1987,
    17, 73, 0, 21169, 7, 12334793, 89, 4178543, 0, 73, 7, 179, 266291, 109, 301897, 0,
    7, 73, 71, 583977203, 59, 409, 7, 397, 83, 73, 1609, 61, 7, 2999, 173922583, 541,
    17, 73, 7, 0, 719, 0, 14979253, 421, 7, 73, 479, 131, 47, 151, 7, 3967,
    17, 73, 89, 0, 7, 71, 0, 624007841, 29, 73, 7, 0, 97, 769, 167, 0,
    7, 73, 134369, 0, 95713, 587, 7, 2089, 3041977, 73, 1279, 0, 7, 0, 59, 4942199,
    17, 73, 7, 0, 29, 3617, 489044069, 61, 7, 73, 47, 550747721, 204143, 8682073567, 7, 2663,
    17, 73, 1163, 913337, 7, 227, 3209951, 0, 6863, 73, 7, 270143, 997091, 365199902173, 160313, 33997,
    7, 73, 39818707, 0, 0, 4051, 7, 1093, 151, 73, 293, 71, 7, 0, 149, 0,
    17, 73, 7, 71089, 0, 11990609, 7605119, 811, 7, 73, 89, 37363, 29, 0, 7, 0,
    17, 73, 0, 61, 7, 18771143, 3079, 225349, 429701, 73, 7, 193, 97, 0, 71, 0,
    7, 73, 163, 3955313, 87814451, 616501, 7, 739, 29, 73, 26737, 3037, 7, 131, 0, 1881940691,
    17, 73, 7, 421, 0, 528833, 47, 2819189, 7, 73, 229, 433, 83, 179, 7, 233,
    17, 71, 59, 151, 7, 0, 1058009, 13723, 30367, 73, 7, 0, 33270943, 3251, 0, 61,
    7, 73, 0, 1306259, 0, 2124689407, 7, 89411117, 7583, 73, 3271, 114280931, 7, 397, 269, 653,
    17, 73, 7, 1609, 47, 83, 9424679107, 0, 7, 73, 419, 0, 2953, 1667, 7, 0,
    17, 73, 0, 163, 7, 0, 186551, 619, 0, 73, 7, 0, 29, 769, 0, 0,
    7
  ]

private def fk_7_1_0 : List ℕ :=
  [
    24, 28, 30, 54, 80, 84, 88, 115, 121, 132, 134, 136, 139, 147, 166,
    172, 175, 206, 224, 229, 243, 246, 248, 252, 255, 262, 265, 268, 285, 297
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_0 : fk_7_1_0.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_1 : List ℕ :=
  [
    300, 301, 315, 328, 342, 344, 367, 379, 388, 390, 393, 406, 412, 415, 416,
    420, 432, 451, 469, 472, 476, 483, 502, 507, 511, 519, 524, 549, 555, 556
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_1 : fk_7_1_1.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_2 : List ℕ :=
  [
    559, 588, 591, 592, 595, 601, 624, 633, 640, 644, 651, 656, 678, 679, 692,
    699, 708, 710, 723, 747, 756, 777, 805, 813, 831, 846, 848, 877, 878, 886
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_2 : fk_7_1_2.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_3 : List ℕ :=
  [
    888, 896, 903, 912, 926, 942, 950, 952, 963, 973, 974, 1004, 1012, 1036, 1047,
    1056, 1068, 1072, 1076, 1077, 1088, 1092, 1102, 1113, 1125, 1129, 1143, 1171, 1179, 1182
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_3 : fk_7_1_3.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_4 : List ℕ :=
  [
    1188, 1189, 1206, 1215, 1222, 1224, 1227, 1230, 1232, 1236, 1237, 1239, 1243, 1255, 1262,
    1273, 1278, 1293, 1303, 1304, 1316, 1321, 1326, 1333, 1358, 1359, 1376, 1388, 1395, 1396
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_4 : fk_7_1_4.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_5 : List ℕ :=
  [
    1401, 1404, 1407, 1414, 1423, 1424, 1430, 1437, 1446, 1449, 1454, 1460, 1467, 1468, 1471,
    1477, 1484, 1497, 1502, 1516, 1531, 1539, 1545, 1552, 1572, 1574, 1588, 1591, 1596, 1600
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_5 : fk_7_1_5.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_6 : List ℕ :=
  [
    1604, 1612, 1614, 1620, 1640, 1652, 1653, 1662, 1664, 1669, 1678, 1680, 1683, 1694, 1696,
    1711, 1717, 1734, 1740, 1743, 1747, 1749, 1768, 1772, 1776, 1779, 1782, 1785, 1788, 1791
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_6 : fk_7_1_6.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1_7 : List ℕ :=
  [
    1792
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_7_1_7 : fk_7_1_7.all (checkFermatItem 1792 800 7 1) = true := by decide

private def fk_7_1 : List ℕ :=
  fk_7_1_0 ++ fk_7_1_1 ++ fk_7_1_2 ++ fk_7_1_3 ++ fk_7_1_4 ++ fk_7_1_5 ++ fk_7_1_6 ++ fk_7_1_7

private lemma fermat_7_1_all : ∀ x ∈ fk_7_1, checkFermatItem 1792 800 7 1 x = true := by
  have h : fk_7_1.all (checkFermatItem 1792 800 7 1) = true := by
    simp only [fk_7_1, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨fermat_7_1_0, fermat_7_1_1⟩, fermat_7_1_2⟩, fermat_7_1_3⟩, fermat_7_1_4⟩, fermat_7_1_5⟩, fermat_7_1_6⟩, fermat_7_1_7⟩
  exact fun x hx => List.all_eq_true.mp h x hx

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma chk_7_1_ok : checkPairAux 1792 7 1 1 ws_7_1 fk_7_1 = true := by decide

set_option maxRecDepth 200000 in
private lemma pair_7_1_not_prime (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 1793) :
    ¬ Nat.Prime (candVal 1792 7 1 k) :=
  checkPairAux_sound 1792 598 800 7 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 1 ws_7_1 fk_7_1
    (by decide) (by decide) chk_7_1_ok fermat_7_1_all k hk1 hk2

private def ws_3_2 : List ℕ :=
  [
    59, 4834849, 227, 7, 89, 0, 197, 19, 0, 7, 17, 491, 29, 31, 8521649, 7,
    599, 67, 23, 0, 0, 7, 0, 157107791, 229, 19, 17, 7, 31, 0, 263, 367,
    102248483, 7, 43, 0, 0, 719, 557, 7, 23, 672473, 17, 19, 103, 7, 2309, 0,
    89, 106397, 67, 7, 463, 151, 0, 43, 2111, 7, 17, 0, 109, 19, 23, 7,
    9719, 1019, 0, 11617, 29, 7, 113279, 383, 131, 31, 17, 7, 43, 0, 103, 19,
    0, 7, 3197137, 67, 23, 0, 0, 7, 31, 0, 17, 2273, 89, 7, 313, 1149017,
    29, 19, 0, 7, 1601, 179, 8904487, 31, 197, 7, 17, 47, 0, 18059, 0, 7,
    103, 1459, 262567, 19, 59, 7, 31, 156253, 0, 1061, 17, 7, 29, 0, 0, 267587,
    23, 7, 6449, 0, 0, 19, 4073, 7, 89, 7302129091, 17, 43, 78283, 7, 349, 149,
    2631271, 0, 103, 7, 31, 67, 23, 19, 29, 7, 17, 1873, 3242531, 3793, 223, 7,
    43, 2243, 113, 31, 60703, 7, 9199, 1697, 109, 19, 17, 7, 23, 0, 59, 85513,
    11897, 7, 31, 434597, 29, 43, 67, 7, 6426157, 0, 17, 19, 6411593, 7, 48619, 57719,
    0, 31, 23, 7, 269, 57747709, 123817, 47, 0, 7, 17, 151, 13591, 19, 463, 7,
    29, 2531813993, 0, 0, 1487, 7, 103, 67, 23, 80039, 17, 7, 0, 12923, 1151, 19,
    89, 7, 523, 167, 227, 3347, 342401623, 7, 59, 21599, 17, 242813, 29, 7, 23, 401,
    3136667, 19, 1109, 7, 43, 47, 1163, 0, 67, 7, 17, 0, 229, 31, 174792901, 7,
    0, 0, 349, 19, 23, 7, 709, 2934923, 29, 43, 17, 7, 31, 0, 0, 3697,
    0, 7, 113, 569, 97, 19, 151, 7, 26177069, 67, 17, 31, 0, 7, 43, 2251,
    0, 19963, 59, 7, 29, 45599, 1418257, 19, 19417437967, 7, 17, 0, 197, 0, 1259, 7,
    23, 74733689, 0, 43, 769, 7, 0, 1423, 89, 19, 17, 7, 103, 13109, 0, 286609,
    29, 7, 1317084781, 587, 577, 0, 23, 7, 31, 0, 17, 19, 131, 7, 0, 36497,
    0, 47, 3593, 7, 79429969, 227, 29156228729, 31, 509, 7, 17, 67, 23, 19, 103, 7,
    56921, 151, 7307, 8273, 89, 7, 31, 1301, 463, 1249, 17, 7, 4858517, 0, 32983, 19,
    2917, 7, 23, 70665587, 97, 31, 349, 7, 29, 0, 17, 0, 67, 7, 2281, 47,
    103, 19, 113, 7, 31, 1543, 11927, 43, 23, 7, 17, 1489, 719, 367, 197, 7,
    89, 840841, 0, 19, 29, 7, 59, 1129, 4029797, 12049, 17, 7, 43, 67, 23, 6721733,
    53268043, 7, 31, 479, 7420573, 19, 20071, 7, 21323, 7528679, 17, 0, 151, 7, 659, 4099,
    29, 31, 66548309, 7, 23, 1459, 0, 19, 2541281, 7, 17, 0, 89, 27610711, 67, 7,
    31, 35267, 78645283, 10159, 103, 7, 43, 0, 47617111, 19, 17, 7, 29, 2948951, 131, 31,
    59, 7, 5021, 72077737, 97, 1423, 20147, 7, 0, 0, 17, 19, 47659, 7, 31, 67,
    23, 67453, 58293143, 7, 0, 17707, 103, 523, 29, 7, 17, 18149459, 109, 19, 53861, 7,
    43, 0, 113, 6967, 769, 7, 23, 151, 1381, 1428751, 17, 7, 31, 9613, 31231, 19,
    67, 7, 463, 2386731623, 29, 43, 0, 7, 103, 47, 17, 31, 23, 7, 0, 11549,
    19583, 19, 3343, 7, 89, 28081, 21668261, 30727, 0, 7, 17, 15583, 0, 1339463, 0, 7,
    29, 67, 23, 19, 10199407, 7, 0, 13127, 6353, 31, 17, 7, 0, 480503, 985499, 43,
    0, 7, 17921, 257, 97, 19, 1378780787, 7, 23, 1249, 17, 1091, 29, 7, 1621, 7547,
    89, 1303, 67, 7, 43, 1581431, 3759257, 19, 20801306161, 7, 17, 149, 103, 0, 23, 7,
    131, 0, 197, 1947619, 11447, 7, 31, 1459, 29, 19, 17, 7, 2389, 21065501, 349, 28619,
    52861, 7, 113, 67, 23, 31, 599, 7, 587, 330128731, 17, 19, 89, 7, 43, 49223,
    443, 0, 449989, 7, 29, 94355623, 2837, 0, 0, 7, 17, 179, 9851, 19, 59, 7,
    24469, 1068061, 6703, 31, 67, 7, 52057, 7561, 0, 0, 17, 7, 419, 151, 3323, 19,
    23, 7, 31, 47, 97, 8243, 19919, 7, 43, 0, 17, 857, 463, 7, 2042179, 11917889,
    699694907, 19, 420419, 7, 403063, 67, 23, 1672087, 227, 7, 17, 1536613541, 29, 43, 1733, 7,
    31, 1063, 103, 19, 197, 7, 4799, 0, 59, 389, 17, 7, 23, 0, 1279, 31,
    8017, 7, 43, 1013, 89, 19, 67, 7, 29, 23431547, 17, 811, 1496767, 7, 31, 1813813,
    77867, 0, 23, 7, 103, 167, 72374387, 19, 151, 7, 17, 0, 269, 31, 0, 7,
    15959895829, 4057, 0, 1963433, 29, 7, 91033, 67, 23, 19, 17, 7, 31, 6529, 9319, 47,
    89, 7, 59, 719, 97, 1061, 103, 7, 586767043, 1459, 17, 19, 0, 7, 23, 0,
    29, 43, 0, 7, 0, 2749, 6701, 381977, 67, 7, 17, 0, 631, 19, 153353, 7,
    81013, 1423, 0, 1577670071, 23, 7, 43, 2131, 103, 31, 17, 7, 29, 47, 2751746663, 19,
    10883, 7, 2297, 151, 3181, 8804068631, 29251, 7, 31, 67, 17, 43, 59, 7, 1097, 4601195353,
    109, 19, 11467, 7, 5741, 2897, 463, 31, 29, 7, 17, 1163, 35999, 8101, 0, 7,
    23, 1383925979, 113, 19, 40037, 7, 31, 401, 89, 8093, 17, 7, 392124347, 443, 1069, 2745451,
    0, 7, 0, 0, 29, 19, 23, 7, 1433, 0, 17, 28099, 103, 7, 7793, 26153,
    2339, 12739, 1795404419, 7, 31, 503, 59, 19, 557, 7, 17, 67, 23, 2063, 151, 7,
    29, 68863, 0, 31, 89, 7, 1209580501, 0, 197, 19, 17, 7, 5827, 48751, 103, 43,
    3731055833, 7, 23, 461, 577, 0, 181136009, 7, 240145333, 0, 17, 19, 29, 7, 5323, 82001497,
    14329607, 31, 0, 7, 43, 23227, 0, 0, 23, 7, 17, 1459, 109, 19, 4517, 7,
    31, 15299, 13003, 0, 2857, 7, 0, 47, 29, 43, 17, 7, 155778683, 67, 23, 19,
    7211, 7, 113, 21523, 97, 0, 782849, 7, 96635681, 151, 17, 1429, 60821, 7, 31, 4339,
    919, 19, 103, 7, 23, 1356053, 44071, 4427273, 3803, 7, 17, 1129, 89, 31, 67, 7,
    463, 0, 482101, 19, 0, 7, 131, 18443, 21399839, 1249, 17, 7, 31, 3851, 142157, 179,
    29, 7, 53047, 76159, 103, 19, 863, 7, 43, 687031, 17, 31, 29473, 7, 4256471, 67,
    23, 523, 0, 7, 9011, 1021, 0, 19, 89, 7, 17, 227, 29, 43, 18333527, 7,
    33892981, 0, 2341, 47, 151, 7, 23, 149, 109, 19, 17, 7, 14345717, 3119, 9323, 401,
    67, 7, 43, 9613, 59, 5563, 223, 7, 29, 0, 17, 19, 23, 7, 27043, 0,
    2602267, 167, 113, 7, 89, 0, 0, 31, 103, 7, 17, 0, 116603177, 19, 349, 7,
    6788989, 47, 23, 257, 29, 7, 31, 1379096743, 1816699, 1447, 17, 7, 43, 389, 29947721, 19,
    659, 7, 1993, 49069, 647, 31, 425127179, 7, 23, 4271, 17, 192113, 1601, 7, 59, 151,
    29, 19, 67, 7, 31, 0, 3739, 2111, 131, 7, 17, 25474879, 6691, 8269, 23, 7,
    624854339, 0, 396955211, 19, 607157, 7, 43, 569, 0, 367, 17, 7, 29, 12320071, 126098711, 0,
    479, 7, 31, 67, 23, 19, 531931709, 7, 174851, 1879, 17, 43, 89, 7, 557, 15013,
    0, 31, 499, 7, 5351, 24001, 283, 19, 29, 7, 17, 4289, 229, 47, 103, 7,
    31, 179, 113, 1088993, 67, 7, 0, 441359, 0, 19, 17, 7, 0, 1061, 197, 31,
    23, 7, 349, 4643, 29, 43, 11299, 7, 89, 1249, 17, 19, 8597, 7, 31, 0,
    103, 5801, 587, 7, 4651, 67, 23, 925063, 336247, 7, 17, 47, 599, 19, 761, 7,
    29, 383, 59, 982819, 233, 7, 11867, 167, 7055533, 0, 17, 7, 23, 1453, 0, 19,
    74377, 7, 103, 0, 89, 0, 67, 7, 0, 3067, 17, 31, 29, 7, 48731, 1459,
    109, 19, 23, 7, 43, 151, 1549, 0, 0, 7, 17, 1423, 0, 0, 743, 7,
    5664311, 3307, 0, 19, 103, 7, 523, 67, 23, 31, 17, 7, 59, 1291, 3999120731, 17333,
    89, 7, 113, 0, 337, 19, 0, 7, 31, 486091, 17, 5849, 0, 7, 23, 148147,
    57839, 218653307, 82997, 7, 29, 16063, 103, 19, 67, 7, 17, 5431, 1333185979, 407149, 9613, 7,
    0, 5407, 1036067, 43, 23, 7, 31, 71676821, 29610029, 19, 17, 7, 89, 0, 208309, 149,
    29, 7, 0, 257, 97, 31, 59, 7, 43, 67, 17, 19, 263, 7, 313, 0,
    18919, 0, 1709, 7, 31, 47, 1109, 30809, 1861, 7, 17, 0, 29, 19, 227, 7,
    23, 0, 16943, 31, 0, 7, 1553, 0, 89, 0, 17, 7, 131, 40507, 81749, 19,
    0, 7, 31, 8117491, 0, 217681, 23, 7, 29, 25463, 17, 1489, 4628867, 7, 25819, 65599,
    59, 19, 113, 7, 2112791657, 2939, 761993, 43, 464021, 7, 17, 67, 23, 8861, 0, 7,
    31, 1459, 631, 19, 29, 7, 3203, 0, 3917, 1423, 17, 7, 43, 3793, 0, 31,
    53269, 7, 23, 359, 97, 19, 3248269, 7, 4019, 46867991, 17, 0, 67, 7, 31, 401,
    29, 43, 0, 7, 665591, 0, 0, 19, 23, 7, 17, 3389, 233, 31, 0, 7,
    89, 75511, 1879, 0, 769, 7, 43, 0, 109, 19, 17, 7, 29, 67, 23, 227,
    103, 7, 0, 149, 197, 0, 151, 7, 327311, 491, 17, 19, 3677, 7, 1663, 47,
    419, 7321, 223, 7, 23, 0, 0, 367, 29, 7, 17, 89364222293, 89, 19, 67, 7,
    43, 2029, 103, 292561, 59, 7, 40531, 599, 1783, 31, 17, 7, 1087, 0, 487957207, 19,
    0, 7, 2281, 857, 29, 43, 1493, 7, 31, 9187, 17, 523, 0, 7, 349, 67,
    23, 19, 718867417, 7, 103, 7937, 400790683, 31, 89, 7, 17, 231067, 289309, 0, 1907, 7,
    29, 151, 666262799, 19, 628583, 7, 23, 0, 1259, 0, 17, 7, 275167, 0, 59, 43,
    67, 7, 175636861, 1459, 109, 19, 103, 7, 159918131, 9613, 17, 47, 23, 7, 3877, 3821,
    227, 1010357, 0, 7, 31, 953, 1387129, 19, 463, 7, 17, 0, 76017839, 1619, 0, 7,
    26557, 67, 23, 31, 374977, 7, 359, 0, 29, 19, 17, 7, 0, 0, 479, 0,
    25943, 7, 31, 0, 97, 5059, 1787, 7, 23, 47, 17, 19, 151, 7, 43, 10889,
    89, 31, 67, 7, 29, 16273, 9157, 401, 0, 7, 17, 6577, 804443, 19, 23, 7,
    31, 7106921, 349, 43, 499, 7, 313, 821, 21273583, 0, 17, 7, 0, 1091, 2707, 19,
    29, 7, 64231, 67, 23, 2003, 0, 7, 43, 0, 17, 2371, 89, 7, 31, 6827,
    109, 19, 59, 7, 233, 0, 0, 435379157, 5977932559, 7, 17, 0, 29, 31, 0, 7,
    148390117, 227, 1487, 19, 67, 7, 11003, 151, 0, 0, 17, 7, 31, 2592103, 103, 27851,
    23, 7, 43, 2000813, 97, 19, 0, 7, 29, 167, 17, 31, 5309, 7, 305214179, 12503,
    0, 443, 113, 7, 0, 67, 23, 19, 7529, 7, 17, 122561, 59, 592469, 2713, 7,
    103, 0, 463, 204431, 29, 7, 2281, 1063, 0, 19, 17, 7, 23, 0, 445183, 3851,
    2407333, 7, 131, 47, 89, 4232597, 67, 7, 31, 0, 17, 19, 5659, 7, 3761, 0,
    29, 43, 23, 7, 9341, 0, 124853, 31, 308453281, 7, 17, 12107, 109, 19, 0, 7,
    523
  ]

private def fk_3_2_0 : List ℕ :=
  [
    6, 9, 20, 21, 23, 30, 36, 37, 48, 55, 60, 67, 78, 81, 86,
    87, 90, 99, 109, 111, 121, 126, 127, 132, 133, 146, 174, 186, 193, 201
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_0 : fk_3_2_0.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2_1 : List ℕ :=
  [
    211, 212, 221, 248, 252, 257, 258, 270, 271, 273, 285, 289, 300, 302, 307,
    311, 319, 326, 330, 335, 337, 366, 378, 380, 403, 428, 439, 444, 456, 473
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_1 : fk_3_2_1.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2_2 : List ℕ :=
  [
    474, 485, 498, 519, 527, 537, 541, 543, 551, 557, 561, 590, 594, 626, 632,
    633, 649, 650, 666, 696, 702, 722, 732, 735, 739, 765, 768, 771, 773, 780
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_2 : fk_3_2_2.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2_3 : List ℕ :=
  [
    787, 831, 849, 851, 852, 858, 883, 888, 902, 906, 915, 919, 920, 932, 935,
    950, 978, 981, 1011, 1015, 1026, 1050, 1056, 1062, 1063, 1068, 1110, 1122, 1129, 1136
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_3 : fk_3_2_3.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2_4 : List ℕ :=
  [
    1153, 1175, 1177, 1181, 1200, 1226, 1231, 1236, 1238, 1241, 1256, 1257, 1261, 1262, 1267,
    1284, 1287, 1293, 1313, 1326, 1331, 1344, 1346, 1356, 1362, 1365, 1368, 1370, 1377, 1381
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_4 : fk_3_2_4.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2_5 : List ℕ :=
  [
    1407, 1416, 1423, 1436, 1443, 1446, 1447, 1455, 1460, 1464, 1475, 1478, 1494, 1495, 1518,
    1521, 1533, 1550, 1560, 1562, 1566, 1587, 1596, 1599, 1608, 1613, 1614, 1616, 1620, 1641
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_5 : fk_3_2_5.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2_6 : List ℕ :=
  [
    1658, 1661, 1671, 1674, 1686, 1687, 1692, 1695, 1705, 1706, 1719, 1729, 1733, 1746, 1753,
    1758, 1770, 1776, 1782, 1791
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_3_2_6 : fk_3_2_6.all (checkFermatItem 1792 800 3 2) = true := by decide

private def fk_3_2 : List ℕ :=
  fk_3_2_0 ++ fk_3_2_1 ++ fk_3_2_2 ++ fk_3_2_3 ++ fk_3_2_4 ++ fk_3_2_5 ++ fk_3_2_6

private lemma fermat_3_2_all : ∀ x ∈ fk_3_2, checkFermatItem 1792 800 3 2 x = true := by
  have h : fk_3_2.all (checkFermatItem 1792 800 3 2) = true := by
    simp only [fk_3_2, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨fermat_3_2_0, fermat_3_2_1⟩, fermat_3_2_2⟩, fermat_3_2_3⟩, fermat_3_2_4⟩, fermat_3_2_5⟩, fermat_3_2_6⟩
  exact fun x hx => List.all_eq_true.mp h x hx

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma chk_3_2_ok : checkPairAux 1792 3 2 1 ws_3_2 fk_3_2 = true := by decide

set_option maxRecDepth 200000 in
private lemma pair_3_2_not_prime (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 1793) :
    ¬ Nat.Prime (candVal 1792 3 2 k) :=
  checkPairAux_sound 1792 598 800 3 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 1 ws_3_2 fk_3_2
    (by decide) (by decide) chk_3_2_ok fermat_3_2_all k hk1 hk2

private def ws_9_2 : List ℕ :=
  [
    13, 0, 73, 67, 17, 0, 13, 47, 1563391639, 15277, 73, 9781, 13, 0, 129606437, 0,
    167, 19, 13, 1481, 17, 23, 59, 0, 13, 83, 73, 769, 251, 61, 13, 32257,
    157, 80111, 73, 19, 13, 1335023, 0, 337, 317, 601, 13, 23, 97, 827, 11719, 0,
    13, 41332943, 73, 1181, 17, 19, 13, 0, 275911, 9187, 73, 3761, 13, 49240051603, 709, 491,
    52711, 23, 13, 2982817, 17, 67, 424307077, 19, 13, 313, 73, 0, 0, 0, 13, 4019,
    59, 2833, 73, 4194739, 13, 1143179537, 281761, 23, 1103, 19, 13, 1279, 15289, 15461, 1493, 0,
    13, 2339, 73, 47, 17, 647, 13, 2099, 331, 270167, 73, 19, 13, 23, 157, 28183,
    1579, 57193, 13, 16609643, 17, 0, 1019, 317, 13, 463, 73, 182773, 9001, 19, 13, 5091349699,
    251, 853, 73, 23, 13, 424537, 937, 67, 3797, 0, 13, 42982351949, 97, 0, 3679225717, 19,
    13, 47, 73, 2360772809, 17, 61, 13, 487, 3953317, 23, 73, 5651, 13, 1129, 181, 0,
    12979, 19, 13, 0, 17, 0, 1128690379, 18329, 13, 1158133, 73, 10867, 409, 1639153091, 13, 23,
    21191, 0, 73, 19, 13, 31053521, 167, 3109, 0, 233, 13, 42701, 157, 83, 4685689, 47,
    13, 0, 73, 479, 17, 19, 13, 0, 5779, 67, 73, 825397, 13, 10433, 499, 158445307,
    0, 61, 13, 2273, 17, 523, 149, 19, 13, 0, 73, 23, 457, 0, 13, 359,
    1367, 0, 73, 1117, 13, 1613, 83, 233161, 7875793, 19, 13, 8819, 97, 47, 5727149, 1378271,
    13, 23, 73, 887, 17, 62915719, 13, 34683239, 4566484207, 0, 73, 19, 13, 30391, 59, 0,
    23497, 275741, 13, 6328135867, 17, 222493, 0, 23, 13, 0, 73, 67, 2143, 19, 13, 83,
    0, 56843, 73, 463, 13, 317, 251, 751, 1062930311, 2591, 13, 47, 131, 23, 1297, 19,
    13, 2803, 73, 16903, 17, 223, 13, 78017, 977, 64433, 73, 6361, 13, 147100819, 4567, 426863,
    263, 19, 13, 23, 17, 7537, 179, 8014013551, 13, 653, 73, 0, 23035267, 625522151, 13, 129582647,
    0, 389, 73, 19, 13, 0, 0, 0, 251, 23, 13, 3109, 97, 67, 1877, 0,
    13, 0, 73, 0, 17, 19, 13, 1171, 157, 3319, 73, 907, 13, 0, 1033, 23,
    1151, 83, 13, 199718231, 17, 36551, 383, 19, 13, 0, 73, 1187, 2293, 3514891, 13, 419,
    0, 100769, 59, 0, 13, 23, 135411961, 47, 409, 19, 13, 0, 24597919, 3529, 1987, 0,
    13, 313, 73, 4547, 17, 61, 13, 1123, 0, 29221, 73, 19, 13, 13721, 3001, 67,
    32616373, 33403, 13, 80869667, 17, 10129170179, 45901733, 22961, 13, 4273, 73, 769, 0, 19, 13, 67141,
    1057367, 23, 73, 0, 13, 47, 157, 0, 293, 1579889, 13, 0, 59, 463, 11827, 19,
    13, 0, 73, 83, 17, 18844939, 13, 23, 443, 84221, 73, 200363, 13, 14657, 18959, 1549,
    0, 19, 13, 2111, 17, 135349, 0, 2956907, 13, 85781, 73, 0, 85199, 23, 13, 46567,
    787, 67, 73, 19, 13, 3798551441, 35419, 143711, 17352707, 209277617, 13, 0, 83, 1087, 251, 1399,
    13, 1091, 73, 23, 17, 19, 13, 0, 179, 1973, 73, 8237, 13, 481303, 7669, 6842149,
    9098125447, 4721, 13, 2614621, 17, 5305849, 1063, 19, 13, 23, 73, 14731, 59747, 61, 13, 0,
    3533, 47, 73, 223, 13, 83, 181, 593, 49547, 19, 13, 953836633, 97, 1291, 0, 23,
    13, 751, 73, 67, 17, 85971047, 13, 677011, 0, 16673, 73, 19, 13, 1997, 973691, 23426399,
    59, 200191, 13, 1193, 17, 23, 861691, 62662403, 13, 491, 73, 853, 0, 19, 13, 47,
    199, 23473, 73, 727, 13, 100448549, 263, 0, 563, 61, 13, 23, 229, 0, 0, 19,
    13, 1295573011, 73, 0, 17, 359, 13, 463, 2693, 557, 73, 100276411, 13, 30134231, 883, 1153,
    1466389, 19, 13, 0, 17, 67, 541, 83, 13, 27137204389, 59, 769, 0, 47, 13, 0,
    877, 0, 73, 19, 13, 11617, 10697707, 23, 0, 12911, 13, 123853, 97, 0, 1518563, 1787,
    13, 0, 73, 3109, 17, 19, 13, 22114199, 1613, 38569, 73, 939689053, 13, 23, 3052106501, 653,
    83, 601, 13, 59820889, 17, 393671, 0, 19, 13, 233, 73, 47, 31973, 0, 13, 7583,
    157, 6659, 73, 23, 13, 443, 269, 67, 0, 19, 13, 3461, 0, 4493952677, 0, 55457,
    13, 257, 73, 0, 17, 1583, 13, 17631751019, 167, 23, 73, 19, 13, 109913, 63097967, 217747,
    290946979, 61, 13, 11083, 17, 20509, 0, 0, 13, 47, 73, 4012807397, 1447, 19, 13, 23,
    499, 0, 73, 0, 13, 389, 0, 337, 36607, 1987, 13, 61896383, 97, 346939, 59, 19,
    13, 1129, 73, 0, 17, 23, 13, 0, 251, 67, 73, 0, 13, 3943, 157, 523,
    10193, 19, 13, 709769, 17, 18367847, 56963, 47, 13, 3779, 73, 23, 0, 61, 13, 317,
    134989, 1135800493, 73, 19, 13, 0, 199, 1481, 359, 941, 13, 83, 331, 191911, 0, 1850789,
    13, 23, 73, 0, 17, 19, 13, 3109, 59, 0, 73, 751, 13, 0, 13562629, 5471,
    409, 419, 13, 4502245127, 17, 47, 13733775247, 19, 13, 0, 73, 67, 13065361, 0, 13, 2591,
    229, 0, 73, 216919, 13, 1283767, 149, 0, 6219793, 19, 13, 506585831, 97, 23, 2406934091, 5443,
    13, 52711, 73, 468623, 17, 74215087, 13, 2962681, 503, 1624849, 73, 19, 13, 11233215197, 317, 701,
    1042109, 24329, 13, 23, 17, 98597, 1741003349, 2081, 13, 571, 73, 0, 179, 19, 13, 1313597,
    0, 563, 73, 1684169, 13, 2163547, 9467, 828881, 670919, 23, 13, 0, 12190979, 67, 293, 19,
    13, 1303, 73, 947, 17, 61, 13, 827, 0, 3823, 73, 0, 13, 41269, 181, 23,
    20749, 19, 13, 3631, 17, 6949, 83, 379, 13, 0, 73, 463, 59, 22079, 13, 1349287,
    498209, 1035216943, 73, 19, 13, 23, 243953, 4289, 751, 0, 13, 113149, 97, 317, 1663, 0,
    13, 664412647, 73, 6961, 17, 19, 13, 233993, 0, 0, 73, 23, 13, 0, 232457089, 47,
    251, 61, 13, 2903, 17, 338461, 131, 19, 13, 2351, 73, 359, 4375202581, 601, 13, 1783,
    10889, 23, 73, 3527, 13, 428161, 59, 907, 1123, 19, 13, 0, 199, 39119, 5641, 223,
    13, 0, 73, 0, 17, 653, 13, 23, 83, 0, 73, 19, 13, 47, 7621, 0,
    22189, 953, 13, 0, 17, 853, 16661, 0, 13, 54001, 73, 769, 317, 19, 13, 0,
    87373997, 67, 73, 12491, 13, 12619, 3083, 11593, 569, 6829, 13, 4363, 97, 0, 0, 19,
    13, 83, 73, 23, 17, 4969873, 13, 0, 60703, 0, 73, 47, 13, 10806377, 179, 0,
    0, 19, 13, 0, 17, 751, 0, 883, 13, 23, 73, 1613, 62617, 25033, 13, 0,
    3019, 61211, 73, 19, 13, 463, 157, 337, 0, 61, 13, 6449, 128629, 10939, 33857, 23,
    13, 0, 73, 67, 17, 19, 13, 609803, 131, 47, 59, 317, 13, 21139, 937, 3109,
    0, 0, 13, 1217, 17, 23, 251, 19, 13, 17817253, 73, 13967, 2237, 3797, 13, 102667,
    1665841, 0, 73, 83, 13, 0, 331, 0, 238201, 19, 13, 23, 97, 0, 149, 443,
    13, 2953, 73, 577, 17, 61, 13, 47, 0, 233, 73, 19, 13, 3677, 359, 12239,
    0, 23, 13, 487, 17, 67, 31151689, 73613, 13, 887, 73, 576533, 83, 19, 13, 17123,
    1019, 339517, 73, 0, 13, 557, 0, 23, 678253, 0, 13, 0, 0, 127921, 895872077, 19,
    13, 35527, 73, 2789, 17, 47, 13, 90403981, 227561, 0, 73, 0, 13, 23, 0, 0,
    21059, 19, 13, 3837901, 17, 83, 0, 0, 13, 415097, 73, 769, 16445047, 223, 13, 600307,
    4673, 257, 73, 19, 13, 2411, 1103, 67, 409, 16227137737, 13, 0, 97, 3089, 269, 463,
    13, 87317, 73, 47, 17, 19, 13, 6817589, 0, 23, 73, 0, 13, 1493, 83, 3767,
    2468885963, 0, 13, 3109, 17, 40826087, 0, 19, 13, 317, 73, 41491, 251, 61, 13, 23,
    7767152639, 0, 73, 642087991, 13, 0, 181, 4707691277, 59, 19, 13, 0, 6689, 0, 2671, 10735913,
    13, 47, 73, 0, 17, 23, 13, 83, 229, 67, 73, 19, 13, 0, 545087, 0,
    0, 379, 13, 103099, 17, 743, 2521, 1307, 13, 2473, 73, 23, 0, 19, 13, 751,
    157, 2113, 73, 50047, 13, 1129, 0, 1979, 96534847, 61, 13, 653, 97, 0, 0, 19,
    13, 23, 59, 5879, 17, 0, 13, 156329, 317, 3023, 73, 0, 13, 0, 0, 19447,
    1301, 19, 13, 1733, 17, 2591, 3213979, 23, 13, 313, 73, 67, 131, 0, 13, 1559,
    251, 78301, 73, 19, 13, 1543, 0, 0, 2617, 83, 13, 0, 947, 23, 544367, 1117,
    13, 233, 73, 38851, 17, 19, 13, 3041947679, 199, 463, 73, 23161841, 13, 0, 157, 2141,
    1277, 1367893, 13, 23, 17, 0, 3917, 19, 13, 1279, 73, 769, 2016297109, 0, 13, 1987,
    2816263, 0, 73, 8933, 13, 7547191, 1033, 317, 0, 19, 13, 47, 97, 67, 479, 0,
    13, 647, 73, 0, 17, 0, 13, 0, 11648597, 0, 73, 19, 13, 0, 2999, 23,
    0, 61, 13, 563, 17, 0, 59, 151357, 13, 0, 73, 83, 25429751, 19, 13, 119869,
    331, 242647, 73, 212423, 13, 23, 0, 541699, 29859283, 47, 13, 0, 157, 21122659, 1613, 19,
    13, 257, 73, 793843, 17, 94229, 13, 0, 20693, 0, 73, 23, 13, 2003, 131, 67,
    1733154823, 19, 13, 0, 17, 0, 317, 10832867, 13, 7433, 73, 0, 857, 61, 13, 0,
    59, 23, 73, 19, 13, 32119, 251, 47, 0, 0, 13, 10408858177, 97, 389, 0, 123479,
    13, 27084721, 73, 1619, 17, 19, 13, 23, 95860027, 111299483, 73, 1481, 13, 83, 1151, 279007,
    383, 20327, 13, 463, 17, 23282263, 167, 19, 13, 1123, 73, 3109, 1787, 23, 13, 0,
    0, 67, 73, 0, 13, 47, 33655513, 1637, 251, 19, 13, 701, 0, 491, 331, 10651,
    13, 12281666503, 73, 23, 17, 317, 13, 5212171, 3229, 443, 73, 19, 13, 1187, 199, 0,
    95549, 12497, 13, 907, 17, 1572589, 0, 0, 13, 23, 73, 769, 1063, 19, 13, 1613593,
    569, 0, 73, 47, 13, 1583899, 1523, 0, 2591, 233, 13, 8053, 97, 0, 1297, 19,
    13, 397037, 73, 67, 17, 61, 13, 1777, 157, 0, 73, 789577, 13, 7549, 181, 0,
    409, 19, 13, 4127, 17, 23, 45673, 0, 13, 487, 73, 2131, 124529, 709537, 13, 0,
    186928331, 47, 73, 19, 13, 419, 461, 293831, 83, 223, 13, 23, 251, 479, 7669, 24683,
    13, 313, 73, 5821, 17, 19, 13, 32831, 23117, 11317, 73, 379, 13, 13093, 59, 0,
    6369619, 23, 13, 23677, 17, 67, 659, 19, 13, 18301, 73, 263651, 0, 463, 13, 47,
    7981630633, 83, 73, 882851, 13, 24443, 157, 23, 114889, 19, 13, 11739098797, 97, 363236177, 251, 1571,
    13, 293099, 73, 577, 17, 0, 13, 0, 388187, 21701, 73, 19, 13, 23, 149, 3167,
    0, 257, 13, 317, 17, 941, 1996879, 593, 13, 16417, 73, 5279, 5614789, 19, 13, 1871,
    229, 810401, 73, 23, 13, 77641, 0, 67, 1363447, 2341, 13, 124337, 938747, 0, 2492239, 19,
    13, 2267, 73, 3307, 17, 7138697, 13, 2033401, 1258754779, 23, 73, 1193, 13, 54735841, 1259, 1153,
    509, 19, 13, 83, 17, 1933925249, 1295191, 0, 13, 5683291, 73, 47, 0, 1354957, 13, 23,
    146547851, 0, 59, 19, 13, 4129, 443, 29137, 198677771, 61, 13, 4517, 97, 2001110359, 1320055159, 16633,
    13, 26251, 73, 523, 17, 19, 13, 6143, 1855599547, 67, 73, 105151234081, 13, 81047, 0, 5581,
    4337
  ]

private def fk_9_2_0 : List ℕ :=
  [
    2, 6, 14, 16, 24, 39, 48, 56, 76, 77, 78, 96, 118, 138, 142,
    160, 164, 166, 178, 185, 194, 200, 209, 218, 222, 226, 250, 256, 263, 266
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_0 : fk_9_2_0.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_1 : List ℕ :=
  [
    273, 316, 321, 326, 327, 328, 336, 338, 340, 350, 362, 369, 372, 380, 384,
    393, 413, 420, 424, 428, 434, 449, 455, 460, 476, 488, 512, 527, 537, 557
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_1 : fk_9_2_1.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_2 : List ℕ :=
  [
    568, 574, 575, 580, 596, 605, 608, 610, 617, 622, 626, 647, 654, 665, 669,
    671, 676, 695, 696, 706, 708, 711, 724, 728, 732, 749, 758, 767, 772, 778
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_2 : fk_9_2_2.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_3 : List ℕ :=
  [
    782, 794, 798, 802, 808, 844, 849, 860, 873, 876, 890, 906, 912, 921, 922,
    926, 956, 962, 964, 970, 976, 980, 984, 992, 1006, 1007, 1016, 1018, 1024, 1025
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_3 : fk_9_2_3.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_4 : List ℕ :=
  [
    1028, 1031, 1040, 1049, 1058, 1073, 1074, 1090, 1094, 1096, 1102, 1113, 1121, 1140, 1143,
    1146, 1148, 1149, 1162, 1164, 1167, 1168, 1175, 1176, 1196, 1209, 1212, 1218, 1223, 1234
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_4 : fk_9_2_4.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_5 : List ℕ :=
  [
    1238, 1244, 1246, 1252, 1262, 1264, 1265, 1277, 1287, 1294, 1295, 1302, 1308, 1310, 1311,
    1326, 1335, 1336, 1340, 1358, 1366, 1374, 1378, 1385, 1392, 1396, 1398, 1400, 1402, 1406
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_5 : fk_9_2_5.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_6 : List ℕ :=
  [
    1409, 1414, 1418, 1431, 1436, 1448, 1450, 1460, 1462, 1468, 1472, 1481, 1482, 1487, 1520,
    1521, 1524, 1533, 1552, 1559, 1560, 1570, 1576, 1582, 1594, 1600, 1608, 1616, 1648, 1661
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_6 : fk_9_2_6.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2_7 : List ℕ :=
  [
    1686, 1688, 1697, 1719, 1726, 1752, 1757, 1762, 1791
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma fermat_9_2_7 : fk_9_2_7.all (checkFermatItem 1792 800 9 2) = true := by decide

private def fk_9_2 : List ℕ :=
  fk_9_2_0 ++ fk_9_2_1 ++ fk_9_2_2 ++ fk_9_2_3 ++ fk_9_2_4 ++ fk_9_2_5 ++ fk_9_2_6 ++ fk_9_2_7

private lemma fermat_9_2_all : ∀ x ∈ fk_9_2, checkFermatItem 1792 800 9 2 x = true := by
  have h : fk_9_2.all (checkFermatItem 1792 800 9 2) = true := by
    simp only [fk_9_2, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨fermat_9_2_0, fermat_9_2_1⟩, fermat_9_2_2⟩, fermat_9_2_3⟩, fermat_9_2_4⟩, fermat_9_2_5⟩, fermat_9_2_6⟩, fermat_9_2_7⟩
  exact fun x hx => List.all_eq_true.mp h x hx

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma chk_9_2_ok : checkPairAux 1792 9 2 1 ws_9_2 fk_9_2 = true := by decide

set_option maxRecDepth 200000 in
private lemma pair_9_2_not_prime (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 1793) :
    ¬ Nat.Prime (candVal 1792 9 2 k) :=
  checkPairAux_sound 1792 598 800 9 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 1 ws_9_2 fk_9_2
    (by decide) (by decide) chk_9_2_ok fermat_9_2_all k hk1 hk2


private lemma ten_pow_mod3 (k : ℕ) : (10 ^ k) % 3 = 1 := by
  have h : 10 ^ k ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
  simpa [Nat.ModEq] using h

private lemma not_prime_mod2 (N b d k p : ℕ) (hp : Nat.Prime p) (hp_ge : 10 ≤ p)
    (hb : b % 2 = 0) (hk : 1 ≤ k) (heq : p + d * 10 ^ k = (10 ^ (N + 1) / 9) * 20 + b) : False := by
  have h10k : 2 ∣ d * 10 ^ k := dvd_mul_of_dvd_right (dvd_pow (by decide) (by omega)) d
  have hrhs : 2 ∣ (10 ^ (N + 1) / 9) * 20 + b :=
    Nat.dvd_add (dvd_mul_of_dvd_right (by decide) _) (Nat.dvd_of_mod_eq_zero hb)
  have hdvd2 : 2 ∣ p := (Nat.dvd_add_left h10k).mp (heq ▸ hrhs)
  rcases hp.eq_one_or_self_of_dvd 2 hdvd2 with h | h <;> omega

private lemma not_prime_mod5 (N d k p : ℕ) (hp : Nat.Prime p) (hp_ge : 10 ≤ p)
    (hk : 1 ≤ k) (heq : p + d * 10 ^ k = (10 ^ (N + 1) / 9) * 20 + 5) : False := by
  have h10k : 5 ∣ d * 10 ^ k := dvd_mul_of_dvd_right (dvd_pow (by decide) (by omega)) d
  have hrhs : 5 ∣ (10 ^ (N + 1) / 9) * 20 + 5 :=
    Nat.dvd_add (dvd_mul_of_dvd_right (by decide) _) (dvd_refl 5)
  have hdvd5 : 5 ∣ p := (Nat.dvd_add_left h10k).mp (heq ▸ hrhs)
  rcases hp.eq_one_or_self_of_dvd 5 hdvd5 with h | h <;> omega

private lemma not_prime_mod3 (N b d k p : ℕ) (hp : Nat.Prime p) (hp_ge : 10 ≤ p)
    (hN3 : (N + 1) % 3 = 2) (hbd : (4 + b) % 3 = d % 3)
    (heq : p + d * 10 ^ k = (10 ^ (N + 1) / 9) * 20 + b) : False := by
  have hdiv : (10 ^ (N + 1) / 9) % 3 = 2 := by
    rw [ten_pow_div9_mod3 (N + 1), hN3]
  have hpow : (10 ^ k) % 3 = 1 := ten_pow_mod3 k
  set q := 10 ^ (N + 1) / 9
  set t := 10 ^ k
  have hmod : p % 3 = 0 := by
    have hmul : (q * 20 + b) % 3 = (2 * 2 + b) % 3 := by
      have : q * 20 + b ≡ 2 * 2 + b [MOD 3] :=
        ((show q ≡ 2 [MOD 3] from hdiv).mul (by decide)).add_right b
      simpa [Nat.ModEq] using this
    have hdt : (d * t) % 3 = d % 3 := by
      have : d * t ≡ d * 1 [MOD 3] := (Nat.ModEq.refl d).mul hpow
      simpa [Nat.ModEq] using this
    have heq_mod : (p + d * t) % 3 = (q * 20 + b) % 3 := congrArg (· % 3) heq
    rw [Nat.add_mod, hdt, hmul] at heq_mod
    omega
  have hdvd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd 3 hdvd3 with h | h <;> omega

private lemma disproof_at (N p : ℕ) (hN : 1 ≤ N) (hN3 : (N + 1) % 3 = 2)
    (hp : Nat.Prime p)
    (hspec : ∃ b k c : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ N + 1 ∧ c < 2 ∧
      p + (2 - c) * 10 ^ k = (10 ^ (N + 1) / 9) * 20 + b)
    (h11 : ∀ k, 1 ≤ k → k ≤ N + 1 → ¬ Nat.Prime (candVal N 1 1 k))
    (h32 : ∀ k, 1 ≤ k → k ≤ N + 1 → ¬ Nat.Prime (candVal N 3 2 k))
    (h71 : ∀ k, 1 ≤ k → k ≤ N + 1 → ¬ Nat.Prime (candVal N 7 1 k))
    (h92 : ∀ k, 1 ≤ k → k ≤ N + 1 → ¬ Nat.Prime (candVal N 9 2 k)) : False := by
  rcases hspec with ⟨b, k, c, hb1, hb9, hk1, hk2, hc, heq⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · have hbounds := candVal_bounds N b 2 k hb1 hb9 (by decide) (by decide) hk1 hk2
    have hp_cand : p = candVal N b 2 k := by
      rw [candVal_eq]
      exact eq_tsub_of_add_eq heq
    have hp_ge : 10 ≤ p := by
      have h10 : 10 ≤ 10 ^ N := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hN)
      rw [hp_cand]
      exact le_trans h10 hbounds.1
    interval_cases b
    · exact not_prime_mod3 N 1 2 k p hp hp_ge hN3 (by decide) heq
    · exact not_prime_mod2 N 2 2 k p hp hp_ge (by decide) hk1 heq
    · exact h32 k hk1 hk2 (hp_cand ▸ hp)
    · exact not_prime_mod2 N 4 2 k p hp hp_ge (by decide) hk1 heq
    · exact not_prime_mod5 N 2 k p hp hp_ge hk1 heq
    · exact not_prime_mod2 N 6 2 k p hp hp_ge (by decide) hk1 heq
    · exact not_prime_mod3 N 7 2 k p hp hp_ge hN3 (by decide) heq
    · exact not_prime_mod2 N 8 2 k p hp hp_ge (by decide) hk1 heq
    · exact h92 k hk1 hk2 (hp_cand ▸ hp)
  · have hbounds := candVal_bounds N b 1 k hb1 hb9 (by decide) (by decide) hk1 hk2
    have hp_cand : p = candVal N b 1 k := by
      rw [candVal_eq]
      exact eq_tsub_of_add_eq heq
    have hp_ge : 10 ≤ p := by
      have h10 : 10 ≤ 10 ^ N := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hN)
      rw [hp_cand]
      exact le_trans h10 hbounds.1
    interval_cases b
    · exact h11 k hk1 hk2 (hp_cand ▸ hp)
    · exact not_prime_mod2 N 2 1 k p hp hp_ge (by decide) hk1 heq
    · exact not_prime_mod3 N 3 1 k p hp hp_ge hN3 (by decide) heq
    · exact not_prime_mod2 N 4 1 k p hp hp_ge (by decide) hk1 heq
    · exact not_prime_mod5 N 1 k p hp hp_ge hk1 heq
    · exact not_prime_mod2 N 6 1 k p hp hp_ge (by decide) hk1 heq
    · exact h71 k hk1 hk2 (hp_cand ▸ hp)
    · exact not_prime_mod2 N 8 1 k p hp hp_ge (by decide) hk1 heq
    · exact not_prime_mod3 N 9 1 k p hp hp_ge hN3 (by decide) heq

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a037057.main) := by
  intro hmain
  rcases exists_least_prime_1792 with ⟨p, hp_least⟩
  exact disproof_at 1792 p (by decide) (by decide) hp_least.1 (hmain 1792 p (by decide) hp_least)
    pair_1_1_not_prime pair_3_2_not_prime pair_7_1_not_prime pair_9_2_not_prime
