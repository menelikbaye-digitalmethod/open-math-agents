import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

/-!
# Higher Fermat Height Exclusions `h ∈ {32, 36, 38, 39}` and Height-Parity Split at `c = 3 ^ 7 * 139 ^ 2`

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H3` (`14 ≤ h`, `a = 2 ^ h`,
`h ∉ {15, 16, 17, 18, 19, 21, 23, 30}` at `c = 3 ^ 7 * 139 ^ 2`) by unconditionally eliminating
four additional Fermat heights `h ∈ {32, 36, 38, 39}` using kernel-verified iterated squaring
(`iterSqMod`) and Lucas primality certificates:
- `h = 32`: `25409026523137 ∣ F_32` forces `25409026523137 ∈ P`, `12704513261569 ∈ P`, `5 ∈ P`,
  colliding with `F = {3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661}`;
- `h = 36`: `2748779069441 ∣ F_36` forces `2748779069441 ∈ P`, `23 ∈ P`, colliding with `F`;
- `h = 38`: `2917004348489729 ∣ F_38` forces `2917004348489729 ∈ P`, `5 ∈ P`, colliding with `F`;
- `h = 39`: `46179488366593 ∣ F_39` forces `46179488366593 ∈ P`, `1012463 ∈ P`, `79 ∈ P`, `5 ∈ P`,
  colliding with `F`;
then splitting surviving Fermat heights into `Even (a.factorization 2)` (`H1`, beginning at
`h ∈ {14, 20, 22, 24, ...}`) and `Odd (a.factorization 2)` (`H2`, beginning at `h = 25`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R1

open scoped BigOperators

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := powModFuel k ((b * b) % p) (e / 2) p
    if e % 2 = 1 then (b * half) % p else half

private theorem powModFuel_zmod (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k →
    ((powModFuel k b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e
  | 0, b, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | k + 1, b, e, he => by
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powModFuel_zmod p k ((b * b) % p) (e / 2) he2
    have hbb : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) ^ 2 := by simp [sq]
    rw [hbb, ← pow_mul] at ih
    dsimp [powModFuel]
    split_ifs with hodd
    · simp only [ZMod.natCast_mod, Nat.cast_mul, ih]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, mul_comm]
    · rw [ih]; congr 1; omega

private theorem pow_mod_eq_one {p g k : ℕ} (hlt : p - 1 < 2 ^ k)
    (hmod : powModFuel k g (p - 1) p = 1 % p) : (g : ZMod p) ^ (p - 1) = 1 := by
  have hz := powModFuel_zmod p k g (p - 1) hlt
  rw [hmod] at hz
  simpa using hz.symm

private theorem pow_mod_ne_one {p g e k : ℕ} (hlt : e < 2 ^ k)
    (hmod : powModFuel k g e p % p ≠ 1 % p) : (g : ZMod p) ^ e ≠ 1 := by
  intro heq
  apply hmod
  have hz := (powModFuel_zmod p k g e hlt).trans heq
  have hz' : ((powModFuel k g e p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hz
  exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hz'

private def iterSqMod (p : ℕ) : ℕ → ℕ
  | 0 => 2 % p
  | k + 1 => (iterSqMod p k * iterSqMod p k) % p

private theorem two_pow_two_pow_mod (p : ℕ) : ∀ k : ℕ, (2 ^ (2 ^ k)) % p = iterSqMod p k % p
  | 0 => by simp [iterSqMod]
  | k + 1 => by
    have ih := two_pow_two_pow_mod p k
    have hexp : 2 ^ (2 ^ (k + 1)) = (2 ^ (2 ^ k)) * (2 ^ (2 ^ k)) := by
      rw [pow_succ, pow_mul, sq]
    rw [hexp, Nat.mul_mod, ih, ← Nat.mul_mod]
    simp [iterSqMod]

private theorem fermat_dvd_of_iterSqMod {p h : ℕ} (hchk : (iterSqMod p h + 1) % p = 0) :
    p ∣ 2 ^ (2 ^ h) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_two_pow_mod p h]
  simpa [Nat.add_mod] using hchk

private theorem pr_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 ((3 : ℕ) : ZMod 2748779069441) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2748779069441) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 2748779069441 - 1 = ([2 ^ 39, 5 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2748779069441) (g := 3) (e := (2748779069441 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2748779069441) (g := 3) (e := (2748779069441 - 1) / 5) (k := 55) (by decide) (by decide +kernel)

private theorem pr_12704513261569 : Nat.Prime 12704513261569 := by
  refine lucas_primality 12704513261569 ((11 : ℕ) : ZMod 12704513261569) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 12704513261569) (g := 11) (k := 55) (by decide) (by decide +kernel)
  · have e : 12704513261569 - 1 = ([2 ^ 33, 3 ^ 1, 17 ^ 1, 29 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 29) (k := 55) (by decide) (by decide +kernel)

private theorem pr_25409026523137 : Nat.Prime 25409026523137 := by
  refine lucas_primality 25409026523137 ((5 : ℕ) : ZMod 25409026523137) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 25409026523137) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 25409026523137 - 1 = ([2 ^ 34, 3 ^ 1, 17 ^ 1, 29 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 29) (k := 55) (by decide) (by decide +kernel)

private theorem pr_2917004348489729 : Nat.Prime 2917004348489729 := by
  refine lucas_primality 2917004348489729 ((3 : ℕ) : ZMod 2917004348489729) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2917004348489729) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 2917004348489729 - 1 = ([2 ^ 40, 7 ^ 1, 379 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2917004348489729) (g := 3) (e := (2917004348489729 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2917004348489729) (g := 3) (e := (2917004348489729 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2917004348489729) (g := 3) (e := (2917004348489729 - 1) / 379) (k := 55) (by decide) (by decide +kernel)

private theorem pr_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 ((11 : ℕ) : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 46179488366593) (g := 11) (k := 55) (by decide) (by decide +kernel)
  · have e : 46179488366593 - 1 = ([2 ^ 41, 3 ^ 1, 7 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 46179488366593) (g := 11) (e := (46179488366593 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 46179488366593) (g := 11) (e := (46179488366593 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 46179488366593) (g := 11) (e := (46179488366593 - 1) / 7) (k := 55) (by decide) (by decide +kernel)

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (hrd hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem fermat_new_sieve {a : ℕ} {P : Finset ℕ}
    (ha_eq : a = 2 ^ a.factorization 2)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    a.factorization 2 ∉ ({32, 36, 38, 39} : Finset ℕ) := by
  intro hh_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
  rcases hh_in with hh_case | hh_case | hh_case | hh_case
  · have hd0 : 25409026523137 ∣ 2 ^ (2 ^ 32) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 25409026523137 ∈ P := seed_dvd_in_P hpP hnat pr_25409026523137 (by decide) (by norm_num) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 12704513261569 ∈ P := shift_in_P hpP hnat c0 pr_12704513261569 (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have hd0 : 2748779069441 ∣ 2 ^ (2 ^ 36) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 2748779069441 ∈ P := seed_dvd_in_P hpP hnat pr_2748779069441 (by decide) (by norm_num) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 23 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 23 c1 (by decide)
  · have hd0 : 2917004348489729 ∣ 2 ^ (2 ^ 38) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 2917004348489729 ∈ P := seed_dvd_in_P hpP hnat pr_2917004348489729 (by decide) (by norm_num) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have hd0 : 46179488366593 ∣ 2 ^ (2 ^ 39) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 46179488366593 ∈ P := seed_dvd_in_P hpP hnat pr_46179488366593 (by decide) (by norm_num) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 1012463 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 79 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c3 (by decide)

/-- Surviving even-height Fermat binary exponents (`14 ≤ h`, `Even h`, `h ∉ {16, 18, 30, 32, 36, 38}`) at `c = 3 ^ 7 * 139 ^ 2`. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    Even (a.factorization 2) ∧ 14 ≤ a.factorization 2 ∧ a = 2 ^ a.factorization 2 ∧
    a.factorization 2 ∉ ({16, 18, 30, 32, 36, 38} : Finset ℕ) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving odd-height Fermat binary exponents (`25 ≤ h`, `Odd h`, `h ≠ 39`) at `c = 3 ^ 7 * 139 ^ 2`. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    Odd (a.factorization 2) ∧ 25 ≤ a.factorization 2 ∧ a = 2 ^ a.factorization 2 ∧
    a.factorization 2 ≠ 39 ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H3 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨hh14, ha_pow, hold, S, hScard, hSsub, hpS, E⟩
  have ha_pos : 0 < a := by rw [ha_pow]; positivity
  obtain ⟨hpr, hout, heq⟩ := Core42255027.balance_of_test ha_pos hpS E
  have hp_core : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := fun q h => by
    have hh := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact ⟨(hpr q h).1, (hpr q h).2, hh⟩
  obtain ⟨_, _, hrest, hnat, _, _⟩ := Core3139Seed.residual ha_pos hp_core heq
  set P := S \ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hrest q h).1, (hrest q h).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ) := fun q h => by
    obtain ⟨_, _, h3', h139', hF⟩ := hrest q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hF ⊢
    tauto
  have hnew := fermat_new_sieve ha_pow hpP hinel hnat
  rcases Nat.even_or_odd (a.factorization 2) with hev | hodd
  · refine Or.inl ⟨hev, hh14, ha_pow, ?_, S, hScard, hSsub, hpS, E⟩
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm | hm
    · exact hold (by simp [hm])
    · exact hold (by simp [hm])
    · exact hold (by simp [hm])
    · exact hnew (by simp [hm])
    · exact hnew (by simp [hm])
    · exact hnew (by simp [hm])
  · have hh25 : 25 ≤ a.factorization 2 := by
      have hm2 : a.factorization 2 % 2 = 1 := Nat.odd_iff.mp hodd
      by_contra! hlt25
      have hcases : a.factorization 2 ∈ ({15, 17, 19, 21, 23} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
      rcases hcases with c | c | c | c | c <;> exact hold (by simp [c])
    have hne39 : a.factorization 2 ≠ 39 := fun hc => hnew (by simp [hc])
    exact Or.inr ⟨hodd, hh25, ha_pow, hne39, S, hScard, hSsub, hpS, E⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R1
