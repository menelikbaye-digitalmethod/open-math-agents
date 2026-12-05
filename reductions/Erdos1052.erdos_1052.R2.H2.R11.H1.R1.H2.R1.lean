import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

/-!
# Higher Fermat Height Exclusions `h ∈ {55, 58, 63, 73, 77}` and Height-Parity Split at `c = 3 ^ 13`

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H2` (`20 ≤ h`, `a = 2 ^ h`,
`h ∉ {21, 23, 30, 32, 36, 38, 39}` at `c = 3 ^ 13`) by unconditionally eliminating five higher
Fermat heights `h ∈ {55, 58, 63, 73, 77}` via kernel-verified iterated squaring (`iterSqMod`)
and Lucas primality certificates:
- `h = 55`: `4179340454199820289 ∣ F_55` forces `5 ∈ P`, colliding with `F`;
- `h = 58`: `219055085875300925441 ∣ F_58` forces `139 ∈ P`, `5 ∈ P`, colliding with `F`;
- `h = 63`: `1328165573307087716353 ∣ F_63` forces `73 ∈ P`, `37 ∈ P`, `19 ∈ P`, colliding with `F`;
- `h = 73`: `188894659314785808547841 ∣ F_73` with `7 ^ 2 ∣ p + 1` contradicts squarefreeness;
- `h = 77`: `256896736668108699625062401 ∣ F_77` with `11 ^ 2 ∣ p + 1` contradicts squarefreeness;
then splitting surviving Fermat heights into `Even (a.factorization 2)` (`H1`) and
`Odd (a.factorization 2)` (`H2`, `25 ≤ h`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R1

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

private theorem pr_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  refine lucas_primality 4179340454199820289 ((3 : ℕ) : ZMod 4179340454199820289) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 4179340454199820289) (g := 3) (k := 90) (by decide) (by decide +kernel)
  · have e : 4179340454199820289 - 1 = ([2 ^ 57, 29 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4179340454199820289) (g := 3) (e := (4179340454199820289 - 1) / 2) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4179340454199820289) (g := 3) (e := (4179340454199820289 - 1) / 29) (k := 90) (by decide) (by decide +kernel)

private theorem pr_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  refine lucas_primality 219055085875300925441 ((3 : ℕ) : ZMod 219055085875300925441) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 219055085875300925441) (g := 3) (k := 90) (by decide) (by decide +kernel)
  · have e : 219055085875300925441 - 1 = ([2 ^ 61, 5 ^ 1, 19 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 219055085875300925441) (g := 3) (e := (219055085875300925441 - 1) / 2) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 219055085875300925441) (g := 3) (e := (219055085875300925441 - 1) / 5) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 219055085875300925441) (g := 3) (e := (219055085875300925441 - 1) / 19) (k := 90) (by decide) (by decide +kernel)

private theorem pr_1328165573307087716353 : Nat.Prime 1328165573307087716353 := by
  refine lucas_primality 1328165573307087716353 ((7 : ℕ) : ZMod 1328165573307087716353) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1328165573307087716353) (g := 7) (k := 90) (by decide) (by decide +kernel)
  · have e : 1328165573307087716353 - 1 = ([2 ^ 67, 3 ^ 2] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1328165573307087716353) (g := 7) (e := (1328165573307087716353 - 1) / 2) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1328165573307087716353) (g := 7) (e := (1328165573307087716353 - 1) / 3) (k := 90) (by decide) (by decide +kernel)

private theorem pr_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  refine lucas_primality 188894659314785808547841 ((3 : ℕ) : ZMod 188894659314785808547841) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 188894659314785808547841) (g := 3) (k := 90) (by decide) (by decide +kernel)
  · have e : 188894659314785808547841 - 1 = ([2 ^ 75, 5 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 188894659314785808547841) (g := 3) (e := (188894659314785808547841 - 1) / 2) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 188894659314785808547841) (g := 3) (e := (188894659314785808547841 - 1) / 5) (k := 90) (by decide) (by decide +kernel)

private theorem pr_256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  refine lucas_primality 256896736668108699625062401 ((3 : ℕ) : ZMod 256896736668108699625062401) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 256896736668108699625062401) (g := 3) (k := 90) (by decide) (by decide +kernel)
  · have e : 256896736668108699625062401 - 1 = ([2 ^ 79, 5 ^ 2, 17 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 256896736668108699625062401) (g := 3) (e := (256896736668108699625062401 - 1) / 2) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 256896736668108699625062401) (g := 3) (e := (256896736668108699625062401 - 1) / 5) (k := 90) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 256896736668108699625062401) (g := 3) (e := (256896736668108699625062401 - 1) / 17) (k := 90) (by decide) (by decide +kernel)

private theorem not_dvd_19683 {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) : ¬ r ∣ 19683 := by
  intro hd
  have hpow : r ∣ 3 ^ 9 := by simpa using hd
  exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hpow))

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (not_dvd_19683 hr hr3 hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem no_sq_lhs {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r * r ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : False := by
  have hrP : r ∈ P := force_in_P hpP hnat hr hr2 hr3 ((dvd_mul_right r r).trans hd)
  rw [hnat, ← Finset.mul_prod_erase P (fun q => q) hrP, mul_left_comm] at hd
  have h1 : r ∣ 2 ^ (a + 1) * 19683 * ∏ q ∈ P.erase r, q :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp h1 with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact not_dvd_19683 hr hr3 hc
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hpP q (Finset.mem_of_mem_erase hq)).1).mp hrq
    exact (Finset.ne_of_mem_erase hq) heq.symm

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hr3 ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem no_sq_shift {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r * r ∣ q + 1) : False :=
  no_sq_lhs hpP hnat hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem fermat_new_sieve {a : ℕ} {P : Finset ℕ}
    (ha_eq : a = 2 ^ a.factorization 2)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    a.factorization 2 ∉ ({55, 58, 63, 73, 77} : Finset ℕ) := by
  intro hh_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
  rcases hh_in with hh_case | hh_case | hh_case | hh_case | hh_case
  · have hd0 : 4179340454199820289 ∣ 2 ^ (2 ^ 55) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 4179340454199820289 ∈ P := seed_dvd_in_P hpP hnat pr_4179340454199820289 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have hd0 : 219055085875300925441 ∣ 2 ^ (2 ^ 58) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 219055085875300925441 ∈ P := seed_dvd_in_P hpP hnat pr_219055085875300925441 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 139 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have hd0 : 1328165573307087716353 ∣ 2 ^ (2 ^ 63) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 1328165573307087716353 ∈ P := seed_dvd_in_P hpP hnat pr_1328165573307087716353 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact hd0)
    have c1 : 73 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 37 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    have c3 : 19 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 19 c3 (by decide)
  · have hd0 : 188894659314785808547841 ∣ 2 ^ (2 ^ 73) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 188894659314785808547841 ∈ P := seed_dvd_in_P hpP hnat pr_188894659314785808547841 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact hd0)
    exact no_sq_shift hpP hnat c0 (r := 7) (by norm_num) (by decide) (by decide) (by norm_num)
  · have hd0 : 256896736668108699625062401 ∣ 2 ^ (2 ^ 77) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 256896736668108699625062401 ∈ P := seed_dvd_in_P hpP hnat pr_256896736668108699625062401 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact hd0)
    exact no_sq_shift hpP hnat c0 (r := 11) (by norm_num) (by decide) (by decide) (by norm_num)

/-- Surviving even-height Fermat binary exponents (`20 ≤ h`, `Even h`, `h ∉ {30, 32, 36, 38, 58}`) at `c = 3 ^ 13`. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 13
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    Even (a.factorization 2) ∧ a = 2 ^ a.factorization 2 ∧ 20 ≤ a.factorization 2 ∧
    a.factorization 2 ∉ ({30, 32, 36, 38, 58} : Finset ℕ) ∧
    5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving odd-height Fermat binary exponents (`25 ≤ h`, `Odd h`, `h ∉ {39, 55, 63, 73, 77}`) at `c = 3 ^ 13`. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 13
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    Odd (a.factorization 2) ∧ a = 2 ^ a.factorization 2 ∧ 25 ≤ a.factorization 2 ∧
    a.factorization 2 ∉ ({39, 55, 63, 73, 77} : Finset ℕ) ∧
    5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨ha_pow, hh20, hold, ha5, S, hScard, hSsub, hpS, E⟩
  obtain ⟨P, _, hgood, hnat, _, _⟩ := Core1594323Seed.of_test (by omega : 0 < a) hpS E
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hgood q hq).1, (hgood q hq).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ) :=
    fun q hq => (hgood q hq).2.2
  have hnew := fermat_new_sieve ha_pow hpP hinel hnat
  rcases Nat.even_or_odd (a.factorization 2) with hev | hodd
  · refine Or.inl ⟨hev, ha_pow, hh20, ?_, ha5, S, hScard, hSsub, hpS, E⟩
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact hold (by simp [hm])
    · exact hold (by simp [hm])
    · exact hold (by simp [hm])
    · exact hold (by simp [hm])
    · exact hnew (by simp [hm])
  · have hh25 : 25 ≤ a.factorization 2 := by
      have hm2 : a.factorization 2 % 2 = 1 := Nat.odd_iff.mp hodd
      by_contra! hlt25
      have hcases : a.factorization 2 ∈ ({21, 23} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
      rcases hcases with c | c <;> exact hold (by simp [c])
    refine Or.inr ⟨hodd, ha_pow, hh25, ?_, ha5, S, hScard, hSsub, hpS, E⟩
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact hold (by simp [hm])
    · exact hnew (by simp [hm])
    · exact hnew (by simp [hm])
    · exact hnew (by simp [hm])
    · exact hnew (by simp [hm])

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R1
