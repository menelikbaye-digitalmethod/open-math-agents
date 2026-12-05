import OMAReductions.R_oeis_a000215_R2_H4_R1

-- Reduction oeis-a000215.R2.H4.R1.H2.R2.
-- Credit: @wesleyfei1. The 24p^k split is inherited from @thepigeonslastflight's R1.

/-!
The two remaining exponent classes for `x = 40 * 7^k` fail already at the necessary
condition `x - 1 ∣ 2^x - 1`. Let `C = 2^(40*7^j) - 1` for `j = 0` or `j = 1`.
The geometric quotient is coprime to `C`, since a common prime would have to be `7`.
Every prime dividing the part of `x - 1` outside `C` has the order of `2` divisible
by `7^(j+1)`, and therefore is `1` modulo `7^(j+1)`. Thus `gcd (x-1) C` must be
`-1` modulo `7^(j+1)`. Explicit modular certificates exclude this residue.
-/

namespace OMA.R_oeis_a000215_R2_H4_R1_H2_R2

open scoped BigOperators

private theorem pow_eq_one_iff_dvd (q e : ℕ) :
    (2 : ZMod q) ^ e = 1 ↔ q ∣ 2 ^ e - 1 := by
  have h : 1 ≤ (2 : ℕ) ^ e := Nat.one_le_two_pow
  rw [← sub_eq_zero, ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub h,
    ZMod.natCast_eq_zero_iff]

private theorem splitGeom (b t : ℕ) (hb : 1 ≤ b) :
    (b - 1) * (∑ i ∈ Finset.range t, b ^ i) = b ^ t - 1 := by
  have h := geom_sum_mul_add (b - 1) t
  rw [Nat.sub_add_cancel hb] at h
  have h' := congrArg (fun n : ℕ => n - 1) h
  simpa [Nat.mul_comm] using h'

private theorem geomCoprime (e s : ℕ) (h7 : ¬ 7 ∣ 2 ^ e - 1) :
    (2 ^ e - 1).Coprime (∑ i ∈ Finset.range (7 ^ s), (2 ^ e) ^ i) := by
  by_contra nh
  obtain ⟨q, hp, hq, ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp nh
  have hbase : ((2 : ℕ) ^ e : ZMod q) = 1 := by
    simpa using (pow_eq_one_iff_dvd q e).mpr hq
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr ht
  simp [Nat.cast_sum, Nat.cast_pow, (show (2 : ZMod q) ^ e = 1 by simpa using hbase)] at hz
  have hq7 := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff (7 ^ s) q).mp (by simpa using hz))
  have eq := (Nat.prime_seven.eq_one_or_self_of_dvd q hq7).resolve_left hp.ne_one
  exact h7 (eq ▸ hq)

private theorem highOrder {q j k : ℕ} (hp : q.Prime)
    (hbig : q ∣ 2 ^ (40 * 7 ^ k) - 1) (hsmall : ¬ q ∣ 2 ^ (40 * 7 ^ j) - 1) :
    7 ^ (j + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod q)
  have hbig' : (2 : ZMod q) ^ (40 * 7 ^ k) = 1 := (pow_eq_one_iff_dvd _ _).2 hbig
  have hsmall' : ¬ d ∣ 40 * 7 ^ j := fun h =>
    hsmall ((pow_eq_one_iff_dvd _ _).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  have hnonzero : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : 40 * 7 ^ k ≠ 0)] at hbig'
    exact zero_ne_one hbig'
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (orderOf_dvd_of_pow_eq_one hbig')
  obtain ⟨s, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_seven).mp hb
  have hjs : j + 1 ≤ s := by
    by_contra! hn
    apply hsmall'
    rw [show d = a * 7 ^ s from hab.symm]
    exact Nat.mul_dvd_mul ha (pow_dvd_pow 7 (by omega))
  have hdiv : 7 ^ (j + 1) ∣ d := by
    rw [show d = a * 7 ^ s from hab.symm]
    exact (pow_dvd_pow 7 hjs).trans (dvd_mul_left _ _)
  exact hdiv.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero))

private theorem modEq_one_prod {m : ℕ} (l : List ℕ)
    (h : ∀ a ∈ l, a ≡ 1 [MOD m]) : l.prod ≡ 1 [MOD m] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa using (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

private theorem haslerGcdCongruence {j k : ℕ} (hjk : j ≤ k)
    (h7 : ¬ 7 ∣ 2 ^ (40 * 7 ^ j) - 1)
    (h : (40 * 7 ^ k - 1) ∣ 2 ^ (40 * 7 ^ k) - 1) :
    Nat.gcd (40 * 7 ^ k - 1) (2 ^ (40 * 7 ^ j) - 1) ≡
      40 * 7 ^ k - 1 [MOD 7 ^ (j + 1)] := by
  let N := 40 * 7 ^ k - 1
  let C := 2 ^ (40 * 7 ^ j) - 1
  let T := ∑ i ∈ Finset.range (7 ^ (k - j)), ((2 : ℕ) ^ (40 * 7 ^ j)) ^ i
  have hx : (40 * 7 ^ j) * 7 ^ (k - j) = 40 * 7 ^ k := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  have hs : C * T = 2 ^ (40 * 7 ^ k) - 1 := by
    dsimp [C, T]
    rw [splitGeom _ _ Nat.one_le_two_pow, ← pow_mul, hx]
  have hc : C.Coprime T := geomCoprime _ _ h7
  have hg : N.gcd C * N.gcd T = N := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (hs ▸ h)
  have hN : N ≠ 0 := by
    have hpos : 0 < (7 : ℕ) ^ k := by positivity
    dsimp [N]
    omega
  have hout : N.gcd T ≡ 1 [MOD 7 ^ (j + 1)] := by
    rw [← Nat.prod_primeFactorsList (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hN)).ne']
    apply modEq_one_prod
    intro q hq
    have hqP := Nat.prime_of_mem_primeFactorsList hq
    have hqT := (Nat.dvd_of_mem_primeFactorsList hq).trans (Nat.gcd_dvd_right N T)
    have hnC : ¬ q ∣ C := fun hd => hqP.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hqT)
    have hdiv : q ∣ 2 ^ (40 * 7 ^ k) - 1 := hs ▸ hqT.trans (dvd_mul_left T C)
    exact (Nat.modEq_iff_dvd' hqP.one_le).mpr (highOrder hqP hdiv hnC) |>.symm
  simpa [hg] using (hout.symm.mul_left (N.gcd C))

private def modExp (a m : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 1 % m else
    let u := modExp a m (n / 2)
    (u * u * (if n % 2 = 0 then 1 else a)) % m
termination_by n
decreasing_by omega

private theorem modExp_spec (a m n : ℕ) : modExp a m n = a ^ n % m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [modExp]
    split
    · simp_all
    · rename_i hn
      have hm : modExp a m (n / 2) ≡ a ^ (n / 2) [MOD m] := by
        rw [ih (n / 2) (by omega)]
        exact Nat.mod_modEq _ _
      have hlast : (if n % 2 = 0 then 1 else a) = a ^ (n % 2) := by
        have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h with h | h <;> simp [h]
      rw [hlast]
      change modExp a m (n / 2) * modExp a m (n / 2) * a ^ (n % 2) ≡ a ^ n [MOD m]
      have hm' := (hm.mul hm).mul (Nat.ModEq.refl (n := m) (a ^ (n % 2)))
      rwa [← pow_add, ← pow_add, show n / 2 + n / 2 + n % 2 = n by omega] at hm'

private theorem powerPeriod {a m k r P : ℕ} (hk : k % P = r)
    (h : a ^ P ≡ 1 [MOD m]) : a ^ k ≡ a ^ r [MOD m] := by
  have hkn : r + P * (k / P) = k := hk ▸ Nat.mod_add_div k P
  rw [← hkn, pow_add, pow_mul]
  simpa using (h.pow (k / P)).mul_left (a ^ r)

private theorem gcd_mul_keep {n a b : ℕ} (h : n.Coprime b) : n.gcd (a * b) ∣ n.gcd a := by
  let g := n.gcd (a * b)
  obtain ⟨d, e, hd, he, heq⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right n (a * b))
  have hen : e ∣ n := (dvd_mul_left e d).trans
    (heq ▸ (show g ∣ n from Nat.gcd_dvd_left n (a * b)))
  have he1 : e = 1 := Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd hen he)
  apply Nat.dvd_gcd (Nat.gcd_dvd_left n (a * b))
  simpa [g, he1, ← heq] using hd

private theorem excludedFactor {q e k r P : ℕ} (hq : 0 < q) (hk : k % P = r)
    (hperiod : modExp 7 q (P * e) = 1)
    (hexclude : (modExp (40 * 7 ^ r) q e + q - 1).Coprime q) :
    (40 * 7 ^ k - 1).Coprime q := by
  by_contra hnot
  obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hx : 1 ≤ (40 : ℕ) * 7 ^ k := Nat.succ_le_of_lt (by positivity)
  have hx' := (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  push_cast [Nat.cast_sub hx] at hx'
  have hunit : 40 * (7 : ZMod p) ^ k = 1 := sub_eq_zero.mp hx'
  have hper : (7 : ZMod p) ^ (P * e) = 1 := by
    have hm : (7 : ℕ) ^ (P * e) ≡ 1 [MOD q] := by
      rw [modExp_spec] at hperiod
      change 7 ^ (P * e) % q = 1 % q
      rw [hperiod, Nat.mod_eq_of_lt (show 1 < q from hp.two_le.trans (Nat.le_of_dvd hq hpq))]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hm.of_dvd hpq)
  have hek : (40 * (7 : ZMod p) ^ r) ^ e = 1 := by
    have hkn : r + P * (k / P) = k := hk ▸ Nat.mod_add_div k P
    conv at hunit => lhs; rw [← hkn, pow_add, pow_mul, ← mul_assoc]
    have hu := congrArg (fun z : ZMod p => z ^ e) hunit
    rw [mul_pow, ← pow_mul, mul_comm (k / P) e, ← pow_mul, ← mul_assoc P e (k / P), pow_mul, hper] at hu
    simpa using hu
  have hres : (modExp (40 * 7 ^ r) q e : ZMod p) = 1 := by
    rw [modExp_spec]
    have hm := (Nat.mod_modEq ((40 * 7 ^ r) ^ e) q).of_dvd hpq
    have hn := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hn.trans (by simpa using hek)
  have hsub : 1 ≤ modExp (40 * 7 ^ r) q e + q := by omega
  have hd : p ∣ modExp (40 * 7 ^ r) q e + q - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub hsub, Nat.cast_add, hres, (ZMod.natCast_eq_zero_iff _ p).mpr hpq]
    simp
  exact hp.not_dvd_one (hexclude.gcd_eq_one ▸ Nat.dvd_gcd hd hpq)

private def excluded280 : List (ℕ × ℕ) :=
  [(25, 1), (11, 1), (41, 1), (61681, 257), (127, 21), (43, 1),
   (29, 7), (113, 7), (71, 7), (122921, 3073), (15790321, 21931), (86171, 8617),
   (7416361, 61803), (47392381, 263291),
   (84179842077657862011867889681, 350749341990241091716116207)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked280 : excluded280.all (fun (q, e) =>
    decide (0 < q ∧ modExp 7 q (240 * e) = 1 ∧
      (modExp (40 * 7 ^ 211) q e + q - 1).Coprime q)) = true := by
  decide +kernel

private theorem coprime_prod {n : ℕ} (l : List ℕ) (h : ∀ q ∈ l, n.Coprime q) :
    n.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact (h a (by simp)).mul_right (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

set_option maxRecDepth 2048 in
private theorem noDivisor48 {d : ℕ} (hd : d ∣ 3 * (17 * (31 * 281))) : d % 49 ≠ 48 := by
  obtain ⟨a, w, ha, hw, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨b, v, hb, hv, rfl⟩ := Nat.dvd_mul.mp hw
  obtain ⟨c, e, hc, he, rfl⟩ := Nat.dvd_mul.mp hv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 281)).mp he with rfl | rfl <;> decide

private theorem noHasler211 {k : ℕ} (hk : k % 240 = 211) :
    ¬ (40 * 7 ^ k - 1 ∣ 2 ^ (40 * 7 ^ k) - 1) := by
  intro hd
  let N := 40 * 7 ^ k - 1
  let E := (excluded280.map Prod.fst).prod
  have hE : N.Coprime E := by
    apply coprime_prod
    intro q hq
    obtain ⟨⟨q, e⟩, he, rfl⟩ := List.mem_map.mp hq
    have hw := of_decide_eq_true (List.all_eq_true.mp checked280 (q, e) he)
    exact excludedFactor hw.1 hk hw.2.1 hw.2.2
  have hsplit : 2 ^ 280 - 1 = 3 * (17 * (31 * 281)) * E := by decide
  have hdiv : N.gcd (2 ^ 280 - 1) ∣ 3 * (17 * (31 * 281)) := by
    rw [hsplit]
    exact (gcd_mul_keep hE).trans (Nat.gcd_dvd_right _ _)
  have hk1 : 1 ≤ k := by omega
  have hg := haslerGcdCongruence (j := 1) hk1 (by decide +kernel) hd
  change N.gcd (2 ^ 280 - 1) % 49 = N % 49 at hg
  have h7 : 49 ∣ (7 : ℕ) ^ k := pow_dvd_pow 7 (show 2 ≤ k by omega)
  have hN : (40 * 7 ^ k) % 49 = 0 := Nat.mod_eq_zero_of_dvd (h7.trans (dvd_mul_left _ _))
  have hpos : 0 < (40 : ℕ) * 7 ^ k := by positivity
  exact noDivisor48 hdiv (hg.trans (by dsimp [N]; omega))

private theorem gcd_mul_bound {n a b : ℕ} : n.gcd (a * b) ∣ n.gcd a * b := by
  obtain ⟨d, e, hd, he, heq⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right n (a * b))
  have hdn : d ∣ n := (dvd_mul_right d e).trans (heq ▸ Nat.gcd_dvd_left n (a * b))
  rw [← heq]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd hdn hd) he

set_option maxRecDepth 4096 in
private theorem noHasler20 {k : ℕ} (hk : k % 40 = 20) :
    ¬ (40 * 7 ^ k - 1 ∣ 2 ^ (40 * 7 ^ k) - 1) := by
  intro hd
  let N := 40 * 7 ^ k - 1
  let M := 3 * 11 * 17 * 31 * 41
  have hkm := Nat.mod_mod_of_dvd k (by decide : 40 ∣ 240)
  have hlt : k % 240 < 240 := Nat.mod_lt _ (by decide)
  have hrs : k % 240 = 20 ∨ k % 240 = 60 ∨ k % 240 = 100 ∨ k % 240 = 140 ∨
      k % 240 = 180 ∨ k % 240 = 220 := by omega
  have hp : 7 ^ k ≡ 7 ^ (k % 240) [MOD M] := powerPeriod rfl (by decide +kernel)
  have hpos (j : ℕ) : 1 ≤ (40 : ℕ) * 7 ^ j := Nat.succ_le_of_lt (by positivity)
  have hrem := (hp.mul_left 40).sub (hpos k) (hpos (k % 240)) (Nat.ModEq.refl 1)
  have hgM : N.gcd M = 123 := by
    change N % M = (40 * 7 ^ (k % 240) - 1) % M at hrem
    rw [Nat.gcd_comm N M, Nat.gcd_rec M N, hrem]
    rcases hrs with hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide +kernel
  have h5 : ¬ 5 ∣ N := by
    intro h5
    have hsum : 5 ∣ N + 1 := by
      rw [show N + 1 = 40 * 7 ^ k from Nat.sub_add_cancel (hpos k)]
      exact (by decide : 5 ∣ 40).trans (dvd_mul_right _ _)
    exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_iff_right h5).mpr hsum)
  have h25 : N.Coprime 25 := Nat.prime_five.coprime_pow_of_not_dvd (m := 2) h5
  let G := N.gcd (2 ^ 40 - 1)
  have hsplit : 2 ^ 40 - 1 = (M * 61681) * 25 := by decide
  have hgdiv : G ∣ 123 * 61681 := by
    dsimp only [G]
    rw [hsplit, ← hgM]
    exact (gcd_mul_keep h25).trans gcd_mul_bound
  have h123 : 123 ∣ G := by
    apply Nat.dvd_gcd
    · rw [← hgM]
      exact Nat.gcd_dvd_left _ _
    · rw [← hgM, hsplit]
      exact (Nat.gcd_dvd_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  obtain ⟨d, hG⟩ := h123
  have hdd : d ∣ 61681 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 123) (hG ▸ hgdiv)
  have hprime : Nat.Prime 61681 := by norm_num
  have hGmod : G % 7 = 6 := by
    have hk1 : 1 ≤ k := by omega
    have hcon := haslerGcdCongruence (j := 0) (Nat.zero_le _) (by decide) hd
    change G % 7 = N % 7 at hcon
    have hs : 7 ∣ (40 * 7 ^ k) := (pow_dvd_pow 7 hk1).trans (dvd_mul_left _ _)
    have hzero := Nat.mod_eq_zero_of_dvd hs
    rw [hcon]
    dsimp only [N]
    have hpos' := hpos k
    omega
  rcases (Nat.dvd_prime hprime).mp hdd with rfl | rfl <;> rw [hG] at hGmod <;> norm_num at hGmod

/-- Neither exponent class for the remaining `40 * 7^k` family can pass Hasler's test. -/
theorem noHasler40x7 (k : ℕ) (hk : k % 40 = 20 ∨ (k % 16 = 3 ∧ k % 15 = 1)) :
    ¬ ((40 * 7 ^ k) ^ 4 - 1 ∣ 2 ^ (40 * 7 ^ k) - 1) := by
  intro h
  have hn := (Nat.sub_one_dvd_pow_sub_one (40 * 7 ^ k) 4).trans h
  rcases hk with hk | ⟨h16, h15⟩
  · exact noHasler20 hk hn
  · exact noHasler211 (by omega) hn

/-- The unchanged `24 p^k` hypothesis from R1. Pending proof in PR #173196. -/
def H1 : Prop := ∀ p k : ℕ, (p = 5 ∨ p = 7 ∨ p = 19) → k ≠ 0 →
    ¬ ((24 * p ^ k) ^ 4 - 1 ∣ 2 ^ (24 * p ^ k) - 1)

/-- The four `40 p^k` families left after the `p = 7` case. -/
def H2 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ (k % 8 = 4 ∨ k % 16 = 1)) ∨ (p = 31 ∧ k % 10 = 5) ∨
     (p = 173 ∧ k % 2 = 0 ∧ k % 15 = 8 ∧ k % 12336 = 5702) ∨
     (p = 38317 ∧ k % 10 = 5 ∧ k % 30840 = 445)) →
    ¬ ((40 * p ^ k) ^ 4 - 1 ∣ 2 ^ (40 * p ^ k) - 1)

/-- The residual `8 mod 16` case outside all three small prime-power families. -/
def H3 : Prop := ∀ x : ℕ, 4 < x → x % 16 = 8 → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 8 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 24 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 40 * p ^ k) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000215_R2_H4_R1.H2 := by
  intro h1 h2 h3 x hx h16 hnp hpow h8 h24 h40 hm
  by_cases h24fam : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 24 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := h24fam
    rcases h24 p k hp hp2 hk rfl with rfl | rfl | rfl | rfl
    · exact (h8 3 (k + 1) Nat.prime_three (by decide) (by omega) (by ring)).elim
    · exact h1 5 k (Or.inl rfl) hk
    · exact h1 7 k (Or.inr (Or.inl rfl)) hk
    · exact h1 19 k (Or.inr (Or.inr rfl)) hk
  by_cases h40fam : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 40 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := h40fam
    rcases h40 p k hp hp2 hk rfl with ⟨rfl, h3'⟩ | ⟨rfl, h7⟩ | h31 | h173 | h38317
    · rcases h3' with h8' | ⟨_, h8'⟩ | h16'
      · exact h2 3 k hk (Or.inl ⟨rfl, Or.inl h8'⟩)
      · exact h2 3 k hk (Or.inl ⟨rfl, Or.inl h8'⟩)
      · exact h2 3 k hk (Or.inl ⟨rfl, Or.inr h16'⟩)
    · exact noHasler40x7 k h7
    · exact h2 p k hk (Or.inr (Or.inl h31))
    · exact h2 p k hk (Or.inr (Or.inr (Or.inl h173)))
    · exact h2 p k hk (Or.inr (Or.inr (Or.inr h38317)))
  exact h3 x hx h16 hnp hpow h8
    (fun p k hp hp2 hk heq => h24fam ⟨p, k, hp, hp2, hk, heq⟩)
    (fun p k hp hp2 hk heq => h40fam ⟨p, k, hp, hp2, hk, heq⟩) hm

end OMA.R_oeis_a000215_R2_H4_R1_H2_R2
