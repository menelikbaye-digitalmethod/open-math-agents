import OMAStatements.S_oeis_a190638

/-!
For a term n = c p^e, the whole prime power divides both 2^(p-1)-1
and 2^((c-1)(2c+1))-1. For each fixed c > 1 this leaves finitely many
possible p^e, with no search bound on p or e. In particular no term
is five times a positive power of a prime.

The order of 2 modulo p^e divides b-1 and the totient of p^e, where
b=n(2n-1). Since p divides b, this order is coprime to p and divides
p-1. Modulo that order, n equals c, so b-1 equals c(2c-1)-1.

PR 120211 obtained the cofactor divisibility modulo p. The prime-power
modulus here also bounds the exponent e. R2 and PR 120211 examined
the case c=3. The coprime, prime and residue lemmas up to three_dvd
below are from the merged reduction R2 by muhuuh, building on R1 by
ellisjr. The full conjecture for composite terms remains open.
-/

namespace OMA.R_oeis_a190638_R3
open OMA.S_oeis_a190638

/-- Remaining pure prime powers: a composite power surviving the Wieferich condition. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 2 ≤ e → p^e ∣ 2^(p-1)-1 →
  isTerm (p^e) → p^e % 3 = 2

/-- For each odd cofactor c, only prime powers dividing the explicit integer need testing. -/
def H2 : Prop := ∀ c p e : ℕ, 7 ≤ c → Odd c → p.Prime → 0 < e → p.Coprime c →
  (∀ q ∈ c.primeFactors, q ≤ p) → p^e ∣ 2^(p-1)-1 →
  p^e ∣ 2^(c*(2*c-1)-1)-1 → isTerm (c*p^e) → (c*p^e)%3 = 2

lemma cast_mod_dvd {m b : ℕ} (hmb : m ∣ b) (A : ℕ) :
    ((A % b : ℕ) : ZMod m) = (A : ZMod m) := by
  obtain ⟨c, rfl⟩ := hmb
  conv_rhs => rw [← Nat.mod_add_div A (m * c)]
  push_cast
  simp

-- A term is at least 2, is 1 modulo 4, and satisfies 2^b = -1 modulo m (after R1).
lemma term_facts (n : ℕ) (h : isTerm n) :
    n % 4 = 1 ∧ 2 ≤ n ∧ (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 := by
  obtain ⟨hn1, h2⟩ := h
  simp only at h2
  obtain ⟨_, _, hyx⟩ := h2
  rcases Nat.eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1; norm_num at hyx
  set m := 2 * n - 1 with hm
  set b := n * m with hb
  have hm3 : 3 ≤ m := by omega
  have hmodd : Odd m := ⟨n - 1, by omega⟩
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hyx' : ((m) ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hyx'
  have hmb : m ∣ b := Dvd.intro_left n rfl
  push_cast [cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hn2' : (2 * n : ZMod m) = 1 := by
    have : 2 * n = m + 1 := by omega
    have h' := congrArg (Nat.cast : ℕ → ZMod m) this
    push_cast at h'
    rw [h', ZMod.natCast_self, zero_add]
  have hpow : (2 : ZMod m) ^ b = -1 := by
    have : b = (b - 1) + 1 := by omega
    rw [this, pow_succ]
    linear_combination (-2) * hc - hn2'
  refine ⟨?_, hn2, hpow⟩
  rcases Nat.even_or_odd b with ⟨c, hcb⟩ | ⟨c, hcb⟩
  · have hsq : IsSquare (((-1 : ℤ)) : ZMod m) := ⟨2 ^ c, by
      push_cast; rw [← pow_add, ← hcb, hpow]⟩
    have hJ : jacobiSym (-1) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_one hmodd] at hJ
    have hne : Even n := by
      have : Even b := ⟨c, hcb⟩
      rw [hb, Nat.even_mul] at this
      rcases this with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.mpr hmodd)
    have h3 : m % 4 = 3 := by obtain ⟨k, hk⟩ := hne; omega
    exact absurd (ZMod.χ₄_nat_three_mod_four h3) hJ
  · have hsq : IsSquare (((-2 : ℤ)) : ZMod m) := ⟨2 * 2 ^ c, by
      have : (2 * 2 ^ c) * (2 * 2 ^ c) = (2 : ZMod m) * 2 ^ (2 * c + 1) := by ring
      rw [this, ← hcb, hpow]; push_cast; ring⟩
    have hJ : jacobiSym (-2) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_two hmodd, ZMod.χ₈'_nat_eq_if_mod_eight] at hJ
    have hno : Odd n := by
      have : Odd b := ⟨c, hcb⟩
      rw [hb, Nat.odd_mul] at this
      exact this.1
    obtain ⟨k, hk⟩ := hno
    by_contra hcon
    have h5 : m % 8 = 5 := by omega
    have h2 : m % 2 = 1 := by omega
    simp [h5, h2] at hJ

-- The least prime factor of m = 2n - 1 is 3 when it is below every prime factor of n, or n is prime.
lemma three_dvd (n : ℕ) (h4 : n % 4 = 1) (hn2 : 2 ≤ n)
    (hpow : (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1)
    (hcase : (2 * n - 1).minFac < n.minFac ∨ n.Prime) : 3 ∣ 2 * n - 1 := by
  have hm1 : 2 * n - 1 ≠ 1 := by omega
  have hq : (2 * n - 1).minFac.Prime := Nat.minFac_prime hm1
  have hqm : (2 * n - 1).minFac ∣ 2 * n - 1 := Nat.minFac_dvd _
  generalize hqdef : (2 * n - 1).minFac = q at hq hqm hcase
  have hfact : Fact q.Prime := ⟨hq⟩
  -- q is odd
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  -- 2^b = -1 in ZMod q
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * (n * (2 * n - 1))) = 1 := by
    rw [mul_comm, pow_mul, hpowq]; norm_num
  -- no prime divides both b and q - 1
  have hcop : Nat.Coprime (n * (2 * n - 1)) (q - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hg
    have htb : t ∣ n * (2 * n - 1) := htg.trans (Nat.gcd_dvd_left _ _)
    have htq : t ∣ q - 1 := htg.trans (Nat.gcd_dvd_right _ _)
    have htlt : t < q := by
      have := Nat.le_of_dvd (by omega) htq
      omega
    rcases (Nat.Prime.dvd_mul ht).mp htb with htn | htm
    · rcases hcase with hlt | hnp
      · have := Nat.minFac_le_of_dvd ht.two_le htn
        omega
      · -- n is prime, so t = n
        have htn' : t = n := (Nat.prime_dvd_prime_iff_eq ht hnp).mp htn
        subst htn'
        -- q divides 2 t - 1 < 2 q, so q = 2 t - 1
        obtain ⟨c, hc⟩ := hqm
        have hc1 : c = 1 := by
          rcases Nat.lt_or_ge c 2 with hc2 | hc2
          · interval_cases c
            · omega
            · rfl
          · have : 2 * q ≤ q * c := by nlinarith
            omega
        subst hc1
        -- t divides q - 1 = 2 t - 2
        obtain ⟨d, hd⟩ := htq
        have hd' : 2 * t - 2 = t * d := by omega
        rcases Nat.lt_or_ge d 2 with hd2 | hd2
        · interval_cases d
          · omega
          · omega
        · have : 2 * t ≤ t * d := by nlinarith
          omega
    · have := Nat.minFac_le_of_dvd ht.two_le htm
      omega
  have hg2 : Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) ∣ 2 := by
    rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
    exact Nat.gcd_dvd_left _ _
  have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hsq, hf⟩
  have h4one : (2 : ZMod q) ^ 2 = 1 := by
    obtain ⟨c, hc⟩ := hg2
    rw [hc, pow_mul, hgpow, one_pow]
  have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) ^ 2 - 1 = 0 := by rw [h4one]; ring
    push_cast
    linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h3zero
  have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3zero
  rw [hq3'] at hqm
  exact hqm

lemma cofactor_bounds {n c p e : ℕ} (ht : isTerm n) (hp : p.Prime) (he : 0 < e)
    (hn : n = c * p ^ e) : p ^ e ∣ 2^(p-1)-1 ∧ p ^ e ∣ 2 ^ (c * (2 * c - 1) - 1) - 1 := by
  obtain ⟨hn4, hn2, _⟩ := term_facts n ht
  have hc : 0 < c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn; omega
  let b := n * (2 * n - 1)
  have hb : 1 ≤ b := Nat.mul_pos (by omega) (by omega)
  have hpn : p ^ e ∣ n := hn ▸ dvd_mul_left _ _
  have hpb : p ∣ b := (dvd_pow_self p he.ne').trans (hpn.trans (dvd_mul_right _ _))
  have hodd : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ n := (dvd_pow_self 2 he.ne').trans hpn
    omega
  have hcop : Nat.Coprime 2 (p ^ e) := ((Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm).pow_right e
  let d := orderOf (2 : ZMod (p ^ e))
  have toOrder {i : ℕ} (h : 2^i ≡ 1 [MOD p^e]) : d ∣ i := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hdiv : d ∣ b - 1 := by
    obtain ⟨_, h⟩ := ht
    simp only at h
    obtain ⟨hx, _, _⟩ := h
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)] at hx
    apply toOrder
    exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (hpn.trans (Nat.dvd_of_mod_eq_zero hx))).symm
  have hpbd : p.Coprime (b-1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have : p ∣ b - (b - 1) := Nat.dvd_sub hpb hd
    rw [show b - (b-1) = 1 by omega] at this
    exact hp.not_dvd_one this
  have hdphi := toOrder (Nat.ModEq.pow_totient hcop)
  rw [Nat.totient_prime_pow hp he] at hdphi
  have hdpm : d ∣ p - 1 := ((Nat.Coprime.of_dvd_left hdiv hpbd.symm).pow_right (e-1)).dvd_of_dvd_mul_left hdphi
  have hp1 : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp.one_le).mpr hdpm).symm
  have hnc : n ≡ c [MOD d] := by rw [hn]; simpa using (hp1.pow e).mul_left c
  have hm := (hnc.mul_left 2).sub_right (by omega : 1 ≤ 2*n) (by omega : 1 ≤ 2*c)
  have hbc : b-1 ≡ c*(2*c-1)-1 [MOD d] :=
    (hnc.mul hm).sub_right hb (Nat.mul_pos hc (by omega))
  have hdc : d ∣ c*(2*c-1)-1 := (Nat.dvd_iff_mod_eq_zero).mpr (hbc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  constructor
  · have hw := (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod (p^e)))).mp hdpm
    apply (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
    symm
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact_mod_cast hw
  have hp2 := (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod (p^e)))).mp hdc
  apply (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
  symm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact_mod_cast hp2

lemma modular_certificate {m b L : ℕ} (hL : 2 ^ L ≡ 1 [MOD m])
    (hres : ¬ (2^(b % L) + 1 : ℕ) ≡ 0 [MOD m]) : (2 : ZMod m)^b ≠ -1 := by
  have hperiod : (2 : ZMod m)^L = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hL
  intro hpow
  have h := pow_eq_pow_mod (a := (2 : ZMod m)) b hperiod
  rw [h] at hpow
  apply hres
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  linear_combination hpow

lemma five_impossible {n p e : ℕ} (ht : isTerm n) (hp : p.Prime) (he : 0 < e)
    (hn : n = 5 * p ^ e) : False := by
  have hpow := (cofactor_bounds ht hp he hn).2
  change p ^ e ∣ 17592186044415 at hpow
  have hpf := (dvd_pow_self p he.ne').trans hpow
  rw [show 17592186044415 = 3*(5*(23*(89*(397*(683*2113))))) by decide] at hpf
  simp only [hp.dvd_mul] at hpf
  have hpCases : p = 3 ∨ p = 5 ∨ p = 23 ∨ p = 89 ∨ p = 397 ∨ p = 683 ∨ p = 2113 := by
    simpa only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 89),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 397),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 683),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2113)] using hpf
  have he1 : e = 1 := by
    by_contra h
    have hh := (pow_dvd_pow p (show 2 ≤ e by omega)).trans hpow
    rcases hpCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hh
  rw [he1, pow_one] at hn
  obtain ⟨h4, _, hm⟩ := term_facts n ht
  subst n
  rcases hpCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact modular_certificate (m := 29) (b := 435) (L := 28) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 49) (b := 1225) (L := 21) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 229) (b := 26335) (L := 76) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 889) (b := 395605) (L := 21) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 3969) (b := 7878465) (L := 378) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 6829) (b := 23321035) (L := 6828) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 21129) (b := 223227885) (L := 7042) (by decide +kernel) (by decide +kernel) hm

lemma three_impossible {n p e : ℕ} (ht : isTerm n) (hp : p.Prime) (he : 0 < e)
    (hn : n = 3 * p ^ e) : False := by
  have hpow := (cofactor_bounds ht hp he hn).2
  change p ^ e ∣ 16383 at hpow
  have hpf := (dvd_pow_self p he.ne').trans hpow
  rw [show 16383 = 3*(43*127) by decide] at hpf
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127)] at hpf
  have he1 : e = 1 := by
    by_contra h
    have hh := (pow_dvd_pow p (show 2 ≤ e by omega)).trans hpow
    rcases hpf with rfl|rfl|rfl <;> norm_num at hh
  rw [he1, pow_one] at hn
  obtain ⟨_, _, hm⟩ := term_facts n ht
  subst n
  rcases hpf with rfl|rfl|rfl
  · exact modular_certificate (m := 17) (b := 153) (L := 8) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 257) (b := 33153) (L := 16) (by decide +kernel) (by decide +kernel) hm
  · exact modular_certificate (m := 761) (b := 289941) (L := 380) (by decide +kernel) (by decide +kernel) hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190638.main := by
  intro pure mixed n h
  obtain ⟨hn4, hn2, hpow⟩ := term_facts n h
  suffices n % 3 = 2 by exact ⟨n / 12, by omega⟩
  by_cases prime : n.Prime
  · have := three_dvd n hn4 hn2 hpow (Or.inr prime)
    omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn2
  let p := n.primeFactors.max' hne
  have hmem : p ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hmem
  let e := n.factorization p
  let c := n / p^e
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) hpn
  have hn : n = c * p^e := by simpa [c,e,mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hpc : p.Coprime c := Nat.coprime_ordCompl hp (by omega)
  have hodd : Odd c := by
    have hh : Odd n := Nat.odd_iff.mpr (by omega)
    rw [hn, Nat.odd_mul] at hh
    exact hh.1
  obtain ⟨hw,hd⟩ := cofactor_bounds h hp he hn
  by_cases hc1 : c = 1
  · rw [hc1, one_mul] at hn
    have he2 : 2 ≤ e := by
      by_contra! hlt
      rw [show e = 1 by omega, pow_one] at hn
      exact prime (hn ▸ hp)
    rw [hn] at h ⊢
    exact pure p e hp he2 hw h
  by_cases hc3 : c = 3
  · exact False.elim (three_impossible h hp he (hc3 ▸ hn))
  by_cases hc5 : c = 5
  · exact False.elim (five_impossible h hp he (hc5 ▸ hn))
  have hc7 : 7 ≤ c := by obtain ⟨j,hj⟩ := hodd; omega
  have hmax : ∀ q ∈ c.primeFactors, q ≤ p := by
    intro q hq
    obtain ⟨hq',hqc,_⟩ := Nat.mem_primeFactors.mp hq
    exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq',hqc.trans (hn ▸ dvd_mul_right _ _),by omega⟩)
  rw [hn] at h ⊢
  exact mixed c p e hc7 hodd hp he hpc hmax hw hd h

end OMA.R_oeis_a190638_R3
