import OMAStatements.S_oeis_a396265
import Mathlib

-- Problem: A396265 (every non-squarefree, non-prime-power k other than 12, 24 is a term)
-- Source: https://oeis.org/A396265 (entry by its OEIS authors; statement credit @max-otc).
-- Witness families 2P^2, 4P^2, 162 and the single-prime witness were found by our agent QA2;
-- the complete case split below is new (agent QA4).
--
-- Proof outline (p = minFac k, k = p^a M, p not dividing M, M > 1):
--  A. a prime q | M with q mod p <> 1: N = (k/p) q, r = (k/p)(q mod p).
--  B. otherwise every divisor of M is 1 mod p; for M' with p^(L-1) <= M' < p^L, s = p^L mod M'
--     is coprime to p M'; if s > 1, N = p^(a+L) c works; else (p-1) M' + 1 = p^L.
--  D. a = 1: x^2 | M, apply B to M / x, contradiction.
--  C. a >= 2: M mod p^2 = p + 1, N = p^(a-2) M^2 (p odd: 2 | p+1; p = 2, L odd: 3).
--  E. p = 2, L even: explicit witnesses 3 2^(a+L-1), 81 2^(a-2), 81 2^(a-4).

namespace OMA.A396265Proof

open OMA.S_oeis_a396265

lemma rad_dvd_of {n k : ℕ} (hk : k ≠ 0) (h : ∀ q, q.Prime → q ∣ n → q ∣ k) : rad n ∣ k := by
  unfold rad
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_) (Nat.prod_primeFactors_dvd k)
  intro q hq
  rw [Nat.mem_primeFactors] at hq ⊢
  exact ⟨hq.1, h q hq.1 hq.2.1, hk⟩

lemma prime_dvd_rad {r l : ℕ} (hr : r ≠ 0) (hl : l.Prime) (h : l ∣ r) : l ∣ rad r := by
  unfold rad
  exact Finset.dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hl, h, hr⟩)

lemma wit {k r m d l : ℕ} (hk : k ≠ 0) (hr0 : 0 < r) (hrk : r < k) (hd : 1 < d) (hdr : d ∣ r)
    (hdk : d ∣ k) (hl : l.Prime) (hlr : l ∣ r) (hlk : ¬ l ∣ k)
    (hN : ∀ q, q.Prime → q ∣ r + m * k → q ∣ k) : InA396265 k := by
  refine ⟨r, hr0, hrk, ?_, ?_, m, rad_dvd_of hk hN⟩
  · have hg : 0 < Nat.gcd r k := Nat.gcd_pos_of_pos_left _ hr0
    exact lt_of_lt_of_le hd (Nat.le_of_dvd hg (Nat.dvd_gcd hdr hdk))
  · intro h
    exact hlk (dvd_trans (prime_dvd_rad hr0.ne' hl hlr) h)

lemma smooth_mul {k x y : ℕ} (hx : ∀ q, q.Prime → q ∣ x → q ∣ k) (hy : ∀ q, q.Prime → q ∣ y → q ∣ k) :
    ∀ q, q.Prime → q ∣ x * y → q ∣ k :=
  fun q hq h => (hq.dvd_mul.mp h).elim (hx q hq) (hy q hq)

lemma smooth_pow {k x : ℕ} (n : ℕ) (hx : ∀ q, q.Prime → q ∣ x → q ∣ k) :
    ∀ q, q.Prime → q ∣ x ^ n → q ∣ k :=
  fun q hq h => hx q hq (hq.dvd_of_dvd_pow h)

lemma smooth_dvd {k x : ℕ} (hx : x ∣ k) : ∀ q, q.Prime → q ∣ x → q ∣ k :=
  fun _ _ h => dvd_trans h hx

lemma dvd_mod_one {p M : ℕ} (hp : 2 ≤ p) (hM : M ≠ 0) (h : ∀ q, q.Prime → q ∣ M → q % p = 1) :
    ∀ n, n ∣ M → n % p = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · exact absurd (Nat.eq_zero_of_zero_dvd hn) hM
      · exact Nat.mod_eq_of_lt (by omega)
    · have hq := Nat.minFac_prime (show n ≠ 1 by omega)
      obtain ⟨t, ht⟩ := Nat.minFac_dvd n
      have hq2 : 2 ≤ n.minFac := hq.two_le
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0, mul_zero] at ht; omega
        · exact h0
      have htn : t < n := by
        have : 1 * t < n.minFac * t := Nat.mul_lt_mul_of_pos_right (by omega) ht0
        omega
      have htM : t ∣ M := dvd_trans (Dvd.intro_left _ ht.symm) hn
      have hqM : n.minFac ∣ M := dvd_trans (Dvd.intro t ht.symm) hn
      rw [ht, Nat.mul_mod, h _ hq hqM, ih t htn htM, one_mul, Nat.mod_eq_of_lt (by omega)]

lemma keyB {k p a c M' : ℕ} (hp : p.Prime) (hk : k = p ^ a * c * M') (ha : 1 ≤ a) (hc : 0 < c)
    (hM' : 1 < M') (hmod : M' % p = 1)
    (hrad : ∀ l, l.Prime → l ∣ k → l ≠ p → l ∣ M') :
    InA396265 k ∨ ∃ L, M' < p ^ L ∧ (p - 1) * M' + 1 = p ^ L := by
  have hp2 := hp.two_le
  have hpM : ¬ p ∣ M' := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have hpMc : Nat.Coprime p M' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpM
  have h1 : p ^ Nat.log p M' ≤ M' := Nat.pow_log_le_self p (by omega)
  have h2 : M' < p ^ (Nat.log p M' + 1) := Nat.lt_pow_succ_log_self (by omega) M'
  have hpL : p ^ (Nat.log p M' + 1) = p * p ^ Nat.log p M' := by rw [pow_succ, mul_comm]
  have hpLle : p ^ (Nat.log p M' + 1) ≤ p * M' := by rw [hpL]; exact Nat.mul_le_mul_left p h1
  generalize hLdef : Nat.log p M' + 1 = L at h2 hpL hpLle
  have hL1 : 1 ≤ L := by omega
  have hcop : Nat.Coprime (p ^ L) M' := Nat.Coprime.pow_left L hpMc
  have hdiv := Nat.div_add_mod (p ^ L) M'
  have hsc : Nat.Coprime (p ^ L % M') M' := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact Nat.Coprime.symm hcop
  have hslt : p ^ L % M' < M' := Nat.mod_lt _ (by omega)
  generalize hj : p ^ L / M' = j at hdiv
  generalize hs : p ^ L % M' = s at hdiv hsc hslt
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.coprime_zero_left] at hsc; omega
    · exact h0
  have hjp : j < p := by
    have : M' * j < M' * p := by
      have : M' * j < p ^ L := by omega
      calc M' * j < p ^ L := this
        _ ≤ p * M' := hpLle
        _ = M' * p := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left this
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, mul_zero, zero_add] at hdiv; omega
    · exact h0
  have hpPL : p ∣ p ^ L := dvd_pow_self p (by omega)
  have hps : ¬ p ∣ s := by
    intro hps
    have h3 : p ∣ M' * j + s := hdiv ▸ hpPL
    have h4 : p ∣ M' * j := (Nat.dvd_add_left hps).mp h3
    rcases hp.dvd_mul.mp h4 with h5 | h5
    · exact hpM h5
    · have := Nat.le_of_dvd hj0 h5; omega
  have hpos : 0 < p ^ a * c := Nat.mul_pos (pow_pos (by omega) a) hc
  have hk0 : k ≠ 0 := by
    rw [hk]; exact (Nat.mul_pos hpos (by omega)).ne'
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · -- s = 1
    have hs1' : s = 1 := by omega
    subst hs1'
    right
    refine ⟨L, h2, ?_⟩
    have hm1 : M' ≡ 1 [MOD p] := by
      unfold Nat.ModEq; rw [hmod, Nat.mod_eq_of_lt (by omega)]
    have e1 : M' * j + 1 ≡ 1 * j + 1 [MOD p] := Nat.ModEq.add_right 1 (Nat.ModEq.mul_right j hm1)
    have e0 : M' * j + 1 ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr (hdiv ▸ hpPL)
    have e2 : 1 * j + 1 ≡ 0 [MOD p] := e1.symm.trans e0
    have hdj : p ∣ j + 1 := by
      rw [one_mul] at e2; exact (Nat.modEq_zero_iff_dvd).mp e2
    have := Nat.le_of_dvd (by omega) hdj
    have hj' : j = p - 1 := by omega
    rw [← hdiv, hj']
    ring
  · left
    have hl := Nat.minFac_prime (show s ≠ 1 by omega)
    have hls : s.minFac ∣ s := Nat.minFac_dvd s
    refine wit (r := p ^ a * c * s) (m := j) (d := p) (l := s.minFac) hk0 (Nat.mul_pos hpos hs0) ?_ (by omega)
      ?_ ?_ hl (dvd_mul_of_dvd_right hls _) ?_ ?_
    · rw [hk]; exact mul_lt_mul_of_pos_left hslt hpos
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c) s
    · rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c) M'
    · intro hlk
      by_cases hlp : s.minFac = p
      · exact hps (hlp ▸ hls)
      · have hlM := hrad _ hl hlk hlp
        exact hl.one_lt.ne' (Nat.dvd_one.mp (hsc.gcd_eq_one ▸ Nat.dvd_gcd hls hlM))
    · have hNe : p ^ a * c * s + j * k = p ^ a * c * p ^ L := by
        rw [hk, ← hdiv]; ring
      rw [hNe]
      have hpk : p ∣ k := by
        rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c) M'
      have hck : c ∣ k := by
        rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_left c _) M'
      exact smooth_mul (smooth_mul (smooth_pow a (smooth_dvd hpk)) (smooth_dvd hck))
        (smooth_pow L (smooth_dvd hpk))

lemma pow3_mod80 (e : ℕ) : 3 ^ e % 80 = 1 ∨ 3 ^ e % 80 = 3 ∨ 3 ^ e % 80 = 9 ∨ 3 ^ e % 80 = 27 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> norm_num

lemma pow2_mod80 (n : ℕ) (hn : 4 ≤ n) :
    2 ^ n % 80 = 16 ∨ 2 ^ n % 80 = 32 ∨ 2 ^ n % 80 = 64 ∨ 2 ^ n % 80 = 48 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> norm_num

lemma exists_prime_ne_three (n : ℕ) (hn : 4 ≤ n) : ∃ l, l.Prime ∧ l ∣ 2 ^ n + 1 ∧ l ≠ 3 := by
  obtain ⟨e, u, h3u, hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show 2 ^ n + 1 ≠ 0 by positivity) 3
    (by norm_num)
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [mul_one] at hs
    have h1 := pow3_mod80 e
    have h2 := pow2_mod80 n hn
    rw [← hs] at h1
    omega
  refine ⟨u.minFac, Nat.minFac_prime hu1, ?_, ?_⟩
  · rw [hs]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd u) _
  · intro h
    exact h3u (h ▸ Nat.minFac_dvd u)

theorem main' : ∀ k : ℕ, 0 < k → ¬ Squarefree k → ¬ IsPrimePow k →
    k ≠ 12 → k ≠ 24 → InA396265 k := by
  intro k hk hsq hpp h12 h24
  have hk1 : k ≠ 1 := by rintro rfl; exact hsq squarefree_one
  obtain ⟨p, hpdef⟩ : ∃ p, p = k.minFac := ⟨_, rfl⟩
  have hp : p.Prime := hpdef ▸ Nat.minFac_prime hk1
  have hp2 := hp.two_le
  have hpk : p ∣ k := hpdef ▸ Nat.minFac_dvd k
  have hmin : ∀ l, l.Prime → l ∣ k → p ≤ l := fun l hl h => hpdef ▸ Nat.minFac_le_of_dvd hl.two_le h
  obtain ⟨a, M, hpM, hkM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p (by omega)
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, pow_zero, one_mul] at hkM; exact absurd (hkM ▸ hpk) hpM
    · exact h0
  have hM0 : M ≠ 0 := by rintro rfl; rw [mul_zero] at hkM; omega
  have hM1 : 1 < M := by
    rcases Nat.lt_or_ge M 2 with h | h
    · have : M = 1 := by omega
      subst this
      exact absurd (show IsPrimePow k from ⟨p, a, hp.prime, ha, by rw [hkM, mul_one]⟩) hpp
    · exact h
  have hMk : M ∣ k := Dvd.intro_left _ hkM.symm
  have hk0 : k ≠ 0 := hk.ne'
  have hrad : ∀ l, l.Prime → l ∣ k → l ≠ p → l ∣ M := by
    intro l hl h hne
    rw [hkM] at h
    rcases hl.dvd_mul.mp h with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h')) hne
    · exact h'
  have hpa : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
  -- Step A
  by_cases hA : ∃ q, q.Prime ∧ q ∣ M ∧ q % p ≠ 1
  · obtain ⟨q, hq, hqM, hqp⟩ := hA
    have hq0 : q % p ≠ 0 := by
      intro h
      have h' : p ∣ q := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h'
      exact hpM (this ▸ hqM)
    have hqlt : q % p < p := Nat.mod_lt _ (by omega)
    have hkn : k = p ^ (a - 1) * M * p := by rw [hkM, hpa]; ring
    have hnpos : 0 < p ^ (a - 1) := pow_pos (by omega) _
    have hnk : p ^ (a - 1) * M ∣ k := Dvd.intro p hkn.symm
    have hl := Nat.minFac_prime (show q % p ≠ 1 by omega)
    refine wit (r := p ^ (a - 1) * M * (q % p)) (m := q / p) (d := p ^ (a - 1) * M) (l := (q % p).minFac)
      hk0 ?_ ?_ ?_ (dvd_mul_right _ _) hnk hl (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _) ?_ ?_
    · exact Nat.mul_pos (Nat.mul_pos hnpos (by omega)) (Nat.pos_of_ne_zero hq0)
    · rw [hkn]; exact mul_lt_mul_of_pos_left hqlt (Nat.mul_pos hnpos (by omega))
    · have : 1 * M ≤ p ^ (a - 1) * M := Nat.mul_le_mul_right M hnpos
      omega
    · intro h
      have h1 := hmin _ hl h
      have h2 := Nat.minFac_le (Nat.pos_of_ne_zero hq0)
      omega
    · have hNe : p ^ (a - 1) * M * (q % p) + q / p * k = p ^ (a - 1) * M * q := by
        rw [hkn]
        have := Nat.mod_add_div q p
        calc p ^ (a - 1) * M * (q % p) + q / p * (p ^ (a - 1) * M * p)
            = p ^ (a - 1) * M * (q % p + p * (q / p)) := by ring
          _ = p ^ (a - 1) * M * q := by rw [this]
      rw [hNe]
      exact smooth_mul (smooth_dvd hnk) (smooth_dvd (dvd_trans hqM hMk))
  push_neg at hA
  have hdivs := dvd_mod_one hp2 hM0 hA
  have hMp : M % p = 1 := hdivs M dvd_rfl
  rcases keyB hp (c := 1) (M' := M) (by rw [hkM, mul_one]) ha one_pos hM1 hMp hrad with h | ⟨L, hML, hLeq⟩
  · exact h
  have hL2 : 2 ≤ L := by
    by_contra hcon
    have h1 : p ^ L ≤ p ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (p - 1) * 2 ≤ (p - 1) * M := Nat.mul_le_mul_left _ hM1
    rw [pow_one] at h1
    generalize (p - 1) * M = X at *
    omega
  rcases (by omega : a = 1 ∨ 2 ≤ a) with ha1 | ha2
  · -- Step D: a = 1
    subst ha1
    have hsq' := mt Nat.squarefree_iff_prime_squarefree.mpr hsq
    push_neg at hsq'
    obtain ⟨x, hx, hxx⟩ := hsq'
    have hx' : x.Prime := hx
    rw [pow_one] at hkM
    have hxp : x ≠ p := by
      rintro rfl
      rw [hkM] at hxx
      exact hpM (Nat.dvd_of_mul_dvd_mul_left hx'.pos hxx)
    have hcx : Nat.Coprime (x * x) p := by
      have := (Nat.coprime_primes hx' hp).mpr hxp
      exact Nat.Coprime.mul this this
    have hxxM : x * x ∣ M := hcx.dvd_of_dvd_mul_left (hkM ▸ hxx)
    obtain ⟨M', hM'⟩ : x ∣ M := dvd_trans (dvd_mul_right x x) hxxM
    have hxM' : x ∣ M' := by
      rw [hM'] at hxxM; exact Nat.dvd_of_mul_dvd_mul_left hx'.pos hxxM
    have hM'0 : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with h0 | h0
      · rw [h0, mul_zero] at hM'; omega
      · exact h0
    have hxle : x ≤ M' := Nat.le_of_dvd hM'0 hxM'
    have hx2 := hx'.two_le
    have hmod' : M' % p = 1 := hdivs M' (Dvd.intro_left x hM'.symm)
    have hrad' : ∀ l, l.Prime → l ∣ k → l ≠ p → l ∣ M' := by
      intro l hl h hne
      have := hrad l hl h hne
      rw [hM'] at this
      rcases hl.dvd_mul.mp this with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hl hx').mp h']; exact hxM'
      · exact h'
    rcases keyB hp (a := 1) (c := x) (M' := M') (by rw [hkM, hM', pow_one, mul_assoc]) le_rfl hx'.pos
      (by omega) hmod' hrad' with h | ⟨L', hML', hLeq'⟩
    · exact h
    exfalso
    have key : x * p ^ L' + 1 = p ^ L + x := by
      rw [← hLeq', ← hLeq, hM']; ring
    have hLL : L' ≤ L := by
      have h5 : M' ≤ x * M' := by nlinarith
      have h6 : (p - 1) * M' ≤ (p - 1) * (x * M') := Nat.mul_le_mul_left _ h5
      have h7 : p ^ L' ≤ p ^ L := by
        rw [← hLeq', ← hLeq, hM']; omega
      exact (Nat.pow_le_pow_iff_right (by omega)).mp h7
    have hd : p ^ L' ∣ x - 1 := by
      have e : (x - 1) + p ^ L = x * p ^ L' := by omega
      have : p ^ L' ∣ (x - 1) + p ^ L := e ▸ dvd_mul_left _ _
      exact (Nat.dvd_add_left (pow_dvd_pow p hLL)).mp this
    have := Nat.le_of_dvd (by omega) hd
    omega
  · -- Steps C and E: a ≥ 2
    have hp2a : p ^ a = p ^ (a - 2) * p ^ 2 := by rw [← pow_add]; congr 1; omega
    have hkC : k = p ^ (a - 2) * M * p ^ 2 := by rw [hkM, hp2a]; ring
    have hnpos : 0 < p ^ (a - 2) := pow_pos (by omega) _
    have hdk : p ^ (a - 2) * M ∣ k := Dvd.intro _ hkC.symm
    have hdpos : 1 < p ^ (a - 2) * M := by
      have : 1 * M ≤ p ^ (a - 2) * M := Nat.mul_le_mul_right M hnpos
      omega
    have hmodsq : M % p ^ 2 = p + 1 := by
      have hcast : ((p:ℤ) - 1) * (M:ℤ) + 1 = (p:ℤ) ^ L := by
        have := congrArg (Nat.cast : ℕ → ℤ) hLeq
        push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
        linarith
      have hpL : (p:ℤ) ^ L = (p:ℤ) ^ 2 * (p:ℤ) ^ (L - 2) := by rw [← pow_add]; congr 1; omega
      have h0 : (p:ℤ) ^ 2 ∣ ((p:ℤ) - 1) * ((M:ℤ) - ((p:ℤ) + 1)) :=
        ⟨(p:ℤ) ^ (L - 2) - 1, by linear_combination hcast + hpL⟩
      have hcop : IsCoprime ((p:ℤ) ^ 2) ((p:ℤ) - 1) := by
        apply IsCoprime.pow_left
        exact ⟨1, -1, by ring⟩
      have h1 := hcop.dvd_of_dvd_mul_left h0
      have h2 : p + 1 ≡ M [MOD p ^ 2] := by
        rw [Nat.modEq_iff_dvd]; push_cast; exact h1
      have h3 : p + 1 < p ^ 2 := by nlinarith
      unfold Nat.ModEq at h2
      rw [Nat.mod_eq_of_lt h3] at h2
      exact h2.symm
    have hC : ∀ l, l.Prime → l ∣ p + 1 → ¬ l ∣ k → InA396265 k := by
      intro l hl hlp hlk
      refine wit (r := p ^ (a - 2) * M * (M % p ^ 2)) (m := M / p ^ 2) (d := p ^ (a - 2) * M) (l := l)
        hk0 ?_ ?_ hdpos (dvd_mul_right _ _) hdk hl ?_ hlk ?_
      · rw [hmodsq]; exact Nat.mul_pos (Nat.mul_pos hnpos (by omega)) (by omega)
      · rw [hkC]
        exact mul_lt_mul_of_pos_left (Nat.mod_lt _ (pow_pos (by omega) 2)) (Nat.mul_pos hnpos (by omega))
      · rw [hmodsq]; exact dvd_mul_of_dvd_right hlp _
      · have hNe : p ^ (a - 2) * M * (M % p ^ 2) + M / p ^ 2 * k = p ^ (a - 2) * M * M := by
          rw [hkC]
          have := Nat.mod_add_div M (p ^ 2)
          calc p ^ (a - 2) * M * (M % p ^ 2) + M / p ^ 2 * (p ^ (a - 2) * M * p ^ 2)
              = p ^ (a - 2) * M * (M % p ^ 2 + p ^ 2 * (M / p ^ 2)) := by ring
            _ = p ^ (a - 2) * M * M := by rw [this]
        rw [hNe]
        exact smooth_mul (smooth_dvd hdk) (smooth_dvd hMk)
    by_cases hpo : p = 2
    · subst hpo
      have hLeq2 : M + 1 = 2 ^ L := by
        have := hLeq; norm_num at this; omega
      rcases Nat.even_or_odd L with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- Step E: L = 2 t
        have h4 : 2 ^ L = 4 ^ t := by
          rw [ht, ← two_mul, pow_mul]; norm_num
        have h43 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
        have hm3 : 3 ∣ M := by omega
        have h3k : 3 ∣ k := dvd_trans hm3 hMk
        have h2k : 2 ∣ k := hpk
        rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with ht1 | ht2 | ht3
        · subst ht1
          have hM3 : M = 3 := by rw [pow_one] at h4; omega
          subst hM3
          rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with h | h | h
          · subst h; norm_num at hkM; exact absurd hkM h12
          · subst h; norm_num at hkM; exact absurd hkM h24
          · obtain ⟨b, rfl⟩ : ∃ b, a = b + 4 := ⟨a - 4, by omega⟩
            have hkb : k = 48 * 2 ^ b := by rw [hkM, pow_add]; ring
            have hb := pow_pos (show 0 < 2 by norm_num) b
            refine wit (r := 33 * 2 ^ b) (m := 1) (d := 3) (l := 11) hk0 (by positivity) (by omega)
              (by norm_num) (dvd_mul_of_dvd_left (by norm_num) _) h3k (by norm_num)
              (dvd_mul_of_dvd_left (by norm_num) _) ?_ ?_
            · rw [hkb]; intro h
              rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h' | h'
              · norm_num at h'
              · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 11) h'; norm_num at this
            · have hNe : 33 * 2 ^ b + 1 * k = 3 ^ 4 * 2 ^ b := by rw [hkb]; ring
              rw [hNe]
              exact smooth_mul (smooth_pow 4 (smooth_dvd h3k)) (smooth_pow b (smooth_dvd h2k))
        · subst ht2
          have hM15 : M = 15 := by
            rw [show (4:ℕ) ^ 2 = 16 by norm_num] at h4; omega
          subst hM15
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
          have hkb : k = 60 * 2 ^ b := by rw [hkM, pow_add]; ring
          have hb := pow_pos (show 0 < 2 by norm_num) b
          refine wit (r := 21 * 2 ^ b) (m := 1) (d := 3) (l := 7) hk0 (by positivity) (by omega)
            (by norm_num) (dvd_mul_of_dvd_left (by norm_num) _) h3k (by norm_num)
            (dvd_mul_of_dvd_left (by norm_num) _) ?_ ?_
          · rw [hkb]; intro h
            rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h' | h'
            · norm_num at h'
            · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h'; norm_num at this
          · have hNe : 21 * 2 ^ b + 1 * k = 3 ^ 4 * 2 ^ b := by rw [hkb]; ring
            rw [hNe]
            exact smooth_mul (smooth_pow 4 (smooth_dvd h3k)) (smooth_pow b (smooth_dvd h2k))
        · have hX : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
          have hX5 : 2 ^ 5 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          obtain ⟨l, hl, hld, hl3⟩ := exists_prime_ne_three (L - 1) (by omega)
          have ha0 := pow_pos (show 0 < 2 by norm_num) a
          refine wit (r := 2 ^ a * (2 ^ (L - 1) + 1)) (m := 1) (d := 2) (l := l) hk0 (by positivity) ?_
            (by norm_num) (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) h2k hl
            (dvd_mul_of_dvd_right hld _) ?_ ?_
          · rw [hkM]; exact mul_lt_mul_of_pos_left (by omega) ha0
          · intro h
            have hl2 : l ≠ 2 := by
              rintro rfl
              have : 2 ∣ 2 ^ (L - 1) := dvd_pow_self 2 (by omega)
              omega
            have hlM := hrad l hl h hl2
            have e : M + 3 = 2 * (2 ^ (L - 1) + 1) := by omega
            have h5 : l ∣ M + 3 := e ▸ dvd_mul_of_dvd_right hld 2
            have h6 : l ∣ 3 := (Nat.dvd_add_right hlM).mp h5
            exact hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h6)
          · have hNe : 2 ^ a * (2 ^ (L - 1) + 1) + 1 * k = 2 ^ a * (3 * 2 ^ (L - 1)) := by
              rw [hkM]
              calc 2 ^ a * (2 ^ (L - 1) + 1) + 1 * (2 ^ a * M) = 2 ^ a * (2 ^ (L - 1) + 1 + M) := by ring
                _ = 2 ^ a * (3 * 2 ^ (L - 1)) := by rw [show 2 ^ (L - 1) + 1 + M = 3 * 2 ^ (L - 1) by omega]
            rw [hNe]
            exact smooth_mul (smooth_pow a (smooth_dvd h2k))
              (smooth_mul (smooth_dvd h3k) (smooth_pow _ (smooth_dvd h2k)))
      · -- p = 2, L odd: l = 3
        apply hC 3 Nat.prime_three (by norm_num)
        intro h3
        have h3M := hrad 3 Nat.prime_three h3 (by norm_num)
        have h4 : 2 ^ L = 2 * 4 ^ t := by
          rw [ht, pow_succ, pow_mul, mul_comm]; norm_num
        have h43 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
    · -- p odd: l = 2
      apply hC 2 Nat.prime_two
      · obtain ⟨t, ht⟩ := hp.odd_of_ne_two hpo
        exact ⟨t + 1, by omega⟩
      · intro h
        have := hmin 2 Nat.prime_two h
        omega

end OMA.A396265Proof

open OMA.A396265Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a396265.main := main'

