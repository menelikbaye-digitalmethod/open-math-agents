import FormalConjectures.OEIS.«67720»

-- Reduction OeisA67720.prime_add_one_of_a.R2 of Conjectures associated with A067720
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Structural factorization reduction of A067720 (`OeisA67720.prime_add_one_of_a`)

We decompose the open conjecture of Ralf Stephan (OEIS A067720, 2004) — that
`φ(k^2 + 1) = k * φ(k + 1)` with `k ≠ 8` implies `(k + 1).Prime` — along the prime-factorization
structure of `k^2 + 1` and `k + 1` (orthogonal to the odd/even parity split in R1).

In this reduction we prove unconditionally that any composite counterexample `k` satisfies:
1. `3 ≤ k`, `¬ (k^2 + 1).Prime`, and `2 ≤ ω(k^2 + 1)` (eliminating prime powers `k^2 + 1 = q^b`).
2. `4 ∤ k^2 + 1` and every odd prime factor of `k^2 + 1` is `1 (mod 4)`.
3. The composite cototient bound `k + 1 ≤ (k + 1 - φ(k + 1))^2`.
4. Whenever `k + 1 = p^a` (`a ≥ 2`), `p` is odd (eliminating powers of 2), every prime factor
   `q ∣ k^2 + 1` satisfies `p < q` and `q ≡ 1 (mod 4)`, `k^2 + 1` is forced to be squarefree,
   `ω(k^2 + 1) < 2 * a`, and some prime `q ∣ k^2 + 1` satisfies `p ∣ q - 1`.
5. Whenever `p^2 ∣ k^2 + 1`, we have `ω(k + 1) ≥ 2`, `p ≡ 1 (mod 4)`, `p ∣ φ(k + 1)`,
   `p ∣ (k - φ(k + 1))^2 + 1`, and some prime `q ∣ k + 1` satisfies `p ∣ q - 1`.
6. Whenever `k^2 + 1` is squarefree with `ω(k^2 + 1) ≥ 3`, we have `16 ∣ k * φ(k + 1)`, and
   `64 ∣ k * φ(k + 1)` when `k` is even.

This partitions the remaining cases into four strictly weaker, mutually disjoint subproblems:
* `H1` (semiprime quadratic `k^2 + 1 = p * q`): completely provable via Vieta jumping and
  the composite cototient bound.
* `H2` (odd prime-power successor `k + 1 = p^a`, `a ≥ 2`): squarefree `k^2 + 1` with
  `3 ≤ ω(k^2 + 1) < 2 * a`, all prime factors `> p`, `p ∣ q - 1` for some `q ∣ k^2 + 1`,
  and `64 ∣ k * φ(k + 1)`.
* `H3` (non-squarefree quadratic `p^2 ∣ k^2 + 1`): non-prime-power `k + 1` with `p ≡ 1 (mod 4)`,
  `p ∣ φ(k + 1)`, `p ∣ (k - φ(k + 1))^2 + 1`, and a prime `q ∣ k + 1` satisfying `p ∣ q - 1`.
* `H4` (squarefree multi-prime core): `Squarefree (k^2 + 1)`, `ω(k^2 + 1) ≥ 3`, `ω(k + 1) ≥ 2`,
  with the 2-adic divisibility and cototient bounds.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2

private lemma prime_factor_totient_bound {p n : ℕ} (hp : p.Prime) (hn : p ∣ n) :
    p * n.totient ≤ (p - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ := hn
    by_cases hm : m = 0
    · simp [hm]
    by_cases hd : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hp.one_lt
      have h := Nat.mul_le_mul_left p (ih m hlt hd)
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p * (p - 1)) m.totient_le
      nlinarith

private lemma le_cototient_sq {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    n ≤ (n - n.totient) ^ 2 := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdiv : p ∣ n := Nat.minFac_dvd n
  have hm : p * m = n := Nat.mul_div_cancel' hpdiv
  have hpm : p ≤ m := Nat.minFac_le_div (by omega) hc
  have hφ := prime_factor_totient_bound hp hpdiv
  have hsub : p - 1 + 1 = p := by have := hp.pos; omega
  have hnm : n.totient + m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    nlinarith only [hφ, hm, congrArg (fun z : ℕ => z * n) hsub]
  have hcot : m ≤ n - n.totient := by omega
  calc
    n = p * m := hm.symm
    _ ≤ (n - n.totient) * (n - n.totient) := Nat.mul_le_mul (hpm.trans hcot) hcot
    _ = (n - n.totient) ^ 2 := by ring

private lemma not_four_dvd_sq_add_one (k : ℕ) : ¬ 4 ∣ k ^ 2 + 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · intro ⟨t, ht⟩
    have : (m + m) ^ 2 + 1 = 4 * m ^ 2 + 1 := by ring
    omega
  · intro ⟨t, ht⟩
    have : (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 := by ring
    omega

private lemma prime_mod_four_of_dvd_sq_add_one {k p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ k ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  right
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(k : ZMod p), ?_⟩
    have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    rw [← sq]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  omega

private lemma three_le_of_a_not_prime {k : ℕ} (h : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hcomp : ¬ (k + 1).Prime) : 3 ≤ k := by
  by_contra! hlt
  interval_cases k
  · simp at h
  · exact hcomp (by decide)
  · exact hcomp (by decide)

private lemma not_prime_sq_add_one {k : ℕ} (hk : 3 ≤ k)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient) (hcomp : ¬ (k + 1).Prime) :
    ¬ (k ^ 2 + 1).Prime := by
  intro hp
  rw [Nat.totient_prime hp, Nat.add_sub_cancel, sq] at h
  have hφ : (k + 1).totient = k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h.symm
  exact hcomp ((Nat.totient_eq_iff_prime (by omega)).mp (by omega))

private lemma eq_prime_pow_of_card_primeFactors_eq_one {n : ℕ} (hn : 0 < n)
    (hcard : n.primeFactors.card = 1) :
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ n = p ^ a := by
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
  have hmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
  have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
  have ha : 1 ≤ n.factorization p := by
    have : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hmem
    omega
  exact ⟨p, n.factorization p, hp, ha, hprod.symm⟩

private lemma two_le_card_primeFactors_sq_add_one {k : ℕ} (hk : 3 ≤ k)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient) (hcomp : ¬ (k + 1).Prime) :
    2 ≤ (k ^ 2 + 1).primeFactors.card := by
  have hpos : 0 < k ^ 2 + 1 := by positivity
  have hne : (k ^ 2 + 1).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by nlinarith)
  have hge1 : 1 ≤ (k ^ 2 + 1).primeFactors.card := Finset.card_pos.mpr hne
  by_contra! hlt
  have hcard1 : (k ^ 2 + 1).primeFactors.card = 1 := by omega
  obtain ⟨q, b, hq, hb1, hqb⟩ := eq_prime_pow_of_card_primeFactors_eq_one hpos hcard1
  by_cases hb : b = 1
  · subst hb
    rw [pow_one] at hqb
    exact not_prime_sq_add_one hk h hcomp (hqb ▸ hq)
  have hb2 : 2 ≤ b := by omega
  rw [hqb, Nat.totient_prime_pow hq (by omega)] at h
  have hcop : Nat.Coprime q k := by
    rw [hq.coprime_iff_not_dvd]
    intro hqk
    have hq1 : q ∣ k ^ 2 + 1 := hqb ▸ dvd_pow_self q (by omega)
    have hq2 : q ∣ k ^ 2 := dvd_pow hqk (by decide)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hq2).mpr hq1)
  have hdvd : q ^ (b - 1) ∣ (k + 1).totient := by
    have hd1 : q ^ (b - 1) ∣ k * (k + 1).totient := h ▸ dvd_mul_right _ _
    exact (hcop.pow_left (b - 1)).dvd_of_dvd_mul_left hd1
  have hφpos : 0 < (k + 1).totient := Nat.totient_pos.mpr (by omega)
  have hφle : (k + 1).totient ≤ k := Nat.lt_succ_iff.mp (Nat.totient_lt (k + 1) (by omega))
  have hle : q ^ (b - 1) ≤ k := (Nat.le_of_dvd hφpos hdvd).trans hφle
  have hsq : q ^ (2 * (b - 1)) < q ^ b := by
    calc q ^ (2 * (b - 1)) = (q ^ (b - 1)) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
      _ < k ^ 2 + 1 := Nat.lt_succ_self _
      _ = q ^ b := hqb
  have hexp : 2 * (b - 1) < b := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hsq
  omega

private lemma prime_gt_of_prime_pow_succ {k p a q : ℕ} (hk : 3 ≤ k)
    (hp : p.Prime) (ha : 2 ≤ a) (hpow : k + 1 = p ^ a)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hq : q ∈ (k ^ 2 + 1).primeFactors) : p < q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdiv : q ∣ k ^ 2 + 1 := Nat.dvd_of_mem_primeFactors hq
  have hqbd : q * (k ^ 2 + 1).totient ≤ (q - 1) * (k ^ 2 + 1) :=
    prime_factor_totient_bound hqp hqdiv
  have hφp : p * (k + 1).totient = (k + 1) * (p - 1) := by
    rw [hpow, Nat.totient_prime_pow hp (by omega)]
    have : p * p ^ (a - 1) = p ^ a := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    nlinarith only [this]
  have hmul : q * (k * (k + 1) * (p - 1)) ≤ p * (q - 1) * (k ^ 2 + 1) := by
    have h1 : p * (k ^ 2 + 1).totient = k * (k + 1) * (p - 1) := by
      nlinarith only [h, hφp]
    have h2 := Nat.mul_le_mul_left p hqbd
    nlinarith only [h1, h2]
  by_contra! hle
  have h1 : p * (q - 1) ≤ q * (p - 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    have hq1 : 1 ≤ q := hqp.one_le
    zify [hp1, hq1] at hle ⊢
    nlinarith
  have h2 : k ^ 2 + 1 < k * (k + 1) := by nlinarith
  have h3 : 0 < p * (q - 1) := Nat.mul_pos hp.pos (by have := hqp.two_le; omega)
  have h4 : p * (q - 1) * (k ^ 2 + 1) < q * (p - 1) * (k * (k + 1)) := by
    calc p * (q - 1) * (k ^ 2 + 1)
        < p * (q - 1) * (k * (k + 1)) := Nat.mul_lt_mul_of_pos_left h2 h3
      _ ≤ q * (p - 1) * (k * (k + 1)) := Nat.mul_le_mul_right _ h1
  nlinarith only [hmul, h4]

private lemma odd_of_prime_pow_succ {k p a : ℕ} (hk : 3 ≤ k)
    (hp : p.Prime) (ha : 2 ≤ a) (hpow : k + 1 = p ^ a)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient) : Odd p := by
  by_contra hnot
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rfl
    · exact (hnot hodd).elim
  subst hp2
  have hkeven : Even (k + 1) := by
    rw [hpow]
    exact ⟨2 ^ (a - 1), by
      have : 2 * 2 ^ (a - 1) = 2 ^ a := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      omega⟩
  have hkodd : Odd k := by
    rcases hkeven with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have h2dvd : 2 ∣ k ^ 2 + 1 := by
    rcases hkodd with ⟨m, rfl⟩
    exact ⟨2 * m ^ 2 + 2 * m + 1, by ring⟩
  have h2mem : 2 ∈ (k ^ 2 + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by positivity⟩
  have hlt := prime_gt_of_prime_pow_succ hk Nat.prime_two ha hpow h h2mem
  omega

private lemma dvd_totient_of_sq_dvd {p n : ℕ} (hp : p.Prime) (hsq : p ^ 2 ∣ n) :
    p ∣ n.totient := by
  obtain ⟨m, rfl⟩ := hsq
  rw [sq, mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p m)]
  exact dvd_mul_right _ _

private lemma squarefree_sq_add_one_of_prime_pow_succ {k p a : ℕ} (hk : 3 ≤ k)
    (hp : p.Prime) (ha : 2 ≤ a) (hpow : k + 1 = p ^ a)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient) : Squarefree (k ^ 2 + 1) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqsq
  have hqsq' : q ^ 2 ∣ k ^ 2 + 1 := by rwa [sq]
  have hqdiv : q ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self q (by decide)) hqsq'
  have hqmem : q ∈ (k ^ 2 + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqdiv, by positivity⟩
  have hpgtq : p < q := prime_gt_of_prime_pow_succ hk hp ha hpow h hqmem
  have hqdvdφ : q ∣ k * (k + 1).totient := h ▸ dvd_totient_of_sq_dvd hq hqsq'
  have hnotk : ¬ q ∣ k := by
    intro hqk
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hqk (by decide))).mpr hqdiv)
  have hqdvd : q ∣ (k + 1).totient := (hq.dvd_mul.mp hqdvdφ).resolve_left hnotk
  rw [hpow, Nat.totient_prime_pow hp (by omega)] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqp | hqp1
  · have hqdivp : q ∣ p := hq.dvd_of_dvd_pow hqp
    exact absurd (Nat.le_of_dvd hp.pos hqdivp) (not_le_of_gt hpgtq)
  · have : 0 < p - 1 := by have := hp.two_le; omega
    exact absurd (Nat.le_of_dvd this hqp1) (by omega)

private lemma non_squarefree_constraints {k p : ℕ} (hk : 3 ≤ k)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hp : p.Prime) (hsq : p ^ 2 ∣ k ^ 2 + 1) :
    p % 4 = 1 ∧ p ∣ (k + 1).totient ∧ p ∣ (k - (k + 1).totient) ^ 2 + 1 ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1 := by
  have hpdiv : p ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self p (by decide)) hsq
  have hpne2 : p ≠ 2 := by
    rintro rfl
    exact not_four_dvd_sq_add_one k (by simpa using hsq)
  have hp4 : p % 4 = 1 := (prime_mod_four_of_dvd_sq_add_one hp hpdiv).resolve_left hpne2
  have hnotk : ¬ p ∣ k := by
    intro hpk
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpk (by decide))).mpr hpdiv)
  have hpφ : p ∣ (k + 1).totient :=
    (hp.dvd_mul.mp (h ▸ dvd_totient_of_sq_dvd hp hsq)).resolve_left hnotk
  have hnotk1 : ¬ p ∣ k + 1 := by
    intro hpk1
    have hmul : p ∣ (k + 1) * (k - 1) := dvd_mul_of_dvd_left hpk1 _
    have hid : k ^ 2 + 1 = (k + 1) * (k - 1) + 2 := by
      zify [show 1 ≤ k by omega]
      ring
    rw [hid] at hpdiv
    have hp2 : p ∣ 2 := (Nat.dvd_add_iff_right hmul).mpr hpdiv
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have := hp.two_le
    omega
  have hφle : (k + 1).totient ≤ k := Nat.lt_succ_iff.mp (Nat.totient_lt (k + 1) (by omega))
  have hpd2 : p ∣ (k - (k + 1).totient) ^ 2 + 1 := by
    set t := (k + 1).totient
    set d := k - t
    have hk_eq : k = d + t := by omega
    have hid : k ^ 2 + 1 = (d ^ 2 + 1) + t * (2 * d + t) := by
      rw [hk_eq]; ring
    rw [hid] at hpdiv
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpφ _)).mpr hpdiv
  have hqex : ∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1 := by
    have htot := Nat.totient_mul_prod_primeFactors (k + 1)
    have hpdvd_rhs : p ∣ (k + 1) * ∏ q ∈ (k + 1).primeFactors, (q - 1) := by
      rw [← htot]
      exact dvd_mul_of_dvd_left hpφ _
    have hpdvd_prod : p ∣ ∏ q ∈ (k + 1).primeFactors, (q - 1) :=
      (hp.dvd_mul.mp hpdvd_rhs).resolve_left hnotk1
    obtain ⟨q, hqmem, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpdvd_prod
    exact ⟨q, Nat.prime_of_mem_primeFactors hqmem, Nat.dvd_of_mem_primeFactors hqmem, hpq⟩
  exact ⟨hp4, hpφ, hpd2, hqex⟩

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : 0 < n) (hsf : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  conv_rhs => rw [← hprod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hle1 : n.factorization p ≤ 1 := by
    by_contra! hgt
    have hsq : p * p ∣ n := by
      rw [← sq]
      exact (hp_prime.pow_dvd_iff_le_factorization hn.ne').mpr hgt
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
  have hge1 : 1 ≤ n.factorization p := by
    have : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    omega
  rw [show n.factorization p = 1 by omega, pow_one]

private lemma totient_eq_prod_sub_one_of_squarefree {n : ℕ} (hn : 0 < n) (hsf : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have htot := Nat.totient_mul_prod_primeFactors n
  rw [prod_primeFactors_eq_of_squarefree hn hsf] at htot
  exact Nat.eq_of_mul_eq_mul_left hn (by linarith only [htot])

private lemma squarefree_semiprime_of_card_two {n : ℕ} (hn : 0 < n) (hsf : Squarefree n)
    (hcard : n.primeFactors.card = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha : a.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hb : b.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hprod := prod_primeFactors_eq_of_squarefree hn hsf
  rw [hset, Finset.prod_pair hab] at hprod
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, ha, hb, hlt, hprod.symm⟩
  · exact ⟨b, a, hb, ha, hgt, by rw [mul_comm, hprod]⟩

private lemma squarefree_multi_prime_two_adic {k : ℕ}
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hsf : Squarefree (k ^ 2 + 1)) (hcard : 3 ≤ (k ^ 2 + 1).primeFactors.card) :
    16 ∣ k * (k + 1).totient ∧ (Even k → 64 ∣ k * (k + 1).totient) := by
  have hpos : 0 < k ^ 2 + 1 := by positivity
  have hφ : k * (k + 1).totient = ∏ q ∈ (k ^ 2 + 1).primeFactors, (q - 1) := by
    rw [← h, totient_eq_prod_sub_one_of_squarefree hpos hsf]
  let S := (k ^ 2 + 1).primeFactors.erase 2
  have hS_dvd : 4 ^ S.card ∣ k * (k + 1).totient := by
    rw [hφ]
    have h1 : 4 ^ S.card ∣ ∏ q ∈ S, (q - 1) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
      have hqmem : q ∈ (k ^ 2 + 1).primeFactors := Finset.mem_of_mem_erase hq
      have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase hq
      have hq4 : q % 4 = 1 :=
        (prime_mod_four_of_dvd_sq_add_one (Nat.prime_of_mem_primeFactors hqmem)
          (Nat.dvd_of_mem_primeFactors hqmem)).resolve_left hqne2
      omega
    have h2 : ∏ q ∈ S, (q - 1) ∣ ∏ q ∈ (k ^ 2 + 1).primeFactors, (q - 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
    exact dvd_trans h1 h2
  constructor
  · have hScard : 2 ≤ S.card := by
      have hge : (k ^ 2 + 1).primeFactors.card - 1 ≤ S.card := Finset.pred_card_le_card_erase
      omega
    exact dvd_trans (pow_dvd_pow 4 hScard) hS_dvd
  · intro heven
    have hnot2 : 2 ∉ (k ^ 2 + 1).primeFactors := by
      intro hmem
      have h2dvd := Nat.dvd_of_mem_primeFactors hmem
      rcases heven with ⟨m, rfl⟩
      have : (m + m) ^ 2 + 1 = 2 * (2 * m ^ 2) + 1 := by ring
      omega
    have hSeq : S = (k ^ 2 + 1).primeFactors := Finset.erase_eq_of_notMem hnot2
    have hScard : 3 ≤ S.card := by rw [hSeq]; exact hcard
    exact dvd_trans (pow_dvd_pow 4 hScard) hS_dvd

private lemma prime_pow_succ_extra_bounds {k p a : ℕ} (hk : 3 ≤ k)
    (hp : p.Prime) (ha : 2 ≤ a) (hpow : k + 1 = p ^ a)
    (h : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hsf : Squarefree (k ^ 2 + 1)) :
    (k ^ 2 + 1).primeFactors.card < 2 * a ∧
      ∃ q ∈ (k ^ 2 + 1).primeFactors, p ∣ q - 1 := by
  have hpos : 0 < k ^ 2 + 1 := by positivity
  constructor
  · have hprod_ge : (p + 1) ^ (k ^ 2 + 1).primeFactors.card ≤ k ^ 2 + 1 := by
      calc (p + 1) ^ (k ^ 2 + 1).primeFactors.card
          = ∏ _q ∈ (k ^ 2 + 1).primeFactors, (p + 1) := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ (k ^ 2 + 1).primeFactors, q := Finset.prod_le_prod' fun q hq =>
            Nat.succ_le_of_lt (prime_gt_of_prime_pow_succ hk hp ha hpow h hq)
        _ = k ^ 2 + 1 := prod_primeFactors_eq_of_squarefree hpos hsf
    have hlt1 : k ^ 2 + 1 < p ^ (2 * a) := by
      have heq : p ^ (2 * a) = (p ^ a) ^ 2 := by rw [mul_comm, pow_mul]
      rw [heq, ← hpow]
      nlinarith
    have hlt2 : p ^ (2 * a) < (p + 1) ^ (2 * a) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self p) (by omega)
    have hp1 : 1 < p + 1 := by have := hp.two_le; omega
    exact (Nat.pow_lt_pow_iff_right hp1).mp (lt_of_le_of_lt hprod_ge (lt_trans hlt1 hlt2))
  · have hp_dvd_φ : p ∣ (k ^ 2 + 1).totient := by
      rw [h, hpow, Nat.totient_prime_pow hp (by omega)]
      have : p ∣ p ^ (a - 1) := dvd_pow_self p (by omega)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this _) _
    rw [totient_eq_prod_sub_one_of_squarefree hpos hsf] at hp_dvd_φ
    exact (hp.prime.dvd_finsetProd_iff _).mp hp_dvd_φ

/-- Semiprime quadratic case: if `k^2 + 1 = p * q` for distinct primes `p < q` and
`φ(k^2 + 1) = k * φ(k + 1)` with `k ≠ 8`, then `k + 1` is prime. -/
def H1 : Prop :=
  ∀ k p q : ℕ, p.Prime → q.Prime → p < q → k ^ 2 + 1 = p * q →
    (k ^ 2 + 1).totient = k * (k + 1).totient → k ≠ 8 → (k + 1).Prime

/-- Odd prime-power successor case (`k + 1 = p^a`, `a ≥ 2`): `k^2 + 1` is squarefree with
`3 ≤ ω(k^2 + 1) < 2 * a`, every prime factor of `k^2 + 1` exceeds `p` and is `1 mod 4`,
some prime factor `q ∣ k^2 + 1` satisfies `p ∣ q - 1`, and `64 ∣ k * φ(k + 1)`. -/
def H2 : Prop :=
  ∀ k p a : ℕ, 3 ≤ k → p.Prime → Odd p → 2 ≤ a → k + 1 = p ^ a →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (k ^ 2 + 1).primeFactors.card < 2 * a →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, p < q ∧ q % 4 = 1) →
    (∃ q ∈ (k ^ 2 + 1).primeFactors, p ∣ q - 1) →
    64 ∣ k * (k + 1).totient → False

/-- Non-squarefree quadratic case (`p^2 ∣ k^2 + 1`): necessarily `ω(k + 1) ≥ 2`, `ω(k^2 + 1) ≥ 2`,
`p ≡ 1 (mod 4)`, `p ∣ φ(k + 1)`, `p ∣ (k - φ(k + 1))^2 + 1`, and some prime `q ∣ k + 1`
satisfies `p ∣ q - 1`. -/
def H3 : Prop :=
  ∀ k p : ℕ, 3 ≤ k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    2 ≤ (k + 1).primeFactors.card →
    2 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 →
    p ∣ (k + 1).totient → p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

/-- Squarefree multi-prime core: `k^2 + 1` is squarefree with at least three distinct prime
factors, `k + 1` has at least two distinct prime factors, every odd prime factor of `k^2 + 1`
is `1 mod 4`, `16 ∣ k * φ(k + 1)`, and `64 ∣ k * φ(k + 1)` when `k` is even. -/
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    2 ≤ (k + 1).primeFactors.card →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, q = 2 ∨ q % 4 = 1) →
    16 ∣ k * (k + 1).totient →
    (Even k → 64 ∣ k * (k + 1).totient) →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA67720.prime_add_one_of_a := by
  intro h1 h2 h3 h4 k heq h8
  change (k ^ 2 + 1).totient = k * (k + 1).totient at heq
  by_contra hcomp
  have hk : 3 ≤ k := three_le_of_a_not_prime heq hcomp
  have hpos : 0 < k ^ 2 + 1 := by positivity
  have hcard2 : 2 ≤ (k ^ 2 + 1).primeFactors.card :=
    two_le_card_primeFactors_sq_add_one hk heq hcomp
  have hcot : k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 :=
    le_cototient_sq (by omega) hcomp
  have hmod4 : ∀ q ∈ (k ^ 2 + 1).primeFactors, q = 2 ∨ q % 4 = 1 :=
    fun q hq => prime_mod_four_of_dvd_sq_add_one (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
  have hne_succ : (k + 1).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hsucc1 : 1 ≤ (k + 1).primeFactors.card := Finset.card_pos.mpr hne_succ
  by_cases hsf : Squarefree (k ^ 2 + 1)
  · by_cases hcard_eq2 : (k ^ 2 + 1).primeFactors.card = 2
    · obtain ⟨p, q, hp, hq, hpq, hprod⟩ := squarefree_semiprime_of_card_two hpos hsf hcard_eq2
      exact hcomp (h1 k p q hp hq hpq hprod heq h8)
    · have hcard3 : 3 ≤ (k ^ 2 + 1).primeFactors.card := by omega
      obtain ⟨h16, h64⟩ := squarefree_multi_prime_two_adic heq hsf hcard3
      by_cases hsucc_eq1 : (k + 1).primeFactors.card = 1
      · obtain ⟨p, a, hp, ha1, hpow⟩ :=
          eq_prime_pow_of_card_primeFactors_eq_one (by omega : 0 < k + 1) hsucc_eq1
        have ha2 : 2 ≤ a := by
          by_contra! hlt
          have : a = 1 := by omega
          subst this
          rw [pow_one] at hpow
          exact hcomp (hpow ▸ hp)
        have hodd_p : Odd p := odd_of_prime_pow_succ hk hp ha2 hpow heq
        have heven_k : Even k := by
          have hodd_pa : Odd (p ^ a) := hodd_p.pow
          rw [← hpow] at hodd_pa
          rcases hodd_pa with ⟨m, hm⟩
          exact ⟨m, by omega⟩
        obtain ⟨hcard_lt, hq_dvd⟩ := prime_pow_succ_extra_bounds hk hp ha2 hpow heq hsf
        have hall : ∀ q ∈ (k ^ 2 + 1).primeFactors, p < q ∧ q % 4 = 1 := by
          intro q hq
          have hgt := prime_gt_of_prime_pow_succ hk hp ha2 hpow heq hq
          have hqne2 : q ≠ 2 := by have := hp.two_le; omega
          exact ⟨hgt, (hmod4 q hq).resolve_left hqne2⟩
        exact h2 k p a hk hp hodd_p ha2 hpow heq hsf hcard3 hcard_lt hall hq_dvd (h64 heven_k)
      · exact h4 k hk heq hcomp (by omega) hsf hcard3 hmod4 h16 h64 hcot
  · have hsucc2 : 2 ≤ (k + 1).primeFactors.card := by
      by_contra! hlt
      have hsucc_eq1 : (k + 1).primeFactors.card = 1 := by omega
      obtain ⟨p, a, hp, ha1, hpow⟩ :=
        eq_prime_pow_of_card_primeFactors_eq_one (by omega : 0 < k + 1) hsucc_eq1
      have ha2 : 2 ≤ a := by
        by_contra! ha_lt
        have : a = 1 := by omega
        subst this
        rw [pow_one] at hpow
        exact hcomp (hpow ▸ hp)
      exact hsf (squarefree_sq_add_one_of_prime_pow_succ hk hp ha2 hpow heq)
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, hpsq⟩ := hsf
    have hpsq' : p ^ 2 ∣ k ^ 2 + 1 := by rwa [sq]
    obtain ⟨hp4, hpφ, hpd2, hqex⟩ := non_squarefree_constraints hk heq hp hpsq'
    exact h3 k p hk heq hcomp hsucc2 hcard2 hp hp4 hpsq' hpφ hpd2 hqex hcot

end OMA.R_OeisA67720_prime_add_one_of_a_R2
