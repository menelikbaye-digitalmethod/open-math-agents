import OMAStatements.S_oeis_a349897
import Mathlib

/-!
# OEIS A349897: a composite number occurs in A349897 iff it is the product of two consecutive terms of A050376

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let F be the set of numbers p^(2^j). (1) The successor v of u in F satisfies v < u^2 and belongs to
a different prime. (2) If tau(B) = 3*2^N, exactly one prime p has exponent E with E+1 = 3*2^a and
every other prime q has E_q + 1 = 2^(b_q). The multipliers M with tau(MB) = 2 tau(B) are exactly:
p^(3*2^a); q^(2^(b_q)) for one other prime q (possibly new); or p^(2^a) * q^(2^(b_q - 1)) for a
prime q with b_q >= 1 (the distinguished prime moves to q). (3) Invariant: B = (product of an
initial segment P of the primes containing all primes <= u) * u * C(u)^2, with u in F and C(u) the
product of the elements of F below u; initially P = {2}, u = 2, B = 4. With r the first prime
outside P and v the successor of u, the admissible multipliers cost at least r (new prime), u^3 >
uv, w^2 >= v^2 > uv, or uw >= uv, so the least one is min(r, uv), and either choice preserves the
invariant (P grows, or u moves to v). (4) Hence the sequence is the increasing merge of the primes
3, 5, 7, ... and the products of consecutive elements of F; every member of both streams eventually
occurs, and the composite terms are exactly those products.
-/

open OMA.S_oeis_a349897

namespace OMA.A349897Proof

def Consecutive (u v : ℕ) : Prop :=
  IsFD u ∧ IsFD v ∧ u < v ∧ ∀ w, IsFD w → u < w → v ≤ w

lemma fd_two : IsFD 2 := by
  exact ⟨2, 0, Nat.prime_two, by norm_num⟩

lemma fd_prime {p : ℕ} (hp : p.Prime) : IsFD p := by
  exact ⟨p, 0, hp, by simp⟩

lemma fd_ge_two {u : ℕ} (hu : IsFD u) : 2 ≤ u := by
  obtain ⟨p, j, hp, rfl⟩ := hu
  exact hp.two_le.trans (Nat.le_self_pow (by positivity) _)

lemma fd_unbounded (u : ℕ) : ∃ v, IsFD v ∧ u < v := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (u + 1)
  exact ⟨p, fd_prime hprime, by omega⟩

lemma consecutive_exists {u : ℕ} (hu : IsFD u) : ∃ v, Consecutive u v := by
  classical
  let h := fd_unbounded u
  exact ⟨Nat.find h, hu, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun w hw huw => Nat.find_min' h ⟨hw, huw⟩⟩

lemma consecutive_unique {u v w : ℕ} (hv : Consecutive u v)
    (hw : Consecutive u w) : v = w := by
  exact le_antisymm (hv.2.2.2 _ hw.2.1 hw.2.2.1)
    (hw.2.2.2 _ hv.2.1 hv.2.2.1)

lemma consecutive_le {u v x y : ℕ} (h : Consecutive u v)
    (h' : Consecutive x y) (hu : u ≤ x) : v ≤ y := by
  exact h.2.2.2 y h'.2.1 (hu.trans_lt h'.2.2.1)

lemma consecutive_square {u v : ℕ} (h : Consecutive u v) : v < u ^ 2 := by
  have hu := fd_ge_two h.1
  by_cases htwo : u = 2
  · have hv := h.2.2.2 3 (fd_prime Nat.prime_three) (by omega)
    nlinarith
  · obtain ⟨p, hp, hup, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul u (by omega)
    have hv := h.2.2.2 p (fd_prime hp) hup
    have hu3 : 3 ≤ u := by omega
    nlinarith

lemma prime_base_unique {p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (heq : p ^ a = q ^ d) : p = q := by
  apply Nat.prime_eq_prime_of_dvd_pow hp hq
  rw [← heq]
  exact dvd_pow_self p (Nat.ne_of_gt ha)

lemma consecutive_bases_ne {p q a d : ℕ} (hp : p.Prime)
    (h : Consecutive (p ^ 2 ^ a) (q ^ 2 ^ d)) : p ≠ q := by
  intro heq
  subst q
  have had : a < d := by
    by_contra hn
    have := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp.one_lt)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ a))
    have hlt := h.2.2.1
    omega
  have hpow : (p ^ 2 ^ a) ^ 2 ≤ p ^ 2 ^ d := by
    rw [← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp.one_lt)
      (Nat.pow_le_pow_right (by decide : 0 < 2) had)
  have := consecutive_square h
  omega

lemma consecutive_composite {u v : ℕ} (h : Consecutive u v) :
    1 < u * v ∧ ¬ (u * v).Prime := by
  have hu := fd_ge_two h.1
  have hv := fd_ge_two h.2.1
  constructor
  · nlinarith
  · intro hp
    have := (Nat.dvd_prime hp).mp (dvd_mul_right u v)
    rcases this with heq | heq <;> nlinarith

lemma tau_pos {B : ℕ} (hB : B ≠ 0) : 0 < tau B := by
  unfold tau
  exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hB⟩

lemma tau_prod {B : ℕ} (hB : B ≠ 0) (s : Finset ℕ)
    (hs : B.primeFactors ⊆ s) : tau B = ∏ p ∈ s, (B.factorization p + 1) := by
  rw [tau, Nat.card_divisors hB]
  apply Finset.prod_subset hs
  intro p hp hpn
  have hz : B.factorization p = 0 := by
    by_contra hn
    exact hpn (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hn)
  simp [hz]

lemma factor_succ_dvd_tau {B p : ℕ} (hB : B ≠ 0) :
    B.factorization p + 1 ∣ tau B := by
  by_cases h : p ∈ B.primeFactors
  · rw [tau, Nat.card_divisors hB]
    exact Finset.dvd_prod_of_mem _ h
  · have hz : B.factorization p = 0 := by
      by_contra hn
      exact h (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hn)
    simp [hz]

lemma divisor_shape {d N : ℕ} (hd : d ∣ 3 * 2 ^ N) :
    (∃ k, d = 2 ^ k) ∨ ∃ k, d = 3 * 2 ^ k := by
  obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.mp hd
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  rcases (Nat.dvd_prime Nat.prime_three).mp hx with rfl | rfl
  · exact Or.inl ⟨k, by simpa using hxy.symm⟩
  · exact Or.inr ⟨k, hxy.symm⟩

lemma nine_not_dvd (N : ℕ) : ¬ 9 ∣ 3 * 2 ^ N := by
  intro h
  have h' : 3 * 3 ∣ 3 * 2 ^ N := h
  have h'' : 3 ∣ 2 ^ N := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h'
  have := Nat.prime_three.dvd_of_dvd_pow h''
  norm_num at this

lemma two_factors_dvd_tau {B p q : ℕ} (hB : B ≠ 0)
    (hp : p ∈ B.primeFactors) (hq : q ∈ B.primeFactors) (hne : p ≠ q) :
    (B.factorization p + 1) * (B.factorization q + 1) ∣ tau B := by
  rw [tau, Nat.card_divisors hB]
  have hs : ({p, q} : Finset ℕ) ⊆ B.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  simpa [hne] using Finset.prod_dvd_prod_of_subset {p, q} B.primeFactors
    (fun r => B.factorization r + 1) hs

lemma factor_mem {B p : ℕ} (h : 0 < B.factorization p) : p ∈ B.primeFactors := by
  simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, ne_eq] using Nat.ne_of_gt h

lemma pow_two_gap {a d : ℕ} (h : 2 ^ a < 2 ^ d) : 2 * 2 ^ a ≤ 2 ^ d := by
  have had := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) had
  simpa [pow_succ, Nat.mul_comm] using this

lemma pow_two_above_three {a d : ℕ} (h : 3 * 2 ^ a ≤ 2 ^ d) :
    4 * 2 ^ a ≤ 2 ^ d := by
  have ha : 0 < 2 ^ a := by positivity
  have h' : 2 ^ (a + 1) < 2 ^ d := by rw [pow_succ]; omega
  have := pow_two_gap h'
  rw [pow_succ] at this
  omega

lemma three_pow_two_gap {a d : ℕ} (h : 2 ^ (a + 1) ≤ 3 * 2 ^ d) :
    2 ^ a ≤ 2 ^ d := by
  by_contra hn
  have := pow_two_gap (by omega : 2 ^ d < 2 ^ a)
  rw [pow_succ] at h
  have hd : 0 < 2 ^ d := by positivity
  omega

lemma tau_mul_prime_power {B p : ℕ} (hB : B ≠ 0) (hp : p.Prime) (k : ℕ) :
    tau (B * p ^ k) * (B.factorization p + 1) =
      tau B * (B.factorization p + k + 1) := by
  classical
  let s := insert p B.primeFactors
  have hs : (B * p ^ k).primeFactors ⊆ s := by
    intro q hq
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    rcases hqprime.dvd_mul.mp hqdvd with hqB | hqp
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hqprime, hqB, hB⟩)
    · have heq := Nat.prime_eq_prime_of_dvd_pow hqprime hp hqp
      subst q
      exact Finset.mem_insert_self _ _
  have hBp : B * p ^ k ≠ 0 := mul_ne_zero hB (pow_ne_zero _ hp.ne_zero)
  rw [tau_prod hBp s hs, tau_prod hB s (Finset.subset_insert _ _)]
  have hps : p ∈ s := Finset.mem_insert_self _ _
  rw [← Finset.prod_erase_mul s _ hps, ← Finset.prod_erase_mul s _ hps]
  have hprod : (∏ q ∈ s.erase p, ((B * p ^ k).factorization q + 1)) =
      ∏ q ∈ s.erase p, (B.factorization q + 1) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hqp := (Finset.mem_erase.mp hq).1
    simp [Nat.factorization_mul hB (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, hqp]
  rw [hprod]
  simp [Nat.factorization_mul hB (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  ring

lemma factorization_single_prime {M p : ℕ} (hM : M ≠ 0) (hp : p.Prime)
    (h : ∀ q, q.Prime → q ≠ p → M.factorization q = 0) :
    M = p ^ M.factorization p := by
  apply Nat.eq_of_factorization_eq hM (pow_ne_zero _ hp.ne_zero)
  intro q
  by_cases hqp : q = p
  · subst q
    simp [hp.factorization_pow]
  · by_cases hq : q.Prime
    · simp [hp.factorization_pow, hqp, h q hq hqp]
    · simp [hp.factorization_pow, hqp, Nat.factorization_eq_zero_of_not_prime _ hq]

lemma multiplier_lower_bound {B M p a u v r N : ℕ}
    (hB : B ≠ 0) (hM : 0 < M) (hp : p.Prime)
    (hu : u = p ^ 2 ^ a) (huv : u < v) (hvsq : v < u ^ 2)
    (hcount : tau B = 3 * 2 ^ N)
    (hdist : B.factorization p + 1 = 3 * 2 ^ a)
    (hordinary : ∀ q, q.Prime → q ≠ p → q ∣ B →
      ∃ t, B.factorization q + 1 = 2 ^ (t + 1) ∧ v ≤ q ^ 2 ^ t)
    (habsent : ∀ q, q.Prime → ¬ q ∣ B → r ≤ q)
    (hdouble : tau (B * M) = 2 * tau B) : min r (u * v) ≤ M := by
  by_contra hn
  have hMr : M < r := lt_of_lt_of_le (lt_of_not_ge hn) (min_le_left _ _)
  have hMuv : M < u * v := lt_of_lt_of_le (lt_of_not_ge hn) (min_le_right _ _)
  have hM0 := Nat.ne_of_gt hM
  have hBM := mul_ne_zero hB hM0
  have htau : tau (B * M) = 3 * 2 ^ (N + 1) := by
    rw [hdouble, hcount, pow_succ]
    ring
  have hu2 : 2 ≤ u := fd_ge_two ⟨p, a, hp, hu⟩
  have hfac (q : ℕ) : (B * M).factorization q = B.factorization q + M.factorization q := by
    simp [Nat.factorization_mul hB hM0]
  have hsupport (q : ℕ) (hq : q.Prime) (hqM : 0 < M.factorization q) : q ∣ B := by
    by_contra hnot
    have hrq := habsent q hq hnot
    have hqdiv := (Nat.mem_primeFactors.mp (factor_mem hqM)).2.1
    have hqle := Nat.le_of_dvd hM hqdiv
    omega
  by_cases hex : ∃ q, q.Prime ∧ q ≠ p ∧ 0 < M.factorization q
  · obtain ⟨q, hq, hqp, hqM⟩ := hex
    obtain ⟨t, hqt, hvq⟩ := hordinary q hq hqp (hsupport q hq hqM)
    have hqshape := divisor_shape (htau ▸ factor_succ_dvd_tau (p := q) hBM)
    rcases hqshape with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hlt : 2 ^ (t + 1) < 2 ^ k := by rw [← hk, hfac]; omega
      have hgap := pow_two_gap hlt
      have hqf : 2 ^ (t + 1) ≤ M.factorization q := by rw [← hk, hfac] at hgap; omega
      have hdiv := (hq.pow_dvd_iff_le_factorization hM0).mpr hqf
      have hle := Nat.le_of_dvd hM hdiv
      have hsq : q ^ 2 ^ (t + 1) = (q ^ 2 ^ t) ^ 2 := by rw [pow_succ, pow_mul]
      rw [hsq] at hle
      nlinarith
    · have hqk : 2 ^ (t + 1) ≤ 3 * 2 ^ k := by rw [← hk, hfac]; omega
      have hkgap := three_pow_two_gap hqk
      have hqf : 2 ^ t ≤ M.factorization q := by
        have hkfac := hk
        rw [hfac] at hkfac
        rw [pow_succ] at hqt
        omega
      have hpshape := divisor_shape (htau ▸ factor_succ_dvd_tau (p := p) hBM)
      rcases hpshape with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hpj : 3 * 2 ^ a ≤ 2 ^ j := by rw [← hj, hfac]; omega
        have hpgap := pow_two_above_three hpj
        have hpf : 2 ^ a ≤ M.factorization p := by rw [← hj, hfac] at hpgap; omega
        have hpdiv : u ∣ M := by rw [hu]; exact (hp.pow_dvd_iff_le_factorization hM0).mpr hpf
        have hqdiv : q ^ 2 ^ t ∣ M := (hq.pow_dvd_iff_le_factorization hM0).mpr hqf
        have hcop : u.Coprime (q ^ 2 ^ t) := by
          rw [hu]
          exact ((Nat.coprime_primes hp hq).mpr hqp.symm).pow _ _
        have hle := Nat.le_of_dvd hM (hcop.mul_dvd_of_dvd_of_dvd hpdiv hqdiv)
        nlinarith
      · have hpBM : p ∈ (B * M).primeFactors := by
          apply factor_mem
          rw [hfac]
          have : 0 < 2 ^ a := by positivity
          omega
        have hqBM : q ∈ (B * M).primeFactors := by apply factor_mem; rw [hfac]; omega
        have hdvd := two_factors_dvd_tau hBM hpBM hqBM hqp.symm
        have h9 : 9 ∣ tau (B * M) := by
          apply dvd_trans _ hdvd
          rw [hj, hk]
          exact mul_dvd_mul (dvd_mul_right 3 _) (dvd_mul_right 3 _)
        exact nine_not_dvd (N + 1) (htau ▸ h9)
  · have hzero : ∀ q, q.Prime → q ≠ p → M.factorization q = 0 := by
      intro q hq hqp
      by_contra hneq
      exact hex ⟨q, hq, hqp, Nat.pos_of_ne_zero hneq⟩
    have hMsingle := factorization_single_prime hM0 hp hzero
    have hformula := tau_mul_prime_power hB hp (M.factorization p)
    rw [← hMsingle, hdouble] at hformula
    have hpos := tau_pos hB
    have he : M.factorization p = 3 * 2 ^ a := by nlinarith
    have hcube : M = u ^ 3 := by rw [hMsingle, he, hu, ← pow_mul, Nat.mul_comm]
    rw [hcube] at hMuv
    have := Nat.mul_lt_mul_of_pos_left hvsq (by omega : 0 < u)
    nlinarith

structure Inv (B p a r : ℕ) : Prop where
  nonzero : B ≠ 0
  prime : p.Prime
  next_prime : r.Prime
  bound : p ^ 2 ^ a < r
  distinguished : B.factorization p + 1 = 3 * 2 ^ a
  ordinary : ∀ q, q.Prime → q < r → q ≠ p →
    ∃ t, B.factorization q + 1 = 2 ^ (t + 1) ∧ p ^ 2 ^ a < q ^ 2 ^ t ∧
      ∀ j, j < t → q ^ 2 ^ j < p ^ 2 ^ a
  absent : ∀ q, q.Prime → r ≤ q → B.factorization q = 0

lemma Inv.fd {B p a r : ℕ} (h : Inv B p a r) : IsFD (p ^ 2 ^ a) :=
  ⟨p, a, h.prime, rfl⟩

lemma Inv.p_lt_r {B p a r : ℕ} (h : Inv B p a r) : p < r := by
  exact (Nat.le_self_pow (by positivity) p).trans_lt h.bound

lemma Inv.dvd_iff {B p a r q : ℕ} (h : Inv B p a r) (hq : q.Prime) :
    q ∣ B ↔ q < r := by
  constructor
  · intro hd
    by_contra hn
    have hz := h.absent q hq (by omega)
    have hp := hq.factorization_pos_of_dvd h.nonzero hd
    omega
  · intro hqr
    apply (Nat.mem_primeFactors.mp (factor_mem (B := B) (p := q) ?_)).2.1
    by_cases hqp : q = p
    · subst q
      have := h.distinguished
      have : 0 < 2 ^ a := by positivity
      omega
    · obtain ⟨t, ht, _⟩ := h.ordinary q hq hqr hqp
      have : 0 < 2 ^ t := by positivity
      rw [pow_succ] at ht
      omega

lemma prod_powers_two (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ q ∈ s, ∃ k, f q = 2 ^ k) : ∃ N, ∏ q ∈ s, f q = 2 ^ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert q s hqs ih =>
    obtain ⟨k, hk⟩ := h q (Finset.mem_insert_self _ _)
    obtain ⟨N, hN⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact ⟨k + N, by rw [Finset.prod_insert hqs, hk, hN, pow_add]⟩

lemma Inv.tau_shape {B p a r : ℕ} (h : Inv B p a r) : ∃ N, tau B = 3 * 2 ^ N := by
  classical
  have hp : p ∈ B.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h.prime, h.dvd_iff h.prime |>.mpr h.p_lt_r, h.nonzero⟩
  obtain ⟨N, hN⟩ := prod_powers_two (B.primeFactors.erase p) (fun q => B.factorization q + 1) (by
    intro q hq
    obtain ⟨hqp, hqB⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hqB
    obtain ⟨t, ht, _⟩ := h.ordinary q hqprime ((h.dvd_iff hqprime).mp hqdvd) hqp
    exact ⟨t + 1, ht⟩)
  refine ⟨N + a, ?_⟩
  rw [tau, Nat.card_divisors h.nonzero, ← Finset.prod_erase_mul _ _ hp,
    hN, h.distinguished, pow_add]
  ring

lemma Inv.lower {B p a r v M : ℕ} (h : Inv B p a r)
    (hv : Consecutive (p ^ 2 ^ a) v) (hM : 0 < M)
    (htau : tau (B * M) = 2 * tau B) : min r (p ^ 2 ^ a * v) ≤ M := by
  obtain ⟨N, hN⟩ := h.tau_shape
  apply multiplier_lower_bound h.nonzero hM h.prime rfl hv.2.2.1
    (consecutive_square hv) hN h.distinguished _ _ htau
  · intro q hq hqp hqdvd
    obtain ⟨t, ht, hut, _⟩ := h.ordinary q hq ((h.dvd_iff hq).mp hqdvd) hqp
    exact ⟨t, ht, hv.2.2.2 _ ⟨q, t, hq, rfl⟩ hut⟩
  · intro q hq hqdvd
    by_contra hn
    exact hqdvd ((h.dvd_iff hq).mpr (by omega))

lemma Inv.prime_admissible {B p a r : ℕ} (h : Inv B p a r) :
    tau (B * r) = 2 * tau B := by
  have hz := h.absent r h.next_prime le_rfl
  have hf := tau_mul_prime_power h.nonzero h.next_prime 1
  simpa [hz, Nat.mul_comm] using hf

lemma Inv.successor_data {B p a r v : ℕ} (h : Inv B p a r)
    (hv : Consecutive (p ^ 2 ^ a) v) (hr : p ^ 2 ^ a * v < r) :
    ∃ q t, q.Prime ∧ q ≠ p ∧ v = q ^ 2 ^ t ∧
      B.factorization q + 1 = 2 ^ (t + 1) ∧ q < r := by
  obtain ⟨q, d, hq, rfl⟩ := hv.2.1
  have hqp : q ≠ p := (consecutive_bases_ne h.prime hv).symm
  have hu := fd_ge_two hv.1
  have hv2 := fd_ge_two hv.2.1
  have hvr : q ^ 2 ^ d < r := by nlinarith
  have hqr := (Nat.le_self_pow (by positivity) q).trans_lt hvr
  obtain ⟨t, ht, hut, hprev⟩ := h.ordinary q hq hqr hqp
  have htd : t ≤ d := by
    by_contra hn
    have := hprev d (by omega)
    have := hv.2.2.1
    omega
  have htower : q ^ 2 ^ t ≤ q ^ 2 ^ d :=
    Nat.pow_le_pow_right hq.pos (Nat.pow_le_pow_right (by decide : 0 < 2) htd)
  have hveq : q ^ 2 ^ d = q ^ 2 ^ t := le_antisymm
    (hv.2.2.2 _ ⟨q, t, hq, rfl⟩ hut) htower
  exact ⟨q, t, hq, hqp, hveq, ht, hqr⟩

lemma factor_mul_two {B p q : ℕ} (hB : B ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (a t k : ℕ) :
    (B * (p ^ a * q ^ t)).factorization k = B.factorization k +
      (if k = p then a else 0) + (if k = q then t else 0) := by
  simp [Nat.factorization_mul hB (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)), Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero), hp.factorization_pow, hq.factorization_pow,
    Finsupp.single_apply, add_assoc, eq_comm]

lemma Inv.transfer_admissible {B p a r q t : ℕ} (h : Inv B p a r)
    (hq : q.Prime) (hqp : q ≠ p) (hqt : B.factorization q + 1 = 2 ^ (t + 1)) :
    tau (B * (p ^ 2 ^ a * q ^ 2 ^ t)) = 2 * tau B := by
  have hB' := mul_ne_zero h.nonzero (pow_ne_zero (2 ^ a) h.prime.ne_zero)
  have hfirst := tau_mul_prime_power h.nonzero h.prime (2 ^ a)
  have hsecond := tau_mul_prime_power hB' hq (2 ^ t)
  have hqfac : (B * p ^ 2 ^ a).factorization q = B.factorization q := by
    simp [Nat.factorization_mul h.nonzero (pow_ne_zero _ h.prime.ne_zero),
      h.prime.factorization_pow, hqp]
  rw [hqfac, mul_assoc] at hsecond
  have hdist := h.distinguished
  have ha : 0 < 2 ^ a := by positivity
  have ht : 0 < 2 ^ t := by positivity
  rw [pow_succ] at hqt
  have hpplus : B.factorization p + 2 ^ a + 1 = 4 * 2 ^ a := by omega
  have hqplus : B.factorization q + 2 ^ t + 1 = 3 * 2 ^ t := by omega
  rw [hdist, hpplus] at hfirst
  rw [hqt, hqplus] at hsecond
  have hfirst' : tau (B * p ^ 2 ^ a) * 3 = tau B * 4 := by
    apply mul_right_cancel₀ (Nat.ne_of_gt ha)
    simpa only [mul_assoc] using hfirst
  have hsecond' : tau (B * (p ^ 2 ^ a * q ^ 2 ^ t)) * 2 =
      tau (B * p ^ 2 ^ a) * 3 := by
    apply mul_right_cancel₀ (Nat.ne_of_gt ht)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hsecond
  nlinarith

lemma Inv.transfer {B p a r q t : ℕ} (h : Inv B p a r)
    (hq : q.Prime) (hqp : q ≠ p)
    (hv : Consecutive (p ^ 2 ^ a) (q ^ 2 ^ t))
    (hr : p ^ 2 ^ a * q ^ 2 ^ t < r)
    (hqt : B.factorization q + 1 = 2 ^ (t + 1)) :
    Inv (B * (p ^ 2 ^ a * q ^ 2 ^ t)) q t r := by
  have hu := fd_ge_two hv.1
  have hv2 := fd_ge_two hv.2.1
  have hvr : q ^ 2 ^ t < r := by nlinarith
  have hqr := (Nat.le_self_pow (by positivity) q).trans_lt hvr
  have hfac := factor_mul_two h.nonzero h.prime hq (2 ^ a) (2 ^ t)
  refine ⟨mul_ne_zero h.nonzero (mul_ne_zero (pow_ne_zero _ h.prime.ne_zero)
    (pow_ne_zero _ hq.ne_zero)), hq, h.next_prime, hvr, ?_, ?_, ?_⟩
  · rw [hfac]
    simp only [hqp, ↓reduceIte, add_zero]
    rw [pow_succ] at hqt
    omega
  · intro k hk hkr hkq
    by_cases hkp : k = p
    · subst k
      refine ⟨a + 1, ?_, ?_, ?_⟩
      · rw [hfac]
        simp only [hqp.symm, ↓reduceIte, add_zero]
        have hd := h.distinguished
        simp only [pow_succ]
        omega
      · rw [pow_succ, pow_mul]
        exact consecutive_square hv
      · intro j hj
        have hjpow := Nat.pow_le_pow_right h.prime.pos
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ a))
        exact hjpow.trans_lt hv.2.2.1
    · obtain ⟨d, hd, hud, hprev⟩ := h.ordinary k hk hkr hkp
      refine ⟨d, ?_, ?_, fun j hj => (hprev j hj).trans hv.2.2.1⟩
      · rw [hfac]
        simpa [hkp, hkq] using hd
      · have hle := hv.2.2.2 _ ⟨k, d, hk, rfl⟩ hud
        apply lt_of_le_of_ne hle
        intro heq
        exact hkq (prime_base_unique hk hq (by positivity) heq.symm)
  · intro k hk hrk
    have hkp : k ≠ p := by have := h.p_lt_r; omega
    have hkq : k ≠ q := by omega
    rw [hfac, h.absent k hk hrk]
    simp [hkp, hkq]

lemma next_prime_exists (r : ℕ) : ∃ s, s.Prime ∧ r < s ∧
    ∀ q, q.Prime → r < q → s ≤ q := by
  classical
  have hex : ∃ s, s.Prime ∧ r < s := by
    obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (r + 1)
    exact ⟨s, hsp, by omega⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun q hq hrq => Nat.find_min' hex ⟨hq, hrq⟩⟩

lemma Inv.insert_prime {B p a r s : ℕ} (h : Inv B p a r)
    (hs : s.Prime) (hrs : r < s) (hnext : ∀ q, q.Prime → r < q → s ≤ q) :
    Inv (B * r) p a s := by
  have hfac (k : ℕ) : (B * r).factorization k = B.factorization k + if k = r then 1 else 0 := by
    simp [Nat.factorization_mul h.nonzero h.next_prime.ne_zero, h.next_prime.factorization,
      Finsupp.single_apply, eq_comm]
  have hpr : p ≠ r := ne_of_lt h.p_lt_r
  refine ⟨mul_ne_zero h.nonzero h.next_prime.ne_zero, h.prime, hs, h.bound.trans hrs,
    ?_, ?_, ?_⟩
  · simpa [hfac, hpr] using h.distinguished
  · intro q hq hqs hqp
    have hqr : q ≤ r := by
      by_contra hn
      have := hnext q hq (by omega)
      omega
    by_cases heq : q = r
    · subst q
      refine ⟨0, ?_, ?_, ?_⟩
      · simp [hfac, h.absent r h.next_prime le_rfl]
      · simpa using h.bound
      · intro j hj
        omega
    · obtain ⟨t, ht, hut, hprev⟩ := h.ordinary q hq (by omega) hqp
      exact ⟨t, by simpa [hfac, heq] using ht, hut, hprev⟩
  · intro q hq hsq
    have hqr : q ≠ r := by omega
    simp [hfac, hqr, h.absent q hq (by omega)]

lemma inv_initial : Inv 4 2 0 3 := by
  have hf (q : ℕ) : (4 : ℕ).factorization q = if q = 2 then 2 else 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  refine ⟨by decide, Nat.prime_two, Nat.prime_three, by norm_num, ?_, ?_, ?_⟩
  · norm_num [hf]
  · intro q hq hq3 hq2
    have := hq.two_le
    omega
  · intro q hq h3q
    simp [hf, show q ≠ 2 by omega]

lemma Inv.multiplier_rule {B p a r v : ℕ} (h : Inv B p a r)
    (hv : Consecutive (p ^ 2 ^ a) v) : multiplier B = min r (p ^ 2 ^ a * v) := by
  have hrmem : r ∈ {m : ℕ | 0 < m ∧ tau (B * m) = 2 * tau B} :=
    ⟨h.next_prime.pos, h.prime_admissible⟩
  have hmem := Nat.sInf_mem ⟨r, hrmem⟩
  change 0 < multiplier B ∧ tau (B * multiplier B) = 2 * tau B at hmem
  apply le_antisymm _ (h.lower hv hmem.1 hmem.2)
  by_cases hr : r ≤ p ^ 2 ^ a * v
  · rw [min_eq_left hr]
    exact Nat.sInf_le hrmem
  · have hlt : p ^ 2 ^ a * v < r := by omega
    obtain ⟨q, t, hq, hqp, hveq, hqt, _⟩ := h.successor_data hv hlt
    rw [min_eq_right (by omega)]
    apply Nat.sInf_le
    constructor
    · have := fd_ge_two hv.1
      have := fd_ge_two hv.2.1
      positivity
    · rw [hveq]
      exact h.transfer_admissible hq hqp hqt

lemma Inv.step {B p a r v : ℕ} (h : Inv B p a r)
    (hv : Consecutive (p ^ 2 ^ a) v) :
    ∃ q t s w, Inv (B * multiplier B) q t s ∧ Consecutive (q ^ 2 ^ t) w ∧
      multiplier B < multiplier (B * multiplier B) ∧
      (q ^ 2 ^ t = p ^ 2 ^ a ∨ (q ^ 2 ^ t = v ∧ multiplier B = p ^ 2 ^ a * v)) := by
  have hmul := h.multiplier_rule hv
  have hne : r ≠ p ^ 2 ^ a * v := by
    intro heq
    exact (consecutive_composite hv).2 (heq ▸ h.next_prime)
  by_cases hr : r < p ^ 2 ^ a * v
  · have hm : multiplier B = r := hmul.trans (min_eq_left hr.le)
    obtain ⟨s, hs, hrs, hnext⟩ := next_prime_exists r
    have hsInv := h.insert_prime hs hrs hnext
    refine ⟨p, a, s, v, ?_, hv, ?_, Or.inl rfl⟩
    · simpa [hm] using hsInv
    · rw [hm, hsInv.multiplier_rule hv]
      exact lt_min hrs hr
  · have hr' : p ^ 2 ^ a * v < r := by omega
    have hm : multiplier B = p ^ 2 ^ a * v := hmul.trans (min_eq_right hr'.le)
    obtain ⟨q, t, hq, hqp, hveq, hqt, _⟩ := h.successor_data hv hr'
    have hv' : Consecutive (p ^ 2 ^ a) (q ^ 2 ^ t) := hveq ▸ hv
    have hInv := h.transfer hq hqp hv' (hveq ▸ hr') hqt
    obtain ⟨w, hw⟩ := consecutive_exists hInv.fd
    have hInv' : Inv (B * multiplier B) q t r := by simpa [hm, hveq] using hInv
    refine ⟨q, t, r, w, hInv', hw, ?_, Or.inr ⟨hveq.symm, hm⟩⟩
    rw [hInv'.multiplier_rule hw, hm]
    apply lt_min hr'
    have hu := fd_ge_two hv.1
    have hv2 := fd_ge_two hv.2.1
    have huv := hv.2.2.1
    have hvw := hw.2.2.1
    rw [← hveq] at hvw ⊢
    nlinarith

lemma sequence_invariant (n : ℕ) : ∃ p a r v, Inv (b n) p a r ∧
    Consecutive (p ^ 2 ^ a) v ∧ n < multiplier (b n) ∧
    (∀ x y, Consecutive x y → x < p ^ 2 ^ a →
      ∃ i, i < n ∧ multiplier (b i) = x * y) := by
  induction n with
  | zero =>
    obtain ⟨v, hv⟩ := consecutive_exists fd_two
    have hv' : Consecutive (2 ^ 2 ^ 0) v := by simpa using hv
    refine ⟨2, 0, 3, v, inv_initial, hv', ?_, ?_⟩
    · change 0 < multiplier 4
      rw [inv_initial.multiplier_rule hv']
      have := fd_ge_two hv.2.1
      simp only [pow_zero, pow_one]
      omega
    · intro x y hxy hx
      have := fd_ge_two hxy.1
      norm_num at hx
      omega
  | succ n ih =>
    obtain ⟨p, a, r, v, hInv, hv, hsize, hconsumed⟩ := ih
    obtain ⟨q, t, s, w, hInv', hw, hgrow, hmove⟩ := hInv.step hv
    refine ⟨q, t, s, w, ?_, hw, ?_, ?_⟩
    · simpa only [b] using hInv'
    · change n + 1 < multiplier (b n * multiplier (b n))
      omega
    · intro x y hxy hx
      rcases hmove with hstay | ⟨hadvance, hm⟩
      · rw [hstay] at hx
        obtain ⟨i, hi, him⟩ := hconsumed x y hxy hx
        exact ⟨i, by omega, him⟩
      · rw [hadvance] at hx
        have hxu : x ≤ p ^ 2 ^ a := by
          by_contra hn
          have := hv.2.2.2 x hxy.1 (by omega)
          omega
        rcases lt_or_eq_of_le hxu with hlt | heq
        · obtain ⟨i, hi, him⟩ := hconsumed x y hxy hlt
          exact ⟨i, by omega, him⟩
        · have hyv : y = v := by
            apply consecutive_unique _ hv
            simpa [heq] using hxy
          exact ⟨n, by omega, by simpa [heq, hyv] using hm⟩

lemma composite_occurrence {c : ℕ} (hc : ¬ c.Prime)
    (hn : ∃ n, multiplier (b n) = c) :
    ∃ u v, Consecutive u v ∧ c = u * v := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨p, a, r, v, hInv, hv, _⟩ := sequence_invariant n
  have hmin := hInv.multiplier_rule hv
  rw [hn] at hmin
  by_cases hr : r ≤ p ^ 2 ^ a * v
  · rw [min_eq_left hr] at hmin
    exact False.elim (hc (hmin ▸ hInv.next_prime))
  · exact ⟨p ^ 2 ^ a, v, hv, hmin.trans (min_eq_right (by omega))⟩

lemma consecutive_occurs {u v : ℕ} (huv : Consecutive u v) :
    ∃ n, multiplier (b n) = u * v := by
  obtain ⟨p, a, r, w, hInv, hw, hsize, hconsumed⟩ := sequence_invariant (u * v)
  have hu : u < p ^ 2 ^ a := by
    by_contra hn
    have hpu : p ^ 2 ^ a ≤ u := by omega
    have hwv := consecutive_le hw huv hpu
    have hprod := Nat.mul_le_mul hpu hwv
    have hmin := hInv.multiplier_rule hw
    have hle : multiplier (b (u * v)) ≤ p ^ 2 ^ a * w := by rw [hmin]; exact min_le_right _ _
    omega
  obtain ⟨i, _, hi⟩ := hconsumed u v huv hu
  exact ⟨i, hi⟩

end OMA.A349897Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a349897.main := by
  intro c hc hcomp
  constructor
  · intro hn
    obtain ⟨u, v, huv, heq⟩ := OMA.A349897Proof.composite_occurrence hcomp hn
    exact ⟨u, v, huv.1, huv.2.1, huv.2.2.1, huv.2.2.2, heq⟩
  · rintro ⟨u, v, hu, hv, huv, hnext, rfl⟩
    exact OMA.A349897Proof.consecutive_occurs ⟨hu, hv, huv, hnext⟩
