import OMAReductions.R_oeis_a054767_R1

/-! Reduce Bell-period minimality to its annihilating polynomial and finite prime-factor tests.
Credit: @brentglasgow. The three polynomial-period lemmas below are reused from
proofs/oeis-a054767.R1.H1.lean at upstream commit
7c3171e3372669ad5988458344eee24e04be4668.
The finite-test method is from Montgomery, Nahm and Wagstaff (2010), section 1:
https://www.cerias.purdue.edu/assets/pdf/bibtex_archive/2010-01.pdf -/

namespace BellPolynomialCertificate
open Polynomial Finset

private lemma prod_X_sub_eq_X_pow_sub_X {p : ℕ} (hp : p.Prime) :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = X ^ p - X := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ j ∈ range p, (X - C (j : ZMod p)) = ∏ a : ZMod p, (X - C a) := by
    refine Finset.prod_nbij' (fun j => (j : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro _ _; rfl
  rw [h1]
  have hdvd : (∏ a : ZMod p, (X - C a)) ∣ X ^ p - X := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, ZMod.pow_card,
        sub_self]
  have hmon1 : (∏ a : ZMod p, (X - C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hmon2 : (X ^ p - X : Polynomial (ZMod p)).Monic := by
    have hlt : (X : Polynomial (ZMod p)).degree < (X ^ p : Polynomial (ZMod p)).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.one_lt
    exact (Polynomial.monic_X_pow p).sub_of_left hlt
  have hdeg1 : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [ZMod.card p]
  have hdeg2 : (X ^ p - X : Polynomial (ZMod p)).natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le p) ?_)
    rw [Polynomial.natDegree_X]; exact hp.one_le
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm

private lemma sum_pow_eq_div {p : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ range p, p ^ k = (p ^ p - 1) / (p - 1) := by
  have hgeom : (p - 1) * ∑ k ∈ range p, p ^ k = p ^ p - 1 := by
    have h := geom_sum_mul (p : ℤ) p
    have hge1 : 1 ≤ p ^ p := Nat.one_le_pow p p (by omega)
    zify [show 1 ≤ p by omega, hge1]
    linarith
  rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]

private lemma dvd_X_pow_period_sub_one {p : ℕ} (hp : p.Prime) :
    (X ^ p - X - 1 : Polynomial (ZMod p)) ∣ X ^ ((p ^ p - 1) / (p - 1)) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Polynomial (ZMod p) := X ^ p - X - 1
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span ({M} : Set (Polynomial (ZMod p)))
  let π : Polynomial (ZMod p) →+* Polynomial (ZMod p) ⧸ I := Ideal.Quotient.mk I
  let x : Polynomial (ZMod p) ⧸ I := π X
  have hx_rel : x ^ p = x + 1 := by
    have hM0 : π M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton M))
    have h1 : x ^ p - x - 1 = 0 := by simpa [x, M, map_sub, map_pow, map_one] using hM0
    exact eq_add_of_sub_eq' (sub_eq_zero.mp h1)
  have hchar : CharP (Polynomial (ZMod p) ⧸ I) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      have hcast : π (C (n : ZMod p)) = 0 := by simpa [map_natCast] using hn
      have hmem : C (n : ZMod p) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hcast
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨Q, hQ⟩ := hmem
      by_contra hndvd
      have hc_ne0 : (n : ZMod p) ≠ 0 := by
        intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
      have hQ_ne0 : Q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hQ; exact hc_ne0 (C_eq_zero.mp hQ)
      have hdegM : M.natDegree = p := by
        have hp2 : 2 ≤ p := hp.two_le
        have h1 : (X ^ p - X - 1 : Polynomial (ZMod p)) = X ^ p + (-(X + 1)) := by ring
        dsimp [M]; rw [h1]
        have hlt : (-(X + 1) : Polynomial (ZMod p)).natDegree < (X ^ p : Polynomial (ZMod p)).natDegree := by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
          have : (X + 1 : Polynomial (ZMod p)).natDegree ≤ 1 := by compute_degree!
          omega
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hM_ne0 : M ≠ 0 := by
        intro h0; rw [h0] at hdegM; simp at hdegM; have := hp.two_le; omega
      have hdeg_lhs : (C (n : ZMod p)).natDegree = 0 := Polynomial.natDegree_C _
      have hdeg_rhs : (M * Q).natDegree = M.natDegree + Q.natDegree :=
        Polynomial.natDegree_mul hM_ne0 hQ_ne0
      rw [hQ, hdeg_rhs, hdegM] at hdeg_lhs
      have := hp.two_le
      omega
    · intro hdvd
      have : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      have h1 : ((n : ℕ) : Polynomial (ZMod p) ⧸ I) = π (C (n : ZMod p)) := by simp
      rw [h1, this, map_zero, map_zero]
  have hfrob : ∀ k : ℕ, x ^ (p ^ k) = x + (k : Polynomial (ZMod p) ⧸ I) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, hx_rel]
      have hk_pow : ((k : Polynomial (ZMod p) ⧸ I)) ^ p = (k : Polynomial (ZMod p) ⧸ I) := by
        have h1 : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card _
        have h2 := congrArg (fun a : ZMod p => π (C a)) h1
        rw [map_pow, map_pow, map_natCast, map_natCast] at h2
        exact h2
      rw [hk_pow]
      push_cast
      ring
  have hprod : x ^ ((p ^ p - 1) / (p - 1)) = 1 := by
    rw [← sum_pow_eq_div hp.two_le, ← Finset.prod_pow_eq_pow_sum]
    have h1 : ∏ k ∈ range p, x ^ (p ^ k) = ∏ k ∈ range p, (x + (k : Polynomial (ZMod p) ⧸ I)) :=
      Finset.prod_congr rfl fun k _ => hfrob k
    rw [h1]
    have h2 : ∏ k ∈ range p, (x + (k : Polynomial (ZMod p) ⧸ I)) =
        ∏ j ∈ range p, (x - (j : Polynomial (ZMod p) ⧸ I)) := by
      refine Finset.prod_nbij' (fun k => if k = 0 then 0 else p - k)
        (fun j => if j = 0 then 0 else p - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; split_ifs <;> omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; split_ifs <;> omega
      · intro k hk; rw [Finset.mem_range] at hk; split_ifs <;> omega
      · intro j hj; rw [Finset.mem_range] at hj; split_ifs <;> omega
      · intro k hk
        rw [Finset.mem_range] at hk
        split_ifs with hk0
        · subst hk0; simp
        · have hsub : ((p - k : ℕ) : Polynomial (ZMod p) ⧸ I) = -(k : Polynomial (ZMod p) ⧸ I) := by
            have hadd : ((p - k : ℕ) : Polynomial (ZMod p) ⧸ I) + (k : Polynomial (ZMod p) ⧸ I) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : k ≤ p), CharP.cast_eq_zero]
            exact eq_neg_of_add_eq_zero_left hadd
          rw [hsub, sub_neg_eq_add]
    rw [h2]
    have h3 : ∏ j ∈ range p, (x - (j : Polynomial (ZMod p) ⧸ I)) =
        π (∏ j ∈ range p, (X - C (j : ZMod p))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => by simp [x]
    rw [h3, prod_X_sub_eq_X_pow_sub_X hp]
    simp only [map_sub, map_pow, ← show x = π X from rfl]
    rw [hx_rel]
    ring
  have hzero : π (X ^ ((p ^ p - 1) / (p - 1)) - 1) = 0 := by
    simp only [map_sub, map_pow, map_one, ← show x = π X from rfl, hprod, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

end BellPolynomialCertificate
namespace BellPeriodCertificate

lemma least_period_dvd {α : Type*} {f : ℕ → α} {d m : ℕ}
    (hd : 0 < d) (hdp : Function.Periodic f d)
    (hmin : ∀ k, 0 < k → Function.Periodic f k → d ≤ k)
    (hmp : Function.Periodic f m) : d ∣ m := by
  have hrem : Function.Periodic f (m % d) := by
    intro n
    have he : (n + m % d) + (m / d) * d = n + m := by
      have hm := Nat.mod_add_div m d
      nlinarith
    calc
      f (n + m % d) = f ((n + m % d) + (m / d) * d) := (hdp.nat_mul (m / d) _).symm
      _ = f (n + m) := congrArg f he
      _ = f n := hmp n
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have := hmin (m % d) (Nat.pos_of_ne_zero hn) hrem
  have := Nat.mod_lt m hd
  omega

lemma minimality_of_prime_tests {α : Type*} {f : ℕ → α} {N : ℕ}
    (hNpos : 0 < N) (hN : Function.Periodic f N)
    (htest : ∀ q : ℕ, q.Prime → q ∣ N → ¬ Function.Periodic f (N / q)) :
    ∀ m : ℕ, 0 < m → Function.Periodic f m → N ≤ m := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ Function.Periodic f d := ⟨N, hNpos, hN⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ Function.Periodic f d := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → Function.Periodic f k → d ≤ k :=
    fun k hk hkp => Nat.find_min' hex ⟨hk, hkp⟩
  have hdiv : d ∣ N := least_period_dvd hd.1 hd.2 hmin hN
  obtain ⟨k, hk⟩ := hdiv
  have hkone : k = 1 := by
    by_contra hkone
    obtain ⟨q, hq, t, hkt⟩ := Nat.exists_prime_and_dvd hkone
    have hqN : q ∣ N := by
      rw [hk, hkt]
      exact dvd_mul_of_dvd_right (dvd_mul_right q t) d
    apply htest q hq hqN
    rw [hk, hkt, show d * (q * t) = (t * d) * q by ring,
      Nat.mul_div_cancel _ hq.pos]
    exact hd.2.nat_mul t
  have hNd : N = d := by simpa [hkone] using hk
  simpa [hNd] using hmin

end BellPeriodCertificate

namespace OMA.R_oeis_a054767_R1_H2_R1
open Polynomial

/-- A period of Bell residues annihilates the shift modulo the Touchard polynomial. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m ∈ OMA.S_oeis_a054767.positiveBellPeriods p,
    (X ^ p - X - 1 : Polynomial (ZMod p)) ∣ X ^ m - 1

/-- Each prime-factor quotient fails the polynomial period test. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ q : ℕ, q.Prime → q ∣ (p ^ p - 1) / (p - 1) →
    ¬ (X ^ p - X - 1 : Polynomial (ZMod p)) ∣
      X ^ (((p ^ p - 1) / (p - 1)) / q) - 1

theorem main : H1 → H2 → OMA.R_oeis_a054767_R1.H2 := by
  intro hA hT p hp m hm
  have : Fact p.Prime := ⟨hp⟩
  let N := (p ^ p - 1) / (p - 1)
  let P : Polynomial (ZMod p) := X ^ p - X - 1
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span ({P} : Set (Polynomial (ZMod p)))
  let π : Polynomial (ZMod p) →+* Polynomial (ZMod p) ⧸ I := Ideal.Quotient.mk I
  let x : Polynomial (ZMod p) ⧸ I := π X
  have hz (k : ℕ) : π (X ^ k - 1) = x ^ k - 1 := by simp [x]
  have hpow (k : ℕ) : x ^ k = 1 ↔ P ∣ X ^ k - 1 := by
    constructor
    · intro hk
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [hz, hk, sub_self]
    · intro hk
      have he : π (X ^ k - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hk)
      rw [hz] at he
      exact sub_eq_zero.mp he
  have hNpos : 0 < N := by
    have hsum := BellPolynomialCertificate.sum_pow_eq_div hp.two_le
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hge : 1 ≤ ∑ k ∈ Finset.range p, p ^ k := by
      have := Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _) h0
      simpa using this
    omega
  have hNpow : x ^ N = 1 := (hpow N).mpr
    (BellPolynomialCertificate.dvd_X_pow_period_sub_one hp)
  have hNp : Function.Periodic (fun n : ℕ => x ^ n) N := by
    intro n
    change x ^ (n + N) = x ^ n
    rw [pow_add, hNpow, mul_one]
  have htests (q : ℕ) (hq : q.Prime) (hqN : q ∣ N) :
      ¬ Function.Periodic (fun n : ℕ => x ^ n) (N / q) := by
    intro h
    apply hT p hp q hq hqN
    apply (hpow (N / q)).mp
    simpa using h 0
  apply BellPeriodCertificate.minimality_of_prime_tests hNpos hNp htests m hm.1
  intro n
  change x ^ (n + m) = x ^ n
  rw [pow_add, (hpow m).mpr (hA p hp m hm), mul_one]

end OMA.R_oeis_a054767_R1_H2_R1
