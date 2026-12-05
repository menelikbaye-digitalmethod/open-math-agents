import OMAReductions.R_wp_sister_beiter_conjecture_R1
import Mathlib

/-!
# Step wp-sister-beiter-conjecture.R1.H1: Bachman's bound

For primes `3 ≤ p ≤ q ≤ r` every coefficient `c` of `Φ_{pqr}` satisfies `4 |c| ≤ 3p`, that is
`A(pqr) ≤ p - ⌈p/4⌉`. This is the corollary `A(pqr) ≤ p - ⌈p/4⌉` of the main theorem of
G. Bachman, On the coefficients of ternary cyclotomic polynomials, J. Number Theory 100 (2003)
104-116. The proof follows the later and stronger bound of B. Bzdęga, Bounds on ternary cyclotomic
coefficients, Acta Arith. 144 (2010) 5-16 (arXiv:0812.4024), Theorem 1, which rests on Bloom's
formula (D. M. Bloom, Amer. Math. Monthly 75 (1968) 370-372).

1. Bloom's formula (`coeff_formula`). From `Φ_{pq}(X^r) = Φ_{pqr} Φ_{pq}` and
   `Φ_p(X^q) = Φ_{pq} Φ_p` one gets
   `Φ_{pqr} (X^{pq} - 1)(X - 1)(X^{qr} - 1)(X^{pr} - 1) = (X^{pqr} - 1)(X^r - 1)(X^q - 1)(X^p - 1)`,
   and multiplying by four geometric sums gives, for `n < pqr`,
   `a(n) = ∑_{k=n-p+1}^{n} (S_k - S_{k-q} - S_{k-r} + S_{k-q-r})`, where `S_k` counts the
   representations `k = a qr + b pr + c pq` with `a < p`, `b < q`, `c < r` (at most one).
2. Bzdęga's numbers (`Tern`). With residues `a_k, b_k, c_k` of `k (qr)⁻¹ mod p`, `k (pr)⁻¹ mod q`,
   `k (pq)⁻¹ mod r`, the integer `F_k = (a_k qr + b_k pr + c_k pq - k) / pqr` lies in `{0, 1, 2}`
   on the indices used, `S_k = [F_k = 0]`, the steps `F_k - F_{k-q}` and `F_k - F_{k-r}` are
   given by Bzdęga's Lemma 2 (`step_Q`, `step_R`), and Lemma 1 bounds `a_k` at zeros and twos.
3. Bzdęga's case analysis (`local_bound`, `local_bound_neg`): the contribution of each `k` is at
   most the number of intervals among five (in terms of `q' = q⁻¹`, `r' = r⁻¹ mod p` and
   `γ = ⌊n/qr⌋ + 1`) that contain `a_k`; the 81 value patterns of `(F_k, F_{k-q}, F_{k-r},
   F_{k-q-r})` are checked by `omega`.
4. Counting (`count_set`): on a window of `p` consecutive indices `k ↦ a_k` is injective, so each
   interval is met at most its length times; the resulting bounds imply `4 |a(n)| ≤ 3p`
   (`final_arith`, Bachman's corollary from Bzdęga's `A ≤ min(2α + β*, p - β*)`).
5. The cases `p = q` or `q = r` reduce by `Φ_{nm}(X) = Φ_n(X^m)` to binary or prime cyclotomic
   polynomials, whose coefficients are `-1`, `0` or `1` (`binary_coeff_bound`).
-/

namespace OMA.Bachman

open Polynomial Finset

/-- `Φ_{pq} (X^q - 1)(X^p - 1) = (X^{pq} - 1)(X - 1)` for different primes `p`, `q`. -/
theorem binary_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ q - 1) * (X ^ p - 1) = (X ^ (p * q) - 1) * (X - 1) := by
  have := Fact.mk hp
  have h1 : expand ℤ q (cyclotomic p ℤ) = cyclotomic (p * q) ℤ * cyclotomic p ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq
      (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm) ℤ
  have h2 : cyclotomic p ℤ * (X - 1) = X ^ p - 1 := by
    rw [cyclotomic_prime, geom_sum_mul]
  have h3 : expand ℤ q (cyclotomic p ℤ) * (X ^ q - 1) = X ^ (p * q) - 1 := by
    have := congrArg (expand ℤ q) h2
    simp only [map_mul, map_sub, map_one, map_pow, expand_X] at this
    rw [← pow_mul, mul_comm q p] at this
    exact this
  calc cyclotomic (p * q) ℤ * (X ^ q - 1) * (X ^ p - 1)
      = cyclotomic (p * q) ℤ * (X ^ q - 1) * (cyclotomic p ℤ * (X - 1)) := by rw [h2]
    _ = (cyclotomic (p * q) ℤ * cyclotomic p ℤ) * (X ^ q - 1) * (X - 1) := by ring
    _ = expand ℤ q (cyclotomic p ℤ) * (X ^ q - 1) * (X - 1) := by rw [h1]
    _ = (X ^ (p * q) - 1) * (X - 1) := by rw [h3]

/-- The product formula behind Bloom's expansion of a ternary cyclotomic polynomial. -/
theorem ternary_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ *
        ((X ^ (p * q) - 1) * (X - 1) * (X ^ (q * r) - 1) * (X ^ (p * r) - 1)) =
      (X ^ (p * q * r) - 1) * (X ^ r - 1) * (X ^ q - 1) * (X ^ p - 1) := by
  have hb := binary_identity hp hq hpq
  have hr' : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).1 h).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).1 h).symm
  have h1 : expand ℤ r (cyclotomic (p * q) ℤ) =
      cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hr hr' ℤ
  have h2 := congrArg (expand ℤ r) hb
  simp only [map_mul, map_sub, map_one, map_pow, expand_X] at h2
  rw [h1, ← pow_mul, ← pow_mul, ← pow_mul] at h2
  have e1 : r * q = q * r := mul_comm r q
  have e2 : r * p = p * r := mul_comm r p
  have e3 : r * (p * q) = p * q * r := by ring
  rw [e1, e2, e3] at h2
  calc cyclotomic (p * q * r) ℤ *
        ((X ^ (p * q) - 1) * (X - 1) * (X ^ (q * r) - 1) * (X ^ (p * r) - 1))
      = cyclotomic (p * q * r) ℤ *
        ((cyclotomic (p * q) ℤ * (X ^ q - 1) * (X ^ p - 1)) * (X ^ (q * r) - 1) *
          (X ^ (p * r) - 1)) := by rw [hb]
    _ = (cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ * (X ^ (q * r) - 1) *
          (X ^ (p * r) - 1)) * (X ^ q - 1) * (X ^ p - 1) := by ring
    _ = (X ^ (p * q * r) - 1) * (X ^ r - 1) * (X ^ q - 1) * (X ^ p - 1) := by rw [h2]

/-- A geometric sum in `X ^ d`. -/
theorem geom_X (d m : ℕ) :
    (∑ i ∈ range m, (X : ℤ[X]) ^ (i * d)) * (X ^ d - 1) = X ^ (m * d) - 1 := by
  have := geom_sum_mul ((X : ℤ[X]) ^ d) m
  simp only [← pow_mul] at this
  rw [mul_comm d m] at this
  simpa [mul_comm] using this

theorem X_pow_sub_one_ne_zero {n : ℕ} (hn : 0 < n) : (X ^ n - 1 : ℤ[X]) ≠ 0 := by
  have := X_pow_sub_C_ne_zero (R := ℤ) hn 1
  simpa using this

/-- Bloom's identity: `Φ_{pqr} (X^{pqr} - 1)^2 = (X^r - 1)(X^q - 1) G_p G_a G_b G_c` with the
geometric sums `G_p = ∑_{j<p} X^j`, `G_a = ∑_{a<p} X^{a qr}`, `G_b = ∑_{b<q} X^{b rp}`,
`G_c = ∑_{c<r} X^{c pq}`. -/
theorem bloom_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * (X ^ (p * q * r) - 1) ^ 2 =
      (X ^ r - 1) * (X ^ q - 1) * ((∑ j ∈ range p, (X : ℤ[X]) ^ j) *
        ((∑ a ∈ range p, X ^ (a * (q * r))) * (∑ b ∈ range q, X ^ (b * (p * r))) *
          (∑ c ∈ range r, X ^ (c * (p * q))))) := by
  have hK := ternary_identity hp hq hr hpq hpr hqr
  have ga := geom_X (q * r) p
  have gb := geom_X (p * r) q
  have gc := geom_X (p * q) r
  have gp : (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X - 1) = X ^ p - 1 := geom_sum_mul X p
  rw [show p * (q * r) = p * q * r by ring] at ga
  rw [show q * (p * r) = p * q * r by ring] at gb
  rw [show r * (p * q) = p * q * r by ring] at gc
  set Φ := cyclotomic (p * q * r) ℤ
  set N := p * q * r
  set Ga := ∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))
  set Gb := ∑ b ∈ range q, (X : ℤ[X]) ^ (b * (p * r))
  set Gc := ∑ c ∈ range r, (X : ℤ[X]) ^ (c * (p * q))
  set Gp := ∑ j ∈ range p, (X : ℤ[X]) ^ j
  have hN : 0 < N := by
    have := hp.pos; have := hq.pos; have := hr.pos; positivity
  have key : Φ * (X ^ N - 1) ^ 3 * (X ^ p - 1) =
      (X ^ N - 1) * (X ^ r - 1) * (X ^ q - 1) * (X ^ p - 1) * (Ga * Gb * Gc * Gp) := by
    calc Φ * (X ^ N - 1) ^ 3 * (X ^ p - 1)
        = Φ * ((Gc * (X ^ (p * q) - 1)) * (Ga * (X ^ (q * r) - 1)) *
            (Gb * (X ^ (p * r) - 1))) * (Gp * (X - 1)) := by rw [ga, gb, gc, gp]; ring
      _ = (Φ * ((X ^ (p * q) - 1) * (X - 1) * (X ^ (q * r) - 1) * (X ^ (p * r) - 1))) *
            (Ga * Gb * Gc * Gp) := by ring
      _ = _ := by rw [hK]
  have hne : (X ^ N - 1 : ℤ[X]) * (X ^ p - 1) ≠ 0 :=
    mul_ne_zero (X_pow_sub_one_ne_zero hN) (X_pow_sub_one_ne_zero hp.pos)
  apply mul_left_cancel₀ hne
  calc (X ^ N - 1) * (X ^ p - 1) * (Φ * (X ^ N - 1) ^ 2)
      = Φ * (X ^ N - 1) ^ 3 * (X ^ p - 1) := by ring
    _ = (X ^ N - 1) * (X ^ r - 1) * (X ^ q - 1) * (X ^ p - 1) * (Ga * Gb * Gc * Gp) := key
    _ = _ := by ring

/-- The number of representations `k = a qr + b pr + c pq` with `a < p`, `b < q`, `c < r`. -/
noncomputable def tc (p q r k : ℕ) : ℤ :=
  (((range p ×ˢ range q) ×ˢ range r).filter
    (fun x => x.1.1 * (q * r) + x.1.2 * (p * r) + x.2 * (p * q) = k)).card

theorem coeff_T (p q r k : ℕ) :
    ((∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) * (∑ b ∈ range q, X ^ (b * (p * r))) *
      (∑ c ∈ range r, X ^ (c * (p * q)))).coeff k = tc p q r k := by
  have hT : (∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) * (∑ b ∈ range q, X ^ (b * (p * r))) *
      (∑ c ∈ range r, X ^ (c * (p * q))) = ∑ x ∈ (range p ×ˢ range q) ×ˢ range r,
        (X : ℤ[X]) ^ (x.1.1 * (q * r) + x.1.2 * (p * r) + x.2 * (p * q)) := by
    rw [Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum, ← pow_add]
    exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans
      Finset.sum_comm
  rw [hT, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, tc]
  simp only [eq_comm]

/-- Coefficients of a ternary cyclotomic polynomial below `pqr` (Bloom's formula). -/
theorem coeff_formula {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {n : ℕ} (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n = ∑ j ∈ range p,
      ((if j + (q + r) ≤ n then tc p q r (n - (j + (q + r))) else 0) -
        (if j + q ≤ n then tc p q r (n - (j + q)) else 0) -
        (if j + r ≤ n then tc p q r (n - (j + r)) else 0) +
        (if j ≤ n then tc p q r (n - j) else 0)) := by
  have hB := bloom_identity hp hq hr hpq hpr hqr
  set Φ := cyclotomic (p * q * r) ℤ
  set N := p * q * r
  set T := (∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) * (∑ b ∈ range q, X ^ (b * (p * r))) *
      (∑ c ∈ range r, X ^ (c * (p * q))) with hTdef
  have hL : (Φ * (X ^ N - 1) ^ 2).coeff n = Φ.coeff n := by
    have : Φ * (X ^ N - 1) ^ 2 = Φ + X ^ N * (Φ * (X ^ N - 2)) := by ring
    rw [this, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hR : (X ^ r - 1) * (X ^ q - 1) * ((∑ j ∈ range p, (X : ℤ[X]) ^ j) * T) =
      ∑ j ∈ range p, (X ^ (j + (q + r)) * T - X ^ (j + q) * T - X ^ (j + r) * T + X ^ j * T) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hL, hB, hR, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul', hTdef, coeff_T]

end OMA.Bachman

namespace OMA.Bachman

/-- Bzdęga's case analysis for one index `k`, in integer form. The four values `x0 = F_k`,
`y0 = F_{k-q}`, `z0 = F_{k-r}`, `w0 = F_{k-q-r}` lie in `{0, 1, 2}`; the four difference
relations and the residues `a1 = a_{k-q}`, `a2 = a_{k-r}`, `a3 = a_{k-q-r}` of `a = a_k` are as
in Bzdęga's Lemma 2, and `γ` separates the residues of the zeros and the twos (Lemma 1). Then the
contribution `D = [x0 = 0] - [y0 = 0] - [z0 = 0] + [w0 = 0]` of `k` to the coefficient is at most
the number of the intervals `P1`, `P3a`, `P3b` containing `a`, and `-D` is at most the number of
the intervals `P2`, `P4` containing it. -/
theorem local_bound {p q' r' pq' pr' a b c a1 a2 a3 γ x0 y0 z0 w0 : ℤ}
    (ha : 0 ≤ a) (ha' : a < p) (hq0 : 0 < q') (hq1 : q' < p) (hr0 : 0 < r') (hr1 : r' < p)
    (hx : 0 ≤ x0 ∧ x0 ≤ 2) (hy : 0 ≤ y0 ∧ y0 ≤ 2) (hz : 0 ≤ z0 ∧ z0 ≤ 2) (hw : 0 ≤ w0 ∧ w0 ≤ 2)
    (h2 : (q' ≤ a ∧ a2 = a - q') ∨ (a < q' ∧ a2 = a - q' + p))
    (h3 : (r' ≤ a2 ∧ a3 = a2 - r') ∨ (a2 < r' ∧ a3 = a2 - r' + p))
    (lx : (a < r' ∧ c < pr' ∧ x0 - y0 = -1) ∨ (a < r' ∧ pr' ≤ c ∧ x0 = y0) ∨
      (r' ≤ a ∧ c < pr' ∧ x0 = y0) ∨ (r' ≤ a ∧ pr' ≤ c ∧ x0 - y0 = 1))
    (lx' : (a < q' ∧ b < pq' ∧ x0 - z0 = -1) ∨ (a < q' ∧ pq' ≤ b ∧ x0 = z0) ∨
      (q' ≤ a ∧ b < pq' ∧ x0 = z0) ∨ (q' ≤ a ∧ pq' ≤ b ∧ x0 - z0 = 1))
    (lz : (a2 < r' ∧ c < pr' ∧ z0 - w0 = -1) ∨ (a2 < r' ∧ pr' ≤ c ∧ z0 = w0) ∨
      (r' ≤ a2 ∧ c < pr' ∧ z0 = w0) ∨ (r' ≤ a2 ∧ pr' ≤ c ∧ z0 - w0 = 1))
    (ly : (a1 < q' ∧ b < pq' ∧ y0 - w0 = -1) ∨ (a1 < q' ∧ pq' ≤ b ∧ y0 = w0) ∨
      (q' ≤ a1 ∧ b < pq' ∧ y0 = w0) ∨ (q' ≤ a1 ∧ pq' ≤ b ∧ y0 - w0 = 1))
    (gx0 : x0 = 0 → a < γ) (gx2 : x0 = 2 → γ ≤ a)
    (gy0 : y0 = 0 → a1 < γ) (gy2 : y0 = 2 → γ ≤ a1)
    (gz0 : z0 = 0 → a2 < γ) (gz2 : z0 = 2 → γ ≤ a2)
    (gw0 : w0 = 0 → a3 < γ) (gw2 : w0 = 2 → γ ≤ a3)
    {d0 d1 d2 d3 e1 e3 e4 : ℤ}
    (hd0 : (x0 = 0 ∧ d0 = 1) ∨ (x0 ≠ 0 ∧ d0 = 0))
    (hd1 : (y0 = 0 ∧ d1 = 1) ∨ (y0 ≠ 0 ∧ d1 = 0))
    (hd2 : (z0 = 0 ∧ d2 = 1) ∨ (z0 ≠ 0 ∧ d2 = 0))
    (hd3 : (w0 = 0 ∧ d3 = 1) ∨ (w0 ≠ 0 ∧ d3 = 0))
    (he1 : ((q' + r' - p ≤ a ∧ a < q' ∧ a < r') ∧ e1 = 1) ∨
      (¬ (q' + r' - p ≤ a ∧ a < q' ∧ a < r') ∧ e1 = 0))
    (he3 : ((γ + q' + r' - 2 * p ≤ a ∧ a < γ ∧ a < q' + r' - p) ∧ e3 = 1) ∨
      (¬ (γ + q' + r' - 2 * p ≤ a ∧ a < γ ∧ a < q' + r' - p) ∧ e3 = 0))
    (he4 : ((γ ≤ a ∧ q' + r' ≤ a ∧ a < γ + q' + r') ∧ e4 = 1) ∨
      (¬ (γ ≤ a ∧ q' + r' ≤ a ∧ a < γ + q' + r') ∧ e4 = 0)) :
    d0 - d1 - d2 + d3 ≤ e1 + e3 + e4 := by
  obtain ⟨hx0, hx2⟩ := hx
  obtain ⟨hy0, hy2⟩ := hy
  obtain ⟨hz0, hz2⟩ := hz
  obtain ⟨hw0, hw2⟩ := hw
  have e1n : 0 ≤ e1 := by rcases he1 with h | h <;> omega
  have e3n : 0 ≤ e3 := by rcases he3 with h | h <;> omega
  have e4n : 0 ≤ e4 := by rcases he4 with h | h <;> omega
  interval_cases x0 <;> interval_cases y0 <;> interval_cases z0 <;> interval_cases w0 <;>
    omega

/-- The lower half of Bzdęga's case analysis: `-D` is at most the number of the intervals `P2`,
`P4a`, `P4b` containing `a`. -/
theorem local_bound_neg {p q' r' pq' pr' a b c a1 a2 a3 γ x0 y0 z0 w0 : ℤ}
    (hq0 : 0 < q') (hq1 : q' < p) (hr0 : 0 < r') (hr1 : r' < p)
    (hx : 0 ≤ x0 ∧ x0 ≤ 2) (hy : 0 ≤ y0 ∧ y0 ≤ 2) (hz : 0 ≤ z0 ∧ z0 ≤ 2) (hw : 0 ≤ w0 ∧ w0 ≤ 2)
    (h1 : (r' ≤ a ∧ a1 = a - r') ∨ (a < r' ∧ a1 = a - r' + p))
    (h2 : (q' ≤ a ∧ a2 = a - q') ∨ (a < q' ∧ a2 = a - q' + p))
    (h3 : (r' ≤ a2 ∧ a3 = a2 - r') ∨ (a2 < r' ∧ a3 = a2 - r' + p))
    (lx : (a < r' ∧ c < pr' ∧ x0 - y0 = -1) ∨ (a < r' ∧ pr' ≤ c ∧ x0 = y0) ∨
      (r' ≤ a ∧ c < pr' ∧ x0 = y0) ∨ (r' ≤ a ∧ pr' ≤ c ∧ x0 - y0 = 1))
    (lx' : (a < q' ∧ b < pq' ∧ x0 - z0 = -1) ∨ (a < q' ∧ pq' ≤ b ∧ x0 = z0) ∨
      (q' ≤ a ∧ b < pq' ∧ x0 = z0) ∨ (q' ≤ a ∧ pq' ≤ b ∧ x0 - z0 = 1))
    (lz : (a2 < r' ∧ c < pr' ∧ z0 - w0 = -1) ∨ (a2 < r' ∧ pr' ≤ c ∧ z0 = w0) ∨
      (r' ≤ a2 ∧ c < pr' ∧ z0 = w0) ∨ (r' ≤ a2 ∧ pr' ≤ c ∧ z0 - w0 = 1))
    (ly : (a1 < q' ∧ b < pq' ∧ y0 - w0 = -1) ∨ (a1 < q' ∧ pq' ≤ b ∧ y0 = w0) ∨
      (q' ≤ a1 ∧ b < pq' ∧ y0 = w0) ∨ (q' ≤ a1 ∧ pq' ≤ b ∧ y0 - w0 = 1))
    (gx0 : x0 = 0 → a < γ) (gx2 : x0 = 2 → γ ≤ a)
    (gy0 : y0 = 0 → a1 < γ) (gy2 : y0 = 2 → γ ≤ a1)
    (gz0 : z0 = 0 → a2 < γ) (gz2 : z0 = 2 → γ ≤ a2)
    (gw0 : w0 = 0 → a3 < γ) (gw2 : w0 = 2 → γ ≤ a3)
    {d0 d1 d2 d3 e2 e5 e6 : ℤ}
    (hd0 : (x0 = 0 ∧ d0 = 1) ∨ (x0 ≠ 0 ∧ d0 = 0))
    (hd1 : (y0 = 0 ∧ d1 = 1) ∨ (y0 ≠ 0 ∧ d1 = 0))
    (hd2 : (z0 = 0 ∧ d2 = 1) ∨ (z0 ≠ 0 ∧ d2 = 0))
    (hd3 : (w0 = 0 ∧ d3 = 1) ∨ (w0 ≠ 0 ∧ d3 = 0))
    (he2 : ((q' ≤ a ∧ r' ≤ a ∧ a < q' + r') ∧ e2 = 1) ∨
      (¬ (q' ≤ a ∧ r' ≤ a ∧ a < q' + r') ∧ e2 = 0))
    (he5 : ((r' ≤ a ∧ γ + q' - p ≤ a ∧ a < q' ∧ a < γ + r') ∧ e5 = 1) ∨
      (¬ (r' ≤ a ∧ γ + q' - p ≤ a ∧ a < q' ∧ a < γ + r') ∧ e5 = 0))
    (he6 : ((q' ≤ a ∧ γ + r' - p ≤ a ∧ a < r' ∧ a < γ + q') ∧ e6 = 1) ∨
      (¬ (q' ≤ a ∧ γ + r' - p ≤ a ∧ a < r' ∧ a < γ + q') ∧ e6 = 0)) :
    -(d0 - d1 - d2 + d3) ≤ e2 + e5 + e6 := by
  obtain ⟨hx0, hx2⟩ := hx
  obtain ⟨hy0, hy2⟩ := hy
  obtain ⟨hz0, hz2⟩ := hz
  obtain ⟨hw0, hw2⟩ := hw
  have e2n : 0 ≤ e2 := by rcases he2 with h | h <;> omega
  have e5n : 0 ≤ e5 := by rcases he5 with h | h <;> omega
  have e6n : 0 ≤ e6 := by rcases he6 with h | h <;> omega
  interval_cases x0 <;> interval_cases y0 <;> interval_cases z0 <;> interval_cases w0 <;>
    omega

end OMA.Bachman

namespace OMA.Bachman

/-- `(s - t) mod m` for residues `s`, `t`. -/
theorem emod_sub_cases {m s t : ℤ} (_hm : 0 < m) (hs : 0 ≤ s) (hs' : s < m) (ht : 0 ≤ t)
    (ht' : t < m) :
    (t ≤ s ∧ (s - t) % m = s - t) ∨ (s < t ∧ (s - t) % m = s - t + m) := by
  rcases le_or_gt t s with h | h
  · exact Or.inl ⟨h, Int.emod_eq_of_lt (by omega) (by omega)⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The data of a ternary index: three positive coprime moduli with inverses of the
complementary products. -/
structure Tern where
  P : ℤ
  Q : ℤ
  R : ℤ
  IA : ℤ
  IB : ℤ
  IC : ℤ
  hP : 1 < P
  hQ : 1 < Q
  hR : 1 < R
  cPQ : IsCoprime P Q
  cPR : IsCoprime P R
  cQR : IsCoprime Q R
  dA : P ∣ IA * (Q * R) - 1
  dB : Q ∣ IB * (P * R) - 1
  dC : R ∣ IC * (P * Q) - 1

namespace Tern

variable (T : Tern)

def a (x : ℤ) : ℤ := (x * T.IA) % T.P
def b (x : ℤ) : ℤ := (x * T.IB) % T.Q
def c (x : ℤ) : ℤ := (x * T.IC) % T.R
def N : ℤ := T.P * T.Q * T.R
def G (x : ℤ) : ℤ := T.a x * (T.Q * T.R) + T.b x * (T.P * T.R) + T.c x * (T.P * T.Q) - x
def F (x : ℤ) : ℤ := T.G x / T.N
/-- `r' = r⁻¹ mod p`, `q' = q⁻¹ mod p`, `p⁻¹ mod q`, `p⁻¹ mod r`. -/
def r' : ℤ := T.a T.Q
def q' : ℤ := T.a T.R
def pq' : ℤ := T.b T.R
def pr' : ℤ := T.c T.Q

theorem P_pos : 0 < T.P := by have := T.hP; omega
theorem Q_pos : 0 < T.Q := by have := T.hQ; omega
theorem R_pos : 0 < T.R := by have := T.hR; omega

theorem a_nonneg (x : ℤ) : 0 ≤ T.a x := Int.emod_nonneg _ T.P_pos.ne'
theorem a_lt (x : ℤ) : T.a x < T.P := Int.emod_lt_of_pos _ T.P_pos
theorem b_nonneg (x : ℤ) : 0 ≤ T.b x := Int.emod_nonneg _ T.Q_pos.ne'
theorem b_lt (x : ℤ) : T.b x < T.Q := Int.emod_lt_of_pos _ T.Q_pos
theorem c_nonneg (x : ℤ) : 0 ≤ T.c x := Int.emod_nonneg _ T.R_pos.ne'
theorem c_lt (x : ℤ) : T.c x < T.R := Int.emod_lt_of_pos _ T.R_pos

theorem N_pos : 0 < T.N := by
  have := T.P_pos; have := T.Q_pos; have := T.R_pos
  unfold N; positivity

/-- `P ∣ G x`, `Q ∣ G x`, `R ∣ G x`, hence `N ∣ G x`. -/
theorem N_dvd_G (x : ℤ) : T.N ∣ T.G x := by
  have hP : T.P ∣ T.G x := by
    have e : T.G x = T.P * (-(x * T.IA / T.P) * (T.Q * T.R) + T.b x * T.R + T.c x * T.Q) +
        x * (T.IA * (T.Q * T.R) - 1) := by
      unfold G a; rw [Int.emod_def]; ring
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right T.dA _)
  have hQ : T.Q ∣ T.G x := by
    have e : T.G x = T.Q * (T.a x * T.R - (x * T.IB / T.Q) * (T.P * T.R) + T.c x * T.P) +
        x * (T.IB * (T.P * T.R) - 1) := by
      unfold G b; rw [Int.emod_def]; ring
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right T.dB _)
  have hR : T.R ∣ T.G x := by
    have e : T.G x = T.R * (T.a x * T.Q + T.b x * T.P - (x * T.IC / T.R) * (T.P * T.Q)) +
        x * (T.IC * (T.P * T.Q) - 1) := by
      unfold G c; rw [Int.emod_def]; ring
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right T.dC _)
  have hPQ : T.P * T.Q ∣ T.G x := T.cPQ.mul_dvd hP hQ
  exact (IsCoprime.mul_left T.cPR T.cQR).mul_dvd hPQ hR

theorem G_eq (x : ℤ) : T.G x = T.N * T.F x := by
  unfold F
  exact (Int.mul_ediv_cancel' (T.N_dvd_G x)).symm

/-- Shifting by `Q` and by `R`. -/
theorem a_sub (x y : ℤ) : T.a (x - y) = (T.a x - T.a y) % T.P := by
  unfold a; rw [sub_mul, Int.sub_emod]

theorem b_sub (x y : ℤ) : T.b (x - y) = (T.b x - T.b y) % T.Q := by
  unfold b; rw [sub_mul, Int.sub_emod]

theorem c_sub (x y : ℤ) : T.c (x - y) = (T.c x - T.c y) % T.R := by
  unfold c; rw [sub_mul, Int.sub_emod]

theorem b_Q : T.b T.Q = 0 := by unfold b; simp
theorem c_R : T.c T.R = 0 := by unfold c; simp

theorem b_sub_Q (x : ℤ) : T.b (x - T.Q) = T.b x := by
  rw [b_sub, b_Q, sub_zero]; unfold b; simp

theorem c_sub_R (x : ℤ) : T.c (x - T.R) = T.c x := by
  rw [c_sub, c_R, sub_zero]; unfold c; simp

/-- From a congruence and bounds, a multiple of `m` in `(-m, m)` is zero. -/
theorem eq_of_dvd_of_bounds {m e : ℤ} (hm : 0 < m) (h : m ∣ e) (h1 : -m < e) (h2 : e < m) :
    e = 0 := by
  obtain ⟨t, rfl⟩ := h
  have : -1 < t := by nlinarith
  have : t < 1 := by nlinarith
  have : t = 0 := by omega
  simp [this]

/-- `r' r + p'_r p = p r + 1`. -/
theorem ident_Q : T.r' * T.R + T.pr' * T.P = T.P * T.R + 1 := by
  have hPd : T.P ∣ T.r' * T.R - 1 := by
    have e : T.r' * T.R - 1 = T.P * (-(T.Q * T.IA / T.P) * T.R) + (T.IA * (T.Q * T.R) - 1) := by
      unfold r' a; rw [Int.emod_def]; ring
    rw [e]; exact dvd_add (dvd_mul_right _ _) T.dA
  have hRd : T.R ∣ T.pr' * T.P - 1 := by
    have e : T.pr' * T.P - 1 = T.R * (-(T.Q * T.IC / T.R) * T.P) + (T.IC * (T.P * T.Q) - 1) := by
      unfold pr' c; rw [Int.emod_def]; ring
    rw [e]; exact dvd_add (dvd_mul_right _ _) T.dC
  have hE1 : T.P ∣ T.r' * T.R + T.pr' * T.P - (T.P * T.R + 1) := by
    have e : T.r' * T.R + T.pr' * T.P - (T.P * T.R + 1) =
        (T.r' * T.R - 1) + T.P * (T.pr' - T.R) := by ring
    rw [e]; exact dvd_add hPd (dvd_mul_right _ _)
  have hE2 : T.R ∣ T.r' * T.R + T.pr' * T.P - (T.P * T.R + 1) := by
    have e : T.r' * T.R + T.pr' * T.P - (T.P * T.R + 1) =
        (T.pr' * T.P - 1) + T.R * (T.r' - T.P) := by ring
    rw [e]; exact dvd_add hRd (dvd_mul_right _ _)
  have hPR : T.P * T.R ∣ T.r' * T.R + T.pr' * T.P - (T.P * T.R + 1) := T.cPR.mul_dvd hE1 hE2
  have h0 : 0 ≤ T.r' := T.a_nonneg T.Q
  have h1 : T.r' < T.P := T.a_lt T.Q
  have h2 : 0 ≤ T.pr' := T.c_nonneg T.Q
  have h3 : T.pr' < T.R := T.c_lt T.Q
  have hr1 : 1 ≤ T.r' := by
    by_contra hc
    have h00 : T.r' = 0 := by omega
    rw [h00] at hPd
    have := Int.eq_one_of_dvd_one (le_of_lt T.P_pos) (by simpa using hPd)
    have := T.hP; omega
  have hPp := T.P_pos; have hRp := T.R_pos; have hR1 := T.hR
  have := eq_of_dvd_of_bounds (by positivity) hPR
    (by nlinarith [mul_nonneg (sub_nonneg.2 hr1) hRp.le, mul_nonneg h2 hPp.le])
    (by nlinarith [mul_le_mul_of_nonneg_right (show T.r' ≤ T.P - 1 by omega) hRp.le,
      mul_le_mul_of_nonneg_right (show T.pr' ≤ T.R - 1 by omega) hPp.le])
  linarith

/-- `q' q + p'_q p = p q + 1`. -/
theorem ident_R : T.q' * T.Q + T.pq' * T.P = T.P * T.Q + 1 := by
  have hPd : T.P ∣ T.q' * T.Q - 1 := by
    have e : T.q' * T.Q - 1 = T.P * (-(T.R * T.IA / T.P) * T.Q) + (T.IA * (T.Q * T.R) - 1) := by
      unfold q' a; rw [Int.emod_def]; ring
    rw [e]; exact dvd_add (dvd_mul_right _ _) T.dA
  have hQd : T.Q ∣ T.pq' * T.P - 1 := by
    have e : T.pq' * T.P - 1 = T.Q * (-(T.R * T.IB / T.Q) * T.P) + (T.IB * (T.P * T.R) - 1) := by
      unfold pq' b; rw [Int.emod_def]; ring
    rw [e]; exact dvd_add (dvd_mul_right _ _) T.dB
  have hE1 : T.P ∣ T.q' * T.Q + T.pq' * T.P - (T.P * T.Q + 1) := by
    have e : T.q' * T.Q + T.pq' * T.P - (T.P * T.Q + 1) =
        (T.q' * T.Q - 1) + T.P * (T.pq' - T.Q) := by ring
    rw [e]; exact dvd_add hPd (dvd_mul_right _ _)
  have hE2 : T.Q ∣ T.q' * T.Q + T.pq' * T.P - (T.P * T.Q + 1) := by
    have e : T.q' * T.Q + T.pq' * T.P - (T.P * T.Q + 1) =
        (T.pq' * T.P - 1) + T.Q * (T.q' - T.P) := by ring
    rw [e]; exact dvd_add hQd (dvd_mul_right _ _)
  have hPQ : T.P * T.Q ∣ T.q' * T.Q + T.pq' * T.P - (T.P * T.Q + 1) := T.cPQ.mul_dvd hE1 hE2
  have h0 : 0 ≤ T.q' := T.a_nonneg T.R
  have h1 : T.q' < T.P := T.a_lt T.R
  have h2 : 0 ≤ T.pq' := T.b_nonneg T.R
  have h3 : T.pq' < T.Q := T.b_lt T.R
  have hq1 : 1 ≤ T.q' := by
    by_contra hc
    have h00 : T.q' = 0 := by omega
    rw [h00] at hPd
    have := Int.eq_one_of_dvd_one (le_of_lt T.P_pos) (by simpa using hPd)
    have := T.hP; omega
  have hPp := T.P_pos; have hQp := T.Q_pos; have hQ1 := T.hQ
  have := eq_of_dvd_of_bounds (by positivity) hPQ
    (by nlinarith [mul_nonneg (sub_nonneg.2 hq1) hQp.le, mul_nonneg h2 hPp.le])
    (by nlinarith [mul_le_mul_of_nonneg_right (show T.q' ≤ T.P - 1 by omega) hQp.le,
      mul_le_mul_of_nonneg_right (show T.pq' ≤ T.Q - 1 by omega) hPp.le])
  linarith

theorem N_ne : T.N ≠ 0 := T.N_pos.ne'

theorem r'_pos : 1 ≤ T.r' := by
  by_contra hc
  have h0 : 0 ≤ T.r' := T.a_nonneg T.Q
  have h00 : T.r' = 0 := by omega
  have hPd : T.P ∣ T.r' * T.R - 1 := by
    have e : T.r' * T.R - 1 = T.P * (-(T.Q * T.IA / T.P) * T.R) + (T.IA * (T.Q * T.R) - 1) := by
      unfold r' a; rw [Int.emod_def]; ring
    rw [e]; exact dvd_add (dvd_mul_right _ _) T.dA
  rw [h00] at hPd
  have := Int.eq_one_of_dvd_one (le_of_lt T.P_pos) (by simpa using hPd)
  have := T.hP; omega

theorem q'_pos : 1 ≤ T.q' := by
  by_contra hc
  have h0 : 0 ≤ T.q' := T.a_nonneg T.R
  have h00 : T.q' = 0 := by omega
  have hPd : T.P ∣ T.q' * T.Q - 1 := by
    have e : T.q' * T.Q - 1 = T.P * (-(T.R * T.IA / T.P) * T.Q) + (T.IA * (T.Q * T.R) - 1) := by
      unfold q' a; rw [Int.emod_def]; ring
    rw [e]; exact dvd_add (dvd_mul_right _ _) T.dA
  rw [h00] at hPd
  have := Int.eq_one_of_dvd_one (le_of_lt T.P_pos) (by simpa using hPd)
  have := T.hP; omega

/-- Bzdęga's Lemma 2 for the shift by `q`. -/
theorem step_Q (x : ℤ) :
    (T.a x < T.r' ∧ T.c x < T.pr' ∧ T.F x - T.F (x - T.Q) = -1) ∨
    (T.a x < T.r' ∧ T.pr' ≤ T.c x ∧ T.F x = T.F (x - T.Q)) ∨
    (T.r' ≤ T.a x ∧ T.c x < T.pr' ∧ T.F x = T.F (x - T.Q)) ∨
    (T.r' ≤ T.a x ∧ T.pr' ≤ T.c x ∧ T.F x - T.F (x - T.Q) = 1) := by
  have hG1 := T.G_eq x
  have hG2 := T.G_eq (x - T.Q)
  have hI := T.ident_Q
  have hb := T.b_sub_Q x
  have ha := T.a_sub x T.Q
  have hc := T.c_sub x T.Q
  unfold G at hG1 hG2
  rw [hb] at hG2
  unfold N at hG1 hG2
  have hNe := T.N_ne
  unfold N at hNe
  rcases emod_sub_cases T.P_pos (T.a_nonneg x) (T.a_lt x) (T.a_nonneg T.Q) (T.a_lt T.Q) with
    ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases emod_sub_cases T.R_pos (T.c_nonneg x) (T.c_lt x) (T.c_nonneg T.Q) (T.c_lt T.Q) with
    ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rw [e1] at ha <;> rw [e2] at hc <;> rw [ha, hc] at hG2 <;> unfold r' pr' at hI ⊢
  · right; right; right
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.Q) - 1) = 0 := by
      linear_combination -hG1 + hG2 + T.Q * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith
  · right; right; left
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.Q)) = 0 := by
      linear_combination -hG1 + hG2 + T.Q * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith
  · right; left
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.Q)) = 0 := by
      linear_combination -hG1 + hG2 + T.Q * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith
  · left
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.Q) + 1) = 0 := by
      linear_combination -hG1 + hG2 + T.Q * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith

/-- Bzdęga's Lemma 2 for the shift by `r`. -/
theorem step_R (x : ℤ) :
    (T.a x < T.q' ∧ T.b x < T.pq' ∧ T.F x - T.F (x - T.R) = -1) ∨
    (T.a x < T.q' ∧ T.pq' ≤ T.b x ∧ T.F x = T.F (x - T.R)) ∨
    (T.q' ≤ T.a x ∧ T.b x < T.pq' ∧ T.F x = T.F (x - T.R)) ∨
    (T.q' ≤ T.a x ∧ T.pq' ≤ T.b x ∧ T.F x - T.F (x - T.R) = 1) := by
  have hG1 := T.G_eq x
  have hG2 := T.G_eq (x - T.R)
  have hI := T.ident_R
  have hc := T.c_sub_R x
  have ha := T.a_sub x T.R
  have hb := T.b_sub x T.R
  unfold G at hG1 hG2
  rw [hc] at hG2
  unfold N at hG1 hG2
  have hNe := T.N_ne
  unfold N at hNe
  rcases emod_sub_cases T.P_pos (T.a_nonneg x) (T.a_lt x) (T.a_nonneg T.R) (T.a_lt T.R) with
    ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases emod_sub_cases T.Q_pos (T.b_nonneg x) (T.b_lt x) (T.b_nonneg T.R) (T.b_lt T.R) with
    ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rw [e1] at ha <;> rw [e2] at hb <;> rw [ha, hb] at hG2 <;> unfold q' pq' at hI ⊢
  · right; right; right
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.R) - 1) = 0 := by
      linear_combination -hG1 + hG2 + T.R * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith
  · right; right; left
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.R)) = 0 := by
      linear_combination -hG1 + hG2 + T.R * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith
  · right; left
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.R)) = 0 := by
      linear_combination -hG1 + hG2 + T.R * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith
  · left
    refine ⟨h1, h2, ?_⟩
    have : T.P * T.Q * T.R * (T.F x - T.F (x - T.R) + 1) = 0 := by
      linear_combination -hG1 + hG2 + T.R * hI
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNe
    · linarith

/-- Bzdęga's Lemma 1. -/
theorem F_zero {x : ℤ} (h : T.F x = 0) : T.a x * (T.Q * T.R) ≤ x := by
  have hG := T.G_eq x
  rw [h, mul_zero] at hG
  unfold G at hG
  have := T.P_pos; have := T.Q_pos; have := T.R_pos
  have hb : 0 ≤ T.b x * (T.P * T.R) := mul_nonneg (T.b_nonneg x) (by positivity)
  have hc : 0 ≤ T.c x * (T.P * T.Q) := mul_nonneg (T.c_nonneg x) (by positivity)
  linarith

theorem F_two {x : ℤ} (h : T.F x = 2) : x + T.P * T.R + T.P * T.Q ≤ T.a x * (T.Q * T.R) := by
  have hG := T.G_eq x
  rw [h] at hG
  unfold G N at hG
  have hP := T.P_pos; have hQ := T.Q_pos; have hR := T.R_pos
  have hb : T.b x * (T.P * T.R) ≤ (T.Q - 1) * (T.P * T.R) :=
    mul_le_mul_of_nonneg_right (by have := T.b_lt x; omega) (by positivity)
  have hc : T.c x * (T.P * T.Q) ≤ (T.R - 1) * (T.P * T.Q) :=
    mul_le_mul_of_nonneg_right (by have := T.c_lt x; omega) (by positivity)
  nlinarith

/-- `F_x ∈ {0, 1, 2}` on `(-(qr + pr + pq), pqr)`. -/
theorem F_range {x : ℤ} (h1 : -(T.Q * T.R + T.P * T.R + T.P * T.Q) < x) (h2 : x < T.N) :
    0 ≤ T.F x ∧ T.F x ≤ 2 := by
  have hG := T.G_eq x
  unfold G at hG
  have hP := T.P_pos; have hQ := T.Q_pos; have hR := T.R_pos
  have hN := T.N_pos
  unfold N at hG hN h2
  have ha : T.a x * (T.Q * T.R) ≤ (T.P - 1) * (T.Q * T.R) :=
    mul_le_mul_of_nonneg_right (by have := T.a_lt x; omega) (by positivity)
  have hb : T.b x * (T.P * T.R) ≤ (T.Q - 1) * (T.P * T.R) :=
    mul_le_mul_of_nonneg_right (by have := T.b_lt x; omega) (by positivity)
  have hc : T.c x * (T.P * T.Q) ≤ (T.R - 1) * (T.P * T.Q) :=
    mul_le_mul_of_nonneg_right (by have := T.c_lt x; omega) (by positivity)
  have ha0 : 0 ≤ T.a x * (T.Q * T.R) := mul_nonneg (T.a_nonneg x) (by positivity)
  have hb0 : 0 ≤ T.b x * (T.P * T.R) := mul_nonneg (T.b_nonneg x) (by positivity)
  have hc0 : 0 ≤ T.c x * (T.P * T.Q) := mul_nonneg (T.c_nonneg x) (by positivity)
  constructor
  · by_contra hc'
    have : T.F x ≤ -1 := by omega
    nlinarith
  · by_contra hc'
    have : 3 ≤ T.F x := by omega
    nlinarith

theorem F_ne_zero_of_neg {x : ℤ} (hx : x < 0) : T.F x ≠ 0 := by
  intro h
  have := T.F_zero h
  have := mul_nonneg (T.a_nonneg x) (mul_nonneg T.Q_pos.le T.R_pos.le)
  linarith

/-- A representation `x = a' qr + b' pr + c' pq` with coefficients in range consists of the
residues of `x`. -/
theorem rep_res {x a' b' c' : ℤ} (ha : 0 ≤ a') (ha' : a' < T.P) (hb : 0 ≤ b') (hb' : b' < T.Q)
    (hc : 0 ≤ c') (hc' : c' < T.R) (hx : x = a' * (T.Q * T.R) + b' * (T.P * T.R) + c' * (T.P * T.Q)) :
    T.a x = a' ∧ T.b x = b' ∧ T.c x = c' := by
  refine ⟨?_, ?_, ?_⟩
  · unfold a
    obtain ⟨t, ht⟩ := T.dA
    have e : x * T.IA = a' + T.P * (a' * t + (b' * T.R + c' * T.Q) * T.IA) := by
      rw [hx]; linear_combination a' * ht
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha ha']
  · unfold b
    obtain ⟨t, ht⟩ := T.dB
    have e : x * T.IB = b' + T.Q * (b' * t + (a' * T.R + c' * T.P) * T.IB) := by
      rw [hx]; linear_combination b' * ht
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb hb']
  · unfold c
    obtain ⟨t, ht⟩ := T.dC
    have e : x * T.IC = c' + T.R * (c' * t + (a' * T.Q + b' * T.P) * T.IC) := by
      rw [hx]; linear_combination c' * ht
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc hc']

/-- A representation `x = a' qr + b' pr + c' pq` with residues in range has `F x = 0`. -/
theorem F_rep {x a' b' c' : ℤ} (ha : 0 ≤ a') (ha' : a' < T.P) (hb : 0 ≤ b') (hb' : b' < T.Q)
    (hc : 0 ≤ c') (hc' : c' < T.R) (hx : x = a' * (T.Q * T.R) + b' * (T.P * T.R) + c' * (T.P * T.Q)) :
    T.F x = 0 := by
  have hA : T.a x = a' := by
    unfold a
    obtain ⟨t, ht⟩ := T.dA
    have e : x * T.IA = a' + T.P * (a' * t + (b' * T.R + c' * T.Q) * T.IA) := by
      rw [hx]; linear_combination a' * ht
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha ha']
  have hB : T.b x = b' := by
    unfold b
    obtain ⟨t, ht⟩ := T.dB
    have e : x * T.IB = b' + T.Q * (b' * t + (a' * T.R + c' * T.P) * T.IB) := by
      rw [hx]; linear_combination b' * ht
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb hb']
  have hC : T.c x = c' := by
    unfold c
    obtain ⟨t, ht⟩ := T.dC
    have e : x * T.IC = c' + T.R * (c' * t + (a' * T.Q + b' * T.P) * T.IC) := by
      rw [hx]; linear_combination c' * ht
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc hc']
  have hG := T.G_eq x
  unfold G at hG
  rw [hA, hB, hC, ← hx, sub_self] at hG
  rcases mul_eq_zero.1 hG.symm with h | h
  · exact absurd h T.N_ne
  · exact h

/-- On a window of fewer than `p` consecutive integers, `a` is injective. -/
theorem a_inj (pP : Prime T.P) {x y : ℤ} (h : T.a x = T.a y) (h1 : x - y < T.P)
    (h2 : y - x < T.P) : x = y := by
  have hd : T.P ∣ (x - y) * T.IA := by
    have := Int.ModEq.dvd (show y * T.IA ≡ x * T.IA [ZMOD T.P] from h.symm)
    simpa [sub_mul] using this
  have hIA : ¬ T.P ∣ T.IA := by
    intro hI
    have h1' : T.P ∣ T.IA * (T.Q * T.R) := dvd_mul_of_dvd_left hI _
    have : T.P ∣ 1 := by
      have := dvd_sub h1' T.dA
      simpa using this
    exact pP.not_dvd_one this
  rcases pP.dvd_or_dvd hd with h3 | h3
  · obtain ⟨t, ht⟩ := h3
    have hP := T.P_pos
    have : -1 < t := by nlinarith
    have : t < 1 := by nlinarith
    have : t = 0 := by omega
    subst this
    linarith
  · exact absurd h3 hIA

end Tern

theorem lt_gamma {a x n m : ℤ} (hm : 0 < m) (h : a * m ≤ x) (hx : x ≤ n) : a < n / m + 1 := by
  have : a ≤ n / m := Int.le_ediv_of_mul_le hm (by linarith)
  omega

theorem ge_gamma {a n m : ℤ} (hm : 0 < m) (h : n < a * m) : n / m + 1 ≤ a := by
  have : n / m < a := Int.ediv_lt_of_lt_mul hm h
  omega

end OMA.Bachman

namespace OMA.Bachman

namespace Tern

variable (T : Tern)

/-- `S x = [F x = 0]`, the number of representations of `x`. -/
def S (x : ℤ) : ℤ := if T.F x = 0 then 1 else 0

/-- The contribution of the index `x` to Bloom's sum. -/
def D (x : ℤ) : ℤ := T.S x - T.S (x - T.Q) - T.S (x - T.R) + T.S (x - T.R - T.Q)

theorem ind_cases (P : Prop) [Decidable P] :
    (P ∧ (if P then (1 : ℤ) else 0) = 1) ∨ (¬ P ∧ (if P then (1 : ℤ) else 0) = 0) := by
  by_cases h : P
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

theorem S_cases (x : ℤ) : (T.F x = 0 ∧ T.S x = 1) ∨ (T.F x ≠ 0 ∧ T.S x = 0) := by
  unfold S
  by_cases h : T.F x = 0
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

/-- All the facts about one index `x` of a window `(n - p, n]` that Bzdęga's case analysis
uses. -/
theorem facts {n x : ℤ} (hn0 : 0 ≤ n) (hnN : n < T.N) (hx1 : n - T.P < x) (hx2 : x ≤ n) :
    let γ := n / (T.Q * T.R) + 1
    (0 ≤ T.F x ∧ T.F x ≤ 2) ∧ (0 ≤ T.F (x - T.Q) ∧ T.F (x - T.Q) ≤ 2) ∧
    (0 ≤ T.F (x - T.R) ∧ T.F (x - T.R) ≤ 2) ∧
    (0 ≤ T.F (x - T.R - T.Q) ∧ T.F (x - T.R - T.Q) ≤ 2) ∧
    ((T.r' ≤ T.a x ∧ T.a (x - T.Q) = T.a x - T.r') ∨
      (T.a x < T.r' ∧ T.a (x - T.Q) = T.a x - T.r' + T.P)) ∧
    ((T.q' ≤ T.a x ∧ T.a (x - T.R) = T.a x - T.q') ∨
      (T.a x < T.q' ∧ T.a (x - T.R) = T.a x - T.q' + T.P)) ∧
    ((T.r' ≤ T.a (x - T.R) ∧ T.a (x - T.R - T.Q) = T.a (x - T.R) - T.r') ∨
      (T.a (x - T.R) < T.r' ∧ T.a (x - T.R - T.Q) = T.a (x - T.R) - T.r' + T.P)) ∧
    (T.F x = 0 → T.a x < γ) ∧ (T.F x = 2 → γ ≤ T.a x) ∧
    (T.F (x - T.Q) = 0 → T.a (x - T.Q) < γ) ∧ (T.F (x - T.Q) = 2 → γ ≤ T.a (x - T.Q)) ∧
    (T.F (x - T.R) = 0 → T.a (x - T.R) < γ) ∧ (T.F (x - T.R) = 2 → γ ≤ T.a (x - T.R)) ∧
    (T.F (x - T.R - T.Q) = 0 → T.a (x - T.R - T.Q) < γ) ∧
    (T.F (x - T.R - T.Q) = 2 → γ ≤ T.a (x - T.R - T.Q)) := by
  intro γ
  have hP := T.P_pos; have hQ := T.Q_pos; have hR := T.R_pos
  have hP1 := T.hP; have hQ1 := T.hQ; have hR1 := T.hR
  have hQR : 0 < T.Q * T.R := by positivity
  have big : T.P + T.Q + T.R < T.Q * T.R + T.P * T.R + T.P * T.Q := by nlinarith
  have hN : T.N = T.P * T.Q * T.R := rfl
  have rng : ∀ y, n - T.P - T.R - T.Q < y → y ≤ n → 0 ≤ T.F y ∧ T.F y ≤ 2 := by
    intro y h1 h2
    exact T.F_range (by linarith) (by linarith)
  have lo : ∀ y, y ≤ n → T.F y = 0 → T.a y < γ := fun y hy h =>
    lt_gamma hQR (T.F_zero h) hy
  have hi : ∀ y, n - T.P - T.R - T.Q < y → T.F y = 2 → γ ≤ T.a y := by
    intro y hy h
    have := T.F_two h
    exact ge_gamma hQR (by nlinarith)
  have sub_cases : ∀ y z, (T.a z ≤ T.a y ∧ T.a (y - z) = T.a y - T.a z) ∨
      (T.a y < T.a z ∧ T.a (y - z) = T.a y - T.a z + T.P) := by
    intro y z
    rw [T.a_sub]
    exact emod_sub_cases T.P_pos (T.a_nonneg y) (T.a_lt y) (T.a_nonneg z) (T.a_lt z)
  refine ⟨rng x (by linarith) hx2, rng _ (by linarith) (by linarith),
    rng _ (by linarith) (by linarith), rng _ (by linarith) (by linarith),
    sub_cases x T.Q, sub_cases x T.R, sub_cases (x - T.R) T.Q,
    lo x hx2, hi x (by linarith), lo _ (by linarith), hi _ (by linarith),
    lo _ (by linarith), hi _ (by linarith), lo _ (by linarith), hi _ (by linarith)⟩

theorem D_upper {n x : ℤ} (hn0 : 0 ≤ n) (hnN : n < T.N) (hx1 : n - T.P < x) (hx2 : x ≤ n) :
    T.D x ≤ (if T.q' + T.r' - T.P ≤ T.a x ∧ T.a x < T.q' ∧ T.a x < T.r' then 1 else 0) +
      (if n / (T.Q * T.R) + 1 + T.q' + T.r' - 2 * T.P ≤ T.a x ∧ T.a x < n / (T.Q * T.R) + 1 ∧
        T.a x < T.q' + T.r' - T.P then 1 else 0) +
      (if n / (T.Q * T.R) + 1 ≤ T.a x ∧ T.q' + T.r' ≤ T.a x ∧
        T.a x < n / (T.Q * T.R) + 1 + T.q' + T.r' then 1 else 0) := by
  obtain ⟨rx, ry, rz, rw', h1, h2, h3, gx0, gx2, gy0, gy2, gz0, gz2, gw0, gw2⟩ :=
    T.facts hn0 hnN hx1 hx2
  have lx := T.step_Q x
  have lx' := T.step_R x
  have lz := T.step_Q (x - T.R)
  rw [T.c_sub_R] at lz
  have ly := T.step_R (x - T.Q)
  rw [T.b_sub_Q, show x - T.Q - T.R = x - T.R - T.Q by ring] at ly
  unfold D
  exact local_bound (T.a_nonneg x) (T.a_lt x) T.q'_pos (T.a_lt T.R) T.r'_pos (T.a_lt T.Q)
    rx ry rz rw' h2 h3 lx lx' lz ly gx0 gx2 gy0 gy2 gz0 gz2 gw0 gw2
    (T.S_cases x) (T.S_cases _) (T.S_cases _) (T.S_cases _)
    (ind_cases _) (ind_cases _) (ind_cases _)

theorem D_lower {n x : ℤ} (hn0 : 0 ≤ n) (hnN : n < T.N) (hx1 : n - T.P < x) (hx2 : x ≤ n) :
    -T.D x ≤ (if T.q' ≤ T.a x ∧ T.r' ≤ T.a x ∧ T.a x < T.q' + T.r' then 1 else 0) +
      (if T.r' ≤ T.a x ∧ n / (T.Q * T.R) + 1 + T.q' - T.P ≤ T.a x ∧ T.a x < T.q' ∧
        T.a x < n / (T.Q * T.R) + 1 + T.r' then 1 else 0) +
      (if T.q' ≤ T.a x ∧ n / (T.Q * T.R) + 1 + T.r' - T.P ≤ T.a x ∧ T.a x < T.r' ∧
        T.a x < n / (T.Q * T.R) + 1 + T.q' then 1 else 0) := by
  obtain ⟨rx, ry, rz, rw', h1, h2, h3, gx0, gx2, gy0, gy2, gz0, gz2, gw0, gw2⟩ :=
    T.facts hn0 hnN hx1 hx2
  have lx := T.step_Q x
  have lx' := T.step_R x
  have lz := T.step_Q (x - T.R)
  rw [T.c_sub_R] at lz
  have ly := T.step_R (x - T.Q)
  rw [T.b_sub_Q, show x - T.Q - T.R = x - T.R - T.Q by ring] at ly
  unfold D
  exact local_bound_neg T.q'_pos (T.a_lt T.R) T.r'_pos (T.a_lt T.Q)
    rx ry rz rw' h1 h2 h3 lx lx' lz ly gx0 gx2 gy0 gy2 gz0 gz2 gw0 gw2
    (T.S_cases x) (T.S_cases _) (T.S_cases _) (T.S_cases _)
    (ind_cases _) (ind_cases _) (ind_cases _)

end Tern

end OMA.Bachman

namespace OMA.Bachman

open Polynomial Finset

theorem exists_inv {s m : ℕ} (hs : s.Prime) (hm : ¬ s ∣ m) : ∃ I : ℤ, (s : ℤ) ∣ I * m - 1 := by
  have hc : Nat.Coprime m s := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hs).2 hm)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hc
  exact ⟨u, ⟨-v, by linear_combination huv⟩⟩

theorem not_dvd_mul {s t u : ℕ} (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hst : s ≠ t)
    (hsu : s ≠ u) : ¬ s ∣ t * u := by
  intro h
  rcases (Nat.Prime.dvd_mul hs).1 h with h | h
  · exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
  · exact hsu ((Nat.prime_dvd_prime_iff_eq hs hu).1 h)

theorem int_coprime {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t) :
    IsCoprime (s : ℤ) (t : ℤ) :=
  Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hs ht).2 hst)

namespace Tern

variable (T : Tern)

/-- A window of `p` consecutive indices meets each residue class once (`a_inj`), so the
positions of a window at which the residue `a` lies in `[lo, hi)` are at most as many as the
integers of `[lo, hi) ∩ [0, p)`. -/
theorem count_set (pP : Prime T.P) {p : ℕ} (hp : (p : ℤ) = T.P) (n : ℤ) (s : Finset ℕ)
    (lo hi : ℤ) (h : ∀ j ∈ s, j < p ∧ lo ≤ T.a (n - j) ∧ T.a (n - j) < hi) :
    (s.card : ℤ) ≤ max (min hi T.P - max lo 0) 0 := by
  have h1 : s.card ≤ (Finset.Ico (max lo 0) (min hi T.P)).card := by
    refine Finset.card_le_card_of_injOn (fun j => T.a (n - j)) ?_ ?_
    · intro j hj
      have hlh := h j hj
      rw [Finset.mem_coe, Finset.mem_Ico]
      exact ⟨max_le hlh.2.1 (T.a_nonneg _), lt_min hlh.2.2 (T.a_lt _)⟩
    · intro j hj j' hj' he
      have hj1 := (h j hj).1
      have hj2 := (h j' hj').1
      have := T.a_inj pP he (by omega) (by omega)
      omega
  rw [Int.card_Ico] at h1
  have := Int.toNat_eq_max (min hi T.P - max lo 0)
  omega

end Tern

end OMA.Bachman

namespace OMA.Bachman

theorem cnt1 {n q' r' P : ℤ} (hq1 : 1 ≤ q') (hq2 : q' < P) (hr1 : 1 ≤ r') (hr2 : r' < P)
    (c : n ≤ max (min (min q' r') P - max (q' + r' - P) 0) 0) :
    n ≤ q' ∧ n ≤ r' ∧ n ≤ P - q' ∧ n ≤ P - r' := by
  omega

theorem cnt3 {n q' r' P γ : ℤ} (hq1 : 1 ≤ q') (hq2 : q' < P) (hr1 : 1 ≤ r') (hr2 : r' < P)
    (c : n ≤ max (min (min γ (q' + r' - P)) P - max (γ + q' + r' - 2 * P) 0) 0) :
    n ≤ 2 * P - q' - r' ∧ n ≤ max (q' + r' - P) 0 := by
  omega

theorem cnt4 {n q' r' P γ : ℤ} (hq1 : 1 ≤ q') (hq2 : q' < P) (hr1 : 1 ≤ r') (hr2 : r' < P)
    (c : n ≤ max (min (γ + q' + r') P - max (max γ (q' + r')) 0) 0) :
    n ≤ q' + r' ∧ n ≤ max (P - q' - r') 0 := by
  omega

theorem cnt2 {n q' r' P : ℤ} (hq1 : 1 ≤ q') (hq2 : q' < P) (hr1 : 1 ≤ r') (hr2 : r' < P)
    (c : n ≤ max (min (q' + r') P - max (max q' r') 0) 0) :
    n ≤ q' ∧ n ≤ r' ∧ n ≤ P - q' ∧ n ≤ P - r' := by
  omega

theorem cnt5 {n q' r' P γ : ℤ} (hq1 : 1 ≤ q') (hq2 : q' < P) (hr1 : 1 ≤ r') (hr2 : r' < P)
    (c : n ≤ max (min (min q' (γ + r')) P - max (max r' (γ + q' - P)) 0) 0) :
    n ≤ max (q' - r') 0 ∧ n ≤ P + r' - q' := by
  omega

theorem final_arith {cf n1 n2 n3 n4 n5 n6 q' r' P : ℤ}
    (up : cf ≤ n1 + n3 + n4) (low : -cf ≤ n2 + n5 + n6)
    (d1 : n1 ≤ q' ∧ n1 ≤ r' ∧ n1 ≤ P - q' ∧ n1 ≤ P - r')
    (d3 : n3 ≤ 2 * P - q' - r' ∧ n3 ≤ max (q' + r' - P) 0)
    (d4 : n4 ≤ q' + r' ∧ n4 ≤ max (P - q' - r') 0)
    (d2 : n2 ≤ q' ∧ n2 ≤ r' ∧ n2 ≤ P - q' ∧ n2 ≤ P - r')
    (d5 : n5 ≤ max (q' - r') 0 ∧ n5 ≤ P + r' - q')
    (d6 : n6 ≤ max (r' - q') 0 ∧ n6 ≤ P + q' - r') :
    4 * |cf| ≤ 3 * P := by
  rcases abs_cases cf with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

end OMA.Bachman

namespace OMA.Bachman

open Polynomial Finset

set_option maxHeartbeats 1000000 in
/-- Bachman's bound for three different primes with `p` the smallest:
`4 |a_{pqr}(i)| ≤ 3p`, through Bzdęga's bounds `A⁺ ≤ C₁ + C₃` and `-A⁻ ≤ C₂ + C₄`. -/
theorem main_distinct {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p < r) (hqr : q ≠ r) (i : ℕ) :
    4 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 3 * (p : ℤ) := by
  have hpq' : p ≠ q := hpq.ne
  have hpr' : p ≠ r := hpr.ne
  by_cases hi : i < p * q * r
  swap
  · have h0 : (cyclotomic (p * q * r) ℤ).coeff i = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_cyclotomic]
      have : 1 < p * q * r := by
        have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
        omega
      exact lt_of_lt_of_le (Nat.totient_lt _ this) (not_lt.1 hi)
    rw [h0]
    simp
  obtain ⟨IA, hA⟩ := exists_inv hp (not_dvd_mul hp hq hr hpq' hpr')
  obtain ⟨IB, hB⟩ := exists_inv hq (not_dvd_mul hq hp hr hpq'.symm hqr)
  obtain ⟨IC, hC⟩ := exists_inv hr (not_dvd_mul hr hp hq hpr'.symm hqr.symm)
  push_cast at hA hB hC
  let T : Tern :=
    { P := p, Q := q, R := r, IA := IA, IB := IB, IC := IC,
      hP := (by exact_mod_cast hp.one_lt), hQ := (by exact_mod_cast hq.one_lt),
      hR := (by exact_mod_cast hr.one_lt),
      cPQ := int_coprime hp hq hpq', cPR := int_coprime hp hr hpr',
      cQR := int_coprime hq hr hqr, dA := hA, dB := hB, dC := hC }
  have hTP : T.P = p := rfl
  have hTQ : T.Q = q := rfl
  have hTR : T.R = r := rfl
  have pP : Prime T.P := Nat.prime_iff_prime_int.1 hp
  -- the number of representations is `[F = 0]`
  have htc : ∀ k : ℕ, tc p q r k = T.S k := by
    intro k
    unfold tc Tern.S
    by_cases h : T.F k = 0
    · rw [if_pos h]
      have hG := T.G_eq k
      rw [h, mul_zero] at hG
      unfold Tern.G at hG
      have hrep : (k : ℤ) = T.a k * (T.Q * T.R) + T.b k * (T.P * T.R) + T.c k * (T.P * T.Q) := by
        linarith
      have ha0 := T.a_nonneg k; have ha1 := T.a_lt k
      have hb0 := T.b_nonneg k; have hb1 := T.b_lt k
      have hc0 := T.c_nonneg k; have hc1 := T.c_lt k
      rw [Nat.cast_eq_one, Finset.card_eq_one]
      refine ⟨(((T.a k).toNat, (T.b k).toNat), (T.c k).toNat), ?_⟩
      ext ⟨⟨a', b'⟩, c'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha', hb'⟩, hc'⟩, he⟩
        have he' : (k : ℤ) = (a' : ℤ) * (T.Q * T.R) + (b' : ℤ) * (T.P * T.R) +
            (c' : ℤ) * (T.P * T.Q) := by
          have := congrArg (fun z : ℕ => (z : ℤ)) he
          push_cast at this
          rw [hTP, hTQ, hTR]
          linarith
        obtain ⟨e1, e2, e3⟩ := T.rep_res (by positivity) (by rw [hTP]; exact_mod_cast ha')
          (by positivity) (by rw [hTQ]; exact_mod_cast hb') (by positivity)
          (by rw [hTR]; exact_mod_cast hc') he'
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [hTP] at ha1; omega
        · rw [hTQ] at hb1; omega
        · rw [hTR] at hc1; omega
        · have : ((((T.a k).toNat * (q * r) + (T.b k).toNat * (p * r) +
              (T.c k).toNat * (p * q) : ℕ)) : ℤ) = k := by
            push_cast
            rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg hc0]
            rw [hTP, hTQ, hTR] at hrep
            linarith
          exact_mod_cast this
    · rw [if_neg h]
      simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨⟨a', b'⟩, c'⟩ hx he
      simp only [Finset.mem_product, Finset.mem_range] at hx
      apply h
      refine T.F_rep (a' := a') (b' := b') (c' := c') (by positivity)
        (by rw [hTP]; exact_mod_cast hx.1.1) (by positivity) (by rw [hTQ]; exact_mod_cast hx.1.2)
        (by positivity) (by rw [hTR]; exact_mod_cast hx.2) ?_
      have := congrArg (fun z : ℕ => (z : ℤ)) he
      push_cast at this
      rw [hTP, hTQ, hTR]
      linarith
  have hg : ∀ d : ℕ, (if d ≤ i then tc p q r (i - d) else 0) = T.S ((i : ℤ) - d) := by
    intro d
    split_ifs with hd
    · rw [htc, Nat.cast_sub hd]
    · unfold Tern.S
      rw [if_neg (T.F_ne_zero_of_neg (by omega))]
  have hsum : (cyclotomic (p * q * r) ℤ).coeff i = ∑ j ∈ range p, T.D ((i : ℤ) - j) := by
    rw [coeff_formula hp hq hr hpq' hpr' hqr hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, hg, hg, hg]
    unfold Tern.D
    have e1 : ((i : ℤ) - ((j + (q + r) : ℕ) : ℤ)) = (i : ℤ) - j - T.R - T.Q := by
      rw [hTQ, hTR]; push_cast; ring
    have e2 : ((i : ℤ) - ((j + q : ℕ) : ℤ)) = (i : ℤ) - j - T.Q := by rw [hTQ]; push_cast; ring
    have e3 : ((i : ℤ) - ((j + r : ℕ) : ℤ)) = (i : ℤ) - j - T.R := by rw [hTR]; push_cast; ring
    rw [e1, e2, e3]
    ring
  have hn0 : (0 : ℤ) ≤ i := by positivity
  have hnN : (i : ℤ) < T.N := by
    show (i : ℤ) < (p : ℤ) * q * r
    exact_mod_cast hi
  have hwin : ∀ j ∈ range p, (i : ℤ) - T.P < (i : ℤ) - j ∧ (i : ℤ) - j ≤ i := by
    intro j hj
    have := Finset.mem_range.1 hj
    rw [hTP]
    omega
  have hpP : (p : ℤ) = T.P := rfl
  have q1 := T.q'_pos; have q2 := T.a_lt T.R
  have r1 := T.r'_pos; have r2 := T.a_lt T.Q
  have hq'd : T.q' = T.a T.R := rfl
  have hr'd : T.r' = T.a T.Q := rfl
  set γ := (i : ℤ) / (T.Q * T.R) + 1 with hγ
  -- upper bound
  have up : (cyclotomic (p * q * r) ℤ).coeff i ≤
      (((range p).filter (fun j : ℕ => T.q' + T.r' - T.P ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < T.q' ∧ T.a ((i : ℤ) - j) < T.r')).card : ℤ) +
      (((range p).filter (fun j : ℕ => γ + T.q' + T.r' - 2 * T.P ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < γ ∧ T.a ((i : ℤ) - j) < T.q' + T.r' - T.P)).card : ℤ) +
      (((range p).filter (fun j : ℕ => γ ≤ T.a ((i : ℤ) - j) ∧ T.q' + T.r' ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < γ + T.q' + T.r')).card : ℤ) := by
    rw [hsum]
    calc ∑ j ∈ range p, T.D ((i : ℤ) - j)
        ≤ ∑ j ∈ range p, ((if T.q' + T.r' - T.P ≤ T.a ((i : ℤ) - j) ∧
            T.a ((i : ℤ) - j) < T.q' ∧ T.a ((i : ℤ) - j) < T.r' then (1 : ℤ) else 0) +
          (if γ + T.q' + T.r' - 2 * T.P ≤ T.a ((i : ℤ) - j) ∧ T.a ((i : ℤ) - j) < γ ∧
            T.a ((i : ℤ) - j) < T.q' + T.r' - T.P then (1 : ℤ) else 0) +
          (if γ ≤ T.a ((i : ℤ) - j) ∧ T.q' + T.r' ≤ T.a ((i : ℤ) - j) ∧
            T.a ((i : ℤ) - j) < γ + T.q' + T.r' then (1 : ℤ) else 0)) :=
          Finset.sum_le_sum fun j hj =>
            T.D_upper hn0 hnN (hwin j hj).1 (hwin j hj).2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
            Finset.sum_boole]
  have low : -(cyclotomic (p * q * r) ℤ).coeff i ≤
      (((range p).filter (fun j : ℕ => T.q' ≤ T.a ((i : ℤ) - j) ∧ T.r' ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < T.q' + T.r')).card : ℤ) +
      (((range p).filter (fun j : ℕ => T.r' ≤ T.a ((i : ℤ) - j) ∧
        γ + T.q' - T.P ≤ T.a ((i : ℤ) - j) ∧ T.a ((i : ℤ) - j) < T.q' ∧
        T.a ((i : ℤ) - j) < γ + T.r')).card : ℤ) +
      (((range p).filter (fun j : ℕ => T.q' ≤ T.a ((i : ℤ) - j) ∧
        γ + T.r' - T.P ≤ T.a ((i : ℤ) - j) ∧ T.a ((i : ℤ) - j) < T.r' ∧
        T.a ((i : ℤ) - j) < γ + T.q')).card : ℤ) := by
    rw [hsum, ← Finset.sum_neg_distrib]
    calc ∑ j ∈ range p, -T.D ((i : ℤ) - j)
        ≤ ∑ j ∈ range p, ((if T.q' ≤ T.a ((i : ℤ) - j) ∧ T.r' ≤ T.a ((i : ℤ) - j) ∧
            T.a ((i : ℤ) - j) < T.q' + T.r' then (1 : ℤ) else 0) +
          (if T.r' ≤ T.a ((i : ℤ) - j) ∧ γ + T.q' - T.P ≤ T.a ((i : ℤ) - j) ∧
            T.a ((i : ℤ) - j) < T.q' ∧ T.a ((i : ℤ) - j) < γ + T.r' then (1 : ℤ) else 0) +
          (if T.q' ≤ T.a ((i : ℤ) - j) ∧ γ + T.r' - T.P ≤ T.a ((i : ℤ) - j) ∧
            T.a ((i : ℤ) - j) < T.r' ∧ T.a ((i : ℤ) - j) < γ + T.q' then (1 : ℤ) else 0)) :=
          Finset.sum_le_sum fun j hj =>
            T.D_lower hn0 hnN (hwin j hj).1 (hwin j hj).2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
            Finset.sum_boole]
  -- the six counts
  have mr : ∀ {P : ℕ → Prop} [DecidablePred P] {j : ℕ}, j ∈ (range p).filter P → j < p ∧ P j :=
    fun hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
  have c1 := T.count_set pP hpP (i : ℤ) ((range p).filter (fun j : ℕ =>
      T.q' + T.r' - T.P ≤ T.a ((i : ℤ) - j) ∧ T.a ((i : ℤ) - j) < T.q' ∧
        T.a ((i : ℤ) - j) < T.r'))
    (T.q' + T.r' - T.P) (min T.q' T.r')
    (fun j hj => have h := mr hj; ⟨h.1, h.2.1, lt_min h.2.2.1 h.2.2.2⟩)
  have c3 := T.count_set pP hpP (i : ℤ) ((range p).filter (fun j : ℕ =>
      γ + T.q' + T.r' - 2 * T.P ≤ T.a ((i : ℤ) - j) ∧ T.a ((i : ℤ) - j) < γ ∧
        T.a ((i : ℤ) - j) < T.q' + T.r' - T.P))
    (γ + T.q' + T.r' - 2 * T.P) (min γ (T.q' + T.r' - T.P))
    (fun j hj => have h := mr hj; ⟨h.1, h.2.1, lt_min h.2.2.1 h.2.2.2⟩)
  have c4 := T.count_set pP hpP (i : ℤ) ((range p).filter (fun j : ℕ =>
      γ ≤ T.a ((i : ℤ) - j) ∧ T.q' + T.r' ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < γ + T.q' + T.r'))
    (max γ (T.q' + T.r')) (γ + T.q' + T.r')
    (fun j hj => have h := mr hj; ⟨h.1, max_le h.2.1 h.2.2.1, h.2.2.2⟩)
  have c2 := T.count_set pP hpP (i : ℤ) ((range p).filter (fun j : ℕ =>
      T.q' ≤ T.a ((i : ℤ) - j) ∧ T.r' ≤ T.a ((i : ℤ) - j) ∧ T.a ((i : ℤ) - j) < T.q' + T.r'))
    (max T.q' T.r') (T.q' + T.r')
    (fun j hj => have h := mr hj; ⟨h.1, max_le h.2.1 h.2.2.1, h.2.2.2⟩)
  have c5 := T.count_set pP hpP (i : ℤ) ((range p).filter (fun j : ℕ =>
      T.r' ≤ T.a ((i : ℤ) - j) ∧ γ + T.q' - T.P ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < T.q' ∧ T.a ((i : ℤ) - j) < γ + T.r'))
    (max T.r' (γ + T.q' - T.P)) (min T.q' (γ + T.r'))
    (fun j hj => have h := mr hj; ⟨h.1, max_le h.2.1 h.2.2.1, lt_min h.2.2.2.1 h.2.2.2.2⟩)
  have c6 := T.count_set pP hpP (i : ℤ) ((range p).filter (fun j : ℕ =>
      T.q' ≤ T.a ((i : ℤ) - j) ∧ γ + T.r' - T.P ≤ T.a ((i : ℤ) - j) ∧
        T.a ((i : ℤ) - j) < T.r' ∧ T.a ((i : ℤ) - j) < γ + T.q'))
    (max T.q' (γ + T.r' - T.P)) (min T.r' (γ + T.q'))
    (fun j hj => have h := mr hj; ⟨h.1, max_le h.2.1 h.2.2.1, lt_min h.2.2.2.1 h.2.2.2.2⟩)
  exact final_arith up low (cnt1 q1 q2 r1 r2 c1) (cnt3 q1 q2 r1 r2 c3)
    (cnt4 q1 q2 r1 r2 c4) (cnt2 q1 q2 r1 r2 c2) (cnt5 q1 q2 r1 r2 c5) (cnt5 r1 r2 q1 q2 c6)

end OMA.Bachman

namespace OMA.Bachman

open Polynomial Finset

/-- The number of representations `k = a s + b t` with `a < t`, `b < s`. -/
noncomputable def tc2 (s t k : ℕ) : ℤ :=
  ((range t ×ˢ range s).filter (fun x => x.1 * s + x.2 * t = k)).card

theorem tc2_le_one {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t) (k : ℕ) :
    0 ≤ tc2 s t k ∧ tc2 s t k ≤ 1 := by
  refine ⟨by unfold tc2; positivity, ?_⟩
  unfold tc2
  have : ((range t ×ˢ range s).filter (fun x => x.1 * s + x.2 * t = k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have e : a * s + b * t = a' * s + b' * t := h1.2.trans h2.2.symm
    have key : ∀ {m : ℕ} (hm : m.Prime) {u u' v : ℕ}, u < m → u' < m → ¬ m ∣ v →
        (u * v : ZMod m) = u' * v → u = u' := by
      intro m hm u u' v hu hu' hv huv
      have := Fact.mk hm
      have hv0 : (v : ZMod m) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      have := mul_right_cancel₀ hv0 huv
      rw [ZMod.natCast_eq_natCast_iff'] at this
      rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at this
    have hts : ¬ t ∣ s := fun h => hst ((Nat.prime_dvd_prime_iff_eq ht hs).1 h).symm
    have hst' : ¬ s ∣ t := fun h => hst ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
    have ha : a = a' := key ht h1.1.1 h2.1.1 hts (by
      have := congrArg (fun z : ℕ => (z : ZMod t)) e
      simpa using this)
    have hb : b = b' := key hs h1.1.2 h2.1.2 hst' (by
      have := congrArg (fun z : ℕ => (z : ZMod s)) e
      simpa using this)
    rw [ha, hb]
  exact_mod_cast this

/-- Binary cyclotomic coefficients are `-1`, `0` or `1` (Migotti). -/
theorem binary_coeff_bound {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t) (n : ℕ) :
    |(cyclotomic (s * t) ℤ).coeff n| ≤ 1 := by
  by_cases hn : n < s * t
  swap
  · have h0 : (cyclotomic (s * t) ℤ).coeff n = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_cyclotomic]
      have : 1 < s * t := by
        have := Nat.mul_le_mul hs.two_le ht.two_le
        omega
      exact lt_of_lt_of_le (Nat.totient_lt _ this) (not_lt.1 hn)
    rw [h0]; simp
  have hb := binary_identity hs ht hst
  have ga := geom_X s t
  have gb := geom_X t s
  rw [show t * s = s * t by ring] at ga
  set Φ := cyclotomic (s * t) ℤ
  set Ga := ∑ a ∈ range t, (X : ℤ[X]) ^ (a * s)
  set Gb := ∑ b ∈ range s, (X : ℤ[X]) ^ (b * t)
  have hpos : 0 < s * t := Nat.mul_pos hs.pos ht.pos
  have key : Φ * (X ^ (s * t) - 1) = (X - 1) * (Ga * Gb) := by
    apply mul_left_cancel₀ (X_pow_sub_one_ne_zero hpos)
    calc (X ^ (s * t) - 1) * (Φ * (X ^ (s * t) - 1))
        = Φ * ((Ga * (X ^ s - 1)) * (Gb * (X ^ t - 1))) := by rw [ga, gb]; ring
      _ = (Φ * (X ^ t - 1) * (X ^ s - 1)) * (Ga * Gb) := by ring
      _ = _ := by rw [hb]; ring
  have hT : ∀ k, (Ga * Gb).coeff k = tc2 s t k := by
    intro k
    have : Ga * Gb = ∑ x ∈ range t ×ˢ range s, (X : ℤ[X]) ^ (x.1 * s + x.2 * t) := by
      rw [Finset.sum_product]
      simp only [Ga, Gb, Finset.sum_mul, Finset.mul_sum, ← pow_add]
      exact Finset.sum_comm
    rw [this, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_boole, tc2]
    simp only [eq_comm]
  have hL : (Φ * (X ^ (s * t) - 1)).coeff n = -Φ.coeff n := by
    have : Φ * (X ^ (s * t) - 1) = -Φ + X ^ (s * t) * Φ := by ring
    rw [this, coeff_add, coeff_neg, coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hR : ((X - 1) * (Ga * Gb)).coeff n =
      (if 1 ≤ n then tc2 s t (n - 1) else 0) - tc2 s t n := by
    have : (X - 1) * (Ga * Gb) = X ^ 1 * (Ga * Gb) - Ga * Gb := by ring
    rw [this, coeff_sub, coeff_X_pow_mul', hT, hT]
  have e := congrArg (fun f => f.coeff n) key
  rw [hL, hR] at e
  have h1 := tc2_le_one hs ht hst n
  have h2 := tc2_le_one hs ht hst (n - 1)
  rw [abs_le]
  split_ifs at e <;> constructor <;> linarith

/-- The coefficients of `Φ_p` are `0` or `1`. -/
theorem prime_coeff_bound {s : ℕ} (hs : s.Prime) (n : ℕ) : |(cyclotomic s ℤ).coeff n| ≤ 1 := by
  have := Fact.mk hs
  rw [cyclotomic_prime, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  have : ((range s).filter (fun x => n = x)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    omega
  rw [abs_le]
  constructor
  · have : (0 : ℤ) ≤ ((range s).filter (fun x => n = x)).card := by positivity
    linarith
  · exact_mod_cast this

/-- Expansion keeps a coefficient bound. -/
theorem expand_coeff_bound {f : ℤ[X]} {k : ℕ} (hk : 0 < k) (h : ∀ n, |f.coeff n| ≤ 1) (n : ℕ) :
    |(expand ℤ k f).coeff n| ≤ 1 := by
  rw [coeff_expand hk]
  split_ifs
  · exact h _
  · simp

end OMA.Bachman

open Polynomial OMA.Bachman in
theorem OMA.solution : OMA.R_wp_sister_beiter_conjecture_R1.H1 := by
  intro p q r hp hq hr h3 hpq hqr i
  have hsmall : ∀ c : ℤ, |c| ≤ 1 → 4 * |c| ≤ 3 * (p : ℤ) := by
    intro c hc
    have : (3 : ℤ) ≤ p := by exact_mod_cast h3
    linarith
  rcases eq_or_lt_of_le hpq with rfl | hpq'
  · rcases eq_or_lt_of_le hqr with rfl | hqr'
    · apply hsmall
      have e : cyclotomic (p * p * p) ℤ = expand ℤ p (expand ℤ p (cyclotomic p ℤ)) := by
        rw [cyclotomic_expand_eq_cyclotomic hp (dvd_refl p) ℤ,
          cyclotomic_expand_eq_cyclotomic hp (dvd_mul_left p p) ℤ]
      rw [e]
      exact expand_coeff_bound hp.pos (expand_coeff_bound hp.pos (prime_coeff_bound hp)) i
    · apply hsmall
      have e : cyclotomic (p * p * r) ℤ = expand ℤ p (cyclotomic (p * r) ℤ) := by
        rw [cyclotomic_expand_eq_cyclotomic hp (dvd_mul_right p r) ℤ]
        congr 1
        ring
      rw [e]
      exact expand_coeff_bound hp.pos (binary_coeff_bound hp hr hqr'.ne) i
  · rcases eq_or_lt_of_le hqr with rfl | hqr'
    · apply hsmall
      have e : cyclotomic (p * q * q) ℤ = expand ℤ q (cyclotomic (p * q) ℤ) := by
        rw [cyclotomic_expand_eq_cyclotomic hq (dvd_mul_left q p) ℤ]
      rw [e]
      exact expand_coeff_bound hq.pos (binary_coeff_bound hp hq hpq'.ne) i
    · exact main_distinct hp hq hr hpq' (by omega) hqr'.ne i
