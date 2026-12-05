import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

/-!
# Primitive triangle descent for the analytic rank-zero BSD step

Credit: @samuelkahessay. The ordered noncongruence family is classical:
Iskra (1996), and Zhang, arXiv:1212.0196v1, Corollary 1.2. Zhang withdrew
the preprint as a corollary of Monsky. Reversing the order interchanges
the two Legendre-symbol conventions by quadratic reciprocity.
See also Lee–Lee–Nam–Yu, J. Number Theory 238 (2022), 474–501.

This file combines direct Fermat descent with an extremal-prime certificate.
H1 treats other elliptic curves. H2 treats primitive triangle obstructions
on the remaining congruent-number twists. Neither hypothesis concerns the
ordered prime products. Dirichlet provides products of every length.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

/-
Elementary descent infrastructure adapted from yachi/lean-playground
(fa9f1abf44db835b54667120a3c545a7eb2c30e7), Apache-2.0.
The excerpts below come from FermatTriangle, CongruentNumber, Genocchi,
and TwoPrimeCongruent. Some identifiers and tactics are adapted to v4.33.1.
-/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/- ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

variable {N : ℚ}
/-- The triangle of a point `(x, y)` of `E_N` with `y ≠ 0`. -/
theorem point_triangle {x y : ℚ} (hN : 0 < N) (hy : y ^ 2 = x ^ 3 - N ^ 2 * x) (hy0 : y ≠ 0) :
    0 < |(x ^ 2 - N ^ 2) / y| ∧ 0 < |2 * N * x / y| ∧
      |(x ^ 2 - N ^ 2) / y| ^ 2 + |2 * N * x / y| ^ 2 = ((x ^ 2 + N ^ 2) / y) ^ 2 ∧
      |(x ^ 2 - N ^ 2) / y| * |2 * N * x / y| = 2 * N := by
  have hxy : x * (x ^ 2 - N ^ 2) ≠ 0 := by
    intro h
    exact hy0 (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hy + h))
  have hx : x ≠ 0 := left_ne_zero_of_mul hxy
  have hx2 : x ^ 2 - N ^ 2 ≠ 0 := right_ne_zero_of_mul hxy
  refine ⟨abs_pos.mpr (div_ne_zero hx2 hy0),
    abs_pos.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hN.ne') hx) hy0), ?_, ?_⟩
  · rw [sq_abs, sq_abs]
    field_simp
    ring
  · have : (x ^ 2 - N ^ 2) / y * (2 * N * x / y) = 2 * N := by
      field_simp
      linear_combination -hy
    rw [← abs_mul, this, abs_of_pos (by positivity)]
theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
  -- the case of an odd first leg
  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

/-- Fermat's halving step. If `r = A²`, `r − s = C²` and `r + s = D²` are coprime squares, then
`u = (D + C)/2` and `v = (D − C)/2` form a primitive triangle with hypotenuse `A` and
`2 u v = s`. -/
theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

/- ### From rational triangles to `r, s` -/

/-- If `R g² = m D²` with `m` squarefree and `g ≠ 0`, then `R = m w²`. -/
theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

/-- A rational right triangle of squarefree area `m` gives coprime `r > s > 0` of opposite parity
with `r s (r − s)(r + s) = m w²`. -/
theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*(m : ℚ))) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h
  -- clear denominators
  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D
  -- divide by `g = gcd (X, Y)`
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

/- Fermat descent for odd squarefree area. -/
theorem descend_odd {m r s A B C D : ℤ} (hm : m % 2 = 1) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    (hs : 0 < s) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h1 : r = A ^ 2) (h2 : s = m * B ^ 2) (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r := by
  obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
    exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
  obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
  have hBe : Even B := by
    have : Even (m * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
    rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
    refine this.resolve_left fun hme ↦ ?_
    have : m % 2 = 0 := Int.even_iff.mp hme
    omega
  obtain ⟨B', rfl⟩ := hBe
  refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
  · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (m * B' ^ 2) := by
      linear_combination -2 * hprod + h2uv + h2
    exact mul_left_cancel₀ four_ne_zero this
  · have h1 : A ≤ A ^ 2 := by nlinarith
    nlinarith

/- Ordered quadratic-residue prime products. The family is classical
(Zhang, arXiv:1212.0196v1, Corollary 1.2, and Iskra).
The largest-prime test below works directly on the primitive triangle. -/

open Finset

private theorem split_support (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    {a b w : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : IsCoprime a b)
    (h : a*b = (∏ p ∈ S, (p : ℤ))*w^2) :
    ∃ T ⊆ S, ∃ A : ℤ, 0 < A ∧ a = (∏ p ∈ T, (p : ℤ))*A^2 := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨A,hA,h⟩ := exists_sq_eq_of_isCoprime hc (by simpa using h) ha
    exact ⟨∅,by simp,A,hA,by simpa using h⟩
  | @insert p S fresh ih =>
    have prim := hp p (mem_insert_self ..)
    have pos : (0 : ℤ) < p := by exact_mod_cast prim.pos
    have rest := fun q (hq : q ∈ S) => hp q (mem_insert_of_mem hq)
    rw [prod_insert fresh, mul_assoc] at h
    rcases (Nat.prime_iff_prime_int.mp prim).dvd_or_dvd (Dvd.intro _ h.symm) with
      ⟨c,rfl⟩ | ⟨c,rfl⟩
    · obtain ⟨T,hT,A,hA,he⟩ := ih rest (pos_of_mul_pos_right ha pos.le) hb
        hc.of_mul_left_right (mul_left_cancel₀ pos.ne' (by linear_combination h))
      exact ⟨insert p T,insert_subset_insert _ hT,A,hA,by
        rw [prod_insert (fun hx => fresh (hT hx)),he]; ring⟩
    · obtain ⟨T,hT,A,hA,he⟩ := ih rest ha (pos_of_mul_pos_right hb pos.le)
        hc.of_mul_right_right (mul_left_cancel₀ pos.ne' (by linear_combination h))
      exact ⟨T,hT.trans (subset_insert ..),A,hA,he⟩

private theorem support_dvd {T : Finset ℕ} {p : ℕ} {a A : ℤ}
    (h : a = (∏ i ∈ T, (i : ℤ))*A^2) (hp : p ∈ T) : (p : ℤ) ∣ a := by
  rw [h]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i : ℕ => (i : ℤ)) hp) _

private theorem square_mod {T : Finset ℕ} {p : ℕ} {a A : ℤ}
    (h : a = (∏ i ∈ T, (i : ℤ))*A^2)
    (hp : ∀ q ∈ T, IsSquare (q : ZMod p)) : IsSquare (a : ZMod p) := by
  rw [h]
  push_cast
  exact (Finset.isSquare_prod _ hp).mul (IsSquare.sq _)

private theorem bad_residues {p : ℕ} (hp : p.Prime) (h8 : p%8=3)
    {r s : ZMod p} (cop : ¬ (r=0 ∧ s=0))
    (R : r ≠ 0 → IsSquare r) (C : r-s ≠ 0 → IsSquare (r-s))
    (D : r+s ≠ 0 → IsSquare (r+s)) : r ≠ 0 ∧ r-s ≠ 0 ∧ r+s ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have ht : ¬IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
  have two : (2 : ZMod p) ≠ 0 := by
    intro he
    exact ht (he ▸ IsSquare.zero)
  have hr : r ≠ 0 := by
    rintro rfl
    have hs : s ≠ 0 := fun h => cop ⟨rfl,h⟩
    simp only [zero_sub,zero_add] at C D
    have e := (C (neg_ne_zero.mpr hs)).div (D hs)
    exact hn (by simpa [neg_div, hs] using e)
  have double (h : IsSquare (2*r)) : False :=
    ht (by simpa [hr] using h.div (R hr))
  refine ⟨hr, ?_, ?_⟩
  · intro h
    obtain rfl := sub_eq_zero.mp h
    apply double
    simpa only [← two_mul] using D (by rw [← two_mul]; exact mul_ne_zero two hr)
  · intro h
    have e : s = -r := by linear_combination h
    rw [e,sub_neg_eq_add,← two_mul] at C
    exact double (C (mul_ne_zero two hr))

theorem ordered_not_congruent (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p) (res : ∀ p ∈ S, p%8=3)
    (ord : ∀ p ∈ S, ∀ q ∈ S, p < q → IsSquare (p : ZMod q))
    (sf : Squarefree (∏ p ∈ S, p)) : ¬ (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*((∏ p ∈ S, p : ℕ) : ℚ)) := by
  intro tri
  obtain ⟨r,s,w,hs,hsr,hc,ho,h⟩ := exists_rs_of_isCongruent sf tri
  apply ne_mul_sq_of_descent _ hs hsr hc ho h
  clear r s w hs hsr hc ho h
  intro r s w hs hsr hc ho eqn
  have c1 := isCoprime_left_sub hc
  have c2 := isCoprime_left_add hc
  have c3 := isCoprime_sub_add_of_odd hc ho
  have c4 := isCoprime_right_sub hc
  have c5 := isCoprime_right_add hc
  have hr : 0 < r := by omega
  have ht : 0 < r-s := by omega
  have hu : 0 < r+s := by omega
  push_cast at eqn
  obtain ⟨U,hU,A,hA,eA⟩ := split_support S prime (w := w) (by omega : 0 < r)
    (by positivity : 0 < s*(r-s)*(r+s)) ((hc.mul_right c1).mul_right c2)
    (by linear_combination eqn)
  obtain ⟨V,hV,C,hC,eC⟩ := split_support S prime (w := w) (by omega : 0 < r-s)
    (by positivity : 0 < r*s*(r+s)) ((c1.symm.mul_right c4.symm).mul_right c3)
    (by linear_combination eqn)
  obtain ⟨W,hW,D,hD,eD⟩ := split_support S prime (w := w) (by omega : 0 < r+s)
    (by positivity : 0 < r*s*(r-s)) ((c2.symm.mul_right c5.symm).mul_right c3.symm)
    (by linear_combination eqn)
  let B := U ∪ V ∪ W
  have empty : B = ∅ := by
    by_contra h
    let q := B.max' (Finset.nonempty_iff_ne_empty.mpr h)
    have mem : q ∈ B := Finset.max'_mem ..
    have incl : B ⊆ S := union_subset (union_subset hU hV) hW
    have hq := incl mem
    have sq {T : Finset ℕ} (sub : T ⊆ B) {a z : ℤ}
        (hz : a = (∏ i ∈ T,(i:ℤ))*z^2) (nz : (a : ZMod q) ≠ 0) : IsSquare (a : ZMod q) := by
      apply square_mod hz
      intro k hk
      apply ord k (incl (sub hk)) q hq
      apply lt_of_le_of_ne (Finset.le_max' B k (sub hk))
      intro heq
      have hk : q ∈ T := by rw [← show k = q from heq]; exact hk
      exact nz ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (support_dvd hz hk))
    have cp : ¬ ((r : ZMod q)=0 ∧ (s : ZMod q)=0) := by
      rintro ⟨hr,hs⟩
      exact (Nat.prime_iff_prime_int.mp (prime _ hq)).not_isUnit (hc.isUnit_of_dvd'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hs))
    have result := bad_residues (prime _ hq) (res _ hq) cp
      (sq (by dsimp [B]; exact (subset_union_left.trans subset_union_left)) eA)
      (by simpa using sq (by dsimp [B]; exact (subset_union_right.trans subset_union_left)) eC)
      (by simpa using sq (by dsimp [B]; exact subset_union_right) eD)
    rcases mem_union.mp mem with k|k
    · rcases mem_union.mp k with k|k
      · exact result.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (support_dvd eA k))
      · exact result.2.1 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (support_dvd eC k))
    · exact result.2.2 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (support_dvd eD k))
  have allEmpty : U = ∅ ∧ V = ∅ ∧ W = ∅ := by simpa [B] using empty
  rcases allEmpty with ⟨rfl,rfl,rfl⟩
  simp only [prod_empty,one_mul] at eA eC eD
  obtain ⟨b,eb⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr sf)
    (by positivity : A*C*D ≠ 0) (R := s) (D := w) (by
      push_cast
      rw [← eqn]
      linear_combination -s*(r-s)*(r+s)*eA - A^2*s*(r+s)*eC - A^2*C^2*s*eD)
  apply descend_odd _ hA hC hD hs hc ho eA eb eC eD
  have odd : Odd (∏ p ∈ S,p) := Finset.prod_induction _ _ (fun _ _ => Odd.mul) (by decide) (fun p hp => Nat.odd_iff.mpr (by have := res p hp; omega))
  exact Int.odd_iff.mp (by exact_mod_cast odd)

open Finset

theorem ordered_sets (k : ℕ) : ∃ S : Finset ℕ, S.card = k ∧
    (∀ p ∈ S, p.Prime ∧ p%8=3) ∧
    ∀ p ∈ S, ∀ q ∈ S, p < q → IsSquare (p : ZMod q) := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨S,card,prime,ord⟩ := ih
    let N := ∏ p ∈ S,p
    have pos : 0 < N := prod_pos fun p hp => (prime p hp).1.pos
    have odd : Odd N := Finset.prod_induction _ _ (fun _ _ => Odd.mul) (by decide) (fun p hp => Nat.odd_iff.mpr (by have := (prime p hp).2; omega))
    have cop : IsCoprime (4*(N:ℤ)-1) ((8*N:ℕ):ℤ) :=
      ⟨4*(N:ℤ)-1,1-2*(N:ℤ),by push_cast; ring⟩
    obtain ⟨q,hq,qp,hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (S.sup id)
      (by positivity : 8*N ≠ 0) cop
    have gt (p) (hp : p ∈ S) : p < q := lt_of_le_of_lt (Finset.le_sup (f := id) hp) hq
    have q8 : q%8=3 := by
      have h := hm.of_dvd (by exact_mod_cast (dvd_mul_right 8 N) : (8:ℤ) ∣ (8*N:ℕ))
      change (q:ℤ)%8 = (4*(N:ℤ)-1)%8 at h
      obtain ⟨d,hd⟩ := odd
      omega
    have cross (p) (hp : p ∈ S) : IsSquare (p : ZMod q) := by
      obtain ⟨pp,p8⟩ := prime p hp
      let : Fact p.Prime := ⟨pp⟩
      let : Fact q.Prime := ⟨qp⟩
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := q) (q := p)
        (by omega) (by omega) (gt p hp).ne').mpr
      have pd : p ∣ N := Finset.dvd_prod_of_mem id hp
      have h := hm.of_dvd (by exact_mod_cast (pd.trans (dvd_mul_left N 8)) : (p:ℤ) ∣ (8*N:ℕ))
      have eq : (q : ZMod p) = -1 := by
        have hh := (ZMod.intCast_eq_intCast_iff ..).mpr h
        push_cast at hh
        rw [(ZMod.natCast_eq_zero_iff ..).mpr pd] at hh
        simpa using hh
      rw [eq,ZMod.exists_sq_eq_neg_one_iff]
      omega
    refine ⟨insert q S,by rw [card_insert_of_notMem (fun h => (gt q h).false),card],?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ⟨qp,q8⟩
      · exact prime p hp
    · intro a ha b hb hab
      rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
      · omega
      · have := gt _ hb; omega
      · exact eb.symm ▸ cross _ ha
      · exact ord _ ha _ hb hab

theorem product_squarefree (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S,p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hn
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h _ hp) (h _ hq)).mpr hn)
  · exact fun p hp => (h p hp).squarefree

open WeierstrassCurve WeierstrassCurve.Affine

theorem four_points_affine {n : ℚ} (hn : 0 < n) (hc : ¬ (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*n)) (x y : ℚ) :
    y^2 = x^3 - n^2*x ↔ y=0 ∧ (x=0 ∨ x=n ∨ x= -n) := by
  constructor
  · intro eqn
    have hy : y=0 := by
      by_contra hy
      exact hc ⟨_,_,_,point_triangle hn eqn hy⟩
    subst y
    have h : x*(x-n)*(x+n)=0 := by linear_combination -eqn
    simpa [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc] using h
  · rintro ⟨rfl,rfl|rfl|rfl⟩ <;> ring

/-- For each number of prime factors there is a squarefree twist with exactly
three affine rational points, and hence four points counting infinity. -/
theorem exists_twist_four_points (k : ℕ) : ∃ n : ℕ, Squarefree n ∧ n.primeFactors.card = k ∧
    ∀ x y : ℚ, y^2 = x^3 - (n:ℚ)^2*x ↔ y=0 ∧ (x=0 ∨ x=n ∨ x= -(n:ℚ)) := by
  obtain ⟨S,card,prime,ord⟩ := ordered_sets k
  have hp := fun p (h : p ∈ S) => (prime p h).1
  have sf := product_squarefree S hp
  refine ⟨∏ p ∈ S,p,sf,by rwa [Nat.primeFactors_prod hp],?_⟩
  exact four_points_affine (by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero)
    (ordered_not_congruent S hp (fun p h => (prime p h).2) ord sf)

/-- A variable change preserves the cubic equation.
Adapted from Michael Stoll's variableChange_equation. -/
private theorem change_equation (W : WeierstrassCurve ℚ) (v : VariableChange ℚ) (x y : ℚ) :
    W.toAffine.Equation ((v.u : ℚ)^2*x+v.r) ((v.u : ℚ)^3*y+(v.u : ℚ)^2*v.s*x+v.t) ↔
      (v • W).toAffine.Equation x y := by
  have hu : (v.u : ℚ) ≠ 0 := v.u.ne_zero
  simp only [equation_iff', variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,Units.val_inv_eq_inv_val,field]
  constructor <;> intro h <;> linear_combination h

theorem twist_killed_by_two (n : ℕ) (hn : 0 < n) (hc : ¬ (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*(n:ℚ)))
    (v : VariableChange ℚ) :
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)
    ∀ P : E.Point, 2 • P = 0 := by
  intro E P
  cases P with
  | zero => exact nsmul_zero _
  | some x y h =>
    let W : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
    let X := (v.u : ℚ)^2*x + v.r
    let Y := (v.u : ℚ)^3*y + (v.u : ℚ)^2*v.s*x + v.t
    have eqn := (change_equation W v x y).mpr h.1
    have eq' : Y^2 = X^3 - (n:ℚ)^2*X := by
      simpa [W,X,Y,equation_iff,sub_eq_add_neg] using eqn
    have hy := ((four_points_affine (by exact_mod_cast hn) hc X Y).mp eq').1
    rw [two_smul]
    apply Point.add_self_of_Y_eq
    have hu : (v.u:ℚ) ≠ 0 := v.u.ne_zero
    dsimp [Y] at hy
    simp [E,negY,variableChange_a₁,variableChange_a₃,Units.val_inv_eq_inv_val]
    field_simp
    linear_combination 2 * hy

open WeierstrassCurve WeierstrassCurve.Affine

theorem twist_point_card {n : ℚ} (hn : 0 < n) (hc : ¬ (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*n)) :
    Nat.card (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point = 4 := by
  classical
  let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-n^2,0⟩
  change Nat.card W.Point = 4
  let : W.IsElliptic := by
    rw [isElliptic_iff]
    simp [W,Δ,b₂,b₄,b₆,b₈,hn.ne']
  let T : Finset (ℚ × ℚ) := {(0,0),(n,0),(-n,0)}
  have equivT : (fun xy : ℚ × ℚ => W.Equation xy.1 xy.2) = (fun xy => xy ∈ T) := by
    funext ⟨x,y⟩
    apply propext
    simp only [W,equation_iff,zero_mul,add_zero,neg_mul,← sub_eq_add_neg]
    rw [four_points_affine hn hc]
    simp [T,Prod.mk.injEq,and_or_left,and_comm]
    tauto
  let e := W.pointEquiv.trans (Equiv.subtypeEquivProp equivT).optionCongr
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]
  have ne : n ≠ -n := by linarith
  simp [T, hn.ne',hn.ne,ne]

theorem infinitely_many_four_point_twists :
    Set.Infinite {n : ℕ | Squarefree n ∧
      Nat.card (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point = 4} := by
  apply Set.Infinite.of_image (f := fun n : ℕ => n.primeFactors.card)
  apply Set.Infinite.mono _ Set.infinite_univ
  intro k _
  obtain ⟨S,card,prime,ord⟩ := ordered_sets k
  have hp := fun p (h : p ∈ S) => (prime p h).1
  have sf := product_squarefree S hp
  exact ⟨∏ p ∈ S,p,⟨sf,twist_point_card (by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero)
    (ordered_not_congruent S hp (fun p h => (prime p h).2) ord sf)⟩,
    (congrArg Finset.card (Nat.primeFactors_prod hp)).trans card⟩

/-- For curves outside the squarefree congruent-number twist classes, the
analytic rank-zero input implies that all rational points have finite order. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ (n : ℕ) (v : VariableChange ℚ), Squarefree n ∧
      E = v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, IsOfFinAddOrder P

/-- The residual twist input concerns primitive integer triangles only.
The already settled ordered prime products are explicitly excluded. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
    (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) ≠ (n:ℤ)*w^2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H2 := by
  intro away residual E _ L continuation ordZero
  apply Module.IsTorsion.finrank_eq_zero
  apply isAddTorsion_iff_isTorsion_int.mp
  by_cases shape : ∃ (n : ℕ) (v : VariableChange ℚ), Squarefree n ∧
      E = v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)
  · obtain ⟨n,v,sf,rfl⟩ := shape
    have hc : ¬ (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*(n:ℚ)) := by
      by_cases family : (∀ p ∈ n.primeFactors, p % 8 = 3) ∧
          ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q)
      · have eqn := Nat.prod_primeFactors_of_squarefree sf
        simpa only [eqn] using ordered_not_congruent n.primeFactors
          (fun p h => Nat.prime_of_mem_primeFactors h) family.1 family.2 (by rwa [eqn])
      · intro tri
        obtain ⟨r,s,w,hs,hsr,cop,odd,eqn⟩ := exists_rs_of_isCongruent sf tri
        exact residual n v L sf family continuation ordZero r s w hs hsr cop odd eqn
    intro P
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨2,by decide,twist_killed_by_two n (Nat.pos_of_ne_zero sf.ne_zero) hc v P⟩
  · exact away E L shape continuation ordZero

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2
