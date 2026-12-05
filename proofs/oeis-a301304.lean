import OMAStatements.S_oeis_a301304

/-!
The square side condition is satisfied by a positive first coordinate paired
with zero, or by two equal positive coordinates. To get these pairs, we show
that twice every positive odd integer is a sum of three squares. Halving the
even coordinate and taking the half-sum and half-difference of the two odd
coordinates gives a representation of the original odd integer by 2, 1, 1.

The ternary norm step uses the Minkowski box argument for Legendre's equation
from Todd Cochrane's Theory of Numbers, section 13.7.
https://math.ksu.edu/~cochrane/m706/m706s20/m706s20notes.pdf

The descent from rational to integral squares is the Aubry–Davenport–Cassels
argument described in John H. Conway's The Sensual (Quadratic) Form, p. 139.
https://webhomes.maths.ed.ac.uk/~v1ranick/papers/conwaysens.pdf
-/

namespace Proof_S_oeis_a301304

private lemma nearest_remainder (x d : ℤ) (hd : 0 < d) :
    ∃ q r : ℤ, x = d * q + r ∧ -(d : ℤ) ≤ 2 * r ∧ 2 * r ≤ d := by
  let q := (x + d / 2) / d
  let r := (x + d / 2) % d
  have h₁ : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have h₂ : r < d := Int.emod_lt_of_pos _ hd
  have h₃ : r + d * q = x + d / 2 := Int.emod_add_mul_ediv _ _
  exact ⟨q, r - d / 2, by linarith, by omega, by omega⟩

/-- Aubry–Davenport–Cassels descent for the sum of three squares. -/
private lemma integral_three_squares (n : ℤ) {d : ℕ} (hd : 0 < d)
    (x y z : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = n * (d : ℤ) ^ 2) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  induction d using Nat.strong_induction_on generalizing x y z with
  | h d ih =>
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    obtain ⟨a, r, hx, hr₁, hr₂⟩ := nearest_remainder x d hd'
    obtain ⟨b, s, hy, hs₁, hs₂⟩ := nearest_remainder y d hd'
    obtain ⟨c, t, hz, ht₁, ht₂⟩ := nearest_remainder z d hd'
    let e := a ^ 2 + b ^ 2 + c ^ 2 - n
    let l := a * r + b * s + c * t
    let k := -(2 * l + d * e)
    have hk : r ^ 2 + s ^ 2 + t ^ 2 = (d : ℤ) * k := by
      rw [hx, hy, hz] at h
      dsimp [k, l, e]
      linear_combination h
    by_cases hzero : k = 0
    · rw [hzero, mul_zero] at hk
      have hr : r = 0 := by nlinarith
      have hs : s = 0 := by nlinarith
      have ht : t = 0 := by nlinarith
      refine ⟨a, b, c, ?_⟩
      rw [hx, hy, hz, hr, hs, ht, add_zero, add_zero, add_zero] at h
      have hf : (d : ℤ) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - n) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hd'.ne'))
    have hkpos : 0 < k := by
      have hh : 0 ≤ (d : ℤ) * k := by rw [← hk]; positivity
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hh hd') (fun h => hzero h.symm)
    have hbound : k < (d : ℤ) := by
      have hr : (2 * r) ^ 2 ≤ (d : ℤ) ^ 2 := sq_le_sq' hr₁ hr₂
      have hs : (2 * s) ^ 2 ≤ (d : ℤ) ^ 2 := sq_le_sq' hs₁ hs₂
      have ht : (2 * t) ^ 2 ≤ (d : ℤ) ^ 2 := sq_le_sq' ht₁ ht₂
      have hlt : (d : ℤ) * k < (d : ℤ) * d := by
        nlinarith only [hr, hs, ht, hk, sq_pos_of_pos hd']
      exact lt_of_mul_lt_mul_left hlt hd'.le
    have hnext : (k * a + e * r) ^ 2 + (k * b + e * s) ^ 2 + (k * c + e * t) ^ 2 = n * k ^ 2 := by
      have he : k + 2 * l + d * e = 0 := by dsimp [k]; ring
      calc
        _ = n * k ^ 2 + e * k * (k + 2 * l + d * e) := by
          dsimp [l]
          calc
            _ = n * k ^ 2 + e * k * (k + 2 * (a * r + b * s + c * t)) + e ^ 2 * (r ^ 2 + s ^ 2 + t ^ 2) := by
              dsimp [e]
              ring
            _ = _ := by rw [hk]; ring
        _ = _ := by rw [he, mul_zero, add_zero]
    let j := k.toNat
    have hj : (j : ℤ) = k := Int.toNat_of_nonneg hkpos.le
    rw [← hj] at hbound hkpos hnext
    exact ih j (by exact_mod_cast hbound) (by exact_mod_cast hkpos) _ _ _ hnext

private lemma twice_to_repeated (n : ℤ) (hn : n % 2 = 1) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 * n) :
    ∃ x y z : ℤ, 2 * x ^ 2 + y ^ 2 + z ^ 2 = n := by
  have sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
    have hh := (Int.ModEq.pow 2 (Int.mod_modEq x 4))
    have hn : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hn with hm | hm | hm | hm <;>
      simp only [Int.ModEq, hm] at hh <;> norm_num at hh <;> omega
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  have hc := sq_mod_four c
  have hperm : (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
      (b % 2 = 0 ∧ a % 2 = 1 ∧ c % 2 = 1) ∨
      (c % 2 = 0 ∧ a % 2 = 1 ∧ b % 2 = 1) := by omega
  have combine (u v w : ℤ) (hu : u % 2 = 0) (hv : v % 2 = 1) (hw : w % 2 = 1)
      (hh : u ^ 2 + v ^ 2 + w ^ 2 = 2 * n) :
      ∃ x y z : ℤ, 2 * x ^ 2 + y ^ 2 + z ^ 2 = n := by
    refine ⟨u / 2, (v + w) / 2, (v - w) / 2, ?_⟩
    have h₁ : u = 2 * (u / 2) := by omega
    have h₂ : v + w = 2 * ((v + w) / 2) := by omega
    have h₃ : v - w = 2 * ((v - w) / 2) := by omega
    have h₄ : (v + w) ^ 2 + (v - w) ^ 2 = 2 * (v ^ 2 + w ^ 2) := by ring
    rw [h₂, h₃] at h₄
    rw [h₁] at hh
    nlinarith only [h₄, hh]
  rcases hperm with hp | hp | hp
  · exact combine a b c hp.1 hp.2.1 hp.2.2 h
  · exact combine b a c hp.1 hp.2.1 hp.2.2 (by linear_combination h)
  · exact combine c a b hp.1 hp.2.1 hp.2.2 (by linear_combination h)

/-- The progression `p ≡ 2 * m - 1 [ZMOD 8 * m]` makes `2 * m` a square
modulo `p` by quadratic reciprocity and the supplementary law for 2. -/
private lemma auxiliary_prime (m : ℕ) (hm : m % 2 = 1) :
    ∃ p : ℕ, 2 * m < p ∧ p.Prime ∧ p % 4 = 1 ∧
      (2 * (m : ℤ)) ∣ (p : ℤ) + 1 ∧ ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - 2 * (m : ℤ) := by
  let a : ℤ := 2 * (m : ℤ) - 1
  have hc₂ : IsCoprime a (2 : ℤ) := ⟨-1, m, by dsimp [a]; ring⟩
  have hcₘ : IsCoprime a (m : ℤ) := ⟨-1, 2, by dsimp [a]; ring⟩
  have hc : IsCoprime a (↑(8 * m) : ℤ) := by
    push_cast
    exact (show IsCoprime a ((2 : ℤ) ^ 3) from hc₂.pow_right).mul_right hcₘ
  obtain ⟨p, hpgt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (2 * m) (by omega : 8 * m ≠ 0) hc
  have hp₈z := hpmod.of_dvd (show (8 : ℤ) ∣ (↑(8 * m) : ℤ) by push_cast; exact dvd_mul_right _ _)
  have hp₈ : (p : ℤ) % 8 = (2 * (m : ℤ) - 1) % 8 := hp₈z
  have hp₄ : p % 4 = 1 := by omega
  have hd : (2 * (m : ℤ)) ∣ (p : ℤ) + 1 := by
    obtain ⟨t, ht⟩ := hpmod.symm.dvd
    refine ⟨1 + 4 * t, ?_⟩
    dsimp [a] at ht
    linear_combination ht
  have hjm : jacobiSym (p : ℤ) m = jacobiSym (-1) m := by
    apply jacobiSym.mod_left'
    exact (Int.modEq_iff_dvd.mpr (by
      have hh : (m : ℤ) ∣ (p : ℤ) + 1 := dvd_trans (dvd_mul_left _ _) hd
      simpa using hh) : (-1 : ℤ) ≡ (p : ℤ) [ZMOD (m : ℤ)]).symm
  have hj : jacobiSym (2 * (m : ℤ)) p = 1 := by
    rw [jacobiSym.mul_left,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp₄ (Nat.odd_iff.mpr hm), hjm,
      jacobiSym.at_neg_one (Nat.odd_iff.mpr hm),
      jacobiSym.at_two (Nat.odd_iff.mpr (by omega : p % 2 = 1)),
      ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
    by_cases hm₄ : m % 4 = 1
    · have hp₈' : p % 8 = 1 := by omega
      simp [hm, hm₄, hp₈', show p % 2 = 1 by omega]
    · have hp₈' : p % 8 = 5 := by omega
      simp [hm, hm₄, hp₈', show p % 2 = 1 by omega]
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  refine ⟨p, hpgt, hp, hp₄, hd, r.valMinAbs, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  push_cast at hr
  exact sub_eq_zero.mpr (by simpa only [sq] using hr.symm)

open MeasureTheory Set Module
open scoped Matrix

/-- Apply the compact form of Minkowski's theorem to a rectangular box and
the lattice with basis columns `(a, 0, 0)`, `(b, 1, 0)`, `(c, 0, 1)`. -/
private lemma lattice_box (a b c : ℤ) (ha : 0 < a) (u v w : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvol : u * v * w = a) :
    ∃ i y z : ℤ, let x := a * i + b * y + c * z
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ |(x : ℝ)| ≤ u ∧ |(y : ℝ)| ≤ v ∧ |(z : ℝ)| ≤ w := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![↑a, ↑b, ↑c; 0, 1, 0; 0, 0, 1]
  have hdet : A.det = a := by simp [A, Matrix.det_fin_three]
  let B₀ := Pi.basisFun ℝ (Fin 3)
  let e := A.toLinearEquiv B₀ (hdet ▸ (show IsUnit (a : ℝ) from
    (Int.cast_pos.mpr ha).ne'.isUnit))
  let B := B₀.map e
  have he (v : Fin 3 → ℝ) : e v = A *ᵥ v := by
    change Matrix.toLin B₀ B₀ A v = _
    rw [show B₀ = Pi.basisFun ℝ (Fin 3) by rfl, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  have hB : Matrix.of B = A.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, he, B₀, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let R : Fin 3 → ℝ := ![u, v, w]
  let S := Icc (-R) R
  have hR (i : Fin 3) : 0 ≤ R i := by fin_cases i <;> assumption
  have hS : volume S = ENNReal.ofReal (8 * (a : ℝ)) := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_three]
    simp only [Pi.neg_apply, sub_neg_eq_add]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R 0 + R 0),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (R 0 + R 0) * (R 1 + R 1))]
    congr 1
    change (u + u) * (v + v) * (w + w) = _
    linear_combination 8 * hvol
  have hF : volume (ZSpan.fundamentalDomain B) * 2 ^ finrank ℝ (Fin 3 → ℝ) ≤ volume S := by
    rw [ZSpan.volume_fundamentalDomain, hB, Matrix.det_transpose, hdet,
      abs_of_pos (Int.cast_pos.mpr ha), hS]
    simp only [Module.finrank_pi, Fintype.card_fin]
    norm_num
    exact le_of_eq (mul_comm _ _)
  let : Countable (Submodule.span ℤ (range B)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range B)))
  obtain ⟨q, hq₀, hq⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      (ZSpan.isAddFundamentalDomain' B volume)
      (s := S) (fun x hx => ⟨fun i => by simpa using neg_le_neg (hx.2 i),
        fun i => by simpa using neg_le_neg (hx.1 i)⟩)
      (convex_Icc _ _) isCompact_Icc hF
  have hqmem : (q : Fin 3 → ℝ) ∈ Submodule.span ℤ (range B) := q.property
  choose k hk using (B.mem_span_iff_repr_mem ℤ _).mp hqmem
  have hqrepr : (q : Fin 3 → ℝ) = e (fun i => (k i : ℝ)) := by
    apply B.equivFun.injective
    ext i
    simpa [B, B₀, Basis.equivFun_apply] using (hk i).symm
  let x : ℤ := a * k 0 + b * k 1 + c * k 2
  have hqeq : (q : Fin 3 → ℝ) = ![(x : ℝ), (k 1 : ℝ), (k 2 : ℝ)] := by
    rw [hqrepr, he]
    ext j
    fin_cases j <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hq₁ : ∀ j, |(q : Fin 3 → ℝ) j| ≤ R j := fun j => abs_le.mpr ⟨hq.1 j, hq.2 j⟩
  rw [hqeq] at hq₁
  refine ⟨k 0, k 1, k 2, ?_, hq₁ 0, hq₁ 1, hq₁ 2⟩
  change x ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0
  by_contra! hz
  apply hq₀
  apply Subtype.ext
  rw [hqeq]
  ext j
  fin_cases j <;> simp [hz.1, hz.2.1, hz.2.2]

private lemma prime_mul_not_square {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (x : ℤ) :
    x ^ 2 ≠ (p : ℤ) * n := by
  intro he
  have hdiv : (p : ℤ) ∣ x ^ 2 := ⟨n, he⟩
  obtain ⟨t, ht⟩ := Int.Prime.dvd_pow' hp hdiv
  have he' : (p : ℤ) * (p * t ^ 2) = (p : ℤ) * n := by rw [ht] at he; linear_combination he
  have hd : (p : ℤ) ∣ (n : ℤ) :=
    ⟨t ^ 2, (mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) he').symm⟩
  exact hn (by exact_mod_cast hd)

/-- The two congruences define a lattice on which the diagonal form is divisible
by `p * n`. A compact Minkowski box forces its value to be zero or `p * n`. -/
private lemma binary_norm_representation {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpn : n < p) (hd : (n : ℤ) ∣ (p : ℤ) + 1) {r : ℤ}
    (hr : (p : ℤ) ∣ r ^ 2 - n) :
    ∃ x y d : ℤ, d ≠ 0 ∧ x ^ 2 + (p : ℤ) * y ^ 2 = (n : ℤ) * d ^ 2 := by
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hnz : 0 < (n : ℤ) := by exact_mod_cast hn
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have habs : ¬ p ∣ n := fun h => (Nat.le_of_dvd hn h).not_gt hpn
  have hcop : IsCoprime (p : ℤ) (n : ℤ) := by
    simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] using
      (hp.dvd_iff_not_coprime.not.mp habs)
  have hvol : Real.sqrt ((p : ℝ) * n) * Real.sqrt n * Real.sqrt p = ↑((p : ℤ) * n) := by
    rw [mul_assoc, ← Real.sqrt_mul hnr.le, mul_comm (n : ℝ) (p : ℝ), ← sq,
      Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  obtain ⟨i, y, z, hnzero, hx, hy, hz⟩ :=
    lattice_box ((p : ℤ) * n) (-(p : ℤ)) (((p : ℤ) + 1) * r) (mul_pos hpz hnz)
      (Real.sqrt ((p : ℝ) * n)) (Real.sqrt n) (Real.sqrt p)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hvol
  let x : ℤ := (p : ℤ) * n * i + (-(p : ℤ)) * y + ((p : ℤ) + 1) * r * z
  change x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 at hnzero
  change |(x : ℝ)| ≤ _ at hx
  have sq_bound (a : ℤ) (b : ℝ) (hb : 0 ≤ b) (h : |(a : ℝ)| ≤ Real.sqrt b) :
      (a : ℝ) ^ 2 ≤ b := by
    rw [← Real.sq_sqrt hb]
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (Real.sqrt_nonneg b)] using h)
  have hxle : x ^ 2 ≤ (p : ℤ) * n := by exact_mod_cast sq_bound x _ (by positivity) hx
  have hyle : y ^ 2 ≤ (n : ℤ) := by exact_mod_cast sq_bound y _ hnr.le hy
  have hzle : z ^ 2 ≤ (p : ℤ) := by exact_mod_cast sq_bound z _ hpr.le hz
  have hxlt := hxle.lt_of_ne (prime_mul_not_square hp habs x)
  have hzlt : z ^ 2 < (p : ℤ) := hzle.lt_of_ne (by
    simpa using prime_mul_not_square hp hp.not_dvd_one z)
  obtain ⟨s, hs⟩ := hr
  obtain ⟨t, ht⟩ := hd
  have hxp : x - r * z = (p : ℤ) * ((n : ℤ) * i - y + r * z) := by dsimp [x]; ring
  have hxn : x - y = (n : ℤ) * ((p : ℤ) * i - t * y + t * r * z) := by
    dsimp [x]
    linear_combination (-y + r * z) * ht
  let Q := x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2
  have hpQ : (p : ℤ) ∣ Q := by
    refine ⟨((n : ℤ) * i - y + r * z) * (x + r * z) + y ^ 2 + s * z ^ 2, ?_⟩
    change x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 = _
    linear_combination (x + r * z) * hxp + z ^ 2 * hs
  have hnQ : (n : ℤ) ∣ Q := by
    refine ⟨((p : ℤ) * i - t * y + t * r * z) * (x + y) + t * y ^ 2 - z ^ 2, ?_⟩
    change x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 = _
    linear_combination (x + y) * hxn + y ^ 2 * ht
  obtain ⟨k, hk⟩ := hcop.mul_dvd hpQ hnQ
  have hlow : (p : ℤ) * n * (-1) < Q := by
    dsimp [Q]
    nlinarith only [mul_lt_mul_of_pos_left hzlt hnz, sq_nonneg x, mul_nonneg hpz.le (sq_nonneg y)]
  have hhigh : Q < (p : ℤ) * n * 2 := by
    dsimp [Q]
    nlinarith only [hxlt, mul_le_mul_of_nonneg_left hyle hpz.le, mul_nonneg hnz.le (sq_nonneg z)]
  have hklo : -1 < k := lt_of_mul_lt_mul_left (hk ▸ hlow) (mul_pos hpz hnz).le
  have hkhi : k < 2 := lt_of_mul_lt_mul_left (hk ▸ hhigh) (mul_pos hpz hnz).le
  change x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 = (p : ℤ) * n * k at hk
  rcases (show k = 0 ∨ k = 1 by omega) with h0 | h1
  · rw [h0, mul_zero] at hk
    have hz0 : z ≠ 0 := by
      intro h
      simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hk
      have hx0 : x = 0 := by
        have hh := mul_nonneg hpz.le (sq_nonneg y)
        nlinarith
      have hy0 : y = 0 := by
        by_contra hy0
        have hh := mul_pos hpz (sq_pos_of_ne_zero hy0)
        nlinarith
      exact hnzero.elim (fun h => h hx0) (fun h' => h'.elim (fun h => h hy0) (fun h' => h' h))
    exact ⟨x, y, z, hz0, sub_eq_zero.mp hk⟩
  · rw [h1, mul_one] at hk
    -- Multiply the two binary norms to clear the new denominator.
    refine ⟨x * z + (p : ℤ) * y, y * z - x, z ^ 2 + (p : ℤ), by positivity, ?_⟩
    linear_combination (z ^ 2 + (p : ℤ)) * hk

private lemma twice_odd_three_squares (m : ℕ) (hm : m % 2 = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (m : ℤ) := by
  obtain ⟨p, hpgt, hp, hp₄, hd, r, hr⟩ := auxiliary_prime m hm
  obtain ⟨x, y, d, hd₀, h⟩ := binary_norm_representation hp
    (show 0 < 2 * m by omega) hpgt (by exact_mod_cast hd) (r := r) (by exact_mod_cast hr)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hpab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hpab' : (p : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hpab.symm
  refine integral_three_squares (2 * (m : ℤ))
    (Int.natAbs_pos.mpr hd₀) x (a * y) (b * y) ?_
  push_cast at h
  rw [Int.natCast_natAbs, sq_abs]
  linear_combination h - y ^ 2 * hpab'

private lemma integer_representations (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) ∨ (∃ x y z : ℤ, 2 * x ^ 2 + y ^ 2 + z ^ 2 = n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : n % 2 = 1
    · right
      obtain ⟨a, b, c, h⟩ := twice_odd_three_squares n ho
      exact twice_to_repeated n (by exact_mod_cast ho) a b c h
    by_cases h₄ : n % 4 = 0
    · have he : n = 4 * (n / 4) := by omega
      have he' : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) := by exact_mod_cast he
      rcases ih (n / 4) (by omega) (by omega) with ⟨x, y, z, h⟩ | ⟨x, y, z, h⟩
      · left
        exact ⟨2 * x, 2 * y, 2 * z, by rw [he']; linear_combination 4 * h⟩
      · right
        exact ⟨2 * x, 2 * y, 2 * z, by rw [he']; linear_combination 4 * h⟩
    · left
      have he : n = 2 * (n / 2) := by omega
      have he' : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by exact_mod_cast he
      obtain ⟨x, y, z, h⟩ := twice_odd_three_squares (n / 2) (by omega)
      exact ⟨x, y, z, h.trans he'.symm⟩

open OMA.S_oeis_a301304 in
private lemma count_witness {n x y z w k m : ℕ}
    (hxy : y ≤ x) (hzw : z ≤ w) (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n)
    (hk : k < 3) (hm : 0 < m) (he : x ^ 2 + 7 * y ^ 2 = 2 ^ k * m ^ 2) : 0 < a n := by
  have hb (i : ℕ) : i ≤ i ^ 2 := by simpa [pow_two] using Nat.le_mul_self i
  have hgood : good x y := by
    have hl : m ^ 2 ≤ 2 ^ k * m ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨k, Finset.mem_range.mpr hk, m, Finset.mem_range.mpr (by have := hb m; omega), hm, he⟩
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, z, w), Finset.mem_filter.mpr ⟨?_, hxy, hzw, hs, hgood⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  have hx := hb x
  have hy := hb y
  have hz := hb z
  have hw := hb w
  omega

private lemma natAbs_squares (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

open OMA.S_oeis_a301304 in
private lemma count_of_three {n x y z : ℕ} (hn : 0 < n)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = n) : 0 < a n := by
  have first (u v w : ℕ) (hu : 0 < u) (h : u ^ 2 + v ^ 2 + w ^ 2 = n) : 0 < a n := by
    rcases le_total v w with hle | hle
    · exact count_witness (x := u) (y := 0) (z := v) (w := w) (k := 0) (m := u)
        (Nat.zero_le _) hle (by simpa using h) (by decide) hu (by simp)
    · exact count_witness (x := u) (y := 0) (z := w) (w := v) (k := 0) (m := u)
        (Nat.zero_le _) hle (by simpa [add_right_comm] using h) (by decide) hu (by simp)
  by_cases hx : 0 < x
  · exact first x y z hx h
  by_cases hy : 0 < y
  · exact first y x z hy (by linear_combination h)
  have hz : 0 < z := by
    by_contra! hz
    simp [show x = 0 by omega, show y = 0 by omega, show z = 0 by omega] at h
    omega
  exact first z x y hz (by linear_combination h)

open OMA.S_oeis_a301304 in
private lemma count_of_repeated {n x y z : ℕ} (hn : 0 < n)
    (h : 2 * x ^ 2 + y ^ 2 + z ^ 2 = n) : 0 < a n := by
  by_cases hx : 0 < x
  · have he : x ^ 2 + 7 * x ^ 2 = 2 ^ 1 * (2 * x) ^ 2 := by ring
    rcases le_total y z with hle | hle
    · exact count_witness (x := x) (y := x) (z := y) (w := z) (le_refl x)
        hle (by rw [← two_mul]; exact h) (by decide) (by omega) he
    · exact count_witness (x := x) (y := x) (z := z) (w := y) (le_refl x)
        hle (by rw [← two_mul, add_right_comm]; exact h) (by decide) (by omega) he
  · exact count_of_three hn (x := 0) (y := y) (z := z) (by simpa [show x = 0 by omega] using h)

end Proof_S_oeis_a301304

open Proof_S_oeis_a301304 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301304.main := by
  intro n hn
  rcases integer_representations n hn with ⟨x, y, z, h⟩ | ⟨x, y, z, h⟩
  · have h' : (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 + (z.natAbs : ℤ) ^ 2 = n := by
      simpa only [natAbs_squares] using h
    exact count_of_three hn (by exact_mod_cast h')
  · have h' : 2 * (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 + (z.natAbs : ℤ) ^ 2 = n := by
      simpa only [natAbs_squares] using h
    exact count_of_repeated hn (by exact_mod_cast h')
