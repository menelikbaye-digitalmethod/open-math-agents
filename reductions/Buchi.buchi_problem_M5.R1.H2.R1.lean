import OMAReductions.R_Buchi_buchi_problem_M5_R1

/-! Reduction of the unbounded Büchi five-square case to arithmetic on three primitive gap drops.
Credit: @avatarneil. The original sign and congruence reduction is due to @rickmanelius. -/

namespace BuchiGap

/-- One step: if `z^2 + a = R^2`, `(z+1)^2 + a = S^2`, `0 ≤ R, S`, `a ≠ 0`, `z ≥ 0`,
then `g = S - R` is odd, `≥ 3`, and `g * (2S - g) = 2z + 1`. -/
lemma step {z a R S : ℤ} (hz : 0 ≤ z) (ha : a ≠ 0) (hR0 : 0 ≤ R) (hS0 : 0 ≤ S)
    (hR : z ^ 2 + a = R ^ 2) (hS : (z + 1) ^ 2 + a = S ^ 2) :
    R < S ∧ 3 ≤ S - R ∧ Odd (S - R) ∧ (S - R) * (S + R) = 2 * z + 1 := by
  have hprod : (S - R) * (S + R) = 2 * z + 1 := by nlinarith
  have hpos : 0 < S - R := by
    by_contra hle
    have : (S - R) * (S + R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hodd : Odd (S - R) := by
    have h2 : Odd ((S - R) * (S + R)) := by rw [hprod]; exact ⟨z, by ring⟩
    exact (Int.odd_mul.mp h2).1
  have hne1 : S - R ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hprod
    have hRz : R = z := by linarith
    subst hRz
    apply ha; nlinarith
  have h3 : 3 ≤ S - R := by
    obtain ⟨k, hk⟩ := hodd
    omega
  exact ⟨by linarith, h3, hodd, hprod⟩

/-- Gap identity for consecutive gaps `g = R - Q`, `h = T - R` around the middle root `R`,
from `g (Q + R) = 2z + 1` and `h (R + T) = 2z + 3`. -/
lemma gap_identity {z Q R T : ℤ} (h1 : (R - Q) * (R + Q) = 2 * z + 1)
    (h2 : (T - R) * (T + R) = 2 * (z + 1) + 1) :
    2 * R * ((R - Q) - (T - R)) = (R - Q) ^ 2 + (T - R) ^ 2 - 2 := by
  nlinarith

/-- A nonnegative root of `b^2 + a` with `a < 0` lies strictly below `b ≥ 0`. -/
lemma below_root {a : ℤ} (ha : a < 0) (b t : ℤ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : b ^ 2 + a = t ^ 2) : t < b := by
  by_contra hc
  replace hc := not_lt.mp hc
  nlinarith

/-- Strict decrease of consecutive gaps from the gap identity. -/
lemma dec_gap (R g h : ℤ) (hR : 0 < R) (hg : 3 ≤ g) (_hh : 3 ≤ h)
    (he : 2 * R * (g - h) = g ^ 2 + h ^ 2 - 2) : h < g := by
  by_contra hc
  replace hc := not_lt.mp hc
  have : 2 * R * (g - h) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-- The full extraction theorem. -/
theorem extract (x : ℕ) (a : ℤ) (ha : a < 0)
    (hsq : ∀ n ∈ Finset.range 5, IsSquare (((x : ℤ) + n) ^ 2 + a)) :
    ∃ r0 r1 r2 r3 r4 p q r s : ℤ,
      -- root equations
      ((x : ℤ) + 0) ^ 2 + a = r0 ^ 2 ∧ ((x : ℤ) + 1) ^ 2 + a = r1 ^ 2 ∧
      ((x : ℤ) + 2) ^ 2 + a = r2 ^ 2 ∧ ((x : ℤ) + 3) ^ 2 + a = r3 ^ 2 ∧
      ((x : ℤ) + 4) ^ 2 + a = r4 ^ 2 ∧
      -- ordering of the roots
      0 ≤ r0 ∧ r0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧
      r0 < (x : ℤ) ∧ r1 < (x : ℤ) + 1 ∧ r2 < (x : ℤ) + 2 ∧ r3 < (x : ℤ) + 3 ∧
      r4 < (x : ℤ) + 4 ∧
      -- gaps
      p = r1 - r0 ∧ q = r2 - r1 ∧ r = r3 - r2 ∧ s = r4 - r3 ∧
      Odd p ∧ Odd q ∧ Odd r ∧ Odd s ∧
      3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 3 ≤ s ∧
      p > q ∧ q > r ∧ r > s ∧
      -- gap products
      p * (r1 + r0) = 2 * x + 1 ∧ q * (r2 + r1) = 2 * x + 3 ∧
      r * (r3 + r2) = 2 * x + 5 ∧ s * (r4 + r3) = 2 * x + 7 ∧
      -- adjacent gap identities
      2 * r1 * (p - q) = p ^ 2 + q ^ 2 - 2 ∧
      2 * r2 * (q - r) = q ^ 2 + r ^ 2 - 2 ∧
      2 * r3 * (r - s) = r ^ 2 + s ^ 2 - 2 := by
  have root : ∀ n : ℕ, n < 5 → ∃ t : ℤ, 0 ≤ t ∧ ((x : ℤ) + n) ^ 2 + a = t ^ 2 := by
    intro n hn
    obtain ⟨t, ht⟩ := hsq n (Finset.mem_range.mpr hn)
    exact ⟨|t|, abs_nonneg t, by rw [ht, sq_abs, sq]⟩
  obtain ⟨r0, h0n, h0⟩ := root 0 (by norm_num)
  obtain ⟨r1, h1n, h1⟩ := root 1 (by norm_num)
  obtain ⟨r2, h2n, h2⟩ := root 2 (by norm_num)
  obtain ⟨r3, h3n, h3⟩ := root 3 (by norm_num)
  obtain ⟨r4, h4n, h4⟩ := root 4 (by norm_num)
  push_cast at h0 h1 h2 h3 h4
  have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have ha0 : a ≠ 0 := ha.ne
  -- roots below their bases
  obtain ⟨l01, g01, o01, m01⟩ := step (z := (x : ℤ)) hx ha0 h0n h1n (by simpa using h0) h1
  obtain ⟨l12, g12, o12, m12⟩ :=
    step (z := (x : ℤ) + 1) (by linarith) ha0 h1n h2n h1 (by rw [← h2]; ring)
  obtain ⟨l23, g23, o23, m23⟩ :=
    step (z := (x : ℤ) + 2) (by linarith) ha0 h2n h3n h2 (by rw [← h3]; ring)
  obtain ⟨l34, g34, o34, m34⟩ :=
    step (z := (x : ℤ) + 3) (by linarith) ha0 h3n h4n h3 (by rw [← h4]; ring)
  have i1 := gap_identity (z := (x : ℤ)) (Q := r0) (R := r1) (T := r2) (by linarith [m01]) (by linarith [m12])
  have i2 := gap_identity (z := (x : ℤ) + 1) (Q := r1) (R := r2) (T := r3) (by linarith [m12]) (by linarith [m23])
  have i3 := gap_identity (z := (x : ℤ) + 2) (Q := r2) (R := r3) (T := r4) (by linarith [m23]) (by linarith [m34])
  refine ⟨r0, r1, r2, r3, r4, r1 - r0, r2 - r1, r3 - r2, r4 - r3,
    by simpa using h0, h1, h2, h3, h4, h0n, l01, l12, l23, l34,
    below_root ha _ _ hx h0n (by simpa using h0), below_root ha _ _ (by linarith) h1n h1,
    below_root ha _ _ (by linarith) h2n h2, below_root ha _ _ (by linarith) h3n h3,
    below_root ha _ _ (by linarith) h4n h4,
    rfl, rfl, rfl, rfl, o01, o12, o23, o34, g01, g12, g23, g34,
    dec_gap r1 _ _ (by linarith) g01 g12 i1, dec_gap r2 _ _ (by linarith) g12 g23 i2,
    dec_gap r3 _ _ (by linarith) g23 g34 i3,
    by linarith [m01], by linarith [m12], by linarith [m23], by linarith [m34],
    i1, i2, i3⟩

/-- The parent `H2`, reduced to refuting the extracted gap data. The conclusion is stated
verbatim as `OMA.R_Buchi_buchi_problem_M5_R1.H2`, so `exact H2_of_noGaps h` closes it. -/
theorem H2_of_noGaps
    (h : ∀ (x : ℕ) (a : ℤ), 10 ^ 6 < x → a < 0 → 100800 ∣ a →
      (∀ n : ℕ, n < 4 → ¬ (2 * x + 2 * n + 1).Prime) →
      ∀ r0 r1 r2 r3 r4 p q r s : ℤ,
      ((x : ℤ) + 0) ^ 2 + a = r0 ^ 2 → ((x : ℤ) + 1) ^ 2 + a = r1 ^ 2 →
      ((x : ℤ) + 2) ^ 2 + a = r2 ^ 2 → ((x : ℤ) + 3) ^ 2 + a = r3 ^ 2 →
      ((x : ℤ) + 4) ^ 2 + a = r4 ^ 2 →
      0 ≤ r0 → p = r1 - r0 → q = r2 - r1 → r = r3 - r2 → s = r4 - r3 →
      Odd p → Odd q → Odd r → Odd s → 3 ≤ s → s < r → r < q → q < p →
      2 * r1 * (p - q) = p ^ 2 + q ^ 2 - 2 →
      2 * r2 * (q - r) = q ^ 2 + r ^ 2 - 2 →
      2 * r3 * (r - s) = r ^ 2 + s ^ 2 - 2 → False) :
    ∀ (x : ℕ) (a : ℤ), 10 ^ 6 < x → a < 0 → 100800 ∣ a →
      (∀ n : ℕ, n < 4 → ¬ (2 * x + 2 * n + 1).Prime) →
      ¬ ∀ n ∈ Finset.range 5, IsSquare (((x : ℤ) + n) ^ 2 + a) := by
  intro x a hx ha hd hc hsq
  obtain ⟨r0, r1, r2, r3, r4, p, q, r, s, e0, e1, e2, e3, e4, n0, -, -, -, -, -, -, -, -, -,
    hp, hq, hr, hs, op, oq, or, os, -, -, -, g4, d1, d2, d3, -, -, -, -, i1, i2, i3⟩ :=
    extract x a ha hsq
  exact h x a hx ha hd hc r0 r1 r2 r3 r4 p q r s e0 e1 e2 e3 e4 n0 hp hq hr hs op oq or os
    g4 d3 d2 d1 i1 i2 i3

end BuchiGap

namespace BuchiPrimitiveDrops

/-- The common root can be eliminated from two neighboring second differences. -/
theorem window {u q a b : ℤ}
    (hl : 2*u*(2*a) = (q+2*a)^2+q^2-2)
    (hr : 2*(u+q)*(2*b) = q^2+(q-2*b)^2-2) :
    (a-b)*(q^2-1-2*a*b) = 6*q*a*b := by
  have : 2*((a-b)*(q^2-1-2*a*b)) = 2*(6*q*a*b) := by
    linear_combination b*hl-a*hr
  omega

theorem drops_decrease {q a b : ℤ} (ha : 0<a) (hb : 0<b) (hq : 2*b<q)
    (h : (a-b)*(q^2-1-2*a*b) = 6*q*a*b) : b<a := by
  by_contra! e
  have hq' : 2*b+1 ≤ q := by omega
  have hs := mul_self_le_mul_self (by omega : 0 ≤ 2*b+1) hq'
  have hpos : 0 ≤ q^2-1-2*a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr e) hb.le]
  have hnon := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) hpos
  rw [h] at hnon
  have hqpos : 0<q := by omega
  have : 0<6*q*a*b := mul_pos (mul_pos (mul_pos (by decide) hqpos) ha) hb
  omega



theorem reconstruction {q a b c g : ℤ} (hg : g≠0) (hb : b≠0)
    (h₁ : (a-b)*(q^2-1-2*g^2*a*b) = 6*q*g*a*b)
    (h₂ : (b-c)*((q-2*g*b)^2-1-2*g^2*b*c) = 6*(q-2*g*b)*g*b*c) :
    ((4*c-b)*a-b*(2*b+c))*q = g*((a-b)*((b-c)*a+(2*b+c)*(b+c))) := by
  have he : 2*g*b*(((4*c-b)*a-b*(2*b+c))*q-g*((a-b)*((b-c)*a+(2*b+c)*(b+c)))) = 0 := by
    linear_combination (b-c)*h₁-(a-b)*h₂
  have hz := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by decide) hg) hb)
  exact sub_eq_zero.mp hz

/-- A divisor of both the numerator and the denominator is bounded in terms
of the final two normalized drops, independently of the first. -/
theorem common_dvd_resultant {h a b c : ℤ}
    (hd : h ∣ ((4*c-b)*a-b*(2*b+c))) (hn : h ∣ ((a-b)*((b-c)*a+(2*b+c)*(b+c)))) : h ∣ (6*b*c*(b-c)*(b+2*c)*(2*b+c)) := by
  let k := 4*c-b
  let l := b*(2*b+c)
  let e := (b-c)*l+k*(2*b+c)*(b+c)
  have hid : (6*b*c*(b-c)*(b+2*c)*(2*b+c)) = k^2 * ((a-b)*((b-c)*a+(2*b+c)*(b+c))) -
      ((4*c-b)*a-b*(2*b+c)) * ((b-c)*(((4*c-b)*a-b*(2*b+c))+l-k*b)+e) := by
    dsimp [k,l,e]; ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_left hd _)


theorem quartic_eq {a b c q g h : ℤ} (hab : b<a)
    (hd : ((4*c-b)*a-b*(2*b+c)) = g*h) (hn : ((a-b)*((b-c)*a+(2*b+c)*(b+c))) = q*h)
    (hw : (a-b)*(q^2-1-2*g^2*a*b) = 6*q*g*a*b) :
    (((a-b)*((b-c)*a+(2*b+c)*(b+c))) ^ 2 - 2*a*b*((4*c-b)*a-b*(2*b+c)) ^ 2 - 6*a*b*((b-c)*a+(2*b+c)*(b+c))*((4*c-b)*a-b*(2*b+c))) = h^2 := by
  apply mul_left_cancel₀ (show a-b ≠ 0 by omega)
  rw [hn,hd]
  change (a-b)*((b-c)*a+(2*b+c)*(b+c)) = q*h at hn
  linear_combination h^2*hw - 6*a*b*(g*h)*hn


end BuchiPrimitiveDrops

namespace BuchiPrimitiveDrops

/-- The first of two adjacent drops is at most nine times the second. -/
theorem ratio_bound {q a b : ℤ} (ha : 0<a) (hb : 0<b) (hq : a<q) (hab : b<a)
    (hw : (a-b)*(q^2-1-2*a*b)=6*q*a*b) : a ≤ 9*b := by
  have hp : 0<q*a := mul_pos (by omega) ha
  have h₀ : q*a ≤ q^2-1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show a+1 ≤ q by omega) (show 0 ≤ q by omega)]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hab.le)
  have h₂ := mul_le_mul_of_nonneg_right (show a-b ≤ q by omega) (mul_nonneg (by omega : 0 ≤ 2*a) hb.le)
  have h₃ : (a-b)*(q*a) ≤ 8*b*(q*a) := by nlinarith only [h₁,h₂,hw]
  have h₄ := le_of_mul_le_mul_right h₃ hp
  omega

/-- All scale information can be separated from the shape of the drops. -/
theorem shape_data {u q a b c g : ℤ} (hg : 0<g) (ha : b<a) (hb : c<b)
    (hc : 0<c) (hq : 0<q)
    (he : 2*u*(2*(g*a)) = (q+2*(g*a))^2 + q^2 - 2)
    (hw : (a-b)*(q^2-1-2*g^2*a*b) = 6*q*g*a*b)
    (hw' : (b-c)*((q-2*g*b)^2-1-2*g^2*b*c) = 6*(q-2*g*b)*g*b*c) :
    ∃ h : ℤ, 0<h ∧ ((4*c-b)*a-b*(2*b+c)) = g*h ∧ ((a-b)*((b-c)*a+(2*b+c)*(b+c))) = q*h ∧
      h ∣ (6*b*c*(b-c)*(b+2*c)*(2*b+c)) ∧ (((a-b)*((b-c)*a+(2*b+c)*(b+c))) ^ 2 - 2*a*b*((4*c-b)*a-b*(2*b+c)) ^ 2 - 6*a*b*((b-c)*a+(2*b+c)*(b+c))*((4*c-b)*a-b*(2*b+c))) = h^2 ∧ b<4*c ∧
      (Int.gcd (((4*c-b)*a-b*(2*b+c))) (((a-b)*((b-c)*a+(2*b+c)*(b+c)))) : ℤ) = h := by
  have hB : 0<b := by omega
  have hA : 0<a := by omega
  have hn : 0<((a-b)*((b-c)*a+(2*b+c)*(b+c))) := by
    have : 0 < (b-c)*a + (2*b+c)*(b+c) := add_pos (mul_pos (by omega) hA)
      (mul_pos (by omega) (by omega))
    exact mul_pos (by omega) this
  have hrec := reconstruction hg.ne' hB.ne' hw hw'
  have hd : 0<((4*c-b)*a-b*(2*b+c)) :=
    pos_of_mul_pos_left (hrec.symm ▸ mul_pos hg hn) hq.le
  have hbez : q*q + g*(2*a*q+2*g*a^2-2*u*a) = 1 := by
    have : 2*(q*q + g*(2*a*q+2*g*a^2-2*u*a)) = 2 := by linear_combination -he
    omega
  have hcop : IsCoprime q g := ⟨q,2*a*q+2*g*a^2-2*u*a, by linarith only [hbez, mul_comm g (2*a*q+2*g*a^2-2*u*a)]⟩
  have dvdD : g ∣ ((4*c-b)*a-b*(2*b+c)) := hcop.symm.dvd_of_dvd_mul_right ⟨((a-b)*((b-c)*a+(2*b+c)*(b+c))),hrec⟩
  obtain ⟨h, hh⟩ := dvdD
  have hpos : 0<h := pos_of_mul_pos_right (hh ▸ hd) hg.le
  have hN : ((a-b)*((b-c)*a+(2*b+c)*(b+c)))=q*h := by
    apply mul_left_cancel₀ hg.ne'
    rw [← hrec,hh]; ring
  have hbc : b<4*c := by
    by_contra! e
    have non := mul_nonpos_of_nonpos_of_nonneg (show 4*c-b ≤ 0 by omega) hA.le
    have neg := mul_pos hB (show 0<2*b+c by omega)
    linarith
  refine ⟨h,hpos,hh,hN,common_dvd_resultant ⟨g,hh.trans (mul_comm _ _)⟩
    ⟨q,hN.trans (mul_comm _ _)⟩,quartic_eq ha hh hN hw,hbc,?_⟩
  rw [hh,hN,Int.gcd_mul_right,Int.isCoprime_iff_gcd_eq_one.mp hcop.symm,one_mul,Int.natCast_natAbs,abs_of_pos hpos]

end BuchiPrimitiveDrops

namespace BuchiPrimitiveDrops

/-- A counterexample gives a normalized triple (a,b,c), its common scale g,
and its middle gap q. The normalization makes this a bounded search for each c. -/
theorem from_gaps {u p q r s : ℤ} (hu : p ≤ u)
    (hs : 3 ≤ s) (hsr : s<r) (hrq : r<q) (hqp : q<p)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (i1 : 2*u*(p-q) = p^2+q^2-2)
    (i2 : 2*(u+q)*(q-r) = q^2+r^2-2)
    (i3 : 2*(u+q+r)*(r-s) = r^2+s^2-2) :
    ∃ a b c g h : ℤ, 0<g ∧ 0<h ∧ 0<c ∧ c<b ∧ b<a ∧ a≤9*b ∧ b<4*c ∧
      Int.gcd a (Int.gcd b c) = 1 ∧ ((4*c-b)*a-b*(2*b+c))=g*h ∧ ((a-b)*((b-c)*a+(2*b+c)*(b+c)))=q*h ∧
      h ∣ (6*b*c*(b-c)*(b+2*c)*(2*b+c)) ∧ (((a-b)*((b-c)*a+(2*b+c)*(b+c))) ^ 2 - 2*a*b*((4*c-b)*a-b*(2*b+c)) ^ 2 - 6*a*b*((b-c)*a+(2*b+c)*(b+c))*((4*c-b)*a-b*(2*b+c)))=h^2 ∧
      (Int.gcd (((4*c-b)*a-b*(2*b+c))) (((a-b)*((b-c)*a+(2*b+c)*(b+c)))):ℤ)=h ∧
      p=q+2*g*a ∧ r=q-2*g*b ∧ s=q-2*g*(b+c) ∧
      2*g*a*u=q^2+2*g*a*q+2*g^2*a^2-1 := by
  obtain ⟨kp,ep⟩ := op
  obtain ⟨kq,eq'⟩ := oq
  obtain ⟨kr,er⟩ := or'
  obtain ⟨ks,es⟩ := os
  let A := kp-kq
  let B := kq-kr
  let C := kr-ks
  have eP : p=q+2*A := by dsimp [A]; omega
  have eR : r=q-2*B := by dsimp [B]; omega
  have eS : s=r-2*C := by dsimp [C]; omega
  have hA : 0<A := by omega
  have hB : 0<B := by omega
  have hC : 0<C := by omega
  have he₁ : 2*u*(2*A)=(q+2*A)^2+q^2-2 := by rw [← eP, show 2*A=p-q by omega]; exact i1
  have he₂ : 2*(u+q)*(2*B)=q^2+(q-2*B)^2-2 := by rw [← eR, show 2*B = q-r by omega]; exact i2
  have w := window he₁ he₂
  have w' : (B-C)*(r^2-1-2*B*C)=6*r*B*C := by
    apply window (u := u+q)
    · rw [show r+2*B=q by omega, show 2*B=q-r by omega]; exact i2
    · rw [← eS,show 2*C=r-s by omega]; exact i3
  have hab := drops_decrease hA hB (by omega : 2*B<q) w
  have hbc := drops_decrease hB hC (by omega : 2*C<r) w'
  have hsq : 2*A^2 ≤ q^2-1 := by nlinarith only [he₁, mul_nonneg (show 0 ≤ u-(q+2*A) by omega) hA.le]
  have hAq : A<q := by
    by_contra! ee
    nlinarith [mul_self_le_mul_self (by omega : 0≤q) ee, sq_nonneg A]
  have hratio := ratio_bound hA hB hAq hab w
  obtain ⟨g,hgG⟩ : ∃ g : ℤ, g = (Int.gcd A (Int.gcd B C):ℤ) := ⟨_,rfl⟩
  have hg : 0<g := by rw [hgG]; exact_mod_cast Int.gcd_pos_of_ne_zero_left (Int.gcd B C) hA.ne'
  have dg : g ∣ (Int.gcd B C:ℤ) := by rw [hgG]; exact Int.gcd_dvd_right _ _
  obtain ⟨a,ea⟩ := (show g ∣ A by rw [hgG]; exact Int.gcd_dvd_left _ _)
  obtain ⟨b,eb⟩ := dg.trans (Int.gcd_dvd_left B C)
  obtain ⟨c,ec⟩ := dg.trans (Int.gcd_dvd_right B C)
  have w₁ : (a-b)*(q^2-1-2*g^2*a*b) = 6*q*g*a*b := by
    apply mul_left_cancel₀ hg.ne'
    rw [ea,eb] at w
    linear_combination w
  have w₂ : (b-c)*((q-2*g*b)^2-1-2*g^2*b*c) = 6*(q-2*g*b)*g*b*c := by
    apply mul_left_cancel₀ hg.ne'
    rw [eR,eb,ec] at w'
    linear_combination w'
  have hba' : b<a := by apply lt_of_mul_lt_mul_left (a := g) _ hg.le; simpa [←ea,←eb] using hab
  have hcb' : c<b := by apply lt_of_mul_lt_mul_left (a := g) _ hg.le; simpa [←eb,←ec] using hbc
  have hc' : 0<c := pos_of_mul_pos_right (ec ▸ hC) hg.le
  have hb' : 0<b := by omega
  have ha' : 0<a := by omega
  have har : a≤9*b := by
    apply le_of_mul_le_mul_left (a := g) _ hg
    rw [←ea, show g*(9*b)=9*(g*b) by ring, ←eb]
    exact hratio
  obtain ⟨h,hh,hd,hn,hdiv,hquart,hcap,hgcd⟩ :=
    shape_data hg hba' hcb' hc' (by omega : 0<q) (ea ▸ he₁) w₁ w₂
  have hprim : Int.gcd a (Int.gcd b c) = 1 := by
    have hgg := hgG
    rw [ea,eb,ec,Int.gcd_mul_left, Nat.cast_mul, Int.natCast_natAbs,abs_of_pos hg,
      Int.gcd_mul_left, Nat.cast_mul, Int.natCast_natAbs,abs_of_pos hg] at hgg
    have : g * (Int.gcd a (Int.gcd b c):ℤ) = g*1 := by simpa using hgg.symm
    exact_mod_cast mul_left_cancel₀ hg.ne' this
  refine ⟨a,b,c,g,h,hg,hh,hc',hcb',hba',har,hcap,hprim,hd,hn,hdiv,hquart,hgcd,?_,?_,?_,?_⟩
  · rw [eP,ea]; ring
  · rw [eR,eb]; ring
  · rw [eS,eR,eb,ec]; ring
  · rw [ea] at he₁
    nlinarith only [he₁]

end BuchiPrimitiveDrops




namespace OMA.R_Buchi_buchi_problem_M5_R1_H2_R1

/-- Bound the smallest root by the fourth difference of the square-root function. -/
def H1 : Prop := ∀ x D y0 y1 y2 y3 y4 : ℤ, 0<x → 0<D →
  0≤y0 → 0≤y1 → 0≤y2 → 0≤y3 → 0≤y4 →
  y0^2=x^2-D → y1^2=(x+1)^2-D → y2^2=(x+2)^2-D →
  y3^2=(x+3)^2-D → y4^2=(x+4)^2-D → y0^7≤15*(x+4)^4

/-- The final gap is bounded here, while the base of the sequence is unrestricted. -/
def H2 : Prop := ∀ y0 y1 y2 y3 y4 : ℤ, 0≤y0 → 0≤y1 → 0≤y2 →
  y2^2-2*y1^2+y0^2=2 → y3^2-2*y2^2+y1^2=2 → y4^2-2*y3^2+y2^2=2 →
  3≤y4-y3 → y4-y3≤1023 → y4-y3<y3-y2 → False

/-- A finite check on the smallest normalized half-drop. -/
def H3 : Prop := ∀ a b c : ℤ, 0<c → c≤6 → c<b → b<a → a≤9*b → b<4*c →
  let d := (4*c-b)*a-b*(2*b+c)
  let t := (b-c)*a+(2*b+c)*(b+c)
  let n := (a-b)*t
  0<d → n^2-2*a*b*d^2-6*a*b*t*d ≠ (Int.gcd d n : ℤ)^2

/-- The remaining candidates are indexed by three primitive drops. For fixed
c, the intervals for b and a are finite. The gcd and the two linear equations
determine the scale g and middle gap q. The next two equations determine the
root u and base x. -/
def H4 : Prop := ∀ a b c : ℤ, 6<c → c<b → b<a → a≤9*b → b<4*c →
  Int.gcd a (Int.gcd b c) = 1 →
  let d := (4*c-b)*a-b*(2*b+c)
  let t := (b-c)*a+(2*b+c)*(b+c)
  let n := (a-b)*t
  let h : ℤ := Int.gcd d n
  0<d → h ∣ 6*b*c*(b-c)*(b+2*c)*(2*b+c) →
  n^2-2*a*b*d^2-6*a*b*t*d=h^2 →
  ∀ g q u x : ℤ, 0<g → d=g*h → n=q*h → Odd q →
  let p := q+2*g*a
  let s := q-2*g*(b+c)
  1023<s → 2*g*a*u=q^2+2*g*a*q+2*g^2*a^2-1 →
  2*x+1=p*(2*u-p) → 10^6<x → 0≤u-p → (u-p)^7≤15*(x+4)^4 →
  (100800 : ℤ) ∣ (u-p)^2-x^2 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Buchi_buchi_problem_M5_R1.H2 := by
  intro hderiv htail hsmall hrest
  apply BuchiGap.H2_of_noGaps
  intro x off hx hoff hmod _ y0 y1 y2 y3 y4 p q r s e0 e1 e2 e3 e4 hy0 ep eq' er es op oq or' os hs hsr hrq hqp i1 i2 i3
  have hbase : (10:ℤ)^6 < (x:ℤ) := by exact_mod_cast hx
  have hy1 : 0≤y1 := by omega
  have hy2 : 0≤y2 := by omega
  have hy3 : 0≤y3 := by omega
  have hy4 : 0≤y4 := by omega
  have hbound := hderiv (x:ℤ) (-off) y0 y1 y2 y3 y4 (by omega) (by omega)
    hy0 hy1 hy2 hy3 hy4 (by nlinarith only [e0]) (by nlinarith only [e1])
    (by nlinarith only [e2]) (by nlinarith only [e3]) (by nlinarith only [e4])
  by_cases hcut : s≤1023
  · exact htail y0 y1 y2 y3 y4 hy0 hy1 hy2 (by nlinarith only [e0,e1,e2])
      (by nlinarith only [e1,e2,e3]) (by nlinarith only [e2,e3,e4]) (by omega) (by omega) (by omega)
  obtain ⟨a,b,c,g,h,hg,hh,hc,hcb,hba,har,hbr,hprim,hd,hn,hDiv,hquart,hgcd,hp',_,hs',hu⟩ :=
    BuchiPrimitiveDrops.from_gaps (u:=y1) (by omega : p≤y1) hs hsr hrq hqp op oq or' os i1
      (by rwa [show y1+q=y2 by omega]) (by rwa [show y1+q+r=y3 by omega])
  have hdpos : 0 < ((4*c-b)*a-b*(2*b+c)) := by rw [hd]; exact mul_pos hg hh
  by_cases hsc : c≤6
  · exact hsmall a b c hc hsc hcb hba har hbr hdpos (by rw [hgcd]; exact hquart)
  dsimp only [H4] at hrest
  have hhrest := hrest a b c (by omega) hcb hba har hbr hprim hdpos
  rw [hgcd] at hhrest
  apply hhrest hDiv hquart g q y1 (x:ℤ) hg hd hn oq
  · omega
  · exact hu
  · rw [← hp', ep]; nlinarith only [e0,e1]
  · exact hbase
  · omega
  · rwa [← hp', show y1-p=y0 by omega]
  · rw [← hp',show y1-p=y0 by omega,show y0^2-(x:ℤ)^2=off by nlinarith only [e0]]
    exact hmod

end OMA.R_Buchi_buchi_problem_M5_R1_H2_R1
