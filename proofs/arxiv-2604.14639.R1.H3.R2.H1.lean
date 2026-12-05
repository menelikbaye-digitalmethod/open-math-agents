import OMAReductions.R_arxiv_2604_14639_R1_H3_R2
import Mathlib

/-!
# The base inequality of arxiv-2604.14639.R1.H3.R2 (step H1), for every l, a, m

With t i = C(m,i) a^i, N r = sum over i <= r of (t i)^l, c = (a*m+a+2)/(2*a+1), r = c+1 and
g = (1+a)(r+1)/(r+2), the claim is N r * (g^l - 1) > (t (r+1))^l.

Main regime. Put sig j = t j / t (j+1) = (j+1)/(a(m-j)) and eta j = sig j^l / (1 - sig j^l).
* `eta_convex`: j -> eta j is midpoint convex while sig < 1 (sig is a convex Moebius function
  of j, x -> x^l is convex, w -> w/(1-w) is convex and increasing).
* `inv_bound`: by induction on r, t(r+1)^l * eta r <= N r * (1 + eta (r+1) - eta r).
* `cf_of_Ck`, `base_frac_k`: with X = t(r+1)/t r and Y = t(r+2)/t(r+1), if 1 < Y < X < g and
  X - Y < (Y^k - 1)(g - X), then the claim holds for every l >= k.
* `c1_regime`, `c1_regime_small`: the case k = 1 is a polynomial inequality, proved for
  (a = 1, m >= 66), (a >= 2, m >= 17) and (a >= 9, 5 <= m <= 16).

Small cases. m <= 3 is `base_triv` and m = 4 is `base_four`. The remaining 145 pairs
(a = 1, 5 <= m <= 65) and (2 <= a <= 8, 5 <= m <= 16) are the generated lemmas `res_a_m`:
either the same criterion with k <= 5, or `base_Bk` (t(r+1)^k + t r^k <= (g t r)^k with k <= 2),
and the finitely many exponents l < k by direct evaluation.

No case is cited from the literature: a = l = 1 (Glasby-Paseman) is covered by the same proof.
-/

namespace OMA.GP2

noncomputable def T (m l a i : ℕ) : ℝ := ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l

noncomputable def N (m l a r : ℕ) : ℝ := ∑ i ∈ Finset.range (r + 1), T m l a i

noncomputable def sig (a m j : ℕ) : ℝ := ((j : ℝ) + 1) / ((a : ℝ) * ((m : ℝ) - j))

noncomputable def eta (a m l j : ℕ) : ℝ := sig a m j ^ l / (1 - sig a m j ^ l)

theorem sig_pos (a m j : ℕ) (ha : 0 < a) (hj : j < m) : 0 < sig a m j := by
  unfold sig
  have h1 : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (j : ℝ) < m := by exact_mod_cast hj
  exact div_pos (by positivity) (mul_pos h1 (by linarith))

theorem sig_lt_succ (a m j : ℕ) (ha : 0 < a) (hj : j + 1 < m) :
    sig a m j < sig a m (j + 1) := by
  unfold sig
  have h1 : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (j : ℝ) + 1 < m := by exact_mod_cast hj
  push_cast
  rw [div_lt_div_iff₀ (mul_pos h1 (by linarith)) (mul_pos h1 (by linarith))]
  nlinarith [mul_pos h1 (by linarith : (0 : ℝ) < m)]

theorem sig_mid (a m j : ℕ) (ha : 0 < a) (hj : j + 2 < m) :
    2 * sig a m (j + 1) ≤ sig a m j + sig a m (j + 2) := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (j : ℝ) + 2 < m := by exact_mod_cast hj
  have d0 : (0 : ℝ) < (m : ℝ) - j := by linarith
  have d1 : (0 : ℝ) < (m : ℝ) - (j + 1) := by linarith
  have d2 : (0 : ℝ) < (m : ℝ) - (j + 2) := by linarith
  have key : sig a m j + sig a m (j + 2) - 2 * sig a m (j + 1) =
      (2 * (m : ℝ) + 2) / (a * ((m : ℝ) - j) * ((m : ℝ) - (j + 1)) * ((m : ℝ) - (j + 2))) := by
    unfold sig
    push_cast
    field_simp
    ring
  have hpos : 0 ≤ (2 * (m : ℝ) + 2) /
      (a * ((m : ℝ) - j) * ((m : ℝ) - (j + 1)) * ((m : ℝ) - (j + 2))) := by
    apply div_nonneg (by positivity)
    exact (mul_pos (mul_pos (mul_pos h1 d0) d1) d2).le
  linarith

theorem psi_mid (w0 w1 w2 : ℝ) (h0 : w0 < 1) (h2 : w2 < 1) (h : w1 ≤ (w0 + w2) / 2) :
    2 * (w1 / (1 - w1)) ≤ w0 / (1 - w0) + w2 / (1 - w2) := by
  have hp : 0 < 1 - w0 := by linarith
  have hq : 0 < 1 - w2 := by linarith
  have ht : 0 < 1 - w1 := by linarith
  have e : ∀ w : ℝ, 0 < 1 - w → w / (1 - w) = 1 / (1 - w) - 1 := by
    intro w hw
    field_simp
    ring
  rw [e w0 hp, e w1 ht, e w2 hq]
  have k1 : 1 / (1 - w1) ≤ 2 / ((1 - w0) + (1 - w2)) := by
    rw [div_le_div_iff₀ ht (by linarith)]
    linarith
  have k2 : 4 / ((1 - w0) + (1 - w2)) ≤ 1 / (1 - w0) + 1 / (1 - w2) := by
    rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ (by linarith) (mul_pos hp hq)]
    nlinarith [sq_nonneg ((1 - w0) - (1 - w2))]
  have k3 : 2 / ((1 - w0) + (1 - w2)) * 2 = 4 / ((1 - w0) + (1 - w2)) := by ring
  linarith

theorem eta_convex (a m l j : ℕ) (hl : 0 < l) (ha : 0 < a) (hj : j + 2 < m)
    (hs : sig a m (j + 2) < 1) :
    2 * eta a m l (j + 1) ≤ eta a m l j + eta a m l (j + 2) := by
  have p0 := sig_pos a m j ha (by omega)
  have p1 := sig_pos a m (j + 1) ha (by omega)
  have p2 := sig_pos a m (j + 2) ha (by omega)
  have l01 := sig_lt_succ a m j ha (by omega)
  have l12 := sig_lt_succ a m (j + 1) ha (by omega)
  have hmid := sig_mid a m j ha hj
  have hl0 : l ≠ 0 := by omega
  unfold eta
  apply psi_mid
  · exact pow_lt_one₀ p0.le (by linarith) hl0
  · exact pow_lt_one₀ p2.le hs hl0
  · have h := (convexOn_pow l).2 (Set.mem_Ici.2 p0.le) (Set.mem_Ici.2 p2.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    have h' : sig a m (j + 1) ^ l ≤ (1 / 2 * sig a m j + 1 / 2 * sig a m (j + 2)) ^ l :=
      pow_le_pow_left₀ p1.le (by linarith) l
    linarith

theorem T_step (a m l j : ℕ) (ha : 0 < a) (hj : j < m) :
    T m l a (j + 1) * sig a m j ^ l = T m l a j := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (j : ℝ) < m := by exact_mod_cast hj
  have hc : ((m.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (m.choose j : ℝ) * ((m : ℝ) - j) := by
    have := Nat.choose_succ_right_eq m j
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast this
  unfold T sig
  rw [← mul_pow]
  congr 1
  rw [mul_div_assoc', div_eq_iff (mul_pos h1 (by linarith)).ne']
  linear_combination (a : ℝ) ^ (j + 1) * hc

theorem T_pos (a m l j : ℕ) (ha : 0 < a) (hj : j ≤ m) : 0 < T m l a j := by
  unfold T
  have h1 : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (0 : ℝ) < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  positivity

theorem N_pos (a m l r : ℕ) (ha : 0 < a) : 0 < N m l a r := by
  unfold N
  have h1 : (0 : ℝ) < a := by exact_mod_cast ha
  have hnn : ∀ i ∈ Finset.range (r + 1), 0 ≤ T m l a i := by
    intro i _; unfold T; positivity
  have h0 : T m l a 0 ≤ ∑ i ∈ Finset.range (r + 1), T m l a i :=
    Finset.single_le_sum hnn (by simp)
  have : T m l a 0 = 1 := by simp [T]
  linarith

theorem T_eta (a m l j : ℕ) (hl : 0 < l) (ha : 0 < a) (hj : j < m) (hs : sig a m j < 1) :
    T m l a (j + 1) * eta a m l j = T m l a j * (1 + eta a m l j) := by
  have p := sig_pos a m j ha hj
  have hu : sig a m j ^ l < 1 := pow_lt_one₀ p.le hs (by omega)
  have hstep := T_step a m l j ha hj
  unfold eta
  have hne : (1 : ℝ) - sig a m j ^ l ≠ 0 := by linarith
  have e1 : 1 + sig a m j ^ l / (1 - sig a m j ^ l) = 1 / (1 - sig a m j ^ l) := by
    field_simp
    ring
  rw [e1, ← mul_div_assoc, hstep]
  ring

theorem eta_mono (a m l j : ℕ) (hl : 0 < l) (ha : 0 < a) (hj : j + 1 < m)
    (hs : sig a m (j + 1) < 1) : eta a m l j ≤ eta a m l (j + 1) := by
  have p0 := sig_pos a m j ha (by omega)
  have l01 := sig_lt_succ a m j ha hj
  have hl0 : l ≠ 0 := by omega
  have hu : sig a m j ^ l ≤ sig a m (j + 1) ^ l := pow_le_pow_left₀ p0.le l01.le l
  have hv : sig a m (j + 1) ^ l < 1 := pow_lt_one₀ (by linarith) hs hl0
  have hu0 : 0 ≤ sig a m j ^ l := by positivity
  unfold eta
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem inv_bound (a m l : ℕ) (hl : 0 < l) (ha : 0 < a) :
    ∀ r : ℕ, r + 1 < m → sig a m (r + 1) < 1 →
      T m l a (r + 1) * eta a m l r ≤ N m l a r * (1 + eta a m l (r + 1) - eta a m l r) := by
  intro r
  induction r with
  | zero =>
    intro hm hs
    have p0 := sig_pos a m 0 ha (by omega)
    have l01 := sig_lt_succ a m 0 ha hm
    have hs0 : sig a m 0 < 1 := by linarith
    rw [T_eta a m l 0 hl ha (by omega) hs0]
    have hN : N m l a 0 = 1 := by simp [N, T]
    have hT : T m l a 0 = 1 := by simp [T]
    rw [hN, hT]
    have hl0 : l ≠ 0 := by omega
    have h2 : 2 * sig a m 0 ≤ sig a m (0 + 1) := by
      have h1 : (0 : ℝ) < a := by exact_mod_cast ha
      have hm' : (1 : ℝ) < m := by exact_mod_cast hm
      unfold sig
      push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos h1 (by linarith)) (mul_pos h1 (by linarith))]
      nlinarith
    have hu0 : 0 ≤ sig a m 0 ^ l := by positivity
    have hv : sig a m (0 + 1) ^ l < 1 := pow_lt_one₀ (by linarith) hs hl0
    have huv : 2 * sig a m 0 ^ l ≤ sig a m (0 + 1) ^ l := by
      have a1 : (2 * sig a m 0) ^ l ≤ sig a m (0 + 1) ^ l := pow_le_pow_left₀ (by linarith) h2 l
      have a2 : (2 : ℝ) ≤ 2 ^ l := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_pow] at a1
      nlinarith
    have hu1 : sig a m 0 ^ l < 1 := by linarith
    have key : 2 * eta a m l 0 ≤ eta a m l (0 + 1) := by
      unfold eta
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ sig a m (0 + 1) ^ l)]
    linarith
  | succ r ih =>
    intro hm hs
    have l12 := sig_lt_succ a m (r + 1) ha hm
    have hs1 : sig a m (r + 1) < 1 := by linarith
    have ih' := ih (by omega) hs1
    have hconv := eta_convex a m l r hl ha hm hs
    have hmono := eta_mono a m l r hl ha (by omega) hs1
    rw [T_eta a m l (r + 1) hl ha (by omega) hs1]
    have hN : N m l a (r + 1) = N m l a r + T m l a (r + 1) := by
      unfold N
      rw [Finset.sum_range_succ]
    have hNp := N_pos a m l (r + 1) ha
    have hTp := T_pos a m l (r + 1) ha (by omega)
    have e1 : N m l a (r + 1) * (1 + eta a m l (r + 1) - eta a m l r) ≤
        N m l a (r + 1) * (1 + eta a m l (r + 1 + 1) - eta a m l (r + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hNp.le
    have e2 : N m l a (r + 1) * (1 + eta a m l (r + 1) - eta a m l r) =
        N m l a r * (1 + eta a m l (r + 1) - eta a m l r) +
          T m l a (r + 1) * (1 + eta a m l (r + 1) - eta a m l r) := by
      rw [hN]; ring
    nlinarith

theorem geom_le (x y x' y' : ℝ) (l : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x') (hyy : y ≤ y') :
    ∑ i ∈ Finset.range l, x ^ i * y ^ (l - 1 - i) ≤ ∑ i ∈ Finset.range l, x' ^ i * y' ^ (l - 1 - i) := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (pow_le_pow_left₀ hx hxx i) (pow_le_pow_left₀ hy hyy _) (pow_nonneg hy _)
    (pow_nonneg (hx.trans hxx) _)

theorem pow_sub_eq (x y : ℝ) (l : ℕ) :
    x ^ l - y ^ l = (∑ i ∈ Finset.range l, x ^ i * y ^ (l - 1 - i)) * (x - y) :=
  ((Commute.all x y).geom_sum₂_mul l).symm

theorem cf_key (g X Y : ℝ) (l : ℕ) (hl : 0 < l) (hY : 1 < Y) (hXY : Y < X) (hgX : X < g)
    (h : X - Y < (Y - 1) * (g - X)) :
    X ^ l - Y ^ l < (Y ^ l - 1) * (g ^ l - X ^ l) := by
  have hX0 : 0 < X := by linarith
  have hS : 0 < ∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i) := by
    apply Finset.sum_pos
    · intro i _; positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  have h1 : X ^ l - Y ^ l ≤ (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (X - Y) := by
    rw [pow_sub_eq]
    exact mul_le_mul_of_nonneg_right
      (geom_le X Y X X l hX0.le (by linarith) le_rfl hXY.le) (by linarith)
  have h2 : (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X) ≤ g ^ l - X ^ l := by
    rw [pow_sub_eq]
    exact mul_le_mul_of_nonneg_right
      (geom_le X X g X l hX0.le hX0.le hgX.le le_rfl) (by linarith)
  have h3 : Y - 1 ≤ Y ^ l - 1 := by
    have := le_self_pow₀ hY.le (show l ≠ 0 by omega)
    linarith
  have h4 : (Y - 1) * (g ^ l - X ^ l) ≤ (Y ^ l - 1) * (g ^ l - X ^ l) :=
    mul_le_mul_of_nonneg_right h3 (by nlinarith)
  have h5 : (Y - 1) * ((∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X)) ≤
      (Y - 1) * (g ^ l - X ^ l) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

theorem cf_of_C1 (g X Y : ℝ) (l : ℕ) (hl : 0 < l) (hY : 1 < Y) (hXY : Y < X) (hgX : X < g)
    (h : X - Y < (Y - 1) * (g - X)) :
    1 - (1 / X) ^ l < (g / X) ^ l * (1 - (1 / Y) ^ l) := by
  have key := cf_key g X Y l hl hY hXY hgX h
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hA : 0 < X ^ l := by positivity
  have hB : 0 < Y ^ l := by positivity
  have e : (g / X) ^ l * (1 - (1 / Y) ^ l) - (1 - (1 / X) ^ l) =
      ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) := by
    rw [div_pow, div_pow, div_pow, one_pow]
    field_simp
    ring
  have hpos : 0 < ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) :=
    div_pos (by linarith) (mul_pos hA hB)
  linarith

theorem base_of_inv (a m l r : ℕ) (g : ℝ) (hl : 0 < l) (ha : 0 < a) (hr : r + 1 < m)
    (hs : sig a m (r + 1) < 1)
    (hinv : T m l a (r + 1) * eta a m l r ≤ N m l a r * (1 + eta a m l (r + 1) - eta a m l r))
    (hcf : 1 - sig a m r ^ l < (g * sig a m r) ^ l * (1 - sig a m (r + 1) ^ l)) :
    T m l a (r + 1) < N m l a r * (g ^ l - 1) := by
  have p0 := sig_pos a m r ha (by omega)
  have l01 := sig_lt_succ a m r ha hr
  have hl0 : l ≠ 0 := by omega
  have hu0 : 0 < sig a m r ^ l := by positivity
  have hu1 : sig a m r ^ l < 1 := pow_lt_one₀ p0.le (by linarith) hl0
  have hv1 : sig a m (r + 1) ^ l < 1 := pow_lt_one₀ (by linarith) hs hl0
  have hmono := eta_mono a m l r hl ha hr hs
  have hNp := N_pos a m l r ha
  have hTp := T_pos a m l (r + 1) ha (by omega)
  have he0 : 0 < eta a m l r := by
    unfold eta
    exact div_pos hu0 (by linarith)
  -- 1 + eta (r+1) < g^l * eta r
  have hlt : 1 + eta a m l (r + 1) < g ^ l * eta a m l r := by
    have e1 : 1 + eta a m l (r + 1) = 1 / (1 - sig a m (r + 1) ^ l) := by
      unfold eta
      have hne : (1 : ℝ) - sig a m (r + 1) ^ l ≠ 0 := by linarith
      field_simp
      ring
    have e2 : g ^ l * eta a m l r = (g * sig a m r) ^ l / (1 - sig a m r ^ l) := by
      unfold eta
      rw [mul_pow]
      ring
    rw [e1, e2, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hfin : T m l a (r + 1) * eta a m l r < N m l a r * (g ^ l - 1) * eta a m l r := by
    have : N m l a r * (1 + eta a m l (r + 1) - eta a m l r) <
        N m l a r * ((g ^ l - 1) * eta a m l r) :=
      mul_lt_mul_of_pos_left (by linarith) hNp
    nlinarith
  exact lt_of_mul_lt_mul_right hfin he0.le

theorem base_nat (a m l r : ℕ)
    (h : T m l a (r + 1) < N m l a r * ((((1 : ℝ) + a) * ((r : ℝ) + 1) / ((r : ℝ) + 2)) ^ l - 1)) :
    (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
      < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
  have hpos : (0 : ℝ) < ((r : ℝ) + 2) ^ l := by positivity
  have hreal : ((r : ℝ) + 2) ^ l * (N m l a r + T m l a (r + 1)) <
      (((1 : ℝ) + a) * ((r : ℝ) + 1)) ^ l * N m l a r := by
    have h' : N m l a r + T m l a (r + 1) <
        N m l a r * (((1 : ℝ) + a) * ((r : ℝ) + 1) / ((r : ℝ) + 2)) ^ l := by linarith
    rw [div_pow] at h'
    have h'' := mul_lt_mul_of_pos_left h' hpos
    have e : ((r : ℝ) + 2) ^ l * (N m l a r * ((((1 : ℝ) + a) * ((r : ℝ) + 1)) ^ l /
        ((r : ℝ) + 2) ^ l)) = (((1 : ℝ) + a) * ((r : ℝ) + 1)) ^ l * N m l a r := by
      field_simp
    linarith
  have hsum : N m l a r + T m l a (r + 1) = N m l a (r + 1) := by
    unfold N
    exact (Finset.sum_range_succ (fun i => T m l a i) (r + 1)).symm
  rw [hsum] at hreal
  unfold N T at hreal
  exact_mod_cast hreal

theorem c1_F0 (a r : ℝ) (ha : 2 ≤ a) (hr : 9 ≤ r) :
    1 ≤ (a * r - 4 * a - 5) * ((a + 1) * (3 * r + 7)) - (r + 2) * ((2 * a + 1) * r - 2 * a - 3) := by
  obtain ⟨α, rfl⟩ : ∃ α, a = 2 + α := ⟨a - 2, by ring⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 9 + ρ := ⟨r - 9, by ring⟩
  have hα : 0 ≤ α := by linarith
  have hρ : 0 ≤ ρ := by linarith
  nlinarith [mul_nonneg hα hρ, mul_nonneg (mul_nonneg hα hα) hρ, mul_nonneg hα (mul_nonneg hρ hρ),
    mul_nonneg (mul_nonneg hα hα) (mul_nonneg hρ hρ), mul_nonneg hα hα, mul_nonneg hρ hρ]

theorem c1_F2 (a r : ℝ) (ha : 2 ≤ a) (hr : 9 ≤ r) :
    1 ≤ (a * r - 2 * a - 5) * ((a + 1) * (3 * r + 7) - 2 * a * (r + 2)) -
      (r + 2) * ((2 * a + 1) * r - 3) := by
  obtain ⟨α, rfl⟩ : ∃ α, a = 2 + α := ⟨a - 2, by ring⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 9 + ρ := ⟨r - 9, by ring⟩
  have hα : 0 ≤ α := by linarith
  have hρ : 0 ≤ ρ := by linarith
  nlinarith [mul_nonneg hα hρ, mul_nonneg (mul_nonneg hα hα) hρ, mul_nonneg hα (mul_nonneg hρ hρ),
    mul_nonneg (mul_nonneg hα hα) (mul_nonneg hρ hρ), mul_nonneg hα hα, mul_nonneg hρ hρ]

theorem c1_poly (a r s : ℝ) (ha : 2 ≤ a) (hr : 9 ≤ r) (hs0 : 0 ≤ s) (hs : s ≤ 2 * a) :
    (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s) <
      (a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) := by
  have h0 := c1_F0 a r ha hr
  have h2 := c1_F2 a r ha hr
  have id : 2 * a * ((a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) -
      (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s)) =
      (2 * a - s) * ((a * r - 4 * a - 5) * ((a + 1) * (3 * r + 7)) -
        (r + 2) * ((2 * a + 1) * r - 2 * a - 3)) +
      s * ((a * r - 2 * a - 5) * ((a + 1) * (3 * r + 7) - 2 * a * (r + 2)) -
        (r + 2) * ((2 * a + 1) * r - 3)) +
      2 * a * (r + 2) * s * (2 * a - s) := by ring
  have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a - s) (by linarith : (0 : ℝ) ≤
    (a * r - 4 * a - 5) * ((a + 1) * (3 * r + 7)) - (r + 2) * ((2 * a + 1) * r - 2 * a - 3) - 1)
  have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤
    (a * r - 2 * a - 5) * ((a + 1) * (3 * r + 7) - 2 * a * (r + 2)) -
      (r + 2) * ((2 * a + 1) * r - 3) - 1)
  have p3 : 0 ≤ 2 * a * (r + 2) * s * (2 * a - s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs0) (by linarith)
  have big : 2 * a ≤ 2 * a * ((a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) -
      (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s)) := by
    rw [id]; nlinarith
  have ha0 : (0 : ℝ) < 2 * a := by linarith
  have := le_of_mul_le_mul_left (by linarith : 2 * a * 1 ≤ 2 * a *
    ((a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) -
      (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s))) ha0
  linarith

theorem c1_frac (a r P : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hE1 : r + 2 < P - a)
    (hE2 : P * (r + 2) < (1 + a) * (r + 1) ^ 2)
    (hF : (P + a * (r + 1)) * (r + 2) <
      (P - a - (r + 2)) * ((1 + a) * (r + 1) ^ 2 - P * (r + 2))) :
    1 < (P - a) / (r + 2) ∧ (P - a) / (r + 2) < P / (r + 1) ∧
    P / (r + 1) < (1 + a) * (r + 1) / (r + 2) ∧
    P / (r + 1) - (P - a) / (r + 2) <
      ((P - a) / (r + 2) - 1) * ((1 + a) * (r + 1) / (r + 2) - P / (r + 1)) := by
  have h1 : 0 < r + 1 := by linarith
  have h2 : 0 < r + 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h2]; linarith
  · rw [div_lt_div_iff₀ h2 h1]; nlinarith
  · rw [div_lt_div_iff₀ h1 h2]; nlinarith
  · have e : ((P - a) / (r + 2) - 1) * ((1 + a) * (r + 1) / (r + 2) - P / (r + 1)) -
        (P / (r + 1) - (P - a) / (r + 2)) =
        ((P - a - (r + 2)) * ((1 + a) * (r + 1) ^ 2 - P * (r + 2)) -
          (P + a * (r + 1)) * (r + 2)) / ((r + 1) * (r + 2) ^ 2) := by
      field_simp
      ring
    have hpos : 0 < ((P - a - (r + 2)) * ((1 + a) * (r + 1) ^ 2 - P * (r + 2)) -
        (P + a * (r + 1)) * (r + 2)) / ((r + 1) * (r + 2) ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith

/-- The polynomial facts in the good regime, in terms of the division data. -/
theorem c1_regime (a m c s : ℕ) (hdm : (2 * a + 1) * c + s = a * m + a + 2) (hs : s < 2 * a + 1)
    (hgood : (a = 1 ∧ 66 ≤ m) ∨ (2 ≤ a ∧ 17 ≤ m)) :
    (0 : ℝ) < (a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s ∧
    ((c : ℝ) + 1 + 2) * ((2 * (a : ℝ) + 1) * ((c : ℝ) + 1) - 2 * a - 3 + s) <
      ((a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s) *
        (((a : ℝ) + 1) * (3 * ((c : ℝ) + 1) + 7) - s * ((c : ℝ) + 1 + 2)) := by
  rcases hgood with ⟨rfl, hm⟩ | ⟨ha, hm⟩
  · have hc : 23 ≤ c := by omega
    have hcR : (23 : ℝ) ≤ c := by exact_mod_cast hc
    have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs3 with rfl | rfl | rfl <;> push_cast <;> constructor <;> nlinarith
  · have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hsR : (s : ℝ) ≤ 2 * a := by
      have : s ≤ 2 * a := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) ≤ s := by positivity
    by_cases hc8 : 8 ≤ c
    · have hcR : (8 : ℝ) ≤ c := by exact_mod_cast hc8
      constructor
      · nlinarith
      · have := c1_poly (a : ℝ) ((c : ℝ) + 1) s haR (by linarith) hs0 hsR
        linarith
    · -- c ≤ 7 forces a = 2, c = 7, s ∈ {3, 4}
      have hc7 : c ≤ 7 := by omega
      have h1 : (2 * a + 1) * c ≤ (2 * a + 1) * 7 := Nat.mul_le_mul_left _ hc7
      have h2 : a * 17 ≤ a * m := Nat.mul_le_mul_left _ hm
      have ha2 : a = 2 := by nlinarith
      subst ha2
      have hc' : c = 7 := by omega
      subst hc'
      have hs34 : s = 3 ∨ s = 4 := by omega
      rcases hs34 with rfl | rfl <;> push_cast <;> constructor <;> norm_num

theorem base_good (l a m c s r : ℕ) (hl : 0 < l) (ha : 0 < a)
    (hdm : (2 * a + 1) * c + s = a * m + a + 2) (hs : s < 2 * a + 1) (hr : r = c + 1)
    (hE1 : (0 : ℝ) < (a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s)
    (hF : ((c : ℝ) + 1 + 2) * ((2 * (a : ℝ) + 1) * ((c : ℝ) + 1) - 2 * a - 3 + s) <
      ((a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s) *
        (((a : ℝ) + 1) * (3 * ((c : ℝ) + 1) + 7) - s * ((c : ℝ) + 1 + 2))) :
    (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
      < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hrR : (r : ℝ) = (c : ℝ) + 1 := by rw [hr]; push_cast; ring
  have hsR : (s : ℝ) ≤ 2 * a := by
    have : s ≤ 2 * a := by omega
    exact_mod_cast this
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hdmR : (2 * (a : ℝ) + 1) * c + s = a * m + a + 2 := by exact_mod_cast hdm
  rw [← hrR] at hE1 hF
  -- P = a (m - r) = (a+1)(r-3) + s
  have hP : (a : ℝ) * ((m : ℝ) - r) = ((a : ℝ) + 1) * ((r : ℝ) - 3) + s := by
    rw [hrR]; linarith
  have hrm : r + 1 < m := by
    have : ((r : ℝ) + 1) * a < (m : ℝ) * a := by nlinarith
    have h' : (r : ℝ) + 1 < m := lt_of_mul_lt_mul_right this haR.le
    exact_mod_cast h'
  have hr0 : (0 : ℝ) ≤ r := by positivity
  obtain ⟨hY, hXY, hgX, hC1⟩ := c1_frac (a : ℝ) (r : ℝ) ((a : ℝ) * ((m : ℝ) - r)) haR hr0
    (by rw [hP]; linarith) (by rw [hP]; nlinarith) (by rw [hP]; nlinarith)
  have cf := cf_of_C1 _ _ _ l hl hY hXY hgX hC1
  have es0 : sig a m r = 1 / ((a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1)) := by
    unfold sig
    rw [one_div_div]
  have es1 : sig a m (r + 1) = 1 / (((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2)) := by
    unfold sig
    rw [one_div_div]
    push_cast
    congr 1 <;> ring
  have hsig : sig a m (r + 1) < 1 := by
    rw [es1, div_lt_one (by linarith)]
    exact hY
  have hcf : 1 - sig a m r ^ l <
      ((1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2) * sig a m r) ^ l *
        (1 - sig a m (r + 1) ^ l) := by
    rw [es0, es1, mul_one_div]
    exact cf
  exact base_nat a m l r
    (base_of_inv a m l r _ hl ha hrm hsig (inv_bound a m l hl ha r hrm hsig) hcf)

theorem c1_div (a m c s k : ℕ) (hdm : (2 * a + 1) * c + s = a * m + a + 2) (hs : s < 2 * a + 1)
    (h1 : (2 * a + 1) * k ≤ a * m + a + 2) (h2 : a * m + a + 2 < (2 * a + 1) * (k + 1)) :
    c = k := by
  rcases Nat.lt_trichotomy c k with h | h | h
  · have := Nat.mul_le_mul_left (2 * a + 1) (Nat.succ_le_of_lt h)
    nlinarith
  · exact h
  · have := Nat.mul_le_mul_left (2 * a + 1) (Nat.succ_le_of_lt h)
    nlinarith

/-- The polynomial facts for large `a` and small `m`. -/
theorem c1_regime_small (a m c s : ℕ) (hdm : (2 * a + 1) * c + s = a * m + a + 2)
    (hs : s < 2 * a + 1) (ha9 : 9 ≤ a) (hm5 : 5 ≤ m) (hm16 : m ≤ 16) :
    (0 : ℝ) < (a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s ∧
    ((c : ℝ) + 1 + 2) * ((2 * (a : ℝ) + 1) * ((c : ℝ) + 1) - 2 * a - 3 + s) <
      ((a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s) *
        (((a : ℝ) + 1) * (3 * ((c : ℝ) + 1) + 7) - s * ((c : ℝ) + 1 + 2)) := by
  have haR : (9 : ℝ) ≤ a := by exact_mod_cast ha9
  have hck : c = m / 2 := by
    apply c1_div a m c s (m / 2) hdm hs <;> interval_cases m <;> norm_num <;> omega
  have hdmR : (2 * (a : ℝ) + 1) * (c : ℝ) + (s : ℝ) = (a : ℝ) * (m : ℝ) + a + 2 := by
    exact_mod_cast hdm
  have hsv : (s : ℝ) = (a : ℝ) * (m : ℝ) + a + 2 - (2 * (a : ℝ) + 1) * (c : ℝ) := by linarith
  rw [hsv, hck]
  interval_cases m <;> norm_num <;> constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 9) (by linarith : (0 : ℝ) ≤ (a : ℝ) - 9)]

theorem pow_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (l : ℕ) (hl : 0 < l) :
    x ^ l + y ^ l ≤ (x + y) ^ l := by
  induction l with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h := ih hn
      have h' := mul_le_mul_of_nonneg_right h (add_nonneg hx hy)
      rw [pow_succ, pow_succ, pow_succ]
      nlinarith [mul_nonneg (pow_nonneg hx n) hy, mul_nonneg (pow_nonneg hy n) hx]

theorem base_triv (a m l r : ℕ) (hl : 0 < l) (ha : 0 < a) (h : m ≤ r) (hr1 : 1 ≤ r) :
    (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
      < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
  apply base_nat
  have hT : T m l a (r + 1) = 0 := by
    unfold T
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
    omega
  rw [hT]
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hg : (1 : ℝ) < ((1 : ℝ) + a) * ((r : ℝ) + 1) / ((r : ℝ) + 2) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1) (by linarith : (0 : ℝ) ≤ (r : ℝ) + 1)]
  have := one_lt_pow₀ hg (show l ≠ 0 by omega)
  exact mul_pos (N_pos a m l r ha) (by linarith)

theorem base_four (a l : ℕ) (hl : 0 < l) (ha : 0 < a) :
    (3 + 2) ^ l * ∑ i ∈ Finset.range (3 + 2), (Nat.choose 4 i * a ^ i) ^ l
      < ((1 + a) * (3 + 1)) ^ l * ∑ i ∈ Finset.range (3 + 1), (Nat.choose 4 i * a ^ i) ^ l := by
  apply base_nat
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl0 : l ≠ 0 := by omega
  have hT4 : T 4 l a (3 + 1) = ((a : ℝ) ^ 4) ^ l := by
    simp [T, Nat.choose]
  have hT3 : T 4 l a 3 = (4 * (a : ℝ) ^ 3) ^ l := by
    simp [T, Nat.choose]
  have hN : 1 + T 4 l a 3 ≤ N 4 l a 3 := by
    have hnn : ∀ i ∈ Finset.range (3 + 1), 0 ≤ T 4 l a i := by
      intro i _; unfold T; positivity
    have h0 : T 4 l a 0 = 1 := by simp [T]
    unfold N
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have := hnn 1 (by simp)
    have := hnn 2 (by simp)
    linarith
  have hgv : ((1 : ℝ) + a) * (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) + 2) = (1 + a) * 4 / 5 := by
    norm_num
  rw [hgv, hT4]
  have hg1 : (1 : ℝ) < (1 + a) * 4 / 5 := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have hG : (1 : ℝ) < ((1 + a) * 4 / 5) ^ l := one_lt_pow₀ hg1 hl0
  -- (g * 4a^3)^l ≥ (4a^3 + a^4)^l ≥ (4a^3)^l + (a^4)^l
  have h1 : (4 * (a : ℝ) ^ 3 + (a : ℝ) ^ 4) ^ l ≤ ((1 + a) * 4 / 5 * (4 * (a : ℝ) ^ 3)) ^ l := by
    apply pow_le_pow_left₀ (by positivity)
    have h3 : (0 : ℝ) ≤ (a : ℝ) ^ 3 := by positivity
    nlinarith
  have h2 := pow_add_le (4 * (a : ℝ) ^ 3) ((a : ℝ) ^ 4) (by positivity) (by positivity) l hl
  rw [mul_pow] at h1
  have h4 : ((a : ℝ) ^ 4) ^ l ≤ T 4 l a 3 * (((1 + a) * 4 / 5) ^ l - 1) := by
    rw [hT3]; nlinarith
  nlinarith

theorem base_main (l a m : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m)
    (hres : ¬ ((a = 1 ∧ 5 ≤ m ∧ m ≤ 65) ∨ (2 ≤ a ∧ a ≤ 8 ∧ 5 ≤ m ∧ m ≤ 16))) :
    ((a * m + a + 2) / (2 * a + 1) + 3) ^ l *
        ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3), (m.choose i * a ^ i) ^ l <
      ((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2)) ^ l *
        ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2), (m.choose i * a ^ i) ^ l := by
  have hdm := Nat.div_add_mod (a * m + a + 2) (2 * a + 1)
  have hs := Nat.mod_lt (a * m + a + 2) (show 0 < 2 * a + 1 by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = (a * m + a + 2) / (2 * a + 1) := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = (a * m + a + 2) % (2 * a + 1) := ⟨_, rfl⟩
  rw [← hc, ← hsd] at hdm
  rw [← hsd] at hs
  rw [← hc]
  by_cases hm4 : m ≤ 4
  · by_cases hm3 : m ≤ 3
    · -- m ∈ {2, 3}: the index c + 1 is already at least m
      have hcm : m ≤ c + 1 := by
        by_contra hlt
        have h1 : c + 2 ≤ m := by omega
        have h2 := Nat.mul_le_mul_left (2 * a + 1) h1
        have h3 := Nat.mul_le_mul_left a hm3
        nlinarith
      exact base_triv a m l (c + 1) hl ha hcm (by omega)
    · have hm' : m = 4 := by omega
      subst hm'
      have hc2 : c = 2 := c1_div a 4 c s 2 hdm hs (by omega) (by omega)
      subst hc2
      exact base_four a l hl ha
  · by_cases h17 : (a = 1 ∧ 66 ≤ m) ∨ (2 ≤ a ∧ 17 ≤ m)
    · obtain ⟨hE1, hF⟩ := c1_regime a m c s hdm hs h17
      exact base_good l a m c s (c + 1) hl ha hdm hs rfl hE1 hF
    · have ha9 : 9 ≤ a := by
        by_contra h9
        apply hres
        rcases Nat.lt_or_ge a 2 with h | h
        · left; exact ⟨by omega, by omega, by_contra fun h66 => h17 (Or.inl ⟨by omega, by omega⟩)⟩
        · right; exact ⟨h, by omega, by omega, by_contra fun h16 => h17 (Or.inr ⟨h, by omega⟩)⟩
      have hm16 : m ≤ 16 := by
        by_contra h16
        exact h17 (Or.inr ⟨by omega, by omega⟩)
      obtain ⟨hE1, hF⟩ := c1_regime_small a m c s hdm hs ha9 (by omega) hm16
      exact base_good l a m c s (c + 1) hl ha hdm hs rfl hE1 hF

theorem cf_key_k (g X Y : ℝ) (k l : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hY : 1 < Y) (hXY : Y < X)
    (hgX : X < g) (h : X - Y < (Y ^ k - 1) * (g - X)) :
    X ^ l - Y ^ l < (Y ^ l - 1) * (g ^ l - X ^ l) := by
  have hl : 0 < l := by omega
  have hX0 : 0 < X := by linarith
  have hS : 0 < ∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i) := by
    apply Finset.sum_pos
    · intro i _; positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  have h1 : X ^ l - Y ^ l ≤ (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (X - Y) := by
    rw [pow_sub_eq]
    exact mul_le_mul_of_nonneg_right
      (geom_le X Y X X l hX0.le (by linarith) le_rfl hXY.le) (by linarith)
  have h2 : (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X) ≤ g ^ l - X ^ l := by
    rw [pow_sub_eq]
    exact mul_le_mul_of_nonneg_right
      (geom_le X X g X l hX0.le hX0.le hgX.le le_rfl) (by linarith)
  have hk1 : 1 ≤ Y ^ k := one_le_pow₀ hY.le
  have h3 : Y ^ k - 1 ≤ Y ^ l - 1 := by
    have := pow_le_pow_right₀ hY.le hkl
    linarith
  have h4 : (Y ^ k - 1) * (g ^ l - X ^ l) ≤ (Y ^ l - 1) * (g ^ l - X ^ l) :=
    mul_le_mul_of_nonneg_right h3 (by nlinarith)
  have h5 : (Y ^ k - 1) * ((∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X)) ≤
      (Y ^ k - 1) * (g ^ l - X ^ l) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (X - Y) <
      (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * ((Y ^ k - 1) * (g - X)) :=
    mul_lt_mul_of_pos_left h hS
  nlinarith

theorem cf_of_Ck (g X Y : ℝ) (k l : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hY : 1 < Y) (hXY : Y < X)
    (hgX : X < g) (h : X - Y < (Y ^ k - 1) * (g - X)) :
    1 - (1 / X) ^ l < (g / X) ^ l * (1 - (1 / Y) ^ l) := by
  have key := cf_key_k g X Y k l hk hkl hY hXY hgX h
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hA : 0 < X ^ l := by positivity
  have hB : 0 < Y ^ l := by positivity
  have e : (g / X) ^ l * (1 - (1 / Y) ^ l) - (1 - (1 / X) ^ l) =
      ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) := by
    rw [div_pow, div_pow, div_pow, one_pow]
    field_simp
    ring
  have hpos : 0 < ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) :=
    div_pos (by linarith) (mul_pos hA hB)
  linarith

/-- Base inequality from the closed-form condition `C_k`, for every `l ≥ k`. -/
theorem base_frac_k (l k a m r : ℕ) (hk : 0 < k) (hkl : k ≤ l) (ha : 0 < a) (hrm : r + 1 < m)
    (hY : (1 : ℝ) < ((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2))
    (hXY : ((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2) < (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1))
    (hgX : (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1) < (1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2))
    (hC : (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1) - ((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2) <
      ((((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2)) ^ k - 1) *
        ((1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2) - (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1))) :
    (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
      < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
  have hl : 0 < l := by omega
  have cf := cf_of_Ck _ _ _ k l hk hkl hY hXY hgX hC
  have es0 : sig a m r = 1 / ((a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1)) := by
    unfold sig
    rw [one_div_div]
  have es1 : sig a m (r + 1) = 1 / (((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2)) := by
    unfold sig
    rw [one_div_div]
    push_cast
    congr 1 <;> ring
  have hsig : sig a m (r + 1) < 1 := by
    rw [es1, div_lt_one (by linarith)]
    exact hY
  have hcf : 1 - sig a m r ^ l <
      ((1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2) * sig a m r) ^ l *
        (1 - sig a m (r + 1) ^ l) := by
    rw [es0, es1, mul_one_div]
    exact cf
  exact base_nat a m l r
    (base_of_inv a m l r _ hl ha hrm hsig (inv_bound a m l hl ha r hrm hsig) hcf)

/-- Base inequality when the next term is small: `t (r+1) ≤ (g - 1) t r`. Here `r = r' + 1`. -/
theorem base_B (l a m r' : ℕ) (hl : 0 < l) (ha : 0 < a)
    (hB : (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) ≤
      ((1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) - 1) *
        ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1))) :
    (r' + 1 + 2) ^ l * ∑ i ∈ Finset.range (r' + 1 + 2), (m.choose i * a ^ i) ^ l
      < ((1 + a) * (r' + 1 + 1)) ^ l * ∑ i ∈ Finset.range (r' + 1 + 1), (m.choose i * a ^ i) ^ l := by
  apply base_nat
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl0 : l ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) :=
    ⟨_, rfl⟩
  rw [← hg] at hB ⊢
  have hr0 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
    have : 1 ≤ r' + 1 := by omega
    exact_mod_cast this
  have hg1 : 1 < g := by
    rw [hg, lt_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1)
      (by linarith : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1)]
  have hG : 1 < g ^ l := one_lt_pow₀ hg1 hl0
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1) := ⟨_, rfl⟩
  rw [← hy, ← ht] at hB
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hTy : T m l a (r' + 1 + 1) = y ^ l := by unfold T; rw [hy]
  have hTt : T m l a (r' + 1) = t ^ l := by unfold T; rw [ht]
  have h1 : (t + y) ^ l ≤ (g * t) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
  have h2 := pow_add_le t y ht0 hy0 l hl
  rw [mul_pow] at h1
  have hN : N m l a (r' + 1) = N m l a r' + T m l a (r' + 1) := by
    unfold N
    rw [Finset.sum_range_succ]
  have hNp := N_pos a m l r' ha
  rw [hTy, hN, hTt]
  nlinarith

theorem pow_dom2 (y t u : ℝ) (k l : ℕ) (hy : 0 ≤ y) (ht : 0 ≤ t) (hyu : y ≤ u) (htu : t ≤ u)
    (hk : y ^ k + t ^ k ≤ u ^ k) (hkl : k ≤ l) : y ^ l + t ^ l ≤ u ^ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact hk
  | succ n hn ih =>
    rw [pow_succ, pow_succ, pow_succ]
    have hu : 0 ≤ u := le_trans hy hyu
    nlinarith [mul_le_mul_of_nonneg_left hyu (pow_nonneg hy n),
      mul_le_mul_of_nonneg_left htu (pow_nonneg ht n), mul_le_mul_of_nonneg_right ih hu]

/-- Base inequality when `t (r+1)^k + t r^k ≤ (g t r)^k`, for every `l ≥ k`. Here `r = r' + 1`. -/
theorem base_Bk (l k a m r' : ℕ) (hkl : k ≤ l) (hl : 0 < l) (ha : 0 < a)
    (hB1 : (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) ≤
      (1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) *
        ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1)))
    (hBk : ((m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1)) ^ k +
        ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1)) ^ k ≤
      ((1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) *
        ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1))) ^ k) :
    (r' + 1 + 2) ^ l * ∑ i ∈ Finset.range (r' + 1 + 2), (m.choose i * a ^ i) ^ l
      < ((1 + a) * (r' + 1 + 1)) ^ l * ∑ i ∈ Finset.range (r' + 1 + 1), (m.choose i * a ^ i) ^ l := by
  apply base_nat
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl0 : l ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) :=
    ⟨_, rfl⟩
  rw [← hg] at hB1 hBk ⊢
  have hr0 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
    have : 1 ≤ r' + 1 := by omega
    exact_mod_cast this
  have hg1 : 1 < g := by
    rw [hg, lt_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1)
      (by linarith : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1)]
  have hG : 1 < g ^ l := one_lt_pow₀ hg1 hl0
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1) := ⟨_, rfl⟩
  rw [← hy, ← ht] at hB1 hBk
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hTy : T m l a (r' + 1 + 1) = y ^ l := by unfold T; rw [hy]
  have hTt : T m l a (r' + 1) = t ^ l := by unfold T; rw [ht]
  have htu : t ≤ g * t := by nlinarith
  have h12 := pow_dom2 y t (g * t) k l hy0 ht0 hB1 htu hBk hkl
  rw [mul_pow] at h12
  have hN : N m l a (r' + 1) = N m l a r' + T m l a (r' + 1) := by
    unfold N
    rw [Finset.sum_range_succ]
  have hNp := N_pos a m l r' ha
  rw [hTy, hN, hTt]
  nlinarith [mul_pos hNp (by linarith : (0 : ℝ) < g ^ l - 1)]

theorem res_1_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 1 ^ i) ^ l <
      ((1 + 1) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 1 ^ i) ^ l := by
  exact base_B l 1 5 2 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_1_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 1 ^ i) ^ l <
      ((1 + 1) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 1 ^ i) ^ l := by
  exact base_B l 1 6 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_1_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 1 ^ i) ^ l <
      ((1 + 1) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 1 ^ i) ^ l := by
  exact base_B l 1 7 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_1_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 1 ^ i) ^ l <
      ((1 + 1) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 1 ^ i) ^ l := by
  exact base_B l 1 9 4 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_1_20 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 20 i * 1 ^ i) ^ l <
      ((1 + 1) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 20 i * 1 ^ i) ^ l := by
  by_cases hk : 5 ≤ l
  · exact base_frac_k l 5 1 20 8 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 5 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_22 (l : ℕ) (hl : 0 < l) :
    (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 22 i * 1 ^ i) ^ l <
      ((1 + 1) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 22 i * 1 ^ i) ^ l := by
  by_cases hk : 4 ≤ l
  · exact base_frac_k l 4 1 22 9 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 4 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_23 (l : ℕ) (hl : 0 < l) :
    (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 23 i * 1 ^ i) ^ l <
      ((1 + 1) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 23 i * 1 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 1 23 9 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_24 (l : ℕ) (hl : 0 < l) :
    (12 : ℕ) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 24 i * 1 ^ i) ^ l <
      ((1 + 1) * 11) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 24 i * 1 ^ i) ^ l := by
  by_cases hk : 4 ≤ l
  · exact base_frac_k l 4 1 24 10 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 4 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_25 (l : ℕ) (hl : 0 < l) :
    (12 : ℕ) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 25 i * 1 ^ i) ^ l <
      ((1 + 1) * 11) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 25 i * 1 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 1 25 10 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_26 (l : ℕ) (hl : 0 < l) :
    (12 : ℕ) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 26 i * 1 ^ i) ^ l <
      ((1 + 1) * 11) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 26 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 26 10 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_27 (l : ℕ) (hl : 0 < l) :
    (13 : ℕ) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 27 i * 1 ^ i) ^ l <
      ((1 + 1) * 12) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 27 i * 1 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 1 27 11 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_28 (l : ℕ) (hl : 0 < l) :
    (13 : ℕ) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 28 i * 1 ^ i) ^ l <
      ((1 + 1) * 12) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 28 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 28 11 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_29 (l : ℕ) (hl : 0 < l) :
    (13 : ℕ) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 29 i * 1 ^ i) ^ l <
      ((1 + 1) * 12) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 29 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 29 11 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_30 (l : ℕ) (hl : 0 < l) :
    (14 : ℕ) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 30 i * 1 ^ i) ^ l <
      ((1 + 1) * 13) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 30 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 30 12 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_31 (l : ℕ) (hl : 0 < l) :
    (14 : ℕ) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 31 i * 1 ^ i) ^ l <
      ((1 + 1) * 13) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 31 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 31 12 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_32 (l : ℕ) (hl : 0 < l) :
    (14 : ℕ) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 32 i * 1 ^ i) ^ l <
      ((1 + 1) * 13) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 32 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 32 12 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_33 (l : ℕ) (hl : 0 < l) :
    (15 : ℕ) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 33 i * 1 ^ i) ^ l <
      ((1 + 1) * 14) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 33 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 33 13 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_34 (l : ℕ) (hl : 0 < l) :
    (15 : ℕ) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 34 i * 1 ^ i) ^ l <
      ((1 + 1) * 14) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 34 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 34 13 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_35 (l : ℕ) (hl : 0 < l) :
    (15 : ℕ) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 35 i * 1 ^ i) ^ l <
      ((1 + 1) * 14) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 35 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 35 13 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_36 (l : ℕ) (hl : 0 < l) :
    (16 : ℕ) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 36 i * 1 ^ i) ^ l <
      ((1 + 1) * 15) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 36 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 36 14 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_37 (l : ℕ) (hl : 0 < l) :
    (16 : ℕ) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 37 i * 1 ^ i) ^ l <
      ((1 + 1) * 15) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 37 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 37 14 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_38 (l : ℕ) (hl : 0 < l) :
    (16 : ℕ) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 38 i * 1 ^ i) ^ l <
      ((1 + 1) * 15) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 38 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 38 14 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_39 (l : ℕ) (hl : 0 < l) :
    (17 : ℕ) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 39 i * 1 ^ i) ^ l <
      ((1 + 1) * 16) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 39 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 39 15 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_40 (l : ℕ) (hl : 0 < l) :
    (17 : ℕ) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 40 i * 1 ^ i) ^ l <
      ((1 + 1) * 16) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 40 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 40 15 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_41 (l : ℕ) (hl : 0 < l) :
    (17 : ℕ) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 41 i * 1 ^ i) ^ l <
      ((1 + 1) * 16) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 41 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 41 15 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_42 (l : ℕ) (hl : 0 < l) :
    (18 : ℕ) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 42 i * 1 ^ i) ^ l <
      ((1 + 1) * 17) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 42 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 42 16 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_43 (l : ℕ) (hl : 0 < l) :
    (18 : ℕ) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 43 i * 1 ^ i) ^ l <
      ((1 + 1) * 17) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 43 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 43 16 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_44 (l : ℕ) (hl : 0 < l) :
    (18 : ℕ) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 44 i * 1 ^ i) ^ l <
      ((1 + 1) * 17) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 44 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 44 16 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_45 (l : ℕ) (hl : 0 < l) :
    (19 : ℕ) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 45 i * 1 ^ i) ^ l <
      ((1 + 1) * 18) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 45 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 45 17 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_46 (l : ℕ) (hl : 0 < l) :
    (19 : ℕ) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 46 i * 1 ^ i) ^ l <
      ((1 + 1) * 18) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 46 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 46 17 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_47 (l : ℕ) (hl : 0 < l) :
    (19 : ℕ) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 47 i * 1 ^ i) ^ l <
      ((1 + 1) * 18) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 47 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 47 17 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_48 (l : ℕ) (hl : 0 < l) :
    (20 : ℕ) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 48 i * 1 ^ i) ^ l <
      ((1 + 1) * 19) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 48 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 48 18 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_49 (l : ℕ) (hl : 0 < l) :
    (20 : ℕ) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 49 i * 1 ^ i) ^ l <
      ((1 + 1) * 19) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 49 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 49 18 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_50 (l : ℕ) (hl : 0 < l) :
    (20 : ℕ) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 50 i * 1 ^ i) ^ l <
      ((1 + 1) * 19) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 50 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 50 18 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_51 (l : ℕ) (hl : 0 < l) :
    (21 : ℕ) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 51 i * 1 ^ i) ^ l <
      ((1 + 1) * 20) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 51 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 51 19 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_52 (l : ℕ) (hl : 0 < l) :
    (21 : ℕ) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 52 i * 1 ^ i) ^ l <
      ((1 + 1) * 20) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 52 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 52 19 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_53 (l : ℕ) (hl : 0 < l) :
    (21 : ℕ) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 53 i * 1 ^ i) ^ l <
      ((1 + 1) * 20) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 53 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 53 19 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_54 (l : ℕ) (hl : 0 < l) :
    (22 : ℕ) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 54 i * 1 ^ i) ^ l <
      ((1 + 1) * 21) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 54 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 54 20 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_55 (l : ℕ) (hl : 0 < l) :
    (22 : ℕ) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 55 i * 1 ^ i) ^ l <
      ((1 + 1) * 21) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 55 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 55 20 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_56 (l : ℕ) (hl : 0 < l) :
    (22 : ℕ) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 56 i * 1 ^ i) ^ l <
      ((1 + 1) * 21) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 56 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 56 20 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_57 (l : ℕ) (hl : 0 < l) :
    (23 : ℕ) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 57 i * 1 ^ i) ^ l <
      ((1 + 1) * 22) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 57 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 57 21 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_58 (l : ℕ) (hl : 0 < l) :
    (23 : ℕ) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 58 i * 1 ^ i) ^ l <
      ((1 + 1) * 22) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 58 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 58 21 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_59 (l : ℕ) (hl : 0 < l) :
    (23 : ℕ) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 59 i * 1 ^ i) ^ l <
      ((1 + 1) * 22) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 59 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 59 21 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_60 (l : ℕ) (hl : 0 < l) :
    (24 : ℕ) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 60 i * 1 ^ i) ^ l <
      ((1 + 1) * 23) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 60 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 60 22 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_61 (l : ℕ) (hl : 0 < l) :
    (24 : ℕ) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 61 i * 1 ^ i) ^ l <
      ((1 + 1) * 23) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 61 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 61 22 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_62 (l : ℕ) (hl : 0 < l) :
    (24 : ℕ) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 62 i * 1 ^ i) ^ l <
      ((1 + 1) * 23) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 62 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 62 22 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_63 (l : ℕ) (hl : 0 < l) :
    (25 : ℕ) ^ l * ∑ i ∈ Finset.range 25, (Nat.choose 63 i * 1 ^ i) ^ l <
      ((1 + 1) * 24) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 63 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 63 23 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_64 (l : ℕ) (hl : 0 < l) :
    (25 : ℕ) ^ l * ∑ i ∈ Finset.range 25, (Nat.choose 64 i * 1 ^ i) ^ l <
      ((1 + 1) * 24) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 64 i * 1 ^ i) ^ l := by
  exact base_frac_k l 1 1 64 23 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_65 (l : ℕ) (hl : 0 < l) :
    (25 : ℕ) ^ l * ∑ i ∈ Finset.range 25, (Nat.choose 65 i * 1 ^ i) ^ l <
      ((1 + 1) * 24) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 65 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 1 65 23 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_2_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 2 ^ i) ^ l <
      ((1 + 2) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 2 ^ i) ^ l := by
  exact base_B l 2 5 2 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_2_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 2 ^ i) ^ l <
      ((1 + 2) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 2 ^ i) ^ l := by
  exact base_B l 2 6 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_2_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 2 ^ i) ^ l <
      ((1 + 2) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 2 ^ i) ^ l := by
  exact base_B l 2 7 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_2_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 2 ^ i) ^ l <
      ((1 + 2) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 2 ^ i) ^ l := by
  exact base_B l 2 8 4 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_2_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 2 ^ i) ^ l <
      ((1 + 2) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 2 ^ i) ^ l := by
  exact base_B l 2 9 4 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_2_10 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 2 ^ i) ^ l <
      ((1 + 2) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 10 i * 2 ^ i) ^ l := by
  by_cases hk : 4 ≤ l
  · exact base_frac_k l 4 2 10 5 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 4 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_2_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 2 ^ i) ^ l <
      ((1 + 2) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 2 ^ i) ^ l := by
  exact base_B l 2 11 5 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_2_12 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 2 ^ i) ^ l <
      ((1 + 2) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 12 i * 2 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 2 12 6 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_2_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 2 ^ i) ^ l <
      ((1 + 2) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 2 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 2 13 7 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_2_14 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 2 ^ i) ^ l <
      ((1 + 2) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 2 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 2 14 7 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_2_15 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 2 ^ i) ^ l <
      ((1 + 2) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 15 i * 2 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 2 15 7 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_2_16 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 2 ^ i) ^ l <
      ((1 + 2) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 2 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 2 16 8 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_3_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 3 ^ i) ^ l <
      ((1 + 3) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 3 ^ i) ^ l := by
  exact base_B l 3 5 2 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_3_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 3 ^ i) ^ l <
      ((1 + 3) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 3 ^ i) ^ l := by
  exact base_B l 3 6 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_3_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 3 ^ i) ^ l <
      ((1 + 3) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 3 ^ i) ^ l := by
  exact base_B l 3 7 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_3_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 3 ^ i) ^ l <
      ((1 + 3) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 3 ^ i) ^ l := by
  exact base_B l 3 8 4 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_3_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 3 ^ i) ^ l <
      ((1 + 3) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 3 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 3 9 5 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_3_10 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 3 ^ i) ^ l <
      ((1 + 3) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 3 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 3 10 6 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_3_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 3 ^ i) ^ l <
      ((1 + 3) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 3 ^ i) ^ l := by
  exact base_frac_k l 1 3 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_3_12 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 3 ^ i) ^ l <
      ((1 + 3) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 12 i * 3 ^ i) ^ l := by
  exact base_frac_k l 1 3 12 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_3_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 3 ^ i) ^ l <
      ((1 + 3) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 3 ^ i) ^ l := by
  exact base_frac_k l 1 3 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_3_14 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 3 ^ i) ^ l <
      ((1 + 3) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 3 ^ i) ^ l := by
  exact base_frac_k l 1 3 14 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_3_15 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 3 ^ i) ^ l <
      ((1 + 3) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 3 ^ i) ^ l := by
  exact base_frac_k l 1 3 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_3_16 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 3 ^ i) ^ l <
      ((1 + 3) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 3 ^ i) ^ l := by
  exact base_frac_k l 1 3 16 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 4 ^ i) ^ l <
      ((1 + 4) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 4 ^ i) ^ l := by
  exact base_B l 4 5 2 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_4_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 4 ^ i) ^ l <
      ((1 + 4) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 4 ^ i) ^ l := by
  exact base_B l 4 6 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_4_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 4 ^ i) ^ l <
      ((1 + 4) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 4 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 4 7 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_4_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 4 ^ i) ^ l <
      ((1 + 4) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 4 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 4 8 5 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_4_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 4 ^ i) ^ l <
      ((1 + 4) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_10 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 4 ^ i) ^ l <
      ((1 + 4) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 4 ^ i) ^ l <
      ((1 + 4) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_12 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 4 ^ i) ^ l <
      ((1 + 4) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 4 ^ i) ^ l <
      ((1 + 4) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_14 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 4 ^ i) ^ l <
      ((1 + 4) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 14 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_15 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 4 ^ i) ^ l <
      ((1 + 4) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_4_16 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 4 ^ i) ^ l <
      ((1 + 4) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 4 ^ i) ^ l := by
  exact base_frac_k l 1 4 16 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 5 ^ i) ^ l <
      ((1 + 5) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 5 ^ i) ^ l := by
  exact base_B l 5 5 2 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_5_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 5 ^ i) ^ l <
      ((1 + 5) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 5 ^ i) ^ l := by
  exact base_B l 5 6 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_5_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 5 ^ i) ^ l <
      ((1 + 5) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 5 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 5 7 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_5_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 5 ^ i) ^ l <
      ((1 + 5) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 5 ^ i) ^ l <
      ((1 + 5) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_10 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 5 ^ i) ^ l <
      ((1 + 5) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 5 ^ i) ^ l <
      ((1 + 5) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_12 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 5 ^ i) ^ l <
      ((1 + 5) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 5 ^ i) ^ l <
      ((1 + 5) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_14 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 5 ^ i) ^ l <
      ((1 + 5) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_15 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 5 ^ i) ^ l <
      ((1 + 5) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_5_16 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 5 ^ i) ^ l <
      ((1 + 5) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 5 ^ i) ^ l := by
  exact base_frac_k l 1 5 16 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 6 ^ i) ^ l <
      ((1 + 6) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 6 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 6 5 3 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_6_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 6 ^ i) ^ l <
      ((1 + 6) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 6 ^ i) ^ l := by
  exact base_B l 6 6 3 hl (by norm_num)
    (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

theorem res_6_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 6 ^ i) ^ l <
      ((1 + 6) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 7 4 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 6 ^ i) ^ l <
      ((1 + 6) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 6 ^ i) ^ l <
      ((1 + 6) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_10 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 6 ^ i) ^ l <
      ((1 + 6) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 6 ^ i) ^ l <
      ((1 + 6) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_12 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 6 ^ i) ^ l <
      ((1 + 6) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 6 ^ i) ^ l <
      ((1 + 6) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_14 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 6 ^ i) ^ l <
      ((1 + 6) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_15 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 6 ^ i) ^ l <
      ((1 + 6) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_6_16 (l : ℕ) (hl : 0 < l) :
    (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 16 i * 6 ^ i) ^ l <
      ((1 + 6) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 6 ^ i) ^ l := by
  exact base_frac_k l 1 6 16 9 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 7 ^ i) ^ l <
      ((1 + 7) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 7 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 7 5 3 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_7_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 7 ^ i) ^ l <
      ((1 + 7) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 7 ^ i) ^ l := by
  by_cases hk : 3 ≤ l
  · exact base_frac_k l 3 7 6 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 3 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_7_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 7 ^ i) ^ l <
      ((1 + 7) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 7 4 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 7 ^ i) ^ l <
      ((1 + 7) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 7 ^ i) ^ l <
      ((1 + 7) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_10 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 7 ^ i) ^ l <
      ((1 + 7) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 7 ^ i) ^ l <
      ((1 + 7) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_12 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 7 ^ i) ^ l <
      ((1 + 7) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 7 ^ i) ^ l <
      ((1 + 7) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_14 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 7 ^ i) ^ l <
      ((1 + 7) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_15 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 7 ^ i) ^ l <
      ((1 + 7) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_7_16 (l : ℕ) (hl : 0 < l) :
    (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 16 i * 7 ^ i) ^ l <
      ((1 + 7) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 7 ^ i) ^ l := by
  exact base_frac_k l 1 7 16 9 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_5 (l : ℕ) (hl : 0 < l) :
    (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 8 ^ i) ^ l <
      ((1 + 8) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 8 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 8 5 3 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_8_6 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 8 ^ i) ^ l <
      ((1 + 8) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 8 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_frac_k l 2 8 6 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_8_7 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 8 ^ i) ^ l <
      ((1 + 8) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 7 4 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_8 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 8 ^ i) ^ l <
      ((1 + 8) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_9 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 8 ^ i) ^ l <
      ((1 + 8) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_10 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 8 ^ i) ^ l <
      ((1 + 8) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_11 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 8 ^ i) ^ l <
      ((1 + 8) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_12 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 8 ^ i) ^ l <
      ((1 + 8) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_13 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 8 ^ i) ^ l <
      ((1 + 8) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_14 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 8 ^ i) ^ l <
      ((1 + 8) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_15 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 8 ^ i) ^ l <
      ((1 + 8) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_8_16 (l : ℕ) (hl : 0 < l) :
    (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 16 i * 8 ^ i) ^ l <
      ((1 + 8) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 8 ^ i) ^ l := by
  exact base_frac_k l 1 8 16 9 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem res_1_8 (l : ℕ) (hl : 0 < l) :
    (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 1 ^ i) ^ l <
      ((1 + 1) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 8 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 8 3 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_10 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 1 ^ i) ^ l <
      ((1 + 1) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 10 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 10 4 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_11 (l : ℕ) (hl : 0 < l) :
    (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 1 ^ i) ^ l <
      ((1 + 1) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 11 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 11 4 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_12 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 1 ^ i) ^ l <
      ((1 + 1) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 12 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 12 5 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_13 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 1 ^ i) ^ l <
      ((1 + 1) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 13 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 13 5 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_14 (l : ℕ) (hl : 0 < l) :
    (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 1 ^ i) ^ l <
      ((1 + 1) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 14 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 14 5 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_15 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 1 ^ i) ^ l <
      ((1 + 1) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 15 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 15 6 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_16 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 1 ^ i) ^ l <
      ((1 + 1) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 16 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 16 6 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_17 (l : ℕ) (hl : 0 < l) :
    (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 17 i * 1 ^ i) ^ l <
      ((1 + 1) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 17 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 17 6 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_18 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 18 i * 1 ^ i) ^ l <
      ((1 + 1) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 18 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 18 7 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_19 (l : ℕ) (hl : 0 < l) :
    (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 19 i * 1 ^ i) ^ l <
      ((1 + 1) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 19 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 19 7 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem res_1_21 (l : ℕ) (hl : 0 < l) :
    (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 21 i * 1 ^ i) ^ l <
      ((1 + 1) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 21 i * 1 ^ i) ^ l := by
  by_cases hk : 2 ≤ l
  · exact base_Bk l 2 1 21 8 hk hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
  · have hlt : l < 2 := by omega
    interval_cases l
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]

theorem base_all (l a m : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m) :
    ((a * m + a + 2) / (2 * a + 1) + 3) ^ l *
        ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3), (m.choose i * a ^ i) ^ l <
      ((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2)) ^ l *
        ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2), (m.choose i * a ^ i) ^ l := by
  by_cases hR : (a = 1 ∧ 5 ≤ m ∧ m ≤ 65) ∨ (2 ≤ a ∧ a ≤ 8 ∧ 5 ≤ m ∧ m ≤ 16)
  swap
  · exact base_main l a m hl ha hm hR
  rcases hR with ⟨rfl, h5, h65⟩ | ⟨h2, h8, h5, h16⟩
  · interval_cases m
    · exact res_1_5 l hl
    · exact res_1_6 l hl
    · exact res_1_7 l hl
    · exact res_1_8 l hl
    · exact res_1_9 l hl
    · exact res_1_10 l hl
    · exact res_1_11 l hl
    · exact res_1_12 l hl
    · exact res_1_13 l hl
    · exact res_1_14 l hl
    · exact res_1_15 l hl
    · exact res_1_16 l hl
    · exact res_1_17 l hl
    · exact res_1_18 l hl
    · exact res_1_19 l hl
    · exact res_1_20 l hl
    · exact res_1_21 l hl
    · exact res_1_22 l hl
    · exact res_1_23 l hl
    · exact res_1_24 l hl
    · exact res_1_25 l hl
    · exact res_1_26 l hl
    · exact res_1_27 l hl
    · exact res_1_28 l hl
    · exact res_1_29 l hl
    · exact res_1_30 l hl
    · exact res_1_31 l hl
    · exact res_1_32 l hl
    · exact res_1_33 l hl
    · exact res_1_34 l hl
    · exact res_1_35 l hl
    · exact res_1_36 l hl
    · exact res_1_37 l hl
    · exact res_1_38 l hl
    · exact res_1_39 l hl
    · exact res_1_40 l hl
    · exact res_1_41 l hl
    · exact res_1_42 l hl
    · exact res_1_43 l hl
    · exact res_1_44 l hl
    · exact res_1_45 l hl
    · exact res_1_46 l hl
    · exact res_1_47 l hl
    · exact res_1_48 l hl
    · exact res_1_49 l hl
    · exact res_1_50 l hl
    · exact res_1_51 l hl
    · exact res_1_52 l hl
    · exact res_1_53 l hl
    · exact res_1_54 l hl
    · exact res_1_55 l hl
    · exact res_1_56 l hl
    · exact res_1_57 l hl
    · exact res_1_58 l hl
    · exact res_1_59 l hl
    · exact res_1_60 l hl
    · exact res_1_61 l hl
    · exact res_1_62 l hl
    · exact res_1_63 l hl
    · exact res_1_64 l hl
    · exact res_1_65 l hl
  · interval_cases a <;> interval_cases m
    · exact res_2_5 l hl
    · exact res_2_6 l hl
    · exact res_2_7 l hl
    · exact res_2_8 l hl
    · exact res_2_9 l hl
    · exact res_2_10 l hl
    · exact res_2_11 l hl
    · exact res_2_12 l hl
    · exact res_2_13 l hl
    · exact res_2_14 l hl
    · exact res_2_15 l hl
    · exact res_2_16 l hl
    · exact res_3_5 l hl
    · exact res_3_6 l hl
    · exact res_3_7 l hl
    · exact res_3_8 l hl
    · exact res_3_9 l hl
    · exact res_3_10 l hl
    · exact res_3_11 l hl
    · exact res_3_12 l hl
    · exact res_3_13 l hl
    · exact res_3_14 l hl
    · exact res_3_15 l hl
    · exact res_3_16 l hl
    · exact res_4_5 l hl
    · exact res_4_6 l hl
    · exact res_4_7 l hl
    · exact res_4_8 l hl
    · exact res_4_9 l hl
    · exact res_4_10 l hl
    · exact res_4_11 l hl
    · exact res_4_12 l hl
    · exact res_4_13 l hl
    · exact res_4_14 l hl
    · exact res_4_15 l hl
    · exact res_4_16 l hl
    · exact res_5_5 l hl
    · exact res_5_6 l hl
    · exact res_5_7 l hl
    · exact res_5_8 l hl
    · exact res_5_9 l hl
    · exact res_5_10 l hl
    · exact res_5_11 l hl
    · exact res_5_12 l hl
    · exact res_5_13 l hl
    · exact res_5_14 l hl
    · exact res_5_15 l hl
    · exact res_5_16 l hl
    · exact res_6_5 l hl
    · exact res_6_6 l hl
    · exact res_6_7 l hl
    · exact res_6_8 l hl
    · exact res_6_9 l hl
    · exact res_6_10 l hl
    · exact res_6_11 l hl
    · exact res_6_12 l hl
    · exact res_6_13 l hl
    · exact res_6_14 l hl
    · exact res_6_15 l hl
    · exact res_6_16 l hl
    · exact res_7_5 l hl
    · exact res_7_6 l hl
    · exact res_7_7 l hl
    · exact res_7_8 l hl
    · exact res_7_9 l hl
    · exact res_7_10 l hl
    · exact res_7_11 l hl
    · exact res_7_12 l hl
    · exact res_7_13 l hl
    · exact res_7_14 l hl
    · exact res_7_15 l hl
    · exact res_7_16 l hl
    · exact res_8_5 l hl
    · exact res_8_6 l hl
    · exact res_8_7 l hl
    · exact res_8_8 l hl
    · exact res_8_9 l hl
    · exact res_8_10 l hl
    · exact res_8_11 l hl
    · exact res_8_12 l hl
    · exact res_8_13 l hl
    · exact res_8_14 l hl
    · exact res_8_15 l hl
    · exact res_8_16 l hl
end OMA.GP2

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2.H1 := by
  intro l a m hl ha hm
  exact OMA.GP2.base_all l a m hl ha hm
