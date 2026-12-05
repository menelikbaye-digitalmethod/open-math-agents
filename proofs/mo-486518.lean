import OMAStatements.S_mo_486518
import Mathlib.Analysis.Complex.Liouville

/-!
The Wilf–Zeilberger certificate below gives a two-parameter generating function.
The normalized series and its partial-fraction comparison are periodic on a vertical strip.
After their matching initial terms are removed, Liouville's theorem evaluates the difference.
A sixth-root specialization then turns the target into a first derivative.
-/

/-! ## The normalized Wilf–Zeilberger pair -/

open scoped BigOperators

namespace Mo486518

def phi (s y z : ℂ) : ℂ :=
  (s - y) * (s + y) * ((s - z) * (s + z)) * ((s - (y - z)) * (s + (y - z)))

def P (r y z : ℂ) : ℂ :=
  (3 * r + 1) * (7 * r ^ 2 + 4 * r + 1 - 4 * (y ^ 2 - y * z + z ^ 2))

def A (x y z : ℂ) : ℂ := (x + 3 * y + 1) * (x + 3 * y - 2 * z + 1)
def B (x y z : ℂ) : ℂ := (x - y - 1) * (x - y + 2 * z - 1)
def C (x y z : ℂ) : ℂ := (x + y + 1) * ((x + y + 1) ^ 2 - 4 * z ^ 2)
def D (x y z : ℂ) : ℂ := (x + 2 * y + 2) * (x + 2 * y - z + 2)
def E (x y z : ℂ) : ℂ := (x + y + 2) * ((x + y + 2) ^ 2 - z ^ 2)
def J (x z : ℂ) : ℂ := x * (x + z)

noncomputable def rn (x y z : ℂ) : ℂ :=
  A x y z * B (x + 2) y z * C x y z /
    (64 * J (x + 2) z * D x y z * E x y z)

noncomputable def ry (x y z : ℂ) : ℂ :=
  A x y z * A (x + 2) y z * A (x + 4) y z * C x y z /
    (64 * B x y z * D x y z * D (x + 2) y z * E x y z)

def Q (x y z : ℂ) : ℂ :=
  21 * x ^ 5 + (101 * y + 2 * z + 57) * x ^ 4 +
  (74 * y ^ 2 + 128 * y * z + 12 * y - 60 * z ^ 2 + 108 * z - 42) * x ^ 3 +
  (-318 * y ^ 3 + 588 * y ^ 2 * z - 850 * y ^ 2 - 332 * y * z ^ 2 +
    868 * y * z - 718 * y + 40 * z ^ 3 - 220 * z ^ 2 + 296 * z - 186) * x ^ 2 +
  (-607 * y ^ 4 + 896 * y ^ 3 * z - 1796 * y ^ 3 - 580 * y ^ 2 * z ^ 2 +
    1844 * y ^ 2 * z - 1862 * y ^ 2 + 128 * y * z ^ 3 - 744 * y * z ^ 2 +
    1144 * y * z - 764 * y + 80 * z ^ 3 - 212 * z ^ 2 + 196 * z - 91) * x +
  (-295 * y ^ 5 + 434 * y ^ 4 * z - 1007 * y ^ 4 - 308 * y ^ 3 * z ^ 2 +
    1116 * y ^ 3 * z - 1266 * y ^ 3 + 88 * y ^ 2 * z ^ 3 - 556 * y ^ 2 * z ^ 2 +
    968 * y ^ 2 * z - 706 * y ^ 2 + 96 * y * z ^ 3 - 268 * y * z ^ 2 +
    324 * y * z - 167 * y + 8 * z ^ 3 - 20 * z ^ 2 + 38 * z - 15)

noncomputable def cert (x y z : ℂ) : ℂ := J x z * Q x y z / (B x y z * D x y z)

theorem cert_poly (x y z : ℂ) :
    A x y z * C x y z * B x y z * Q (x + 2) y z -
        64 * J x z * D (x + 2) y z * E x y z * Q x y z =
      A x y z * A (x + 2) y z * A (x + 4) y z * C x y z * P (x + y + 2) (y + 2) z -
        64 * B x y z * D x y z * D (x + 2) y z * E x y z * P (x + y) y z := by
  unfold A B C D E J P Q
  ring

theorem cert_diff (x y z : ℂ) (hb : B x y z ≠ 0) (hbn : B (x + 2) y z ≠ 0)
    (hd : D x y z ≠ 0) (hdn : D (x + 2) y z ≠ 0) (he : E x y z ≠ 0)
    (hj : J (x + 2) z ≠ 0) :
    rn x y z * cert (x + 2) y z - cert x y z =
      ry x y z * P (x + y + 2) (y + 2) z - P (x + y) y z := by
  have h : rn x y z * cert (x + 2) y z =
      A x y z * C x y z * Q (x + 2) y z /
        (64 * D x y z * D (x + 2) y z * E x y z) := by
    unfold rn cert
    field_simp
  rw [h]
  unfold cert ry
  field_simp
  linear_combination cert_poly x y z

theorem ratio_commute (x y z : ℂ)
    (hb : B x y z ≠ 0) (hbn : B (x + 2) y z ≠ 0)
    (hd : D x y z ≠ 0) (hdn : D (x + 2) y z ≠ 0) (hdnn : D (x + 4) y z ≠ 0)
    (he : E x y z ≠ 0) (hen : E (x + 2) y z ≠ 0) (hj : J (x + 2) z ≠ 0) :
    ry x y z * rn x (y + 2) z = rn x y z * ry (x + 2) y z := by
  have ha : A x (y+2) z = A (x+2+4) y z := by unfold A; ring
  have hb' : B (x+2) (y+2) z = B x y z := by unfold B; ring
  have hc : C x (y+2) z = C (x+2) y z := by unfold C; ring
  have hd' : D x (y+2) z = D (x+2+2) y z := by unfold D; ring
  have he' : E x (y+2) z = E (x+2) y z := by unfold E; ring
  have hx : x + 2 + 2 = x + 4 := by ring
  unfold ry rn
  rw [ha, hb', hc, hd', he', hx]
  field_simp

noncomputable def r (k y z : ℂ) : ℂ :=
  (2 * k) * phi k y z / ((2 * k + 1) * phi (2 * k + 1) y z)

theorem rn_eq_r (k y z : ℂ) :
    rn (2 * k - 1 - y) y z = r k y z := by
  have hn : A (2 * k - 1 - y) y z * B (2 * k - 1 - y + 2) y z *
      C (2 * k - 1 - y) y z = 128 * k * phi k y z := by
    unfold A B C phi
    ring
  have hd : J (2 * k - 1 - y + 2) z * D (2 * k - 1 - y) y z *
      E (2 * k - 1 - y) y z = (2 * k + 1) * phi (2 * k + 1) y z := by
    unfold D E J phi
    ring
  unfold rn r
  rw [hn, show 64 * J (2*k-1-y+2) z * D (2*k-1-y) y z * E (2*k-1-y) y z =
      64 * (J (2*k-1-y+2) z * D (2*k-1-y) y z * E (2*k-1-y) y z) by ring, hd]
  have h : (128 : ℂ) * k * phi k y z = 64 * ((2 * k) * phi k y z) := by ring
  rw [h, mul_div_mul_left _ _ (by norm_num : (64 : ℂ) ≠ 0)]

noncomputable def U (n : ℕ) (y z : ℂ) : ℂ :=
  (2 / phi 1 y z) * ∏ j ∈ Finset.range n, r ((j : ℂ) + 1) y z

noncomputable def G (n : ℕ) (y z : ℂ) : ℂ :=
  U n y z * P (2 * (n : ℂ) + 1) y z

noncomputable def F (n : ℕ) (y z : ℂ) : ℂ :=
  U n y z * cert (2 * (n : ℂ) + 1 - y) y z

theorem U_succ (n : ℕ) (y z : ℂ) :
    U (n + 1) y z = U n y z * rn (2 * (n : ℂ) + 1 - y) y z := by
  have h : 2 * ((n : ℂ) + 1) - 1 - y = 2 * (n : ℂ) + 1 - y := by ring
  rw [← h, rn_eq_r]
  simp [U, Finset.prod_range_succ, mul_assoc]

noncomputable def shift (y z : ℂ) : ℂ := y * (y - z) / ((y + 2) * (y + 2 - z))

end Mo486518

/-! ## The parameter shift and its boundary term -/

namespace Mo486518

open Complex Filter
open scoped Topology

def Good (y z : ℂ) : Prop := y.im ≠ 0 ∧ (y-z).im ≠ 0 ∧ ‖z‖ < 1

theorem of_im_ne {w : ℂ} (h : w.im ≠ 0) : w ≠ 0 := by
  rintro rfl
  exact h (by simp)

theorem good_add_two {y z : ℂ} (h : Good y z) : Good (y+2) z := by
  rcases h with ⟨hy, hyz, hz⟩
  exact ⟨by simpa using hy, by simpa [sub_im, add_im] using hyz, hz⟩

theorem lin_ne {y : ℂ} (hy : y.im ≠ 0) (s : ℝ) : (s : ℂ) - y ≠ 0 ∧ (s : ℂ) + y ≠ 0 := by
  constructor <;> apply of_im_ne <;> simpa [sub_im, add_im]

theorem small_lin_ne {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ} (hs : 1 ≤ s) :
    (s : ℂ) - z ≠ 0 ∧ (s : ℂ) + z ≠ 0 := by
  have norm_big : 1 ≤ ‖(s : ℂ)‖ := by simpa [abs_of_nonneg (by linarith : 0 ≤ s)] using hs
  constructor
  · intro h
    rw [sub_eq_zero.mp h] at norm_big
    exact (not_le_of_gt hz) norm_big
  · intro h
    have hz' : (s : ℂ) = -z := eq_neg_of_add_eq_zero_left h
    rw [hz', norm_neg] at norm_big
    exact (not_le_of_gt hz) norm_big

theorem phi_ne_good {y z : ℂ} (h : Good y z) {s : ℝ} (hs : 1 ≤ s) :
    phi s y z ≠ 0 := by
  obtain ⟨hy,hyz,hz⟩ := h
  obtain ⟨h1,h2⟩ := lin_ne hy s
  obtain ⟨h3,h4⟩ := small_lin_ne hz hs
  obtain ⟨h5,h6⟩ := lin_ne hyz s
  unfold phi
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)) (mul_ne_zero h5 h6)

theorem B_ne_good {y z : ℂ} (h : Good y z) (s : ℝ) :
    B ((s : ℂ)-y) y z ≠ 0 := by
  have h1 : ((s : ℂ)-y)-y-1 = 2*(((s-1)/2 : ℝ) - y) := by push_cast; ring
  have h2 : ((s : ℂ)-y)-y+2*z-1 = 2*(((s-1)/2 : ℝ) - (y-z)) := by push_cast; ring
  unfold B
  rw [h1,h2]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (lin_ne h.1 ((s-1)/2)).1)
    (mul_ne_zero (by norm_num) (lin_ne h.2.1 ((s-1)/2)).1)

theorem D_ne_good {y z : ℂ} (h : Good y z) (s : ℝ) :
    D ((s : ℂ)-y) y z ≠ 0 := by
  have h1 : (s : ℂ)-y+2*y+2 = ((s+2 : ℝ) : ℂ)+y := by push_cast; ring
  have h2 : (s : ℂ)-y+2*y-z+2 = ((s+2 : ℝ) : ℂ)+(y-z) := by push_cast; ring
  unfold D
  rw [h1,h2]
  exact mul_ne_zero (lin_ne h.1 _).2 (lin_ne h.2.1 _).2

theorem E_ne_good {y z : ℂ} (h : Good y z) {s : ℝ} (hs : 0 ≤ s) :
    E ((s : ℂ)-y) y z ≠ 0 := by
  have he : (s : ℂ)-y+y+2 = ((s+2 : ℝ) : ℂ) := by push_cast; ring
  have hf : (((s+2 : ℝ) : ℂ)^2-z^2) =
      (((s+2 : ℝ) : ℂ)-z)*(((s+2 : ℝ) : ℂ)+z) := by ring
  unfold E
  rw [he,hf]
  obtain ⟨h1,h2⟩ := small_lin_ne h.2.2 (by linarith : 1 ≤ s+2)
  exact mul_ne_zero (by exact_mod_cast (show (s+2 : ℝ) ≠ 0 by linarith)) (mul_ne_zero h1 h2)

theorem J_ne_good {y z : ℂ} (h : Good y z) (s : ℝ) :
    J ((s : ℂ)-y) z ≠ 0 := by
  have he : (s : ℂ)-y+z = (s : ℂ)-(y-z) := by ring
  unfold J
  rw [he]
  exact mul_ne_zero (lin_ne h.1 _).1 (lin_ne h.2.1 _).1

set_option maxRecDepth 4096 in
theorem U_shift_first {y z : ℂ} (h : Good y z) :
    U 1 (y+2) z = shift y z * U 0 y z * ry (1-y) y z := by
  have hp : phi 1 y z ≠ 0 := by simpa using phi_ne_good h (s := 1) (by norm_num)
  have hps : phi 1 (y+2) z ≠ 0 := by
    simpa using phi_ne_good (good_add_two h) (s := 1) (by norm_num)
  have hpt : phi 3 (y+2) z ≠ 0 := by
    simpa using phi_ne_good (good_add_two h) (s := 3) (by norm_num)
  have hB : B (1-y) y z ≠ 0 := by simpa using B_ne_good h 1
  have hD : D (1-y) y z ≠ 0 := by simpa using D_ne_good h 1
  have hDs : D (1-y+2) y z ≠ 0 := by
    rw [show (1:ℂ)-y+2=3-y by ring]
    simpa using D_ne_good h 3
  have hE : E (1-y) y z ≠ 0 := by simpa using E_ne_good h (s := 1) (by norm_num)
  have hy : y+2 ≠ 0 := of_im_ne (by simpa using h.1)
  have hyz : y+2-z ≠ 0 := of_im_ne (by simpa [sub_im,add_im] using h.2.1)
  have hu : U 1 (y+2) z = 4 / (3 * phi 3 (y+2) z) := by
    simp only [U, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, zero_add, r]
    norm_num
    field_simp
    <;> ring
  rw [hu, show U 0 y z = 2 / phi 1 y z by simp [U]]
  unfold ry shift
  field_simp
  unfold A B C D E phi
  ring

theorem Q_first (y z : ℂ) :
    Q (1-y) y z = 4 * (y+2) * (y+2-z) * P 1 (y+2) z := by
  unfold Q P
  ring

set_option maxRecDepth 4096 in
theorem G_shift_first {y z : ℂ} (h : Good y z) :
    G 0 (y+2) z = shift y z * F 0 y z := by
  have hp : phi 1 y z ≠ 0 := by simpa using phi_ne_good h (s := 1) (by norm_num)
  have hps : phi 1 (y+2) z ≠ 0 := by
    simpa using phi_ne_good (good_add_two h) (s := 1) (by norm_num)
  have hB : B (1-y) y z ≠ 0 := by simpa using B_ne_good h 1
  have hD : D (1-y) y z ≠ 0 := by simpa using D_ne_good h 1
  have hy : y+2 ≠ 0 := of_im_ne (by simpa using h.1)
  have hyz : y+2-z ≠ 0 := of_im_ne (by simpa [sub_im,add_im] using h.2.1)
  simp only [G, F, U, Nat.cast_zero, mul_zero, zero_add, Finset.range_zero, Finset.prod_empty,
    mul_one, cert, Q_first, shift]
  field_simp
  unfold phi J B D
  ring

theorem U_shift {y z : ℂ} (h : Good y z) (n : ℕ) :
    U (n+1) (y+2) z = shift y z * U n y z * ry (2*(n:ℂ)+1-y) y z := by
  induction n with
  | zero => simpa using U_shift_first h
  | succ n ih =>
    let s : ℝ := 2*(n:ℝ)+1
    let x : ℂ := (s:ℂ)-y
    have h0 : x = 2*(n:ℂ)+1-y := by simp [x,s]
    have h1 : x+2 = ((s+2 : ℝ) : ℂ)-y := by simp [x]; ring
    have h2 : x+4 = ((s+4 : ℝ) : ℂ)-y := by simp [x]; ring
    have hb : B x y z ≠ 0 := B_ne_good h s
    have hbn : B (x+2) y z ≠ 0 := by rw [h1]; exact B_ne_good h _
    have hd : D x y z ≠ 0 := D_ne_good h s
    have hdn : D (x+2) y z ≠ 0 := by rw [h1]; exact D_ne_good h _
    have hdnn : D (x+4) y z ≠ 0 := by rw [h2]; exact D_ne_good h _
    have he : E x y z ≠ 0 := E_ne_good h (by positivity : 0 ≤ s)
    have hen : E (x+2) y z ≠ 0 := by rw [h1]; exact E_ne_good h (by positivity : 0 ≤ s+2)
    have hj : J (x+2) z ≠ 0 := by rw [h1]; exact J_ne_good h _
    change U ((n+1)+1) (y+2) z = _
    rw [U_succ (n+1) (y+2) z, ih, U_succ n y z, Nat.cast_succ, ← h0]
    have ha : 2*((n:ℂ)+1)+1-(y+2) = x := by rw [h0]; ring
    have ha' : 2*((n:ℂ)+1)+1-y = x+2 := by rw [h0]; ring
    rw [ha,ha',mul_assoc (shift y z * U n y z), ratio_commute x y z hb hbn hd hdn hdnn he hen hj,
      ← mul_assoc, mul_assoc (shift y z)]

theorem wz {y z : ℂ} (h : Good y z) (n : ℕ) :
    shift y z * (F (n+1) y z - F n y z) =
      G (n+1) (y+2) z - shift y z * G n y z := by
  let s : ℝ := 2*(n:ℝ)+1
  let x : ℂ := (s : ℂ)-y
  have h0 : x = 2*(n:ℂ)+1-y := by simp [x,s]
  have h1 : x+2 = ((s+2 : ℝ) : ℂ)-y := by simp [x]; ring
  have hb : B x y z ≠ 0 := B_ne_good h s
  have hbn : B (x+2) y z ≠ 0 := by rw [h1]; exact B_ne_good h _
  have hd : D x y z ≠ 0 := D_ne_good h s
  have hdn : D (x+2) y z ≠ 0 := by rw [h1]; exact D_ne_good h _
  have he : E x y z ≠ 0 := E_ne_good h (by positivity : 0 ≤ s)
  have hj : J (x+2) z ≠ 0 := by rw [h1]; exact J_ne_good h _
  have hA : 2*((n:ℂ)+1)+1-y = x+2 := by rw [h0]; ring
  have hB : 2*(n:ℂ)+1 = x+y := by rw [h0]; ring
  have hC : 2*((n:ℂ)+1)+1 = x+y+2 := by rw [h0]; ring
  unfold F G
  rw [U_shift h, U_succ n, Nat.cast_succ, hA, ← h0, hB, hC]
  have hc := cert_diff x y z hb hbn hd hdn he hj
  linear_combination (shift y z * U n y z) * hc

noncomputable def S (y z : ℂ) : ℂ := ∑' n : ℕ, G n y z

noncomputable def N (y z : ℂ) : ℂ := y * z * (y-z) * S y z

theorem S_shift_of_summable {y z : ℂ} (h : Good y z)
    (hs : Summable (fun n => G n y z)) (hs' : Summable (fun n => G n (y+2) z))
    (hf : Tendsto (fun n => F n y z) atTop (𝓝 0)) :
    S (y+2) z = shift y z * S y z := by
  have ht : ∀ m : ℕ, (∑ n ∈ Finset.range m, G n (y+2) z) -
      shift y z * (∑ n ∈ Finset.range m, G n y z) = shift y z * F m y z - G m (y+2) z := by
    intro m
    induction m with
    | zero => simp [G_shift_first h]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      linear_combination ih + (wz h m).symm
  have hL : Tendsto (fun m : ℕ => (∑ n ∈ Finset.range m, G n (y+2) z) -
      shift y z * (∑ n ∈ Finset.range m, G n y z)) atTop (𝓝 (S (y+2) z - shift y z * S y z)) :=
    hs'.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat)
  have hR : Tendsto (fun m : ℕ => shift y z * F m y z - G m (y+2) z) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hf).sub hs'.tendsto_atTop_zero
  simp_rw [ht] at hL
  exact sub_eq_zero.mp (tendsto_nhds_unique hL hR)

theorem N_shift_of_summable {y z : ℂ} (h : Good y z)
    (hs : Summable (fun n => G n y z)) (hs' : Summable (fun n => G n (y+2) z))
    (hf : Tendsto (fun n => F n y z) atTop (𝓝 0)) :
    N (y+2) z = N y z := by
  unfold N
  rw [S_shift_of_summable h hs hs' hf]
  unfold shift
  have hy : y+2 ≠ 0 := of_im_ne (by simpa using h.1)
  have hyz : y+2-z ≠ 0 := of_im_ne (by simpa [sub_im,add_im] using h.2.1)
  field_simp

end Mo486518

/-! ## Uniform geometric bounds on the vertical strip -/

namespace Mo486518

open Complex Set Filter
open scoped Topology

def strip : Set ℂ := {w | |w.re| < 3/2}

theorem isOpen_strip : IsOpen strip :=
  isOpen_lt continuous_re.abs continuous_const

theorem re_small {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    |y.re| ≤ 7/4 ∧ |(y-z).re| ≤ 7/4 := by
  have hy' : |y.re| < 3/2 := hy
  have hz' : |z.re| < 1/4 := (abs_re_le_norm z).trans_lt hz
  refine ⟨by linarith, ?_⟩
  rw [sub_re]
  linarith [abs_sub y.re z.re]

theorem norm_factor_ge {w : ℂ} (hw : |w.re| ≤ 7/4) {s : ℝ} (hs : 3 ≤ s) :
    s/3 ≤ ‖(s:ℂ)-w‖ ∧ s/3 ≤ ‖(s:ℂ)+w‖ := by
  have h₁ := (le_abs_self _).trans (abs_re_le_norm ((s:ℂ)-w))
  have h₂ := (le_abs_self _).trans (abs_re_le_norm ((s:ℂ)+w))
  simp only [sub_re, add_re, ofReal_re] at h₁ h₂
  constructor <;> linarith [le_abs_self w.re, neg_le_abs w.re]

theorem norm_factor_scale {y w : ℂ} (hw : |w.re| ≤ 7/4) (hd : ‖y-w‖ ≤ 1/4)
    {s : ℝ} (hs : 3 ≤ s) :
    max s (1+‖y‖) / 4 ≤ ‖(s:ℂ)-w‖ ∧ max s (1+‖y‖) / 4 ≤ ‖(s:ℂ)+w‖ := by
  obtain ⟨ha, hb⟩ := norm_factor_ge hw hs
  have hy : ‖y‖ ≤ 2 + |w.im| := by
    have h₁ : ‖y‖ ≤ ‖y-w‖ + ‖w‖ := by simpa using norm_add_le (y-w) w
    have h₂ := norm_le_abs_re_add_abs_im w
    linarith
  have hima : |w.im| ≤ ‖(s:ℂ)-w‖ := by
    simpa [sub_im] using abs_im_le_norm ((s:ℂ)-w)
  have himb : |w.im| ≤ ‖(s:ℂ)+w‖ := by
    simpa [add_im] using abs_im_le_norm ((s:ℂ)+w)
  constructor <;> apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr <;>
    apply max_le <;> linarith

theorem phi_lower {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4)
    {s : ℝ} (hs : 3 ≤ s) :
    s^2 * (max s (1+‖y‖))^4 / 1024 ≤ ‖phi s y z‖ := by
  obtain ⟨hy',hyz⟩ := re_small hy hz
  obtain ⟨h1,h2⟩ := norm_factor_scale hy' (by simp : ‖y-y‖ ≤ (1:ℝ)/4) hs
  obtain ⟨h3,h4⟩ := norm_factor_scale hyz (by simpa using hz.le : ‖y-(y-z)‖ ≤ (1:ℝ)/4) hs
  have hzr : |z.re| < 1/4 := (abs_re_le_norm z).trans_lt hz
  have ha := (le_abs_self _).trans (abs_re_le_norm ((s:ℂ)-z))
  have hb := (le_abs_self _).trans (abs_re_le_norm ((s:ℂ)+z))
  simp only [sub_re, add_re, ofReal_re] at ha hb
  have h5 : s/2 ≤ ‖(s:ℂ)-z‖ := by linarith [le_abs_self z.re]
  have h6 : s/2 ≤ ‖(s:ℂ)+z‖ := by linarith [neg_le_abs z.re]
  let M := max s (1+‖y‖)
  change s^2*M^4/1024 ≤ _
  have hm : 0 ≤ M := (by linarith : (0:ℝ) ≤ s).trans (le_max_left _ _)
  rw [show s^2 * M^4 / 1024 = (M/4)*(M/4)*((s/2)*(s/2))*((M/4)*(M/4)) by ring]
  unfold phi
  simp only [norm_mul]
  gcongr

theorem phi_ne_strip {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4)
    {s : ℝ} (hs : 3 ≤ s) : phi s y z ≠ 0 := by
  have hp : 0 < s^2 * (max s (1+‖y‖))^4 / 1024 := by
    have hs' : 0 < s := by linarith
    have hm := hs'.trans_le (le_max_left s (1+‖y‖))
    positivity
  exact norm_pos_iff.mp (hp.trans_le (phi_lower hy hz hs))

theorem norm_factor_mono {k : ℝ} (hk : 1 ≤ k) {w : ℂ} (hw : |w.re| ≤ 7/4) :
    ‖(k:ℂ)-w‖ ≤ ‖((2*k+1:ℝ):ℂ)-w‖ ∧ ‖(k:ℂ)+w‖ ≤ ‖((2*k+1:ℝ):ℂ)+w‖ := by
  have h₁ : 0 ≤ (k+1)*(3*k+1-2*w.re) :=
    mul_nonneg (by linarith) (by linarith [le_abs_self w.re])
  have h₂ : 0 ≤ (k+1)*(3*k+1+2*w.re) :=
    mul_nonneg (by linarith) (by linarith [neg_le_abs w.re])
  constructor <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  · simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im]
    nlinarith only [h₁]
  · simp only [Complex.sq_norm, Complex.normSq_apply, add_re, ofReal_re, add_im, ofReal_im]
    nlinarith only [h₂]

theorem norm_factor_small {k : ℝ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1/4) :
    ‖(k:ℂ)-z‖ ≤ ‖((2*k+1:ℝ):ℂ)-z‖/2 ∧
      ‖(k:ℂ)+z‖ ≤ ‖((2*k+1:ℝ):ℂ)+z‖/2 := by
  have hk' : 0 ≤ k := by linarith
  have h1 := norm_sub_le (k:ℂ) z
  have h2 := norm_add_le (k:ℂ) z
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk'] at h1 h2
  have h3 := (le_abs_self _).trans (abs_re_le_norm (((2*k+1:ℝ):ℂ)-z))
  have h4 := (le_abs_self _).trans (abs_re_le_norm (((2*k+1:ℝ):ℂ)+z))
  simp only [sub_re, add_re, ofReal_re] at h3 h4
  have hz' := abs_re_le_norm z
  constructor <;> linarith [le_abs_self z.re, neg_le_abs z.re]

theorem norm_r_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) {k : ℝ} (hk : 1 ≤ k) :
    ‖r k y z‖ ≤ 1/4 := by
  obtain ⟨hy',hyz⟩ := re_small hy hz
  obtain ⟨h1,h2⟩ := norm_factor_mono hk hy'
  obtain ⟨h3,h4⟩ := norm_factor_mono hk hyz
  obtain ⟨h5,h6⟩ := norm_factor_small hk hz
  let s : ℝ := 2*k+1
  have hs : 3 ≤ s := by dsimp [s]; linarith
  have hk' : 0 ≤ 2*k := by positivity
  have hs' : 0 < s := by linarith
  have hsp : phi s y z ≠ 0 := phi_ne_strip hy hz hs
  have hr : ‖r k y z‖ = (2*k) * ‖phi k y z‖ / (s * ‖phi s y z‖) := by
    unfold r
    have ha : (2*(k:ℂ)) = ((2*k:ℝ):ℂ) := by push_cast; rfl
    have hb : (2*(k:ℂ)+1) = (s:ℂ) := by simp [s]
    rw [hb,ha]
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofNat,
      abs_of_nonneg (show 0≤k by linarith), abs_of_nonneg hs'.le]
    norm_num
  rw [hr]
  apply (div_le_iff₀ (mul_pos hs' (norm_pos_iff.mpr hsp))).2
  have h7 : 2*k ≤ s := by dsimp [s]; linarith
  have h8 :
      2*k * ‖phi k y z‖ ≤ s * (‖(s:ℂ)-y‖*‖(s:ℂ)+y‖*
         ((‖(s:ℂ)-z‖/2)*(‖(s:ℂ)+z‖/2))*
         (‖(s:ℂ)-(y-z)‖*‖(s:ℂ)+(y-z)‖)) := by
    unfold phi
    simp only [norm_mul]
    change _ ≤ s * _
    dsimp [s] at h7 ⊢
    gcongr
  exact h8.trans_eq (by unfold phi; simp only [norm_mul]; ring)

theorem norm_prod_complex {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, norm_mul, ih]

theorem norm_r_prod_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4)
    (n : ℕ) (m : ℝ) (hm : 1 ≤ m) :
    ‖∏ j ∈ Finset.range n, r ((j:ℂ)+(m:ℂ)) y z‖ ≤ (1/4:ℝ)^n := by
  rw [norm_prod_complex]
  have hterm (j : ℕ) : ‖r ((j:ℂ)+(m:ℂ)) y z‖ ≤ (1/4:ℝ) := by
    have h := norm_r_le hy hz (k := (j:ℝ)+m) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    push_cast at h
    exact h
  calc
    _ ≤ ∏ _j ∈ Finset.range n, (1/4:ℝ) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hterm j)
    _ = _ := by simp

noncomputable def V (n : ℕ) (y z : ℂ) : ℂ :=
  (4 / (3 * phi 3 y z)) * ∏ j ∈ Finset.range n, r ((j : ℂ) + 2) y z

theorem V_eq_U {y z : ℂ} (hp : phi 1 y z ≠ 0) (n : ℕ) : V n y z = U (n+1) y z := by
  unfold V U
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add]
  have h : (fun j : ℕ => r ((j:ℂ)+1+1) y z) = (fun j : ℕ => r ((j:ℂ)+2) y z) := by
    funext j
    congr 1
    ring
  rw [h]
  have h₁ : (2 / phi 1 y z) * r 1 y z = 4 / (3 * phi 3 y z) := by
    unfold r
    norm_num
    field_simp
    <;> ring
  rw [← h₁]
  ring

theorem norm_V_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (n : ℕ) :
    ‖V n y z‖ ≤ (2048 / (1+‖y‖)^4) * (1/4)^n := by
  have hφ : 9*(1+‖y‖)^4/1024 ≤ ‖phi 3 y z‖ := by
    have h := phi_lower hy hz (s := 3) (by norm_num)
    norm_num only [ofReal_ofNat] at h
    apply le_trans _ h
    gcongr
    exact le_max_right _ _
  have hp := phi_ne_strip hy hz (s := 3) (by norm_num)
  have hbase : ‖(4 / (3 * phi 3 y z) : ℂ)‖ ≤ 2048 / (1+‖y‖)^4 := by
    simp only [norm_div, norm_mul, norm_ofNat]
    apply (div_le_div_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hp)) (by positivity)).2
    let w : ℝ := (1+‖y‖)^4
    have hw : 0 ≤ w := by dsimp [w]; positivity
    change 9*w/1024 ≤ ‖phi 3 y z‖ at hφ
    change 4*w ≤ 2048*(3*‖phi 3 y z‖)
    linarith only [hφ,hw]
  unfold V
  rw [norm_mul]
  exact mul_le_mul hbase (norm_r_prod_le hy hz n 2 (by norm_num)) (norm_nonneg _) (by positivity)

theorem norm_P_le (n : ℕ) {y z : ℂ} (hz : ‖z‖ < 1/4) :
    ‖P (2*(n:ℂ)+1) y z‖ ≤ 1000 * ((n:ℝ)+1)^3 * (1+‖y‖)^2 := by
  let k : ℝ := (n:ℝ)+1
  let L : ℝ := 1+‖y‖
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg y]
  have ht : ‖2*(n:ℂ)+1‖ ≤ 2*k := by
    have h : (2*(n:ℂ)+1) = ((2*(n:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp [k]
    linarith
  have hδ : ‖y^2-y*z+z^2‖ ≤ L^2 := by
    calc
      _ ≤ ‖y^2-y*z‖+‖z^2‖ := norm_add_le _ _
      _ ≤ (‖y‖^2 + ‖y‖*‖z‖)+‖z‖^2 := by
        have h : ‖y^2-y*z‖ ≤ ‖y^2‖+‖y*z‖ := norm_sub_le _ _
        rw [Complex.norm_pow,norm_mul] at h
        exact add_le_add h (Complex.norm_pow z 2).le
      _ ≤ L^2 := by
        dsimp [L]
        nlinarith [norm_nonneg y, norm_nonneg z,
          mul_nonneg (norm_nonneg y) (show 0 ≤ 1-‖z‖ by linarith),
          mul_nonneg (norm_nonneg z) (show 0 ≤ 1-‖z‖ by linarith)]
  let a := 2*(n:ℂ)+1
  have hA : ‖3*a+1‖ ≤ 7*k := by
    have h := norm_add_le (3*a) (1:ℂ)
    simp only [norm_mul,norm_ofNat,norm_one] at h
    linarith
  have hB : ‖7*a^2+4*a+1-4*(y^2-y*z+z^2)‖ ≤ 100*k^2*L^2 := by
    calc
      _ ≤ (‖7*a^2+4*a‖+‖(1:ℂ)‖)+‖4*(y^2-y*z+z^2)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ 7*‖a‖^2+4*‖a‖+1+4*L^2 := by
        have h := norm_add_le (7*a^2) (4*a)
        simp only [norm_mul,Complex.norm_pow,norm_one,norm_ofNat] at h ⊢
        linarith
      _ ≤ 100*k^2*L^2 := by
        have hs : ‖a‖^2 ≤ (2*k)^2 := pow_le_pow_left₀ (norm_nonneg _) ht _
        have h₁ : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
        have h₂ : k^2 ≤ k^2*L^2 := by
          simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 2)) (sq_nonneg k)
        have h₃ : L^2 ≤ k^2*L^2 := by
          simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 2)) (sq_nonneg L)
        nlinarith
  change ‖P a y z‖ ≤ 1000 * k^3 * L^2
  unfold P
  rw [norm_mul]
  calc
    _ ≤ (7*k)*(100*k^2*L^2) := mul_le_mul hA hB (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ k^3*L^2 by positivity]

theorem summable_geom_poly (p : ℕ) : Summable (fun n : ℕ => ((n:ℝ)+1)^p*(1/4:ℝ)^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) p (r := 1/4) (by norm_num)
  have ht := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^p*(1/4:ℝ)^n) 1).mpr h
  have he (n : ℕ) : ((n:ℝ)+1)^p*(1/4:ℝ)^n =
      4*((((n+1:ℕ):ℝ)^p)*(1/4:ℝ)^(n+1)) := by push_cast; rw [pow_succ]; ring
  exact (ht.mul_left 4).congr (fun n => (he n).symm)

end Mo486518

/-! ## Periodic extension from the strip -/

namespace Mo486518
open Complex Filter Set
open scoped Topology

noncomputable def approach (y : ℂ) (n : ℕ) :=
  y + ((1/((n:ℝ)+1):ℝ):ℂ)*I

theorem approach_tendsto (y : ℂ) : Tendsto (approach y) atTop (𝓝 y) := by
  have h : Tendsto (fun n : ℕ => (1/((n:ℝ)+1):ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
  have h₁ : Tendsto (fun n : ℕ => ((1/((n:ℝ)+1):ℝ):ℂ)) atTop (𝓝 0) := by
    have ht := continuous_ofReal.continuousAt (x := (0:ℝ))
    simpa only [Function.comp_def, ofReal_zero] using ht.tendsto.comp h
  change Tendsto (fun n : ℕ => y + ((1/((n:ℝ)+1):ℝ):ℂ)*I) atTop (𝓝 y)
  simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := y)).add (h₁.mul_const I)

theorem approach_im_eventually {y z : ℂ} :
    ∀ᶠ n in atTop, (approach y n-z).im ≠ 0 := by
  by_cases h : (y-z).im = 0
  · refine Eventually.of_forall fun n => ?_
    have h' : y.im-z.im=0 := by simpa [sub_im] using h
    have he : (approach y n-z).im = 1/((n:ℝ)+1) := by
      simp only [approach, sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero]
      linarith
    rw [he]
    positivity
  · have hh := ((approach_tendsto y).sub tendsto_const_nhds (b := z))
    have hm : Tendsto (fun n => (approach y n-z).im) atTop (𝓝 (y-z).im) :=
      continuous_im.continuousAt.tendsto.comp hh
    exact hm.eventually (isOpen_ne.mem_nhds h)

theorem approach_good (y z : ℂ) (hz : ‖z‖ < 1) :
    ∀ᶠ n in atTop, Good (approach y n) z := by
  have h1 : ∀ᶠ n in atTop, (approach y n).im ≠ 0 := by
    simpa using (approach_im_eventually (y := y) (z := 0))
  filter_upwards [h1, approach_im_eventually (y := y) (z := z)] with n hn hn'
  exact ⟨hn,hn',hz⟩

noncomputable def center (y : ℂ) : ℂ :=
  y - 2 * (⌊(y.re+1)/2⌋ : ℤ)

theorem center_re (y : ℂ) : -1 ≤ (center y).re ∧ (center y).re < 1 := by
  let m : ℤ := ⌊(y.re+1)/2⌋
  have hlo : (m:ℝ) ≤ (y.re+1)/2 := Int.floor_le _
  have hhi : (y.re+1)/2 < (m:ℝ)+1 := Int.lt_floor_add_one _
  change -1 ≤ (y-2*(m:ℂ)).re ∧ (y-2*(m:ℂ)).re < 1
  norm_num [sub_re, mul_re]
  exact ⟨by linarith, by linarith⟩

theorem center_mem (y : ℂ) : center y ∈ strip := by
  have h := center_re y
  change |(center y).re| < 3/2
  exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem center_comp_eq {f : ℂ → ℂ}
    (hp : ∀ y : ℂ, y ∈ strip → y+2 ∈ strip → f (y+2) = f y)
    {y : ℂ} {m : ℤ} (hm : y-2*(m:ℂ) ∈ strip) :
    f (center y) = f (y-2*(m:ℂ)) := by
  let l : ℤ := ⌊(y.re+1)/2⌋
  let x : ℂ := center y
  let w : ℂ := y-2*(m:ℂ)
  have hx : -1 ≤ x.re ∧ x.re < 1 := center_re y
  have hw : -(3/2:ℝ) < w.re ∧ w.re < 3/2 := abs_lt.mp hm
  have hre : w.re - x.re = 2*((l:ℝ)-(m:ℝ)) := by
    dsimp [w,x,center,l]
    simp [sub_re, mul_re]
    ring
  have h₁ : (-2:ℝ) < ((l-m:ℤ):ℝ) := by push_cast; linarith [hx.2, hw.1]
  have h₂ : ((l-m:ℤ):ℝ) < 2 := by push_cast; linarith [hx.1, hw.2]
  have h₁' : (-2:ℤ) < l-m := by exact_mod_cast h₁
  have h₂' : l-m < (2:ℤ) := by exact_mod_cast h₂
  have hs : l=m ∨ l=m+1 ∨ m=l+1 := by omega
  change f x = f w
  rcases hs with h | h | h
  · congr 1
    change y-2*(l:ℂ) = y-2*(m:ℂ)
    rw [h]
  · have he : x+2=w := by
      change y-2*(l:ℂ)+2 = y-2*(m:ℂ)
      rw [h,Int.cast_add,Int.cast_one]
      ring
    rw [← he]
    exact (hp x (center_mem y) (he ▸ hm)).symm
  · have he : w+2=x := by
      change y-2*(m:ℂ)+2 = y-2*(l:ℂ)
      rw [h,Int.cast_add,Int.cast_one]
      ring
    rw [← he]
    exact hp w hm (he ▸ center_mem y)

theorem strip_const {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f strip)
    (hp : ∀ y : ℂ, y ∈ strip → y+2 ∈ strip → f (y+2) = f y)
    {C : ℝ} (hb : ∀ y ∈ strip, ‖f y‖ ≤ C) {y : ℂ} (hy : y ∈ strip) :
    f y = f 0 := by
  let g : ℂ → ℂ := fun w => f (center w)
  have hg : Differentiable ℂ g := by
    intro w
    let m : ℤ := ⌊(w.re+1)/2⌋
    have hm : w-2*(m:ℂ) ∈ strip := center_mem w
    have hdiff : DifferentiableAt ℂ (fun v : ℂ => f (v-2*(m:ℂ))) w :=
      (hd.differentiableAt (isOpen_strip.mem_nhds hm)).comp w
        (differentiableAt_id.sub_const _)
    have he : (fun v : ℂ => f (v-2*(m:ℂ))) =ᶠ[𝓝 w] g := by
      have hc : ContinuousAt (fun v : ℂ => v-2*(m:ℂ)) w := continuousAt_id.sub continuousAt_const
      filter_upwards [hc (isOpen_strip.mem_nhds hm)] with v hv
      exact (center_comp_eq hp hv).symm
    exact hdiff.congr_of_eventuallyEq he.symm
  have hbound : Bornology.IsBounded (range g) := by
    exact (Metric.isBounded_closedBall (x := (0:ℂ)) (r := C)).subset (by
      rintro _ ⟨w,rfl⟩
      simpa [g, Metric.mem_closedBall, dist_zero_right] using hb (center w) (center_mem w))
  have h : g y = g 0 := hg.apply_eq_apply_of_bounded hbound _ _
  have h0 : (0:ℂ) ∈ strip := by norm_num [strip]
  have hy' : y-2*((0:ℤ):ℂ) ∈ strip := by simpa using hy
  have h0' : 0-2*((0:ℤ):ℂ) ∈ strip := by simpa using h0
  simpa [g, center_comp_eq hp hy', center_comp_eq hp h0'] using h

end Mo486518

/-! ## The partial-fraction comparison and cancellation of the first term -/

namespace Mo486518
open Complex Set Filter
open scoped Topology

def delta (y z : ℂ) := y^2-y*z+z^2
def weight (y z : ℂ) := y*z*(y-z)

theorem norm_delta_le {y z : ℂ} (hz : ‖z‖ < 1/4) :
    ‖delta y z‖ ≤ (1+‖y‖)^2 := by
  unfold delta
  calc
    _ ≤ ‖y^2-y*z‖ + ‖z^2‖ := norm_add_le _ _
    _ ≤ (‖y‖^2+‖y‖*‖z‖)+‖z‖^2 := by
      have h : ‖y^2-y*z‖ ≤ ‖y^2‖+‖y*z‖ := norm_sub_le _ _
      rw [Complex.norm_pow,norm_mul] at h
      exact add_le_add h (Complex.norm_pow z 2).le
    _ ≤ _ := by
      nlinarith [norm_nonneg y, norm_nonneg z,
        mul_nonneg (norm_nonneg y) (show 0 ≤ 1-‖z‖ by linarith),
        mul_nonneg (norm_nonneg z) (show 0 ≤ 1-‖z‖ by linarith)]

theorem norm_weight_le {y z : ℂ} (hz : ‖z‖ < 1/4) :
    ‖weight y z‖ ≤ (1+‖y‖)^2 := by
  unfold weight
  simp only [norm_mul]
  have h := norm_sub_le y z
  have h' : ‖y-z‖ ≤ 1+‖y‖ := by linarith
  have h'' : ‖z‖ ≤ 1 := by linarith
  rw [pow_two, ← mul_one (1+‖y‖), mul_one]
  calc
    _ ≤ (1+‖y‖) * 1 * (1+‖y‖) := by gcongr <;> linarith [norm_nonneg y]
    _ = _ := by ring

noncomputable def vG (n : ℕ) (y z : ℂ) : ℂ :=
  V n y z * P (2*(n:ℂ)+3) y z

noncomputable def comp (s y z : ℂ) : ℂ :=
  weight y z * (32*(3*s^2-delta y z)/phi s y z)

theorem norm_vG_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (n : ℕ) :
    ‖vG n y z‖ ≤ (16384000 / (1+‖y‖)^2)*((n:ℝ)+1)^3*(1/4)^n := by
  let L : ℝ := 1+‖y‖
  have hL : 0 < L := by positivity
  have hP := norm_P_le (n+1) (y := y) hz
  have hc : 2*((n:ℂ)+1)+1 = 2*(n:ℂ)+3 := by ring
  push_cast at hP
  rw [hc] at hP
  unfold vG
  rw [norm_mul]
  have hn : (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ (2048/L^4*(1/4)^n)*(1000*((n:ℝ)+1+1)^3*L^2) :=
      mul_le_mul (norm_V_le hy hz n) hP (norm_nonneg _) (by positivity)
    _ ≤ (2048/L^4*(1/4)^n)*(1000*(2*((n:ℝ)+1))^3*L^2) := by gcongr
    _ = _ := by change _ = 16384000/L^2*((n:ℝ)+1)^3*(1/4)^n; field_simp; ring

theorem norm_weight_vG_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (n : ℕ) :
    ‖weight y z * vG n y z‖ ≤ 16384000 * ((n:ℝ)+1)^3*(1/4)^n := by
  let L : ℝ := 1+‖y‖
  have hL : 0 < L := by positivity
  rw [norm_mul]
  calc
    _ ≤ L^2*(16384000/L^2*((n:ℝ)+1)^3*(1/4)^n) :=
      mul_le_mul (norm_weight_le hz) (norm_vG_le hy hz n) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem norm_comp_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) {s : ℝ}
    (hs : 3 ≤ s) : ‖comp s y z‖ ≤ 131072 / s^2 := by
  let M := max s (1+‖y‖)
  have hs' : 0 < s := by linarith
  have hM : 0 < M := hs'.trans_le (le_max_left _ _)
  have h₁ : ‖weight y z‖ ≤ M^2 := (norm_weight_le hz).trans
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  have h₂ : ‖3*(s:ℂ)^2-delta y z‖ ≤ 4*M^2 := by
    have h := norm_sub_le (3*(s:ℂ)^2) (delta y z)
    simp only [norm_mul,Complex.norm_pow,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs'] at h
    have hδ := (norm_delta_le (y := y) hz).trans (pow_le_pow_left₀ (by positivity) (le_max_right s (1+‖y‖)) 2)
    have hm := pow_le_pow_left₀ hs'.le (le_max_left s (1+‖y‖)) 2
    linarith
  have hd : 0 < ‖phi s y z‖ := norm_pos_iff.mpr (phi_ne_strip hy hz hs)
  unfold comp
  simp only [norm_mul,norm_div,norm_ofNat]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ M^2*(32*(4*M^2)) := by gcongr
    _ = (131072 / s^2)*(s^2*M^4/1024) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (phi_lower hy hz hs) (by positivity)

theorem summable_comp_bound : Summable (fun n : ℕ => (131072 : ℝ)/(2*(n:ℝ)+3)^2) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.mul_left 131072)
  intro n
  push_cast
  rw [mul_one_div]
  gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem r_diffAt {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) {k : ℝ} (hk : 1 ≤ k) :
    DifferentiableAt ℂ (fun w => r (k:ℂ) w z) y := by
  have hs : 3 ≤ 2*k+1 := by linarith
  have hp := phi_ne_strip hy hz hs
  push_cast at hp
  have hne : (2*(k:ℂ)+1)*phi (2*(k:ℂ)+1) y z ≠ 0 := mul_ne_zero
    (by exact_mod_cast (show (2*k+1:ℝ) ≠ 0 by linarith)) hp
  have hf : DifferentiableAt ℂ (fun w => 2*(k:ℂ)*phi (k:ℂ) w z) y := by
    unfold phi
    fun_prop
  have hg : DifferentiableAt ℂ (fun w => (2*(k:ℂ)+1)*phi (2*(k:ℂ)+1) w z) y := by
    unfold phi
    fun_prop
  exact hf.div hg hne

theorem vG_diffAt {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (n : ℕ) :
    DifferentiableAt ℂ (fun w => vG n w z) y := by
  have hp : phi 3 y z ≠ 0 := by simpa using phi_ne_strip hy hz (s := 3) (by norm_num)
  unfold vG V
  apply DifferentiableAt.mul _ (by unfold P; fun_prop)
  apply DifferentiableAt.mul
  · have hd : DifferentiableAt ℂ (fun w => 3*phi 3 w z) y := by unfold phi; fun_prop
    exact (differentiableAt_const (4:ℂ)).div hd (mul_ne_zero (by norm_num) hp)
  · apply DifferentiableAt.fun_finsetProd
    intro j _
    have h := r_diffAt hy hz (k := (j:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    push_cast at h
    exact h

theorem comp_diffAt {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) {s : ℝ} (hs : 3 ≤ s) :
    DifferentiableAt ℂ (fun w => comp (s:ℂ) w z) y := by
  have h := phi_ne_strip hy hz hs
  unfold comp
  exact (by unfold weight; fun_prop : DifferentiableAt ℂ (fun w => weight w z) y).mul
    (DifferentiableAt.div (by unfold delta; fun_prop) (by unfold phi; fun_prop) h)

noncomputable def compTail (n : ℕ) (y z : ℂ) := comp (2*(n:ℂ)+3) y z

noncomputable def diff (y z : ℂ) : ℂ :=
  ∑' n : ℕ, (weight y z * vG n y z - compTail n y z)

noncomputable def majorant (n : ℕ) : ℝ :=
  16384000*((n:ℝ)+1)^3*(1/4)^n + 131072/(2*(n:ℝ)+3)^2

theorem summable_majorant : Summable majorant := by
  exact (((summable_geom_poly 3).mul_left 16384000).add summable_comp_bound).congr
    (fun n => by simp only [majorant, mul_assoc])

theorem norm_diff_term {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (n : ℕ) :
    ‖weight y z * vG n y z - compTail n y z‖ ≤ majorant n := by
  have h := norm_comp_le hy hz (s := 2*(n:ℝ)+3) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  push_cast at h
  exact (norm_sub_le _ _).trans (add_le_add (norm_weight_vG_le hy hz n) h)

theorem diff_differentiableOn {z : ℂ} (hz : ‖z‖ < 1/4) :
    DifferentiableOn ℂ (fun y => diff y z) strip := by
  unfold diff
  refine Complex.differentiableOn_tsum_of_summable_norm summable_majorant ?_ isOpen_strip
    (fun n _ hy => norm_diff_term hy hz n)
  intro n y hy
  have hc := comp_diffAt hy hz (s := 2*(n:ℝ)+3) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  push_cast at hc
  have hw : DifferentiableAt ℂ (fun w => weight w z) y := by unfold weight; fun_prop
  exact ((hw.mul (vG_diffAt hy hz n)).sub hc).differentiableWithinAt

theorem norm_diff_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    ‖diff y z‖ ≤ ∑' n, majorant n := by
  have h : Summable (fun n => ‖weight y z * vG n y z-compTail n y z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_diff_term hy hz) summable_majorant
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (norm_diff_term hy hz) summable_majorant)

theorem summable_vG {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    Summable (fun n => vG n y z) := by
  refine ((summable_geom_poly 3).mul_left (16384000/(1+‖y‖)^2)).of_norm_bounded ?_
  intro n
  simpa [mul_assoc] using norm_vG_le hy hz n

theorem vG_eq_G (n : ℕ) {y z : ℂ} (hp : phi 1 y z ≠ 0) :
    vG n y z = G (n+1) y z := by
  simp only [vG, G, V_eq_U hp, Nat.cast_succ]
  congr 2
  ring

theorem summable_G {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (hp : phi 1 y z ≠ 0) :
    Summable (fun n => G n y z) := by
  apply (summable_nat_add_iff 1).mp
  exact (summable_vG hy hz).congr (fun n => vG_eq_G n hp)

theorem S_split {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (hp : phi 1 y z ≠ 0) :
    S y z = G 0 y z + ∑' n, vG n y z := by
  have h := ((summable_vG hy hz).congr (fun n => vG_eq_G n hp)).hasSum
  rw [show (∑' n, G (n+1) y z) = (∑' n, vG n y z) from tsum_congr (fun n => (vG_eq_G n hp).symm)] at h
  have ht := ((hasSum_nat_add_iff (f := fun n => G n y z) 1).mp h).tsum_eq
  simpa [S, add_comm] using ht

def oddVal (n : ℕ) : ℂ := 2*(n:ℂ)+1

noncomputable def tPart (n : ℕ) (y : ℂ) : ℂ :=
  1/(oddVal n-y) - 1/(oddVal n+y)

noncomputable def T (y : ℂ) : ℂ := ∑' n, tPart n y

theorem tPart_eq (n : ℕ) {y : ℂ} (h₁ : oddVal n-y ≠ 0) (h₂ : oddVal n+y ≠ 0) :
    tPart n y = 2*y/((oddVal n-y)*(oddVal n+y)) := by
  unfold tPart
  field_simp
  ring

theorem lin_norm_ge {n : ℕ} {y : ℂ} (hn : ‖y‖ ≤ (n:ℝ)) :
    (n:ℝ)+1 ≤ ‖oddVal n-y‖ ∧ (n:ℝ)+1 ≤ ‖oddVal n+y‖ := by
  have h₁ := (le_abs_self _).trans (abs_re_le_norm (oddVal n-y))
  have h₂ := (le_abs_self _).trans (abs_re_le_norm (oddVal n+y))
  simp only [oddVal,sub_re,add_re,mul_re,natCast_re,natCast_im, 
    zero_mul,sub_zero,one_re] at h₁ h₂
  norm_num at h₁ h₂
  have hy := abs_re_le_norm y
  unfold oddVal
  constructor <;> linarith [le_abs_self y.re, neg_le_abs y.re]

theorem summable_tPart (y : ℂ) : Summable (fun n => tPart n y) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply (h.mul_left (2*‖y‖)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
  have hy : ‖y‖ ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  obtain ⟨h₁,h₂⟩ := lin_norm_ge hy
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [tPart_eq n (norm_pos_iff.mp (hp.trans_le h₁)) (norm_pos_iff.mp (hp.trans_le h₂))]
  simp only [norm_div,norm_mul,norm_ofNat,Nat.cast_add,Nat.cast_one]
  rw [mul_one_div]
  gcongr
  calc
    _ = (((n:ℝ)+1)*((n:ℝ)+1)) := by ring
    _ ≤ _ := by gcongr

theorem T_shift (y : ℂ) : T (y+2) = T y := by
  let L : ℕ → ℂ := fun n => 1/(oddVal n-2-y)+1/(oddVal n+y)
  have hL0 : L 0 = 0 := by
    simp only [L,oddVal,Nat.cast_zero,mul_zero,zero_add]
    rw [show (1:ℂ)-2-y = -(1+y) by ring]
    simp only [one_div, inv_neg, neg_add_cancel]
  have hdiff (n : ℕ) : tPart n (y+2)-tPart n y = L n-L (n+1) := by
    have h1 : oddVal n-(y+2) = oddVal n-2-y := by ring
    have h2 : oddVal n+(y+2) = oddVal (n+1)+y := by simp [oddVal]; ring
    have h3 : oddVal (n+1)-2-y = oddVal n-y := by simp [oddVal]; ring
    simp only [tPart,L,h1,h2,h3]
    abel
  have hfin (m : ℕ) :
      (∑ n ∈ Finset.range m, tPart n (y+2)) -
      (∑ n ∈ Finset.range m, tPart n y) = -L m := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    rw [Finset.sum_range_sub', hL0, zero_sub]
  have hconv (b : ℂ) : Tendsto (fun n : ℕ => 1/(oddVal n+b)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => 1/((n:ℝ)+1))
    · filter_upwards [eventually_ge_atTop ⌈‖b‖⌉₊] with n hn
      have hb : ‖b‖ ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [norm_div,norm_one]
      exact one_div_le_one_div_of_le (by positivity) (lin_norm_ge hb).2
    · simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
  have hlim : Tendsto L atTop (𝓝 0) := by
    have h₁ : (fun n : ℕ => 1/(oddVal n-2-y)) = fun n => 1/(oddVal n+(-2-y)) := by
      funext n
      congr 1
      ring
    have hm := hconv (-2-y)
    rw [← h₁] at hm
    simpa only [L,zero_add] using hm.add (hconv y)
  have hl := (summable_tPart (y+2)).hasSum.tendsto_sum_nat.sub
    (summable_tPart y).hasSum.tendsto_sum_nat
  simp_rw [hfin] at hl
  exact sub_eq_zero.mp (tendsto_nhds_unique hl (by simpa using hlim.neg))

theorem comp_eq_tPart {y z : ℂ} (h : Good y z) (n : ℕ) :
    comp (oddVal n) y z = 16*(tPart n y-tPart n z-tPart n (y-z)) := by
  let s : ℝ := 2*(n:ℝ)+1
  have hs : 1 ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : (s:ℂ) = oddVal n := by simp [s,oddVal]
  obtain ⟨h1,h2⟩ := lin_ne h.1 s
  obtain ⟨h3,h4⟩ := small_lin_ne h.2.2 hs
  obtain ⟨h5,h6⟩ := lin_ne h.2.1 s
  rw [hc] at h1 h2 h3 h4 h5 h6
  unfold comp weight delta phi
  rw [tPart_eq n h1 h2,tPart_eq n h3 h4,tPart_eq n h5 h6]
  field_simp
  ring

theorem first_eq {y z : ℂ} (hp : phi 1 y z ≠ 0) :
    weight y z * G 0 y z = comp (oddVal 0) y z := by
  simp only [G,U,Nat.cast_zero, mul_zero,zero_add,Finset.range_zero,Finset.prod_empty,mul_one,
    comp,oddVal,P,delta]
  field_simp
  ring

noncomputable def M (y z : ℂ) : ℂ := 16*(T y-T z-T (y-z))

theorem M_shift (y z : ℂ) : M (y+2) z = M y z := by
  unfold M
  rw [T_shift,show y+2-z=(y-z)+2 by ring,T_shift]

theorem compTail_eq_comp (n : ℕ) (y z : ℂ) :
    compTail n y z = comp (oddVal (n+1)) y z := by
  unfold compTail oddVal
  rw [Nat.cast_succ]
  congr 1
  ring

theorem summable_compTail {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    Summable (fun n => compTail n y z) := by
  refine summable_comp_bound.of_norm_bounded ?_
  intro n
  have h := norm_comp_le hy hz (s := 2*(n:ℝ)+3) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  push_cast at h
  exact h

theorem M_split {y z : ℂ} (hg : Good y z) (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    M y z = comp (oddVal 0) y z + ∑' n, compTail n y z := by
  have ht := (summable_compTail hy hz).congr (fun n => compTail_eq_comp n y z)
  have h := (hasSum_nat_add_iff (f := fun n => comp (oddVal n) y z) 1).mp ht.hasSum
  rw [show (∑' n, comp (oddVal (n+1)) y z) = ∑' n, compTail n y z from
    tsum_congr (fun n => (compTail_eq_comp n y z).symm)] at h
  have hi : (∑' n, comp (oddVal n) y z) = M y z := by
    simp_rw [comp_eq_tPart hg]
    have h₁ := (summable_tPart y).sub (summable_tPart z)
    rw [Summable.tsum_mul_left _ (h₁.sub (summable_tPart (y-z))),
      h₁.tsum_sub (summable_tPart (y-z)), (summable_tPart y).tsum_sub (summable_tPart z)]
    rfl
  rw [← hi,h.tsum_eq]
  simp [add_comm]

theorem diff_eq {y z : ℂ} (hg : Good y z) (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    diff y z = N y z - M y z := by
  have hp : phi 1 y z ≠ 0 := by simpa using phi_ne_good hg (s := 1) (by norm_num)
  unfold diff N
  rw [((summable_vG hy hz).mul_left _).tsum_sub (summable_compTail hy hz),
    (summable_vG hy hz).tsum_mul_left, S_split hy hz hp, M_split hg hy hz]
  change weight y z * (∑' n, vG n y z) - (∑' n, compTail n y z) =
    weight y z * (G 0 y z + ∑' n, vG n y z) -
      (comp (oddVal 0) y z + ∑' n, compTail n y z)
  rw [mul_add,first_eq hp]
  ring

end Mo486518

/-! ## Evaluation by Liouville’s theorem -/

namespace Mo486518
open Complex Set Filter
open scoped Topology

def PolynomialBound (f : ℕ → ℂ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖f n‖ ≤ C*((n:ℝ)+1)^d

theorem polynomialBound_const (a : ℂ) : PolynomialBound (fun _ => a) :=
  ⟨0,‖a‖,norm_nonneg _,fun _ => by simp⟩

theorem polynomialBound_nat : PolynomialBound (fun n : ℕ => (n:ℂ)) :=
  ⟨1,1,by norm_num,fun n => by simp⟩

theorem polynomialBound_add {f g : ℕ → ℂ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f n+g n) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨max d e,C+D,by positivity,?_⟩
  intro n
  have hn : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ C*((n:ℝ)+1)^d + D*((n:ℝ)+1)^e :=
      (norm_add_le _ _).trans (add_le_add (hf n) (hg n))
    _ ≤ C*((n:ℝ)+1)^(max d e) + D*((n:ℝ)+1)^(max d e) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_right _ _)) hD)
    _ = _ := by ring

theorem polynomialBound_sub {f g : ℕ → ℂ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f n-g n) := by
  obtain ⟨e,D,hD,hg⟩ := hg
  have hh : PolynomialBound (fun n => -g n) :=
    ⟨e,D,hD,fun n => by simpa using hg n⟩
  simpa only [sub_eq_add_neg] using polynomialBound_add hf hh

theorem polynomialBound_mul {f g : ℕ → ℂ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f n*g n) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,C*D,by positivity,?_⟩
  intro n
  rw [norm_mul,pow_add]
  exact (mul_le_mul (hf n) (hg n) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem polynomialBound_JQ (y z : ℂ) :
    PolynomialBound (fun n => J (2*(n:ℂ)+1-y) z * Q (2*(n:ℂ)+1-y) y z) := by
  have hx : PolynomialBound (fun n => (2*(n:ℂ)+1-y)) :=
    polynomialBound_sub
      (polynomialBound_add (polynomialBound_mul (polynomialBound_const 2) polynomialBound_nat)
        (polynomialBound_const 1)) (polynomialBound_const y)
  unfold J Q
  repeat' first
    | exact hx
    | exact polynomialBound_const _
    | apply polynomialBound_add
    | apply polynomialBound_sub
    | apply polynomialBound_mul

theorem polynomialBound_cert {y z : ℂ} (hg : Good y z) :
    PolynomialBound (fun n => cert (2*(n:ℂ)+1-y) y z) := by
  obtain ⟨d,C,hC,hQ⟩ := polynomialBound_JQ y z
  let c := (2*|y.im|)*(2*|(y-z).im|)* (|y.im| * |(y-z).im|)
  have hc : 0 < c := by
    dsimp [c]
    have h1 := abs_pos.mpr hg.1
    have h2 := abs_pos.mpr hg.2.1
    positivity
  refine ⟨d,C/c,by positivity,?_⟩
  intro n
  let x : ℂ := 2*(n:ℂ)+1-y
  have h1 : 2*|y.im| ≤ ‖x-y-1‖ := by
    have h := abs_im_le_norm (x-y-1)
    have he : (x-y-1).im = -2*y.im := by norm_num [x,sub_im,add_im,mul_im] <;> ring
    simpa [he,abs_mul] using h
  have h2 : 2*|(y-z).im| ≤ ‖x-y+2*z-1‖ := by
    have h := abs_im_le_norm (x-y+2*z-1)
    have he : (x-y+2*z-1).im = -2*(y-z).im := by norm_num [x,sub_im,add_im,mul_im] <;> ring
    simpa [he,abs_mul] using h
  have h3 : |y.im| ≤ ‖x+2*y+2‖ := by
    have h := abs_im_le_norm (x+2*y+2)
    have he : (x+2*y+2).im = y.im := by norm_num [x,sub_im,add_im,mul_im] <;> ring
    simpa [he] using h
  have h4 : |(y-z).im| ≤ ‖x+2*y-z+2‖ := by
    have h := abs_im_le_norm (x+2*y-z+2)
    have he : (x+2*y-z+2).im = (y-z).im := by norm_num [x,sub_im,add_im,mul_im] <;> ring
    simpa [he] using h
  have hden : c ≤ ‖B x y z * D x y z‖ := by
    unfold B D
    simp only [norm_mul]
    dsimp [c]
    exact mul_le_mul
      (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
      (mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _))
      (by positivity) (by positivity)
  change ‖cert x y z‖ ≤ _
  calc
    ‖cert x y z‖ = ‖J x z * Q x y z‖ / ‖B x y z * D x y z‖ := norm_div _ _
    _ ≤ (C*((n:ℝ)+1)^d) / ‖B x y z * D x y z‖ :=
      div_le_div_of_nonneg_right (hQ n) (norm_nonneg _)
    _ ≤ (C*((n:ℝ)+1)^d)/c := div_le_div_of_nonneg_left (by positivity) hc hden
    _ = _ := (div_mul_eq_mul_div _ _ _).symm

theorem norm_U_le {y z : ℂ} (hy : y ∈ strip) (hz : ‖z‖ < 1/4) (n : ℕ) :
    ‖U n y z‖ ≤ ‖(2/phi 1 y z : ℂ)‖*(1/4)^n := by
  unfold U
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [ofReal_one] using norm_r_prod_le hy hz n 1 (by norm_num)

theorem F_limit {y z : ℂ} (hg : Good y z) (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    Tendsto (fun n => F n y z) atTop (𝓝 0) := by
  obtain ⟨d,C,hC,hf⟩ := polynomialBound_cert hg
  apply Summable.tendsto_atTop_zero
  refine ((summable_geom_poly d).mul_left (‖(2/phi 1 y z : ℂ)‖*C)).of_norm_bounded ?_
  intro n
  unfold F
  rw [norm_mul]
  exact (mul_le_mul (norm_U_le hy hz n) (hf n) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem diff_shift_good {y z : ℂ} (hg : Good y z) (hy : y ∈ strip)
    (hy' : y+2 ∈ strip) (hz : ‖z‖ < 1/4) : diff (y+2) z = diff y z := by
  have hg' := good_add_two hg
  have hp : phi 1 y z ≠ 0 := by simpa using phi_ne_good hg (s := 1) (by norm_num)
  have hp' : phi 1 (y+2) z ≠ 0 := by simpa using phi_ne_good hg' (s := 1) (by norm_num)
  rw [diff_eq hg' hy' hz,diff_eq hg hy hz,
    N_shift_of_summable hg (summable_G hy hz hp) (summable_G hy' hz hp') (F_limit hg hy hz),
    M_shift]

theorem diff_shift {z : ℂ} (hz : ‖z‖ < 1/4) (y : ℂ)
    (hy : y ∈ strip) (hy' : y+2 ∈ strip) : diff (y+2) z = diff y z := by
  have hA := approach_tendsto y
  have hB : Tendsto (fun n => approach y n+2) atTop (𝓝 (y+2)) :=
    hA.add tendsto_const_nhds
  have h₁ := (diff_differentiableOn hz).differentiableAt (isOpen_strip.mem_nhds hy)
  have h₂ := (diff_differentiableOn hz).differentiableAt (isOpen_strip.mem_nhds hy')
  have h₁' : Tendsto (fun n => diff (approach y n) z) atTop (𝓝 (diff y z)) :=
    h₁.continuousAt.tendsto.comp hA
  have h₂' : Tendsto (fun n => diff (approach y n+2) z) atTop (𝓝 (diff (y+2) z)) :=
    h₂.continuousAt.tendsto.comp hB
  have he : (fun n => diff (approach y n+2) z) =ᶠ[atTop] fun n => diff (approach y n) z := by
    filter_upwards [approach_good y z (by linarith), hA.eventually (isOpen_strip.mem_nhds hy),
      hB.eventually (isOpen_strip.mem_nhds hy')] with n h h' h''
    exact diff_shift_good h h' h'' hz
  exact tendsto_nhds_unique (h₂'.congr' he) h₁'

theorem diff_zero_left (z : ℂ) : diff 0 z = 0 := by
  simp [diff,weight,compTail,comp]

theorem N_eq_M {y z : ℂ} (hg : Good y z) (hy : y ∈ strip) (hz : ‖z‖ < 1/4) :
    N y z = M y z := by
  have h := strip_const (diff_differentiableOn hz) (diff_shift hz)
    (fun _ h => norm_diff_le h hz) hy
  rw [diff_eq hg hy hz,diff_zero_left] at h
  exact sub_eq_zero.mp h

end Mo486518

/-! ## Differentiation of the two specialized series -/

namespace Mo486518
open Complex Set Filter
open scoped Topology

noncomputable def rr (k t : ℝ) : ℝ :=
  (2*k/(2*k+1)) * ((k^6-t)/((2*k+1)^6-t))

noncomputable def dr (k t : ℝ) : ℝ :=
  (2*k/(2*k+1)) * ((k^6-(2*k+1)^6)/((2*k+1)^6-t)^2)

noncomputable def ur (n : ℕ) (t : ℝ) : ℝ :=
  (2/(1-t)) * ∏ j ∈ Finset.range n, rr ((j:ℝ)+1) t

noncomputable def du : ℕ → ℝ → ℝ
  | 0, t => 2/(1-t)^2
  | n+1, t => du n t * rr ((n:ℝ)+1) t + ur n t * dr ((n:ℝ)+1) t

def pr (n : ℕ) : ℝ :=
  (3*(2*(n:ℝ)+1)+1)*(7*(2*(n:ℝ)+1)^2+4*(2*(n:ℝ)+1)+1)

noncomputable def gr (n : ℕ) (t : ℝ) : ℝ := ur n t * pr n

noncomputable def dg (n : ℕ) (t : ℝ) : ℝ := du n t * pr n

def sr (n : ℕ) : ℝ := 2*(n:ℝ)+1

noncomputable def cr (n : ℕ) (t : ℝ) : ℝ := 96*(sr n)^2/((sr n)^6-t)

noncomputable def dc (n : ℕ) (t : ℝ) : ℝ := 96*(sr n)^2/((sr n)^6-t)^2

theorem ur_succ (n : ℕ) (t : ℝ) :
    ur (n+1) t = ur n t * rr ((n:ℝ)+1) t := by
  simp [ur,Finset.prod_range_succ,mul_assoc]

theorem denom_positive {s t : ℝ} (hs : 1 ≤ s) (ht : |t| < 1/2) :
    0 < s^6-t := by
  have h := one_le_pow₀ hs (n := 6)
  linarith [le_abs_self t]

theorem dr_is_deriv {k t : ℝ} (hk : 1 ≤ k) (ht : |t| < 1/2) :
    HasDerivAt (rr k) (dr k t) t := by
  have hn := (hasDerivAt_id' t).const_sub (k^6)
  have hd := (hasDerivAt_id' t).const_sub ((2*k+1)^6)
  have he := denom_positive (s := 2*k+1) (by linarith) ht
  have h := (hn.div hd (ne_of_gt he)).const_mul (2*k/(2*k+1))
  have heq : (2*k/(2*k+1)) * ((-1)*((2*k+1)^6-t) - (k^6-t)*(-1)) /
      (((2*k+1)^6-t)^2) = dr k t := by unfold dr; ring
  have heq' : (2*k/(2*k+1)) * (((-1)*((2*k+1)^6-t) - (k^6-t)*(-1)) /
      (((2*k+1)^6-t)^2)) = dr k t := by rw [← mul_div_assoc]; exact heq
  change HasDerivAt (rr k) _ t at h
  rw [heq'] at h
  exact h

theorem base_deriv {t : ℝ} (ht : |t| < 1/2) :
    HasDerivAt (fun v : ℝ => 2/(1-v)) (2/(1-t)^2) t := by
  have hd := (hasDerivAt_id' t).const_sub 1
  have hp : 1-t ≠ 0 := by linarith [le_abs_self t]
  have hh := (hasDerivAt_const t (2:ℝ)).div hd hp
  change HasDerivAt (fun v : ℝ => 2/(1-v)) _ t at hh
  simpa only [zero_mul,mul_neg,mul_one,zero_sub,neg_neg] using hh

theorem du_is_deriv (n : ℕ) {t : ℝ} (ht : |t| < 1/2) :
    HasDerivAt (ur n) (du n t) t := by
  induction n with
  | zero =>
    rw [show ur 0 = fun v : ℝ => 2/(1-v) by funext v; simp [ur]]
    exact base_deriv ht
  | succ n ih =>
    have hk : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show ur (n+1) = (fun v => ur n v*rr ((n:ℝ)+1) v) by funext v; exact ur_succ n v]
    exact ih.mul (dr_is_deriv hk ht)

theorem dg_is_deriv (n : ℕ) {t : ℝ} (ht : |t| < 1/2) :
    HasDerivAt (gr n) (dg n t) t :=
  (du_is_deriv n ht).mul_const (pr n)

theorem dc_is_deriv (n : ℕ) {t : ℝ} (ht : |t| < 1/2) :
    HasDerivAt (cr n) (dc n t) t := by
  have hs : 1 ≤ sr n := by dsimp [sr]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := (hasDerivAt_id' t).const_sub ((sr n)^6)
  have hp := denom_positive hs ht
  have hh := (hasDerivAt_const t (96*(sr n)^2)).div hd hp.ne'
  change HasDerivAt (cr n) _ t at hh
  unfold dc
  simpa only [zero_mul,mul_neg,mul_one,zero_sub,neg_neg] using hh

theorem denom_lb {s t : ℝ} (hs : 1 ≤ s) (ht : |t| < 1/2) :
    s^6/2 ≤ s^6-t := by
  have h := one_le_pow₀ hs (n := 6)
  linarith [le_abs_self t]

theorem abs_rr_le {k t : ℝ} (hk : 1 ≤ k) (ht : |t| < 1/2) :
    |rr k t| ≤ 1/4 := by
  let s := 2*k+1
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by linarith
  have hsp := denom_positive hs ht
  have hbase : 2*k/s ≤ 1 := (div_le_one hs0).mpr (by dsimp [s]; linarith)
  have hn : |k^6-t| ≤ 2*k^6 := by
    have h₁ := abs_sub (k^6) t
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ k^6)] at h₁
    linarith [one_le_pow₀ hk (n := 6)]
  have hden : 32*k^6 ≤ s^6-t := by
    have he := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*k) (show 2*k ≤ s by dsimp [s]; linarith) 6
    rw [mul_pow,show (2:ℝ)^6=64 by norm_num] at he
    linarith [denom_lb hs ht]
  change |2*k/s * ((k^6-t)/(s^6-t))| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*k/s), abs_div, abs_of_pos hsp]
  calc
    _ ≤ 1*(2*k^6/(s^6-t)) := by gcongr
    _ ≤ 1/4 := by
      rw [one_mul]
      apply (div_le_iff₀ hsp).mpr
      nlinarith only [hden,show 0 ≤ k^6 by positivity]

theorem abs_dr_le {k t : ℝ} (hk : 1 ≤ k) (ht : |t| < 1/2) :
    |dr k t| ≤ 4 := by
  let s := 2*k+1
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by linarith
  have hsp := denom_positive hs ht
  have hbase : 2*k/s ≤ 1 := (div_le_one hs0).mpr (by dsimp [s]; linarith)
  have hks : k^6 ≤ s^6 := pow_le_pow_left₀ hk0.le (by dsimp [s]; linarith) _
  have hn : |k^6-s^6| ≤ s^6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hks)]
    linarith [show 0 ≤ k^6 by positivity]
  have hden := pow_le_pow_left₀ (by positivity : 0 ≤ s^6/2) (denom_lb hs ht) 2
  have hs6 : 1 ≤ s^6 := one_le_pow₀ hs
  have hs6' : s^6 ≤ (s^6)^2 := by nlinarith [sq_nonneg (s^6-1)]
  change |2*k/s * ((k^6-s^6)/(s^6-t)^2)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*k/s), abs_div,
    abs_of_nonneg (sq_nonneg (s^6-t))]
  calc
    _ ≤ 1*(s^6/(s^6-t)^2) := by gcongr
    _ ≤ 4 := by
      rw [one_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hden, hs6']

theorem abs_ur_le {t : ℝ} (ht : |t| < 1/2) (n : ℕ) : |ur n t| ≤ 4*(1/4)^n := by
  induction n with
  | zero =>
    simp only [ur,Finset.range_zero,Finset.prod_empty,mul_one,pow_zero]
    have h : 0 < 1-t := by linarith [le_abs_self t]
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ h).mpr (by linarith [le_abs_self t])
  | succ n ih =>
    rw [ur_succ,abs_mul,pow_succ]
    have hk : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_le_mul ih (abs_rr_le hk ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem abs_du_le {t : ℝ} (ht : |t| < 1/2) (n : ℕ) :
    |du n t| ≤ 64*((n:ℝ)+1)*(1/4)^n := by
  induction n with
  | zero =>
    simp only [du,Nat.cast_zero,zero_add,pow_zero,mul_one]
    have h : 1/2 ≤ 1-t := by linarith [le_abs_self t]
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 2
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < (1-t)^2)).mpr
    linarith
  | succ n ih =>
    have hk : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [du]
    calc
      _ ≤ |du n t| * |rr ((n:ℝ)+1) t| + |ur n t| * |dr ((n:ℝ)+1) t| := by
        simpa only [abs_mul] using abs_add_le (du n t * rr ((n:ℝ)+1) t) (ur n t * dr ((n:ℝ)+1) t)
      _ ≤ (64*((n:ℝ)+1)*(1/4)^n)*(1/4) + (4*(1/4)^n)*4 :=
        add_le_add (mul_le_mul ih (abs_rr_le hk ht) (abs_nonneg _) (by positivity))
          (mul_le_mul (abs_ur_le ht n) (abs_dr_le hk ht) (abs_nonneg _) (by positivity))
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem abs_pr_le (n : ℕ) : |pr n| ≤ 1000*((n:ℝ)+1)^3 := by
  have h := norm_P_le n (y := (0:ℂ)) (z := 0) (by norm_num)
  have hP : P (2*(n:ℂ)+1) 0 0 = (pr n : ℂ) := by
    unfold P pr
    push_cast
    ring
  rw [hP,Complex.norm_real] at h
  simpa using h

theorem norm_dg_le (n : ℕ) {t : ℝ} (ht : |t| < 1/2) :
    ‖dg n t‖ ≤ 64000*((n:ℝ)+1)^4*(1/4)^n := by
  rw [Real.norm_eq_abs,dg,abs_mul]
  exact (mul_le_mul (abs_du_le ht n) (abs_pr_le n) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_gr (t : ℝ) (ht : |t| < 1/2) : Summable (fun n => gr n t) := by
  refine ((summable_geom_poly 3).mul_left 4000).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs,gr,abs_mul]
  exact (mul_le_mul (abs_ur_le ht n) (abs_pr_le n) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_dg (t : ℝ) (ht : |t| < 1/2) : Summable (fun n => dg n t) := by
  refine ((summable_geom_poly 4).mul_left 64000).of_norm_bounded ?_
  intro n
  simpa [mul_assoc] using norm_dg_le n ht

theorem norm_cr_le (n : ℕ) {t : ℝ} (ht : |t| < 1/2) :
    ‖cr n t‖ ≤ 192/((n:ℝ)+1)^2 := by
  have hn : (n:ℝ)+1 ≤ sr n := by dsimp [sr]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 1 ≤ sr n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs' : 0 < sr n := by linarith
  have hd := denom_positive hs ht
  rw [Real.norm_eq_abs, cr, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 96*(sr n)^2/((sr n)^6/2) := by gcongr; exact denom_lb hs ht
    _ = 192/(sr n)^4 := by field_simp; ring
    _ ≤ _ := by
      gcongr
      calc
        ((n:ℝ)+1)^2 ≤ (sr n)^2 := pow_le_pow_left₀ (by positivity) hn _
        _ ≤ _ := pow_le_pow_right₀ hs (by norm_num)

theorem norm_dc_le (n : ℕ) {t : ℝ} (ht : |t| < 1/2) :
    ‖dc n t‖ ≤ 384/((n:ℝ)+1)^2 := by
  have hn : (n:ℝ)+1 ≤ sr n := by dsimp [sr]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 1 ≤ sr n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs' : 0 < sr n := by linarith
  have hd := denom_positive hs ht
  rw [Real.norm_eq_abs, dc, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 96*(sr n)^2/((sr n)^6/2)^2 := by gcongr; exact denom_lb hs ht
    _ = 384/(sr n)^10 := by field_simp; ring
    _ ≤ _ := by
      gcongr
      calc
        ((n:ℝ)+1)^2 ≤ (sr n)^2 := pow_le_pow_left₀ (by positivity) hn _
        _ ≤ _ := pow_le_pow_right₀ hs (by norm_num)

theorem summable_recip_bound (C : ℝ) : Summable (fun n : ℕ => C/((n:ℝ)+1)^2) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact (h.mul_left C).congr (fun n => by
    rw [Nat.cast_succ,mul_one_div])

theorem summable_cr (t : ℝ) (ht : |t| < 1/2) : Summable (fun n => cr n t) :=
  (summable_recip_bound 192).of_norm_bounded (fun n => norm_cr_le n ht)

theorem gr_series_deriv :
    HasDerivAt (fun t => ∑' n, gr n t) (∑' n, dg n 0) 0 := by
  let B : Set ℝ := Metric.ball 0 (1/2)
  have h0 : (0:ℝ) ∈ B := by simp [B]
  have hnorm {t : ℝ} (ht : t ∈ B) : |t| < 1/2 := by
    simpa [B,Metric.mem_ball,Real.dist_eq] using ht
  refine hasDerivAt_tsum_of_isPreconnected ((summable_geom_poly 4).mul_left 64000)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n _ ht => dg_is_deriv n (hnorm ht)) ?_ h0 (summable_gr 0 (by norm_num)) h0
  intro n t ht
  simpa [mul_assoc] using norm_dg_le n (hnorm ht)

theorem cr_series_deriv :
    HasDerivAt (fun t => ∑' n, cr n t) (∑' n, dc n 0) 0 := by
  let B : Set ℝ := Metric.ball 0 (1/2)
  have h0 : (0:ℝ) ∈ B := by simp [B]
  have hnorm {t : ℝ} (ht : t ∈ B) : |t| < 1/2 := by
    simpa [B,Metric.mem_ball,Real.dist_eq] using ht
  exact hasDerivAt_tsum_of_isPreconnected (summable_recip_bound 384)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun n _ ht => dc_is_deriv n (hnorm ht))
    (fun n _ ht => norm_dc_le n (hnorm ht)) h0 (summable_cr 0 (by norm_num)) h0

end Mo486518

/-! ## Specialization to the sixth powers -/

namespace Mo486518
open Complex Set Filter
open scoped Topology

noncomputable def lambda : ℂ := (1+(Real.sqrt 3:ℂ)*Complex.I)/2

theorem lambda_re : lambda.re = 1/2 := by
  rw [show lambda=(1/2:ℂ)+((Real.sqrt 3/2:ℝ):ℂ)*Complex.I by unfold lambda; push_cast; ring]
  norm_num [add_re,mul_re,div_re]

theorem lambda_im : lambda.im = Real.sqrt 3/2 := by
  rw [show lambda=(1/2:ℂ)+((Real.sqrt 3/2:ℝ):ℂ)*Complex.I by unfold lambda; push_cast; ring]
  norm_num [add_im,mul_im,div_im]

theorem lambda_poly : lambda^2-lambda+1=0 := by
  have h : (Real.sqrt 3:ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold lambda
  have hi := Complex.I_sq
  have he : (Real.sqrt 3:ℂ)^2 * Complex.I^2 = -3 := by rw [h,hi]; norm_num
  linear_combination (1/4:ℂ) * he

theorem lambda_norm : ‖lambda‖ = 1 := by
  have h : ‖lambda‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,lambda_re,lambda_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [norm_nonneg lambda, sq_nonneg (‖lambda‖-1)]

theorem delta_spec (y : ℂ) : delta y (lambda*y) = 0 := by
  unfold delta
  linear_combination y^2 * lambda_poly

theorem phi_spec (s y : ℂ) : phi s y (lambda*y) = s^6-y^6 := by
  have hsum : lambda^2+(1-lambda)^2 = -1 := by
    linear_combination 2*lambda_poly
  have hprod : lambda*(1-lambda)=1 := by
    linear_combination -lambda_poly
  calc
    _ = (s^2-y^2)*(s^4-(lambda^2+(1-lambda)^2)*s^2*y^2+
        (lambda*(1-lambda))^2*y^4) := by unfold phi; ring
    _ = _ := by rw [hsum,hprod]; ring

theorem sixth_root_special (t : ℝ) (hl : -(1/4:ℝ)^6 < t) (hh : t < 0) :
    ∃ y : ℂ, Good y (lambda*y) ∧ y ∈ strip ∧ ‖lambda*y‖ < 1/4 ∧
      lambda*y ≠ 0 ∧ y^6 = (t:ℂ) := by
  let a : ℝ := (-t)^(1/6:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have h6 : a^6 = -t := by
    unfold a
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0≤-t)]
    norm_num
  have ha' : a < 1/4 := by
    by_contra! h
    have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) h 6
    rw [h6] at hh'
    linarith
  let y : ℂ := (a:ℂ)*Complex.I
  have hy : y.im=a := by simp [y,mul_im]
  have hyr : y.re=0 := by simp [y,mul_re]
  have hmul : (lambda*y).im = lambda.re*y.im+lambda.im*y.re := mul_im _ _
  have hyz : (y-lambda*y).im=a/2 := by rw [sub_im,hmul,lambda_re,hy,hyr]; ring
  have hn : ‖lambda*y‖=a := by
    simp [norm_mul,lambda_norm,y,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  refine ⟨y,⟨by rw [hy]; exact ha.ne',by rw [hyz]; positivity, by linarith⟩,?_ ,hn.trans_lt ha',?_ ,?_⟩
  · change |y.re| < 3/2
    rw [hyr]
    norm_num
  · exact norm_pos_iff.mp (hn.symm ▸ ha)
  · have hI : Complex.I^6 = -1 := by
      calc
        _ = (Complex.I^2)^3 := by rw [← pow_mul]
        _ = _ := by rw [I_sq]; norm_num
    unfold y
    rw [mul_pow,hI,← ofReal_pow,h6,ofReal_neg,neg_mul_neg, mul_one]

theorem r_spec (k t : ℝ) {y : ℂ} (h : y^6=(t:ℂ)) :
    r (k:ℂ) y (lambda*y) = (rr k t:ℂ) := by
  unfold r rr
  rw [phi_spec,phi_spec,h]
  push_cast
  rw [div_mul_div_comm]

theorem G_spec (n : ℕ) (t : ℝ) {y : ℂ} (h : y^6=(t:ℂ)) :
    G n y (lambda*y) = (gr n t:ℂ) := by
  have hu : U n y (lambda*y) = (ur n t:ℂ) := by
    unfold U ur
    rw [phi_spec,h]
    push_cast
    simp only [one_pow]
    have hprod : (∏ j ∈ Finset.range n, r ((j:ℂ)+1) y (lambda*y)) =
        ∏ j ∈ Finset.range n, (rr ((j:ℝ)+1) t:ℂ) := by
      apply Finset.prod_congr rfl
      intro j _
      simpa only [ofReal_add,ofReal_natCast,ofReal_one] using r_spec ((j:ℝ)+1) t h
    rw [hprod]
  have hp : P (2*(n:ℂ)+1) y (lambda*y) = (pr n:ℂ) := by
    change (3*(2*(n:ℂ)+1)+1)*(7*(2*(n:ℂ)+1)^2+4*(2*(n:ℂ)+1)+1-
      4*delta y (lambda*y)) = _
    rw [delta_spec]
    simp only [mul_zero,sub_zero]
    unfold pr
    push_cast
    rfl
  simp only [G,gr,ofReal_mul,hu,hp]

theorem comp_spec (n : ℕ) (t : ℝ) {y : ℂ} (h : y^6=(t:ℂ)) :
    comp (oddVal n) y (lambda*y) = weight y (lambda*y) * (cr n t:ℂ) := by
  unfold comp
  rw [delta_spec,sub_zero,phi_spec,h]
  unfold cr sr oddVal
  push_cast
  ring

theorem M_tsum_comp {y z : ℂ} (hg : Good y z) :
    M y z = ∑' n, comp (oddVal n) y z := by
  simp_rw [comp_eq_tPart hg]
  have h₁ := (summable_tPart y).sub (summable_tPart z)
  rw [Summable.tsum_mul_left _ (h₁.sub (summable_tPart (y-z))),
    h₁.tsum_sub (summable_tPart (y-z)), (summable_tPart y).tsum_sub (summable_tPart z)]
  rfl

theorem generation_real {t : ℝ} (htl : -(1/4:ℝ)^6 < t) (htr : t < 0) :
    (∑' n, gr n t) = ∑' n, cr n t := by
  have ht : |t| < 1/2 := by rw [abs_of_neg htr]; norm_num at htl ⊢; linarith
  obtain ⟨y,hg,hy,hz,hz0,hty⟩ := sixth_root_special t htl htr
  let z := lambda*y
  have hne : weight y z ≠ 0 := mul_ne_zero (mul_ne_zero (of_im_ne hg.1) hz0) (of_im_ne hg.2.1)
  have hm := N_eq_M hg hy hz
  change weight y z * S y z = M y z at hm
  rw [M_tsum_comp hg,tsum_congr (fun n => comp_spec n t hty)] at hm
  have hc : Summable (fun n => (cr n t:ℂ)) := (summable_cr t ht).map Complex.ofRealHom Complex.continuous_ofReal
  rw [hc.tsum_mul_left,← Complex.ofReal_tsum] at hm
  have hS : S y z = ((∑' n, gr n t : ℝ):ℂ) := by
    unfold S
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => G_spec n t hty)
  rw [hS] at hm
  exact_mod_cast mul_left_cancel₀ hne hm

theorem sum_derivatives :
    (∑' n, dg n 0) = ∑' n, dc n 0 := by
  let c : ℝ := (1/4)^6
  let a : ℝ → ℝ := fun t => ∑' n, gr n t
  let b : ℝ → ℝ := fun t => ∑' n, cr n t
  have hc : 0 < c := by positivity
  have hI : (0:ℝ) ∈ closure (Ioo (-c) 0) := by
    rw [closure_Ioo (by linarith)]
    simp [hc.le]
  haveI : NeBot (𝓝[Ioo (-c) 0] (0:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hI
  have hEq : a =ᶠ[𝓝[Ioo (-c) 0] (0:ℝ)] b := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact generation_real ht.1 ht.2
  have ha : HasDerivAt a (∑' n, dg n 0) 0 := gr_series_deriv
  have hb : HasDerivAt b (∑' n, dc n 0) 0 := cr_series_deriv
  have h0 : a 0=b 0 := tendsto_nhds_unique
    (ha.continuousAt.continuousWithinAt.tendsto.congr' hEq) hb.continuousAt.continuousWithinAt.tendsto
  have hb' : HasDerivWithinAt a (∑' n, dc n 0) (Ioc (-c) 0) 0 := by
    apply hb.hasDerivWithinAt.congr _ h0
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact generation_real ht.1 h
    · simpa only [h] using h0
  have hu := uniqueDiffOn_Ioc (-c) 0 (x := (0:ℝ)) ⟨by linarith,le_rfl⟩
  exact (ha.hasDerivWithinAt.derivWithin hu).symm.trans (hb'.derivWithin hu)

end Mo486518

/-! ## Identification with the target and evaluation of the odd zeta sum -/

namespace Mo486518
open OMA.S_mo_486518

theorem H_succ (m n : ℕ) : H m (n+1) = H m n + 1/(((n+1:ℕ):ℝ)^m) := by
  unfold H
  exact Finset.sum_Icc_succ_top (by omega) _

noncomputable def harmFactor (n : ℕ) : ℝ :=
  (64*H 6 (2*n+1)-65*H 6 n)/64

theorem harmFactor_zero : harmFactor 0 = 1 := by
  have h : Finset.Icc 1 1 = ({1}: Finset ℕ) := by simp
  norm_num [harmFactor,H,h]

theorem harmFactor_succ (n : ℕ) :
    harmFactor (n+1) = harmFactor n + (1/(2*((n:ℝ)+1)+1)^6-1/((n:ℝ)+1)^6) := by
  have h₁ : H 6 (2*(n+1)+1) =
      H 6 (2*n+1) + 1/(2*((n:ℝ)+1))^6 + 1/(2*((n:ℝ)+1)+1)^6 := by
    rw [H_succ 6 (2*(n+1))]
    rw [show 2*(n+1)=2*n+1+1 by omega,H_succ 6 (2*n+1)]
    push_cast
    have h₁ : 2*(n:ℝ)+1+1 = 2*((n:ℝ)+1) := by ring
    rw [h₁]
  unfold harmFactor
  rw [h₁,H_succ 6 n]
  push_cast
  rw [mul_pow]
  norm_num
  ring

theorem dr_zero {k : ℝ} (hk : 0 < k) :
    dr k 0 = rr k 0*(1/(2*k+1)^6-1/k^6) := by
  unfold dr rr
  simp only [sub_zero]
  have h : 0 < 2*k+1 := by positivity
  field_simp
  <;> ring

theorem du_zero (n : ℕ) : du n 0 = ur n 0*harmFactor n := by
  induction n with
  | zero => norm_num [du,ur,harmFactor_zero]
  | succ n ih =>
    rw [du,ih,ur_succ,harmFactor_succ,dr_zero (by positivity : 0<(n:ℝ)+1)]
    ring

noncomputable def baseWeight (n : ℕ) : ℝ :=
  256^(n+1) / ((((n+1:ℕ):ℝ) * ((n+1).centralBinom:ℝ))^7)

theorem rr_zero (k : ℝ) : rr k 0 = 2*k^7/(2*k+1)^7 := by
  unfold rr
  simp only [sub_zero]
  rw [div_mul_div_comm,← pow_succ']
  ring

theorem baseWeight_succ (n : ℕ) :
    baseWeight (n+1) = baseWeight n * rr ((n:ℝ)+1) 0 := by
  have hb : (0:ℝ) < ↑(n+1).centralBinom := by
    exact_mod_cast (show 0 < (n+1).centralBinom from by
      rw [Nat.centralBinom_eq_two_mul_choose]
      apply Nat.choose_pos
      omega)
  have hk : 0 < ((n:ℝ)+1) := by positivity
  have hd : 0 < 2*((n:ℝ)+1)+1 := by positivity
  have hc := congrArg (fun j : ℕ => (j:ℝ)) (Nat.succ_mul_centralBinom_succ (n+1))
  push_cast at hc
  unfold baseWeight
  push_cast
  rw [hc,pow_succ (256:ℝ) (n+1),rr_zero]
  field_simp
  <;> ring

theorem ur_zero (n : ℕ) : ur n 0 = baseWeight n := by
  induction n with
  | zero => norm_num [ur,baseWeight,Nat.centralBinom_eq_two_mul_choose,Nat.choose]
  | succ n ih => rw [ur_succ,baseWeight_succ,ih]

theorem term_eq_dg (n : ℕ) : term (n+1) = 8*dg n 0 := by
  unfold dg
  rw [du_zero,ur_zero]
  unfold term baseWeight harmFactor pr
  rw [← Nat.centralBinom_eq_two_mul_choose (n+1),show 2*(n+1)-1=2*n+1 by omega,
    show n+1-1=n by omega]
  rw [mul_pow]
  push_cast
  ring

theorem bernoulli_ten_mo486518 : bernoulli 10 = 5/66 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (10:ℕ)≠1)]
  have b0 : bernoulli' 0 = 1 := bernoulli'_zero
  have b1 : bernoulli' 1 = 1/2 := bernoulli'_one
  have b2 : bernoulli' 2 = 1/6 := bernoulli'_two
  have bodd : ∀ k : ℕ, 1 ≤ k → bernoulli' (2*k+1) = 0 :=
    fun k hk => bernoulli'_eq_zero_of_odd ⟨k,rfl⟩ (by omega)
  have b3 : bernoulli' 3 = 0 := bodd 1 (by omega)
  have b5 : bernoulli' 5 = 0 := bodd 2 (by omega)
  have b7 : bernoulli' 7 = 0 := bodd 3 (by omega)
  have b9 : bernoulli' 9 = 0 := bodd 4 (by omega)
  have b4 : bernoulli' 4 = -1/30 := by
    have h := sum_bernoulli' 5
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,b0,b1,b2,b3] at h
    set x := bernoulli' 4
    norm_num [Nat.choose] at h
    linarith
  have b6 : bernoulli' 6 = 1/42 := by
    have h := sum_bernoulli' 7
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,b0,b1,b2,b3,b4,b5] at h
    set x := bernoulli' 6
    norm_num [Nat.choose] at h
    linarith
  have b8 : bernoulli' 8 = -1/30 := by
    have h := sum_bernoulli' 9
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,b0,b1,b2,b3,b4,b5,b6,b7] at h
    set x := bernoulli' 8
    norm_num [Nat.choose] at h
    linarith
  have h := sum_bernoulli' 11
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] at h
  set x := bernoulli' 10
  norm_num [Nat.choose] at h
  linarith

theorem zeta_ten : HasSum (fun n : ℕ => 1/(n:ℝ)^10) (Real.pi^10/93555) := by
  have h := hasSum_zeta_nat (k := 5) (by norm_num)
  norm_num [bernoulli_ten_mo486518,Nat.factorial] at h
  have he : 512 * Real.pi^10 * (5/66) / 3628800 = Real.pi^10/93555 := by ring
  rw [he] at h
  simpa only [one_div] using h

theorem odd_ten_summable : Summable (fun n : ℕ => 1/(sr n)^10) := by
  have h := zeta_ten.summable.comp_injective (i := fun n : ℕ => 2*n+1) (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  exact h.congr (fun n => by simp [sr,Function.comp_def])

theorem odd_ten_sum :
    (∑' n : ℕ, 1/(sr n)^10) = (1-1/2^10)*(Real.pi^10/93555) := by
  let f := fun n : ℕ => 1/(n:ℝ)^10
  let e := Equiv.natSumNatEquivNat
  have he₁ (n : ℕ) : e (Sum.inl n) = 2*n := rfl
  have he₂ (n : ℕ) : e (Sum.inr n) = 2*n+1 := rfl
  have hL := zeta_ten.summable.comp_injective (i := e ∘ Sum.inl)
    (e.injective.comp Sum.inl_injective)
  have hR := zeta_ten.summable.comp_injective (i := e ∘ Sum.inr)
    (e.injective.comp Sum.inr_injective)
  have hsum := Summable.tsum_sum (f := fun i => f (e i)) hL hR
  rw [e.tsum_eq f] at hsum
  simp only [he₁,he₂] at hsum
  have hl (n : ℕ) : f (2*n) = (1/(2:ℝ)^10) * f n := by
    simp [f,mul_pow,mul_one_div]
    ring
  have hr (n : ℕ) : f (2*n+1) = 1/(sr n)^10 := by simp [f,sr]
  simp_rw [hl,hr] at hsum
  rw [zeta_ten.summable.tsum_mul_left,zeta_ten.tsum_eq] at hsum
  change Real.pi^10/93555 = _ at hsum
  linarith

theorem dc_zero (n : ℕ) : dc n 0 = 96*(1/(sr n)^10) := by
  have hp : 0 < sr n := by unfold sr; positivity
  unfold dc
  rw [sub_zero]
  field_simp
  <;> ring

end Mo486518

theorem OMA.solution : type_of% @OMA.S_mo_486518.main := by
  open Mo486518 in
  have hs : Summable (fun n : ℕ => OMA.S_mo_486518.term (n+1)) :=
    ((summable_dg 0 (by norm_num)).mul_left 8).congr (fun n => (term_eq_dg n).symm)
  open Mo486518 in
  have h : (∑' n : ℕ, OMA.S_mo_486518.term (n+1)) = 31*Real.pi^10/3780 := by
    simp_rw [term_eq_dg]
    rw [(summable_dg 0 (by norm_num)).tsum_mul_left,sum_derivatives]
    simp_rw [dc_zero]
    rw [odd_ten_summable.tsum_mul_left,odd_ten_sum]
    ring
  exact h ▸ hs.hasSum
