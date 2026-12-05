import OMAReductions.R_PartitionParity_zheng_odd_R1_H1_R1

-- The class-number proof below was written by @ItsNotTheGabs and merged at
-- proofs/PartitionParity.classNumber_eq_ncard_reducedForms.lean in this repository.
-- Here it supplies the class-number input for the Zheng odd-partition reduction.

/-!
# Class number of `ℚ(√(-D))` via reduced binary quadratic forms (Cox, Theorem 2.8)

For squarefree `D ≡ 3 (mod 4)`, we prove that the class number of `ℚ(√(-D))` equals the number of
reduced primitive positive-definite binary quadratic forms of discriminant `-D`:
1. `q0 k` models the maximal order `ℤ[(1 + √(-D))/2]` (`k = (D + 1) / 4`), shown isomorphic to
   `𝓞 (AdjoinRoot (X^2 + D))` via the conjugation automorphism `√(-D) ↦ -√(-D)`.
2. Gauss reduction establishes a bijection between proper `SL₂(ℤ)`-equivalence classes of
   primitive positive-definite forms of discriminant `-D` and reduced forms.
3. Hermite normal forms of nonzero ideals and positively oriented `ℤ`-bases establish a bijection
   between `ClassGroup (q0 k)` and proper equivalence classes of forms.
-/

namespace q4

structure q0 (k : ℤ) where
  x : ℤ
  y : ℤ
deriving DecidableEq, Repr

namespace q0

theorem ext {k : ℤ} {z w : q0 k} (hx : z.x = w.x) (hy : z.y = w.y) : z = w := by
  cases z; cases w; simp_all

variable {k : ℤ}

/-- The canonical identification of `q0 k` with the standard model `ℤ[ω]`, `ω² = ω - k`. -/
def q16 (k : ℤ) : q0 k ≃ QuadraticAlgebra ℤ (-k) 1 where
  toFun z := ⟨z.x, z.y⟩
  invFun q := ⟨q.re, q.im⟩
  left_inv z := by cases z; rfl
  right_inv q := by cases q; rfl

instance commRing : CommRing (q0 k) := (q16 k).commRing

instance nontrivial : Nontrivial (q0 k) := (q16 k).nontrivial

@[simp] theorem equiv_re (z : q0 k) : (q16 k z).re = z.x := rfl
@[simp] theorem equiv_im (z : q0 k) : (q16 k z).im = z.y := rfl

theorem equiv_add (z w : q0 k) : q16 k (z + w) = q16 k z + q16 k w := rfl
theorem q52 (z w : q0 k) : q16 k (z * w) = q16 k z * q16 k w := rfl
theorem equiv_zero : q16 k (0 : q0 k) = 0 := rfl
theorem equiv_one : q16 k (1 : q0 k) = 1 := rfl
theorem equiv_neg (z : q0 k) : q16 k (-z) = -q16 k z := rfl
theorem equiv_sub (z w : q0 k) : q16 k (z - w) = q16 k z - q16 k w := rfl

@[simp] theorem add_x (z w : q0 k) : (z + w).x = z.x + w.x := rfl
@[simp] theorem add_y (z w : q0 k) : (z + w).y = z.y + w.y := rfl
@[simp] theorem neg_x (z : q0 k) : (-z).x = -z.x := rfl
@[simp] theorem neg_y (z : q0 k) : (-z).y = -z.y := rfl
@[simp] theorem sub_x (z w : q0 k) : (z - w).x = z.x - w.x := rfl
@[simp] theorem sub_y (z w : q0 k) : (z - w).y = z.y - w.y := rfl
@[simp] theorem zero_x : (0 : q0 k).x = 0 := rfl
@[simp] theorem zero_y : (0 : q0 k).y = 0 := rfl
@[simp] theorem one_x : (1 : q0 k).x = 1 := rfl
@[simp] theorem one_y : (1 : q0 k).y = 0 := rfl
@[simp] theorem natCast_x (n : ℕ) : ((n : q0 k)).x = n := rfl
@[simp] theorem natCast_y (n : ℕ) : ((n : q0 k)).y = 0 := rfl
@[simp] theorem intCast_x (n : ℤ) : ((n : q0 k)).x = n := rfl
@[simp] theorem intCast_y (n : ℤ) : ((n : q0 k)).y = 0 := rfl

@[simp] theorem mul_x (z w : q0 k) :
    (z * w).x = z.x * w.x - k * z.y * w.y := by
  have h := congrArg QuadraticAlgebra.re (q52 (k := k) z w)
  simp only [QuadraticAlgebra.re_mul, equiv_re, equiv_im] at h
  rw [h]; ring

@[simp] theorem mul_y (z w : q0 k) :
    (z * w).y = z.x * w.y + z.y * w.x + z.y * w.y := by
  have h := congrArg QuadraticAlgebra.im (q52 (k := k) z w)
  simp only [QuadraticAlgebra.im_mul, equiv_re, equiv_im] at h
  rw [h]; ring

/-- The norm form `N(x + yω) = x² + xy + ky²`. -/
def norm (z : q0 k) : ℤ := z.x ^ 2 + z.x * z.y + k * z.y ^ 2

/-- The conjugate of `x + yω` is `x + y(1-ω) = (x+y) - yω`. -/
def conj (z : q0 k) : q0 k := ⟨z.x + z.y, -z.y⟩

/-- The determinant form. -/
def det (z w : q0 k) : ℤ := z.x * w.y - z.y * w.x

@[simp] theorem norm_x (z : q0 k) : z.norm = z.x ^ 2 + z.x * z.y + k * z.y ^ 2 := rfl
@[simp] theorem conj_x (z : q0 k) : z.conj.x = z.x + z.y := rfl
@[simp] theorem conj_y (z : q0 k) : z.conj.y = -z.y := rfl
@[simp] theorem det_apply (z w : q0 k) : det z w = z.x * w.y - z.y * w.x := rfl

@[simp] theorem norm_zero : (0 : q0 k).norm = 0 := by simp [norm]
@[simp] theorem norm_one : (1 : q0 k).norm = 1 := by simp [norm]

theorem q66 (z w : q0 k) : (z * w).conj = z.conj * w.conj := by
  apply q0.ext <;> simp [conj] <;> ring

@[simp] theorem conj_zero : (0 : q0 k).conj = 0 := by apply q0.ext <;> simp [conj]
@[simp] theorem conj_one : (1 : q0 k).conj = 1 := by apply q0.ext <;> simp [conj]

/-- `z * conj z = (norm z, 0)`. -/
theorem mul_conj (z : q0 k) : z * z.conj = ⟨z.norm, 0⟩ := by
  apply q0.ext <;> simp [conj, norm] <;> ring

theorem conj_mul_conj (z : q0 k) : z.conj * z = ⟨z.norm, 0⟩ := by
  apply q0.ext <;> simp [conj, norm] <;> ring

theorem norm_mul (z w : q0 k) : (z * w).norm = z.norm * w.norm := by
  have h : (z * w) * (z * w).conj = (z * z.conj) * (w * w.conj) := by
    rw [q66]; ring
  simp only [mul_conj] at h
  have hx := congrArg q0.x h
  simpa [mul_x] using hx

/-- The key numerical identity `4 * N(z) = (2x+y)² + (4k-1) y²`. -/
theorem q59 (z : q0 k) :
    4 * z.norm = (2 * z.x + z.y) ^ 2 + (4 * k - 1) * z.y ^ 2 := by
  simp only [norm]; ring

/-- With `D = 4k-1 > 0`, the norm is positive on nonzero elements. -/
theorem norm_pos {D : ℕ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D) {z : q0 k}
    (hz : z ≠ 0) : 0 < z.norm := by
  have h4 : (4 : ℤ) * z.norm = (2 * z.x + z.y) ^ 2 + (D : ℤ) * z.y ^ 2 := by
    rw [q59, hk]
  have hsq : 0 < (2 * z.x + z.y) ^ 2 + (D : ℤ) * z.y ^ 2 := by
    rcases eq_or_ne z.y 0 with hy | hy
    · have hx : z.x ≠ 0 := by
        intro hx; apply hz; apply q0.ext <;> simp [hx, hy]
      have : (2 * z.x + z.y) ^ 2 = (2 * z.x) ^ 2 := by rw [hy]; ring
      rw [this, hy]; nlinarith [sq_nonneg (2 * z.x), sq_pos_of_ne_zero (by exact mul_ne_zero two_ne_zero hx : 2 * z.x ≠ 0)]
    · have hDy : 0 < (D : ℤ) * z.y ^ 2 :=
        mul_pos (by exact_mod_cast hD) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2 * z.x + z.y)]
  nlinarith [h4, hsq]

/-- `norm_mul` and positivity make `q0 k` a domain. -/
theorem q56 {D : ℕ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D) :
    NoZeroDivisors (q0 k) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro z w hzw
    by_contra h
    rw [not_or] at h
    have hz := norm_pos hk hD h.1
    have hw := norm_pos hk hD h.2
    have : (z * w).norm = 0 := by rw [hzw]; simp [norm]
    rw [norm_mul] at this
    nlinarith [mul_pos hz hw]

theorem isDomain {D : ℕ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D) :
    IsDomain (q0 k) := by
  have := q56 hk hD
  exact NoZeroDivisors.to_isDomain (q0 k)

/- ## The determinant identities -/

@[simp] theorem zsmul_x (u : ℤ) (z : q0 k) : (u • z).x = u * z.x := by
  rw [zsmul_eq_mul]; simp [mul_x]

@[simp] theorem zsmul_y (u : ℤ) (z : q0 k) : (u • z).y = u * z.y := by
  rw [zsmul_eq_mul]; simp [mul_y]

theorem det_antisymm (z w : q0 k) : det z w = - det w z := by
  simp [det]; ring

theorem det_self (z : q0 k) : det z z = 0 := by simp [det]; ring

theorem det_add_left (α β γ : q0 k) : det (α + β) γ = det α γ + det β γ := by
  simp [det]; ring

theorem det_add_right (α β γ : q0 k) : det α (β + γ) = det α β + det α γ := by
  simp [det]; ring

/-- `det (λ*α) (λ*β) = N λ * det α β`. -/
theorem det_mul_left (l α β : q0 k) :
    det (l * α) (l * β) = l.norm * det α β := by
  simp [det, norm]; ring

/-- The determinant is `ℤ`-bilinear with the stated expansion. -/
theorem det_linear_comb (u v w t : ℤ) (α β : q0 k) :
    det (u • α + w • β) (v • α + t • β) = (u * t - v * w) * det α β := by
  simp only [det, zsmul_x, zsmul_y, add_x, add_y]
  ring

/-- The `y`-coordinate of `β * conj α` is the determinant. -/
theorem mul_conj_y (α β : q0 k) : (β * α.conj).y = det α β := by
  simp [conj, det]; ring

/-- The trace-type identity `2*(β conj α).x + (β conj α).y = N(α+β) - Nα - Nβ`. -/
theorem two_mul_mul_conj_x_add_y (α β : q0 k) :
    2 * (β * α.conj).x + (β * α.conj).y = (α + β).norm - α.norm - β.norm := by
  simp [conj, norm]; ring

end q0

namespace q1

abbrev Form (D : ℕ) := {f : ℤ × ℤ × ℤ // 0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(D : ℤ) ∧ Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1}

def evaluate {D : ℕ} (f : Form D) (x y : ℤ) : ℤ := f.val.1 * x ^ 2 + f.val.2.1 * x * y + f.val.2.2 * y ^ 2

def proper {D : ℕ} (f g : Form D) : Prop := ∃ u v w z : ℤ, u * z - v * w = 1 ∧ ∀ x y : ℤ, evaluate f x y = evaluate g (u * x + v * y) (w * x + z * y)

/-- The reduced forms of discriminant `-D`. -/
abbrev q27 (D : ℕ) := {f : ℤ × ℤ × ℤ // PartitionParity.IsReducedForm D f.1 f.2.1 f.2.2}

/- ### `c` is positive -/

theorem q67 {D : ℕ} (hD : 0 < D) (f : Form D) : 0 < f.val.2.2 := by
  have hb2 : 0 ≤ f.val.2.1 ^ 2 := sq_nonneg _
  have hd : (0:ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have hdisc := f.property.2.1
  have ha := f.property.1
  nlinarith [hdisc, hb2, ha, hd]

/- ### `proper` is an equivalence relation -/

theorem proper_refl {D : ℕ} (f : Form D) : proper f f := by
  refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
  intro x y
  simp [evaluate]

theorem q24 {D : ℕ} {f g : Form D} (h : proper f g) : proper g f := by
  obtain ⟨u, v, w, z, hdet, hval⟩ := h
  refine ⟨z, -v, -w, u, ?_, ?_⟩
  · linear_combination hdet
  · intro x y
    have key := hval (z * x + (-v) * y) ((-w) * x + u * y)
    have e1 : u * (z * x + (-v) * y) + v * ((-w) * x + u * y) = (u * z - v * w) * x := by ring
    have e2 : w * (z * x + (-v) * y) + z * ((-w) * x + u * y) = (z * u - w * v) * y := by ring
    have hzu : z * u - w * v = 1 := by linear_combination hdet
    rw [e1, hdet, one_mul, e2, hzu, one_mul] at key
    exact key.symm

theorem q17 {D : ℕ} {f g h : Form D} (hfg : proper f g) (hgh : proper g h) :
    proper f h := by
  obtain ⟨u, v, w, z, h1, H1⟩ := hfg
  obtain ⟨u2, v2, w2, z2, h2, H2⟩ := hgh
  refine ⟨u2 * u + v2 * w, u2 * v + v2 * z, w2 * u + z2 * w, w2 * v + z2 * z, ?_, ?_⟩
  · have : (u2 * u + v2 * w) * (w2 * v + z2 * z) - (u2 * v + v2 * z) * (w2 * u + z2 * w)
        = (u2 * z2 - v2 * w2) * (u * z - v * w) := by ring
    rw [this, h2, h1, one_mul]
  · intro x y
    rw [H1 x y, H2 (u * x + v * y) (w * x + z * y)]
    have e1 : u2 * (u * x + v * y) + v2 * (w * x + z * y)
        = (u2 * u + v2 * w) * x + (u2 * v + v2 * z) * y := by ring
    have e2 : w2 * (u * x + v * y) + z2 * (w * x + z * y)
        = (w2 * u + z2 * w) * x + (w2 * v + z2 * z) * y := by ring
    rw [e1, e2]


/- ### The three-term gcd is symmetric -/

lemma q51 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = Int.gcd (Int.gcd b a) c := by
  rw [Int.gcd_comm a b]

lemma q63 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = Int.gcd (Int.gcd a c) b := by
  rw [Int.gcd_assoc a b c, Int.gcd_assoc a c b, Int.gcd_comm b c]

lemma q64 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = Int.gcd (Int.gcd c b) a := by
  rw [q51 a b c, q63 b a c, q51 b c a]

/-- The `T`-move (`b ↦ b - 2am`) preserves the three-term gcd. -/
lemma q62 (a b c m : ℤ) :
    Int.gcd (Int.gcd a (b - 2 * a * m)) (a * m ^ 2 - b * m + c) = Int.gcd (Int.gcd a b) c := by
  have h1 : Int.gcd a (b - 2 * a * m) = Int.gcd a b := by
    rw [show b - 2 * a * m = b + (-2 * m) * a by ring, Int.gcd_add_mul_right_right]
  rw [h1]
  have hdvd : (Int.gcd a b : ℤ) ∣ a * m ^ 2 - b * m := by
    have hA : (Int.gcd a b : ℤ) ∣ a * m ^ 2 := dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) (m ^ 2)
    have hB : (Int.gcd a b : ℤ) ∣ b * m := dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) m
    exact dvd_sub hA hB
  obtain ⟨k, hk⟩ := hdvd
  rw [show a * m ^ 2 - b * m + c = c + k * (Int.gcd a b : ℤ) by rw [hk]; ring]
  exact Int.gcd_add_mul_right_right (Int.gcd a b : ℤ) c k

/-- The `S`-move (`(a,b,c) ↦ (c,-b,a)`) preserves the three-term gcd. -/
lemma q65 (a b c : ℤ) :
    Int.gcd (Int.gcd c (-b)) a = Int.gcd (Int.gcd a b) c := by
  rw [Int.gcd_neg]
  exact (q64 a b c).symm

/-- The `T`-move on forms: `(a,b,c) ↦ (a, b - 2am, am² - bm + c)`. -/
def q34 {D : ℕ} (_hD : 0 < D) (f : Form D) (m : ℤ) : Form D :=
  ⟨(f.val.1, f.val.2.1 - 2 * f.val.1 * m, f.val.1 * m ^ 2 - f.val.2.1 * m + f.val.2.2),
   f.property.1,
   by linear_combination f.property.2.1,
   (q62 f.val.1 f.val.2.1 f.val.2.2 m).trans f.property.2.2⟩

/-- The `S`-move on forms: `(a,b,c) ↦ (c,-b,a)`. -/
def q31 {D : ℕ} (hD : 0 < D) (f : Form D) : Form D :=
  ⟨(f.val.2.2, -f.val.2.1, f.val.1),
   q67 hD f,
   by linear_combination f.property.2.1,
   (q65 f.val.1 f.val.2.1 f.val.2.2).trans f.property.2.2⟩

theorem q60 {D : ℕ} (hD : 0 < D) (f : Form D) (m : ℤ) :
    proper f (q34 hD f m) := by
  refine ⟨1, m, 0, 1, by ring, ?_⟩
  intro x y
  simp only [q34, evaluate]
  ring_nf

theorem q39 {D : ℕ} (hD : 0 < D) (f : Form D) : proper f (q31 hD f) := by
  refine ⟨0, -1, 1, 0, by ring, ?_⟩
  intro x y
  simp only [q31, evaluate]
  ring


/- ### Sharp lower bounds for reduced forms -/

lemma q28 {p : ℤ} (hp : p ≠ 0) : 1 ≤ |p| := by
  have := abs_pos.mpr hp; omega

lemma q46 (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  have := abs_sub_le a 0 b
  rwa [sub_zero, zero_sub, abs_neg] at this

/-- Sharp lower bound: for a reduced form `(A,B,C)` and `p, q` both nonzero, the value is `≥ C`. -/
lemma q50 {A B C p q : ℤ} (hB : |B| ≤ A) (hAC : A ≤ C) (hApos : 0 < A)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    C ≤ A * p ^ 2 + B * p * q + C * q ^ 2 := by
  have hP : 1 ≤ |p| := q28 hp
  have hQ : 1 ≤ |q| := q28 hq
  have hPQ : 1 ≤ |p| * |q| := by
    have := mul_le_mul hP hQ (by norm_num : (0:ℤ) ≤ 1) (by linarith [hP] : (0:ℤ) ≤ |p|)
    simpa using this
  have hBpq : -(A * |p| * |q|) ≤ B * p * q := by
    have h1 : -(|B| * |p| * |q|) ≤ B * p * q := by
      have h := neg_abs_le (B * p * q)
      rw [abs_mul, abs_mul] at h
      linarith [h]
    have h2 : |B| * |p| * |q| ≤ A * |p| * |q| := by
      have h3 := mul_le_mul_of_nonneg_right hB (mul_nonneg (abs_nonneg p) (abs_nonneg q))
      linarith [h3]
    linarith [h1, h2]
  suffices h : C ≤ A * p ^ 2 - A * |p| * |q| + C * q ^ 2 by linarith [h, hBpq]
  have hkey : A * p ^ 2 - A * |p| * |q| + C * q ^ 2
      = A * (|p| - |q|) ^ 2 + A * |p| * |q| + (C - A) * |q| ^ 2 := by
    rw [← sq_abs p, ← sq_abs q]; ring
  have h0 : 0 ≤ A * (|p| - |q|) ^ 2 := mul_nonneg (le_of_lt hApos) (sq_nonneg _)
  have hAPQ : A ≤ A * |p| * |q| := by
    have h3 := mul_le_mul_of_nonneg_left hPQ (le_of_lt hApos)
    linarith [h3]
  have hq2 : (1:ℤ) ≤ |q| ^ 2 := by nlinarith [hQ, sq_nonneg (|q| - 1)]
  have hCAQ : C - A ≤ (C - A) * |q| ^ 2 := by
    have hc : 0 ≤ C - A := by linarith
    have h3 := mul_le_mul_of_nonneg_left hq2 hc
    linarith [h3]
  rw [hkey]
  linarith [h0, hAPQ, hCAQ]

/-- For a reduced form, if `q ≠ 0` then the value is `≥ C` (for any `p`). -/
lemma q22 {A B C p q : ℤ} (hB : |B| ≤ A) (hAC : A ≤ C) (hApos : 0 < A)
    (hq : q ≠ 0) : C ≤ A * p ^ 2 + B * p * q + C * q ^ 2 := by
  rcases eq_or_ne p 0 with hp | hp
  · subst hp
    have hq2 : (1:ℤ) ≤ q ^ 2 := by have := sq_pos_of_ne_zero hq; omega
    have hC : 0 < C := lt_of_lt_of_le hApos hAC
    have h4 := mul_le_mul_of_nonneg_left hq2 (le_of_lt hC)
    simpa using h4
  · exact q50 hB hAC hApos hp hq

/-- For a reduced form, the value at any nonzero vector is `≥ A`. -/
lemma q35 {A B C p q : ℤ} (hB : |B| ≤ A) (hAC : A ≤ C) (hApos : 0 < A)
    (hpq : p ≠ 0 ∨ q ≠ 0) : A ≤ A * p ^ 2 + B * p * q + C * q ^ 2 := by
  rcases hpq with hp | hq
  · rcases eq_or_ne q 0 with hq0 | hq
    · subst hq0
      have hp2 : (1:ℤ) ≤ p ^ 2 := by have := sq_pos_of_ne_zero hp; omega
      have h3 := mul_le_mul_of_nonneg_left hp2 (le_of_lt hApos)
      simpa using h3
    · exact le_trans hAC (q50 hB hAC hApos hp hq)
  · exact le_trans hAC (q22 hB hAC hApos hq)

end q1

namespace q1

/- ### Shifting to bound `b` -/

/-- For `a > 0` and any `b`, some shift `b ↦ b - 2am` lands in `(-a, a]`. -/
lemma q44 {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ m : ℤ, -a < b - 2 * a * m ∧ b - 2 * a * m ≤ a := by
  have h2a0 : (2 * a) ≠ 0 := by positivity
  have h2apos : (0 : ℤ) < 2 * a := by linarith
  set q : ℤ := (b + a - 1) / (2 * a) with hq
  set r : ℤ := (b + a - 1) % (2 * a) with hr
  have hdecomp : 2 * a * q + r = b + a - 1 := by
    rw [hq, hr, Int.mul_comm (2 * a) ((b + a - 1) / (2 * a))]
    exact Int.ediv_mul_add_emod (b + a - 1) (2 * a)
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ h2a0
  have hrlt : r < 2 * a := by rw [hr]; exact Int.emod_lt_of_pos _ h2apos
  have hkey : b - 2 * a * q = r - a + 1 := by linarith [hdecomp]
  exact ⟨q, by rw [hkey]; linarith, by rw [hkey]; linarith⟩

/-- Every form is properly equivalent to a reduced form. -/
theorem q3 {D : ℕ} (hD : 0 < D) (f : Form D) :
    ∃ g : Form D, PartitionParity.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2 ∧ proper f g := by
  have hmain : ∀ n : ℕ, ∀ f : Form D, f.val.1.toNat = n →
      ∃ g : Form D, PartitionParity.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2 ∧
        proper f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hn
      obtain ⟨m, hm1, hm2⟩ := q44 f.property.1 f.val.2.1
      let f₁ : Form D := q34 hD f m
      have hb1 : f₁.val.2.1 = f.val.2.1 - 2 * f.val.1 * m := rfl
      have hb1' : f₁.val.1 = f.val.1 := rfl
      have hm1' : -f₁.val.1 < f₁.val.2.1 := by rw [hb1', hb1]; exact hm1
      have hm2' : f₁.val.2.1 ≤ f₁.val.1 := by rw [hb1', hb1]; exact hm2
      have hb_le : |f₁.val.2.1| ≤ f₁.val.1 := abs_le.mpr ⟨le_of_lt hm1', hm2'⟩
      have hproper₁ : proper f f₁ := q60 hD f m
      rcases lt_trichotomy f₁.val.2.2 f₁.val.1 with hlt | heq | hgt
      · -- `c₁ < a`: swap and apply the induction hypothesis
        have hc1pos : 0 < f₁.val.2.2 := q67 hD f₁
        have hltn : f₁.val.2.2.toNat < n := by
          rw [← hn]
          exact (Int.toNat_lt_toNat f.property.1).2 (by rw [← hb1']; exact hlt)
        obtain ⟨g, hgred, hgprop⟩ := ih f₁.val.2.2.toNat hltn (q31 hD f₁) rfl
        exact ⟨g, hgred,
          q17 hproper₁ (q17 (q39 hD f₁) hgprop)⟩
      · -- `c₁ = a`
        by_cases hb1nn : 0 ≤ f₁.val.2.1
        · refine ⟨f₁, ?_, hproper₁⟩
          exact ⟨f₁.property.2.1, hb_le, le_of_eq heq.symm, f₁.property.2.2, fun _ => hb1nn⟩
        · push Not at hb1nn
          let f₂ : Form D := q31 hD f₁
          have hb2 : |f₂.val.2.1| ≤ f₂.val.1 := by
            show |(-f₁.val.2.1)| ≤ f₁.val.2.2
            rw [abs_neg, heq]
            exact hb_le
          have hle2 : f₂.val.1 ≤ f₂.val.2.2 := by
            show f₁.val.2.2 ≤ f₁.val.1
            rw [heq]
          have hcond2 : (|f₂.val.2.1| = f₂.val.1 ∨ f₂.val.1 = f₂.val.2.2) → 0 ≤ f₂.val.2.1 := by
            intro _
            show 0 ≤ -f₁.val.2.1
            linarith
          refine ⟨f₂, ⟨f₂.property.2.1, hb2, hle2, f₂.property.2.2, hcond2⟩, ?_⟩
          exact q17 hproper₁ (q39 hD f₁)
      · -- `a < c₁`: already reduced
        have hcond1 : (|f₁.val.2.1| = f₁.val.1 ∨ f₁.val.1 = f₁.val.2.2) → 0 ≤ f₁.val.2.1 := by
          intro h
          rcases h with hb | hc
          · by_contra hneg
            push Not at hneg
            have habs : |f₁.val.2.1| = -f₁.val.2.1 := abs_of_neg hneg
            linarith [hb, habs, hm1']
          · linarith
        exact ⟨f₁, ⟨f₁.property.2.1, hb_le, le_of_lt hgt, f₁.property.2.2, hcond1⟩, hproper₁⟩
  exact hmain f.val.1.toNat f rfl

/-- Two reduced forms that are properly equivalent are equal. -/
theorem q23 {D : ℕ} (_hD : 0 < D) {f g : Form D}
    (hf : PartitionParity.IsReducedForm D f.val.1 f.val.2.1 f.val.2.2)
    (hg : PartitionParity.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2)
    (hfg : proper f g) : f = g := by
  obtain ⟨⟨a, b, c⟩, ha_pos, _hdisc, _hgcd⟩ := f
  obtain ⟨⟨a', b', c'⟩, ha'_pos, _hdisc', _hgcd'⟩ := g
  obtain ⟨u, v, w, z, hdet, hval⟩ := hfg
  have hfg' : proper (⟨(a, b, c), ⟨ha_pos, _hdisc, _hgcd⟩⟩ : Form D)
      (⟨(a', b', c'), ⟨ha'_pos, _hdisc', _hgcd'⟩⟩ : Form D) :=
    ⟨u, v, w, z, hdet, hval⟩
  have hb : |b| ≤ a := hf.2.1
  have hac : a ≤ c := hf.2.2.1
  have hcondf : (|b| = a ∨ a = c) → 0 ≤ b := hf.2.2.2.2
  have hbd : b ^ 2 - 4 * a * c = -(D : ℤ) := hf.1
  have hb' : |b'| ≤ a' := hg.2.1
  have ha'c' : a' ≤ c' := hg.2.2.1
  have hcondg : (|b'| = a' ∨ a' = c') → 0 ≤ b' := hg.2.2.2.2
  have hbd' : b' ^ 2 - 4 * a' * c' = -(D : ℤ) := hg.1
  have e1 : a = a' * u ^ 2 + b' * u * w + c' * w ^ 2 := by
    have h := hval 1 0
    simpa [evaluate] using h
  have e2 : c = a' * v ^ 2 + b' * v * z + c' * z ^ 2 := by
    have h := hval 0 1
    simpa [evaluate] using h
  have e3 : a + b + c = a' * (u + v) ^ 2 + b' * (u + v) * (w + z) + c' * (w + z) ^ 2 := by
    have h := hval 1 1
    simpa [evaluate] using h
  have hua : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨hu, hw⟩ := h
    rw [hu, hw] at hdet
    norm_num at hdet
  have ha'_le_a : a' ≤ a := by
    have h := q35 hb' ha'c' ha'_pos hua
    rw [e1]
    exact h
  have ha_le_a' : a ≤ a' := by
    obtain ⟨u2, v2, w2, z2, hdet2, hval2⟩ := q24 hfg'
    have hua2 : u2 ≠ 0 ∨ w2 ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨hu, hw⟩ := h
      rw [hu, hw] at hdet2
      norm_num at hdet2
    have e1' : a' = a * u2 ^ 2 + b * u2 * w2 + c * w2 ^ 2 := by
      have h := hval2 1 0
      simpa [evaluate] using h
    have h := q35 hb hac ha_pos hua2
    rw [e1']
    exact h
  have haa' : a = a' := le_antisymm ha_le_a' ha'_le_a
  by_cases hw0 : w = 0
  · have huz : u * z = 1 := by rw [hw0] at hdet; linarith
    have hbrel : b = b' + 2 * a * (u * v) := by
      obtain (⟨hu1, hz1⟩ | ⟨hu1, hz1⟩) := Int.eq_one_or_neg_one_of_mul_eq_one' huz
      · have h2 := e2
        rw [hz1] at h2
        have h3 := e3
        rw [hu1, hz1, hw0] at h3
        ring_nf at h2 h3
        rw [hu1]
        ring_nf
        rw [haa']
        linarith [h2, h3]
      · have h2 := e2
        rw [hz1] at h2
        have h3 := e3
        rw [hu1, hz1, hw0] at h3
        ring_nf at h2 h3
        rw [hu1]
        ring_nf
        rw [haa']
        linarith [h2, h3]
    have hdiff : b - b' = 2 * a * (u * v) := by linarith [hbrel]
    have hk_le : |u * v| ≤ 1 := by
      have h1 : |b - b'| ≤ |b| + |b'| := q46 b b'
      have h2 : |b - b'| ≤ 2 * a := by linarith [h1, hb, hb', haa']
      have h3 : |b - b'| = 2 * a * |u * v| := by
        rw [hdiff, abs_mul, abs_mul]
        rw [abs_of_pos ha_pos, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      have h2a : (0 : ℤ) < 2 * a := by linarith
      have h4 : 2 * a * |u * v| ≤ 2 * a * 1 := by linarith [h2, h3]
      exact le_of_mul_le_mul_left h4 h2a
    have hk0 : u * v = -1 ∨ u * v = 0 ∨ u * v = 1 := by
      have := abs_le.mp hk_le
      omega
    rcases hk0 with hk | hk | hk
    · exfalso
      rw [hk] at hbrel
      have hbneg : b = -a := by
        have hA := abs_le.mp hb
        have hB := abs_le.mp hb'
        linarith
      have hge : 0 ≤ b := hcondf (Or.inl (by rw [hbneg, abs_neg, abs_of_pos ha_pos]))
      linarith
    · have hbb' : b = b' := by rw [hk] at hbrel; linarith
      have hcc' : c = c' := by
        have h1 : 4 * a * c = b ^ 2 + (D : ℤ) := by linarith [hbd]
        have h2 : 4 * a' * c' = b' ^ 2 + (D : ℤ) := by linarith [hbd']
        rw [haa', hbb'] at h1
        have h4 : 4 * a' * c = 4 * a' * c' := by linarith [h1, h2]
        exact mul_left_cancel₀ (by positivity : (4 * a' : ℤ) ≠ 0) h4
      have hval_eq : ((a, b, c) : ℤ × ℤ × ℤ) = (a', b', c') := by rw [haa', hbb', hcc']
      exact Subtype.ext hval_eq
    · exfalso
      rw [hk] at hbrel
      have hb'neg : b' = -a := by
        have hA := abs_le.mp hb
        have hB := abs_le.mp hb'
        linarith
      have hge : 0 ≤ b' :=
        hcondg (Or.inl (by rw [hb'neg, abs_neg, abs_of_pos ha_pos]; exact haa'))
      linarith
  · have hnegw : -w ≠ 0 := neg_ne_zero.mpr hw0
    have hc'_le_a : c' ≤ a := by
      have h := q22 (p := u) hb' ha'c' ha'_pos hw0
      rw [← e1] at h
      exact h
    have hc'_eq : c' = a := le_antisymm hc'_le_a (by rw [haa']; exact ha'c')
    have hval_z : a * z ^ 2 + b * z * (-w) + c * (-w) ^ 2 = a' := by
      have h := hval z (-w)
      have h1 : u * z + v * (-w) = 1 := by linear_combination hdet
      have h2 : w * z + z * (-w) = 0 := by ring
      rw [h1, h2] at h
      simpa [evaluate] using h
    have hle_ca : c ≤ a := by
      have h := q22 (p := z) hb hac ha_pos hnegw
      rw [hval_z, ← haa'] at h
      exact h
    have hc_eq_a : c = a := le_antisymm hle_ca hac
    have hc'c : c' = c := by rw [hc'_eq, hc_eq_a]
    have hb_nonneg : 0 ≤ b := hcondf (Or.inr hc_eq_a.symm)
    have ha'c'_eq : a' = c' := by rw [hc'_eq, haa']
    have hb'_nonneg : 0 ≤ b' := hcondg (Or.inr ha'c'_eq)
    have hbsq : b ^ 2 = b' ^ 2 := by nlinarith [hbd, hbd', haa', hc'c]
    have hbb' : b = b' := by
      have hmul : (b - b') * (b + b') = 0 := by linear_combination hbsq
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · linarith
    have hcc' : c = c' := by rw [hc_eq_a, hc'_eq]
    have hval_eq : ((a, b, c) : ℤ × ℤ × ℤ) = (a', b', c') := by rw [haa', hbb', hcc']
    exact Subtype.ext hval_eq

/- ### The bijection -/

lemma q58 {D : ℕ} {a b c : ℤ} (hD : 0 < D)
    (h : PartitionParity.IsReducedForm D a b c) : 0 < a := by
  have hd : b ^ 2 - 4 * a * c = -(D : ℤ) := h.1
  have hb : |b| ≤ a := h.2.1
  have hDz : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  rcases lt_or_eq_of_le (le_trans (abs_nonneg b) hb) with h0 | h0
  · exact h0
  · exfalso
    have hb0 : b = 0 := by
      have hle : |b| ≤ 0 := by rw [← h0] at hb; exact hb
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg b))
    rw [hb0, ← h0] at hd
    norm_num at hd
    linarith

/-- View a reduced form as a general form. -/
def q13 {D : ℕ} (hD : 0 < D) (r : q27 D) : Form D :=
  ⟨r.val, q58 hD r.property, r.property.1, r.property.2.2.2.1⟩

/-- A canonical reduced representative of a form. -/
noncomputable def q36 {D : ℕ} (hD : 0 < D) (f : Form D) : q27 D :=
  ⟨(q3 hD f).choose.val, (q3 hD f).choose_spec.1⟩

lemma q61 {D : ℕ} (hD : 0 < D) {f g : Form D} (hfg : proper f g) :
    q36 hD f = q36 hD g := by
  have h1 := (q3 hD f).choose_spec
  have h2 := (q3 hD g).choose_spec
  have heq : (q3 hD f).choose = (q3 hD g).choose :=
    q23 hD h1.1 h2.1
      (q17 (q24 h1.2) (q17 hfg h2.2))
  exact Subtype.ext (show (q3 hD f).choose.val =
    (q3 hD g).choose.val from congrArg Subtype.val heq)

/-- The map from proper-equivalence classes to reduced forms. -/
noncomputable def q33 {D : ℕ} (hD : 0 < D) : Quot (@proper D) → q27 D :=
  Quot.lift (q36 hD) (fun _ _ h => q61 hD h)

/-- The map from reduced forms to proper-equivalence classes. -/
def q53 {D : ℕ} (hD : 0 < D) : q27 D → Quot (@proper D) :=
  fun r => Quot.mk _ (q13 hD r)

lemma q48 {D : ℕ} (hD : 0 < D) (r : q27 D) :
    q33 hD (q53 hD r) = r := by
  apply Subtype.ext
  show (q3 hD (q13 hD r)).choose.val = r.val
  have h1 := (q3 hD (q13 hD r)).choose_spec
  have heq : (q3 hD (q13 hD r)).choose = q13 hD r :=
    q23 hD h1.1 r.property (q24 h1.2)
  exact congrArg Subtype.val heq

lemma q49 {D : ℕ} (hD : 0 < D) (x : Quot (@proper D)) :
    q53 hD (q33 hD x) = x := by
  induction x using Quot.ind with
  | _ f =>
    show Quot.mk (@proper D) (q13 hD (q36 hD f)) = Quot.mk (@proper D) f
    refine Quot.sound ?_
    have h1 := (q3 hD f).choose_spec
    have heq : q13 hD (q36 hD f) = (q3 hD f).choose :=
      Subtype.ext rfl
    rw [heq]
    exact q24 h1.2

/-- Gauss reduction: proper-equivalence classes of forms of discriminant `-D` are in bijection
with reduced forms. -/
theorem gauss_reduction (D : ℕ) (hD : 0 < D) :
    Nonempty (Quot (@proper D) ≃ q27 D) :=
  ⟨{ toFun := q33 hD
     invFun := q53 hD
     left_inv := q49 hD
     right_inv := q48 hD }⟩

end q1

namespace q1

theorem auto_primitive {D : ℕ} (hsq : Squarefree D) {a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) : Int.gcd (Int.gcd a b) c = 1 := by
  set g : ℕ := Int.gcd (Int.gcd a b) c with hgdef
  have hgab : (g : ℤ) ∣ (Int.gcd a b : ℤ) := by
    rw [hgdef]; exact Int.gcd_dvd_left _ _
  have hga : (g : ℤ) ∣ a := hgab.trans (Int.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ b := hgab.trans (Int.gcd_dvd_right a b)
  have hgc : (g : ℤ) ∣ c := by rw [hgdef]; exact Int.gcd_dvd_right _ _
  have hdvd : (g : ℤ) * g ∣ (D : ℤ) := by
    have h1 : (g : ℤ) * g ∣ b ^ 2 := by
      obtain ⟨m, hm⟩ := hgb
      exact ⟨m ^ 2, by rw [hm]; ring⟩
    have h2 : (g : ℤ) * g ∣ 4 * a * c := by
      obtain ⟨m, hm⟩ := hga
      obtain ⟨n, hn⟩ := hgc
      exact ⟨4 * m * n, by rw [hm, hn]; ring⟩
    have h3 : (g : ℤ) * g ∣ b ^ 2 - 4 * a * c := dvd_sub h1 h2
    rw [hdisc] at h3
    exact (Int.dvd_neg).mp h3
  have hgg : g * g ∣ D := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact hdvd
  exact Nat.isUnit_iff.mp (hsq g hgg)

/- ### 4. The middle coefficient is odd -/

theorem b_odd_of_disc {D : ℕ} (h3 : D % 4 = 3) {k a b c : ℤ} (hk : 4 * k - 1 = (D : ℤ))
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) :
    ∃ t : ℤ, b = 2 * t + 1 ∧ a * c = t ^ 2 + t + k := by
  have hbmod : b % 2 = 1 := by
    have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by norm_num)
    have hb1 : b % 2 < 2 := Int.emod_lt_of_pos b (by norm_num)
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h | h
    · exfalso
      have h2dvd : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero h
      have h4dvd : (4 : ℤ) ∣ b ^ 2 := by
        obtain ⟨m, hm⟩ := h2dvd
        exact ⟨m ^ 2, by rw [hm]; ring⟩
      have h4D : (4 : ℤ) ∣ (D : ℤ) := by
        have hD : (D : ℤ) = 4 * a * c - b ^ 2 := by linarith [hdisc]
        rw [hD]
        exact dvd_sub ⟨a * c, by ring⟩ h4dvd
      have hDm : (D : ℤ) % 4 = 0 := Int.emod_eq_zero_of_dvd h4D
      have hcast' : ((D : ℤ) % 4) = 3 := by
        have h2 : ((D : ℤ) % 4) = ((D % 4 : ℕ) : ℤ) := by simp
        rw [h2, h3]; norm_num
      rw [hDm] at hcast'
      norm_num at hcast'
    · exact h
  refine ⟨b / 2, ?_, ?_⟩
  · have := Int.ediv_mul_add_emod b 2
    rw [hbmod] at this
    linarith
  · have hb : b = 2 * (b / 2) + 1 := by
      have := Int.ediv_mul_add_emod b 2
      rw [hbmod] at this
      linarith
    have h1 : 4 * (a * c) = 4 * ((b / 2) ^ 2 + (b / 2) + k) := by
      nlinarith [hdisc, hk, hb]
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h1


end q1

/- ## 5. Hermite normal form for ideals of `q0 k` -/

def q8 (k : ℤ) (I : Ideal (q0 k)) : Prop :=
  ∃ (d a t : ℤ), 0 < d ∧ 0 < a ∧ a ∣ t ^ 2 + t + k ∧
    ∀ z : q0 k, z ∈ I ↔ ∃ x y : ℤ, z = ⟨d * (a * x + t * y), d * y⟩

theorem ideal_has_hnf {D : ℕ} {k : ℤ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) : q8 k I := by
  classical
  obtain ⟨z0, hz0I, hz0ne⟩ := (Submodule.ne_bot_iff I).mp hI
  -- ### Step 1: the least positive `x` with `(x,0) ∈ I`
  have hex1 : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : q0 k) ∈ I := by
    have hnorm : 0 < z0.norm := q0.norm_pos hk hD hz0ne
    have hmem : ((z0.norm : ℤ) : q0 k) ∈ I := by
      have h := I.mul_mem_left z0.conj hz0I
      rwa [q0.conj_mul_conj] at h
    refine ⟨z0.norm.toNat, ?_, ?_⟩
    · omega
    · have hc : ((z0.norm.toNat : ℕ) : ℤ) = z0.norm := Int.toNat_of_nonneg (le_of_lt hnorm)
      rw [hc]; exact hmem
  set d1 : ℕ := Nat.find hex1 with hd1def
  have hd1pos : 0 < d1 := (Nat.find_spec hex1).1
  have hd1mem : ((d1 : ℤ) : q0 k) ∈ I := (Nat.find_spec hex1).2
  have hd1min : ∀ m : ℕ, 0 < m → ((m : ℤ) : q0 k) ∈ I → d1 ≤ m := by
    intro m hm hmem
    exact Nat.find_min' hex1 ⟨hm, hmem⟩
  have hd1Z : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1pos
  -- `(x,0) ∈ I ↔ d1 ∣ x`
  have hS1 : ∀ x : ℤ, ((x : q0 k) ∈ I) ↔ (d1 : ℤ) ∣ x := by
    intro x
    constructor
    · intro hx
      have hdiv := Int.mul_ediv_add_emod x (d1 : ℤ)
      set r : ℤ := x % (d1 : ℤ) with hr
      have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hd1Z)
      have hrlt : r < (d1 : ℤ) := Int.emod_lt_of_pos x hd1Z
      have hqmem : (((x / (d1 : ℤ) : ℤ) : q0 k) * ((d1 : ℤ) : q0 k)) ∈ I :=
        I.mul_mem_left _ hd1mem
      have hrmem : (r : q0 k) ∈ I := by
        have hsub := I.sub_mem hx hqmem
        have heq : (x : q0 k) - (((x / (d1 : ℤ) : ℤ) : q0 k) * ((d1 : ℤ) : q0 k))
            = (r : q0 k) := by
          apply q0.ext
          · simp only [q0.sub_x, q0.mul_x, q0.intCast_x, q0.intCast_y, hr]
            linear_combination -hdiv
          · simp only [q0.sub_y, q0.mul_y, q0.intCast_y, hr]
            ring
        rwa [heq] at hsub
      have hr_eq : r = 0 := by
        by_contra hne
        have hpos : 0 < r := by omega
        have hnat : 0 < r.natAbs := by omega
        have hmemNat : ((r.natAbs : ℤ) : q0 k) ∈ I := by
          have hc : ((r.natAbs : ℕ) : ℤ) = r := Int.natAbs_of_nonneg hr0
          rw [hc]; exact hrmem
        have := hd1min r.natAbs hnat hmemNat
        omega
      rw [hr_eq] at hdiv
      exact ⟨x / (d1 : ℤ), by linarith⟩
    · intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      have heq : ((x : ℤ) : q0 k) = ((m : ℤ) : q0 k) * ((d1 : ℤ) : q0 k) := by
        rw [hm, Int.cast_mul, mul_comm]
      rw [heq]
      exact I.mul_mem_left _ hd1mem
  -- ### Step 2: the least positive `y` with `(x,y) ∈ I`
  have hex2 : ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ, (⟨x, (n : ℤ)⟩ : q0 k) ∈ I := by
    refine ⟨d1, hd1pos, 0, ?_⟩
    have heq : (⟨0, (d1 : ℤ)⟩ : q0 k) = ((d1 : ℤ) : q0 k) * ⟨0, 1⟩ := by
      apply q0.ext <;> simp [q0.mul_x, q0.mul_y]
    rw [heq]
    exact I.mul_mem_right _ hd1mem
  set d2 : ℕ := Nat.find hex2 with hd2def
  have hd2pos : 0 < d2 := (Nat.find_spec hex2).1
  obtain ⟨r, hrmem⟩ := (Nat.find_spec hex2).2
  have hd2min : ∀ m : ℕ, 0 < m → (∃ x : ℤ, (⟨x, (m : ℤ)⟩ : q0 k) ∈ I) → d2 ≤ m := by
    intro m hm hmem
    exact Nat.find_min' hex2 ⟨hm, hmem⟩
  have hd2Z : (0 : ℤ) < (d2 : ℤ) := by exact_mod_cast hd2pos
  -- `(∃ x, (x,y) ∈ I) ↔ d2 ∣ y`
  have hS2 : ∀ y : ℤ, (∃ x : ℤ, (⟨x, y⟩ : q0 k) ∈ I) ↔ (d2 : ℤ) ∣ y := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      have hdiv := Int.mul_ediv_add_emod y (d2 : ℤ)
      set s : ℤ := y % (d2 : ℤ) with hs
      have hs0 : 0 ≤ s := Int.emod_nonneg y (ne_of_gt hd2Z)
      have hslt : s < (d2 : ℤ) := Int.emod_lt_of_pos y hd2Z
      have hqmem : (((y / (d2 : ℤ) : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hs_mem : (⟨x - (y / (d2 : ℤ)) * r, s⟩ : q0 k) ∈ I := by
        have hsub := I.sub_mem hx hqmem
        have heq : (⟨x, y⟩ : q0 k) - (((y / (d2 : ℤ) : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k))
            = (⟨x - (y / (d2 : ℤ)) * r, s⟩ : q0 k) := by
          apply q0.ext
          · simp only [q0.sub_x, q0.mul_x, q0.intCast_x, q0.intCast_y]
            ring
          · simp only [q0.sub_y, q0.mul_y, q0.intCast_x, q0.intCast_y, hs]
            linear_combination -hdiv
        rwa [heq] at hsub
      have hs_eq : s = 0 := by
        by_contra hne
        have hpos : 0 < s := by omega
        have hnat : 0 < s.natAbs := by omega
        have hmemNat : (⟨x - (y / (d2 : ℤ)) * r, (s.natAbs : ℤ)⟩ : q0 k) ∈ I := by
          have hc : ((s.natAbs : ℕ) : ℤ) = s := Int.natAbs_of_nonneg hs0
          rw [hc]; exact hs_mem
        have := hd2min s.natAbs hnat ⟨_, hmemNat⟩
        omega
      rw [hs_eq] at hdiv
      exact ⟨y / (d2 : ℤ), by linarith⟩
    · intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m * r, ?_⟩
      have heq : (⟨m * r, y⟩ : q0 k) = ((m : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k) := by
        apply q0.ext
        · simp [q0.mul_x, q0.mul_y]
        · simp [q0.mul_x, q0.mul_y, hm, mul_comm]
      rw [heq]
      exact I.mul_mem_left _ hrmem
  -- ### Step 3: `d2 ∣ d1`, write `d1 = d2 * a`
  have hd2dvd1 : (d2 : ℤ) ∣ (d1 : ℤ) := by
    have hmem : (⟨0, (d1 : ℤ)⟩ : q0 k) ∈ I := by
      have heq : (⟨0, (d1 : ℤ)⟩ : q0 k) = ((d1 : ℤ) : q0 k) * ⟨0, 1⟩ := by
        apply q0.ext <;> simp [q0.mul_x, q0.mul_y]
      rw [heq]
      exact I.mul_mem_right _ hd1mem
    exact (hS2 (d1 : ℤ)).mp ⟨0, hmem⟩
  set a : ℤ := (d1 : ℤ) / (d2 : ℤ) with hadef
  have hd1eq : (d2 : ℤ) * a = (d1 : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod (d1 : ℤ) (d2 : ℤ)
    have hrem : (d1 : ℤ) % (d2 : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd2dvd1
    rw [hrem] at hdiv
    rw [hadef]
    linarith
  have hapos : 0 < a := by nlinarith [hd1Z, hd2Z, hd1eq]
  -- ### Step 4: `d2 ∣ r`, write `r = d2 * t`
  have hd2r : (d2 : ℤ) ∣ r := by
    have hmem : (⟨-(k * (d2 : ℤ)), r + (d2 : ℤ)⟩ : q0 k) ∈ I := by
      have heq : (⟨-(k * (d2 : ℤ)), r + (d2 : ℤ)⟩ : q0 k)
          = (⟨r, (d2 : ℤ)⟩ : q0 k) * ⟨0, 1⟩ := by
        apply q0.ext <;> simp [q0.mul_x, q0.mul_y]
      rw [heq]
      exact I.mul_mem_right _ hrmem
    have hdvd : (d2 : ℤ) ∣ r + (d2 : ℤ) := (hS2 _).mp ⟨_, hmem⟩
    have hdvd' : (d2 : ℤ) ∣ (d2 : ℤ) + r := by rw [add_comm]; exact hdvd
    exact (dvd_add_right (dvd_refl (d2 : ℤ))).mp hdvd'
  set t : ℤ := r / (d2 : ℤ) with htdef
  have hreq : r = (d2 : ℤ) * t := by
    have hdiv := Int.mul_ediv_add_emod r (d2 : ℤ)
    have hrem : r % (d2 : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd2r
    rw [hrem] at hdiv
    rw [htdef]
    linarith
  -- ### Step 5: the classification of the elements of `I`
  have hclass : ∀ z : q0 k, z ∈ I ↔ ∃ x y : ℤ, z = ⟨(d2 : ℤ) * (a * x + t * y), (d2 : ℤ) * y⟩ := by
    intro z
    constructor
    · intro hz
      have hy : (d2 : ℤ) ∣ z.y := (hS2 z.y).mp ⟨z.x, by simpa using hz⟩
      obtain ⟨y, hyeq⟩ := hy
      have hmem1 : (((y : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hsub := I.sub_mem hz hmem1
      have hz1 : z - (((y : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k))
          = (⟨z.x - y * r, 0⟩ : q0 k) := by
        apply q0.ext
        · simp [q0.mul_x, q0.mul_y]
        · simp [q0.mul_x, q0.mul_y, hyeq]
          ring
      have hd1dvd : (d1 : ℤ) ∣ z.x - y * r := by
        have hcast : ((z.x - y * r : ℤ) : q0 k) = ⟨z.x - y * r, 0⟩ := by apply q0.ext <;> simp
        have hmem2 : ((z.x - y * r : ℤ) : q0 k) ∈ I := by
          rw [hcast, ← hz1]; exact hsub
        exact (hS1 _).mp hmem2
      obtain ⟨x, hxeq⟩ := hd1dvd
      refine ⟨x, y, ?_⟩
      apply q0.ext
      · linear_combination hxeq + y * hreq - x * hd1eq
      · exact hyeq
    · rintro ⟨x, y, rfl⟩
      have hmem1 : (((x : ℤ) : q0 k) * ((d1 : ℤ) : q0 k)) ∈ I :=
        I.mul_mem_left _ hd1mem
      have hmem2 : (((y : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hsum := I.add_mem hmem1 hmem2
      have heq : (((x : ℤ) : q0 k) * ((d1 : ℤ) : q0 k)
            + ((y : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k))
          = (⟨(d2 : ℤ) * (a * x + t * y), (d2 : ℤ) * y⟩ : q0 k) := by
        apply q0.ext
        · simp only [q0.add_x, q0.mul_x, q0.intCast_x, q0.intCast_y]
          linear_combination -x * hd1eq + y * hreq
        · simp only [q0.add_y, q0.mul_y, q0.intCast_x, q0.intCast_y]
          ring
      rwa [heq] at hsum
  -- ### Step 6: `a ∣ t^2 + t + k`
  have hadvd : a ∣ t ^ 2 + t + k := by
    have hmem : (⟨-(d2 : ℤ) * (t ^ 2 + t + k), 0⟩ : q0 k) ∈ I := by
      have hb1 : ((⟨r, (d2 : ℤ)⟩ : q0 k) * ⟨0, 1⟩) ∈ I :=
        I.mul_mem_right _ hrmem
      have hb2 : (((t + 1 : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hsub := I.sub_mem hb1 hb2
      have heq : ((⟨r, (d2 : ℤ)⟩ : q0 k) * ⟨0, 1⟩
            - ((t + 1 : ℤ) : q0 k) * (⟨r, (d2 : ℤ)⟩ : q0 k))
          = (⟨-(d2 : ℤ) * (t ^ 2 + t + k), 0⟩ : q0 k) := by
        apply q0.ext
        · simp only [q0.sub_x, q0.mul_x, q0.intCast_x, q0.intCast_y, hreq]
          ring
        · simp only [q0.sub_y, q0.mul_y, q0.intCast_x, q0.intCast_y, hreq]
          ring
      rwa [heq] at hsub
    have hcast2 : ((-(d2 : ℤ) * (t ^ 2 + t + k) : ℤ) : q0 k) =
        ⟨-(d2 : ℤ) * (t ^ 2 + t + k), 0⟩ := by
      apply q0.ext <;> simp only [q0.intCast_x, q0.intCast_y]
    have hd1dvd : (d1 : ℤ) ∣ -(d2 : ℤ) * (t ^ 2 + t + k) := (hS1 _).mp (by rwa [hcast2])
    have h1 : (d2 : ℤ) * a ∣ (d2 : ℤ) * (-(t ^ 2 + t + k)) := by
      rw [hd1eq]
      have heq : -(d2 : ℤ) * (t ^ 2 + t + k) = (d2 : ℤ) * (-(t ^ 2 + t + k)) := by ring
      rw [heq] at hd1dvd
      exact hd1dvd
    have h2 : a ∣ -(t ^ 2 + t + k) := (Int.mul_dvd_mul_iff_left (ne_of_gt hd2Z)).mp h1
    exact Int.dvd_neg.mp h2
  exact ⟨(d2 : ℤ), a, t, hd2Z, hapos, hadvd, hclass⟩

/-- Membership in the product `span {c} * I` of a principal ideal with `I`. -/
theorem q10 {R : Type*} [CommRing R] (c : R) (I : Ideal R) (z : R) :
    z ∈ Ideal.span {c} * I ↔ ∃ w ∈ I, c * w = z := by
  constructor
  · intro hz
    let S : Submodule R R :=
      { carrier := {z : R | ∃ w ∈ I, c * w = z}
        zero_mem' := ⟨0, I.zero_mem, by rw [mul_zero]⟩
        add_mem' := by
          rintro p q ⟨wp, hwp, rfl⟩ ⟨wq, hwq, rfl⟩
          exact ⟨wp + wq, I.add_mem hwp hwq, by rw [mul_add]⟩
        smul_mem' := by
          rintro r p ⟨wp, hwp, rfl⟩
          exact ⟨r * wp, I.mul_mem_left r hwp, by rw [smul_eq_mul]; ring⟩ }
    have hle : Ideal.span {c} * I ≤ S := by
      rw [Ideal.mul_le]
      intro p hp q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
      exact ⟨r * q, I.mul_mem_left r hq, by ring⟩
    exact hle hz
  · rintro ⟨w, hw, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hw

/-- The middle coefficient of a form of discriminant `-D` in terms of its half. -/
theorem q42 {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : q1.Form D) :
    f.val.2.1 = 2 * ((f.val.2.1 - 1) / 2) + 1 ∧
    f.val.1 * f.val.2.2 = ((f.val.2.1 - 1) / 2) ^ 2 + ((f.val.2.1 - 1) / 2) + k := by
  obtain ⟨t, hbt, hac⟩ := q1.b_odd_of_disc h3 hk f.property.2.1
  have ht : (f.val.2.1 - 1) / 2 = t := by
    rw [hbt]
    rw [show (2 * t + 1 - 1 : ℤ) = 2 * t by ring]
    exact Int.mul_ediv_cancel_left t (by norm_num : (2 : ℤ) ≠ 0)
  exact ⟨by rw [ht, hbt], by rw [ht, hac]⟩

/-- The ideal attached to a primitive positive-definite form of discriminant `-D`. -/
def formToIdeal {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : q1.Form D) : Ideal (q0 k) where
  carrier := {z : q0 k | ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩}
  zero_mem' := ⟨0, 0, by apply q0.ext <;> simp⟩
  add_mem' := by
    rintro p q ⟨xp, yp, rfl⟩ ⟨xq, yq, rfl⟩
    exact ⟨xp + xq, yp + yq, by apply q0.ext <;> simp <;> ring⟩
  smul_mem' := by
    intro r z hz
    obtain ⟨x, y, rfl⟩ := hz
    obtain ⟨p, s⟩ := r
    obtain ⟨hbt, hac⟩ := q42 h3 hk f
    refine ⟨p * x - s * ((f.val.2.1 - 1) / 2) * x - s * f.val.2.2 * y,
            p * y + s * f.val.1 * x + s * ((f.val.2.1 - 1) / 2) * y + s * y, ?_⟩
    apply q0.ext
    · simp only [smul_eq_mul, q0.mul_x, q0.mul_y]
      linear_combination s * y * hac
    · simp only [smul_eq_mul, q0.mul_x, q0.mul_y]
      ring

theorem formToIdeal_mem_iff {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : q1.Form D) (z : q0 k) :
    z ∈ formToIdeal h3 hk f ↔
      ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩ :=
  Iff.rfl

theorem formToIdeal_ne_bot {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : q1.Form D) : formToIdeal h3 hk f ≠ ⊥ := by
  intro hbot
  have hmem : (⟨f.val.1, 0⟩ : q0 k) ∈ formToIdeal h3 hk f := by
    rw [formToIdeal_mem_iff]
    exact ⟨1, 0, by apply q0.ext <;> simp⟩
  rw [hbot] at hmem
  simp only [Submodule.mem_bot] at hmem
  have hx : f.val.1 = 0 := by
    have := congrArg q0.x hmem
    simpa using this
  linarith [f.property.1]

theorem formToIdeal_proper_equiv {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    {f g : q1.Form D} (hfg : q1.proper f g) :
    ∃ l m : q0 k, l ≠ 0 ∧ m ≠ 0 ∧
      Ideal.span {l} * formToIdeal h3 hk f = Ideal.span {m} * formToIdeal h3 hk g := by
  classical
  obtain ⟨u, v, w, zz, hdet, heval⟩ := hfg
  obtain ⟨hbtf, hacf⟩ := q42 h3 hk f
  obtain ⟨hbtg, hacg⟩ := q42 h3 hk g
  set tf : ℤ := (f.val.2.1 - 1) / 2 with htf
  set tg : ℤ := (g.val.2.1 - 1) / 2 with htg
  set α : q0 k := ⟨f.val.1, 0⟩ with hα
  set β : q0 k := ⟨tf, 1⟩ with hβ
  set α' : q0 k := ⟨g.val.1, 0⟩ with hα'
  set β' : q0 k := ⟨tg, 1⟩ with hβ'
  set α₁ : q0 k := u • α' + w • β' with hα₁
  set β₁ : q0 k := v • α' + zz • β' with hβ₁
  -- basic combination identities
  have hfcomb : ∀ x y : ℤ, x • α + y • β = (⟨f.val.1 * x + tf * y, y⟩ : q0 k) := by
    intro x y
    apply q0.ext <;>
      simp only [hα, hβ, q0.zsmul_x, q0.zsmul_y, q0.add_x, q0.add_y] <;> ring
  have hα'β' : ∀ X Y : ℤ, X • α' + Y • β' = (⟨g.val.1 * X + tg * Y, Y⟩ : q0 k) := by
    intro X Y
    apply q0.ext <;>
      simp only [hα', hβ', q0.zsmul_x, q0.zsmul_y, q0.add_x, q0.add_y] <;> ring
  have hα₁β₁ : ∀ x y : ℤ, x • α₁ + y • β₁ =
      (u * x + v * y) • α' + (w * x + zz * y) • β' := by
    intro x y
    rw [hα₁, hβ₁]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  -- membership descriptions
  have hfcar : ∀ z : q0 k, z ∈ formToIdeal h3 hk f ↔ ∃ x y : ℤ, z = x • α + y • β := by
    intro z
    rw [formToIdeal_mem_iff]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, y, ?_⟩
      rw [hxy, hfcomb x y, ← htf]
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, y, ?_⟩
      rw [hxy, hfcomb x y, ← htf]
  have hgcar : ∀ z : q0 k, z ∈ formToIdeal h3 hk g ↔ ∃ x y : ℤ, z = x • α₁ + y • β₁ := by
    intro z
    rw [formToIdeal_mem_iff]
    constructor
    · rintro ⟨X, Y, hXY⟩
      refine ⟨zz * X - v * Y, -w * X + u * Y, ?_⟩
      have hXu : u * (zz * X - v * Y) + v * (-w * X + u * Y) = X := by
        linear_combination X * hdet
      have hYw : w * (zz * X - v * Y) + zz * (-w * X + u * Y) = Y := by
        linear_combination Y * hdet
      rw [hXY, hα₁β₁, hXu, hYw, hα'β' X Y, ← htg]
    · rintro ⟨x, y, hxy⟩
      refine ⟨u * x + v * y, w * x + zz * y, ?_⟩
      rw [hxy, hα₁β₁ x y, hα'β' (u * x + v * y) (w * x + zz * y), ← htg]
  -- norm computations
  have hnorm : ∀ X Y : ℤ, (X • α' + Y • β').norm = g.val.1 * q1.evaluate g X Y := by
    intro X Y
    rw [hα'β' X Y]
    simp only [q0.norm_x, q1.evaluate]
    linear_combination -g.val.1 * X * Y * hbtg - Y ^ 2 * hacg
  have hnorm2 : ∀ x y : ℤ, (x • α₁ + y • β₁).norm = g.val.1 * q1.evaluate f x y := by
    intro x y
    rw [hα₁β₁ x y, hnorm (u * x + v * y) (w * x + zz * y), ← heval x y]
  have hα₁norm : α₁.norm = g.val.1 * f.val.1 := by
    have h : (1 : ℤ) • α₁ + (0 : ℤ) • β₁ = α₁ := by simp
    rw [← h, hnorm2 1 0]
    simp only [q1.evaluate]
    ring
  have hβ₁norm : β₁.norm = g.val.1 * f.val.2.2 := by
    have h : (0 : ℤ) • α₁ + (1 : ℤ) • β₁ = β₁ := by simp
    rw [← h, hnorm2 0 1]
    simp only [q1.evaluate]
    ring
  have hsum_norm : (α₁ + β₁).norm = g.val.1 * q1.evaluate f 1 1 := by
    have h : (1 : ℤ) • α₁ + (1 : ℤ) • β₁ = α₁ + β₁ := by simp
    rw [← h, hnorm2 1 1]
  -- (iii)
  have hiii : α₁ * α₁.conj = α' * α := by
    rw [q0.mul_conj, hα₁norm, hα', hα]
    apply q0.ext <;> simp [q0.mul_x, q0.mul_y]
  -- (iv)
  have hdet_y : (β₁ * α₁.conj).y = g.val.1 := by
    rw [q0.mul_conj_y, hα₁, hβ₁, q0.det_linear_comb u v w zz α' β', hdet, one_mul]
    simp [q0.det_apply, hα', hβ']
  have hiv : β₁ * α₁.conj = α' * β := by
    apply q0.ext
    · rw [show (α' * β).x = g.val.1 * tf from by
            rw [hα', hβ]; simp only [q0.mul_x, q0.mul_y]; ring]
      have hxy := q0.two_mul_mul_conj_x_add_y α₁ β₁
      rw [hdet_y, hsum_norm, hα₁norm, hβ₁norm] at hxy
      have hE : q1.evaluate f 1 1 = f.val.1 + f.val.2.1 + f.val.2.2 := by
        simp only [q1.evaluate]; ring
      rw [hE, hbtf] at hxy
      linarith
    · rw [hdet_y, hα', hβ]; simp only [q0.mul_x, q0.mul_y]; ring
  -- (v)
  refine ⟨α', α₁.conj, ?_, ?_, ?_⟩
  · intro h
    have : g.val.1 = 0 := by simpa [hα'] using congrArg q0.x h
    linarith [g.property.1]
  · intro hconj
    have hα₁0 : α₁ = 0 := by
      have h1 : α₁.x + α₁.y = 0 := by
        have := congrArg q0.x hconj
        simpa [q0.conj] using this
      have h2 : α₁.y = 0 := by
        have := congrArg q0.y hconj
        simpa [q0.conj] using this
      apply q0.ext <;> simp only [q0.zero_x, q0.zero_y]
      · linarith [h1, h2]
      · exact h2
    have hnorm0 : α₁.norm = 0 := by rw [hα₁0]; simp [q0.norm]
    rw [hα₁norm] at hnorm0
    nlinarith [f.property.1, g.property.1, hnorm0]
  · have hkey : ∀ x y : ℤ, α₁.conj * (x • α₁ + y • β₁) = α' * (x • α + y • β) := by
      intro x y
      have h1 : α₁.conj * α₁ = α' * α := by rw [mul_comm α₁.conj α₁]; exact hiii
      have h2 : α₁.conj * β₁ = α' * β := by rw [mul_comm α₁.conj β₁]; exact hiv
      simp only [zsmul_eq_mul]
      linear_combination (x : q0 k) * h1 + (y : q0 k) * h2
    ext q
    rw [q10, q10]
    constructor
    · rintro ⟨wf, hwf, hwfq⟩
      rw [hfcar] at hwf
      obtain ⟨x, y, rfl⟩ := hwf
      refine ⟨x • α₁ + y • β₁, ?_, ?_⟩
      · rw [hgcar]; exact ⟨x, y, rfl⟩
      · rw [hkey x y]; exact hwfq
    · rintro ⟨wg, hwg, hwgq⟩
      rw [hgcar] at hwg
      obtain ⟨x, y, rfl⟩ := hwg
      refine ⟨x • α + y • β, ?_, ?_⟩
      · rw [hfcar]; exact ⟨x, y, rfl⟩
      · rw [← hkey x y]; exact hwgq

section ClassGroupEquiv
open q1

/-- For `D ≡ 3 (mod 4)` a form of discriminant `-D` has `b = 2 t + 1` with `t = (b-1)/2`
and `a * c = t² + t + k`. -/
theorem q45 {D : ℕ} (h3 : D % 4 = 3) {k a b c : ℤ} (hk : 4 * k - 1 = (D : ℤ))
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) :
    b = 2 * ((b - 1) / 2) + 1 ∧ a * c = ((b - 1) / 2) ^ 2 + ((b - 1) / 2) + k := by
  have hodd : Odd b := by
    rw [Int.not_even_iff_odd.symm]
    intro hev
    obtain ⟨m, rfl⟩ := hev
    have h4 : (4 : ℤ) ∣ (D : ℤ) := by
      have : (D : ℤ) = 4 * (a * c - m ^ 2) := by nlinarith [hdisc]
      exact ⟨a * c - m ^ 2, by rw [this]⟩
    have h0 : D % 4 = 0 := by
      have := Int.emod_eq_zero_of_dvd h4
      omega
    omega
  obtain ⟨m, hm⟩ := hodd
  have hb2 : (2 : ℤ) ∣ (b - 1) := ⟨m, by omega⟩
  have hbt : b = 2 * ((b - 1) / 2) + 1 := by
    have := Int.ediv_mul_cancel hb2
    omega
  refine ⟨hbt, ?_⟩
  nlinarith [hdisc, hk, hbt]

/- ## Hermite normal forms of ideals -/

/-- The data of a Hermite normal form of an ideal. -/
structure q5 (k : ℤ) (I : Ideal (q0 k)) where
  d : ℤ
  a : ℤ
  t : ℤ
  hd : 0 < d
  ha : 0 < a
  hdiv : a ∣ t ^ 2 + t + k
  hmem : ∀ z : q0 k, z ∈ I ↔ ∃ x y : ℤ, z = ⟨d * (a * x + t * y), d * y⟩

noncomputable def q5.of {k : ℤ} {I : Ideal (q0 k)} (h : q8 k I) :
    q5 k I :=
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨Classical.choose h,
   Classical.choose (Classical.choose_spec h),
   Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
   hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

variable {D : ℕ} {k : ℤ}

/-- The `c` coefficient attached to the HNF of an ideal. -/
noncomputable def hnfC (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) : ℤ :=
  ((q5.of (hHNF I hI)).t ^ 2 + (q5.of (hHNF I hI)).t + k) / (q5.of (hHNF I hI)).a

theorem q57 (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q5.of (hHNF I hI)).a * hnfC hHNF I hI =
      (q5.of (hHNF I hI)).t ^ 2 + (q5.of (hHNF I hI)).t + k := by
  rw [hnfC, mul_comm]
  exact Int.ediv_mul_cancel (q5.of (hHNF I hI)).hdiv

/-- The positive definite binary quadratic form attached to the HNF of an ideal. -/
noncomputable def q12
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) : Form D :=
  ⟨((q5.of (hHNF I hI)).a, 2 * (q5.of (hHNF I hI)).t + 1, hnfC hHNF I hI), by
    have hc := q57 hHNF I hI
    have hdisc : (2 * (q5.of (hHNF I hI)).t + 1) ^ 2 -
        4 * (q5.of (hHNF I hI)).a * hnfC hHNF I hI = -(D : ℤ) := by
      nlinarith [hc, hk]
    exact ⟨(q5.of (hHNF I hI)).ha, hdisc, hAutoPrim _ _ _ hdisc⟩⟩

@[simp] theorem hnfForm_val₁ {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q12 hAutoPrim hk hHNF I hI).val.1 = (q5.of (hHNF I hI)).a := rfl

@[simp] theorem hnfForm_val₂₁ {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q12 hAutoPrim hk hHNF I hI).val.2.1 = 2 * (q5.of (hHNF I hI)).t + 1 := rfl

@[simp] theorem hnfForm_val₂₂ {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q12 hAutoPrim hk hHNF I hI).val.2.2 = hnfC hHNF I hI := rfl

/- ## The ideal–form correspondence -/


noncomputable def q6
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) : q0 k :=
  ⟨(q5.of (hHNF I hI)).d * (q5.of (hHNF I hI)).a, 0⟩

noncomputable def q9
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) : q0 k :=
  ⟨(q5.of (hHNF I hI)).d * (q5.of (hHNF I hI)).t, (q5.of (hHNF I hI)).d⟩

@[simp] theorem hnfAlpha_x
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q6 hHNF I hI).x = (q5.of (hHNF I hI)).d * (q5.of (hHNF I hI)).a := rfl

@[simp] theorem hnfAlpha_y
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q6 hHNF I hI).y = 0 := rfl

@[simp] theorem hnfBeta_x
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q9 hHNF I hI).x = (q5.of (hHNF I hI)).d * (q5.of (hHNF I hI)).t := rfl

@[simp] theorem hnfBeta_y
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    (q9 hHNF I hI).y = (q5.of (hHNF I hI)).d := rfl

theorem q14 (t : ℤ) : (2 * t + 1 - 1) / 2 = t := by
  have h : (2 : ℤ) * t + 1 - 1 = 2 * t := by ring
  rw [h, Int.mul_ediv_cancel_left t (show (2 : ℤ) ≠ 0 by norm_num)]

theorem q29
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    0 < q0.det (q6 hHNF I hI) (q9 hHNF I hI) := by
  have hd : 0 < (q5.of (hHNF I hI)).d := (q5.of (hHNF I hI)).hd
  have ha : 0 < (q5.of (hHNF I hI)).a := (q5.of (hHNF I hI)).ha
  have hdet : q0.det (q6 hHNF I hI) (q9 hHNF I hI)
      = (q5.of (hHNF I hI)).d * (q5.of (hHNF I hI)).a
        * (q5.of (hHNF I hI)).d := by
    simp [q0.det_apply]
  rw [hdet]
  exact mul_pos (mul_pos hd ha) hd

theorem q26
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) (z : q0 k) :
    z ∈ I ↔ ∃ x y : ℤ, z = x • q6 hHNF I hI + y • q9 hHNF I hI := by
  rw [(q5.of (hHNF I hI)).hmem z]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by apply q0.ext <;> simp <;> ring⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by apply q0.ext <;> simp <;> ring⟩

theorem q41
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) (x y : ℤ) :
    (x • q6 hHNF I hI + y • q9 hHNF I hI).norm
      = q0.det (q6 hHNF I hI) (q9 hHNF I hI)
        * evaluate (q12 hAutoPrim hk hHNF I hI) x y := by
  have hc := q57 hHNF I hI
  simp only [q0.norm_x, q0.det_apply, q0.zsmul_x, q0.zsmul_y,
    q0.add_x, q0.add_y, hnfAlpha_x, hnfAlpha_y, hnfBeta_x, hnfBeta_y,
    hnfForm_val₁, hnfForm_val₂₁, hnfForm_val₂₂, evaluate]
  linear_combination -((q5.of (hHNF I hI)).d ^ 2 * y ^ 2) * hc

theorem q21 {D : ℕ} {k : ℤ}
    (α₁ β₁ α₂ β₂ : q0 k) (f₁ f₂ : Form D)
    (hd1 : 0 < q0.det α₁ β₁) (hd2 : 0 < q0.det α₂ β₂)
    (hn1 : ∀ x y : ℤ, (x • α₁ + y • β₁).norm = q0.det α₁ β₁ * evaluate f₁ x y)
    (hn2 : ∀ x y : ℤ, (x • α₂ + y • β₂).norm = q0.det α₂ β₂ * evaluate f₂ x y)
    (h12 : ∀ x y : ℤ, ∃ X Y : ℤ, x • α₁ + y • β₁ = X • α₂ + Y • β₂)
    (h21 : ∀ X Y : ℤ, ∃ x y : ℤ, X • α₂ + Y • β₂ = x • α₁ + y • β₁) :
    proper f₁ f₂ := by
  obtain ⟨u, w, huw⟩ := h12 1 0
  obtain ⟨v, z, hvz⟩ := h12 0 1
  obtain ⟨u', w', hu'w'⟩ := h21 1 0
  obtain ⟨v', z', hv'z'⟩ := h21 0 1
  have hα₁ : α₁ = u • α₂ + w • β₂ := by simpa using huw
  have hβ₁ : β₁ = v • α₂ + z • β₂ := by simpa using hvz
  have hα₂ : α₂ = u' • α₁ + w' • β₁ := by simpa using hu'w'
  have hβ₂ : β₂ = v' • α₁ + z' • β₁ := by simpa using hv'z'
  have e1 : q0.det α₁ β₁ = (u * z - v * w) * q0.det α₂ β₂ := by
    rw [hα₁, hβ₁]
    exact q0.det_linear_comb u v w z α₂ β₂
  have e2 : q0.det α₂ β₂ = (u' * z' - v' * w') * q0.det α₁ β₁ := by
    rw [hα₂, hβ₂]
    exact q0.det_linear_comb u' v' w' z' α₁ β₁
  have hs : u * z - v * w = 1 := by
    have hpos : 0 < u * z - v * w :=
      pos_of_mul_pos_left (e1 ▸ hd1) (le_of_lt hd2)
    have hprod : (u * z - v * w) * (u' * z' - v' * w') = 1 := by
      have h12' : ((u * z - v * w) * (u' * z' - v' * w')) * q0.det α₁ β₁ =
          1 * q0.det α₁ β₁ := by
        linear_combination -e1 - (u * z - v * w) * e2
      exact mul_right_cancel₀ (ne_of_gt hd1) h12'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h <;> omega
  have hdet : q0.det α₁ β₁ = q0.det α₂ β₂ := by
    rw [hs] at e1
    simpa using e1
  refine ⟨u, v, w, z, hs, ?_⟩
  intro x y
  have hlin : x • α₁ + y • β₁ = (x * u + y * v) • α₂ + (x * w + y * z) • β₂ := by
    rw [hα₁, hβ₁]
    apply q0.ext <;> simp <;> ring
  have h1 := hn1 x y
  have h2 := hn2 (x * u + y * v) (x * w + y * z)
  rw [hlin] at h1
  rw [hdet] at h1
  have heq : q0.det α₂ β₂ * evaluate f₁ x y
      = q0.det α₂ β₂ * evaluate f₂ (x * u + y * v) (x * w + y * z) := by
    rw [← h1, h2]
  have hc := mul_left_cancel₀ (ne_of_gt hd2) heq
  rw [show x * u + y * v = u * x + v * y by ring,
      show x * w + y * z = w * x + z * y by ring] at hc
  exact hc

theorem q32 {D : ℕ} {k : ℤ} [IsDedekindDomain (q0 k)]
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D)
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (I J : nonZeroDivisors (Ideal (q0 k)))
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    proper (q12 hAutoPrim hk hHNF (I : Ideal (q0 k)) (mem_nonZeroDivisors_iff_ne_zero.mp I.2))
      (q12 hAutoPrim hk hHNF (J : Ideal (q0 k)) (mem_nonZeroDivisors_iff_ne_zero.mp J.2)) := by
  have hI : (I : Ideal (q0 k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have hJ : (J : Ideal (q0 k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.2
  obtain ⟨l, m, hl, hm, hspan⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hLn : 0 < l.norm := q0.norm_pos hk hD hl
  have hMn : 0 < m.norm := q0.norm_pos hk hD hm
  have hd1 : 0 < q0.det (l * q6 hHNF (I : Ideal (q0 k)) hI)
      (l * q9 hHNF (I : Ideal (q0 k)) hI) := by
    rw [q0.det_mul_left]
    exact mul_pos hLn (q29 hHNF (I : Ideal (q0 k)) hI)
  have hd2 : 0 < q0.det (m * q6 hHNF (J : Ideal (q0 k)) hJ)
      (m * q9 hHNF (J : Ideal (q0 k)) hJ) := by
    rw [q0.det_mul_left]
    exact mul_pos hMn (q29 hHNF (J : Ideal (q0 k)) hJ)
  have hL : ∀ x y : ℤ, x • (l * q6 hHNF (I : Ideal (q0 k)) hI)
      + y • (l * q9 hHNF (I : Ideal (q0 k)) hI)
      = l * (x • q6 hHNF (I : Ideal (q0 k)) hI
        + y • q9 hHNF (I : Ideal (q0 k)) hI) := by
    intro x y; apply q0.ext <;> simp <;> ring
  have hM : ∀ x y : ℤ, x • (m * q6 hHNF (J : Ideal (q0 k)) hJ)
      + y • (m * q9 hHNF (J : Ideal (q0 k)) hJ)
      = m * (x • q6 hHNF (J : Ideal (q0 k)) hJ
        + y • q9 hHNF (J : Ideal (q0 k)) hJ) := by
    intro x y; apply q0.ext <;> simp <;> ring
  have hn1 : ∀ x y : ℤ,
      (x • (l * q6 hHNF (I : Ideal (q0 k)) hI)
        + y • (l * q9 hHNF (I : Ideal (q0 k)) hI)).norm
      = q0.det (l * q6 hHNF (I : Ideal (q0 k)) hI)
          (l * q9 hHNF (I : Ideal (q0 k)) hI)
        * evaluate (q12 hAutoPrim hk hHNF (I : Ideal (q0 k)) hI) x y := by
    intro x y
    rw [hL x y, q0.norm_mul, q41 hAutoPrim hk hHNF (I : Ideal (q0 k)) hI x y,
      q0.det_mul_left]
    ring
  have hn2 : ∀ x y : ℤ,
      (x • (m * q6 hHNF (J : Ideal (q0 k)) hJ)
        + y • (m * q9 hHNF (J : Ideal (q0 k)) hJ)).norm
      = q0.det (m * q6 hHNF (J : Ideal (q0 k)) hJ)
          (m * q9 hHNF (J : Ideal (q0 k)) hJ)
        * evaluate (q12 hAutoPrim hk hHNF (J : Ideal (q0 k)) hJ) x y := by
    intro x y
    rw [hM x y, q0.norm_mul, q41 hAutoPrim hk hHNF (J : Ideal (q0 k)) hJ x y,
      q0.det_mul_left]
    ring
  have h12 : ∀ x y : ℤ, ∃ X Y : ℤ,
      x • (l * q6 hHNF (I : Ideal (q0 k)) hI)
        + y • (l * q9 hHNF (I : Ideal (q0 k)) hI)
      = X • (m * q6 hHNF (J : Ideal (q0 k)) hJ)
        + Y • (m * q9 hHNF (J : Ideal (q0 k)) hJ) := by
    intro x y
    have hwI : x • q6 hHNF (I : Ideal (q0 k)) hI
        + y • q9 hHNF (I : Ideal (q0 k)) hI ∈ (I : Ideal (q0 k)) :=
      (q26 hHNF (I : Ideal (q0 k)) hI _).mpr ⟨x, y, rfl⟩
    have hmem1 : l * (x • q6 hHNF (I : Ideal (q0 k)) hI
        + y • q9 hHNF (I : Ideal (q0 k)) hI) ∈
        Ideal.span {l} * (I : Ideal (q0 k)) :=
      (q10 l (I : Ideal (q0 k)) _).mpr ⟨_, hwI, rfl⟩
    rw [hspan] at hmem1
    obtain ⟨w, hwJ, hweq⟩ := (q10 m (J : Ideal (q0 k)) _).mp hmem1
    obtain ⟨X, Y, hXY⟩ := (q26 hHNF (J : Ideal (q0 k)) hJ w).mp hwJ
    refine ⟨X, Y, ?_⟩
    rw [hL x y, ← hweq, hXY]
    apply q0.ext <;> simp <;> ring
  have h21 : ∀ X Y : ℤ, ∃ x y : ℤ,
      X • (m * q6 hHNF (J : Ideal (q0 k)) hJ)
        + Y • (m * q9 hHNF (J : Ideal (q0 k)) hJ)
      = x • (l * q6 hHNF (I : Ideal (q0 k)) hI)
        + y • (l * q9 hHNF (I : Ideal (q0 k)) hI) := by
    intro X Y
    have hwJ : X • q6 hHNF (J : Ideal (q0 k)) hJ
        + Y • q9 hHNF (J : Ideal (q0 k)) hJ ∈ (J : Ideal (q0 k)) :=
      (q26 hHNF (J : Ideal (q0 k)) hJ _).mpr ⟨X, Y, rfl⟩
    have hmem2 : m * (X • q6 hHNF (J : Ideal (q0 k)) hJ
        + Y • q9 hHNF (J : Ideal (q0 k)) hJ) ∈
        Ideal.span {m} * (J : Ideal (q0 k)) :=
      (q10 m (J : Ideal (q0 k)) _).mpr ⟨_, hwJ, rfl⟩
    rw [← hspan] at hmem2
    obtain ⟨w, hwI, hweq⟩ := (q10 l (I : Ideal (q0 k)) _).mp hmem2
    obtain ⟨x, y, hxy⟩ := (q26 hHNF (I : Ideal (q0 k)) hI w).mp hwI
    refine ⟨x, y, ?_⟩
    rw [hM X Y, ← hweq, hxy]
    apply q0.ext <;> simp <;> ring
  exact q21
    (l * q6 hHNF (I : Ideal (q0 k)) hI) (l * q9 hHNF (I : Ideal (q0 k)) hI)
    (m * q6 hHNF (J : Ideal (q0 k)) hJ) (m * q9 hHNF (J : Ideal (q0 k)) hJ)
    (q12 hAutoPrim hk hHNF (I : Ideal (q0 k)) hI)
    (q12 hAutoPrim hk hHNF (J : Ideal (q0 k)) hJ)
    hd1 hd2 hn1 hn2 h12 h21

theorem q40 {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (formToIdeal : Form D → Ideal (q0 k))
    (hFormMem : ∀ (f : Form D) (z : q0 k),
      z ∈ formToIdeal f ↔ ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩)
    (I : Ideal (q0 k)) (hI : I ≠ ⊥) :
    Ideal.span {(⟨(q5.of (hHNF I hI)).d, 0⟩ : q0 k)}
      * formToIdeal (q12 hAutoPrim hk hHNF I hI) = I := by
  ext z
  rw [q10, (q5.of (hHNF I hI)).hmem z]
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨x, y, hxy⟩ := (hFormMem _ w).mp hw
    refine ⟨x, y, ?_⟩
    rw [← hzw, hxy]
    apply q0.ext <;> simp only [q0.mul_x, q0.mul_y, hnfForm_val₁, hnfForm_val₂₁,
      q14] <;> ring
  · rintro ⟨x, y, hxy⟩
    refine ⟨(⟨(q5.of (hHNF I hI)).a * x + (q5.of (hHNF I hI)).t * y, y⟩ : q0 k),
      (hFormMem _ _).mpr ⟨x, y, ?_⟩, ?_⟩
    · apply q0.ext <;> simp only [hnfForm_val₁, hnfForm_val₂₁,
        q14]
    · rw [hxy]
      apply q0.ext <;> simp only [q0.mul_x, q0.mul_y] <;> ring

theorem classGroup_equiv_quot_proper_of_parts
    (D : ℕ) (_hsq : Squarefree D) (h3 : D % 4 = 3) (k : ℤ) (hk : 4 * k - 1 = (D : ℤ))
    [IsDedekindDomain (q0 k)]
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hHNF : ∀ I : Ideal (q0 k), I ≠ ⊥ → q8 k I)
    (formToIdeal : Form D → Ideal (q0 k))
    (hFormMem : ∀ (f : Form D) (z : q0 k), z ∈ formToIdeal f ↔ ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩)
    (hFormNeBot : ∀ f : Form D, formToIdeal f ≠ ⊥)
    (hProperFwd : ∀ f g : Form D, proper f g → ∃ l m : q0 k, l ≠ 0 ∧ m ≠ 0 ∧ Ideal.span {l} * formToIdeal f = Ideal.span {m} * formToIdeal g) :
    Nonempty (ClassGroup (q0 k) ≃ Quot (@proper D)) := by
  have hD : 0 < D := by omega
  have hsurj : Function.Surjective (ClassGroup.mk0 : nonZeroDivisors (Ideal (q0 k)) → ClassGroup (q0 k)) :=
    ClassGroup.mk0_surjective
  let toFun : ClassGroup (q0 k) → Quot (@proper D) := fun C =>
    Quot.mk (@proper D)
      (q12 hAutoPrim hk hHNF (Classical.choose (hsurj C)).1
        (mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (hsurj C)).2))
  let invFun : Quot (@proper D) → ClassGroup (q0 k) :=
    Quot.lift
      (fun f : Form D => ClassGroup.mk0 ⟨formToIdeal f, mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩)
      (by
        intro f g hfg
        obtain ⟨l, m, hl, hm, hspan⟩ := hProperFwd f g hfg
        exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨l, m, hl, hm, hspan⟩)
  have invFun_mk : ∀ f : Form D, invFun (Quot.mk (@proper D) f) =
      ClassGroup.mk0 ⟨formToIdeal f, mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩ := fun f => rfl
  have toFun_mk0 : ∀ I : nonZeroDivisors (Ideal (q0 k)), toFun (ClassGroup.mk0 I) =
      Quot.mk (@proper D)
        (q12 hAutoPrim hk hHNF (I : Ideal (q0 k)) (mem_nonZeroDivisors_iff_ne_zero.mp I.2)) := by
    intro I
    have hspec := Classical.choose_spec (hsurj (ClassGroup.mk0 I))
    exact Quot.sound (q32 hAutoPrim hk hD hHNF
      (Classical.choose (hsurj (ClassGroup.mk0 I))) I hspec)
  have left_inv : Function.LeftInverse invFun toFun := by
    intro C
    obtain ⟨I, hImk⟩ := hsurj C
    rw [← hImk, toFun_mk0 I, invFun_mk]
    have hI : (I : Ideal (q0 k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    refine ClassGroup.mk0_eq_mk0_iff.mpr
      ⟨(⟨(q5.of (hHNF (I : Ideal (q0 k)) hI)).d, 0⟩ : q0 k), 1, ?_, one_ne_zero, ?_⟩
    · intro hzero
      have hx : (q5.of (hHNF (I : Ideal (q0 k)) hI)).d = 0 := by
        have hxc := congrArg q0.x hzero
        simpa using hxc
      exact absurd hx (ne_of_gt (q5.of (hHNF (I : Ideal (q0 k)) hI)).hd)
    · rw [q40 hAutoPrim hk hHNF formToIdeal hFormMem (I : Ideal (q0 k)) hI,
          Ideal.span_singleton_one, Ideal.top_mul]
  have right_inv : Function.RightInverse invFun toFun := by
    intro q
    induction q using Quot.ind with
    | _ f =>
      rw [invFun_mk f, toFun_mk0 ⟨formToIdeal f, mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩]
      apply Quot.sound
      have hIf : (formToIdeal f) ≠ ⊥ :=
        mem_nonZeroDivisors_iff_ne_zero.mp (mem_nonZeroDivisors_of_ne_zero (hFormNeBot f))
      show proper (q12 hAutoPrim hk hHNF (formToIdeal f) hIf) f
      have hb := q45 h3 hk f.property.2.1
      have hd1 : 0 < q0.det (q6 hHNF (formToIdeal f) hIf)
          (q9 hHNF (formToIdeal f) hIf) := q29 hHNF (formToIdeal f) hIf
      have hd2 : 0 < q0.det (⟨f.val.1, 0⟩ : q0 k)
          (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k) := by
        simpa [q0.det_apply] using f.property.1
      have hn1 : ∀ x y : ℤ,
          (x • q6 hHNF (formToIdeal f) hIf + y • q9 hHNF (formToIdeal f) hIf).norm
          = q0.det (q6 hHNF (formToIdeal f) hIf) (q9 hHNF (formToIdeal f) hIf)
            * evaluate (q12 hAutoPrim hk hHNF (formToIdeal f) hIf) x y := fun x y =>
        q41 hAutoPrim hk hHNF (formToIdeal f) hIf x y
      have hn2 : ∀ x y : ℤ,
          (x • (⟨f.val.1, 0⟩ : q0 k) + y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k)).norm
          = q0.det (⟨f.val.1, 0⟩ : q0 k) (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k)
            * evaluate f x y := by
        intro x y
        simp only [q0.norm_x, q0.det_apply, q0.zsmul_x, q0.zsmul_y,
          q0.add_x, q0.add_y, evaluate]
        linear_combination -(f.val.1 * x * y) * hb.1 - y ^ 2 * hb.2
      have h12 : ∀ x y : ℤ, ∃ X Y : ℤ,
          x • q6 hHNF (formToIdeal f) hIf + y • q9 hHNF (formToIdeal f) hIf
          = X • (⟨f.val.1, 0⟩ : q0 k) + Y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k) := by
        intro x y
        have hmem : x • q6 hHNF (formToIdeal f) hIf
            + y • q9 hHNF (formToIdeal f) hIf ∈ formToIdeal f :=
          (q26 hHNF (formToIdeal f) hIf _).mpr ⟨x, y, rfl⟩
        obtain ⟨X, Y, hXY⟩ := (hFormMem f _).mp hmem
        refine ⟨X, Y, ?_⟩
        rw [hXY]
        apply q0.ext <;> simp <;> ring
      have h21 : ∀ X Y : ℤ, ∃ x y : ℤ,
          X • (⟨f.val.1, 0⟩ : q0 k) + Y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k)
          = x • q6 hHNF (formToIdeal f) hIf + y • q9 hHNF (formToIdeal f) hIf := by
        intro X Y
        have hmem : X • (⟨f.val.1, 0⟩ : q0 k)
            + Y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k) ∈ formToIdeal f :=
          (hFormMem f _).mpr ⟨X, Y, by apply q0.ext <;> simp <;> ring⟩
        obtain ⟨x, y, hxy⟩ := (q26 hHNF (formToIdeal f) hIf _).mp hmem
        exact ⟨x, y, hxy⟩
      exact q21
        (q6 hHNF (formToIdeal f) hIf) (q9 hHNF (formToIdeal f) hIf)
        (⟨f.val.1, 0⟩ : q0 k) (⟨(f.val.2.1 - 1) / 2, 1⟩ : q0 k)
        (q12 hAutoPrim hk hHNF (formToIdeal f) hIf) f
        hd1 hd2 hn1 hn2 h12 h21
  exact ⟨{ toFun := toFun, invFun := invFun, left_inv := left_inv, right_inv := right_inv }⟩

end ClassGroupEquiv

open Polynomial
open scoped NumberField

section Aux

variable (D : ℕ) (hsq : Squarefree D) (h3 : D % 4 = 3)
  [Fact (Irreducible (X ^ 2 + C (D : ℚ)))]

noncomputable abbrev q2 : Type := AdjoinRoot (X ^ 2 + C (D : ℚ))

noncomputable abbrev q11 : q2 D := AdjoinRoot.root (X ^ 2 + C (D : ℚ))

theorem q20 : q11 D ^ 2 = -(D : q2 D) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C (D : ℚ) : ℚ[X])
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [eq_neg_iff_add_eq_zero]
  simpa [map_natCast] using h

noncomputable abbrev q7 : q2 D := (1 + q11 D) / 2

theorem q18 : (2 : q2 D) * q7 D = 1 + q11 D := by
  rw [q7]; field_simp

theorem q37 (k : ℤ) (hk : 4 * k = (D : ℤ) + 1) :
    q7 D ^ 2 = q7 D - (k : q2 D) := by
  have hδ := q20 D
  have h2ω := q18 D
  have h4k : (4 : q2 D) * (k : q2 D) = (D : q2 D) + 1 := by
    have h : ((4 * k : ℤ) : q2 D) = (((D : ℤ) + 1 : ℤ) : q2 D) := by rw [hk]
    push_cast at h ⊢
    exact h
  have key : (4 : q2 D) * (q7 D ^ 2 - q7 D + (k : q2 D)) = 0 := by
    have e1 : (4 : q2 D) * q7 D ^ 2 = (1 + q11 D) ^ 2 := by
      rw [← h2ω]; ring
    have e2 : (4 : q2 D) * q7 D = 2 * (1 + q11 D) := by
      rw [← h2ω]; ring
    linear_combination e1 - e2 + h4k + hδ
  have hzero : q7 D ^ 2 - q7 D + (k : q2 D) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (by norm_num)
    · exact h
  linear_combination hzero

theorem q38 (k : ℤ) (hk : 4 * k = (D : ℤ) + 1) :
    IsIntegral ℤ (q7 D) := by
  refine ⟨X ^ 2 - X + C k, ?_, ?_⟩
  · monicity!
  · have h := q37 D k hk
    simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    have hg : (algebraMap ℤ (q2 D)) k = (k : q2 D) :=
      map_intCast (algebraMap ℤ (q2 D)) k
    rw [hg]
    linear_combination h

noncomputable def q68 (k : ℤ) (hk : 4 * k = (D : ℤ) + 1) :
    q0 k →+* 𝓞 (q2 D) where
  toFun z :=
    ⟨(z.x : q2 D) + (z.y : q2 D) * q7 D,
      IsIntegral.add (isIntegral_intCast z.x)
        (IsIntegral.mul (isIntegral_intCast z.y) (q38 D k hk))⟩
  map_one' := by
    apply Subtype.ext
    change ((1 : q0 k).x : q2 D) + ((1 : q0 k).y : q2 D) * q7 D = 1
    simp
  map_mul' z w := by
    apply Subtype.ext
    change ((z * w).x : q2 D) + ((z * w).y : q2 D) * q7 D =
      ((z.x : q2 D) + (z.y : q2 D) * q7 D) *
      ((w.x : q2 D) + (w.y : q2 D) * q7 D)
    simp only [q0.mul_x, q0.mul_y]
    push_cast
    linear_combination -(z.y : q2 D) * (w.y : q2 D) * q37 D k hk
  map_zero' := by
    apply Subtype.ext
    change ((0 : q0 k).x : q2 D) + ((0 : q0 k).y : q2 D) * q7 D = 0
    simp
  map_add' z w := by
    apply Subtype.ext
    change ((z + w).x : q2 D) + ((z + w).y : q2 D) * q7 D =
      ((z.x : q2 D) + (z.y : q2 D) * q7 D) +
      ((w.x : q2 D) + (w.y : q2 D) * q7 D)
    simp only [q0.add_x, q0.add_y]
    push_cast
    ring

theorem q47 (α : q2 D) :
    ∃ r s : ℚ, α = algebraMap ℚ (q2 D) r + algebraMap ℚ (q2 D) s * q11 D := by
  let P : ℚ[X] := X ^ 2 + C (D : ℚ)
  have hPm : P.Monic := Polynomial.monic_X_pow_add_C (D : ℚ) (by norm_num)
  have hPdeg : P.degree = 2 := by
    have h1 : (X ^ 2 : ℚ[X]).degree = 2 := Polynomial.degree_X_pow 2
    have h2 : (C (D : ℚ) : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
      rw [h1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt h2, h1]
  induction α using AdjoinRoot.induction_on with
  | ih p =>
    let q : ℚ[X] := p %ₘ P
    have hqlt : q.degree < 2 := by
      rw [← hPdeg]
      exact Polynomial.degree_modByMonic_lt p hPm
    have hqeq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp
      · have hci : q.coeff (i + 2) = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          exact lt_of_lt_of_le hqlt (by norm_cast; omega)
        rw [hci]
        simp
    have hmk : AdjoinRoot.mk P p = AdjoinRoot.mk P q := by
      have hdiv := Polynomial.modByMonic_add_div p P
      have h1 := congrArg (AdjoinRoot.mk P) hdiv
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
      exact h1.symm
    refine ⟨q.coeff 0, q.coeff 1, ?_⟩
    change AdjoinRoot.mk P p = AdjoinRoot.of P (q.coeff 0) + AdjoinRoot.of P (q.coeff 1) * AdjoinRoot.root P
    rw [hmk]
    conv_lhs => rw [hqeq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem q54 (hD : 0 < D) {r s : ℚ}
    (h : algebraMap ℚ (q2 D) r + algebraMap ℚ (q2 D) s * q11 D = 0) :
    r = 0 ∧ s = 0 := by
  have hs : s = 0 := by
    by_contra hs0
    have hδ : q11 D = algebraMap ℚ (q2 D) (-r / s) := by
      have hsK : algebraMap ℚ (q2 D) s ≠ 0 := by
        intro h0
        exact hs0 ((algebraMap ℚ (q2 D)).injective (by rwa [map_zero]))
      have h1 : algebraMap ℚ (q2 D) s * q11 D = algebraMap ℚ (q2 D) (-r) := by
        rw [map_neg]
        linear_combination h
      have h2 : algebraMap ℚ (q2 D) s * algebraMap ℚ (q2 D) (-r / s) =
          algebraMap ℚ (q2 D) (-r) := by
        rw [← map_mul, mul_div_cancel₀ (-r) hs0]
      exact mul_left_cancel₀ hsK (h1.trans h2.symm)
    have hsqK : algebraMap ℚ (q2 D) ((-r / s) ^ 2) = algebraMap ℚ (q2 D) (-(D : ℚ)) := by
      simp only [map_pow, ← hδ, q20 D, map_neg, map_natCast]
    have hsqQ : (-r / s) ^ 2 = -(D : ℚ) := (algebraMap ℚ (q2 D)).injective hsqK
    have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
    nlinarith [sq_nonneg (-r / s), hsqQ, hDpos]
  subst hs
  simp only [map_zero, zero_mul, add_zero] at h
  have hr : r = 0 := (algebraMap ℚ (q2 D)).injective (by rwa [map_zero])
  exact ⟨hr, rfl⟩

noncomputable def q15 : q2 D →+* q2 D :=
  AdjoinRoot.lift (algebraMap ℚ (q2 D)) (-q11 D) (by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, neg_sq, q20]
    simp [map_natCast])

theorem q25 (r : ℚ) :
    q15 D (algebraMap ℚ (q2 D) r) = algebraMap ℚ (q2 D) r :=
  AdjoinRoot.lift_of _

theorem q55 : q15 D (q11 D) = -q11 D :=
  AdjoinRoot.lift_root _

theorem q43 {x : q2 D} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (q15 D x) := by
  obtain ⟨p, hp, hev⟩ := hx
  refine ⟨p, hp, ?_⟩
  have h1 := congrArg (q15 D) hev
  rw [map_zero, Polynomial.hom_eval₂] at h1
  have hcomp : (q15 D).comp (algebraMap ℤ (q2 D)) = algebraMap ℤ (q2 D) :=
    RingHom.ext_int _ _
  rwa [hcomp] at h1

theorem q19 {q : ℚ} (hq : IsIntegral ℤ (algebraMap ℚ (q2 D) q)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨p, hp, hev⟩ := hq
  have hqint : IsIntegral ℤ q := by
    refine ⟨p, hp, ?_⟩
    apply (algebraMap ℚ (q2 D)).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap ℚ (q2 D)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (q2 D) :=
      RingHom.ext_int _ _
    rwa [hcomp]
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hqint
  exact ⟨z, hz⟩

end Aux

noncomputable def quadIntEquivRingOfIntegers (D : ℕ) (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] :
    q0 (((D + 1) / 4 : ℕ) : ℤ) ≃+* 𝓞 (AdjoinRoot (X ^ 2 + C (D : ℚ))) := by
  have hD : 0 < D := by omega
  let k : ℤ := (((D + 1) / 4 : ℕ) : ℤ)
  have hk : 4 * k = (D : ℤ) + 1 := by omega
  refine RingEquiv.ofBijective (q68 D k hk) ⟨?_, ?_⟩
  · -- Injectivity
    intro z w hzw
    have hval := congrArg Subtype.val hzw
    change (z.x : q2 D) + (z.y : q2 D) * q7 D =
      (w.x : q2 D) + (w.y : q2 D) * q7 D at hval
    have h2 : algebraMap ℚ (q2 D) (2 * (z.x - w.x : ℚ) + (z.y - w.y : ℚ)) +
        algebraMap ℚ (q2 D) (z.y - w.y : ℚ) * q11 D = 0 := by
      have hω := q18 D
      have hmul : (2 : q2 D) * (((z.x : q2 D) + (z.y : q2 D) * q7 D) -
          ((w.x : q2 D) + (w.y : q2 D) * q7 D)) = 0 := by
        rw [hval, sub_self, mul_zero]
      simp only [map_add, map_sub, map_mul, map_intCast, map_ofNat]
      linear_combination hmul - ((z.y : q2 D) - (w.y : q2 D)) * hω
    obtain ⟨h1, h2'⟩ := q54 D hD h2
    have hy : z.y = w.y := by exact_mod_cast sub_eq_zero.mp h2'
    have hx : z.x = w.x := by
      have : (z.x : ℚ) = (w.x : ℚ) := by linarith [h1, h2']
      exact_mod_cast this
    apply q0.ext <;> assumption
  · -- Surjectivity
    rintro ⟨α, hα⟩
    obtain ⟨r, s, hrseq⟩ := q47 D α
    have hσα : IsIntegral ℤ (q15 D α) := q43 D hα
    have hσα_eq : q15 D α = algebraMap ℚ (q2 D) r - algebraMap ℚ (q2 D) s * q11 D := by
      rw [hrseq, map_add, map_mul, q25, q25, q55]
      ring
    have htr_int : IsIntegral ℤ (algebraMap ℚ (q2 D) (2 * r)) := by
      have hsum : α + q15 D α = algebraMap ℚ (q2 D) (2 * r) := by
        rw [hσα_eq, hrseq, map_mul, map_ofNat]
        ring
      rw [← hsum]
      exact hα.add hσα
    have hnm_int : IsIntegral ℤ (algebraMap ℚ (q2 D) (r ^ 2 + (D : ℚ) * s ^ 2)) := by
      have hprod : α * q15 D α = algebraMap ℚ (q2 D) (r ^ 2 + (D : ℚ) * s ^ 2) := by
        rw [hσα_eq, hrseq]
        simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination -(algebraMap ℚ (q2 D) s) ^ 2 * q20 D
      rw [← hprod]
      exact hα.mul hσα
    obtain ⟨t, ht⟩ := q19 D htr_int
    obtain ⟨n, hn⟩ := q19 D hnm_int
    let q : ℚ := 2 * s
    have hDq2 : (D : ℚ) * q ^ 2 = 4 * (n : ℚ) - (t : ℚ) ^ 2 := by
      rw [ht, hn]
      change (D : ℚ) * (2 * s) ^ 2 = 4 * (r ^ 2 + (D : ℚ) * s ^ 2) - (2 * r) ^ 2
      ring
    have hqden_eq : (q.den : ℤ) ^ 2 * (4 * n - t ^ 2) = (D : ℤ) * q.num ^ 2 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hqrat : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden0).mp (Rat.num_div_den q)
      have hQ : ((q.den : ℤ) ^ 2 * (4 * n - t ^ 2) : ℚ) = ((D : ℤ) * q.num ^ 2 : ℚ) := by
        push_cast
        rw [← hDq2, hqrat]
        ring
      exact_mod_cast hQ
    have hden_sq_dvd : q.den * q.den ∣ D := by
      have h1 : (q.den : ℤ) ^ 2 ∣ (D : ℤ) * q.num ^ 2 := ⟨4 * n - t ^ 2, hqden_eq.symm⟩
      have h2 : q.den * q.den ∣ D * q.num.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rw [sq_abs]
        simpa [sq] using h1
      have hcop : Nat.Coprime (q.den * q.den) (q.num.natAbs ^ 2) := by
        have hc := q.reduced.symm
        simpa [sq] using hc.pow 2 2
      exact hcop.dvd_of_dvd_mul_right h2
    have hden1 : q.den = 1 := Nat.isUnit_iff.mp (hsq q.den hden_sq_dvd)
    let u : ℤ := q.num
    have hu : (u : ℚ) = 2 * s := by
      have hnd := Rat.num_div_den q
      rw [hden1] at hnd
      simpa [u, q] using hnd
    have h4n : t ^ 2 + (D : ℤ) * u ^ 2 = 4 * n := by
      have hQ : ((t ^ 2 + (D : ℤ) * u ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
        push_cast
        rw [ht, hu, hn]
        ring
      exact_mod_cast hQ
    have hpar : (t - u) % 2 = 0 := by
      have ht2 : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := Int.emod_two_eq_zero_or_one u
      rcases ht2 with ht0 | ht1 <;> rcases hu2 with hu0 | hu1
      · omega
      · exfalso
        obtain ⟨a, ha⟩ : ∃ a, t = 2 * a := ⟨t / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, u = 2 * b + 1 := ⟨u / 2, by omega⟩
        rw [ha, hb] at h4n
        have hdiv4 : (4 : ℤ) ∣ (D : ℤ) :=
          ⟨n - a ^ 2 - (D : ℤ) * (b ^ 2 + b), by linarith⟩
        have hmod0 : (D : ℤ) % 4 = 0 := Int.emod_eq_zero_of_dvd hdiv4
        omega
      · exfalso
        obtain ⟨a, ha⟩ : ∃ a, t = 2 * a + 1 := ⟨t / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, u = 2 * b := ⟨u / 2, by omega⟩
        rw [ha, hb] at h4n
        have hdiv4 : (4 : ℤ) ∣ (1 : ℤ) :=
          ⟨n - a ^ 2 - a - (D : ℤ) * b ^ 2, by linarith⟩
        have hmod0 : (1 : ℤ) % 4 = 0 := Int.emod_eq_zero_of_dvd hdiv4
        omega
      · omega
    let x : ℤ := (t - u) / 2
    have h2x : 2 * x = t - u := by omega
    refine ⟨⟨x, u⟩, ?_⟩
    apply Subtype.ext
    change (x : q2 D) + (u : q2 D) * q7 D = α
    have h2eq : (2 : q2 D) * ((x : q2 D) + (u : q2 D) * q7 D) =
        (2 : q2 D) * α := by
      have hω := q18 D
      have htrK : (t : q2 D) = algebraMap ℚ (q2 D) (2 * r) := by
        rw [← ht]; simp
      have huK : (u : q2 D) = algebraMap ℚ (q2 D) (2 * s) := by
        rw [← hu]; simp
      have h2xK : (2 : q2 D) * (x : q2 D) = (t : q2 D) - (u : q2 D) := by
        exact_mod_cast h2x
      rw [hrseq]
      simp only [map_mul, map_ofNat] at htrK huK
      linear_combination h2xK + (u : q2 D) * hω + htrK + huK * q11 D
    exact mul_left_cancel₀ (by norm_num : (2 : q2 D) ≠ 0) h2eq


section Glue

open Polynomial
open scoped NumberField

theorem q30 {R S : Type*} [CommRing R] [CommRing S] [IsDedekindRing R]
    (e : R ≃+* S) : IsDedekindRing S := by
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  have : Ring.DimensionLEOne S := Ring.DimensionLEOne.of_ringEquiv e.symm
  have : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e
  refine (isDedekindRing_iff S (FractionRing S)).mpr
    ⟨inferInstance, inferInstance, fun {x} hx =>
      (IsIntegrallyClosed.isIntegral_iff (R := S) (K := FractionRing S)).mp hx⟩

theorem isDedekindDomain_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
    (e : R ≃+* S) : IsDedekindDomain S := by
  have : IsDedekindRing S := q30 e
  have : IsDomain S := MulEquiv.isDomain R e.symm.toMulEquiv
  exact inferInstance

theorem classNumber_eq_of_equivs {K : Type*} [Field K] [NumberField K] (D : ℕ) (k : ℤ)
    [IsDomain (q0 k)] (e1 : q0 k ≃+* 𝓞 K)
    (e2 : ClassGroup (q0 k) ≃ Quot (@q1.proper D))
    (e3 : Quot (@q1.proper D) ≃
      {f : ℤ × ℤ × ℤ // PartitionParity.IsReducedForm D f.1 f.2.1 f.2.2}) :
    NumberField.classNumber K = {⟨a, b, c⟩ : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D a b c}.ncard := by
  have h1 : NumberField.classNumber K = Nat.card (ClassGroup (q0 k)) := by
    rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (ClassGroup.mulEquiv e1).toEquiv).symm
  rw [h1, Nat.card_congr e2, Nat.card_congr e3, ← Nat.card_coe_set_eq]
  rfl

end Glue

end q4

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R1_H1_R1.H2 := by
  intro D hsq h3
  have hD : 0 < D := by omega
  let _ : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))) :=
    ⟨Polynomial.irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 hD)⟩
  let k : ℤ := (((D + 1) / 4 : ℕ) : ℤ)
  have hk : 4 * k - 1 = (D : ℤ) := by omega
  let e1 := q4.quadIntEquivRingOfIntegers D hsq h3
  have : IsDedekindDomain (q4.q0 k) :=
    q4.isDedekindDomain_of_ringEquiv e1.symm
  obtain ⟨e2⟩ := q4.classGroup_equiv_quot_proper_of_parts
    D hsq h3 k hk
    (fun _ _ _ hd => q4.q1.auto_primitive hsq hd)
    (fun I hI => q4.ideal_has_hnf hk hD I hI)
    (q4.formToIdeal h3 hk)
    (q4.formToIdeal_mem_iff h3 hk)
    (q4.formToIdeal_ne_bot h3 hk)
    (fun _ _ hfg => q4.formToIdeal_proper_equiv h3 hk hfg)
  obtain ⟨e3⟩ := q4.q1.gauss_reduction D hD
  have hcount := q4.classNumber_eq_of_equivs D k e1 e2 e3
  refine hcount.trans (congrArg Set.ncard ?_)
  ext p <;> rcases p with ⟨a, b, c⟩ <;> rfl

