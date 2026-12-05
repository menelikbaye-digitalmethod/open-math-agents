import OMAStatements.S_oeis_a195557
import Mathlib

namespace OMA.S_oeis_a195557

def PX (m : ℕ) : ℤ := (block m).2.1.1
def PY (m : ℕ) : ℤ := (block m).2.1.2
def RX (m : ℕ) : ℤ := (block m).2.2.1
def RY (m : ℕ) : ℤ := (block m).2.2.2
def UX (m : ℕ) : ℤ := (block m).1.1
def UY (m : ℕ) : ℤ := (block m).1.2

theorem PX_s (m : ℕ) : PX (m+1) = 2*PX m + 3*RX m := by
  simp only [PX, RX, block, add, twice]; ring
theorem PY_s (m : ℕ) : PY (m+1) = 2*PY m + 3*RY m := by
  simp only [PY, RY, block, add, twice]; ring
theorem RX_s (m : ℕ) : RX (m+1) = 3*PX m + 4*RX m := by
  simp only [PX, RX, block, add, twice]; ring
theorem RY_s (m : ℕ) : RY (m+1) = 3*PY m + 4*RY m := by
  simp only [PY, RY, block, add, twice]; ring
theorem UX_s (m : ℕ) : UX (m+1) = PX m + RX m := by
  simp only [UX, PX, RX, block, add]
theorem UY_s (m : ℕ) : UY (m+1) = PY m + RY m := by
  simp only [UY, PY, RY, block, add]

theorem Inv (m : ℕ) :
    0 < PX m ∧ 0 < PY m ∧ 0 < RX m ∧ 0 < RY m ∧ 0 < UX m ∧ 0 < UY m ∧
    PX m * RY m - PY m * RX m = (-1) ^ m ∧ UX m % 2 = 1 ∧ UY m % 2 = 1 ∧
    (m % 2 = 0 → PX m % 2 = 1 ∧ PY m % 2 = 0 ∧ RX m % 2 = 0 ∧ RY m % 2 = 1) ∧
    (m % 2 = 1 → PX m % 2 = 0 ∧ PY m % 2 = 1 ∧ RX m % 2 = 1 ∧ RY m % 2 = 0) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [PX, PY, RX, RY, UX, UY, block]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ih
    rw [PX_s, PY_s, RX_s, RY_s, UX_s, UY_s]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, ?_, ?_⟩
    · rw [pow_succ, ← h7]; ring
    · intro h
      have : k % 2 = 1 := by omega
      have := h11 this
      omega
    · intro h
      have : k % 2 = 0 := by omega
      have := h10 this
      omega

theorem sgn (m : ℕ) : (-1:ℤ)^m = 1 ∨ (-1:ℤ)^m = -1 := by
  rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]

theorem coP (m : ℕ) : IsCoprime (PX m) (PY m) := by
  obtain ⟨_, _, _, _, _, _, h7, _⟩ := Inv m
  rcases sgn m with h | h
  · exact ⟨RY m, -RX m, by linarith⟩
  · exact ⟨-RY m, RX m, by linarith⟩

theorem coR (m : ℕ) : IsCoprime (RX m) (RY m) := by
  obtain ⟨_, _, _, _, _, _, h7, _⟩ := Inv m
  rcases sgn m with h | h
  · exact ⟨-PY m, PX m, by linarith⟩
  · exact ⟨PY m, -PX m, by linarith⟩

theorem coU (m : ℕ) : IsCoprime (UX m) (UY m) := by
  cases m with
  | zero => exact ⟨1, 0, by simp [UX, UY, block]⟩
  | succ k =>
    obtain ⟨_, _, _, _, _, _, h7, _⟩ := Inv k
    rw [UX_s, UY_s]
    rcases sgn k with h | h
    · exact ⟨RY k, -RX k, by linarith⟩
    · exact ⟨-RY k, RX k, by linarith⟩

theorem cop_sub (x y : ℤ) (h : IsCoprime x y) : IsCoprime (x^2 - y^2) (x*y) := by
  have h1 : IsCoprime (x^2 - y^2) x := by
    have h' : IsCoprime (-y^2) x := (h.symm.pow_left (m := 2)).neg_left
    have := h'.add_mul_left_left x
    have e : x^2 - y^2 = -y^2 + x*x := by ring
    rw [e]; exact this
  have h2 : IsCoprime (x^2 - y^2) y := by
    have h' : IsCoprime (x^2) y := h.pow_left
    have := h'.add_mul_left_left (-y)
    have e : x^2 - y^2 = x^2 + y*(-y) := by ring
    rw [e]; exact this
  exact h1.mul_right h2

theorem num_opp (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hc : IsCoprime x y) (hp : (x + y) % 2 = 1) :
    (((x:ℚ)^2 - (y:ℚ)^2) / (2*(x:ℚ)*(y:ℚ))).num = x^2 - y^2 := by
  have e : ((x:ℚ)^2 - (y:ℚ)^2) / (2*(x:ℚ)*(y:ℚ)) = ((x^2 - y^2 : ℤ):ℚ) / ((2*(x*y) : ℤ):ℚ) := by
    push_cast; ring
  rw [e]
  have h1 := cop_sub x y hc
  have h2 : IsCoprime (x^2 - y^2) 2 := by
    have : Odd (x^2 - y^2) := by
      have : (x^2 - y^2) = (x+y)*(x-y) := by ring
      rw [this]
      apply Int.odd_mul.mpr
      constructor <;> rw [Int.odd_iff] <;> omega
    obtain ⟨k, hk⟩ := this
    exact ⟨1, -k, by linarith⟩
  have h3 : IsCoprime (x^2 - y^2) (2*(x*y)) := h2.mul_right h1
  apply Rat.num_div_eq_of_coprime (by positivity)
  exact Int.isCoprime_iff_gcd_eq_one.mp h3

theorem num_oo (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hc : IsCoprime x y)
    (hx2 : x % 2 = 1) (hy2 : y % 2 = 1) :
    (((x:ℚ)^2 - (y:ℚ)^2) / (2*(x:ℚ)*(y:ℚ))).num * 2 = x^2 - y^2 := by
  have hd : (2:ℤ) ∣ x^2 - y^2 := by
    have : (x^2 - y^2) = (x+y)*(x-y) := by ring
    rw [this]
    apply Dvd.dvd.mul_right
    omega
  obtain ⟨h, hh⟩ := hd
  have e : ((x:ℚ)^2 - (y:ℚ)^2) / (2*(x:ℚ)*(y:ℚ)) = ((h : ℤ):ℚ) / ((x*y : ℤ):ℚ) := by
    have : ((x:ℚ)^2 - (y:ℚ)^2) = 2 * (h:ℚ) := by exact_mod_cast hh
    rw [this]
    have hx0 : (x:ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy0 : (y:ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast
    field_simp
  rw [e]
  have h1 := cop_sub x y hc
  rw [hh] at h1
  have h3 : IsCoprime h (x*y) := IsCoprime.of_mul_left_right h1
  rw [Rat.num_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp h3)]
  linarith

def g (n : ℕ) : ℤ := if n % 3 = 0 then 2 else 1
def q (n : ℕ) : ℤ := (conv n).1^2 - (conv n).2^2

theorem conv0 (m : ℕ) : conv (3*m) = (UX m, UY m) := by
  have h1 : (3*m)/3 = m := by omega
  have h2 : (3*m)%3 = 0 := by omega
  simp [conv, h1, h2, UX, UY]
theorem conv1 (m : ℕ) : conv (3*m+1) = (PX m, PY m) := by
  have h1 : (3*m+1)/3 = m := by omega
  have h2 : (3*m+1)%3 = 1 := by omega
  simp [conv, h1, h2, PX, PY]
theorem conv2 (m : ℕ) : conv (3*m+2) = (RX m, RY m) := by
  have h1 : (3*m+2)/3 = m := by omega
  have h2 : (3*m+2)%3 = 2 := by omega
  simp [conv, h1, h2, RX, RY]

theorem a_mul (n : ℕ) : a n * g n = q n := by
  obtain ⟨m, hm⟩ : ∃ m, n = 3*m ∨ n = 3*m+1 ∨ n = 3*m+2 := ⟨n/3, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := Inv m
  have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm with rfl | rfl | rfl
  · have hg : g (3*m) = 2 := by simp [g]
    rw [hg]
    simp only [a, q, conv0]
    exact num_oo _ _ h5 h6 (coU _) h8 h9
  · have hg : g (3*m+1) = 1 := by simp [g]
    rw [hg, mul_one]
    simp only [a, q, conv1]
    refine num_opp _ _ h1 h2 (coP _) ?_
    rcases hpar with hp | hp
    · have := h10 hp; omega
    · have := h11 hp; omega
  · have hg : g (3*m+2) = 1 := by simp [g]
    rw [hg, mul_one]
    simp only [a, q, conv2]
    refine num_opp _ _ h3 h4 (coR _) ?_
    rcases hpar with hp | hp
    · have := h10 hp; omega
    · have := h11 hp; omega

theorem sq_rec (X : ℕ → ℤ) (h : ∀ m, X (m+2) = 6 * X (m+1) + X m) (m : ℕ) :
    X (m+3)^2 = 37 * X (m+2)^2 + 37 * X (m+1)^2 - X m ^2 := by
  have e2 := h m
  have e3 : X (m+3) = 37 * X (m+1) + 6 * X m := by
    have := h (m+1)
    rw [show m+1+2 = m+3 from rfl, show m+1+1 = m+2 from rfl] at this
    rw [this, e2]; ring
  rw [e3, e2]; ring

theorem PX_r (m : ℕ) : PX (m+2) = 6 * PX (m+1) + PX m := by
  rw [PX_s (m+1), RX_s m, PX_s m]; ring
theorem PY_r (m : ℕ) : PY (m+2) = 6 * PY (m+1) + PY m := by
  rw [PY_s (m+1), RY_s m, PY_s m]; ring
theorem RX_r (m : ℕ) : RX (m+2) = 6 * RX (m+1) + RX m := by
  rw [RX_s (m+1), RX_s m, PX_s m]; ring
theorem RY_r (m : ℕ) : RY (m+2) = 6 * RY (m+1) + RY m := by
  rw [RY_s (m+1), RY_s m, PY_s m]; ring
theorem UX_r (m : ℕ) : UX (m+2) = 6 * UX (m+1) + UX m := by
  cases m with
  | zero => simp [UX, block, add, twice]
  | succ k =>
    show UX (k+3) = 6 * UX (k+2) + UX (k+1)
    rw [UX_s (k+2), UX_s (k+1), UX_s k, PX_r k, RX_r k]; ring
theorem UY_r (m : ℕ) : UY (m+2) = 6 * UY (m+1) + UY m := by
  cases m with
  | zero => simp [UY, block, add, twice]
  | succ k =>
    show UY (k+3) = 6 * UY (k+2) + UY (k+1)
    rw [UY_s (k+2), UY_s (k+1), UY_s k, PY_r k, RY_r k]; ring

theorem key (X Y : ℕ → ℤ) (hx : ∀ m, X (m+2) = 6 * X (m+1) + X m)
    (hy : ∀ m, Y (m+2) = 6 * Y (m+1) + Y m) (m : ℕ) :
    (X (m+3)^2 - Y (m+3)^2) = 37 * (X (m+2)^2 - Y (m+2)^2) + 37 * (X (m+1)^2 - Y (m+1)^2)
      - (X m^2 - Y m^2) := by
  have := sq_rec X hx m
  have := sq_rec Y hy m
  linarith

theorem q_rec (n : ℕ) : q (n+9) = 37 * q (n+6) + 37 * q (n+3) - q n := by
  obtain ⟨m, hm⟩ : ∃ m, n = 3*m ∨ n = 3*m+1 ∨ n = 3*m+2 := ⟨n/3, by omega⟩
  rcases hm with rfl | rfl | rfl
  · have := key UX UY UX_r UY_r m
    simp only [q, show 3*m+9 = 3*(m+3) from by ring, show 3*m+6 = 3*(m+2) from by ring,
      show 3*m+3 = 3*(m+1) from by ring, conv0]
    exact this
  · have := key PX PY PX_r PY_r m
    simp only [q, show 3*m+1+9 = 3*(m+3)+1 from by ring, show 3*m+1+6 = 3*(m+2)+1 from by ring,
      show 3*m+1+3 = 3*(m+1)+1 from by ring, conv1]
    exact this
  · have := key RX RY RX_r RY_r m
    simp only [q, show 3*m+2+9 = 3*(m+3)+2 from by ring, show 3*m+2+6 = 3*(m+2)+2 from by ring,
      show 3*m+2+3 = 3*(m+1)+2 from by ring, conv2]
    exact this

theorem a_rec (n : ℕ) : a (n+9) = 37 * a (n+6) + 37 * a (n+3) - a n := by
  have hg9 : g (n+9) = g n := by simp only [g]; congr 1; simp only [eq_iff_iff]; omega
  have hg6 : g (n+6) = g n := by simp only [g]; congr 1; simp only [eq_iff_iff]; omega
  have hg3 : g (n+3) = g n := by simp only [g]; congr 1; simp only [eq_iff_iff]; omega
  have hpos : g n ≠ 0 := by unfold g; split_ifs <;> norm_num
  have e := q_rec n
  rw [← a_mul, ← a_mul, ← a_mul, ← a_mul, hg9, hg6, hg3] at e
  apply mul_right_cancel₀ hpos
  linarith

open PowerSeries in
theorem gf : ((1-37*X^3-37*X^6+X^9) * mk a : ℤ⟦X⟧) =
      -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
  have hR : (-X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) : ℤ⟦X⟧) =
      C (5:ℤ) * X + C (7:ℤ) * X^2 + C (12:ℤ) * X^3 - C (30:ℤ) * X^4 + C (42:ℤ) * X^5
        + X^7 - X^8 := by
    simp only [map_ofNat]; ring
  have hL : ((1-37*X^3-37*X^6+X^9) * mk a : ℤ⟦X⟧) =
      mk a - C (37:ℤ) * (X^3 * mk a) - C (37:ℤ) * (X^6 * mk a) + X^9 * mk a := by
    simp only [map_ofNat]; ring
  rw [hR, hL]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> decide +kernel
  · have e := a_rec (n - 9)
    rw [show n - 9 + 9 = n from by omega, show n - 9 + 6 = n - 3 from by omega,
      show n - 9 + 3 = n - 6 from by omega] at e
    have hh : ∀ k : ℕ, k < 9 → n ≠ k := by omega
    simp [h, hh, show 3 ≤ n by omega, show 6 ≤ n by omega]
    linarith

end OMA.S_oeis_a195557

theorem OMA.solution : type_of% @OMA.S_oeis_a195557.main :=
  ⟨OMA.S_oeis_a195557.a_rec, OMA.S_oeis_a195557.gf⟩
