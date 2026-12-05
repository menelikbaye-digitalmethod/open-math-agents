import OMAStatements.S_oeis_a188070

/-!
# The partial sums conjecture for A188070

Credit: @chuyeow. Proved with Codex and Claude Code (Fable 5.2).

Write s = (√3 − 1)/2. The nth position of a 1 is n + ⌈n s⌉.
The peaks before successive reciprocal steps are reversed finite continued
fractions. The first differing digit is controlled by a record minimum
of the fractional parts of multiples of s. All such records have odd index.
The peaks approach the infinite continued fraction from below.
-/

/-! ## The quadratic slope and its action on fractional parts -/

namespace A188070Proof
noncomputable section

def s : ℝ := (Real.sqrt 3 - 1) / 2
def f (k : ℕ) : ℤ := ⌊(k : ℝ) * s⌋
def r (k : ℕ) : ℝ := (k : ℝ) * s - (f k : ℝ)
def d : ℝ := 1 - 2*s

theorem sqrt_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

theorem s_bounds : 1/3 < s ∧ s < 1/2 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have := Real.sqrt_nonneg (3 : ℝ)
  unfold s
  constructor <;> nlinarith
theorem s_pos : 0 < s := by linarith [s_bounds.1]
theorem s_quad : 2*s^2 + 2*s = 1 := by
  unfold s
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
theorem d_bounds : 0 < d ∧ d < 1 := by
  unfold d
  constructor <;> linarith [s_bounds.1, s_bounds.2]

theorem s_irr : Irrational s := by
  have h : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
  simpa [s] using (h.sub_natCast 1).div_intCast (m := 2) (by decide)

theorem r_nonneg (k : ℕ) : 0 ≤ r k := sub_nonneg.mpr (Int.floor_le _)
theorem r_lt_one (k : ℕ) : r k < 1 := by
  unfold r f
  linarith [Int.lt_floor_add_one ((k:ℝ)*s)]
theorem r_pos {k : ℕ} (hk : 0 < k) : 0 < r k := by
  refine lt_of_le_of_ne (r_nonneg k) ?_
  intro h
  exact (s_irr.natCast_mul (Nat.ne_of_gt hk)).ne_int (f k) (by unfold r at h; linarith)

theorem f_nonneg (k : ℕ) : 0 ≤ f k := Int.floor_nonneg.mpr (mul_nonneg (by positivity) s_pos.le)
@[simp] theorem f_zero : f 0 = 0 := by simp [f]
@[simp] theorem r_zero : r 0 = 0 := by simp [r]

theorem realize {k : ℕ} {p : ℤ} {x : ℝ} (hx : (k:ℝ)*s = (p:ℝ)+x)
    (h0 : 0 ≤ x) (h1 : x < 1) : f k = p ∧ r k = x := by
  have h : f k = p := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨h, by unfold r; rw [h]; linarith⟩

theorem step (k : ℕ) : f (k+1) = f k ∨ f (k+1) = f k + 1 := by
  have h := r_nonneg k
  have h' := r_nonneg (k+1)
  have u := r_lt_one k
  have u' := r_lt_one (k+1)
  unfold r at *
  push_cast at *
  have a : ((f k : ℤ):ℝ)-1 < (f (k+1):ℝ) := by linarith [s_pos]
  have b : (f (k+1):ℝ) < (f k:ℝ)+2 := by linarith [s_bounds.2]
  have aa : f k - 1 < f (k+1) := by exact_mod_cast a
  have bb : f (k+1) < f k+2 := by exact_mod_cast b
  omega

theorem forward (u : ℕ) : ∃ j : ℕ, (j:ℤ) = 3*(u:ℤ)+2*f u ∧
    r j = d * r u := by
  let j := 3*u+2*(f u).toNat
  have hj : (j:ℤ) = 3*(u:ℤ)+2*f u := by simp [j, Int.toNat_of_nonneg (f_nonneg u)]
  have hj' : (j:ℝ) = 3*(u:ℝ)+2*(f u:ℝ) := by exact_mod_cast hj
  have h : (j:ℝ)*s = (((u:ℤ)+f u:ℤ):ℝ)+d*r u := by
    rw [hj']; unfold d r
    push_cast
    linear_combination (u:ℝ) * s_quad
  have h0 := mul_nonneg d_bounds.1.le (r_nonneg u)
  have h1 : d * r u < 1 := by nlinarith [mul_lt_mul_of_pos_left (r_lt_one u) d_bounds.1, d_bounds.2]
  exact ⟨j, hj, (realize h h0 h1).2⟩

end
end A188070Proof

/-! ## Record minima occur at odd indices and approach zero -/

namespace A188070Proof
noncomputable section

theorem f_mono : Monotone f := fun _ _ h =>
  Int.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) s_pos.le)

theorem record_parity (k : ℕ) (hk : 0 < k) (he : k % 2 = 0) :
    ∃ j, 0 < j ∧ j < k ∧ j % 2 = 1 ∧ r j < r k := by
  induction k using Nat.strong_induction_on with | h k ih =>
  have fs := s_bounds
  have h1 := realize (k:=1) (p:=0) (x:=s) (by simp) s_pos.le (by linarith)
  have h2 := realize (k:=2) (p:=0) (x:=2*s) (by norm_num) (by linarith) (by linarith)
  by_cases low : k < 4
  · have : k=2 := by omega
    subst k
    exact ⟨1, by decide, by decide, by decide, by rw [h1.2, h2.2]; linarith [s_pos]⟩
  have h3 := realize (k:=3) (p:=1) (x:=3*s-1) (by norm_num) (by linarith) (by linarith)
  by_cases big : r 3 < r k
  · exact ⟨3, by decide, by omega, by decide, big⟩
  have hs : r k ≤ d*s := by
    rw [h3.2] at big
    unfold d
    nlinarith [s_quad]
  let p := f k
  have hk4 : (4:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
  have hp : 1 ≤ p := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk4 s_pos.le]
  have hr := r_pos hk
  change 0 < (k:ℝ)*s-(p:ℝ) at hr
  have hpk : 2*p < (k:ℤ) := by
    have : 2*(p:ℝ) < (k:ℝ) := by nlinarith [mul_lt_mul_of_pos_left fs.2 (show (0:ℝ)<k by positivity)]
    exact_mod_cast this
  let K := k-2*p.toNat
  let P := 3*p-(k:ℤ)
  have hp' : (p.toNat:ℤ)=p := Int.toNat_of_nonneg (by omega)
  have hK : (K:ℤ) = (k:ℤ)-2*p := by dsimp [K]; omega
  have hK' : (K:ℝ) = (k:ℝ)-2*(p:ℝ) := by exact_mod_cast hK
  have hK0 : 0 < K := by omega
  have hKk : K < k := by omega
  have hKe : K % 2 = 0 := by dsimp [K]; omega
  have hP : (P:ℝ)=3*(p:ℝ)-(k:ℝ) := by simp [P]
  have hid : d*((K:ℝ)*s-(P:ℝ))=r k := by
    rw [hK', hP]; unfold d r; change _ = (k:ℝ)*s-(p:ℝ)
    linear_combination (2*(p:ℝ)-(k:ℝ)) * s_quad
  let x := (K:ℝ)*s-(P:ℝ)
  change d*x = r k at hid
  have hx0 : 0 ≤ x := by
    have := r_pos hk
    by_contra! hn
    have := mul_neg_of_pos_of_neg d_bounds.1 hn
    linarith
  have hx1 : x < 1 := by
    have h : x ≤ s := (mul_le_mul_iff_right₀ d_bounds.1).mp (by simpa only [hid] using hs)
    linarith
  have hre := realize (k:=K) (p:=P) (x:=x) (by dsimp [x]; ring) hx0 hx1
  obtain ⟨u, hu, huk, huo, hur⟩ := ih K hKk hK0 hKe
  obtain ⟨j, hj, hjr⟩ := forward u
  have hfu := f_nonneg u
  have hfuk := f_mono huk.le
  rw [hre.1] at hfuk
  have hrev : 3*(K:ℤ)+2*P=(k:ℤ) := by dsimp [P]; omega
  refine ⟨j, by omega, by omega, by omega, ?_⟩
  rw [hjr, ← hid, ← hre.2]
  exact mul_lt_mul_of_pos_left hur d_bounds.1

theorem arbitrarily_long (m : ℕ) : ∃ j > m, ∀ i, 0 < i → i ≤ m → r j < r i := by
  induction m with
  | zero => exact ⟨1, by decide, by omega⟩
  | succ m ih =>
    obtain ⟨a, ha, har⟩ := ih
    let u := if r a < r (m+1) then a else m+1
    have hule : r u ≤ r (m+1) := by dsimp [u]; split <;> linarith
    have hua : r u ≤ r a := by dsimp [u]; split <;> linarith
    have hu : m+1 ≤ u := by dsimp [u]; split <;> omega
    obtain ⟨j, hj, he⟩ := forward u
    have hf := f_nonneg u
    have hlt : r j < r u := by rw [he]; nlinarith [mul_lt_mul_of_pos_right d_bounds.2 (r_pos (show 0<u by omega))]
    refine ⟨j, by omega, fun i hi him => ?_⟩
    rcases Nat.eq_or_lt_of_le him with h|h
    · simpa [h] using hlt.trans_le hule
    · exact (hlt.trans_le hua).trans (har i hi (by omega))

end
end A188070Proof

/-! ## Comparing the forward digits with their finite reversals -/

namespace A188070Proof
noncomputable section

def cap (n : ℕ) : ℤ := if n = 0 then 0 else f n+1
def U (i : ℕ) : ℤ := 1+cap (i+1)-cap i

@[simp] theorem cap_zero : cap 0=0 := by simp [cap]
theorem cap_pos {n : ℕ} (hn : 0 < n) : cap n=f n+1 := if_neg (by omega)
theorem cap_eq_ceil (n : ℕ) : cap n = ⌈(n:ℝ)*s⌉ := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  rw [cap_pos h]
  symm
  apply Int.ceil_eq_iff.mpr
  have l := r_pos h
  have u := r_lt_one n
  unfold r at *
  push_cast; constructor <;> linarith

@[simp] theorem U_zero : U 0=2 := by
  have hf : f 1 = 0 := (realize (k:=1) (p:=0) (x:=s) (by simp) s_pos.le (by linarith [s_bounds.2])).1
  simp [U, cap, hf]
theorem U_pos_formula {i : ℕ} (hi : 0 < i) : U i=1+f (i+1)-f i := by
  rw [U, cap_pos (by omega), cap_pos hi]; ring
theorem U_digits (i : ℕ) : U i=1 ∨ U i=2 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [U_pos_formula (Nat.succ_pos i)]
    rcases step i.succ with h|h <;> rw [h] <;> omega

theorem prefix_formula {m j : ℕ} (hm : 0 < m) (hmj : m ≤ j) :
    cap j - cap (j-m) = cap m - (if r m < r j then 1 else 0) := by
  rcases Nat.eq_or_lt_of_le hmj with h|h
  · simp [h]
  rw [cap_pos (by omega), cap_pos (show 0 < j-m by omega), cap_pos hm]
  have hid : ((j-m:ℕ):ℝ)*s = ((f j - f m : ℤ):ℝ)+(r j-r m) := by
    rw [Nat.cast_sub hmj]; unfold r; push_cast; ring
  have hsub := r_pos (show 0 < j-m by omega)
  have hj0 := r_nonneg j
  have hm0 := r_nonneg m
  have hj1 := r_lt_one j
  have hm1 := r_lt_one m
  by_cases hr : r m < r j
  · rw [if_pos hr]
    have := (realize hid (by linarith) (by linarith)).1
    omega
  · rw [if_neg hr]
    have hne : r j ≠ r m := by
      intro he
      have := (realize hid (by linarith) (by linarith)).2
      linarith
    have hh : ((j-m:ℕ):ℝ)*s = ((f j-f m-1:ℤ):ℝ)+(r j-r m+1) := by push_cast at hid ⊢; linarith
    have := (realize hh (by linarith) (by rcases lt_or_eq_of_le (le_of_not_gt hr) with h|h <;> first | linarith | exact (hne h).elim)).1
    omega

theorem prefix_agree {j m : ℕ} (h : m ≤ j) (hgood : ∀ i, 0 < i → i ≤ m → ¬ r i < r j) :
    ∀ i, i < m → U (j-1-i)=U i := by
  intro i hi
  have ha := prefix_formula (m:=i+1) (j:=j) (by omega) (by omega)
  rw [if_neg (hgood _ (by omega) (by omega))] at ha
  have hb : cap j - cap (j-i) = cap i := by
    by_cases hz : i=0
    · simp [hz]
    simpa only [if_neg (hgood i (by omega) (by omega)), sub_zero] using prefix_formula (m:=i) (j:=j) (by omega) (by omega)
  have he : j-1-i+1=j-i := by omega
  have he' : j-1-i=j-(i+1) := by omega
  unfold U
  rw [he, he']; omega

theorem digit_drop {j m : ℕ} (hm : 0 < m) (hmj : m < j) (hlt : r m < r j)
    (hgood : ∀ i, 0 < i → i < m → ¬ r i < r j) : U (j-m)+1=U (m-1) := by
  have ha := prefix_formula hm hmj.le
  rw [if_pos hlt] at ha
  have hb : cap j - cap (j-(m-1)) = cap (m-1) := by
    by_cases h : m=1
    · simp [h]
    simpa only [if_neg (hgood (m-1) (by omega) (by omega)), sub_zero] using
      prefix_formula (m:=m-1) (j:=j) (by omega) (by omega)
  unfold U
  rw [show j-m+1=j-(m-1) by omega, show m-1+1=m by omega]
  omega

end
end A188070Proof

/-! ## Reciprocal times and peak heights in the original rational recurrence -/

namespace A188070Proof
open OMA.S_oeis_a188070
noncomputable section

/-- Position just after the `j`-th peak. -/
def b (j : ℕ) : ℕ := 2*j + (f j).toNat
/-- Height of the `j`-th peak. -/
def H (j : ℕ) : ℝ := ((g (b j - 1) : ℚ) : ℝ)
/-- The integer digit linking consecutive peaks. -/
def D (j : ℕ) : ℤ := 1 + f (j+1) - f j

private def K (j : ℕ) : ℕ := j + (f j).toNat

private theorem hR : Real.sqrt 3 = 1 + 2*s := by unfold s; ring

private theorem key (j : ℕ) : (K j : ℝ) * Real.sqrt 3 = (b j : ℝ) - 2*(s * r j) := by
  have hf : (((f j).toNat : ℕ) : ℝ) = (f j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (f_nonneg j)
  unfold K b
  push_cast
  rw [hf, hR]
  unfold r
  linear_combination (j:ℝ) * s_quad

private theorem key1 (j : ℕ) :
    ((K j + 1 : ℕ) : ℝ) * Real.sqrt 3 = (b j : ℝ) - 2*(s * r j) + 1 + 2*s := by
  push_cast
  linear_combination key j + hR

private theorem key2 (j : ℕ) :
    ((K j + 1 + 1 : ℕ) : ℝ) * Real.sqrt 3 = (b j : ℝ) - 2*(s * r j) + 2 + 4*s := by
  push_cast
  linear_combination key j + 2 * hR

private theorem t_bounds {j : ℕ} (hj : 0 < j) : 0 < s * r j ∧ s * r j < s :=
  ⟨mul_pos s_pos (r_pos hj), by nlinarith [s_pos, r_lt_one j]⟩

private theorem fl0 {j : ℕ} (hj : 0 < j) : ⌊(K j : ℝ) * Real.sqrt 3⌋ = (b j : ℤ) - 1 := by
  have := t_bounds hj
  rw [Int.floor_eq_iff, key]
  push_cast
  constructor <;> linarith [s_bounds.1, s_bounds.2]

private theorem fl1 {j : ℕ} (hj : 0 < j) :
    ⌊((K j + 1 : ℕ) : ℝ) * Real.sqrt 3⌋ = (b j : ℤ) + 1 := by
  have := t_bounds hj
  rw [Int.floor_eq_iff, key1]
  push_cast
  constructor <;> linarith [s_bounds.1, s_bounds.2]

private theorem r_step (j : ℕ) :
    (f (j+1) = f j ∧ r j + s < 1) ∨ (f (j+1) = f j + 1 ∧ 1 < r j + s) := by
  have e : r (j+1) = r j + s - ((f (j+1) : ℝ) - f j) := by unfold r; push_cast; ring
  rcases step j with h | h
  · left
    have h' : (f (j+1) : ℝ) = f j := by exact_mod_cast h
    exact ⟨h, by linarith [r_lt_one (j+1)]⟩
  · right
    have h' : (f (j+1) : ℝ) = f j + 1 := by exact_mod_cast h
    exact ⟨h, by linarith [r_pos (Nat.succ_pos j)]⟩

private theorem fl2a {j : ℕ} (h : r j + s < 1) :
    (b j : ℤ) + 3 ≤ ⌊((K j + 1 + 1 : ℕ) : ℝ) * Real.sqrt 3⌋ := by
  rw [Int.le_floor, key2]
  push_cast
  have := mul_pos s_pos (by linarith : 0 < 1 - s - r j)
  nlinarith [s_quad]

private theorem fl2b {j : ℕ} (hj : 0 < j) (h : 1 < r j + s) :
    ⌊((K j + 1 + 1 : ℕ) : ℝ) * Real.sqrt 3⌋ = (b j : ℤ) + 2 := by
  have := t_bounds hj
  rw [Int.floor_eq_iff, key2]
  push_cast
  have := mul_pos s_pos (by linarith : 0 < r j + s - 1)
  constructor
  · linarith [s_bounds.1]
  · nlinarith [s_quad]

private theorem notIn (k n : ℕ) (h1 : ⌊(k : ℝ) * Real.sqrt 3⌋ < (n : ℤ))
    (h2 : (n : ℤ) < ⌊((k + 1 : ℕ) : ℝ) * Real.sqrt 3⌋) : ¬ InA022838 n := by
  rintro ⟨k', _, hk'⟩
  rcases Nat.lt_or_ge k k' with h | h
  · have : ((k + 1 : ℕ) : ℝ) * Real.sqrt 3 ≤ (k' : ℝ) * Real.sqrt 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg 3)
    have := Int.floor_le_floor this
    omega
  · have : (k' : ℝ) * Real.sqrt 3 ≤ (k : ℝ) * Real.sqrt 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg 3)
    have := Int.floor_le_floor this
    omega

private theorem g_succ_pos {m : ℕ} (h : InA022838 (m + 1)) : g (m + 1) = g m + 1 := by
  rw [g]; exact if_pos h

private theorem g_succ_neg {m : ℕ} (h : ¬ InA022838 (m + 1)) : g (m + 1) = (g m)⁻¹ := by
  rw [g]; exact if_neg h

theorem b_pos {j : ℕ} (hj : 0 < j) : 2 ≤ b j := by unfold b; omega

theorem b_succ (j : ℕ) : b (j+1) = b j + 1 + (D j).toNat := by
  have := f_nonneg j
  unfold b D
  rcases step j with h | h <;> rw [h] <;> omega

theorem D_cases (j : ℕ) : D j = 1 ∨ D j = 2 := by
  unfold D
  rcases step j with h | h <;> omega

private theorem g_b {j : ℕ} (hj : 0 < j) : g (b j) = (g (b j - 1))⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n, b j = n + 1 := ⟨b j - 1, by have := b_pos hj; omega⟩
  have h0 := fl0 hj
  have h1 := fl1 hj
  rw [hn] at h0 h1 ⊢
  rw [Nat.add_sub_cancel]
  exact g_succ_neg (notIn (K j) _ (by omega) (by omega))

private theorem g_b1 {j : ℕ} (hj : 0 < j) : g (b j + 1) = (g (b j - 1))⁻¹ + 1 := by
  rw [← g_b hj]
  exact g_succ_pos ⟨K j + 1, by omega, by rw [fl1 hj]; push_cast; ring⟩

private theorem g_b2 {j : ℕ} (hj : 0 < j) (h : 1 < r j + s) :
    g (b j + 1 + 1) = (g (b j - 1))⁻¹ + 1 + 1 := by
  rw [← g_b1 hj]
  exact g_succ_pos ⟨K j + 1 + 1, by omega, by rw [fl2b hj h]; push_cast; ring⟩

private theorem g_b2' {j : ℕ} (hj : 0 < j) (h : r j + s < 1) :
    g (b j + 1 + 1) = (g (b j + 1))⁻¹ := by
  have h1 := fl1 hj
  have h2 := fl2a h
  exact g_succ_neg (notIn (K j + 1) _ (by rw [h1]; push_cast; omega)
    (lt_of_lt_of_le (by push_cast; omega) h2))

private theorem f_one : f 1 = 0 := by
  unfold f
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith [s_bounds.1, s_bounds.2]

theorem b_one : b 1 = 2 := by unfold b; rw [f_one]; rfl

theorem H_one : H 1 = 2 := by
  have hin : InA022838 (0 + 1) := by
    refine ⟨1, le_rfl, ?_⟩
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith [sqrt_bounds.1, sqrt_bounds.2]
  have : g 1 = 2 := by
    have := g_succ_pos hin
    rw [this, g]; norm_num
  unfold H
  rw [b_one, show (2 - 1 : ℕ) = 1 from rfl, this]
  norm_num

theorem H_succ {j : ℕ} (hj : 0 < j) : H (j+1) = (D j : ℝ) + (H j)⁻¹ := by
  have hb := b_succ j
  rcases r_step j with ⟨h, hr⟩ | ⟨h, hr⟩
  · have hD : D j = 1 := by unfold D; omega
    rw [hD] at hb ⊢
    unfold H
    rw [hb, show b j + 1 + (1 : ℤ).toNat - 1 = b j + 1 from rfl, g_b1 hj]
    push_cast; ring
  · have hD : D j = 2 := by unfold D; omega
    rw [hD] at hb ⊢
    unfold H
    rw [hb, show b j + 1 + (2 : ℤ).toNat - 1 = b j + 1 + 1 from rfl, g_b2 hj hr]
    push_cast; ring

theorem H_bounds {j : ℕ} (hj : 0 < j) : 1 ≤ H j ∧ H j ≤ 3 := by
  induction j, hj using Nat.le_induction with
  | base => rw [H_one]; norm_num
  | succ j hj ih =>
    rw [H_succ hj]
    have h0 : 0 < (H j)⁻¹ := inv_pos.mpr (by linarith [ih.1])
    have h1 : (H j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ih.1
    rcases D_cases j with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith

private theorem aux {j : ℕ} (hj : 0 < j) :
    ∀ m, m < b j → ∃ i, 0 < i ∧ ((g m : ℚ) : ℝ) ≤ H i := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro m hm
    rw [b_one] at hm
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [H_one]
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · rw [g]; norm_num
    · have := H_one
      unfold H at this
      rw [b_one] at this
      exact this.le
  | succ j hj ih =>
    intro m hm
    have hb := b_succ j
    have hH := H_succ hj
    have hB := H_bounds hj
    have h1 : (H j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB.1
    have hcase : m < b j ∨ m = b j ∨ m = b j + 1 ∨ m = b (j+1) - 1 := by
      rcases D_cases j with h | h <;> rw [h] at hb <;>
        simp at hb <;> omega
    rcases hcase with h | rfl | rfl | rfl
    · exact ih m h
    · refine ⟨j, hj, ?_⟩
      rw [g_b hj]
      push_cast
      change (H j)⁻¹ ≤ H j
      linarith [hB.1]
    · refine ⟨j+1, Nat.succ_pos j, ?_⟩
      rw [g_b1 hj, hH]
      push_cast
      change (H j)⁻¹ + 1 ≤ _
      have : (1:ℝ) ≤ (D j : ℝ) := by
        rcases D_cases j with h | h <;> rw [h] <;> norm_num
      linarith
    · exact ⟨j+1, Nat.succ_pos j, le_refl _⟩

theorem g_le_H (m : ℕ) : ∃ j, 0 < j ∧ ((g m : ℚ) : ℝ) ≤ H j :=
  aux (Nat.succ_pos m) m (by unfold b; omega)

theorem g_le_three (m : ℕ) : ((g m : ℚ) : ℝ) ≤ 3 := by
  obtain ⟨j, hj, h⟩ := g_le_H m
  exact h.trans (H_bounds hj).2

theorem c_eq_sSup_H : c = sSup {x : ℝ | ∃ j, 0 < j ∧ H j = x} := by
  have bg : BddAbove (Set.range fun m => ((g m : ℚ) : ℝ)) :=
    ⟨3, by rintro _ ⟨m, rfl⟩; exact g_le_three m⟩
  have bH : BddAbove {x : ℝ | ∃ j, 0 < j ∧ H j = x} :=
    ⟨3, by rintro _ ⟨j, hj, rfl⟩; exact (H_bounds hj).2⟩
  unfold c
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    obtain ⟨j, hj, h⟩ := g_le_H m
    exact h.trans (le_csSup bH ⟨j, hj, rfl⟩)
  · have ne : {x : ℝ | ∃ j, 0 < j ∧ H j = x}.Nonempty := ⟨H 1, 1, Nat.one_pos, rfl⟩
    apply csSup_le ne
    rintro _ ⟨j, hj, rfl⟩
    exact le_csSup bg (Set.mem_range_self (f := fun m => ((g m : ℚ) : ℝ)) (b j - 1))

end
end A188070Proof

/-! ## Existence of the infinite continued fraction by contraction -/

open Filter Topology

namespace A188070Proof
noncomputable section

def InBox (x : ℝ) : Prop := 4/3 ≤ x ∧ x ≤ 3
theorem box_two : InBox 2 := by unfold InBox; norm_num
theorem box_inv {x : ℝ} (h : InBox x) : 1/3 ≤ x⁻¹ ∧ x⁻¹ ≤ 3/4 := by
  obtain ⟨l,u⟩ := h
  have hp : 0 < x := by linarith
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le hp u, by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4/3) l
    norm_num at this; simpa [one_div] using this⟩
theorem box_map {x : ℝ} (hx : InBox x) (i : ℕ) : InBox ((U i:ℝ)+x⁻¹) := by
  have := box_inv hx
  rcases U_digits i with h|h <;> rw [h] <;> unfold InBox <;> push_cast <;> constructor <;> linarith

theorem box_contract {x y : ℝ} (hx : InBox x) (hy : InBox y) (a : ℝ) :
    |(a+x⁻¹)-(a+y⁻¹)| ≤ (9/16)*|x-y| := by
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨yl,yu⟩ := hy
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have e : (a+x⁻¹)-(a+y⁻¹) = (y-x)/(x*y) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos xp yp), abs_sub_comm y x, div_le_iff₀ (mul_pos xp yp)]
  have lb : 16/9 ≤ x*y := by nlinarith [mul_le_mul xl yl (by norm_num : (0:ℝ) ≤ 4/3) xp.le]
  nlinarith [mul_le_mul_of_nonneg_right lb (abs_nonneg (x-y))]

def approximant (i : ℕ) : ℕ → ℝ
  | 0 => 2
  | n+1 => (U i:ℝ)+(approximant (i+1) n)⁻¹

theorem approximant_box (i n : ℕ) : InBox (approximant i n) := by
  induction n generalizing i with
  | zero => exact box_two
  | succ n ih => exact box_map (ih _) _

theorem approximant_step (i n : ℕ) :
    dist (approximant i n) (approximant i (n+1)) ≤ 3 * (9/16 : ℝ)^n := by
  rw [Real.dist_eq]
  induction n generalizing i with
  | zero =>
    have h := approximant_box i 1
    change 4/3 ≤ approximant i 1 ∧ approximant i 1 ≤ 3 at h
    change |2-approximant i 1| ≤ 3*(9/16:ℝ)^0
    rw [pow_zero, mul_one, abs_le]; constructor <;> linarith
  | succ n ih =>
    have h := box_contract (approximant_box (i+1) n) (approximant_box (i+1) (n+1)) (U i:ℝ)
    change |_ - _| ≤ _
    exact h.trans (by nlinarith [ih (i+1), pow_succ (9/16:ℝ) n])

theorem tails_exist : ∃ X : ℕ → ℝ, (∀ i, InBox (X i)) ∧
    (∀ i, X i = (U i:ℝ)+(X (i+1))⁻¹) := by
  have lim (i : ℕ) : ∃ x, Tendsto (approximant i) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (9/16) 3 (by norm_num) (approximant_step i))
  choose X hX using lim
  have hb (i : ℕ) : InBox (X i) :=
    ⟨ge_of_tendsto' (hX i) (fun n => (approximant_box i n).1),
      le_of_tendsto' (hX i) (fun n => (approximant_box i n).2)⟩
  refine ⟨X, hb, fun i => ?_⟩
  have hp : X (i+1) ≠ 0 := by linarith [(hb (i+1)).1]
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hX i))
    (tendsto_const_nhds.add ((hX (i+1)).inv₀ hp))

end
end A188070Proof

/-! ## Every peak lies below the limit, with arbitrarily close approximations -/

namespace A188070Proof
noncomputable section

theorem H_box {j : ℕ} (hj : 0 < j) : InBox (H j) := by
  induction j, hj using Nat.le_induction with
  | base => rw [H_one]; exact box_two
  | succ j hj ih =>
    rw [H_succ hj, show D j = U j from (U_pos_formula hj).symm]
    exact box_map ih j

private def direction (m : ℕ) (a b : ℝ) : Prop := if m % 2 = 0 then a < b else b < a

private theorem transfer {Y X : ℕ → ℝ} (m : ℕ)
    (common : ∀ i, i < m → ∃ a : ℝ, Y i = a+(Y (i+1))⁻¹ ∧ X i = a+(X (i+1))⁻¹ ∧
      InBox (Y (i+1)) ∧ InBox (X (i+1)))
    (h : direction m (Y m) (X m)) : Y 0 < X 0 := by
  induction m with
  | zero => simpa [direction] using h
  | succ m ih =>
    apply ih (fun i hi => common i (by omega))
    obtain ⟨a, hy, hx, by', bx⟩ := common m (by omega)
    have yp : 0 < Y (m+1) := by linarith [by'.1]
    have xp : 0 < X (m+1) := by linarith [bx.1]
    rw [hy, hx]
    by_cases he : m % 2 = 0
    · have ho : (m+1)%2 ≠ 0 := by omega
      simpa [direction, he, ho, inv_lt_inv₀ yp xp] using (show X (m+1) < Y (m+1) by simpa [direction, ho] using h)
    · have ho : (m+1)%2 = 0 := by omega
      simpa [direction, he, ho, inv_lt_inv₀ xp yp] using (show Y (m+1) < X (m+1) by simpa [direction, ho] using h)

private theorem transfer_dist {Y X : ℕ → ℝ} (m : ℕ)
    (common : ∀ i, i < m → ∃ a : ℝ, Y i = a+(Y (i+1))⁻¹ ∧ X i = a+(X (i+1))⁻¹ ∧
      InBox (Y (i+1)) ∧ InBox (X (i+1))) :
    |Y 0-X 0| ≤ (9/16:ℝ)^m*|Y m-X m| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i hi => common i (by omega))
    obtain ⟨a, hy, hx, by', bx⟩ := common m (by omega)
    have last := box_contract by' bx a
    rw [← hy, ← hx] at last
    calc
      _ ≤ _ := prev
      _ ≤ (9/16:ℝ)^m * ((9/16)*|Y (m+1)-X (m+1)|) := mul_le_mul_of_nonneg_left last (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem common_prefix {X : ℕ → ℝ} (bx : ∀ i, InBox (X i))
    (rec : ∀ i, X i = (U i:ℝ)+(X (i+1))⁻¹) {m j : ℕ} (hmj : m < j)
    (ag : ∀ i, i < m → U (j-1-i) = U i) :
    ∀ i, i < m → ∃ a : ℝ, H (j-i) = a+(H (j-(i+1)))⁻¹ ∧ X i = a+(X (i+1))⁻¹ ∧
      InBox (H (j-(i+1))) ∧ InBox (X (i+1)) := by
  intro i hi
  have hp : 0 < j-(i+1) := by omega
  have he := H_succ hp
  have hd : D (j-(i+1)) = U i := by
    rw [show D (j-(i+1)) = U (j-(i+1)) from (U_pos_formula hp).symm]
    simpa [Nat.sub_sub, Nat.add_comm] using ag i hi
  rw [hd, show j-(i+1)+1=j-i by omega] at he
  exact ⟨U i, he, rec i, H_box hp, bx _⟩

theorem H_below {X : ℕ → ℝ} (bx : ∀ i, InBox (X i))
    (rec : ∀ i, X i = (U i:ℝ)+(X (i+1))⁻¹) {j : ℕ} (hj : 0 < j) : H j < X 0 := by
  classical
  by_cases h : ∃ m, 0 < m ∧ m < j ∧ r m < r j
  · let m := Nat.find h
    obtain ⟨hm, hmj, hlt⟩ := Nat.find_spec h
    change 0 < m at hm
    change m < j at hmj
    change r m < r j at hlt
    have good (i : ℕ) (h0 : 0 < i) (hi : i < m) : ¬ r i < r j := fun hh =>
      Nat.find_min h hi ⟨h0, by omega, hh⟩
    have odd : m%2=1 := by
      by_contra! hn
      obtain ⟨i, h0, hi, _, hl⟩ := record_parity m hm (by omega)
      exact good i h0 hi (hl.trans hlt)
    have hd := digit_drop hm hmj hlt good
    have hp : 0 < j-m := by omega
    have hheight := H_succ hp
    have eqd : D (j-m) = U (j-m) := (U_pos_formula hp).symm
    rw [eqd] at hheight
    have hr := rec (m-1)
    have ib := box_inv (H_box hp)
    have xb := box_inv (bx (m-1+1))
    have dr : (U (j-m):ℝ)+1=(U (m-1):ℝ) := by exact_mod_cast hd
    have lt : H (j-(m-1)) < X (m-1) := by
      rw [show j-(m-1)=j-m+1 by omega]; linarith [ib.2, xb.1]
    have shared := common_prefix bx rec (show m-1 < j by omega)
      (prefix_agree (show m-1 ≤ j by omega) fun i hi him => good i hi (by omega))
    simpa only [Nat.sub_zero] using transfer (Y:=fun i => H (j-i)) (X:=X) (m-1) shared
      (by simpa [direction, show (m-1)%2=0 by omega] using lt)
  · have good (i : ℕ) (h0 : 0 < i) (hi : i ≤ j) : ¬ r i < r j := by
      intro hh
      have : i ≠ j := by rintro rfl; exact lt_irrefl _ hh
      exact h ⟨i, h0, by omega, hh⟩
    have odd : j%2=1 := by
      by_contra! hn
      obtain ⟨i, h0, hi, _, hl⟩ := record_parity j hj (by omega)
      exact good i h0 hi.le hl
    have ag := prefix_agree (show j ≤ j by omega) good
    have last := ag (j-1) (by omega)
    rw [Nat.sub_self, U_zero] at last
    have hr := rec (j-1)
    have hp := (box_inv (bx (j-1+1))).1
    have lt : H (j-(j-1)) < X (j-1) := by
      rw [show j-(j-1)=1 by omega, H_one]
      rw [← last] at hr
      push_cast at hr
      linarith
    have shared := common_prefix bx rec (show j-1 < j by omega) fun i hi => ag i (by omega)
    simpa only [Nat.sub_zero] using transfer (Y:=fun i => H (j-i)) (X:=X) (j-1) shared
      (by simpa [direction, show (j-1)%2=0 by omega] using lt)

theorem H_close {X : ℕ → ℝ} (bx : ∀ i, InBox (X i))
    (rec : ∀ i, X i = (U i:ℝ)+(X (i+1))⁻¹) (m : ℕ) :
    ∃ j > m, |H j-X 0| ≤ 3*(9/16:ℝ)^m := by
  obtain ⟨j, hj, hsmall⟩ := arbitrarily_long m
  have shared := common_prefix bx rec hj (prefix_agree hj.le fun i hi him => (hsmall i hi him).not_gt)
  have hd := transfer_dist (Y:=fun i => H (j-i)) (X:=X) m shared
  simp only [Nat.sub_zero] at hd
  have hB := H_box (show 0 < j-m by omega)
  have B : |H (j-m)-X m| ≤ 3 := by
    rw [abs_le]; have := bx m; unfold InBox at *; constructor <;> linarith
  exact ⟨j, hj, hd.trans ((mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ (9/16:ℝ)^m)).trans_eq (mul_comm _ _))⟩

end
end A188070Proof

/-! ## Enumerating the ones in the floor difference -/

namespace A188070Proof
noncomputable section
open OMA.S_oeis_a188070

def F (k : ℕ) : ℤ := ⌊(k : ℝ) * (2 * s)⌋

theorem floor_sqrt (k : ℕ) : ⌊(k : ℝ) * Real.sqrt 3⌋ = F k + (k : ℤ) := by
  have h : (k : ℝ) * Real.sqrt 3 = (k : ℝ) * (2 * s) + (k : ℕ) := by unfold s; ring
  rw [h, Int.floor_add_natCast]; rfl

theorem t_succ (m : ℕ) : A188068 (m + 1) = F (m + 1) - F m := by
  unfold A188068
  have h1 : ⌊(1 : ℝ) * Real.sqrt 3⌋ = 1 := by
    rw [Int.floor_eq_iff]
    simpa only [one_mul, Int.cast_one, one_add_one_eq_two] using And.intro sqrt_bounds.1.le sqrt_bounds.2
  have h2 : ((m + 1 : ℕ) : ℝ) * Real.sqrt 3 - 1 * Real.sqrt 3 = (m : ℝ) * Real.sqrt 3 := by
    push_cast; ring
  rw [h2, h1, floor_sqrt, floor_sqrt]
  push_cast; ring

theorem F_zero : F 0 = 0 := by simp [F]

theorem F_val {k : ℕ} {p : ℤ} (h1 : (p : ℝ) ≤ (k : ℝ) * (2 * s))
    (h2 : (k : ℝ) * (2 * s) < p + 1) : F k = p :=
  Int.floor_eq_iff.mpr ⟨h1, h2⟩

theorem F_step (k : ℕ) : F (k + 1) = F k ∨ F (k + 1) = F k + 1 := by
  have a1 := Int.floor_le ((k : ℝ) * (2 * s))
  have a2 := Int.lt_floor_add_one ((k : ℝ) * (2 * s))
  have b1 := Int.floor_le (((k + 1 : ℕ) : ℝ) * (2 * s))
  have b2 := Int.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * (2 * s))
  push_cast at b1 b2
  have a : ((F k : ℤ) : ℝ) - 1 < (F (k + 1) : ℝ) := by
    unfold F; push_cast; linarith [s_pos]
  have b : (F (k + 1) : ℝ) < (F k : ℝ) + 2 := by
    unfold F; push_cast; linarith [s_bounds.2]
  have aa : F k - 1 < F (k + 1) := by exact_mod_cast a
  have bb : F (k + 1) < F k + 2 := by exact_mod_cast b
  omega

open Classical in
theorem count_eq (m : ℕ) :
    (Nat.count (fun m => 1 ≤ m ∧ A188068 m = 1) (m + 1) : ℤ) = F m := by
  induction m with
  | zero => simp [Nat.count_succ, F_zero]
  | succ m ih =>
    rw [Nat.count_succ]
    push_cast
    rw [ih, t_succ]
    rcases F_step m with h | h <;> simp [h]

theorem positions (n : ℕ) (hn : 0 < n) :
    (OMA.S_oeis_a188070.A188070 n : ℤ) = (n : ℤ) + ⌈(n : ℝ) * s⌉ := by
  classical
  set c : ℤ := ⌈(n : ℝ) * s⌉ with hc
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have c1 : (n : ℝ) * s ≤ c := Int.le_ceil _
  have c2 : (c : ℝ) < (n : ℝ) * s + 1 := Int.ceil_lt_add_one _
  have c1' : (n : ℝ) * s < c := lt_of_le_of_ne c1
    (fun h => (s_irr.natCast_mul (Nat.ne_of_gt hn)).ne_int c h)
  have cpos : 0 < c := by
    have : (0 : ℝ) < c := lt_trans (mul_pos hnR s_pos) c1'
    exact_mod_cast this
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (N' : ℤ) + 1 = n + c :=
    ⟨(n + c - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  have hNR : (N' : ℝ) + 1 = n + c := by exact_mod_cast hN'
  have hq : (n : ℝ) * s * s * 2 + 2 * ((n : ℝ) * s) = n := by
    linear_combination (n : ℝ) * s_quad
  have e0 : 0 < s * ((c : ℝ) - n * s) := mul_pos s_pos (by linarith)
  have e1 : s * ((c : ℝ) - n * s) < s := by
    have := mul_lt_mul_of_pos_left (show (c : ℝ) - n * s < 1 by linarith) s_pos
    linarith
  have key : ((N' : ℝ) + 1) * (2 * s) = n + 2 * (s * ((c : ℝ) - n * s)) := by
    rw [hNR]; linear_combination hq
  have sb := s_bounds
  have hF1 : F (N' + 1) = n := by
    apply F_val <;> push_cast <;> rw [key] <;> linarith
  have hF0 : F N' = (n : ℤ) - 1 := by
    apply F_val <;> push_cast <;> linarith
  have hP : (fun m => 1 ≤ m ∧ A188068 m = 1) (N' + 1) := by
    refine ⟨by omega, ?_⟩
    rw [t_succ, hF1, hF0]; ring
  have hcount : Nat.count (fun m => 1 ≤ m ∧ A188068 m = 1) (N' + 1) = n - 1 := by
    have := count_eq N'
    rw [hF0] at this
    omega
  have := Nat.nth_count (p := fun m => 1 ≤ m ∧ A188068 m = 1) (n := N' + 1) hP
  rw [hcount] at this
  unfold A188070
  rw [this]
  push_cast
  linarith

end
end A188070Proof

/-! ## Identification of the supremum and summation of its digits -/

namespace A188070Proof
open OMA.S_oeis_a188070
noncomputable section

theorem supremum_is_tail {X : ℕ → ℝ} (bx : ∀ i, InBox (X i))
    (rec : ∀ i, X i = (U i:ℝ)+(X (i+1))⁻¹) : c = X 0 := by
  have bg : BddAbove (Set.range fun m => ((g m : ℚ) : ℝ)) :=
    ⟨3, by rintro _ ⟨m, rfl⟩; exact g_le_three m⟩
  have hle (j : ℕ) : H j ≤ c := le_csSup bg (Set.mem_range_self (b j-1))
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    obtain ⟨j,hj,h⟩ := g_le_H m
    exact h.trans (H_below bx rec hj).le
  · by_contra! h
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (X 0-c)/3 by linarith) (show (9/16:ℝ) < 1 by norm_num)
    obtain ⟨j, _, hj⟩ := H_close bx rec m
    have := (abs_le.mp hj).1
    linarith [hle j]

theorem digits (i : ℕ) : A245222 i = U i := by
  obtain ⟨X, bx, rec⟩ := tails_exist
  have floors (n : ℕ) : ⌊X n⌋ = U n := by
    apply Int.floor_eq_iff.mpr
    have := box_inv (bx (n+1))
    constructor <;> linarith [rec n]
  have quot (n : ℕ) : cfx c n = X n := by
    induction n with
    | zero => exact supremum_is_tail bx rec
    | succ n ih =>
      change (Int.fract (cfx c n))⁻¹=X (n+1)
      rw [ih, Int.fract, floors, show X n-(U n:ℝ)=(X (n+1))⁻¹ by linarith [rec n], inv_inv]
  exact (congrArg Int.floor (quot i)).trans (floors i)

theorem digit_sum (n : ℕ) : ∑ i ∈ Finset.range n, U i = (n:ℤ)+cap n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, U]
    push_cast; ring

end
end A188070Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a188070.main := by
  intro n hn
  simp_rw [A188070Proof.digits]
  rw [A188070Proof.digit_sum, A188070Proof.cap_eq_ceil, A188070Proof.positions n hn]
