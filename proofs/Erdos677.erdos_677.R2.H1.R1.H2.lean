import OMAReductions.R_Erdos677_erdos_677_R2_H1_R1
import Mathlib

-- Step Erdos677.erdos_677.R2.H1.R1.H2: hypothesis H2 of reduction Erdos677.erdos_677.R2.H1.R1
-- Credit: @Valentinhse

/-! `u³ + 3 = 2 v³` has only the solution `u = 5`, `v = 4` in natural numbers.

Skolem's method in `ℤ[θ]`, `θ³ = 2`, with everything elementary:
* `α = u - vθ` has norm `-3`, so `α = (1 + θ) ε` with `N ε = -1` (explicit quotient, `3 ∣ u + v`).
* Units: every element of norm 1 is `η^n` or `η⁻ⁿ`, `η = θ - 1`. Proof via the real embedding
  `θ ↦ 2^(1/3)`: scale into `[1, 1/η]`, where the adjugate bounds the coordinates to a finite box.
* So `α = -(1 + θ) η^j`, and the `θ²`-coordinate of `(1 + θ) η^j` must vanish. Modulo 3 this
  leaves `j ≡ 0 (mod 3)`; there `η³ = 1 + 3μ`, the binomial expansion of `(1 + 3μ)^k` and a 3-adic
  domination of its `k = 2` term show the coordinate vanishes only for `j ∈ {0, 3}`.
-/

/-! The ring `ℤ[θ]`, `θ³ = 2`, as triples `a + b θ + c θ²`. -/

namespace OMAThue

structure T where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace T

theorem ext {x y : T} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

theorem ext_iff' {x y : T} : x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨ha, hb, hc⟩ => ext ha hb hc⟩

instance : Zero T := ⟨⟨0, 0, 0⟩⟩
instance : One T := ⟨⟨1, 0, 0⟩⟩
instance : Add T := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg T := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Mul T :=
  ⟨fun x y => ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b), x.a * y.b + x.b * y.a + 2 * (x.c * y.c),
    x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

@[simp] lemma zero_a : (0 : T).a = 0 := rfl
@[simp] lemma zero_b : (0 : T).b = 0 := rfl
@[simp] lemma zero_c : (0 : T).c = 0 := rfl
@[simp] lemma one_a : (1 : T).a = 1 := rfl
@[simp] lemma one_b : (1 : T).b = 0 := rfl
@[simp] lemma one_c : (1 : T).c = 0 := rfl
@[simp] lemma add_a (x y : T) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : T) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : T) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : T) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : T) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : T) : (-x).c = -x.c := rfl
@[simp] lemma mul_a (x y : T) : (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
@[simp] lemma mul_b (x y : T) : (x * y).b = x.a * y.b + x.b * y.a + 2 * (x.c * y.c) := rfl
@[simp] lemma mul_c (x y : T) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl

instance addCommGroup : AddCommGroup T := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec T ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec T ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec T ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  refine T.ext ?_ ?_ ?_ <;>
  simp [add_comm, add_left_comm]

@[simp] lemma sub_a (x y : T) : (x - y).a = x.a - y.a := by
  show (x + -y).a = _; simp; ring
@[simp] lemma sub_b (x y : T) : (x - y).b = x.b - y.b := by
  show (x + -y).b = _; simp; ring
@[simp] lemma sub_c (x y : T) : (x - y).c = x.c - y.c := by
  show (x + -y).c = _; simp; ring

/-- Integers inside `T`. -/
def ofInt (n : ℤ) : T := ⟨n, 0, 0⟩

instance addGroupWithOne : AddGroupWithOne T :=
  { T.addCommGroup with
    natCast := fun n => ofInt n
    intCast := ofInt
    natCast_zero := by  refine T.ext ?_ ?_ ?_ <;> rfl
    natCast_succ := fun n => by  refine T.ext ?_ ?_ ?_ <;> simp [ofInt]
    intCast_ofNat := fun n => rfl
    intCast_negSucc := fun n => by
      refine T.ext ?_ ?_ ?_
      · show Int.negSucc n = -((n + 1 : ℕ) : ℤ)
        rw [Int.negSucc_eq]; push_cast; ring
      · show (0 : ℤ) = -0; simp
      · show (0 : ℤ) = -0; simp }

instance commRing : CommRing T := by
  refine
  { T.addGroupWithOne with
    npow := @npowRec T ⟨1⟩ ⟨(· * ·)⟩,
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;>
  refine T.ext ?_ ?_ ?_ <;>
  simp <;>
  ring

@[simp] lemma natCast_a (n : ℕ) : (n : T).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : T).b = 0 := rfl
@[simp] lemma natCast_c (n : ℕ) : (n : T).c = 0 := rfl

/-- The norm `N(a + bθ + cθ²) = a³ + 2b³ + 4c³ - 6abc`. -/
def N (x : T) : ℤ := x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c

lemma N_mul (x y : T) : N (x * y) = N x * N y := by
  simp only [N, mul_a, mul_b, mul_c]; ring

lemma N_neg (x : T) : N (-x) = - N x := by simp only [N, neg_a, neg_b, neg_c]; ring

/-- The adjugate: `x * adj x = N x`. -/
def adj (x : T) : T :=
  ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

lemma mul_adj (x : T) : x * adj x = ofInt (N x) := by
  refine T.ext ?_ ?_ ?_ <;> simp [adj, N, ofInt] <;> ring

/-- `θ - 1`, a unit of norm 1, and its inverse `1 + θ + θ²`. -/
def η : T := ⟨-1, 1, 0⟩
def ηi : T := ⟨1, 1, 1⟩

lemma η_mul_ηi : η * ηi = 1 := by  refine T.ext ?_ ?_ ?_ <;> simp [η, ηi]

/-- `1 + θ`, of norm 3. -/
def ρ : T := ⟨1, 1, 0⟩

/-! ### The real embedding `θ ↦ 2^(1/3)` -/

noncomputable def t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma t_pos : 0 < t := by unfold t; positivity

lemma t_cube : t ^ 3 = 2 := by
  unfold t
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma t_lo : (1.2599 : ℝ) < t := by
  by_contra h; push Not at h
  have h0 := t_pos
  nlinarith [t_cube, mul_pos h0 h0]

lemma t_hi : t < (1.26 : ℝ) := by
  by_contra h; push Not at h
  have h0 := t_pos
  nlinarith [t_cube, mul_pos h0 h0]

noncomputable def φ (x : T) : ℝ := x.a + x.b * t + x.c * t ^ 2

lemma φ_mul (x y : T) : φ (x * y) = φ x * φ y := by
  simp only [φ, mul_a, mul_b, mul_c]; push_cast
  linear_combination (-( (x.b : ℝ) * y.c + x.c * y.b) - x.c * y.c * t) * t_cube

lemma φ_one : φ 1 = 1 := by simp [φ]

lemma φ_pow (x : T) (n : ℕ) : φ (x ^ n) = φ x ^ n := by
  induction n with
  | zero => simp [φ_one]
  | succ n ih => rw [pow_succ, φ_mul, ih, pow_succ]

lemma φ_ofInt (n : ℤ) : φ (ofInt n) = n := by simp [φ, ofInt]

/-- `φ (adj x)` is half a sum of three squares. -/
lemma two_φ_adj (x : T) :
    2 * φ (adj x) = (x.a - x.b * t) ^ 2 + (x.b * t - x.c * t ^ 2) ^ 2 + (x.c * t ^ 2 - x.a) ^ 2 := by
  simp only [φ, adj]; push_cast
  linear_combination ((2 : ℝ) * x.b * x.c - 2 * x.c ^ 2 * t) * t_cube

lemma φ_adj_nonneg (x : T) : 0 ≤ φ (adj x) := by
  have := two_φ_adj x; nlinarith [sq_nonneg (x.a - x.b * t), sq_nonneg (x.b * t - x.c * t ^ 2),
    sq_nonneg (x.c * t ^ 2 - x.a)]

lemma φ_η_mul_φ_ηi : φ η * φ ηi = 1 := by rw [← φ_mul, η_mul_ηi, φ_one]

end T
end OMAThue

namespace OMAThue
namespace T

lemma N_one : N 1 = 1 := by simp [N]
lemma N_η : N η = 1 := by simp [N, η]
lemma N_ηi : N ηi = 1 := by simp [N, ηi]

lemma N_pow (x : T) (n : ℕ) : N (x ^ n) = N x ^ n := by
  induction n with
  | zero => simp [N_one]
  | succ n ih => rw [pow_succ, N_mul, ih, pow_succ]

lemma φ_ηi : φ ηi = 1 + t + t ^ 2 := by simp [φ, ηi]

lemma one_lt_φ_ηi : 1 < φ ηi := by rw [φ_ηi]; have := t_pos; nlinarith [sq_nonneg t]

lemma φ_η_eq : φ η = (φ ηi)⁻¹ := by
  have h := φ_η_mul_φ_ηi
  have h2 := one_lt_φ_ηi
  field_simp
  linarith

lemma φ_mul_φ_adj (x : T) : φ x * φ (adj x) = N x := by
  rw [← φ_mul, mul_adj, φ_ofInt]

set_option maxHeartbeats 4000000 in
lemma box_bounds (a b c : ℤ)
    (hS : ((a : ℝ) - b * t) ^ 2 + (b * t - c * t ^ 2) ^ 2 + (c * t ^ 2 - a) ^ 2 ≤ 2)
    (h1 : 1 ≤ (a : ℝ) + b * t + c * t ^ 2) (h2 : (a : ℝ) + b * t + c * t ^ 2 ≤ 1 + t + t ^ 2) :
    0 ≤ a ∧ a ≤ 2 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 := by
  have tl := t_lo
  have th := t_hi
  have tp := t_pos
  have t2l : (1.5873 : ℝ) < t ^ 2 := by nlinarith
  have t2h : t ^ 2 < (1.5876 : ℝ) := by nlinarith
  generalize hp : (a : ℝ) = p at *
  generalize hq : (b : ℝ) * t = q at *
  generalize hr : (c : ℝ) * t ^ 2 = r at *
  have hpq : (p - q) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (q - r), sq_nonneg (r - p)]
  have hqr : (q - r) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p - q), sq_nonneg (r - p)]
  have hrp : (r - p) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p - q), sq_nonneg (q - r)]
  have e1 : p - q < 1.42 := by nlinarith
  have e2 : q - p < 1.42 := by nlinarith
  have e3 : q - r < 1.42 := by nlinarith
  have e4 : r - q < 1.42 := by nlinarith
  have e5 : r - p < 1.42 := by nlinarith
  have e6 : p - r < 1.42 := by nlinarith
  have pa : p < 2.3 := by linarith
  have pb : -0.7 < p := by linarith
  have qa : q < 2.3 := by linarith
  have qb : -0.7 < q := by linarith
  have ra : r < 2.3 := by linarith
  have rb : -0.7 < r := by linarith
  subst hp hq hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith
  · by_contra h; push Not at h
    have : (3 : ℝ) ≤ a := by exact_mod_cast h
    linarith
  · by_contra h; push Not at h
    have : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    nlinarith
  · by_contra h; push Not at h
    have : (2 : ℝ) ≤ b := by exact_mod_cast h
    nlinarith
  · by_contra h; push Not at h
    have : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    nlinarith
  · by_contra h; push Not at h
    have : (2 : ℝ) ≤ c := by exact_mod_cast h
    nlinarith

/-- Units of norm 1 whose real value lies in `[1, φ ηi]` are `1` or `ηi`. -/
lemma box (x : T) (hN : N x = 1) (h1 : 1 ≤ φ x) (h2 : φ x ≤ φ ηi) : x = 1 ∨ x = ηi := by
  have hpa := φ_mul_φ_adj x
  rw [hN] at hpa
  push_cast at hpa
  have hadj0 := φ_adj_nonneg x
  have hQ : φ (adj x) ≤ 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc.le)]
  have hS : (x.a - x.b * t) ^ 2 + (x.b * t - x.c * t ^ 2) ^ 2 + (x.c * t ^ 2 - x.a) ^ 2 ≤ 2 := by
    linarith [two_φ_adj x]
  rw [φ_ηi] at h2
  obtain ⟨a, b, c⟩ := x
  simp only [φ] at h1 h2 hS
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := box_bounds a b c hS h1 h2
  simp only [N] at hN
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all [ηi, T.ext_iff']

lemma η_pow_mul_ηi_pow (n : ℕ) : η ^ n * ηi ^ n = 1 := by
  rw [← mul_pow, η_mul_ηi, one_pow]

/-- Every element of norm 1 is a power of `η` or of `ηi = η⁻¹`. -/
lemma unit_eq (x : T) (hN : N x = 1) : ∃ n : ℕ, x = η ^ n ∨ x = ηi ^ n := by
  have hpa := φ_mul_φ_adj x
  rw [hN] at hpa
  have hadj0 := φ_adj_nonneg x
  have hx0 : 0 < φ x := by
    rcases lt_or_ge 0 (φ x) with h | h
    · exact h
    · push_cast at hpa; nlinarith
  have hl := one_lt_φ_ηi
  have hl0 : 0 < φ ηi := by linarith
  have hηpos : 0 < φ η := by rw [φ_η_eq]; positivity
  rcases le_or_gt 1 (φ x) with h1 | h1
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 hl
    have hd : N (x * η ^ n) = 1 := by rw [N_mul, N_pow, N_η, hN]; simp
    have hφ : φ (x * η ^ n) = φ x / φ ηi ^ n := by
      rw [φ_mul, φ_pow, φ_η_eq, inv_pow, div_eq_mul_inv]
    have hpos : 0 < φ ηi ^ n := by positivity
    have b1 : 1 ≤ φ (x * η ^ n) := by rw [hφ, le_div_iff₀ hpos]; linarith
    have b2 : φ (x * η ^ n) ≤ φ ηi := by
      rw [hφ, div_le_iff₀ hpos, ← pow_succ']; exact hn2.le
    rcases box _ hd b1 b2 with h | h
    · refine ⟨n, Or.inr ?_⟩
      calc x = x * η ^ n * ηi ^ n := by rw [mul_assoc, η_pow_mul_ηi_pow, mul_one]
        _ = ηi ^ n := by rw [h, one_mul]
    · refine ⟨n + 1, Or.inr ?_⟩
      calc x = x * η ^ n * ηi ^ n := by rw [mul_assoc, η_pow_mul_ηi_pow, mul_one]
        _ = ηi ^ (n + 1) := by rw [h, pow_succ']
  · have h1' : 1 ≤ (φ x)⁻¹ := by rw [one_le_inv₀ hx0]; exact h1.le
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1' hl
    have hd : N (x * ηi ^ (n + 1)) = 1 := by rw [N_mul, N_pow, N_ηi, hN]; simp
    have hφ : φ (x * ηi ^ (n + 1)) = φ x * φ ηi ^ (n + 1) := by rw [φ_mul, φ_pow]
    have b1 : 1 ≤ φ (x * ηi ^ (n + 1)) := by
      rw [hφ]; have := mul_lt_mul_of_pos_left hn2 hx0; rw [mul_inv_cancel₀ hx0.ne'] at this; linarith
    have b2 : φ (x * ηi ^ (n + 1)) ≤ φ ηi := by
      rw [hφ, pow_succ, ← mul_assoc]
      have : φ x * φ ηi ^ n ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hn1 hx0.le; rwa [mul_inv_cancel₀ hx0.ne'] at this
      nlinarith
    rcases box _ hd b1 b2 with h | h
    · refine ⟨n + 1, Or.inl ?_⟩
      calc x = x * ηi ^ (n + 1) * η ^ (n + 1) := by
            rw [mul_assoc, mul_comm (ηi ^ _), η_pow_mul_ηi_pow, mul_one]
        _ = η ^ (n + 1) := by rw [h, one_mul]
    · refine ⟨n, Or.inl ?_⟩
      calc x = x * ηi ^ (n + 1) * η ^ (n + 1) := by
            rw [mul_assoc, mul_comm (ηi ^ _), η_pow_mul_ηi_pow, mul_one]
        _ = η ^ n := by
            rw [h, pow_succ', ← mul_assoc, mul_comm ηi η, η_mul_ηi, one_mul]

end T
end OMAThue

namespace OMAThue
namespace T

/-! ### Skolem's method at `p = 3` -/

def μ : T := ⟨0, 1, -1⟩
def μ' : T := ⟨6, 5, 4⟩

lemma η_cube : η ^ 3 = 1 + 3 * μ := by decide
lemma ηi_cube : ηi ^ 3 = 1 + 3 * μ' := by decide
lemma η_cube_mul_ηi_cube : η ^ 3 * ηi ^ 3 = 1 := η_pow_mul_ηi_pow 3

/-- The `θ²`-coordinate as an additive map. -/
def cHom : T →+ ℤ where
  toFun := T.c
  map_zero' := rfl
  map_add' := fun _ _ => rfl

lemma natCast_mul_c (n : ℕ) (x : T) : ((n : T) * x).c = n * x.c := by simp [mul_c]

lemma three_mul_c (x : T) : ((3 : T) * x).c = 3 * x.c := by
  have := natCast_mul_c 3 x; simpa using this

lemma one_add_three_pow (X : T) (k : ℕ) : ∃ Z : T, (1 + 3 * X) ^ k = 1 + 3 * Z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Z, hZ⟩ := ih
    exact ⟨Z + X + 3 * Z * X, by rw [pow_succ, hZ]; ring⟩

/-- Modulo 3 the `θ²`-coordinate of `β (1 + 3X)^k` is that of `β`. -/
lemma c_mod_three (β X : T) (k : ℕ) : ∃ z : ℤ, (β * (1 + 3 * X) ^ k).c = β.c + 3 * z := by
  obtain ⟨Z, hZ⟩ := one_add_three_pow X k
  refine ⟨(β * Z).c, ?_⟩
  rw [hZ, mul_add, mul_one, add_c, mul_left_comm, three_mul_c]

lemma expand (β X : T) (k : ℕ) :
    (β * (1 + 3 * X) ^ k).c = ∑ m ∈ Finset.range (k + 1), 3 ^ m * (k.choose m : ℤ) * (β * X ^ m).c := by
  have h : (1 + 3 * X) ^ k = ∑ m ∈ Finset.range (k + 1), (3 * X) ^ m * 1 ^ (k - m) * (k.choose m : T) := by
    rw [add_comm]; exact add_pow _ _ _
  rw [h, Finset.mul_sum]
  change cHom (∑ m ∈ Finset.range (k + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, mul_pow]
  have e : β * (3 ^ m * X ^ m * (k.choose m : T)) = ((3 ^ m * k.choose m : ℕ) : T) * (β * X ^ m) := by
    push_cast; ring
  change (β * (3 ^ m * X ^ m * (k.choose m : T))).c = _
  rw [e, natCast_mul_c]; push_cast; ring

lemma key_ineq (j : ℕ) : (j + 6) * (j + 5) < 2 * 3 ^ (j + 3) ∧ j + 4 ≤ 3 ^ (j + 3) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show j + 1 + 3 = (j + 3) + 1 by ring, pow_succ]
    constructor <;> nlinarith

lemma choose_two_lt (m : ℕ) (hm : 6 ≤ m) : m.choose 2 < 3 ^ (m - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
  rw [Nat.choose_two_right, show j + 6 - 3 = j + 3 by omega, show j + 6 - 1 = j + 5 by omega]
  have := (key_ineq j).1
  omega

end T
end OMAThue

namespace OMAThue
namespace T

lemma term_dvd (k m s : ℕ) (hm : 5 ≤ m) (hmk : m ≤ k) (hs : 3 ^ s ∣ k.choose 2) :
    3 ^ (s + 4) ∣ 3 ^ m * k.choose m := by
  have hcm := Nat.choose_mul (n := k) (k := m) (s := 2) (by omega : 2 ≤ m)
  have h1 : 3 ^ s ∣ k.choose m * m.choose 2 := by rw [hcm]; exact Dvd.dvd.mul_right hs _
  obtain ⟨w, v, hv, hmv⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.choose_pos (by omega : 2 ≤ m)).ne' 3 (by norm_num)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have hw : w + 4 ≤ m := by
    rcases (show m = 5 ∨ 6 ≤ m by omega) with rfl | h6
    · have : w = 0 := by
        by_contra hw0
        have h3 : 3 ∣ Nat.choose 5 2 := by
          rw [hmv]; exact Dvd.dvd.mul_right (dvd_pow_self 3 hw0) _
        revert h3; decide
      omega
    · have hlt := choose_two_lt m h6
      by_contra hc
      have e1 : 3 ^ (m - 3) ≤ 3 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 3 ^ w ≤ m.choose 2 := by rw [hmv]; exact Nat.le_mul_of_pos_right _ hv0
      omega
  have hcop : Nat.Coprime (3 ^ s) v :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hv)
  rw [hmv, ← mul_assoc] at h1
  have h2 : 3 ^ s ∣ k.choose m * 3 ^ w := hcop.dvd_of_dvd_mul_right h1
  have e : 3 ^ m = 3 ^ (m - w) * 3 ^ w := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [e, show 3 ^ (m - w) * 3 ^ w * k.choose m = 3 ^ (m - w) * (k.choose m * 3 ^ w) by ring,
    pow_add, mul_comm (3 ^ s)]
  exact mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) h2

/-- Skolem's lemma at `p = 3`: when the `θ²`-coordinate of `β (1 + 3X)^k` vanishes at `k = 0, 1`
and the binomial term `k = 2` dominates 3-adically, it vanishes for no `k ≥ 2`. -/
lemma skolem (β X : T) (w : ℤ) (h0 : β.c = 0) (h1 : (β * X).c = 0) (h2 : (β * X ^ 2).c = 3 * w)
    (hw : ¬ (3 : ℤ) ∣ w) (h3 : (9 : ℤ) ∣ (β * X ^ 3).c) (h4 : (3 : ℤ) ∣ (β * X ^ 4).c)
    (k : ℕ) (hk : 2 ≤ k) : (β * (1 + 3 * X) ^ k).c ≠ 0 := by
  rw [expand]
  obtain ⟨s, u0, hu0, hC⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.choose_pos hk).ne' 3 (by norm_num)
  have hs : 3 ^ s ∣ k.choose 2 := by rw [hC]; exact Dvd.intro _ rfl
  have h2mem : 2 ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ h2mem]
  have hrest : (3 : ℤ) ^ (s + 4) ∣
      ∑ m ∈ (Finset.range (k + 1)).erase 2, 3 ^ m * (k.choose m : ℤ) * (β * X ^ m).c := by
    apply Finset.dvd_sum
    intro m hm
    rw [Finset.mem_erase, Finset.mem_range] at hm
    obtain ⟨hm2, hmk⟩ := hm
    rcases (show m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with rfl | rfl | rfl | rfl | h5
    · simp [h0]
    · simp [h1]
    · have hcm := Nat.choose_mul (n := k) (k := 3) (s := 2) (by norm_num)
      have hd : 3 ^ s ∣ k.choose 3 * 3 := by
        have e : k.choose 3 * Nat.choose 3 2 = k.choose 2 * (k - 2).choose (3 - 2) := hcm
        rw [show Nat.choose 3 2 = 3 by rfl] at e
        rw [e]; exact Dvd.dvd.mul_right hs _
      obtain ⟨g, hg⟩ := h3
      have hz : ((3 ^ s : ℕ) : ℤ) ∣ ((k.choose 3 * 3 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hd
      push_cast at hz
      rw [hg]
      have e : (3 : ℤ) ^ 3 * (k.choose 3 : ℤ) * (9 * g) = 3 ^ 4 * ((k.choose 3 : ℤ) * 3) * g := by
        ring
      rw [e, pow_add, mul_comm ((3 : ℤ) ^ s)]
      exact Dvd.dvd.mul_right (mul_dvd_mul_left _ hz) _
    · have hcm := Nat.choose_mul (n := k) (k := 4) (s := 2) (by norm_num)
      have hd : 3 ^ s ∣ k.choose 4 * 6 := by
        have e : k.choose 4 * Nat.choose 4 2 = k.choose 2 * (k - 2).choose (4 - 2) := hcm
        rw [show Nat.choose 4 2 = 6 by rfl] at e
        rw [e]; exact Dvd.dvd.mul_right hs _
      obtain ⟨g, hg⟩ := h4
      have hz : ((3 ^ s : ℕ) : ℤ) ∣ ((k.choose 4 * 6 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hd
      push_cast at hz
      rw [hg]
      have h2x : (3 : ℤ) ^ (s + 4) ∣ 2 * ((3 : ℤ) ^ 4 * (k.choose 4 : ℤ) * (3 * g)) := by
        have e : 2 * ((3 : ℤ) ^ 4 * (k.choose 4 : ℤ) * (3 * g)) =
            3 ^ 4 * ((k.choose 4 : ℤ) * 6) * g := by ring
        rw [e, pow_add, mul_comm ((3 : ℤ) ^ s)]
        exact Dvd.dvd.mul_right (mul_dvd_mul_left _ hz) _
      have hcop : IsCoprime ((3 : ℤ) ^ (s + 4)) 2 := by
        apply IsCoprime.pow_left
        rw [Int.isCoprime_iff_gcd_eq_one]; rfl
      exact hcop.dvd_of_dvd_mul_left h2x
    · have hd := term_dvd k m s h5 (by omega) hs
      have hz : ((3 ^ (s + 4) : ℕ) : ℤ) ∣ ((3 ^ m * k.choose m : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 hd
      push_cast at hz
      exact Dvd.dvd.mul_right hz _
  rw [h2, hC]
  intro hsum
  obtain ⟨R, hR⟩ := hrest
  rw [hR] at hsum
  push_cast at hsum
  have hmul : (3 : ℤ) ^ (s + 3) * (w * u0 + 3 * R) = 0 := by linear_combination hsum
  have hne : (3 : ℤ) ^ (s + 3) ≠ 0 := by positivity
  have hwu : w * u0 = -3 * R := by
    have := (mul_eq_zero.mp hmul).resolve_left hne; linarith
  have hdv : (3 : ℤ) ∣ w * u0 := ⟨-R, by rw [hwu]; ring⟩
  rcases Int.prime_three.dvd_or_dvd hdv with h | h
  · exact hw h
  · exact hu0 (Int.natCast_dvd_natCast.mp h)

lemma pos_case (n : ℕ) (h : (ρ * η ^ n).c = 0) : n = 0 ∨ n = 3 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  rw [pow_add, pow_mul, η_cube] at h
  interval_cases r
  · simp only [pow_zero, mul_one] at h
    by_cases hq : 2 ≤ q
    · exact absurd h (skolem ρ μ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) q hq)
    · interval_cases q <;> simp
  · rw [show ρ * ((1 + 3 * μ) ^ q * η ^ 1) = (ρ * η) * (1 + 3 * μ) ^ q by ring] at h
    obtain ⟨z, hz⟩ := c_mod_three (ρ * η) μ q
    rw [hz, show (ρ * η).c = 1 by decide] at h; omega
  · rw [show ρ * ((1 + 3 * μ) ^ q * η ^ 2) = (ρ * η ^ 2) * (1 + 3 * μ) ^ q by ring] at h
    obtain ⟨z, hz⟩ := c_mod_three (ρ * η ^ 2) μ q
    rw [hz, show (ρ * η ^ 2).c = -1 by decide] at h; omega

lemma neg_case (n : ℕ) (h : (ρ * ηi ^ n).c = 0) : n = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  rw [pow_add, pow_mul] at h
  interval_cases r
  · simp only [pow_zero, mul_one] at h
    have e : ρ * (ηi ^ 3) ^ q = (ρ * η ^ 3) * (1 + 3 * μ') ^ (q + 1) := by
      rw [← ηi_cube, pow_succ]
      linear_combination (-(ρ * (ηi ^ 3) ^ q)) * η_cube_mul_ηi_cube
    rw [e] at h
    by_cases hq : 1 ≤ q
    · exact absurd h (skolem (ρ * η ^ 3) μ' 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (q + 1) (by omega))
    · omega
  · rw [ηi_cube, show ρ * ((1 + 3 * μ') ^ q * ηi ^ 1) = (ρ * ηi) * (1 + 3 * μ') ^ q by ring] at h
    obtain ⟨z, hz⟩ := c_mod_three (ρ * ηi) μ' q
    rw [hz, show (ρ * ηi).c = 2 by decide] at h; omega
  · rw [ηi_cube, show ρ * ((1 + 3 * μ') ^ q * ηi ^ 2) = (ρ * ηi ^ 2) * (1 + 3 * μ') ^ q by ring] at h
    obtain ⟨z, hz⟩ := c_mod_three (ρ * ηi ^ 2) μ' q
    rw [hz, show (ρ * ηi ^ 2).c = 7 by decide] at h; omega

/-- `u³ + 3 = 2 v³` in natural numbers only for `u = 5`, `v = 4`. -/
theorem thue_three (u v : ℕ) (h : u ^ 3 + 3 = 2 * v ^ 3) : u = 5 ∧ v = 4 := by
  have hz : (u : ℤ) ^ 3 + 3 = 2 * (v : ℤ) ^ 3 := by exact_mod_cast h
  have h3 : (3 : ℤ) ∣ (u : ℤ) + v := by
    have key : (((u : ℤ) + v : ℤ) : ZMod 3) = 0 := by
      have hm := congrArg (fun z : ℤ => (z : ZMod 3)) hz
      simp only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hm ⊢
      generalize (u : ZMod 3) = x at hm ⊢
      generalize (v : ZMod 3) = y at hm ⊢
      revert x y; decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp key
  obtain ⟨w, hw⟩ := h3
  have hα : ρ * (⟨w - v, -w, w⟩ : T) = ⟨u, -v, 0⟩ := by
    refine T.ext ?_ ?_ ?_ <;> simp [ρ] <;> linarith
  have hNα : N (⟨u, -v, 0⟩ : T) = -3 := by simp only [N]; linear_combination hz
  have hNρ : N ρ = 3 := by decide
  have hNε : N (⟨w - v, -w, w⟩ : T) = -1 := by
    have := N_mul ρ ⟨w - v, -w, w⟩; rw [hα, hNα, hNρ] at this; linarith
  have hN1 : N (-(⟨w - v, -w, w⟩ : T)) = 1 := by rw [N_neg, hNε]; norm_num
  have hu0 : (0 : ℤ) ≤ u := by positivity
  obtain ⟨n, hn | hn⟩ := unit_eq _ hN1
  · have key : (⟨u, -v, 0⟩ : T) = -(ρ * η ^ n) := by rw [← hα, ← hn]; ring
    have hc : (ρ * η ^ n).c = 0 := by
      have := congrArg T.c key; simp only [neg_c] at this; linarith
    rcases pos_case n hc with rfl | rfl
    · have := congrArg T.a key; simp [ρ] at this <;> omega
    · rw [show ρ * η ^ 3 = ⟨-5, 4, 0⟩ by decide] at key
      have ha := congrArg T.a key
      have hb := congrArg T.b key
      simp at ha hb
      omega
  · have key : (⟨u, -v, 0⟩ : T) = -(ρ * ηi ^ n) := by rw [← hα, ← hn]; ring
    have hc : (ρ * ηi ^ n).c = 0 := by
      have := congrArg T.c key; simp only [neg_c] at this; linarith
    have := neg_case n hc
    subst this
    have := congrArg T.a key; simp [ρ] at this <;> omega

end T
end OMAThue

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H1_R1.H2 :=
  fun u v h => OMAThue.T.thue_three u v h
