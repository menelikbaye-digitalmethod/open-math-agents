import OMAStatements.S_oeis_a133158

/-!
Proof. Write BT for the binomial transform and f(k) = C(2k,k).

1. With F(n) = Sum_{k<=n} (-1)^k C(n+k,k), Pascal's rule gives
   2 F(n+1) = F(n) + (-1)^(n+1) (C(2n+2,n+1) + C(2n+1,n+1)), hence for b(n) = (-1)^n F(n):
   4 b(n+1) + 2 b(n) = 3 f(n+1).
2. BT turns a first-order relation alpha u(k+1) + beta u(k) = gamma v(k+1) + delta v(k) into
   alpha U(n+1) + (beta-alpha) U(n) = gamma V(n+1) + (delta-gamma) V(n), because
   BT g (n+1) = BT g n + BT (g(.+1)) n. Applied twice: 4 a(n+1) - 6 a(n) = 3 c(n+1) - 6 c(n),
   where c is the second binomial transform of f.
3. Also BT (k g(k)) (n+1) = (n+1) BT (g(.+1)) n. From (k+1) f(k+1) = (4k+2) f(k) this gives
   (n+2) f1(n+2) = (6n+9) f1(n+1) - 5(n+1) f1(n) for f1 = BT f, and one more transform gives a
   third-order relation for c whose difference form proves, by induction from c(0..2) = 1, 4, 18,
   (n+2) c(n+2) = (8n+12) c(n+1) - 12(n+1) c(n).
4. Twice the target recurrence is an explicit combination of step 2 at n, n+1, n+2 and step 3 at
   n, n+1.
-/
namespace A133158Aux
open OMA.S_oeis_a133158 Finset

theorem bt_succ (g : ℕ → ℤ) (n : ℕ) :
    binomialTransform g (n + 1) =
      binomialTransform g n + binomialTransform (fun k => g (k + 1)) n := by
  unfold binomialTransform
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right]
  rw [sum_range_succ (fun k => ((n.choose (k+1) : ℕ) : ℤ) * g (k+1)), Nat.choose_succ_self,
    sum_range_succ' (fun k => ((n.choose k : ℕ) : ℤ) * g k)]
  simp
  ring

theorem bt_mul (g : ℕ → ℤ) (n : ℕ) :
    binomialTransform (fun k => (k : ℤ) * g k) (n + 1) =
      ((n : ℤ) + 1) * binomialTransform (fun k => g (k + 1)) n := by
  unfold binomialTransform
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have h := Nat.add_one_mul_choose_eq n k
  have h' : ((n + 1 : ℕ) : ℤ) * (n.choose k : ℤ) = ((n + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  linear_combination (g (k + 1)) * h'.symm

theorem bt_lin (g h : ℕ → ℤ) (x y : ℤ) (n : ℕ) :
    binomialTransform (fun k => x * g k + y * h k) n =
      x * binomialTransform g n + y * binomialTransform h n := by
  simp only [binomialTransform, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> refine sum_congr rfl fun _ _ => by ring

/-- Lift a first-order relation through the binomial transform. -/
theorem lift1 (u v : ℕ → ℤ) (α β γ δ : ℤ)
    (h : ∀ k, α * u (k + 1) + β * u k = γ * v (k + 1) + δ * v k) (n : ℕ) :
    α * binomialTransform u (n + 1) + (β - α) * binomialTransform u n =
      γ * binomialTransform v (n + 1) + (δ - γ) * binomialTransform v n := by
  have e := congrArg (fun F => binomialTransform F n) (funext h)
  rw [bt_lin (fun k => u (k+1)) u, bt_lin (fun k => v (k+1)) v] at e
  rw [bt_succ u, bt_succ v]
  linear_combination e

def f (k : ℕ) : ℤ := ((2 * k).choose k : ℤ)

theorem f_rel (k : ℕ) : ((k : ℤ) + 1) * f (k + 1) = 4 * ((k : ℤ) * f k) + 2 * f k := by
  have h := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  unfold f
  have h' : ((k + 1 : ℕ) : ℤ) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by exact_mod_cast h
  push_cast at h'
  linear_combination h'


def F (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((n + k).choose k : ℤ)

theorem F_succ (n : ℕ) :
    2 * F (n + 1) = F n + (-1) ^ (n + 1) *
      (((2 * n + 2).choose (n + 1) : ℤ) + ((2 * n + 1).choose (n + 1) : ℤ)) := by
  set S1 := ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ)
  set S2 := ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((n + 1 + k).choose (k + 1) : ℤ)
  have e1 : F (n + 1) = -S1 - S2 + 1 := by
    unfold F
    rw [sum_range_succ']
    have : ∀ k ∈ range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + 1 + (k + 1)).choose (k + 1) : ℤ) =
        -((-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ)) -
          (-1 : ℤ) ^ k * ((n + 1 + k).choose (k + 1) : ℤ) := by
      intro k _
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Nat.choose_succ_succ']
      push_cast; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_neg_distrib]
    simp [S1, S2]
  have e2 : F (n + 1) = S1 + (-1) ^ (n + 1) * ((2 * n + 2).choose (n + 1) : ℤ) := by
    unfold F
    rw [sum_range_succ, show n + 1 + (n + 1) = 2 * n + 2 by omega]
  have e3 : F n + (-1) ^ (n + 1) * ((2 * n + 1).choose (n + 1) : ℤ) = -S2 + 1 := by
    unfold F
    rw [show 2 * n + 1 = n + (n + 1) by omega, ← sum_range_succ
      (fun k => (-1 : ℤ) ^ k * ((n + k).choose k : ℤ)) (n + 1), sum_range_succ']
    have : ∀ k ∈ range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + (k + 1)).choose (k + 1) : ℤ) =
        -((-1 : ℤ) ^ k * ((n + 1 + k).choose (k + 1) : ℤ)) := by
      intro k _
      rw [show n + (k + 1) = n + 1 + k by omega]; ring
    rw [sum_congr rfl this, sum_neg_distrib]
    simp [S2]
  linear_combination e1 + e2 - e3

theorem b_rel (n : ℕ) : 4 * b (n + 1) + 2 * b n = 3 * f (n + 1) := by
  have hb : ∀ m, b m = (-1) ^ m * F m := fun m => rfl
  have hs : ((2 * n + 2).choose (n + 1) : ℤ) = 2 * ((2 * n + 1).choose (n + 1) : ℤ) := by
    have h1 := Nat.choose_succ_succ' (2 * n + 1) n
    have h2 := Nat.choose_symm_half n
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h1
    have : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose (n + 1) := by omega
    exact_mod_cast this
  have hf : f (n + 1) = ((2 * n + 2).choose (n + 1) : ℤ) := by
    unfold f; rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  rw [hb, hb, hf]
  have h := F_succ n
  have hsq : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hn : (-1 : ℤ) ^ n = - (-1) ^ (n + 1) := by rw [pow_succ]; ring
  rw [hn]
  linear_combination (2 * (-1 : ℤ) ^ (n + 1)) * h +
    (2 * ((2 * n + 2).choose (n + 1) : ℤ) + 2 * ((2 * n + 1).choose (n + 1) : ℤ)) * hsq - hs


theorem bt_shift (g : ℕ → ℤ) (m : ℕ) :
    binomialTransform (fun k => g (k + 1)) m = binomialTransform g (m + 1) - binomialTransform g m := by
  rw [bt_succ g m]; ring

theorem bt_k (g : ℕ → ℤ) (m : ℕ) :
    binomialTransform (fun k => (k : ℤ) * g k) (m + 1) =
      ((m : ℤ) + 1) * (binomialTransform g (m + 1) - binomialTransform g m) := by
  rw [bt_mul, bt_shift]

theorem bt_add (g h : ℕ → ℤ) (n : ℕ) :
    binomialTransform (fun k => g k + h k) n = binomialTransform g n + binomialTransform h n := by
  simp only [binomialTransform, mul_add, sum_add_distrib]

theorem bt_smul (x : ℤ) (g : ℕ → ℤ) (n : ℕ) :
    binomialTransform (fun k => x * g k) n = x * binomialTransform g n := by
  simp only [binomialTransform, mul_sum]
  refine sum_congr rfl fun _ _ => by ring

def f1 (n : ℕ) : ℤ := binomialTransform f n
def b1 (n : ℕ) : ℤ := binomialTransform b n
def c (n : ℕ) : ℤ := binomialTransform f1 n

theorem f1_rel (n : ℕ) :
    ((n : ℤ) + 2) * f1 (n + 2) = (6 * (n : ℤ) + 9) * f1 (n + 1) - 5 * ((n : ℤ) + 1) * f1 n := by
  have e := congrArg (fun G => binomialTransform G (n + 1)) (funext f_rel)
  have e : _ := e
  have hl : (fun k : ℕ => ((k : ℤ) + 1) * f (k + 1)) = fun k => (fun j : ℕ => (j : ℤ) * f j) (k + 1) := by
    funext k; push_cast; ring
  rw [hl, bt_shift (fun j : ℕ => (j : ℤ) * f j),
    bt_add (fun x => 4 * ((x : ℤ) * f x)) (fun x => 2 * f x),
    bt_smul 4 (fun x => (x : ℤ) * f x), bt_smul 2 f, bt_k f (n + 1), bt_k f n] at e
  unfold f1
  push_cast at e
  linear_combination e

theorem c_rel3 (n : ℕ) :
    binomialTransform (fun k => (fun j : ℕ => (j : ℤ) * f1 j) (k + 2)) (n + 1) =
      binomialTransform (fun k => 6 * (fun j : ℕ => (j : ℤ) * f1 j) (k + 1) + 3 * f1 (k + 1) +
        (-5) * (fun j : ℕ => (j : ℤ) * f1 j) k + (-5) * f1 k) (n + 1) := by
  congr 1; funext k
  have := f1_rel k
  push_cast; linear_combination this

theorem c_rel (n : ℕ) :
    ((n : ℤ) + 2) * c (n + 2) - (8 * (n : ℤ) + 12) * c (n + 1) + 12 * ((n : ℤ) + 1) * c n = 0 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have e := c_rel3 m
    set H := fun j : ℕ => (j : ℤ) * f1 j
    rw [bt_shift (fun k => H (k + 1)), bt_shift H, bt_shift H,
      bt_add (fun k => 6 * H (k + 1) + 3 * f1 (k + 1) + -5 * H k) (fun k => -5 * f1 k),
      bt_add (fun k => 6 * H (k + 1) + 3 * f1 (k + 1)) (fun k => -5 * H k),
      bt_add (fun k => 6 * H (k + 1)) (fun k => 3 * f1 (k + 1)),
      bt_smul 6 (fun k => H (k + 1)), bt_smul 3 (fun k => f1 (k + 1)), bt_smul (-5) H,
      bt_smul (-5) f1, bt_shift H, bt_shift f1] at e
    simp only [H] at e
    rw [bt_k f1 (m + 1 + 1), bt_k f1 (m + 1), bt_k f1 m] at e
    unfold c at ih ⊢
    push_cast at e ih ⊢
    linear_combination e + ih


theorem a_rel (n : ℕ) : 4 * a (n + 1) - 6 * a n = 3 * c (n + 1) - 6 * c n := by
  have h1 := lift1 b f 4 2 3 0 (fun k => by linear_combination b_rel k)
  have h2 := lift1 b1 f1 4 (-2) 3 (-3) (fun k => by
    have := h1 k; unfold b1 f1; linear_combination this) n
  show 4 * binomialTransform b1 (n + 1) - 6 * binomialTransform b1 n =
    3 * binomialTransform f1 (n + 1) - 6 * binomialTransform f1 n
  linear_combination h2

end A133158Aux

open A133158Aux OMA.S_oeis_a133158 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133158.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  have e0 := a_rel m
  have e1 := a_rel (m + 1)
  have e2 := a_rel (m + 2)
  have g0 := c_rel m
  have g1 := c_rel (m + 1)
  push_cast at e0 e1 e2 g0 g1 ⊢
  have : 2 * (2 * ((m : ℤ) + 3) * a (m + 3) + (-19 * ((m : ℤ) + 3) + 12) * a (m + 2) +
      6 * (8 * ((m : ℤ) + 3) - 11) * a (m + 1) + 36 * (-((m : ℤ) + 3) + 2) * a m) = 0 := by
    linear_combination (12 * (m : ℤ) + 12) * e0 + (-8 * (m : ℤ) - 18) * e1 + ((m : ℤ) + 3) * e2
      - 6 * g0 + 3 * g1
  linarith
