import OMAStatements.S_oeis_a292035
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 41
  | n + 4 => 7 * u (n + 3) - 7 * u (n + 2) + 7 * u (n + 1) - u n

noncomputable def f (s : ℝ) n := u (n + 2) + u n - (7 + s) / 2 * u (n + 1)

theorem i {s : ℝ} (p : s ^ 2 = 29) n :
    2 * (31 - 7 * s) * (f s n ^ 2 - 2 ^ 2) = (4 * f s (n + 1) - (7 - s) * f s n) ^ 2 := by
  induction n <;> simp [f, u] at * <;> grind

theorem l {s x y : ℝ} (p : s ^ 2 = 29) (q : x * y = 1) (r : x + y = (7 + s) / 2) :
    ∀ n, x ^ (n + 1) + y ^ (n + 1) = s * u (n + 1) + f s n
  | 0 | 1 => by simp [f, u]; grind
  | n + 2 => by
    have a := l p q r n
    have b := l p q r (n + 1)
    simp [f, u] at *
    linear_combination (7+s)/2*b - a + (x^(n+2)+y^(n+2))*r - (x^(n+1)+y^(n+1))*q + u (n+2)/4*p

theorem k {s v x y : ℝ} (p : s ^ 2 = 29) (h : 0 ≤ s) (j : 0 ≤ s → v ^ 2 = 14 * s + 62)
    (r : 0 ≤ v) (a : x = (7 + s + v) / 4) (b : y = (7 + s - v) / 4) n :
    round (1 / s * x ^ (n + 1)) = u (n + 1) := by
  have q : x * y = 1 := by grind
  have d : 5 < s := by nlinarith
  have e : 0 < y := by nlinarith
  have g : y ≤ 1 / 3 := by nlinarith
  have t := abs_le_of_sq_le_sq' (by nlinarith [(sq_nonneg _).trans (i p n).ge] : f s n ^ 2 ≤ 2 ^ 2) zero_le_two
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> nlinarith only [(by field_simp : s * (1 / s * x ^ (n + 1)) = x ^ (n + 1)), l p q (by linarith) n, d, g, pow_le_of_le_one e.le (by linarith) n.add_one_ne_zero, t.1, t.2, pow_pos e (n + 1)]

theorem g n : OMA.S_oeis_a292035.a (n + 1) = u (n + 1) :=
  k (by norm_num [Real.sq_sqrt]) (Real.sqrt_nonneg _)
    (fun h => by rw [← Real.sqrt_mul, Real.sq_sqrt] <;> linarith) (by positivity) rfl rfl n

theorem OMA.solution : type_of% @OMA.S_oeis_a292035.main := by
  rintro (_ | _ | _ | _ | _ | n) h <;> simp [g, u] at *
