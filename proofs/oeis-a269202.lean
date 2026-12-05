import OMAStatements.S_oeis_a269202
import Mathlib
/-! Transfer-matrix count over columns with a budget for the one allowed pair; a decided 5-row table gives the recurrence, hence the generating function and the closed form. -/
open OMA.S_oeis_a269202 Finset PowerSeries

abbrev B := Fin 2
abbrev K := B → Fin 4
def H (d e : Fin 4) : ℕ := if d.1 + e.1 = 3 then 1 else 0
def D (p q : K) : ℕ := ∑ r, H (p r) (q r) + H (p 0) (q 1) + H (p 1) (q 0)
def G {n : ℕ} (x : Fin (n+1) → K) : ℕ := ∑ i : Fin n, D (x i.castSucc) (x i.succ)

theorem O (m : ℕ) (x : B → Fin (m+1) → Fin 4) : pairsTotallingThree m x = G fun i r => x r i := by
  simp only [pairsTotallingThree, G, D, H, sum_add_distrib, card_filter, Fintype.sum_prod_type]
  rw [sum_comm]

abbrev W (n : ℕ) (b : B) (p : K) := {x : Fin (n+1) → K // x 0 = p ∧ G x ≤ b}
abbrev N (b : B) (p : K) := {q : K // D p q ≤ b}
def L (b : B) (p q : K) : B := ⟨b - D p q, by omega⟩

theorem A {n : ℕ} (x : Fin (n+2) → K) : G x = D (x 0) (x 1) + G (Fin.tail x) := Fin.sum_univ_succ _

def E (n : ℕ) (b : B) (p : K) : W (n+1) b p ≃ Σ q : N b p, W n (L b p q) q where
  toFun z := by
    have h := z.2.2
    rw [A, z.2.1] at h
    exact ⟨⟨z.1 1, by omega⟩, Fin.tail z.1, rfl, by change _ ≤ b.1 - D p (z.1 1); omega⟩
  invFun := fun ⟨⟨q, hq⟩, y, e, h⟩ => ⟨Fin.cons p y, rfl, by
    subst e; rw [A]; change _ ≤ b.1 - D p (y 0) at h; show D p (y 0) + G y ≤ b; omega⟩
  left_inv := fun ⟨x, e, _⟩ => by subst e; exact Subtype.ext (Fin.cons_self_tail x)
  right_inv := fun ⟨_, _, e, _⟩ => Sigma.subtype_ext (Subtype.ext e) rfl

def S (m : ℕ) : {x : B → Fin (m+1) → Fin 4 // pairsTotallingThree m x ≤ 1} ≃ Σ p, W m 1 p where
  toFun z := ⟨(z.1 · 0), (fun i r => z.1 r i), rfl, O m z.1 ▸ z.2⟩
  invFun z := ⟨fun r i => z.2.1 i r, by rw [O]; exact z.2.2.2⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, _, e, _⟩ => by subst e; rfl

def F (f : B → K → ℕ) (b : B) (p : K) := ∑ q : N b p, f (L b p q) q
def c : ℕ → B → K → ℕ
  | 0, _, _ => 1
  | n+1, b, p => F (c n) b p

theorem P (n : ℕ) (b : B) (p : K) : Fintype.card (W n b p) = c n b p := by
  induction n generalizing b p with
  | zero => exact Fintype.card_eq_one_iff.2 ⟨⟨fun _ => p, rfl, by simp [G]⟩, fun ⟨x, e, _⟩ => Subtype.ext (funext fun i => Fin.fin_one_eq_zero i ▸ e)⟩
  | succ n ih => exact (Fintype.card_congr (E n b p)).trans (Fintype.card_sigma.trans (Fintype.sum_congr _ _ fun _ => ih _ _))

theorem Q (n : ℕ) : a (n+1) = ∑ p, c n 1 p :=
  (Fintype.card_subtype _).symm.trans ((Fintype.card_congr (S n)).trans (Fintype.card_sigma.trans (Fintype.sum_congr _ _ (P n 1))))

def T (k : Fin 5) (b : B) (p : K) : ℕ :=
  ![![![1,1],![1,1]], ![![9,4],![9,12]], ![![51,26],![99,74]], ![![309,154],![741,554]], ![![1851,926],![5547,3822]]] k b (if p 0 = p 1 then 0 else 1)

theorem U : ∀ k : Fin 4, ∀ b p, T k.succ b p = F (T k.castSucc) b p := by decide +kernel

theorem Y : c 0 = T 0 ∧ c 1 = T 1 ∧ c 2 = T 2 ∧ c 3 = T 3 ∧ c 4 = T 4 := by
  have h (k : Fin 5) : c k = T k := by
    induction k using Fin.induction with
    | zero => exact funext₂ (by decide +kernel)
    | succ k ih => funext b p; rw [U, ← ih]; rfl
  exact ⟨h 0, h 1, h 2, h 3, h 4⟩

theorem V (n : ℕ) (b : B) (p : K) :
    c (n+4) b p + 36*c n b p + 60*c (n+1) b p + 13*c (n+2) b p = 10*c (n+3) b p := by
  induction n generalizing b p with
  | zero => simp only [zero_add, Y]; revert b p; decide +kernel
  | succ n ih =>
    show F _ b p + 36*F _ b p + 60*F _ b p + 13*F _ b p = 10*F _ b p
    simp only [F, mul_sum, ← sum_add_distrib, ih]

theorem Z : a 1 = 16 ∧ a 2 = 180 ∧ a 3 = 1284 ∧ a 4 = 9612 := by
  rw [Q, Q, Q, Q]; simp only [Y]; decide +kernel

theorem R (m : ℕ) : (a (m+5) : ℚ) = 10*a (m+4) - 13*a (m+3) - 60*a (m+2) - 36*a (m+1) := by
  simp only [eq_sub_iff_add_eq]; norm_cast; simp only [Q, mul_sum, ← sum_add_distrib, V]

theorem OMA.solution : type_of% @OMA.S_oeis_a269202.main := by
  refine ⟨fun n h => ?_, ?_, fun n h => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast R m
  · set s := PowerSeries.mk fun n => (a n : ℚ)
    suffices h : s - 10 • (s*X^1) + 13 • (s*X^2) + 60 • (s*X^3) + 36 • (s*X^4) = 16 • X^1 + 20 • X^2 - 308 • X^3 + 72 • X^4 by linear_combination h
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
    by_cases h : n ≤ 4
    · interval_cases n <;> norm_num [Z, a.eq_1]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 h)
    simp +arith
    linarith only [R m]
  · induction n using Nat.strong_induction_on with | _ n ih
    by_cases s : n ≤ 4
    · interval_cases n <;> norm_num [Z]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 s)
    rw [R, ih, ih, ih, ih]
    · push_cast; ring
    all_goals omega
