import OMAReductions.R_OeisA219023_conjecture_4_R1

noncomputable section

def F (k : ℕ) : ℕ → ℕ :=
  Nat.rec Nat.succ (fun k r a => Nat.mul (r a) (r (Nat.add a (Nat.pow 2 k)))) k

open Nat in
theorem H {K x : ℕ} (h : Coprime x (F K 0)) (_ : 2 ≤ x := by omega) (_ : x < (2 ^ K + 1) ^ 2 := by omega) : x.Prime := by
  have e (k a) : F k a * a ! = (a + 2 ^ k)! := by
    induction k generalizing a with
    | zero => simp [F, factorial_succ]
    | succ k ih => show F k a * F k (a + 2 ^ k) * _ = _; rw [mul_comm (F k a), mul_assoc, ih, ih, pow_succ, mul_two, add_assoc]
  rw [show F K 0 = (2 ^ K)! by simpa using e K 0, coprime_factorial_iff (by omega)] at h
  by_contra hp
  nlinarith [minFac_sq_le_self (by omega) hp, Nat.mul_le_mul h h]

def g a b m p :=
  Nat.beq (Nat.gcd (Nat.mul (Nat.mul p (Nat.sub a p)) (Nat.add b p)) m) 1

def T n a b p :=
  g a b (F 8 0) p && Nat.beq (Nat.gcd (Nat.mul (Nat.sub a p) (Nat.add b p)) (F 15 0)) 1 && Nat.blt n p && Nat.blt p (2 * n)

def P k := ∃ q, T k (k * k - k) (k * k + k) q = true

def S (t c : ℕ → Bool) (s f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ r p => Bool.rec (r (Nat.add p s)) (t p || r (Nat.add p s)) (c p)) f

theorem B {x y c : Bool} (h : Bool.rec (motive := fun _ => Bool) y (x || y) c = true) : x = true ∨ y = true := by
  cases c <;> simp_all

theorem R {t c s} : ∀ f p, S t c s f p = true → ∃ q, t q = true
  | 0, _, h => nomatch h
  | f + 1, p, h => (B h).elim (⟨p, ·⟩) (R f _)

def C : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => S (S (T n (n * n - n) (n * n + n)) (g (n * n - n) (n * n + n) (F 8 0)) 210 (n / 210 + 1))
      (g (n * n - n) (n * n + n) 210) 2 n (n ||| 1) && C c (n + 1)

theorem G {m : ℕ} : ∀ c {n}, C c n = true → (∀ k, n + c ≤ k → k < m → P k) → ∀ k, n ≤ k → k < m → P k
  | 0, _, _, g => g
  | c + 1, n, h, g => fun k a b => by
    simp [C] at h
    rcases a.eq_or_lt with rfl | a
    · exact let ⟨_, h⟩ := R _ _ h.1; R _ _ h
    · exact G c h.2 (fun k a => g k (by omega)) k a b

theorem OMA.solution : OMA.R_OeisA219023_conjecture_4_R1.H1 := by
  intro n a b
  have ⟨p, h⟩ := (G 1936 ?_ <| G 1936 ?_ <| G 1936 ?_ <| G 1936 ?_ <| G 1936 ?_ <| G 1936 ?_ <| G 1936 ?_ <| G 1931 ?_ <| fun _ _ _ => by omega) n a (by omega : n < 20001)
  any_goals decide +kernel
  simp [T, g, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left] at h
  have := Nat.mul_le_mul_right n a
  have := Nat.mul_le_mul_right n b
  rw [sq]
  exact ⟨p, H h.1.1.1.1.1, h.1.2, h.2, H h.1.1.2.1, H h.1.1.2.2⟩
