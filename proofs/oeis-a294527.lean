import OMAStatements.S_oeis_a294527

namespace OMA.P294527

open OMA.S_oeis_a294527

lemma L1 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B) :
    (Nat.choose A' B' : ℚ) * ((A' : ℚ) - (B' : ℚ)) = (A' : ℚ) * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  by_cases h : B ≤ A + 1
  · have h1 := Nat.choose_mul_succ_eq A B
    have q : (Nat.choose A B : ℚ) * ((A : ℚ) + 1)
        = (Nat.choose (A + 1) B : ℚ) * (((A + 1 - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination -q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L2 (A B A' B' : ℕ) (hA : A' = A) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * (B' : ℚ) = (Nat.choose A B : ℚ) * ((A : ℚ) - (B : ℚ)) := by
  rw [hA, hB]
  by_cases h : B ≤ A
  · have h1 := Nat.choose_succ_right_eq A B
    have q : (Nat.choose A (B + 1) : ℚ) * ((B : ℚ) + 1)
        = (Nat.choose A B : ℚ) * (((A - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L3 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * (B' : ℚ) = (A' : ℚ) * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  have h1 := Nat.add_one_mul_choose_eq A B
  have q : ((A : ℚ) + 1) * (Nat.choose A B : ℚ)
      = (Nat.choose (A + 1) (B + 1) : ℚ) * ((B : ℚ) + 1) := by exact_mod_cast h1
  push_cast at q ⊢
  linear_combination -q

/-- Polynomial expressions in two variables with integer coefficients. -/
inductive PE where
  | c : ℤ → PE
  | x : PE
  | y : PE
  | add : PE → PE → PE
  | mul : PE → PE → PE

/-- Evaluation of a polynomial expression. -/
def PE.ev (X Y : ℚ) : PE → ℚ
  | .c n => (n : ℚ)
  | .x => X
  | .y => Y
  | .add p q => PE.ev X Y p + PE.ev X Y q
  | .mul p q => PE.ev X Y p * PE.ev X Y q

/-- Substitution of `y + 1` for `y`. -/
def PE.shift : PE → PE
  | .c n => .c n
  | .x => .x
  | .y => .add .y (.c 1)
  | .add p q => .add (PE.shift p) (PE.shift q)
  | .mul p q => .mul (PE.shift p) (PE.shift q)

theorem PE.ev_shift (X Y : ℚ) (p : PE) : PE.ev X (Y + 1) p = PE.ev X Y (PE.shift p) := by
  induction p with
  | c n => simp [PE.ev, PE.shift]
  | x => simp [PE.ev, PE.shift]
  | y => simp [PE.ev, PE.shift]
  | add p q hp hq => simp only [PE.ev, PE.shift, hp, hq]
  | mul p q hp hq => simp only [PE.ev, PE.shift, hp, hq]

theorem PE.ev_y_mul (X : ℚ) (p : PE) : PE.ev X 0 (PE.mul PE.y p) = 0 := by
  simp [PE.ev]

/-- Value of a coefficient list in one variable. -/
def ev1 (X : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: p => (a : ℚ) + X * ev1 X p

def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q

def smul1 (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: q => (a * b) :: smul1 a q

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)

theorem ev1_add1 (X : ℚ) : ∀ p q : List ℤ, ev1 X (add1 p q) = ev1 X p + ev1 X q
  | [], q => by simp [add1, ev1]
  | a :: p, [] => by simp [add1, ev1]
  | a :: p, b :: q => by
      simp only [add1, ev1, ev1_add1 X p q]
      push_cast
      ring

theorem ev1_smul1 (X : ℚ) (a : ℤ) : ∀ q : List ℤ, ev1 X (smul1 a q) = (a : ℚ) * ev1 X q
  | [] => by simp [smul1, ev1]
  | b :: q => by
      simp only [smul1, ev1, ev1_smul1 X a q]
      push_cast
      ring

theorem ev1_mul1 (X : ℚ) : ∀ p q : List ℤ, ev1 X (mul1 p q) = ev1 X p * ev1 X q
  | [], q => by simp [mul1, ev1]
  | a :: p, q => by
      simp only [mul1, ev1_add1, ev1_smul1, ev1, ev1_mul1 X p q]
      push_cast
      ring

/-- Value of a coefficient table in two variables. -/
def ev2 (X Y : ℚ) : List (List ℤ) → ℚ
  | [] => 0
  | a :: p => ev1 X a + Y * ev2 X Y p

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q

def smul2 (a : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | b :: q => mul1 a b :: smul2 a q

def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: p, q => add2 (smul2 a q) ([] :: mul2 p q)

theorem ev2_add2 (X Y : ℚ) :
    ∀ p q : List (List ℤ), ev2 X Y (add2 p q) = ev2 X Y p + ev2 X Y q
  | [], q => by simp [add2, ev2]
  | a :: p, [] => by simp [add2, ev2]
  | a :: p, b :: q => by
      simp only [add2, ev2, ev1_add1, ev2_add2 X Y p q]
      ring

theorem ev2_smul2 (X Y : ℚ) (a : List ℤ) :
    ∀ q : List (List ℤ), ev2 X Y (smul2 a q) = ev1 X a * ev2 X Y q
  | [] => by simp [smul2, ev2]
  | b :: q => by
      simp only [smul2, ev2, ev1_mul1, ev2_smul2 X Y a q]
      ring

theorem ev2_mul2 (X Y : ℚ) :
    ∀ p q : List (List ℤ), ev2 X Y (mul2 p q) = ev2 X Y p * ev2 X Y q
  | [], q => by simp [mul2, ev2]
  | a :: p, q => by
      simp only [mul2, ev2_add2, ev2_smul2, ev2, ev1, ev2_mul2 X Y p q]
      ring

/-- Strict copy of a coefficient list (continuation passing, forces every entry). -/
def frK {α : Type} : List ℤ → (List ℤ → α) → α
  | [], K => K []
  | a :: p, K => frK p (fun r =>
      match a with
      | Int.ofNat 0 => K ((0 : ℤ) :: r)
      | Int.ofNat (n + 1) => K (Int.ofNat (n + 1) :: r)
      | Int.negSucc 0 => K (Int.negSucc 0 :: r)
      | Int.negSucc (n + 1) => K (Int.negSucc (n + 1) :: r))

theorem frK_eq {α : Type} (l : List ℤ) : ∀ K : List ℤ → α, frK l K = K l := by
  induction l with
  | nil => intro K; rfl
  | cons a p ih =>
    intro K
    simp only [frK, ih]
    split <;> rfl

/-- Strict copy of a coefficient table. -/
def ftK {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], K => K []
  | a :: p, K => ftK p (fun r => frK a (fun b => K (b :: r)))

theorem ftK_eq {α : Type} (l : List (List ℤ)) : ∀ K : List (List ℤ) → α, ftK l K = K l := by
  induction l with
  | nil => intro K; rfl
  | cons a p ih =>
    intro K
    simp only [ftK, ih, frK_eq]

/-- Strict copy of a coefficient table. -/
def sT (t : List (List ℤ)) : List (List ℤ) := ftK t (fun r => r)

theorem sT_eq (t : List (List ℤ)) : sT t = t := by
  unfold sT
  rw [ftK_eq]

/-- Coefficient table of a polynomial expression. -/
def PE.nf : PE → List (List ℤ)
  | .c n => [[n]]
  | .x => [[0, 1]]
  | .y => [[], [1]]
  | .add p q => sT (add2 (PE.nf p) (PE.nf q))
  | .mul p q => sT (mul2 (PE.nf p) (PE.nf q))

theorem PE.ev_nf (X Y : ℚ) (p : PE) : ev2 X Y (PE.nf p) = PE.ev X Y p := by
  induction p with
  | c n => simp [PE.nf, PE.ev, ev2, ev1]
  | x => simp [PE.nf, PE.ev, ev2, ev1]
  | y => simp [PE.nf, PE.ev, ev2, ev1]
  | add p q hp hq => simp only [PE.nf, PE.ev, sT_eq, ev2_add2, hp, hq]
  | mul p q hp hq => simp only [PE.nf, PE.ev, sT_eq, ev2_mul2, hp, hq]

def z1 : List ℤ → Bool
  | [] => true
  | a :: p => (a == 0) && z1 p

def z2 : List (List ℤ) → Bool
  | [] => true
  | a :: p => z1 a && z2 p

theorem ev1_z1 (X : ℚ) : ∀ p : List ℤ, z1 p = true → ev1 X p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [z1, Bool.and_eq_true, beq_iff_eq] at h
      simp [ev1, h.1, ev1_z1 X p h.2]

theorem ev2_z2 (X Y : ℚ) : ∀ p : List (List ℤ), z2 p = true → ev2 X Y p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [z2, Bool.and_eq_true] at h
      simp [ev2, ev1_z1 X a h.1, ev2_z2 X Y p h.2]

theorem PE.zero_of (p : PE) (h : z2 (PE.nf p) = true) (X Y : ℚ) : PE.ev X Y p = 0 := by
  rw [← PE.ev_nf]
  exact ev2_z2 X Y _ h

theorem PE.eq_of (p q : PE) (h : z2 (PE.nf (PE.add p (PE.mul (PE.c (-1)) q))) = true)
    (X Y : ℚ) : PE.ev X Y p = PE.ev X Y q := by
  have h0 := PE.zero_of _ h X Y
  simp only [PE.ev] at h0
  push_cast at h0
  linarith

/-- Substitution of `x - 1` for `x` and `y + 1` for `y`. -/
def PE.shift2 : PE → PE
  | .c n => .c n
  | .x => .add .x (.c (-1))
  | .y => .add .y (.c 1)
  | .add p q => .add (PE.shift2 p) (PE.shift2 q)
  | .mul p q => .mul (PE.shift2 p) (PE.shift2 q)

theorem PE.ev_shift2 (X Y : ℚ) (p : PE) :
    PE.ev (X - 1) (Y + 1) p = PE.ev X Y (PE.shift2 p) := by
  induction p with
  | c n => simp [PE.ev, PE.shift2]
  | x => simp [PE.ev, PE.shift2, sub_eq_add_neg]
  | y => simp [PE.ev, PE.shift2]
  | add p q hp hq => simp only [PE.ev, PE.shift2, hp, hq]
  | mul p q hp hq => simp only [PE.ev, PE.shift2, hp, hq]

/-- Telescoping along an antidiagonal. -/
theorem tele (g g1 : ℕ → ℕ → ℚ) (h : ∀ e k, g1 (e + 1) k = g e (k + 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (g1 (n - k) k - g (n - k) k) = g1 0 n - g n 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ (fun k => g1 (n - k) k),
    Finset.sum_range_succ' (fun k => g (n - k) k)]
  have e : ∑ k ∈ Finset.range n, g1 (n - k) k = ∑ k ∈ Finset.range n, g (n - (k + 1)) (k + 1) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [← h]
    congr 1
    omega
  rw [e]
  simp only [Nat.sub_self, Nat.sub_zero]
  ring

namespace R1



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  ((k : ℚ) * (1 / ((1 : ℚ) + (N : ℚ)))) * (Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * N + 2) (N + k + 1) : ℚ)

def tDen : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 5) (PE.mul PE.x (PE.c 2))))

def tNum : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c (-1)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 26) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))) (PE.add (PE.add (PE.c 138) (PE.mul PE.x (PE.add (PE.c 111) (PE.mul PE.x (PE.c 21))))) (PE.mul PE.y (PE.add (PE.add (PE.c 239) (PE.mul PE.x (PE.add (PE.c 138) (PE.mul PE.x (PE.c 18))))) (PE.mul PE.y (PE.add (PE.add (PE.c 77) (PE.mul PE.x (PE.c 24))) (PE.mul PE.y (PE.c 6))))))))))

def tKn : PE := PE.mul PE.y tNum

def tOne : PE := PE.c 1

def tDen1 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))))

def tK1 : PE := PE.add (PE.c 1) (PE.y)

def tK2 : PE := PE.add (PE.c 3) (PE.y)

def tK3 : PE := PE.mul tK1 tOne

def tK4 : PE := PE.mul tK2 tOne

def tK5 : PE := PE.mul (PE.c 2) (PE.add (PE.c 3) (PE.x))

def tK6 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK7 : PE := PE.mul tK5 tOne

def tK8 : PE := PE.mul tK6 tOne

def tK9 : PE := PE.add (PE.c 5) (PE.mul PE.x (PE.c 2))

def tK10 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK11 : PE := PE.mul tK9 tK7

def tK12 : PE := PE.mul tK10 tK8

def tK13 : PE := PE.mul (PE.c 2) (PE.add (PE.c 2) (PE.x))

def tK14 : PE := PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)

def tK15 : PE := PE.mul tK13 tK11

def tK16 : PE := PE.mul tK14 tK12

def tK17 : PE := PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))

def tK18 : PE := PE.add (PE.add (PE.c 2) (PE.x)) (PE.y)

def tK19 : PE := PE.mul tK17 tK15

def tK20 : PE := PE.mul tK18 tK16

def tK21 : PE := PE.add (PE.c 5) (PE.mul PE.x (PE.c 2))

def tK22 : PE := PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)

def tK23 : PE := PE.mul tK21 tK7

def tK24 : PE := PE.mul tK22 tK8

def tK25 : PE := PE.add (PE.c 1) (PE.x)

def tK26 : PE := PE.y

def tK27 : PE := PE.add (PE.c 2) (PE.x)

def tK28 : PE := PE.y

def tK29 : PE := PE.add (PE.c 3) (PE.x)

def tK30 : PE := PE.y

def tK31 : PE := PE.mul (tK25) (PE.mul (tOne) (tK19))

def tK32 : PE := PE.mul (tK26) (PE.mul (tOne) (tK20))

def tK33 : PE := PE.mul (tK27) (PE.mul (tOne) (tK23))

def tK34 : PE := PE.mul (tK28) (PE.mul (tOne) (tK24))

def tK35 : PE := PE.mul (tK29) (PE.mul (tOne) (tOne))

def tK36 : PE := PE.mul (tK30) (PE.mul (tOne) (tOne))

def tK37 : PE := PE.mul (tDen) (PE.mul (tOne) (tOne))

def tK38 : PE := PE.mul (tKn) (PE.mul (tOne) (tOne))

def tK39 : PE := PE.mul ((PE.shift2 tDen)) (PE.mul (tK3) (tK11))

def tK40 : PE := PE.mul ((PE.shift2 tKn)) (PE.mul (tK4) (tK12))

def tK41 : PE := PE.add (PE.c 1) (PE.y)

def tK42 : PE := PE.mul (PE.c 2) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c 5) (PE.mul PE.x (PE.c 2)))))))

def tK43 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.y) (PE.mul (PE.add (PE.c 3) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 26) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))) (PE.add (PE.add (PE.c 226) (PE.mul PE.x (PE.add (PE.c 195) (PE.mul PE.x (PE.c 39))))) (PE.mul PE.y (PE.add (PE.add (PE.c 243) (PE.mul PE.x (PE.add (PE.c 150) (PE.mul PE.x (PE.c 18))))) (PE.mul PE.y (PE.add (PE.add (PE.c 71) (PE.mul PE.x (PE.c 24))) (PE.mul PE.y (PE.c 6)))))))))))))

def tK44 : PE := PE.mul (PE.c 4) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c 5) (PE.mul PE.x (PE.c 2)))))))

def tK45 : PE := PE.c 1

def tK46 : PE := PE.mul (PE.c (-2)) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 9) (PE.mul PE.x (PE.c 2))) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 13) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))) (PE.add (PE.add (PE.c 26) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))))))

def tK47 : PE := PE.mul (PE.c 2) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))))

def tK48 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 26) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))) (PE.add (PE.add (PE.c 360) (PE.mul PE.x (PE.add (PE.c 175) (PE.mul PE.x (PE.c 21))))) (PE.mul PE.y (PE.add (PE.add (PE.c 175) (PE.mul PE.x (PE.c 42))) (PE.mul PE.y (PE.c 21)))))))

def tK49 : PE := PE.mul (PE.c 4) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c 5) (PE.mul PE.x (PE.c 2))))))

def tK50 : PE := PE.mul (PE.c 2) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 10) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))) (PE.add (PE.add (PE.c 26) (PE.mul PE.x (PE.c 3))) (PE.mul PE.y (PE.c 3))))))

def tK51 : PE := PE.mul (PE.c 4) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.add (PE.c 3) (PE.mul PE.x (PE.c 2))))

def tK52 : PE := PE.c 2

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ))

/-- The shifted telescoping certificate. -/
def G1 (m k : ℕ) : ℚ :=
  PE.ev ((m : ℚ) - 1) ((k : ℚ) + 1) tKn / PE.ev ((m : ℚ) - 1) ((k : ℚ) + 1) tDen
    * ((Nat.choose (k + 3) (k + 1) : ℚ) * (Nat.choose (2 * m + 4) (m + k + 3) : ℚ))

lemma ne1 (m : ℕ) : ((1 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne2 (m : ℕ) : ((2 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne3 (m : ℕ) : ((3 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne4 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [tDen, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (?_))
  all_goals push_cast
  all_goals positivity

lemma ne5 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tDen) ≠ 0 := by
  rw [PE.eq_of (PE.shift2 tDen) tDen1 (by decide +kernel)]
  simp only [tDen1, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (?_))
  all_goals push_cast
  all_goals positivity

lemma ne6 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK41 ≠ 0 := by
  simp only [tK41, PE.ev]
  push_cast
  positivity

lemma ne7 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK44 ≠ 0 := by
  simp only [tK44, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((-2 : ℚ) * ((4 : ℚ) + (k : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (k : ℚ)) + ((2 : ℚ) * (m : ℚ))) * ((13 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) * T (m) k + ((-1 : ℚ) * ((2 : ℚ) + (k : ℚ) + (m : ℚ)) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((360 : ℚ) + ((21 : ℚ) * (k : ℚ) ^ 2) + ((21 : ℚ) * (m : ℚ) ^ 2) + ((175 : ℚ) * (k : ℚ)) + ((175 : ℚ) * (m : ℚ)) + ((42 : ℚ) * (k : ℚ) * (m : ℚ)))) * T (m + 1) k + ((2 : ℚ) * ((3 : ℚ) + (k : ℚ) + (m : ℚ)) * ((6 : ℚ) + (k : ℚ) + (m : ℚ)) * ((10 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) * T (m + 2) k
      = G1 m k - G m k := by
  have fb0 : (Nat.choose (k + 2) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (k + 2) (k) : ℚ) := mul_comm _ _
  have hf1 := L3 (k + 2) (k) (k + 3) (k + 1) (by ring) (by ring)
  push_cast at hf1
  have qf1 : (Nat.choose (k + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (k + 2) (k) : ℚ) := by
    simp only [tK1, tK2, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf1
  have f1 : (Nat.choose (k + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (k + 2) (k) : ℚ) := by
    simp only [tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf1 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have fb1 : (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := mul_comm _ _
  have f2 : (Nat.choose (2 * (m + 2) + 2) ((m + 2) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    rw [show 2 * (m + 2) + 2 = 2 * m + 6 from by ring]
    rw [show (m + 2) + k + 1 = m + k + 3 from by ring]
    exact fb1
  have hf3 := L1 (2 * m + 5) (m + k + 3) (2 * m + 6) (m + k + 3) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose (2 * m + 5) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    simp only [tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose (2 * m + 5) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    simp only [tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK6) * fb1
  have hf4 := L1 (2 * m + 4) (m + k + 3) (2 * m + 5) (m + k + 3) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose (2 * m + 4) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose (2 * m + 5) (m + k + 3) : ℚ) := by
    simp only [tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose (2 * m + 4) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    simp only [tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f3
  have hf5 := L3 (2 * m + 3) (m + k + 2) (2 * m + 4) (m + k + 3) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose (2 * m + 3) (m + k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose (2 * m + 4) (m + k + 3) : ℚ) := by
    simp only [tK13, tK14, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf5
  have f5 : (Nat.choose (2 * m + 3) (m + k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    simp only [tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK11) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK14) * f4
  have hf6 := L3 (2 * m + 2) (m + k + 1) (2 * m + 3) (m + k + 2) (by ring) (by ring)
  push_cast at hf6
  have qf6 : (Nat.choose (2 * m + 2) (m + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose (2 * m + 3) (m + k + 2) : ℚ) := by
    simp only [tK17, tK18, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf6
  have f6 : (Nat.choose (2 * m + 2) (m + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    simp only [tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK15) * qf6 + (PE.ev (m : ℚ) (k : ℚ) tK18) * f5
  have hf7 := L3 (2 * (m + 1) + 2) ((m + 1) + k + 1) (2 * m + 5) (m + k + 3) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (2 * (m + 1) + 2) ((m + 1) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose (2 * m + 5) (m + k + 3) : ℚ) := by
    simp only [tK21, tK22, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf7
  have f7 : (Nat.choose (2 * (m + 1) + 2) ((m + 1) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) := by
    simp only [tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK22) * f3
  have hdhF0 : ((1 : ℚ) + (m : ℚ)) ≠ 0 := ne1 m
  have hrhF0 : (1 : ℚ) / ((1 : ℚ) + (m : ℚ)) * ((1 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF0).mp rfl
  have hphF0 : (1 : ℚ) * ((k : ℚ) * (1 / ((1 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 := by
    simp only [tK25, tK26, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF0
  have hdhF1 : ((2 : ℚ) + (m : ℚ)) ≠ 0 := ne2 m
  have hrhF1 : (1 : ℚ) / ((2 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF1).mp rfl
  have hphF1 : (1 : ℚ) * ((k : ℚ) * (1 / ((2 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 := by
    simp only [tK27, tK28, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF1
  have hdhF2 : ((3 : ℚ) + (m : ℚ)) ≠ 0 := ne3 m
  have hrhF2 : (1 : ℚ) / ((3 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF2).mp rfl
  have hphF2 : (1 : ℚ) * ((k : ℚ) * (1 / ((3 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 := by
    simp only [tK29, tK30, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF2
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne4 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tDen) ≠ 0 := ne5 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) := by
    simp only [T, tK31, tK32, PE.ev]
    linear_combination ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 2) (m + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tK19) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.choose (2 * m + 2) (m + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tK26 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (k + 2) (k) : ℚ)) * f6
  have hF0 := hF0u
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) := by
    simp only [T, tK33, tK34, PE.ev]
    push_cast
    linear_combination ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * (m + 1) + 2) ((m + 1) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tK23) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (2 * (m + 1) + 2) ((m + 1) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tK28 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (k + 2) (k) : ℚ)) * f7
  have hF1 := hF1u
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) := by
    simp only [T, tK35, tK36, PE.ev]
    push_cast
    linear_combination ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * (m + 2) + 2) ((m + 2) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK30 * (Nat.choose (2 * (m + 2) + 2) ((m + 2) + k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tK30 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (k + 2) (k) : ℚ)) * f2
  have hF2 := hF2u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) := by
    simp only [G, tK37, tK38, PE.ev]
    linear_combination ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (k + 2) (k) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G1 m k * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) := by
    simp only [G1, tK39, tK40, PE.ev]
    push_cast
    simp only [PE.ev_shift2]
    linear_combination ((Nat.choose (k + 3) (k + 1) : ℚ) * (Nat.choose (2 * m + 4) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tK11) * hphG1 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tKn) * (Nat.choose (2 * m + 4) (m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11) * f1 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift2 tKn) * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (k + 2) (k) : ℚ)) * f4
  have e1hG1 := PE.eq_of tK39 (PE.mul tK42 tK41) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK40 (PE.mul tK43 tK41) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK41 ≠ 0 := ne6 m k
  have hG1 : G1 m k * PE.ev (m : ℚ) (k : ℚ) tK42 = PE.ev (m : ℚ) (k : ℚ) tK43 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G1 m k) * e1hG1 + ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK44 ≠ 0 := ne7 m k
  have EhF0 := PE.eq_of (PE.mul tK31 tK45) tK44 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK46 = ((-2 : ℚ) * ((4 : ℚ) + (k : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (k : ℚ)) + ((2 : ℚ) * (m : ℚ))) * ((13 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) := by
    simp only [tK46, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK33 tK47) tK44 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK48 = ((-1 : ℚ) * ((2 : ℚ) + (k : ℚ) + (m : ℚ)) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((360 : ℚ) + ((21 : ℚ) * (k : ℚ) ^ 2) + ((21 : ℚ) * (m : ℚ) ^ 2) + ((175 : ℚ) * (k : ℚ)) + ((175 : ℚ) * (m : ℚ)) + ((42 : ℚ) * (k : ℚ) * (m : ℚ)))) := by
    simp only [tK48, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK35 tK49) tK44 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK50 = ((2 : ℚ) * ((3 : ℚ) + (k : ℚ) + (m : ℚ)) * ((6 : ℚ) + (k : ℚ) + (m : ℚ)) * ((10 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) := by
    simp only [tK50, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK37 tK51) tK44 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK42 tK52) tK44 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK46 (PE.mul tK45 tK32)) (PE.add (PE.mul tK48 (PE.mul tK47 tK34)) (PE.add (PE.mul tK50 (PE.mul tK49 tK36)) (PE.add (PE.mul tK51 tK38) (PE.mul (PE.c (-1)) (PE.mul tK52 tK43)))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((-2 : ℚ) * ((4 : ℚ) + (k : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (k : ℚ)) + ((2 : ℚ) * (m : ℚ))) * ((13 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK45) * hF0 - (((-2 : ℚ) * ((4 : ℚ) + (k : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (k : ℚ)) + ((2 : ℚ) * (m : ℚ))) * ((13 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK45 * PE.ev (m : ℚ) (k : ℚ) tK32 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ))) * hchF0 + (((-1 : ℚ) * ((2 : ℚ) + (k : ℚ) + (m : ℚ)) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((360 : ℚ) + ((21 : ℚ) * (k : ℚ) ^ 2) + ((21 : ℚ) * (m : ℚ) ^ 2) + ((175 : ℚ) * (k : ℚ)) + ((175 : ℚ) * (m : ℚ)) + ((42 : ℚ) * (k : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK47) * hF1 - (((-1 : ℚ) * ((2 : ℚ) + (k : ℚ) + (m : ℚ)) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((360 : ℚ) + ((21 : ℚ) * (k : ℚ) ^ 2) + ((21 : ℚ) * (m : ℚ) ^ 2) + ((175 : ℚ) * (k : ℚ)) + ((175 : ℚ) * (m : ℚ)) + ((42 : ℚ) * (k : ℚ) * (m : ℚ)))) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK47 * PE.ev (m : ℚ) (k : ℚ) tK34 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ))) * hchF1 + (((2 : ℚ) * ((3 : ℚ) + (k : ℚ) + (m : ℚ)) * ((6 : ℚ) + (k : ℚ) + (m : ℚ)) * ((10 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK49) * hF2 - (((2 : ℚ) * ((3 : ℚ) + (k : ℚ) + (m : ℚ)) * ((6 : ℚ) + (k : ℚ) + (m : ℚ)) * ((10 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (k : ℚ)) + ((3 : ℚ) * (m : ℚ)))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK49 * PE.ev (m : ℚ) (k : ℚ) tK36 * ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ))) * hchF2 + (PE.ev (m : ℚ) (k : ℚ) tK51) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK52) * hG1 + (G1 m k) * EhG1 + ((Nat.choose (k + 2) (k) : ℚ) * (Nat.choose (2 * m + 6) (m + k + 3) : ℚ)) * hI

/-- The summand in the original coordinates. -/
def U (N k : ℕ) : ℚ :=
  (k : ℚ) * ((k + 2).choose k : ℚ) * ((2 * N - 2 * k - 4).choose (N - 2) : ℚ)
    / ((N : ℚ) - (k : ℚ) - 2)

lemma UT (e k : ℕ) : U (e + k + 3) k = T e k := by
  have h2 : (((e + k + 3 : ℕ) : ℚ) - (k : ℚ) - 2) = (e : ℚ) + 1 := by
    push_cast
    ring
  unfold U T
  rw [h2, show 2 * (e + k + 3) - 2 * k - 4 = 2 * e + 2 from by omega,
    show e + k + 3 - 2 = e + k + 1 from by omega]
  ring

lemma asum (n0 N : ℕ) (h1 : 6 ≤ n0 + 3) (h2 : n0 + 3 ≤ N) (h3 : N ≤ n0 + 3 + 2) :
    a (N) = ∑ k ∈ Finset.range (n0 + 1), U N k := by
  unfold a
  rw [if_pos (by omega)]
  show ∑ k ∈ Finset.range ((N - 2) / 2 + 1), U N k = _
  refine Finset.sum_subset (fun x hx => ?_) (fun x hx1 hx2 => ?_)
  · rw [Finset.mem_range] at hx ⊢
    omega
  · rw [Finset.mem_range] at hx1 hx2
    have z : (2 * N - 2 * x - 4).choose (N - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    unfold U
    rw [z]
    simp

lemma G0 (m : ℕ) : G m 0 = 0 := by
  simp only [G, tKn, Nat.cast_zero, PE.ev_y_mul, zero_div, zero_mul]

lemma G1z (n0 : ℕ) (h1 : 6 ≤ n0 + 3) : G1 0 n0 = 0 := by
  have z : Nat.choose (2 * 0 + 4) (0 + n0 + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G1
  rw [z]
  simp only [Nat.cast_zero, mul_zero, zero_mul]

lemma G1G (e k : ℕ) : G1 (e + 1) k = G e (k + 1) := by
  have e1 : ((e + 1 : ℕ) : ℚ) - 1 = (e : ℚ) := by
    push_cast
    ring
  have e2 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by
    push_cast
    ring
  unfold G1 G
  rw [e1, e2, show k + 3 = (k + 1) + 2 from by ring, show 2 * (e + 1) + 4 = 2 * e + 6 from by ring, show (e + 1) + k + 3 = e + (k + 1) + 3 from by ring]

lemma ptU (n0 k : ℕ) (hk : k ≤ n0) :
    ((-2 : ℚ) * ((4 : ℚ) + (n0 : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (n0 : ℚ))) * ((13 : ℚ) + ((3 : ℚ) * (n0 : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (n0 : ℚ)))) * U (n0 + 3) k + ((-1 : ℚ) * ((2 : ℚ) + (n0 : ℚ)) * ((26 : ℚ) + ((3 : ℚ) * (n0 : ℚ))) * ((360 : ℚ) + ((21 : ℚ) * (n0 : ℚ) ^ 2) + ((175 : ℚ) * (n0 : ℚ)))) * U (n0 + 3 + 1) k + ((2 : ℚ) * ((3 : ℚ) + (n0 : ℚ)) * ((6 : ℚ) + (n0 : ℚ)) * ((10 : ℚ) + ((3 : ℚ) * (n0 : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (n0 : ℚ)))) * U (n0 + 3 + 2) k
      = G1 (n0 - k) k - G (n0 - k) k := by
  obtain ⟨e, rfl⟩ : ∃ e, n0 = e + k := ⟨n0 - k, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := pt e k
  rw [← UT e k, ← UT (e + 1) k, ← UT (e + 2) k] at h
  rw [show e + k + 3 + 1 = e + 1 + k + 3 from by ring, show e + k + 3 + 2 = e + 2 + k + 3 from by ring]
  push_cast
  linear_combination h

lemma recQ (n0 : ℕ) (h0 : 6 ≤ n0 + 3) :
    ((-2 : ℚ) * ((4 : ℚ) + (n0 : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (n0 : ℚ))) * ((13 : ℚ) + ((3 : ℚ) * (n0 : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (n0 : ℚ)))) * a (n0 + 3) + ((-1 : ℚ) * ((2 : ℚ) + (n0 : ℚ)) * ((26 : ℚ) + ((3 : ℚ) * (n0 : ℚ))) * ((360 : ℚ) + ((21 : ℚ) * (n0 : ℚ) ^ 2) + ((175 : ℚ) * (n0 : ℚ)))) * a (n0 + 3 + 1) + ((2 : ℚ) * ((3 : ℚ) + (n0 : ℚ)) * ((6 : ℚ) + (n0 : ℚ)) * ((10 : ℚ) + ((3 : ℚ) * (n0 : ℚ))) * ((26 : ℚ) + ((3 : ℚ) * (n0 : ℚ)))) * a (n0 + 3 + 2) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (n0 + 1) = Finset.range (n0 + 1))
    (fun k hk => ptU n0 k (by rw [Finset.mem_range] at hk; omega))
  rw [tele G G1 G1G, G0, G1z n0 h0] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [asum n0 (n0 + 3) h0 (by omega) (by omega), asum n0 (n0 + 3 + 1) h0 (by omega) (by omega), asum n0 (n0 + 3 + 2) h0 (by omega) (by omega)]
  linear_combination h

end R1

end OMA.P294527

open OMA.S_oeis_a294527 OMA.P294527 in
theorem OMA.solution : type_of% @OMA.S_oeis_a294527.main := by
  intro n hn
  by_cases hs : 8 ≤ n
  · obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 5 := ⟨n - 5, by omega⟩
    have e1 : n0 + 5 - 1 = n0 + 3 + 1 := by omega
    have e2 : n0 + 5 - 2 = n0 + 3 := by omega
    rw [e1, e2]
    have r := R1.recQ n0 (by omega)
    push_cast
    linear_combination r
  · have hlt : n < 8 := by omega
    interval_cases n <;> norm_num [a, Finset.sum_range_succ, Nat.choose]
